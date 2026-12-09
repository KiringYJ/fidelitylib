/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent
public meta import Lean.Data.Json.FromToJson.Basic

/-!
# Source evidence for rational ascriptions

The scoped observer records the registered branches and the native result at the written
ascription, together with a separate strict verdict for the ambient instance scope.
An unknown ambient verdict can retain the native cast for the comparison. It supplies
no ambient coverage. A witnessed ambiguity rejects the cast, and the typed info leaf
survives an expected error asserted by `#guard_msgs`.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent

open Lean Meta Elab Term

/-- A premise slot in the telescope of the chosen parent instance. -/
structure CastPremiseStep where
  candidate : String
  isLocal : Bool
  argument : Nat
  deriving ToJson

private def premisePath (w : PrerequisiteOutcome) : List CastPremiseStep :=
  w.path.map fun (parent, i) => match parent with
    | .inl name => ⟨name.toString, false, i⟩
    | .inr var => ⟨var.name.toString, true, i⟩

/-- A dictionary retained from a jointly admissible cast branch. -/
structure CastPremiseEvidence where
  path : List CastPremiseStep
  value : String
  type : String
  deriving ToJson

/-- A completed cast and the instance route that produced it. -/
structure CastBranchEvidence where
  route : List String
  value : String
  type : String
  prerequisites : Array CastPremiseEvidence
  deriving ToJson

/-- The types and native result at the original ascription. -/
structure CastCaptureEvidence where
  occurrence : String
  source : String
  target : String
  exporting : Bool
  currNamespace : String
  openDecls : List String
  locals : Array (String × String × String)
  localInstances : Array (String × String)
  native : String
  outcomes : Array CastBranchEvidence

instance : ToJson CastCaptureEvidence where
  toJson c := Json.mkObj [
    ("occurrence", toJson c.occurrence), ("source", toJson c.source), ("target", toJson c.target),
    ("exporting", toJson c.exporting), ("namespace", toJson c.currNamespace),
    ("open_decls", toJson c.openDecls),
    ("locals", toJson <| c.locals.map fun (id, name, type) =>
      Json.mkObj [("id", toJson id), ("name", toJson name), ("type", toJson type)]),
    ("local_instances", toJson <| c.localInstances.map fun (id, cls) =>
      Json.mkObj [("id", toJson id), ("class", toJson cls)]),
    ("native", toJson c.native), ("outcomes", toJson c.outcomes)]

/-- The two completed branches that disagree at a common instance premise. -/
structure CastPremiseConflict where
  path : List CastPremiseStep
  left : Nat
  right : Nat
  deriving ToJson

/-- The registered comparison and the strict ambient verdict at the same ascription. -/
structure CastVerdictEvidence where
  occurrence : String
  outcome : String
  diagnostic : Option String
  prerequisite : Option CastPremiseConflict
  ambient : String
  ambientDiagnostic : Option String

instance : ToJson CastVerdictEvidence where
  toJson v := Json.mkObj <| [("occurrence", toJson v.occurrence), ("outcome", toJson v.outcome),
    ("diagnostic", toJson v.diagnostic), ("ambient", toJson v.ambient),
    ("ambient_diagnostic", toJson v.ambientDiagnostic)] ++
    v.prerequisite.toList.map (fun p => ("prerequisite", toJson p))

/-- Evidence emitted by the scoped rational ascription handler. -/
structure CastHandoff where
  private mk ::
  capture : CastCaptureEvidence
  verdict : CastVerdictEvidence
  deriving TypeName

private def recordCast (site : CastSite) (capture : ChoiceCapture) (verdict : ChoiceVerdict)
    (ambientVerdict : ChoiceVerdict) (native : Expr) (diagnostic : Option String) :
    TermElabM Unit := do
  let locals ← (← getLCtx).getFVarIds.mapM fun id => do
    let entry ← id.getDecl
    return (id.name.toString, entry.userName.toString, (← ppExpr entry.type).pretty)
  let localInstances ← (← getLocalInstances).mapM fun inst => do
    let .fvar id := inst.fvar | throwError "rational cast has an unanchored local instance"
    return (id.name.toString, inst.className.toString)
  let outcomes ← capture.outcomes.mapM fun branch => do
    let prerequisites ← branch.prerequisites.mapM fun w => do
      return ⟨premisePath w, (← ppExpr w.value).pretty, (← ppExpr w.type).pretty⟩
    return ⟨branch.route.map Name.toString, (← ppExpr branch.value).pretty,
      (← ppExpr branch.type).pretty, prerequisites⟩
  let observed : CastCaptureEvidence := {
    occurrence := capture.site.key.toString
    source := (← ppExpr site.source).pretty
    target := (← ppExpr site.target).pretty
    exporting := (← getEnv).isExporting
    currNamespace := (← getCurrNamespace).toString
    openDecls := (← getOpenDecls).map toString
    locals, localInstances, native := (← ppExpr native).pretty, outcomes }
  let (outcome, conflict) ← match verdict.decision, verdict.prerequisiteConflict with
    | .coherent _, none => pure ("coherent", none)
    | .ambiguous .., none => pure ("ambiguous", none)
    | .ambiguous first second, some (w, _) => do
      let some i := capture.outcomes.findIdx? first.sameEvidence |
        throwError "cast prerequisite is missing its first completed branch"
      let some j := capture.outcomes.findIdx? second.sameEvidence |
        throwError "cast prerequisite is missing its second completed branch"
      if i == j then throwError "cast prerequisite needs two completed branches"
      pure ("ambiguous-prerequisite", some (⟨premisePath w, i, j⟩ : CastPremiseConflict))
    | _, _ => throwError "unsupported cast verdict for source evidence"
  let (ambient, ambientDiagnostic) ← match verdict.decision, ambientVerdict.decision with
    -- Two jointly admissible witnesses establish an ambient ambiguity despite a search cutoff.
    | .ambiguous .., _ => pure ("ambiguous", none)
    | _, .coherent _ => pure ("coherent", none)
    | _, .unknown reason => pure ("unknown",
        some (← (m!"priority-independent coercion: incomplete evidence: {reason}").toString))
    | _, _ => throwError "unsupported ambient cast verdict for source evidence"
  let checked : CastVerdictEvidence :=
    ⟨verdict.key.toString, outcome, diagnostic, conflict, ambient, ambientDiagnostic⟩
  pushInfoLeaf (.ofCustomInfo {
    stx := site.ref, value := Dynamic.mk (CastHandoff.mk observed checked) })

/-- Observe the registered comparison and strict ambient verdict in the original local context.
Use `elabCast` for checked ascriptions that require ambient completeness. -/
def elabRecordedRationalCast : TermElab := fun stx _ => withRef stx do
  let site ← prepareCast stx
  let capture ← captureRegisteredCast site
  let verdict ← decide capture
  match verdict.decision with
  | .unknown _ | .noInterpretation => return ← acceptCast site (some capture) (some verdict)
  | _ => pure ()
  let ambientCapture ← captureCast site
  let ambientVerdict ← decide ambientCapture
  let native ← withoutModifyingState <| withoutErrToSorry do
    instantiateMVars (← ensureHasType site.target site.operand)
  unless !native.hasMVar && !native.hasSorry && (← capture.outcomes.anyM fun branch =>
      withoutModifyingState <| withNewMCtxDepth <| withTransparency .all <|
        isDefEq branch.value native) do
    throwError "priority-independent coercion: the native result is missing from the capture"
  let value ← try
    acceptCast site (some capture) (some verdict)
  catch ex =>
    if ex.isInterrupt then throw ex
    if let .ambiguous .. := verdict.decision then
      recordCast site capture verdict ambientVerdict native (some (← ex.toMessageData.toString))
    throw ex
  match ambientVerdict.decision with
  | .coherent _ =>
    let checked ← acceptCast site (some ambientCapture) (some ambientVerdict)
    recordCast site capture verdict ambientVerdict native none
    return checked
  | .unknown _ =>
    recordCast site capture verdict ambientVerdict native none
    return value
  | _ => acceptCast site (some ambientCapture) (some ambientVerdict)

end Mathlib.Elab.PriorityIndependent
