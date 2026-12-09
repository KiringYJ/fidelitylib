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

The scoped handler records the completed alternatives and the native result at the written
ascription. Its typed info leaf survives an expected error asserted by `#guard_msgs`.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent

open Lean Meta Elab Term

/-- A completed cast and the instance route that produced it. -/
structure CastBranchEvidence where
  route : List String
  value : String
  type : String
  deriving ToJson

/-- The types and native result at the original ascription. -/
structure CastCaptureEvidence where
  occurrence : String
  source : String
  target : String
  locals : Array (String × String)
  native : String
  outcomes : Array CastBranchEvidence

instance : ToJson CastCaptureEvidence where
  toJson c := Json.mkObj [
    ("occurrence", toJson c.occurrence), ("source", toJson c.source), ("target", toJson c.target),
    ("locals", toJson <| c.locals.map fun (name, type) =>
      Json.mkObj [("name", toJson name), ("type", toJson type)]),
    ("native", toJson c.native), ("outcomes", toJson c.outcomes)]

/-- The checker's result and the diagnostic emitted at that ascription. -/
structure CastVerdictEvidence where
  occurrence : String
  outcome : String
  diagnostic : Option String
  deriving ToJson

/-- Evidence emitted by the scoped rational ascription handler. -/
structure CastHandoff where
  private mk ::
  capture : CastCaptureEvidence
  verdict : CastVerdictEvidence
  deriving TypeName

private def recordCast (site : CastSite) (capture : ChoiceCapture) (verdict : ChoiceVerdict)
    (native : Expr) (diagnostic : Option String) : TermElabM Unit := do
  let locals ← (← getLCtx).getFVarIds.mapM fun id => do
    let entry ← id.getDecl
    return (entry.userName.toString, (← ppExpr entry.type).pretty)
  let outcomes ← capture.outcomes.mapM fun branch => do
    return ⟨branch.route.map Name.toString, (← ppExpr branch.value).pretty,
      (← ppExpr branch.type).pretty⟩
  let observed : CastCaptureEvidence := ⟨capture.site.key.toString, (← ppExpr site.source).pretty,
    (← ppExpr site.target).pretty, locals, (← ppExpr native).pretty, outcomes⟩
  let checked : CastVerdictEvidence := ⟨verdict.key.toString,
    if diagnostic.isSome then "ambiguous" else "coherent", diagnostic⟩
  pushInfoLeaf (.ofCustomInfo { stx := site.ref, value := Dynamic.mk (CastHandoff.mk observed checked) })

/-- Check and record the written rational ascription in its original local context. -/
def elabRecordedRationalCast : TermElab := fun stx _ => withRef stx do
  let site ← prepareCast stx
  let capture ← captureCast site
  let verdict ← decide capture
  let native ← withoutModifyingState <| withoutErrToSorry do
    instantiateMVars (← ensureHasType site.target site.operand)
  unless !native.hasMVar && !native.hasSorry && (← capture.outcomes.anyM fun branch =>
      withoutModifyingState <| withNewMCtxDepth <| withTransparency .all <|
        isDefEq branch.value native) do
    throwError "priority-independent coercion: the native result is missing from the capture"
  try
    let value ← acceptCast site (some capture) (some verdict)
    recordCast site capture verdict native none
    return value
  catch ex =>
    if ex.isInterrupt then throw ex
    if let .ambiguous .. := verdict.decision then
      recordCast site capture verdict native (some (← ex.toMessageData.toString))
    throw ex

end Mathlib.Elab.PriorityIndependent
