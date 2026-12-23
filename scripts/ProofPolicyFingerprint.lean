/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Lean.Environment

/-! # Stable statement material for the proof policy

The caller hashes the UTF-8 bytes with SHA-256. Node numbers follow first use, independently
of hash table iteration and physical expression sharing. Length framing preserves arbitrary
names and string literals. The hash tables serve only to share subterms.
-/

open Lean

namespace ProofPolicy

private structure Encoding where
  rows : Array String := #[]
  ids : Std.HashMap String Nat := {}
  exprs : ExprStructMap Nat := {}
  levels : Std.HashMap Level Nat := {}
  seen : NameHashSet := {}
  todo : Array Name := #[]

private abbrev M := StateT Encoding (Except String)

private def intern (row : String) : M Nat := do
  if let some i := (← get).ids[row]? then return i
  let i := (← get).rows.size
  modify fun s =>
    { s with rows := s.rows.push s!"{row.utf8ByteSize}:{row}", ids := s.ids.insert row i }
  return i

private def nameId : Name → M Nat
  | .anonymous => intern "_"
  | .str p s => do intern s!"s{← nameId p} {s}"
  | .num p n => do intern s!"n{← nameId p} {n}"

private def refId (n : Name) : M Nat := do
  unless (← get).seen.contains n do
    modify fun s => { s with seen := s.seen.insert n, todo := s.todo.push n }
  nameId n

private partial def levelId (ps : List Name) (u : Level) : M Nat := do
  if let some i := (← get).levels[u]? then return i
  let go := levelId ps
  let i ← match u with
    | .zero => intern "z"
    | .succ v => intern s!"u{← go v}"
    | .max v w => intern s!"m{← go v} {← go w}"
    | .imax v w => intern s!"i{← go v} {← go w}"
    | .param n => intern s!"p{ps.idxOf n}"
    | .mvar _ => throw "unresolved universe in proof policy"
  modify fun s => { s with levels := s.levels.insert u i }
  return i

private partial def exprId (ps : List Name) (e : Expr) : M Nat := do
  if let some i := (← get).exprs[ExprStructEq.mk e]? then return i
  let go := exprId ps
  let i ← match e with
    | .bvar j => intern s!"b{j}"
    | .sort u => intern s!"S{← levelId ps u}"
    | .const n us => intern s!"c{← refId n} {← us.mapM (levelId ps)}"
    | .app f a => intern s!"a{← go f} {← go a}"
    | .lam _ t b bi => intern s!"l{bi.ctorIdx} {← go t} {← go b}"
    | .forallE _ t b bi => intern s!"f{bi.ctorIdx} {← go t} {← go b}"
    | .letE _ t v b _ => intern s!"e{← go t} {← go v} {← go b}"
    | .lit (.natVal v) => intern s!"N{v}"
    | .lit (.strVal v) => intern s!"L{v}"
    | .proj n j b => intern s!"P{← refId n} {j} {← go b}"
    | .mdata _ b => go b
    | .fvar _ | .mvar _ => throw "unresolved variable in proof policy"
  modify fun s => { s with exprs := s.exprs.insert ⟨e⟩ i }
  return i

private def encode (ci : ConstantInfo) (root : Bool) : M Unit := do
  -- Universe parameters are numbered within their own declaration.
  modify fun s => { s with exprs := {}, levels := {} }
  let id ← if root then pure "root" else toString <$> nameId ci.name
  let term := exprId ci.levelParams
  let ty ← term ci.type
  let body ← match ci with
    | .axiomInfo _ => pure "axiom"
    | .thmInfo _ => pure "theorem"
    | .defnInfo d => pure s!"def {d.safety.ctorIdx} {← term d.value}"
    | .opaqueInfo d => pure s!"opaque {← term d.value}"
    | .quotInfo q => pure s!"quot {q.kind.ctorIdx}"
    | .inductInfo d =>
      pure s!"ind {d.numParams} {d.numIndices} {d.numNested} {d.isRec} {d.isReflexive} \
        {← d.all.mapM refId} {← d.ctors.mapM refId}"
    | .ctorInfo c =>
      pure s!"ctor {← refId c.induct} {c.cidx} {c.numParams} {c.numFields}"
    | .recInfo r =>
      let rules ← r.rules.mapM fun rule => do
        pure (← refId rule.ctor, rule.nfields, ← term rule.rhs)
      pure s!"rec {r.numParams} {r.numIndices} {r.numMotives} {r.numMinors} {r.k} \
        {← r.all.mapM refId} {rules}"
  discard <| intern s!"D{id} {ci.levelParams.length} {ty} {ci.isUnsafe} {body}"

/-- Canonical statement and definition closure for a theorem in a fully imported environment.
The manifest keys by theorem name. Bound names, metadata, theorem proofs and reducibility
hints are omitted. A change to a referenced definition, even a definitionally equal refactor,
can require review. This syntactic check cannot establish mathematical correctness. -/
def statementFingerprint (env : Environment) (decl : Name) : Except String String := do
  if env.header.modules.any (!·.importAll) then
    throw "statement fingerprint requires full imports"
  let kernel := env.checked.get
  let some (.thmInfo thm) := kernel.find? decl | throw s!"expected theorem '{decl}'"
  let work : M Unit := do
    encode (.thmInfo thm) true
    let mut i := 0
    while i < (← get).todo.size do
      let n := (← get).todo[i]!
      let some ci := kernel.find? n | throw s!"missing dependency '{n}'"
      encode ci false
      i := i + 1
  let (_, s) ← work.run { seen := ({} : NameHashSet).insert decl }
  return String.join s.rows.toList

end ProofPolicy
