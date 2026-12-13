/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Command
import Mathlib.Init

/-! # Macro expansion for nonzero proofs

The registration command supplies exact theorem names. This module contains just the
tactic template so importing a registered macro does not export the audit commands.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent

open Lean

/-- Construct a nonzero tactic from named equivalences in source order.
Applications still need their own evidence in the invoking context. -/
def nonzeroIffRules (lemmas : List Name) : Macro := fun stx => do
  unless stx.isOfKind `checkedNonzero && stx.getNumArgs == 1 &&
      stx[0].isToken "checked_nonzero" do Macro.throwUnsupported
  let info := SourceInfo.fromRef (← getRef)
  -- Preserve the quotation scope and the resolved theorem even under a local shadow.
  let argument := fun (name : Name) => do
    let id := name ++ `mpr
    let hygienic ← Macro.addMacroScope id
    return (⟨Syntax.ident info id.toString.toRawSubstring hygienic [.decl name ["mpr"]]⟩ : Term)
  let recur : TSyntax `tactic := ⟨.node info `checkedNonzero #[.atom info "checked_nonzero"]⟩
  let rules ← lemmas.toArray.mapM fun lemmaName => do
    let proof ← argument lemmaName
    `(tactic| ((with_reducible apply $proof); $recur:tactic))
  `(tactic| solve | assumption $[| $rules:tactic]*)

end Mathlib.Elab.PriorityIndependent
