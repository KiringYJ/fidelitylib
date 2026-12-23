/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Util.OpenTheorem

/-! # Open theorems for admission tests only -/

namespace AdmissionFixture

public genuine_conjecture a (P : Prop) (_h : P) : P from "Fixture A"
public awaiting_formalization b (P : Prop) (_h : P) : P from "Fixture B"

public theorem c : True := a True True.intro
public theorem d : True ∧ True := ⟨c, b True True.intro⟩
public theorem e : True ∧ True := d

private theorem independent (P : Prop) (h : P) : P := h
public theorem closedProof : True := independent True True.intro

end AdmissionFixture
