/-
Copyright (c) 2023 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt

/-!
# Results on `DualNumber R` related to the norm

These are just restatements of similar statements about `TrivSqZeroExt R M`.

## Main results

* `expAt_eps` and `expAt_smul_eps` evaluate the exponential on the square-zero ideal.
* `exp_eps` and `exp_smul_eps` specialize these identities to the global exponential map.

-/

public section

open NormedSpace -- For `NormedSpace.exp`.

namespace DualNumber

open TrivSqZeroExt

variable {R : Type*}
variable [CommRing R] [Algebra ℚ R]
variable [UniformSpace R] [IsTopologicalRing R] [T2Space R]

theorem expDefined_eps : ExpDefined (eps : DualNumber R) :=
  expDefined_inr (1 : R)

theorem expDefined_smul_eps (r : R) : ExpDefined (r • eps : DualNumber R) := by
  rw [eps, ← inr_smul]
  exact expDefined_inr _

@[simp]
theorem expAt_eps : expAt (eps : DualNumber R) expDefined_eps = 1 + eps :=
  expAt_inr (1 : R)

@[simp]
theorem expAt_smul_eps (r : R) :
    expAt (r • eps : DualNumber R) (expDefined_smul_eps r) = 1 + r • eps := by
  simpa only [eps, ← inr_smul] using expAt_inr (R := R) (r • (1 : R))

variable [HasExp (DualNumber R)]

@[simp]
theorem exp_eps : exp (eps : DualNumber R) = 1 + eps :=
  expAt_eps

@[simp]
theorem exp_smul_eps (r : R) : exp (r • eps : DualNumber R) = 1 + r • eps :=
  expAt_smul_eps r

end DualNumber
