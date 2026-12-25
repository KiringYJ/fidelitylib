/-
Copyright (c) 2022 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ZPow
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Topology.Instances.Matrix

/-!
# Lemmas about the matrix exponential

In this file, we provide results about `NormedSpace.exp` on `Matrix`s
over a topological or normed algebra.
Note that generic results over all topological spaces such as `NormedSpace.exp_zero`
can be used on matrices without issue, so are not repeated here.
The topological results specific to matrices are:

* `Matrix.exp_transpose`
* `Matrix.exp_conjTranspose`
* `Matrix.exp_diagonal`
* `Matrix.exp_blockDiagonal`
* `Matrix.exp_blockDiagonal'`

Lemmas like `NormedSpace.exp_add_of_commute` require a canonical norm on the type;
while there are multiple sensible choices for the norm of a `Matrix` (`Matrix.normedAddCommGroup`,
`Matrix.frobeniusNormedAddCommGroup`, `Matrix.linftyOpNormedAddCommGroup`), none of them
are canonical. In an application where a particular norm is chosen using
`attribute [local instance]`, then the usual lemmas about `NormedSpace.exp` are fine.
When choosing a norm is undesirable, the results in this file can be used.

In this file, we copy across the lemmas about `NormedSpace.exp`,
but hide the requirement for a norm inside the proof.

* `Matrix.exp_add_of_commute`
* `Matrix.exp_sum_of_commute`
* `Matrix.exp_nsmul`
* `Matrix.isUnit_exp`
* `Matrix.exp_units_conj`
* `Matrix.exp_units_conj'`

Additionally, we prove some results about `matrix.has_inv` and `matrix.div_inv_monoid`, as the
results for general rings are instead stated about `Ring.inverse`:

* `Matrix.exp_neg`
* `Matrix.exp_zsmul`
* `Matrix.exp_conj`
* `Matrix.exp_conj'`

## TODO

* Show that `Matrix.det (NormedSpace.exp A) = NormedSpace.exp (Matrix.trace A)`

## References

* https://en.wikipedia.org/wiki/Matrix_exponential
-/

public section

open scoped Matrix

open NormedSpace -- For `exp`.

variable {m n : Type*} {n' : m → Type*} {α 𝔸 : Type*}

namespace Matrix

section Topological

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
instance instHasExp [Fintype m] [DecidableEq m] [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] : HasExp (Matrix m m 𝔸) :=
  NormedSpace.hasExp_of_complete (𝔸 := Matrix m m 𝔸) ℚ

section Ring

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [∀ i, Fintype (n' i)]
  [∀ i, DecidableEq (n' i)] [Ring 𝔸] [TopologicalSpace 𝔸]
  [T2Space 𝔸]

theorem exp_diagonal [HasExp (Matrix m m 𝔸)] [HasExp (m → 𝔸)] [Algebra ℚ 𝔸] (v : m → 𝔸) :
    exp (diagonal v) = diagonal (exp v) := by
  apply (expAt_hasSum ℚ _ (HasExp.defined (diagonal v))).unique
  simpa only [diagonal_pow, ← diagonal_smul, exp] using
    (expAt_hasSum ℚ _ (HasExp.defined v)).matrix_diagonal

theorem exp_blockDiagonal [Algebra ℚ 𝔸] [HasExp (m → Matrix n n 𝔸)]
    [HasExp (Matrix (n × m) (n × m) 𝔸)] (v : m → Matrix n n 𝔸) :
    exp (blockDiagonal v) = blockDiagonal (exp v) := by
  apply (expAt_hasSum ℚ _ (HasExp.defined (blockDiagonal v))).unique
  simpa only [← blockDiagonal_pow, ← blockDiagonal_smul, exp] using
    (expAt_hasSum ℚ _ (HasExp.defined v)).matrix_blockDiagonal

theorem exp_blockDiagonal' [Algebra ℚ 𝔸] [HasExp (∀ i, Matrix (n' i) (n' i) 𝔸)]
    [HasExp (Matrix (Σ i, n' i) (Σ i, n' i) 𝔸)] (v : ∀ i, Matrix (n' i) (n' i) 𝔸) :
    exp (blockDiagonal' v) = blockDiagonal' (exp v) := by
  apply (expAt_hasSum ℚ _ (HasExp.defined (blockDiagonal' v))).unique
  simpa only [← blockDiagonal'_pow, ← blockDiagonal'_smul, exp] using
    (expAt_hasSum ℚ _ (HasExp.defined v)).matrix_blockDiagonal'

variable [HasExp (Matrix m m 𝔸)]

theorem exp_conjTranspose [StarRing 𝔸] [ContinuousStar 𝔸] (A : Matrix m m 𝔸) :
    exp Aᴴ = (exp A)ᴴ :=
  (star_exp A).symm

theorem IsHermitian.exp [StarRing 𝔸] [ContinuousStar 𝔸] {A : Matrix m m 𝔸} (h : A.IsHermitian) :
    (exp A).IsHermitian :=
  (exp_conjTranspose _).symm.trans <| congr_arg _ h

theorem BlockTriangular.exp [LinearOrder α] [Algebra ℚ 𝔸] {M : Matrix m m 𝔸} {b : m → α}
    (hM : BlockTriangular M b) :
    (exp M).BlockTriangular b :=
  exp_mem (s := blockTriangularSubalgebra ℚ _ b) isClosed_setOfPred_blockTriangular hM

end Ring

section CommRing

variable [Fintype m] [DecidableEq m] [CommRing 𝔸] [TopologicalSpace 𝔸]
  [Algebra ℚ 𝔸] [T2Space 𝔸] [HasExp (Matrix m m 𝔸)]

theorem exp_transpose (A : Matrix m m 𝔸) : exp Aᵀ = (exp A)ᵀ := by
  apply (expAt_hasSum ℚ _ (HasExp.defined Aᵀ)).unique
  simpa only [transpose_smul, transpose_pow, exp] using
    (expAt_hasSum ℚ _ (HasExp.defined A)).matrix_transpose

theorem IsSymm.exp {A : Matrix m m 𝔸} (h : A.IsSymm) : (exp A).IsSymm :=
  (exp_transpose _).symm.trans <| congr_arg _ h

end CommRing

end Topological

section Normed

variable [Fintype m] [DecidableEq m] [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

set_option backward.isDefEq.respectTransparency false in
nonrec theorem exp_add_of_commute (A B : Matrix m m 𝔸) (h : Commute A B) :
    exp (A + B) = exp A * exp B :=
  open scoped Norms.Operator in exp_add_of_commute h

set_option backward.isDefEq.respectTransparency false in
open scoped Function in -- required for scoped `on` notation
nonrec theorem exp_sum_of_commute {ι} (s : Finset ι) (f : ι → Matrix m m 𝔸)
    (h : (s : Set ι).Pairwise (Commute on f)) :
    exp (∑ i ∈ s, f i) =
      s.noncommProd (fun i => exp (f i)) fun _ hi _ hj _ => (h.forall₂ hi hj).exp :=
  open scoped Norms.Operator in exp_sum_of_commute s f h

set_option backward.isDefEq.respectTransparency false in
nonrec theorem exp_nsmul (n : ℕ) (A : Matrix m m 𝔸) : exp (n • A) = exp A ^ n :=
  open scoped Norms.Operator in exp_nsmul n A

set_option backward.isDefEq.respectTransparency false in
nonrec theorem isUnit_exp (A : Matrix m m 𝔸) : IsUnit (exp A) :=
  open scoped Norms.Operator in isUnit_exp A

set_option backward.isDefEq.respectTransparency false in
-- TODO: without disabling this instance we get a timeout, see lean4#10414:
-- https://github.com/leanprover/lean4/issues/10414
-- and zulip discussion at
-- https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/Coercion.20instance.20problems.20with.20matrix.20exponential/with/539770030
attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
nonrec theorem exp_units_conj (U : (Matrix m m 𝔸)ˣ) (A : Matrix m m 𝔸) :
    exp (U * A * U⁻¹) = U * exp A * U⁻¹ :=
  open scoped Norms.Operator in exp_units_conj U A

-- TODO: without disabling this instance we get a timeout, see lean4#10414:
-- https://github.com/leanprover/lean4/issues/10414
-- and zulip discussion at
-- https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/Coercion.20instance.20problems.20with.20matrix.20exponential/with/539770030
attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
theorem exp_units_conj' (U : (Matrix m m 𝔸)ˣ) (A : Matrix m m 𝔸) :
    exp (U⁻¹ * A * U) = U⁻¹ * exp A * U :=
  exp_units_conj U⁻¹ A

end Normed

section NormedComm

variable [Fintype m] [DecidableEq m]
  [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

set_option backward.isDefEq.respectTransparency false in
theorem exp_neg (A : Matrix m m 𝔸) : exp (-A) = Checked.inv (exp A) (isUnit_exp A) := by
  refine eq_inv_of_mul_eq_one_left₀ ?_
  rw [← exp_add_of_commute (-A) A (Commute.refl A).neg_left, neg_add_cancel, exp_zero]

theorem exp_zsmul (z : ℤ) (A : Matrix m m 𝔸) :
    exp (z • A) = Checked.zpow (exp A) z (fun _ ↦ isUnit_exp A) := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast₀, natCast_zsmul, exp_nsmul]
  · have hu := isUnit_exp A
    rw [neg_smul, natCast_zsmul, exp_neg, hu.zpow_eq_val_unit_zpow, zpow_neg, zpow_natCast,
      Units.val_inv_eq_inv_val₀]
    congr 1
    rw [Units.val_pow_eq_pow_val, hu.unit_spec, exp_nsmul]

theorem exp_conj (U : Matrix m m 𝔸) (A : Matrix m m 𝔸) (hy : IsUnit U) :
    exp (U * A * U⁻¹) = U * exp A * U⁻¹ := by
  simpa only [Units.val_inv_eq_inv_val₀, IsUnit.unit_spec] using exp_units_conj hy.unit A

theorem exp_conj' (U : Matrix m m 𝔸) (A : Matrix m m 𝔸) (hy : IsUnit U) :
    exp (U⁻¹ * A * U) = U⁻¹ * exp A * U := by
  simpa only [Units.val_inv_eq_inv_val₀, IsUnit.unit_spec] using exp_units_conj' hy.unit A

end NormedComm

end Matrix
