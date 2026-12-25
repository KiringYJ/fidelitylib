/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Eric Wieser, Yuyang Zhao
-/
module

public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.Analytic.OfScalars

/-!
# Exponential in a Banach algebra

In a topological algebra `𝔸`, `NormedSpace.expAt x hx` evaluates the exponential series
at a point of unique convergence. When it converges uniquely everywhere,
`NormedSpace.exp : 𝔸 → 𝔸` is the exponential map.

While for most interesting results we need `𝔸` to be normed algebra, we do not require this in the
definition, so `NormedSpace.exp` is independent of a particular choice of norm. Completeness
is a sufficient hypothesis for many convergence results.

We then prove some basic results, but we avoid importing derivatives here to minimize dependencies.
Results involving derivatives and comparisons with `Real.exp` and `Complex.exp` can be found in
`Analysis.SpecialFunctions.Exponential`.

## Main results

We prove most results for an arbitrary characteristic-zero field `𝕂`, and then specialize to
`𝕂 = ℝ` or `𝕂 = ℂ`.

### General case

- `NormedSpace.expAt_add_of_commute_of_mem_ball` proves the addition formula for two
  commuting elements in the convergence ball of a complete normed algebra. In a commutative
  algebra use `NormedSpace.expAt_add_of_mem_ball`.
- `NormedSpace.expAt_neg_of_mem_ball` identifies the exponential at `-x` with the inverse of
  the exponential at `x` on this ball. Neither result requires global convergence.
- When `HasExp` holds, the corresponding identities for the exponential map are
  `NormedSpace.exp_add_of_commute_of_mem_ball`, `NormedSpace.exp_add_of_mem_ball`, and
  `NormedSpace.exp_neg_of_mem_ball`.

### `𝕂 = ℝ` or `𝕂 = ℂ`

- `expSeries_radius_eq_top` : the `FormalMultilinearSeries` defining `NormedSpace.exp`
  has infinite radius of convergence
- `NormedSpace.exp_add_of_commute` : given two commuting elements `x` and `y`, we have
  `NormedSpace.exp (x+y) = (NormedSpace.exp x) * (NormedSpace.exp y)`
- `NormedSpace.exp_add` : if `𝔸` is commutative, then we have
  `NormedSpace.exp (x+y) = (NormedSpace.exp x) * (NormedSpace.exp y)` for any `x` and `y`
- `NormedSpace.exp_neg` : `NormedSpace.exp (-x)` is the inverse of the unit
  `NormedSpace.exp x`.
- `NormedSpace.exp_sum_of_commute` : the analogous result to `NormedSpace.exp_add_of_commute`
  for `Finset.sum`.
- `NormedSpace.exp_sum` : the analogous result to `NormedSpace.exp_add` for `Finset.sum`.
- `NormedSpace.exp_nsmul` : repeated addition in the domain corresponds to
  repeated multiplication in the codomain.
- `NormedSpace.exp_zsmul` : repeated addition in the domain corresponds to
  repeated multiplication in the codomain.

### Notes

We put nearly all the statements in this file in the `NormedSpace` namespace,
to avoid collisions with the `Real` or `Complex` namespaces.

As of 2023-11-16 due to bad instances in Mathlib
```
import Mathlib

open Real

#time example (x : ℝ) : 0 < exp x      := exp_pos _ -- 250ms
#time example (x : ℝ) : 0 < Real.exp x := exp_pos _ -- 2ms
```
This is because `exp x` tries the `NormedSpace.exp 𝕂 : 𝔸 → 𝔸` function previously defined here,
and generates a slow coercion search from `Real` to `Type`, to fit the first argument here.
We will resolve this slow coercion separately,
but we want to move `exp` out of the root namespace in any case to avoid this ambiguity.

The pointwise exponential `expAt` requires a rational algebra structure and unique convergence.
Such a structure is unique, and `ExpDefined.hasUniqueSum` shows that changing to any other
characteristic-zero scalar field gives the same series. The function `exp` is available when
`HasExp` certifies this condition at every point.

In the long term it may be possible to replace `Real.exp` and `Complex.exp` with `NormedSpace.exp`
and move it back to the root namespace.
-/

@[expose] public section


namespace NormedSpace

open Filter RCLike ContinuousMultilinearMap NormedField Asymptotics FormalMultilinearSeries

open scoped Nat Topology ENNReal Ring

section TopologicalAlgebra

variable (𝕂 𝔸 : Type*) [Field 𝕂] [CharZero 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
  [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- `expSeries 𝕂 𝔸` is the `FormalMultilinearSeries` whose `n`-th term is the map
`(xᵢ) : 𝔸ⁿ ↦ (1/n! : 𝕂) • ∏ xᵢ`. Characteristic zero ensures that every factorial
is invertible. Its sum is the exponential map `NormedSpace.exp : 𝔸 → 𝔸`. -/
noncomputable def expSeries : FormalMultilinearSeries 𝕂 𝔸 𝔸 := fun n =>
  (n !⁻¹ : 𝕂) • ContinuousMultilinearMap.mkPiAlgebraFin 𝕂 n 𝔸

/-- The exponential series as an `ofScalars` series. -/
theorem expSeries_eq_ofScalars : expSeries 𝕂 𝔸 = ofScalars 𝔸 fun n ↦ (n !⁻¹ : 𝕂) := by
  simp_rw [FormalMultilinearSeries.ext_iff, expSeries, ofScalars, implies_true]

variable {𝕂 𝔸}

/-- The exponential series has a unique sum at `x` for the rational scalar action. -/
def ExpDefined (x : 𝔸) : Prop :=
  ∃ alg : Algebra ℚ 𝔸, letI := alg; HasUniqueSum (fun n : ℕ ↦ (n !⁻¹ : ℚ) • x ^ n)

/-- The exponential at a single point. No convergence elsewhere is required. -/
noncomputable def expAt (x : 𝔸) (hx : ExpDefined x) : 𝔸 :=
  tsum _ _ hx.choose_spec

/-- The exponential series determines a value at every point. -/
class HasExp (A : Type*) [Ring A] [TopologicalSpace A] : Prop where
  defined : ∀ x : A, ExpDefined x

/-- The exponential map on an algebra where the series converges uniquely everywhere.
On square matrices this is the matrix exponential. -/
noncomputable def exp [HasExp 𝔸] (x : 𝔸) : 𝔸 := expAt x (HasExp.defined x)

omit [IsTopologicalRing 𝔸] in
theorem exp_eq_expAt [HasExp 𝔸] (x : 𝔸) (hx : ExpDefined x) : exp x = expAt x hx := rfl

omit [IsTopologicalRing 𝔸] [TopologicalSpace 𝔸] in
variable (𝕂) in
theorem expTerm_eq_rat [Algebra ℚ 𝔸] (x : 𝔸) :
    (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • x ^ n) = fun n : ℕ ↦ (n !⁻¹ : ℚ) • x ^ n :=
  funext fun n ↦ inv_natCast_smul_eq 𝕂 ℚ (n !) (x ^ n)
    (hR := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit)
    (hS := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit)

omit [IsTopologicalRing 𝔸] in
theorem expDefined_iff (𝕂 : Type*) [Field 𝕂] [CharZero 𝕂] [Algebra 𝕂 𝔸] (x : 𝔸) :
    ExpDefined x ↔ HasUniqueSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • x ^ n) := by
  constructor
  · rintro ⟨inst, h⟩
    let _ := inst
    rwa [expTerm_eq_rat 𝕂]
  · intro h
    let _ : Algebra ℚ 𝔸 := RestrictScalars.algebra ℚ 𝕂 𝔸
    exact ⟨inferInstance, by rwa [← expTerm_eq_rat 𝕂]⟩

omit [IsTopologicalRing 𝔸] in
variable (𝕂) in
theorem ExpDefined.hasUniqueSum {x : 𝔸} (h : ExpDefined x) :
    HasUniqueSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • x ^ n) :=
  (expDefined_iff 𝕂 x).mp h

omit [IsTopologicalRing 𝔸] in
variable (𝕂) in
theorem expAt_hasSum (x : 𝔸) (hx : ExpDefined x) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • x ^ n) (expAt x hx) := by
  let _ := hx.choose
  rw [expTerm_eq_rat 𝕂]
  exact hx.choose_spec.hasSum

theorem expSeries_apply_eq (x : 𝔸) (n : ℕ) :
    (expSeries 𝕂 𝔸 n fun _ => x) = (n !⁻¹ : 𝕂) • x ^ n := by simp [expSeries]

theorem expSeries_apply_eq' (x : 𝔸) :
    (fun n => expSeries 𝕂 𝔸 n fun _ => x) = fun n => (n !⁻¹ : 𝕂) • x ^ n :=
  funext (expSeries_apply_eq x)

theorem expSeries_sum_eq (x : 𝔸) (h : ExpDefined x) :
    (expSeries 𝕂 𝔸).sum x (by rw [expSeries_apply_eq']; exact h.hasUniqueSum 𝕂) =
      tsum _ _ (h.hasUniqueSum 𝕂) :=
  tsum_congr fun n => expSeries_apply_eq x n

theorem expSeries_sum_eq_rat [Algebra ℚ 𝔸] (x : 𝔸) (h : ExpDefined x) :
    (expSeries 𝕂 𝔸).sum x (by rw [expSeries_apply_eq']; exact h.hasUniqueSum 𝕂) =
    (expSeries ℚ 𝔸).sum x (by rw [expSeries_apply_eq']; exact h.hasUniqueSum ℚ) := by
  rw [expSeries_sum_eq (𝕂 := 𝕂) x h, expSeries_sum_eq (𝕂 := ℚ) x h]
  exact tsum_congr (congrFun (expTerm_eq_rat 𝕂 x))

theorem expSeries_eq_expSeries_rat [Algebra ℚ 𝔸] (n : ℕ) :
    ⇑(expSeries 𝕂 𝔸 n) = expSeries ℚ 𝔸 n := by
  ext c
  simp only [expSeries, _root_.smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  exact inv_natCast_smul_eq 𝕂 ℚ (n !) ((List.ofFn c).prod)
    (hR := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit)
    (hS := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit)

omit [IsTopologicalRing 𝔸] in
variable (𝕂) in
theorem exp_eq_tsum [HasExp 𝔸] :
    exp = fun x : 𝔸 ↦ tsum _ _ ((HasExp.defined x).hasUniqueSum 𝕂) :=
  funext fun x ↦ (((HasExp.defined x).hasUniqueSum 𝕂).tsum_eq
    (expAt_hasSum 𝕂 x (HasExp.defined x))).symm

variable (𝕂) in
theorem exp_eq_expSeries_sum [HasExp 𝔸] :
    exp = fun x : 𝔸 ↦ (expSeries 𝕂 𝔸).sum x
      (by rw [expSeries_apply_eq']; exact (HasExp.defined x).hasUniqueSum 𝕂) := by
  rw [exp_eq_tsum 𝕂]
  exact funext fun x ↦ (expSeries_sum_eq (𝕂 := 𝕂) x (HasExp.defined x)).symm

omit [IsTopologicalRing 𝔸] in
theorem exp_eq_tsum_rat [Algebra ℚ 𝔸] [HasExp 𝔸] :
    exp = fun x : 𝔸 ↦ tsum _ _ ((HasExp.defined x).hasUniqueSum ℚ) :=
  exp_eq_tsum ℚ

omit [IsTopologicalRing 𝔸] in
variable (𝕂) in
/-- The exponential sum as an `ofScalarsSum`. -/
theorem exp_eq_ofScalarsSum [HasExp 𝔸] :
    exp = fun x : 𝔸 ↦ ofScalarsSum (fun n ↦ (n !⁻¹ : 𝕂)) x
      ((HasExp.defined x).hasUniqueSum 𝕂) :=
  exp_eq_tsum 𝕂

theorem expSeries_apply_zero (n : ℕ) :
    expSeries 𝕂 𝔸 n (fun _ => (0 : 𝔸)) = Pi.single (M := fun _ => 𝔸) 0 1 n := by
  rw [expSeries_apply_eq]
  rcases n with - | n
  · simp
  · rw [zero_pow (Nat.succ_ne_zero _), smul_zero, Pi.single_eq_of_ne n.succ_ne_zero]

@[simp]
theorem expAt_zero (h : ExpDefined (0 : 𝔸)) : expAt 0 h = 1 := by
  let _ := h.choose
  apply (h.hasUniqueSum ℚ).unique (expAt_hasSum ℚ _ h)
  simpa using (hasSum_ofScalars_zero (E := 𝔸) (fun n ↦ (n !⁻¹ : ℚ)))

theorem expAt_of_eq_zero {x : 𝔸} (h : ExpDefined x) (hx : x = 0) : expAt x h = 1 := by
  subst x
  exact expAt_zero h

variable [HasExp 𝔸]

@[simp]
theorem exp_zero : exp (0 : 𝔸) = 1 :=
  expAt_zero (HasExp.defined _)

instance instHasExpMulOpposite [T2Space 𝔸] : HasExp 𝔸ᵐᵒᵖ where
  defined x := by
    have hx := HasExp.defined (MulOpposite.unop x)
    let _ := hx.choose
    apply (expDefined_iff ℚ x).mpr
    simpa only [MulOpposite.op_pow, MulOpposite.op_smul, MulOpposite.op_unop] using
      (expAt_hasSum ℚ _ hx).op.hasUniqueSum

omit [IsTopologicalRing 𝔸] in
@[simp]
theorem exp_op [T2Space 𝔸] (x : 𝔸) :
    exp (MulOpposite.op x) = MulOpposite.op (exp x) := by
  let _ := (HasExp.defined x).choose
  rw [exp_eq_tsum ℚ]
  apply HasUniqueSum.tsum_eq
  simpa only [MulOpposite.op_pow, MulOpposite.op_smul, exp] using
    (expAt_hasSum ℚ x (HasExp.defined x)).op

omit [IsTopologicalRing 𝔸] in
@[simp]
theorem exp_unop [T2Space 𝔸] (x : 𝔸ᵐᵒᵖ) :
    exp (MulOpposite.unop x) = MulOpposite.unop (exp x) := by
  induction x; simp

omit [IsTopologicalRing 𝔸] in
theorem star_exp [T2Space 𝔸] [StarRing 𝔸] [ContinuousStar 𝔸] (x : 𝔸) :
    star (exp x) = exp (star x) := by
  let _ := (HasExp.defined x).choose
  symm
  apply (expAt_hasSum ℚ (star x) (HasExp.defined (star x))).unique
  simpa only [star_pow, star_inv_natCast_smul, exp] using
    (expAt_hasSum ℚ x (HasExp.defined x)).star

omit [IsTopologicalRing 𝔸] in
/-- A subalgebra of `𝔸` that is closed topologically and under `ℚ`-scaling is closed under `exp`. -/
theorem exp_mem
    {R S : Type*} [Monoid R] [SMul ℚ R] [MulAction R 𝔸] [Algebra ℚ 𝔸] [IsScalarTower ℚ R 𝔸]
    [SetLike S 𝔸] [SubsemiringClass S 𝔸] [SMulMemClass S R 𝔸] {s : S}
    (h_closed : IsClosed (s : Set 𝔸)) {x : 𝔸} (h : x ∈ s) :
    exp x ∈ s := by
  have := SMulMemClass.ofIsScalarTower S ℚ R 𝔸
  rw [exp_eq_tsum ℚ]
  exact tsum_mem h_closed fun i => SMulMemClass.smul_mem _ <| pow_mem h _

variable (𝕂)

omit [IsTopologicalRing 𝔸] in
@[aesop safe apply]
theorem _root_.IsSelfAdjoint.exp [T2Space 𝔸] [StarRing 𝔸] [ContinuousStar 𝔸] {x : 𝔸}
    (h : IsSelfAdjoint x) : IsSelfAdjoint (exp x) :=
  (star_exp x).trans <| h.symm ▸ rfl

theorem _root_.Commute.exp_right [T2Space 𝔸] {x y : 𝔸} (h : Commute x y) :
    Commute x (exp y) := by
  let _ := (HasExp.defined y).choose
  rw [exp_eq_tsum ℚ]
  exact Commute.tsum_right x (hf := ((HasExp.defined y).hasUniqueSum ℚ).summable)
    fun n => (h.pow_right n).smul_right _

theorem _root_.Commute.exp_left [T2Space 𝔸] {x y : 𝔸} (h : Commute x y) :
    Commute (exp x) y :=
  h.symm.exp_right.symm

theorem _root_.Commute.exp [T2Space 𝔸] {x y : 𝔸} (h : Commute x y) :
    Commute (exp x) (exp y) :=
  h.exp_left.exp_right

end TopologicalAlgebra

section TopologicalDivisionAlgebra

variable {𝕂 𝔸 : Type*} [Field 𝕂] [CharZero 𝕂] [DivisionRing 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
  [IsTopologicalRing 𝔸]

theorem expSeries_apply_eq_div (x : 𝔸) (n : ℕ) :
    let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
    (expSeries 𝕂 𝔸 n fun _ => x) = x ^ n / (n ! : 𝔸) := by
  let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
  rw [div_eq_mul_inv₀, ← (Nat.cast_commute n ! (x ^ n)).inv_left₀.eq, ← smul_eq_mul,
    expSeries_apply_eq, inv_natCast_smul_eq 𝕂 𝔸]

theorem expSeries_apply_eq_div' (x : 𝔸) :
    let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
    (fun n => expSeries 𝕂 𝔸 n fun _ => x) = fun n => x ^ n / (n ! : 𝔸) :=
  funext (expSeries_apply_eq_div x)

theorem expSeries_sum_eq_div (x : 𝔸) (h : ExpDefined x) :
    let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
    (expSeries 𝕂 𝔸).sum x (by rw [expSeries_apply_eq']; exact h.hasUniqueSum 𝕂) =
      tsum (fun n : ℕ ↦ x ^ n / (n ! : 𝔸)) (SummationFilter.unconditional ℕ)
        (by rw [← expSeries_apply_eq_div' (𝕂 := 𝕂), expSeries_apply_eq']
            exact h.hasUniqueSum 𝕂) :=
  tsum_congr (expSeries_apply_eq_div x)

theorem exp_eq_tsum_div [CharZero 𝔸] [HasExp 𝔸] :
    exp = fun x : 𝔸 ↦ tsum (fun n : ℕ ↦ x ^ n / (n ! : 𝔸)) (SummationFilter.unconditional ℕ)
      (by rw [← expSeries_apply_eq_div' (𝕂 := ℚ), expSeries_apply_eq']
          exact (HasExp.defined x).hasUniqueSum ℚ) := by
  rw [exp_eq_expSeries_sum ℚ]
  exact funext fun x ↦ expSeries_sum_eq_div (𝕂 := ℚ) x (HasExp.defined x)

end TopologicalDivisionAlgebra

section Normed

section AnyFieldAnyAlgebra

variable {𝕂 𝔸 𝔹 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
variable [NormedRing 𝔸] [NormedRing 𝔹] [NormedAlgebra 𝕂 𝔸]

theorem norm_expSeries_summable_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    Summable fun n => ‖expSeries 𝕂 𝔸 n fun _ => x‖ :=
  (expSeries 𝕂 𝔸).summable_norm_apply hx

theorem norm_expSeries_summable_of_mem_ball' (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    Summable fun n => ‖(n !⁻¹ : 𝕂) • x ^ n‖ := by
  change Summable (norm ∘ _)
  rw [← expSeries_apply_eq']
  exact norm_expSeries_summable_of_mem_ball x hx

/-- A continuous ring homomorphism transports convergence and the value of the exponential. -/
theorem hasSum_map_expAt [Algebra 𝕂 𝔹] {F} [FunLike F 𝔸 𝔹] [RingHomClass F 𝔸 𝔹]
    (f : F) (hf : Continuous f) (x : 𝔸) (hx : ExpDefined x) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • f x ^ n) (f (expAt x hx)) := by
  refine ((expAt_hasSum 𝕂 x hx).map f hf).congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [map_inv_natCast_smul f 𝕂 𝕂 (n !) (x ^ n)
    (hR := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit)
    (hS := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit), map_pow]

variable (𝕂) in
theorem ExpDefined.map [Algebra 𝕂 𝔹] {F} [FunLike F 𝔸 𝔹] [RingHomClass F 𝔸 𝔹]
    {x : 𝔸} (hx : ExpDefined x) (f : F) (hf : Continuous f) : ExpDefined (f x) :=
  (expDefined_iff 𝕂 _).mpr (hasSum_map_expAt (𝕂 := 𝕂) f hf x hx).hasUniqueSum

variable (𝕂) in
theorem map_expAt [Algebra 𝕂 𝔹] {F} [FunLike F 𝔸 𝔹] [RingHomClass F 𝔸 𝔹]
    (f : F) (hf : Continuous f) (x : 𝔸) (hx : ExpDefined x) :
    f (expAt x hx) = expAt (f x) (hx.map 𝕂 f hf) :=
  (hasSum_map_expAt (𝕂 := 𝕂) f hf x hx).unique (expAt_hasSum 𝕂 _ (hx.map 𝕂 f hf))

section CompleteAlgebra

variable [CompleteSpace 𝔸]

theorem expSeries_summable_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    Summable fun n => expSeries 𝕂 𝔸 n fun _ => x :=
  (norm_expSeries_summable_of_mem_ball x hx).of_norm

theorem expSeries_summable_of_mem_ball' (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    Summable fun n => (n !⁻¹ : 𝕂) • x ^ n :=
  (norm_expSeries_summable_of_mem_ball' x hx).of_norm

/-- Membership in the convergence ball is sufficient for the pointwise exponential. -/
theorem expDefined_of_mem_ball {x : 𝔸} (hx : x ∈ Metric.eball 0 (expSeries 𝕂 𝔸).radius) :
    ExpDefined x :=
  (expDefined_iff 𝕂 x).mpr (expSeries_summable_of_mem_ball' x hx).hasUniqueSum

theorem expSeries_hasSum_expAt_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    HasSum (fun n => expSeries 𝕂 𝔸 n fun _ => x) (expAt x (expDefined_of_mem_ball hx)) := by
  rw [expSeries_apply_eq']
  exact expAt_hasSum 𝕂 x (expDefined_of_mem_ball hx)

/-- The Cauchy product proves convergence at a sum of commuting arguments, even when
the radius estimate alone does not put their sum in the ball. -/
theorem hasSum_exp_add_of_commute_of_mem_ball {x y : 𝔸} (hxy : Commute x y)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius)
    (hy : y ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • (x + y) ^ n)
      (expAt x (expDefined_of_mem_ball hx) * expAt y (expDefined_of_mem_ball hy)) := by
  have hx' := norm_expSeries_summable_of_mem_ball' x hx
  have hy' := norm_expSeries_summable_of_mem_ball' y hy
  rw [← (expAt_hasSum 𝕂 x (expDefined_of_mem_ball hx)).tsum_eq,
    ← (expAt_hasSum 𝕂 y (expDefined_of_mem_ball hy)).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx' hy']
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hx' hy').of_norm.hasSum.congr_fun
    fun n ↦ ?_
  rw [hxy.add_pow' _, Finset.smul_sum]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Nat.cast_smul_eq_nsmul 𝕂, smul_smul, smul_mul_smul_comm, ← Finset.mem_antidiagonal.mp hkl,
    Nat.cast_add_choose, Finset.mem_antidiagonal.mp hkl]
  field_simp [n.factorial_ne_zero]

theorem expDefined_add_of_commute_of_mem_ball {x y : 𝔸} (hxy : Commute x y)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius)
    (hy : y ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) : ExpDefined (x + y) :=
  (expDefined_iff 𝕂 _).mpr (hasSum_exp_add_of_commute_of_mem_ball hxy hx hy).hasUniqueSum

theorem expAt_add_of_commute_of_mem_ball {x y : 𝔸} (hxy : Commute x y)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius)
    (hy : y ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    expAt (x + y) (expDefined_add_of_commute_of_mem_ball hxy hx hy) =
      expAt x (expDefined_of_mem_ball hx) * expAt y (expDefined_of_mem_ball hy) :=
  (expAt_hasSum 𝕂 _ (expDefined_add_of_commute_of_mem_ball hxy hx hy)).unique
    (hasSum_exp_add_of_commute_of_mem_ball hxy hx hy)

theorem expDefined_neg_of_mem_ball {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) : ExpDefined (-x) :=
  expDefined_of_mem_ball (𝕂 := 𝕂) (by simpa only [mem_eball_zero_iff, enorm_neg] using hx)

/-- On the convergence ball, the exponential at `-x` is a two-sided inverse. -/
@[instance_reducible]
noncomputable def invertibleExpAtOfMemBall {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    Invertible (expAt x (expDefined_of_mem_ball hx)) where
  invOf := expAt (-x) (expDefined_neg_of_mem_ball hx)
  invOf_mul_self := by
    have hnx : -x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius := by
      simpa only [mem_eball_zero_iff, enorm_neg] using hx
    exact (expAt_add_of_commute_of_mem_ball (Commute.refl x).neg_left hnx hx).symm.trans
      (expAt_of_eq_zero _ (neg_add_cancel x))
  mul_invOf_self := by
    have hnx : -x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius := by
      simpa only [mem_eball_zero_iff, enorm_neg] using hx
    exact (expAt_add_of_commute_of_mem_ball (Commute.refl x).neg_right hx hnx).symm.trans
      (expAt_of_eq_zero _ (add_neg_cancel x))

theorem isUnit_expAt_of_mem_ball {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    IsUnit (expAt x (expDefined_of_mem_ball hx)) :=
  @isUnit_of_invertible _ _ _ (invertibleExpAtOfMemBall hx)

theorem invOf_expAt_of_mem_ball {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius)
    [Invertible (expAt x (expDefined_of_mem_ball hx))] :
    ⅟(expAt x (expDefined_of_mem_ball hx)) = expAt (-x) (expDefined_neg_of_mem_ball hx) := by
  let := invertibleExpAtOfMemBall hx
  convert! (rfl : ⅟(expAt x (expDefined_of_mem_ball hx)) = _)

/-- Local inversion requires only convergence on the specified ball. -/
theorem expAt_neg_of_mem_ball {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    expAt (-x) (expDefined_neg_of_mem_ball hx) =
      Checked.inv (expAt x (expDefined_of_mem_ball hx)) (isUnit_expAt_of_mem_ball hx) := by
  let _ := invertibleExpAtOfMemBall hx
  exact invOf_eq_right_inv (mul_inv_cancel₀ (ha := isUnit_expAt_of_mem_ball hx))

variable [HasExp 𝔸]

theorem expSeries_hasSum_exp_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    HasSum (fun n => expSeries 𝕂 𝔸 n fun _ => x) (exp x) :=
  expSeries_hasSum_expAt_of_mem_ball x hx

theorem expSeries_hasSum_exp_of_mem_ball' (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    HasSum (fun n => (n !⁻¹ : 𝕂) • x ^ n) (exp x) :=
  expAt_hasSum 𝕂 x (expDefined_of_mem_ball hx)

theorem hasFPowerSeriesOnBall_exp_of_radius_pos (h : 0 < (expSeries 𝕂 𝔸).radius) :
    HasFPowerSeriesOnBall exp (expSeries 𝕂 𝔸) 0 (expSeries 𝕂 𝔸).radius :=
  (expSeries 𝕂 𝔸).hasFPowerSeriesOnBall h expSeries_hasSum_exp_of_mem_ball

theorem hasFPowerSeriesAt_exp_zero_of_radius_pos (h : 0 < (expSeries 𝕂 𝔸).radius) :
    HasFPowerSeriesAt exp (expSeries 𝕂 𝔸) 0 :=
  (hasFPowerSeriesOnBall_exp_of_radius_pos h).hasFPowerSeriesAt

theorem continuousOn_exp :
    ContinuousOn (exp : 𝔸 → 𝔸) (Metric.eball 0 (expSeries 𝕂 𝔸).radius) :=
  FormalMultilinearSeries.continuousOn (p := expSeries 𝕂 𝔸) expSeries_hasSum_exp_of_mem_ball

theorem analyticAt_exp_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) : AnalyticAt 𝕂 exp x :=
  (hasFPowerSeriesOnBall_exp_of_radius_pos hx.pos).analyticAt_of_mem hx

/-- In a Banach-algebra `𝔸` over a normed field `𝕂` of characteristic zero, if `x` and `y` are
in the disk of convergence and commute, then
`NormedSpace.exp (x + y) = (NormedSpace.exp x) * (NormedSpace.exp y)`. -/
theorem exp_add_of_commute_of_mem_ball {x y : 𝔸} (hxy : Commute x y)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius)
    (hy : y ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) : exp (x + y) = exp x * exp y :=
  expAt_add_of_commute_of_mem_ball hxy hx hy

/-- `NormedSpace.exp x` has explicit two-sided inverse `NormedSpace.exp (-x)`. -/
@[instance_reducible]
noncomputable def invertibleExpOfMemBall {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) : Invertible (exp x) :=
  invertibleExpAtOfMemBall hx

theorem isUnit_exp_of_mem_ball {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) : IsUnit (exp x) :=
  isUnit_expAt_of_mem_ball hx

theorem invOf_exp_of_mem_ball {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) [Invertible (exp x)] :
    ⅟(exp x) = exp (-x) := by
  let _ : Invertible (expAt x (expDefined_of_mem_ball hx)) := ‹Invertible (exp x)›
  exact invOf_expAt_of_mem_ball hx

variable (𝕂) in
/-- On its convergence ball, the exponential of `-x` is the inverse of the unit `exp x`. -/
theorem exp_neg_of_mem_ball {x : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    exp (-x) = Checked.inv (exp x) (isUnit_exp_of_mem_ball hx) :=
  expAt_neg_of_mem_ball hx

/-- Any continuous ring homomorphism commutes with `NormedSpace.exp`. -/
theorem map_exp_of_mem_ball [Algebra 𝕂 𝔹] [HasExp 𝔹] {F} [FunLike F 𝔸 𝔹] [RingHomClass F 𝔸 𝔹]
    (f : F) (hf : Continuous f) (x : 𝔸) (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    f (exp x) = exp (f x) :=
  map_expAt 𝕂 f hf x (expDefined_of_mem_ball hx)

end CompleteAlgebra

theorem algebraMap_exp_comm_of_mem_ball [CompleteSpace 𝕂] [HasExp 𝕂] [HasExp 𝔸] (x : 𝕂)
    (hx : x ∈ Metric.eball (0 : 𝕂) (expSeries 𝕂 𝕂).radius) :
    algebraMap 𝕂 𝔸 (exp x) = exp (algebraMap 𝕂 𝔸 x) :=
  map_exp_of_mem_ball (algebraMap _ _) (algebraMapCLM _ _).continuous _ hx

end AnyFieldAnyAlgebra

section AnyFieldDivisionAlgebra

variable {𝕂 𝔸 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
  [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸]

variable (𝕂)

theorem norm_expSeries_div_summable_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
    Summable fun n => ‖x ^ n / (n ! : 𝔸)‖ := by
  let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
  change Summable (norm ∘ _)
  rw [← expSeries_apply_eq_div' (𝕂 := 𝕂) x]
  exact norm_expSeries_summable_of_mem_ball x hx

theorem expSeries_div_summable_of_mem_ball [CompleteSpace 𝔸] (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
    Summable fun n => x ^ n / (n ! : 𝔸) :=
  (norm_expSeries_div_summable_of_mem_ball 𝕂 x hx).of_norm

theorem expSeries_div_hasSum_exp_of_mem_ball [CompleteSpace 𝔸] [HasExp 𝔸] (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
    HasSum (fun n => x ^ n / (n ! : 𝔸)) (exp x) := by
  let _ : CharZero 𝔸 := Algebra.charZero_of_charZero 𝕂 𝔸
  rw [← expSeries_apply_eq_div' (𝕂 := 𝕂) x]
  exact expSeries_hasSum_exp_of_mem_ball x hx


end AnyFieldDivisionAlgebra

section AnyFieldCommAlgebra

variable {𝕂 𝔸 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
  [NormedCommRing 𝔸] [NormedAlgebra 𝕂 𝔸]
  [CompleteSpace 𝔸]

theorem expAt_add_of_mem_ball {x y : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius)
    (hy : y ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) :
    expAt (x + y) (expDefined_add_of_commute_of_mem_ball (Commute.all x y) hx hy) =
      expAt x (expDefined_of_mem_ball hx) * expAt y (expDefined_of_mem_ball hy) :=
  expAt_add_of_commute_of_mem_ball (Commute.all x y) hx hy

/-- In a commutative Banach-algebra `𝔸` over a normed field `𝕂` of characteristic zero,
`NormedSpace.exp (x+y) = (NormedSpace.exp x) * (NormedSpace.exp y)`
for all `x`, `y` in the disk of convergence. -/
theorem exp_add_of_mem_ball [HasExp 𝔸] {x y : 𝔸}
    (hx : x ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius)
    (hy : y ∈ Metric.eball (0 : 𝔸) (expSeries 𝕂 𝔸).radius) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (Commute.all x y) hx hy

end AnyFieldCommAlgebra

section AnyAlgebra

variable (𝕂 𝔸 : Type*) [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
variable [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- In a normed algebra `𝔸` over `𝕂 = ℝ` or `𝕂 = ℂ`, the series defining the exponential map
has an infinite radius of convergence. -/
theorem expSeries_radius_eq_top : (expSeries 𝕂 𝔸).radius = ∞ := by
  have {n : ℕ} : (Nat.factorial n : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply expSeries_eq_ofScalars 𝕂 𝔸 ▸
    ofScalars_radius_eq_top_of_tendsto 𝔸 _ (Eventually.of_forall fun n => ?_)
  · have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕂)).norm.comp
      (tendsto_comap : Tendsto (Subtype.val :
        {n : ℕ // ‖(n !⁻¹ : 𝕂)‖ ≠ 0} → ℕ) _ atTop)
    simp only [norm_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [← norm_div _ _ (hb := (norm_ne_zero_iff.mp n.2).isUnit), inv_div_inv₀]
    simp only [Nat.factorial_succ, Nat.cast_mul,
      div_mul_cancel_right₀, Nat.cast_add, Nat.cast_one, one_div₀, Function.comp_def]
  · simp

theorem expSeries_radius_pos : 0 < (expSeries 𝕂 𝔸).radius := by
  rw [expSeries_radius_eq_top]
  exact WithTop.top_pos

variable {𝕂 𝔸}

theorem norm_expSeries_summable (x : 𝔸) : Summable fun n => ‖expSeries 𝕂 𝔸 n fun _ => x‖ :=
  norm_expSeries_summable_of_mem_ball x ((expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top _ _)

theorem norm_expSeries_summable' (x : 𝔸) : Summable fun n => ‖(n !⁻¹ : 𝕂) • x ^ n‖ :=
  norm_expSeries_summable_of_mem_ball' x ((expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top _ _)

theorem algebraMap_exp_comm [CompleteSpace 𝕂] [HasExp 𝕂] [HasExp 𝔸] (x : 𝕂) :
    algebraMap 𝕂 𝔸 (exp x) = exp (algebraMap 𝕂 𝔸 x) :=
  algebraMap_exp_comm_of_mem_ball x <| (expSeries_radius_eq_top 𝕂 𝕂).symm ▸ edist_lt_top _ _

variable [CompleteSpace 𝔸]

theorem expSeries_summable (x : 𝔸) : Summable fun n => expSeries 𝕂 𝔸 n fun _ => x :=
  (norm_expSeries_summable x).of_norm

theorem expSeries_summable' (x : 𝔸) : Summable fun n => (n !⁻¹ : 𝕂) • x ^ n :=
  (norm_expSeries_summable' x).of_norm

/-- Completeness and an archimedean scalar field give global convergence. -/
theorem hasExp_of_complete (𝕂 : Type*) [NontriviallyNormedField 𝕂] [CharZero 𝕂]
    [ContinuousSMul ℚ 𝕂] [NormedAlgebra 𝕂 𝔸] : HasExp 𝔸 :=
  ⟨fun x ↦ (expDefined_iff 𝕂 x).mpr (expSeries_summable' (𝕂 := 𝕂) x).hasUniqueSum⟩

instance (priority := low) instHasExpRat [NormedAlgebra ℚ 𝔸] : HasExp 𝔸 :=
  hasExp_of_complete ℚ

instance (priority := low) instHasExpReal [NormedAlgebra ℝ 𝔸] : HasExp 𝔸 :=
  hasExp_of_complete ℝ

instance (priority := low) instHasExpComplex [NormedAlgebra ℂ 𝔸] : HasExp 𝔸 :=
  hasExp_of_complete ℂ

variable [HasExp 𝔸]

theorem expSeries_hasSum_exp (x : 𝔸) : HasSum (fun n => expSeries 𝕂 𝔸 n fun _ => x) (exp x) :=
  expSeries_hasSum_exp_of_mem_ball x ((expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top _ _)

theorem exp_series_hasSum_exp' (x : 𝔸) : HasSum (fun n => (n !⁻¹ : 𝕂) • x ^ n) (exp x) :=
  expSeries_hasSum_exp_of_mem_ball' x ((expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top _ _)

theorem exp_hasFPowerSeriesOnBall : HasFPowerSeriesOnBall exp (expSeries 𝕂 𝔸) 0 ∞ :=
  expSeries_radius_eq_top 𝕂 𝔸 ▸ hasFPowerSeriesOnBall_exp_of_radius_pos (expSeries_radius_pos _ _)

theorem exp_hasFPowerSeriesAt_zero : HasFPowerSeriesAt exp (expSeries 𝕂 𝔸) 0 :=
  exp_hasFPowerSeriesOnBall.hasFPowerSeriesAt

theorem exp_analytic (x : 𝔸) : AnalyticAt 𝕂 exp x :=
  analyticAt_exp_of_mem_ball x ((expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top _ _)

end AnyAlgebra

section Rat
variable {𝔸 𝔹 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [NormedRing 𝔹]

@[continuity, fun_prop]
theorem exp_continuous : Continuous (exp : 𝔸 → 𝔸) := by
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : 𝔸), ←
    expSeries_radius_eq_top ℚ 𝔸]
  exact continuousOn_exp

open Topology in
lemma _root_.Filter.Tendsto.exp {α : Type*} {l : Filter α} {f : α → 𝔸} {a : 𝔸}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun x => exp (f x)) l (𝓝 (exp a)) :=
  (exp_continuous.tendsto _).comp hf

/-- In a Banach-algebra `𝔸` over `𝕂 = ℝ` or `𝕂 = ℂ`, if `x` and `y` commute, then
`NormedSpace.exp (x+y) = (NormedSpace.exp x) * (NormedSpace.exp y)`. -/
theorem exp_add_of_commute {x y : 𝔸} (hxy : Commute x y) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball hxy ((expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _)

/-- `NormedSpace.exp x` has explicit two-sided inverse `NormedSpace.exp (-x)`. -/
@[instance_reducible]
noncomputable def invertibleExp (x : 𝔸) : Invertible (exp x) :=
  invertibleExpOfMemBall <| (expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _

theorem isUnit_exp (x : 𝔸) : IsUnit (exp x) :=
  isUnit_exp_of_mem_ball <| (expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _

theorem invOf_exp (x : 𝔸) [Invertible (exp x)] : ⅟(exp x) = exp (-x) :=
  invOf_exp_of_mem_ball <| (expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _

theorem exp_neg (x : 𝔸) : exp (-x) = Checked.inv (exp x) (isUnit_exp x) :=
  exp_neg_of_mem_ball ℚ <| (expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _

theorem exp_mem_unitary_of_mem_skewAdjoint [StarRing 𝔸] [ContinuousStar 𝔸] {x : 𝔸}
    (h : x ∈ skewAdjoint 𝔸) : exp x ∈ unitary 𝔸 := by
  rw [Unitary.mem_iff, star_exp, skewAdjoint.mem_iff.mp h, ←
    exp_add_of_commute (Commute.refl x).neg_left, ← exp_add_of_commute (Commute.refl x).neg_right,
    neg_add_cancel, add_neg_cancel, exp_zero, and_self_iff]

lemma _root_.SemiconjBy.exp_right {x a b : 𝔸} (h : SemiconjBy x a b) :
    SemiconjBy x (exp a) (exp b) := by
  rw [exp_eq_tsum ℚ]
  apply SemiconjBy.tsum_right x (expSeries_summable' _) (expSeries_summable' _)
  exact fun _ ↦ h.pow_right _ |>.smul_right _

lemma _root_.SemiconjBy.exp_neg_mul_mul_exp_eq_self {x a b : 𝔸} (h : SemiconjBy x a b) :
    exp (-b) * x * exp a = x := by
  let := invertibleExp b
  simpa [← invOf_exp, mul_assoc, invOf_mul_eq_iff_eq_mul_left] using! h.exp_right

set_option backward.isDefEq.respectTransparency false in
open scoped Function in -- required for scoped `on` notation
/-- In a Banach-algebra `𝔸` over `𝕂 = ℝ` or `𝕂 = ℂ`, if a family of elements `f i` mutually
commute then `NormedSpace.exp (∑ i, f i) = ∏ i, NormedSpace.exp (f i)`. -/
theorem exp_sum_of_commute {ι} (s : Finset ι) (f : ι → 𝔸)
    (h : (s : Set ι).Pairwise (Commute on f)) :
    exp (∑ i ∈ s, f i) =
      s.noncommProd (fun i => exp (f i)) fun _ hi _ hj _ => (h.forall₂ hi hj).exp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha, exp_add_of_commute,
      ih (h.mono <| Finset.subset_insert _ _)]
    refine Commute.sum_right _ _ _ fun i hi => ?_
    exact h.forall₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi)

theorem exp_nsmul (n : ℕ) (x : 𝔸) : exp (n • x) = exp x ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, exp_zero]
  | succ n ih => rw [succ_nsmul, pow_succ, exp_add_of_commute ((Commute.refl x).smul_left n), ih]

theorem exp_zsmul (z : ℤ) (x : 𝔸) :
    exp (z • x) = Checked.zpow (exp x) z (fun _ => isUnit_exp x) := by
  cases z with
  | ofNat n =>
      exact (congrArg exp (natCast_zsmul x n)).trans (exp_nsmul n x)
  | negSucc n =>
      rw [negSucc_zsmul, exp_neg]
      simp only [zpow_negSucc₀, exp_nsmul]

/-- Any continuous ring homomorphism commutes with `NormedSpace.exp`. -/
theorem map_exp [Algebra ℚ 𝔹] [HasExp 𝔹]
    {F} [FunLike F 𝔸 𝔹] [RingHomClass F 𝔸 𝔹] (f : F) (hf : Continuous f) (x : 𝔸) :
    f (exp x) = exp (f x) :=
  map_exp_of_mem_ball f hf x <| (expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _

theorem exp_smul {G} [Monoid G] [MulSemiringAction G 𝔸] [ContinuousConstSMul G 𝔸] (g : G) (x : 𝔸) :
    exp (g • x) = g • exp x :=
  (map_exp (MulSemiringAction.toRingHom G 𝔸 g) (continuous_const_smul g) x).symm

theorem exp_units_conj (y : 𝔸ˣ) (x : 𝔸) : exp (y * x * ↑y⁻¹ : 𝔸) = y * exp x * ↑y⁻¹ :=
  exp_smul (ConjAct.toConjAct y) x

theorem exp_units_conj' (y : 𝔸ˣ) (x : 𝔸) : exp (↑y⁻¹ * x * y) = ↑y⁻¹ * exp x * y :=
  exp_units_conj _ _

@[simp]
theorem _root_.Prod.fst_exp [NormedAlgebra ℚ 𝔹] [CompleteSpace 𝔹] (x : 𝔸 × 𝔹) :
    (exp x).fst = exp x.fst :=
  map_exp (RingHom.fst 𝔸 𝔹) continuous_fst x

@[simp]
theorem _root_.Prod.snd_exp [NormedAlgebra ℚ 𝔹] [CompleteSpace 𝔹] (x : 𝔸 × 𝔹) :
    (exp x).snd = exp x.snd :=
  map_exp (RingHom.snd 𝔸 𝔹) continuous_snd x

instance instHasExpPi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, TopologicalSpace (A i)]
    [∀ i, T2Space (A i)] [∀ i, HasExp (A i)] : HasExp (∀ i, A i) where
  defined x := by
    let _ : ∀ i, Algebra ℚ (A i) := fun i ↦ (HasExp.defined (x i)).choose
    apply (expDefined_iff ℚ x).mpr
    apply Summable.hasUniqueSum
    exact Pi.summable.mpr fun i ↦ by
      simpa only [Pi.smul_apply, Pi.pow_apply] using
        ((HasExp.defined (x i)).hasUniqueSum ℚ).summable

@[simp]
theorem _root_.Pi.coe_exp {ι : Type*} {𝔸 : ι → Type*} [Finite ι] [∀ i, NormedRing (𝔸 i)]
    [∀ i, NormedAlgebra ℚ (𝔸 i)] [∀ i, CompleteSpace (𝔸 i)] (x : ∀ i, 𝔸 i) (i : ι) :
    exp x i = exp (x i) :=
  let ⟨_⟩ := nonempty_fintype ι
  map_exp (Pi.evalRingHom 𝔸 i) (continuous_apply _) x

theorem _root_.Pi.exp_def {ι : Type*} {𝔸 : ι → Type*} [Finite ι] [∀ i, NormedRing (𝔸 i)]
    [∀ i, NormedAlgebra ℚ (𝔸 i)] [∀ i, CompleteSpace (𝔸 i)] (x : ∀ i, 𝔸 i) :
    exp x = fun i => exp (x i) :=
  funext <| Pi.coe_exp x

theorem _root_.Function.update_exp {ι : Type*} {𝔸 : ι → Type*} [Finite ι] [DecidableEq ι]
    [∀ i, NormedRing (𝔸 i)] [∀ i, NormedAlgebra ℚ (𝔸 i)] [∀ i, CompleteSpace (𝔸 i)] (x : ∀ i, 𝔸 i)
    (j : ι) (xj : 𝔸 j) :
    Function.update (exp x) j (exp xj) = exp (Function.update x j xj) := by
  ext i
  simp_rw [Pi.exp_def]
  exact (Function.apply_update (fun i => exp) x j xj i).symm

end Rat

section DivisionAlgebra

variable {𝔸 : Type*} [NormedDivisionRing 𝔸] [NormedAlgebra ℚ 𝔸]

local instance : CharZero 𝔸 := Algebra.charZero_of_charZero ℚ 𝔸

theorem norm_expSeries_div_summable (x : 𝔸) : Summable fun n => ‖x ^ n / (n ! : 𝔸)‖ :=
  norm_expSeries_div_summable_of_mem_ball ℚ x
    ((expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _)

variable [CompleteSpace 𝔸]

theorem expSeries_div_summable (x : 𝔸) : Summable fun n => x ^ n / (n ! : 𝔸) :=
  (norm_expSeries_div_summable x).of_norm

theorem expSeries_div_hasSum_exp (x : 𝔸) : HasSum (fun n => x ^ n / (n ! : 𝔸)) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball ℚ x ((expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _)



theorem exp_conj (y : 𝔸) (x : 𝔸) (hy : y ≠ 0) : exp (y * x * y⁻¹) = y * exp x * y⁻¹ :=
  exp_units_conj (Units.mk0 y hy) x

theorem exp_conj' (y : 𝔸) (x : 𝔸) (hy : y ≠ 0) : exp (y⁻¹ * x * y) = y⁻¹ * exp x * y :=
  exp_units_conj' (Units.mk0 y hy) x

end DivisionAlgebra

section CommAlgebra

variable {𝕂 𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- In a commutative Banach-algebra `𝔸` over `𝕂 = ℝ` or `𝕂 = ℂ`,
`NormedSpace.exp (x+y) = (NormedSpace.exp x) * (NormedSpace.exp y)`. -/
theorem exp_add {x y : 𝔸} : exp (x + y) = exp x * exp y :=
  exp_add_of_mem_ball ((expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℚ 𝔸).symm ▸ edist_lt_top _ _)

/-- A version of `NormedSpace.exp_sum_of_commute` for a commutative Banach-algebra. -/
theorem exp_sum {ι} (s : Finset ι) (f : ι → 𝔸) : exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) := by
  rw [exp_sum_of_commute, Finset.noncommProd_eq_prod]
  exact fun i _hi j _hj _ => Commute.all _ _

end CommAlgebra

end Normed

section ScalarTower

variable (𝕂 𝕂' 𝔸 : Type*) [Field 𝕂] [CharZero 𝕂] [Field 𝕂'] [CharZero 𝕂']
  [Ring 𝔸] [Algebra 𝕂 𝔸] [Algebra 𝕂' 𝔸]
  [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- Two characteristic-zero scalar fields acting on the same topological ring define the same
`expSeries` on that ring. -/
theorem expSeries_eq_expSeries (n : ℕ) (x : 𝔸) :
    (expSeries 𝕂 𝔸 n fun _ => x) = expSeries 𝕂' 𝔸 n fun _ => x := by
  rw [expSeries_apply_eq, expSeries_apply_eq]
  exact inv_natCast_smul_eq 𝕂 𝕂' (n !) (x ^ n)
    (hR := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit)
    (hS := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit)

/-- A version of `Complex.ofReal_exp` for `NormedSpace.exp` instead of `Complex.exp` -/
@[simp, norm_cast]
theorem ofReal_exp_ℝ_ℝ (r : ℝ) : ↑(exp r) = exp (r : ℂ) :=
  map_exp (algebraMap ℝ ℂ) (continuous_algebraMap _ _) r

end ScalarTower

end NormedSpace
