/-
Copyright (c) 2024 Frédéric Dupuis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frédéric Dupuis
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
# The exponential and logarithm based on the continuous functional calculus

This file defines the logarithm via the continuous functional calculus (CFC) and builds its API.
This allows one to take logs of matrices, operators, elements of a C⋆-algebra, etc.

It also shows that exponentials defined via the continuous functional calculus are equal to
`NormedSpace.exp` (defined via power series) whenever the former are not junk values.

## Main declarations

+ `CFC.log`: the real log function based on the CFC, i.e. `cfc Real.log`
+ `CFC.exp_eq_normedSpace_exp`: exponentials based on the CFC are equal to exponentials based
  on power series.
+ `CFC.expDefined` and `CFC.exp_eq_normedSpace_expAt` give the pointwise version even in
  incomplete algebras. The continuous functional calculus transports convergence from the
  algebra of continuous functions on the spectrum.
+ `CFC.log_expAt` and `CFC.expAt_log` give the inverse identities on their respective domains.

## Implementation notes

Since `cfc Real.exp` and `cfc Complex.exp` are strictly less general than `NormedSpace.exp`
(defined via power series), we only give minimal API for these here in order to relate
`NormedSpace.exp` to functions defined via the CFC. In particular, we don't give separate
definitions for them.

## TODO

+ Show that `log (a * b) = log a + log b` whenever `a` and `b` commute (and the same for indexed
  products).
+ Relate `CFC.log` to `rpow`, `zpow`, `sqrt`, `inv`.
-/

@[expose] public section

open NormedSpace

section general_exponential
variable {𝕜 : Type*} {α : Type*} [RCLike 𝕜] [TopologicalSpace α] [CompactSpace α]

lemma NormedSpace.exp_continuousMap_eq (f : C(α, 𝕜)) :
    exp f = (⟨exp ∘ f, exp_continuous.comp f.continuous⟩ : C(α, 𝕜)) := by
  ext a
  simp_rw [NormedSpace.exp_eq_expSeries_sum (𝔸 := C(α, 𝕜)) 𝕜, FormalMultilinearSeries.sum]
  have h_sum := NormedSpace.expSeries_summable (𝕂 := 𝕜) f
  simp_rw [← ContinuousMap.tsum_apply h_sum a, NormedSpace.expSeries_apply_eq]
  simp [NormedSpace.exp_eq_tsum 𝕜]

end general_exponential

namespace CFC
section RCLikeNormed

variable {𝕜 : Type*} {A : Type*} [RCLike 𝕜] {p : A → Prop} [NormedRing A]
  [StarRing A] [NormedAlgebra 𝕜 A] [ContinuousFunctionalCalculus 𝕜 A p]

open scoped ContinuousFunctionalCalculus in
/-- Apply the continuous functional calculus homomorphism to the convergent exponential
series of the coordinate function on the spectrum. -/
lemma expSeries_hasSum {a : A} (ha : p a) :
    HasSum (fun n ↦ expSeries 𝕜 A n fun _ ↦ a) (cfc (exp : 𝕜 → 𝕜) a) := by
  have h := hasSum_map_expAt (𝕂 := 𝕜) (cfcHom ha) (cfcHom_continuous (R := 𝕜) ha)
    ((ContinuousMap.id 𝕜).restrict (spectrum 𝕜 a)) (HasExp.defined _)
  rw [cfcHom_id, ← exp_eq_expAt, exp_continuousMap_eq] at h
  rw [expSeries_apply_eq', cfc_apply exp a ha exp_continuous.continuousOn]
  exact h

include 𝕜 in
lemma expDefined {a : A} (ha : p a) : ExpDefined a := by
  apply (expDefined_iff 𝕜 a).mpr
  rw [← expSeries_apply_eq']
  exact (expSeries_hasSum (𝕜 := 𝕜) ha).hasUniqueSum

lemma exp_eq_normedSpace_expAt {a : A} (ha : p a := by cfc_tac) :
    cfc (exp : 𝕜 → 𝕜) a = expAt a (expDefined (𝕜 := 𝕜) ha) := by
  have hs := expSeries_hasSum (𝕜 := 𝕜) ha
  rw [expSeries_apply_eq'] at hs
  exact hs.unique (expAt_hasSum 𝕜 a (expDefined (𝕜 := 𝕜) ha))

lemma exp_eq_normedSpace_exp [HasExp A] {a : A} (ha : p a := by cfc_tac) :
    cfc (exp : 𝕜 → 𝕜) a = exp a :=
  exp_eq_normedSpace_expAt ha

end RCLikeNormed

section RealNormed

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

lemma real_exp_eq_normedSpace_expAt {a : A} (ha : IsSelfAdjoint a := by cfc_tac) :
    cfc Real.exp a = expAt a (expDefined (𝕜 := ℝ) ha) :=
  Real.exp_eq_exp_ℝ ▸ exp_eq_normedSpace_expAt ha

lemma real_exp_eq_normedSpace_exp [HasExp A] {a : A} (ha : IsSelfAdjoint a := by cfc_tac) :
    cfc Real.exp a = exp a :=
  Real.exp_eq_exp_ℝ ▸ exp_eq_normedSpace_exp ha

lemma _root_.IsSelfAdjoint.expAt_nonneg
    [PartialOrder A] [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a) :
    0 ≤ expAt a (expDefined (𝕜 := ℝ) ha) := by
  rw [← real_exp_eq_normedSpace_expAt ha]
  exact cfc_nonneg fun x _ => Real.exp_nonneg x

@[aesop safe apply (rule_sets := [CStarAlgebra])]
lemma _root_.IsSelfAdjoint.exp_nonneg [HasExp A]
    [PartialOrder A] [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a) :
    0 ≤ exp a :=
  ha.expAt_nonneg

end RealNormed

section ComplexNormed

variable {A : Type*} {p : A → Prop} [NormedRing A] [StarRing A]
  [NormedAlgebra ℂ A] [ContinuousFunctionalCalculus ℂ A p]

lemma complex_exp_eq_normedSpace_expAt {a : A} (ha : p a := by cfc_tac) :
    cfc Complex.exp a = expAt a (expDefined (𝕜 := ℂ) ha) :=
  Complex.exp_eq_exp_ℂ ▸ exp_eq_normedSpace_expAt ha

lemma complex_exp_eq_normedSpace_exp [HasExp A] {a : A} (ha : p a := by cfc_tac) :
    cfc Complex.exp a = exp a :=
  Complex.exp_eq_exp_ℂ ▸ exp_eq_normedSpace_exp ha

end ComplexNormed


section real_log

open scoped ComplexOrder

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- The real logarithm, defined via the continuous functional calculus. This can be used on
matrices, operators on a Hilbert space, elements of a C⋆-algebra, etc. -/
noncomputable def log (a : A) : A := cfc Real.log a

@[simp, grind =>]
protected lemma _root_.IsSelfAdjoint.log {a : A} : IsSelfAdjoint (log a) := cfc_predicate _ a

@[simp, grind =] lemma log_zero : log (0 : A) = 0 := by simp [log]

@[simp, grind =] lemma log_one : log (1 : A) = 0 := by simp [log]

@[simp, grind =]
lemma log_algebraMap {r : ℝ} : log (algebraMap ℝ A r) = algebraMap ℝ A (Real.log r) := by
  simp [log]

lemma log_smul {r : ℝ} (a : A) (ha₂ : ∀ x ∈ spectrum ℝ a, x ≠ 0) (hr : r ≠ 0)
    (ha₁ : IsSelfAdjoint a := by cfc_tac) :
    log (r • a) = algebraMap ℝ A (Real.log r) + log a := by
  rw [log, ← cfc_smul_id (R := ℝ) r a, ← cfc_comp Real.log (r • ·) a, log]
  calc
    _ = cfc (fun z => Real.log r + Real.log z) a :=
      cfc_congr (Real.log_mul hr <| ha₂ · ·)
    _ = _ := by rw [cfc_const_add _ _ _]

@[grind =]
lemma log_smul' [PartialOrder A] [StarOrderedRing A] [NonnegSpectrumClass ℝ A] {r : ℝ} (a : A)
    (hr : 0 < r) (ha : IsStrictlyPositive a := by cfc_tac) :
    log (r • a) = algebraMap ℝ A (Real.log r) + log a := by
  grind [log_smul]

lemma log_pow (n : ℕ) (a : A) (ha₂ : ∀ x ∈ spectrum ℝ a, x ≠ 0)
    (ha₁ : IsSelfAdjoint a := by cfc_tac) : log (a ^ n) = n • log a := by
  have ha₂' : ContinuousOn Real.log (spectrum ℝ a) := by fun_prop
  have ha₂'' : ContinuousOn Real.log ((· ^ n) '' spectrum ℝ a) := by fun_prop (disch := aesop)
  rw [log, ← cfc_pow_id (R := ℝ) a n ha₁, ← cfc_comp' Real.log (· ^ n) a ha₂'', log]
  simp_rw [Real.log_pow, ← Nat.cast_smul_eq_nsmul ℝ n, cfc_const_mul (n : ℝ) Real.log a ha₂']

@[grind =]
lemma log_pow' [PartialOrder A] [StarOrderedRing A] [NonnegSpectrumClass ℝ A] (n : ℕ) (a : A)
    (ha : IsStrictlyPositive a := by cfc_tac) :
    log (a ^ n) = n • log a := by
  grind [log_pow]

lemma log_expAt (a : A) (ha : IsSelfAdjoint a := by cfc_tac) :
    log (expAt a (expDefined (𝕜 := ℝ) ha)) = a := by
  have hcont : ContinuousOn Real.log (Real.exp '' spectrum ℝ a) := by fun_prop (disch := simp)
  rw [log, ← real_exp_eq_normedSpace_expAt ha, ← cfc_comp' Real.log Real.exp a hcont]
  simp [cfc_id' (R := ℝ) a]

@[grind =]
lemma log_exp [HasExp A] (a : A) (ha : IsSelfAdjoint a := by cfc_tac) : log (exp a) = a :=
  log_expAt a ha

lemma expAt_log [PartialOrder A] [StarOrderedRing A] [NonnegSpectrumClass ℝ A] (a : A)
    (ha : IsStrictlyPositive a := by cfc_tac) :
    expAt (log a) (expDefined (𝕜 := ℝ) IsSelfAdjoint.log) = a := by
  have ha₂ : ∀ x ∈ spectrum ℝ a, x ≠ 0 := by grind
  rw [← real_exp_eq_normedSpace_expAt .log, log, ← cfc_comp' Real.exp Real.log a (by fun_prop)]
  conv_rhs => rw [← cfc_id (R := ℝ) a]
  congr! 1 with x hx
  grind [Real.exp_log]

@[grind =]
lemma exp_log [HasExp A] [PartialOrder A] [StarOrderedRing A] [NonnegSpectrumClass ℝ A] (a : A)
    (ha : IsStrictlyPositive a := by cfc_tac) : exp (log a) = a :=
  expAt_log a ha

lemma continuousOn_log {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [ContinuousStar A] [CompleteSpace A] :
    ContinuousOn log {a : A | IsSelfAdjoint a ∧ IsUnit a} :=
  continuousOn_id.cfc_of_mem_nhdsSet _ (s := {0}ᶜ) <| by
    simpa using fun _ _ ↦ spectrum.zero_notMem ℝ

end real_log
end CFC
