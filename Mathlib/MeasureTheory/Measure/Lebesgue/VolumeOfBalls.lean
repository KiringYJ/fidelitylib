/-
Copyright (c) 2023 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Volume of balls

Let `E` be a finite-dimensional normed `ℝ`-vector space equipped with a Haar measure `μ`. We
prove that
`μ (Metric.ball 0 1) = (∫ (x : E), Real.exp (- ‖x‖ ^ p) ∂μ) / Real.Gamma (finrank ℝ E / p + 1)`
for any real number `p` with `0 < p`, see `MeasureTheory.measure_unitBall_eq_integral_div_gamma`. We
also prove the corresponding result to compute `μ {x : E | g x < 1}` where `g : E → ℝ` is a function
defining a norm on `E`, see `MeasureTheory.measure_lt_one_eq_integral_div_gamma`.

Using these formulas, we compute the volume of the unit balls in several cases.

* `MeasureTheory.volume_sum_rpow_lt` / `MeasureTheory.volume_sum_rpow_le`: volume of the open and
  closed balls for the norm `Lp` over a real finite-dimensional vector space with `1 ≤ p`. These
  are computed as `volume {x : ι → ℝ | (∑ i, |x i| ^ p) ^ (1 / p) < r}` and
  `volume {x : ι → ℝ | (∑ i, |x i| ^ p) ^ (1 / p) ≤ r}` since the spaces `PiLp` do not have a
  `MeasureSpace` instance.

* `Complex.volume_sum_rpow_lt_one` / `Complex.volume_sum_rpow_lt`: same as above but for complex
  finite-dimensional vector space.

* `EuclideanSpace.volume_ball` / `EuclideanSpace.volume_closedBall` : volume of open and closed
  balls in a finite-dimensional Euclidean space.

* `InnerProductSpace.volume_ball` / `InnerProductSpace.volume_closedBall`: volume of open and closed
  balls in a finite-dimensional real inner product space.

* `Complex.volume_ball` / `Complex.volume_closedBall`: volume of open and closed balls in `ℂ`.
-/

public section

section general_case

open MeasureTheory MeasureTheory.Measure Module ENNReal

/-- Integration of the radial weight `exp (-‖x‖ ^ p)`, including the zero-dimensional case. -/
theorem MeasureTheory.hasBochnerIntegral_exp_neg_norm_rpow {E : Type*} {p : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [SigmaAlgebra E]
    [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] (hp : 0 < p) :
    HasBochnerIntegral (fun x : E ↦ Real.exp (-‖x‖ ^ p))
      (μ.real (Metric.ball 0 1) * Real.Gamma ((finrank ℝ E : ℝ) / p + 1)
        (Real.Gamma_regular_of_pos (by positivity))) μ := by
  obtain hE | hE := subsingleton_or_nontrivial E
  · have : IsFiniteMeasure μ := by
      constructor
      rw [Set.univ_nonempty.eq_zero]
      exact measure_singleton_lt_top
    rw [(Metric.nonempty_ball.mpr zero_lt_one).eq_zero, ← Set.univ_nonempty.eq_zero]
    simp only [finrank_zero_of_subsingleton, Nat.cast_zero, zero_div, zero_add,
      Real.Gamma_one, mul_one]
    have he := hasBochnerIntegral_const (μ := μ) (1 : ℝ)
    rw [smul_eq_mul, mul_one] at he
    refine he.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Subsingleton.elim x (0 : E), norm_zero, Real.zero_rpow hp.ne', neg_zero,
      Real.exp_zero]
  · have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
    have hi : HasBochnerIntegral
        (fun y : ℝ ↦ y ^ (finrank ℝ E ∸ 1) • Real.exp (-y ^ p))
        ((1 / p) * Real.Gamma ((finrank ℝ E : ℝ) / p) (Real.Gamma_regular_of_pos (div_pos hd hp)))
        (volume.restrict (Set.Ioi 0)) := by
      simp_rw [← Real.rpow_natCast _ (finrank ℝ E ∸ 1), smul_eq_mul, Nat.cast_monus finrank_pos,
        Nat.cast_one]
      simpa only [sub_add_cancel] using hasBochnerIntegral_rpow_mul_exp_neg_rpow hp
        (show -1 < (finrank ℝ E : ℝ) - 1 by linarith)
    have h := HasBochnerIntegral.fun_norm_addHaar μ (f := fun y ↦ Real.exp (-y ^ p)) hi
    rw [Real.Gamma_add_one (Real.Gamma_regular_of_pos (div_pos hd hp))]
    rw [nsmul_eq_mul, smul_eq_mul] at h
    convert! h using 1
    ring

theorem MeasureTheory.measure_unitBall_eq_integral_div_gamma {E : Type*} {p : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [SigmaAlgebra E]
    [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] (hp : 0 < p) :
    μ (Metric.ball 0 1) =
      .ofReal (integral μ (fun x : E ↦ Real.exp (-‖x‖ ^ p))
        (hasBochnerIntegral_exp_neg_norm_rpow μ hp).bochnerIntegralExists /
          Real.Gamma ((finrank ℝ E : ℝ) / p + 1) (Real.Gamma_regular_of_pos (by positivity))) := by
  rw [(hasBochnerIntegral_exp_neg_norm_rpow μ hp).integral_eq, mul_div_cancel_right₀,
    ofReal_measureReal measure_ball_lt_top.ne]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [mE : SigmaAlgebra E]
  [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [BorelSpace E] [T2Space E]
  [ContinuousSMul ℝ E] (μ : Measure E) [IsAddHaarMeasure μ] {g : E → ℝ} (h1 : g 0 = 0)
  (h2 : ∀ x, g (-x) = g x) (h3 : ∀ x y, g (x + y) ≤ g x + g y) (h4 : ∀ {x}, g x = 0 → x = 0)
  (h5 : ∀ r x, g (r • x) ≤ |r| * (g x))
include h1 h2 h3 h4 h5

theorem MeasureTheory.hasBochnerIntegral_exp_neg_gauge_rpow {p : ℝ} (hp : 0 < p) :
    HasBochnerIntegral (fun x : E ↦ Real.exp (-(g x) ^ p))
      (μ.real {x | g x < 1} * Real.Gamma ((finrank ℝ E : ℝ) / p + 1)
        (Real.Gamma_regular_of_pos (by positivity))) μ ∧
      μ {x | g x < 1} ≠ ⊤ := by
  -- We copy `E` to a new type `F` on which we will put the norm defined by `g`
  let F : Type _ := E
  let N : AddGroupNorm F := ⟨⟨g, h1, h3, h2⟩, fun x hx ↦ h4 hx⟩
  let : NormedAddCommGroup F := AddGroupNorm.toNormedAddCommGroup N
  let : NormedSpace ℝ F := { norm_smul_le := fun _ _ ↦ h5 _ _ }
  -- We put the new topology on F
  let : TopologicalSpace F := UniformSpace.toTopologicalSpace
  let : SigmaAlgebra F := borel F
  have : BorelSpace F := { sigmaAlgebra_eq := rfl }
  -- The map between `E` and `F` as a continuous linear equivalence
  let φ := @LinearEquiv.toContinuousLinearEquiv ℝ _ E _ _ tE _ _ F _ _ _ _ _ _ _ _ _
    (LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] F)
  have hφ : @Measurable E F mE _ φ := by
    refine @Continuous.measurable E F tE mE _ _ _ _ φ ?_
    exact @ContinuousLinearEquiv.continuous ℝ ℝ _ _ _ _ _ _ E tE _ F _ _ _ _ φ
  -- The measure `ν` is the measure on `F` defined by `μ`
  -- Since we have two different topologies, it is necessary to specify the topology of E
  let ν : Measure F := @Measure.map E F mE _ φ μ hφ.aemeasurable
  have he : ν (Metric.ball 0 1) = μ {x : E | g x < 1} := by
    rw [@Measure.map_apply E F mE _ μ φ _ measurableSet_ball hφ.aemeasurable]
    congr!
    simp_rw [Metric.ball, dist_zero_right]
    rfl
  have hi := (hasBochnerIntegral_exp_neg_norm_rpow ν hp).comp_measurePreserving
    (@Measurable.measurePreserving E F mE _ φ hφ μ)
  rw [measureReal_def, he] at hi
  exact ⟨hi, by rw [← he]; exact measure_ball_lt_top.ne⟩

theorem MeasureTheory.measure_lt_one_eq_integral_div_gamma {p : ℝ} (hp : 0 < p) :
    μ {x : E | g x < 1} =
      .ofReal (integral μ (fun x : E ↦ Real.exp (-(g x) ^ p))
        (hasBochnerIntegral_exp_neg_gauge_rpow μ h1 h2 h3 h4 h5 hp).1.bochnerIntegralExists /
          Real.Gamma ((finrank ℝ E : ℝ) / p + 1) (Real.Gamma_regular_of_pos (by positivity))) := by
  have h := hasBochnerIntegral_exp_neg_gauge_rpow μ h1 h2 h3 h4 h5 hp
  rw [h.1.integral_eq, mul_div_cancel_right₀, ofReal_measureReal h.2]

theorem MeasureTheory.measure_le_eq_lt [Nontrivial E] (r : ℝ) :
    μ {x : E | g x ≤ r} = μ {x : E | g x < r} := by
  -- We copy `E` to a new type `F` on which we will put the norm defined by `g`
  let F : Type _ := E
  let p : AddGroupNorm F := ⟨⟨g, h1, h3, h2⟩, fun x hx ↦ h4 hx⟩
  let : NormedAddCommGroup F := AddGroupNorm.toNormedAddCommGroup p
  let : NormedSpace ℝ F := { norm_smul_le := fun _ _ ↦ h5 _ _ }
  -- We put the new topology on F
  let : TopologicalSpace F := UniformSpace.toTopologicalSpace
  let : SigmaAlgebra F := borel F
  have : BorelSpace F := { sigmaAlgebra_eq := rfl }
  -- The map between `E` and `F` as a continuous linear equivalence
  let φ := @LinearEquiv.toContinuousLinearEquiv ℝ _ E _ _ tE _ _ F _ _ _ _ _ _ _ _ _
    (LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] F)
  have hφ : @Measurable E F mE _ φ := by
    refine @Continuous.measurable E F tE mE _ _ _ _ φ ?_
    exact @ContinuousLinearEquiv.continuous ℝ ℝ _ _ _ _ _ _ E tE _ F _ _ _ _ φ
  -- The measure `ν` is the measure on `F` defined by `μ`
  -- Since we have two different topologies, it is necessary to specify the topology of E
  let ν : Measure F := @Measure.map E F mE _ φ μ hφ.aemeasurable
  convert! addHaar_closedBall_eq_addHaar_ball ν 0 r using 1
  · rw [@Measure.map_apply E F mE _ μ φ _ measurableSet_closedBall hφ.aemeasurable]
    congr!
    simp_rw [Metric.closedBall, dist_zero_right]
    rfl
  · rw [@Measure.map_apply E F mE _ μ φ _ measurableSet_ball hφ.aemeasurable]
    congr!
    simp_rw [Metric.ball, dist_zero_right]
    rfl

end general_case

section LpSpace

open Real Fintype ENNReal Module MeasureTheory MeasureTheory.Measure WithLp

variable (ι : Type*) [Fintype ι] {p : ℝ}

theorem MeasureTheory.volume_sum_rpow_lt_one (hp : 1 ≤ p) :
    volume {x : ι → ℝ | ∑ i, |x i| ^ p < 1} =
      .ofReal ((2 * Gamma (1 / p + 1) (Gamma_regular_of_pos (by positivity))) ^ card ι /
        Gamma ((card ι : ℝ) / p + 1) (Gamma_regular_of_pos (by positivity))) := by
  have h₁ : 0 < p := by linarith
  have : (ENNReal.ofReal p).toReal = p := toReal_ofReal (le_of_lt h₁)
  have h₂ (x : ι → ℝ) : 0 ≤ ∑ i, |x i| ^ p := by positivity
  -- We collect facts about `Lp` norms that will be used in `measure_lt_one_eq_integral_div_gamma`
  have eq_norm (x : ι → ℝ) : ‖toLp (.ofReal p) x‖ = (∑ i, |x i| ^ p) ^ (1 / p) := by
    simp [PiLp.norm_eq_sum (f := toLp (.ofReal p) x) (this.symm ▸ h₁), this]
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_iff.mpr (ofReal_one ▸ (ofReal_le_ofReal hp))
  have nm_zero : ‖toLp (.ofReal p) (0 : ι → ℝ)‖ = 0 := norm_zero
  have eq_zero (x : ι → ℝ) : ‖toLp (.ofReal p) x‖ = 0 ↔ x = 0 :=
    norm_eq_zero.trans (toLp_eq_zero _)
  have nm_neg := fun x : ι → ℝ => norm_neg (toLp (.ofReal p) x)
  have nm_add := fun x y : ι → ℝ => norm_add_le (toLp (.ofReal p) x) (toLp (.ofReal p) y)
  have nm_smul := fun (r : ℝ) (x : ι → ℝ) =>
    norm_smul_le (β := PiLp (.ofReal p) (fun _ : ι => ℝ)) r (toLp (.ofReal p) x)
  simp_rw [← toLp_neg, ← toLp_add, ← toLp_smul, eq_norm,
    norm_eq_abs] at eq_zero nm_zero nm_neg nm_add nm_smul
  -- We use `measure_lt_one_eq_integral_div_gamma` with `g` equals to the norm `L_p`
  convert!
    (measure_lt_one_eq_integral_div_gamma (volume : Measure (ι → ℝ)) (g := fun x =>
      (∑ i, |x i| ^ p) ^ (1 / p)) nm_zero nm_neg nm_add (eq_zero _).mp (fun r x => nm_smul r x)
      (by linarith : 0 < p)) using 4
  · rw [rpow_lt_one_iff' _ (one_div_pos.mpr h₁)]
    positivity
  · simp_rw [← rpow_mul (h₂ _), div_mul_cancel₀ _ (hb := h₁.ne'.isUnit), Real.rpow_one,
      ← Finset.sum_neg_distrib, exp_sum]
    have hi := (hasBochnerIntegral_exp_neg_rpow h₁).comp_abs
    rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ ↦ exp (-|x| ^ p))
      hi.integrable, hi.integral_eq, two_mul]
  · simp only [finrank_fintype_fun_eq_card]

theorem MeasureTheory.volume_sum_rpow_lt [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    volume {x : ι → ℝ | (∑ i, |x i| ^ p) ^ (1 / p) < r} = (.ofReal r) ^ card ι *
      .ofReal ((2 * Gamma (1 / p + 1) (Gamma_regular_of_pos (by positivity))) ^ card ι /
        Gamma ((card ι : ℝ) / p + 1) (Gamma_regular_of_pos (by positivity))) := by
  have h₁ (x : ι → ℝ) : 0 ≤ ∑ i, |x i| ^ p := by positivity
  have h₂ : ∀ x : ι → ℝ, 0 ≤ (∑ i, |x i| ^ p) ^ (1 / p) := fun x => rpow_nonneg (h₁ x) _
  obtain hr | hr := le_or_gt r 0
  · have : {x : ι → ℝ | (∑ i, |x i| ^ p) ^ (1 / p) < r} = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim⟩
      exact not_le.mpr (lt_of_lt_of_le (Set.mem_ofPred.mp hx) hr) (h₂ x)
    rw [this, measure_empty, ← zero_eq_ofReal.mpr hr, zero_pow Fin.pos'.ne', zero_mul]
  · rw [← volume_sum_rpow_lt_one _ hp, ← ofReal_pow (le_of_lt hr), ← finrank_pi ℝ]
    have hp₀ : 0 < p := zero_lt_one.trans_le hp
    convert! addHaar_smul_of_nonneg volume (le_of_lt hr) {x : ι → ℝ | ∑ i, |x i| ^ p < 1} using 2
    simp_rw [← Set.preimage_smul_inv₀ (ne_of_gt hr), Set.preimage_ofPred_eq, Pi.smul_apply,
      smul_eq_mul, abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _), abs_inv,
      inv_rpow (abs_nonneg _), ← Finset.mul_sum, abs_eq_self.mpr (le_of_lt hr),
      inv_mul_lt_iff₀ (rpow_pos_of_pos hr _), mul_one, ← rpow_lt_rpow_iff
      (rpow_nonneg (h₁ _) _) (le_of_lt hr) (by linarith : 0 < p), ← rpow_mul
      (h₁ _), div_mul_cancel₀ _ (hb := hp₀.ne'.isUnit), Real.rpow_one]

theorem MeasureTheory.volume_sum_rpow_le [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    volume {x : ι → ℝ | (∑ i, |x i| ^ p) ^ (1 / p) ≤ r} = (.ofReal r) ^ card ι *
      .ofReal ((2 * Gamma (1 / p + 1) (Gamma_regular_of_pos (by positivity))) ^ card ι /
        Gamma ((card ι : ℝ) / p + 1) (Gamma_regular_of_pos (by positivity))) := by
  have h₁ : 0 < p := by linarith
  have : (ENNReal.ofReal p).toReal = p := toReal_ofReal (le_of_lt h₁)
  -- We collect facts about `Lp` norms that will be used in `measure_le_one_eq_lt_one`
  have eq_norm (x : ι → ℝ) : ‖toLp (.ofReal p) x‖ = (∑ i, |x i| ^ p) ^ (1 / p) := by
    simp [PiLp.norm_eq_sum (f := toLp (.ofReal p) x) (this.symm ▸ h₁), this]
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_iff.mpr (ofReal_one ▸ (ofReal_le_ofReal hp))
  have nm_zero : ‖toLp (.ofReal p) (0 : ι → ℝ)‖ = 0 := norm_zero
  have eq_zero (x : ι → ℝ) : ‖toLp (.ofReal p) x‖ = 0 ↔ x = 0 :=
    norm_eq_zero.trans (toLp_eq_zero _)
  have nm_neg := fun x : ι → ℝ => norm_neg (toLp (.ofReal p) x)
  have nm_add := fun x y : ι → ℝ => norm_add_le (toLp (.ofReal p) x) (toLp (.ofReal p) y)
  have nm_smul := fun (r : ℝ) (x : ι → ℝ) =>
    norm_smul_le (β := PiLp (.ofReal p) (fun _ : ι => ℝ)) r (toLp (.ofReal p) x)
  simp_rw [← toLp_neg, ← toLp_add, ← toLp_smul, eq_norm,
    norm_eq_abs] at eq_zero nm_zero nm_neg nm_add nm_smul
  rw [measure_le_eq_lt _ nm_zero (fun x ↦ nm_neg x) (fun x y ↦ nm_add x y) (eq_zero _).mp
    (fun r x => nm_smul r x), volume_sum_rpow_lt _ hp]

theorem Complex.volume_sum_rpow_lt_one {p : ℝ} (hp : 1 ≤ p) :
    volume {x : ι → ℂ | ∑ i, ‖x i‖ ^ p < 1} =
      .ofReal ((π * Real.Gamma (2 / p + 1) (Real.Gamma_regular_of_pos (by positivity))) ^ card ι /
        Real.Gamma (2 * (card ι : ℝ) / p + 1) (Real.Gamma_regular_of_pos (by positivity))) := by
  have h₁ : 0 < p := by linarith
  have : (ENNReal.ofReal p).toReal = p := toReal_ofReal (le_of_lt h₁)
  have h₂ (x : ι → ℂ) : 0 ≤ ∑ i, ‖x i‖ ^ p := by positivity
  -- We collect facts about `Lp` norms that will be used in `measure_lt_one_eq_integral_div_gamma`
  have eq_norm (x : ι → ℂ) : ‖toLp (.ofReal p) x‖ = (∑ i, ‖x i‖ ^ p) ^ (1 / p) := by
    simp [PiLp.norm_eq_sum (f := toLp (.ofReal p) x) (this.symm ▸ h₁), this]
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_iff.mpr (ENNReal.ofReal_one ▸ (ofReal_le_ofReal hp))
  have nm_zero : ‖toLp (.ofReal p) (0 : ι → ℂ)‖ = 0 := norm_zero
  have eq_zero (x : ι → ℂ) : ‖toLp (.ofReal p) x‖ = 0 ↔ x = 0 :=
    norm_eq_zero.trans (toLp_eq_zero _)
  have nm_neg := fun x : ι → ℂ => norm_neg (toLp (.ofReal p) x)
  have nm_add := fun x y : ι → ℂ => norm_add_le (toLp (.ofReal p) x) (toLp (.ofReal p) y)
  have nm_smul := fun (r : ℝ) (x : ι → ℂ) =>
    norm_smul_le (β := PiLp (.ofReal p) (fun _ : ι => ℂ)) r (toLp (.ofReal p) x)
  simp_rw [← toLp_neg, ← toLp_add, ← toLp_smul, eq_norm] at eq_zero nm_zero nm_neg nm_add nm_smul
  -- We use `measure_lt_one_eq_integral_div_gamma` with `g` equals to the norm `L_p`
  convert!
    measure_lt_one_eq_integral_div_gamma (volume : Measure (ι → ℂ)) (g := fun x =>
      (∑ i, ‖x i‖ ^ p) ^ (1 / p)) nm_zero nm_neg nm_add (eq_zero _).mp (fun r x => nm_smul r x)
      (by linarith : 0 < p) using 4
  · rw [rpow_lt_one_iff' _ (one_div_pos.mpr h₁)]
    positivity
  · simp_rw [← rpow_mul (h₂ _), div_mul_cancel₀ _ (hb := h₁.ne'.isUnit), Real.rpow_one,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    have hi := Complex.hasBochnerIntegral_exp_neg_rpow h₁
    rw [integral_fintype_prod_volume_eq_pow (fun x : ℂ ↦ Real.exp (-‖x‖ ^ p))
      hi.integrable, hi.integral_eq]
  · simp only [finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const, smul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, Fintype.card, mul_comm]

theorem Complex.volume_sum_rpow_lt [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    volume {x : ι → ℂ | (∑ i, ‖x i‖ ^ p) ^ (1 / p) < r} = (.ofReal r) ^ (2 * card ι) *
      .ofReal ((π * Real.Gamma (2 / p + 1) (Real.Gamma_regular_of_pos (by positivity))) ^ card ι /
        Real.Gamma (2 * (card ι : ℝ) / p + 1) (Real.Gamma_regular_of_pos (by positivity))) := by
  have h₁ (x : ι → ℂ) : 0 ≤ ∑ i, ‖x i‖ ^ p := by positivity
  have h₂ : ∀ x : ι → ℂ, 0 ≤ (∑ i, ‖x i‖ ^ p) ^ (1 / p) := fun x => rpow_nonneg (h₁ x) _
  obtain hr | hr := le_or_gt r 0
  · have : {x : ι → ℂ | (∑ i, ‖x i‖ ^ p) ^ (1 / p) < r} = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim⟩
      exact not_le.mpr (lt_of_lt_of_le (Set.mem_ofPred.mp hx) hr) (h₂ x)
    rw [this, measure_empty, ← zero_eq_ofReal.mpr hr, zero_pow Fin.pos'.ne', zero_mul]
  · rw [← Complex.volume_sum_rpow_lt_one _ hp, ← ENNReal.ofReal_pow (le_of_lt hr)]
    have hp₀ : 0 < p := zero_lt_one.trans_le hp
    convert! addHaar_smul_of_nonneg volume (le_of_lt hr) {x : ι → ℂ | ∑ i, ‖x i‖ ^ p < 1} using 2
    · simp_rw [← Set.preimage_smul_inv₀ (ne_of_gt hr), Set.preimage_ofPred_eq, Pi.smul_apply,
        norm_smul, mul_rpow (norm_nonneg _) (norm_nonneg _), Real.norm_eq_abs, abs_inv, inv_rpow
        (abs_nonneg _), ← Finset.mul_sum, abs_eq_self.mpr (le_of_lt hr), inv_mul_lt_iff₀
        (rpow_pos_of_pos hr _), mul_one, ← rpow_lt_rpow_iff (rpow_nonneg (h₁ _) _)
        (le_of_lt hr) hp₀, ← rpow_mul (h₁ _), div_mul_cancel₀ _ (hb := hp₀.ne'.isUnit),
        Real.rpow_one]
    · simp_rw [finrank_pi_fintype ℝ, Complex.finrank_real_complex, Finset.sum_const, smul_eq_mul,
        mul_comm, Fintype.card]

theorem Complex.volume_sum_rpow_le [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    volume {x : ι → ℂ | (∑ i, ‖x i‖ ^ p) ^ (1 / p) ≤ r} = (.ofReal r) ^ (2 * card ι) *
      .ofReal ((π * Real.Gamma (2 / p + 1) (Real.Gamma_regular_of_pos (by positivity))) ^ card ι /
        Real.Gamma (2 * (card ι : ℝ) / p + 1) (Real.Gamma_regular_of_pos (by positivity))) := by
  have h₁ : 0 < p := by linarith
  have : (ENNReal.ofReal p).toReal = p := toReal_ofReal (le_of_lt h₁)
  -- We collect facts about `Lp` norms that will be used in `measure_lt_one_eq_integral_div_gamma`
  have eq_norm (x : ι → ℂ) : ‖toLp (.ofReal p) x‖ = (∑ i, ‖x i‖ ^ p) ^ (1 / p) := by
    simp [PiLp.norm_eq_sum (f := toLp (.ofReal p) x) (this.symm ▸ h₁), this]
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_iff.mpr (ENNReal.ofReal_one ▸ (ofReal_le_ofReal hp))
  have nm_zero : ‖toLp (.ofReal p) (0 : ι → ℂ)‖ = 0 := norm_zero
  have eq_zero (x : ι → ℂ) : ‖toLp (.ofReal p) x‖ = 0 ↔ x = 0 :=
    norm_eq_zero.trans (toLp_eq_zero _)
  have nm_neg := fun x : ι → ℂ => norm_neg (toLp (.ofReal p) x)
  have nm_add := fun x y : ι → ℂ => norm_add_le (toLp (.ofReal p) x) (toLp (.ofReal p) y)
  have nm_smul := fun (r : ℝ) (x : ι → ℂ) =>
    norm_smul_le (β := PiLp (.ofReal p) (fun _ : ι => ℂ)) r (toLp (.ofReal p) x)
  simp_rw [← toLp_neg, ← toLp_add, ← toLp_smul, eq_norm] at eq_zero nm_zero nm_neg nm_add nm_smul
  rw [measure_le_eq_lt _ nm_zero (fun x ↦ nm_neg x) (fun x y ↦ nm_add x y) (eq_zero _).mp
    (fun r x => nm_smul r x), Complex.volume_sum_rpow_lt _ hp]

end LpSpace

namespace EuclideanSpace

variable (ι : Type*) [Nonempty ι] [Fintype ι]

open Fintype Real MeasureTheory MeasureTheory.Measure ENNReal

theorem volume_ball (x : EuclideanSpace ℝ ι) (r : ℝ) :
    volume (Metric.ball x r) = (.ofReal r) ^ card ι *
      .ofReal (√π ^ card ι /
        Gamma ((card ι : ℝ) / 2 + 1) (Gamma_regular_of_pos (by positivity))) := by
  obtain hr | hr := le_total r 0
  · rw [Metric.ball_eq_empty.mpr hr, measure_empty, ← zero_eq_ofReal.mpr hr, zero_pow card_ne_zero,
      zero_mul]
  · suffices volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1) =
        .ofReal (√π ^ card ι /
        Gamma ((card ι : ℝ) / 2 + 1) (Gamma_regular_of_pos (by positivity))) by
      rw [Measure.addHaar_ball _ _ hr, this, ofReal_pow hr, finrank_euclideanSpace]
    rw [← (PiLp.volume_preserving_toLp ι).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    simp only [Set.preimage, ball_zero_eq _ zero_le_one, one_pow, Set.mem_ofPred_eq]
    convert! volume_sum_rpow_lt_one ι one_le_two using 4
    · simp [sq_abs]
    · rw [Gamma_add_one (Gamma_regular_of_pos one_half_pos), Gamma_one_half_eq, ← mul_assoc,
        mul_div_cancel₀, one_mul]

theorem volume_closedBall (x : EuclideanSpace ℝ ι) (r : ℝ) :
    volume (Metric.closedBall x r) = (.ofReal r) ^ card ι *
      .ofReal (√π ^ card ι /
        Gamma ((card ι : ℝ) / 2 + 1) (Gamma_regular_of_pos (by positivity))) := by
  rw [addHaar_closedBall_eq_addHaar_ball, EuclideanSpace.volume_ball]

end EuclideanSpace

namespace InnerProductSpace

open scoped Nat
open MeasureTheory MeasureTheory.Measure ENNReal Real Module Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SigmaAlgebra E] [BorelSpace E]

section Nontrivial

variable [Nontrivial E]

theorem volume_ball (x : E) (r : ℝ) :
    volume (Metric.ball x r) = (.ofReal r) ^ finrank ℝ E *
      .ofReal (√π ^ finrank ℝ E /
        Gamma ((finrank ℝ E : ℝ) / 2 + 1) (Gamma_regular_of_pos (by positivity))) := by
  rw [← ((stdOrthonormalBasis ℝ E).measurePreserving_repr_symm).measure_preimage
      measurableSet_ball.nullMeasurableSet]
  have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.mp finrank_pos
  have := EuclideanSpace.volume_ball (Fin (finrank ℝ E)) ((stdOrthonormalBasis ℝ E).repr x) r
  simp_rw [Fintype.card_fin] at this
  convert! this
  simp only [LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.symm_symm]

theorem volume_closedBall (x : E) (r : ℝ) :
    volume (Metric.closedBall x r) = (.ofReal r) ^ finrank ℝ E *
      .ofReal (√π ^ finrank ℝ E /
        Gamma ((finrank ℝ E : ℝ) / 2 + 1) (Gamma_regular_of_pos (by positivity))) := by
  rw [addHaar_closedBall_eq_addHaar_ball, InnerProductSpace.volume_ball _]

lemma volume_ball_of_dim_even {k : ℕ} (hk : finrank ℝ E = 2 * k) (x : E) (r : ℝ) :
    volume (ball x r) = .ofReal r ^ finrank ℝ E * .ofReal (π ^ k / (k ! : ℝ)) := by
  rw [volume_ball]
  congr 2
  apply div_eq_div_iff.2
  simp only [hk, pow_mul, sq_sqrt pi_nonneg]
  simp [Gamma_nat_eq_factorial]

lemma volume_closedBall_of_dim_even {k : ℕ} (hk : finrank ℝ E = 2 * k) (x : E) (r : ℝ) :
    volume (closedBall x r) = .ofReal r ^ finrank ℝ E * .ofReal (π ^ k / (k ! : ℝ)) := by
  rw [addHaar_closedBall_eq_addHaar_ball, volume_ball_of_dim_even hk x]

end Nontrivial

lemma volume_ball_of_dim_odd {k : ℕ} (hk : finrank ℝ E = 2 * k + 1) (x : E) (r : ℝ) :
    volume (ball x r) =
      .ofReal r ^ finrank ℝ E * .ofReal (π ^ k * 2 ^ (k + 1) / ((finrank ℝ E)‼ : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (hk ▸ (2 * k).succ_pos)
  rw [volume_ball]
  congr 2
  apply div_eq_div_iff.2
  simp only [hk]
  rw [pow_succ (√π), pow_mul, sq_sqrt pi_nonneg]
  have hgamma : Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) (Gamma_regular_of_pos (by positivity)) =
      ↑(2 * k + 1)‼ * √π / 2 ^ (k + 1) := by
    simp [add_div, add_right_comm, -one_div₀, Gamma_nat_add_one_add_half]
  rw [hgamma]
  field_simp

lemma volume_closedBall_of_dim_odd {k : ℕ} (hk : finrank ℝ E = 2 * k + 1) (x : E) (r : ℝ) :
    volume (closedBall x r) =
      .ofReal r ^ finrank ℝ E * .ofReal (π ^ k * 2 ^ (k + 1) / ((finrank ℝ E)‼ : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (hk ▸ (2 * k).succ_pos)
  rw [addHaar_closedBall_eq_addHaar_ball, volume_ball_of_dim_odd hk x r]

end InnerProductSpace

namespace EuclideanSpace

open Real MeasureTheory MeasureTheory.Measure ENNReal Metric

@[simp]
lemma volume_ball_fin_two (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (ball x r) = .ofReal r ^ 2 * .ofReal π := by
  norm_num [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) x]

@[simp]
lemma volume_closedBall_fin_two (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (closedBall x r) = .ofReal r ^ 2 * .ofReal π := by
  rw [addHaar_closedBall_eq_addHaar_ball, volume_ball_fin_two x r]

@[simp]
lemma volume_ball_fin_three (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    volume (ball x r) = .ofReal r ^ 3 * .ofReal (π * 4 / 3) := by
  norm_num [InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by simp) x]

@[simp]
lemma volume_closedBall_fin_three (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    volume (closedBall x r) = .ofReal r ^ 3 * .ofReal (π * 4 / 3) := by
  rw [addHaar_closedBall_eq_addHaar_ball, volume_ball_fin_three x]

end EuclideanSpace

section Complex

open MeasureTheory MeasureTheory.Measure ENNReal

@[simp]
theorem Complex.volume_ball (a : ℂ) (r : ℝ) :
    volume (Metric.ball a r) = .ofReal r ^ 2 * NNReal.pi := by
  simp [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) a,
    ← NNReal.coe_real_pi, ofReal_coe_nnreal]

@[simp]
theorem Complex.volume_closedBall (a : ℂ) (r : ℝ) :
    volume (Metric.closedBall a r) = .ofReal r ^ 2 * NNReal.pi := by
  rw [addHaar_closedBall_eq_addHaar_ball, Complex.volume_ball]

end Complex
