/-
Copyright (c) 2021 Martin Zinkevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Martin Zinkevich, Vincent Beffara, Etienne Marion
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Probability.Notation

/-!
# Integration in Probability Theory

Integration results for independent random variables. Specifically, for two
independent random variables X and Y over the extended non-negative
reals, `E[X * Y] = E[X] * E[Y]`, and similar results.

For Bochner integration, `IndepFun.hasBochnerIntegral_bilin` derives the value of a
bilinear combination from the two original values. Under a lower bound on the norm,
`IndepFun.hasBochnerIntegral_bilin_iff` also treats vanishing factors, even if the other
factor has no integral.

## Implementation notes

Many lemmas in this file take two arguments of the same typeclass. It is worth remembering that lean
will always pick the later typeclass in this situation, and does not care whether the arguments are
`[]`, `{}`, or `()`. All of these use the `SigmaAlgebra` `M2` to define `μ`:

```lean
example {M1 : SigmaAlgebra Ω} [M2 : SigmaAlgebra Ω] {μ : Measure Ω} : Measure[M2] Ω := μ
example [M1 : SigmaAlgebra Ω] {M2 : SigmaAlgebra Ω} {μ : Measure Ω} : Measure[M2] Ω := μ
```

-/

public section


open Set MeasureTheory ENNReal

open scoped NNReal MeasureTheory

variable {Ω 𝕜 : Type*} [RCLike 𝕜] {mΩ : SigmaAlgebra Ω} {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    {X Y : Ω → 𝕜}

namespace ProbabilityTheory

/-- If a random variable `f` in `ℝ≥0∞` is independent of an event `T`, then if you restrict the
  random variable to `T`, then `E[f * indicator T c 0]=E[f] * E[indicator T c 0]`. It is useful for
  `lintegral_mul_eq_lintegral_mul_lintegral_of_independent_sigmaAlgebra`. -/
theorem lintegral_mul_indicator_eq_lintegral_mul_lintegral_indicator {Mf mΩ : SigmaAlgebra Ω}
    {μ : Measure Ω} (hMf : Mf ≤ mΩ) (c : ℝ≥0∞) {T : Set Ω} (h_meas_T : MeasurableSet T)
    (h_ind : IndepSets (Mf : Set (Set Ω)) {T} μ) (h_meas_f : Measurable[Mf] f) :
    (∫⁻ ω, f ω * T.indicator (fun _ => c) ω ∂μ) =
      (∫⁻ ω, f ω ∂μ) * ∫⁻ ω, T.indicator (fun _ => c) ω ∂μ := by
  revert f
  have h_mul_indicator : ∀ g, Measurable g → Measurable fun a => g a * T.indicator (fun _ => c) a :=
    fun g h_mg => h_mg.mul (measurable_const.indicator h_meas_T)
  apply @Measurable.ennreal_induction _ Mf
  · intro c' s' h_meas_s'
    simp_rw [← inter_indicator_mul]
    rw [lintegral_indicator (MeasurableSet.inter (hMf h_meas_s') h_meas_T),
      lintegral_indicator (hMf h_meas_s'), lintegral_indicator h_meas_T]
    simp only [lintegral_const, univ_inter,
      MeasurableSet.univ, Measure.restrict_apply]
    rw [IndepSets_iff] at h_ind
    rw [mul_mul_mul_comm, h_ind s' T h_meas_s' (Set.mem_singleton _)]
  · intro f' g _ h_meas_f' _ h_ind_f' h_ind_g
    have h_measM_f' : Measurable f' := h_meas_f'.mono hMf le_rfl
    simp_rw [Pi.add_apply, right_distrib]
    rw [lintegral_add_left (h_mul_indicator _ h_measM_f'), lintegral_add_left h_measM_f',
      right_distrib, h_ind_f', h_ind_g]
  · intro f h_meas_f h_mono_f h_ind_f
    have h_measM_f : ∀ n, Measurable (f n) := fun n => (h_meas_f n).mono hMf le_rfl
    simp_rw [iSup_mul]
    rw [lintegral_iSup h_measM_f h_mono_f, lintegral_iSup, iSup_mul]
    · simp_rw [← h_ind_f]
    · exact fun n => h_mul_indicator _ (h_measM_f n)
    · exact fun m n h_le a => mul_le_mul_left (h_mono_f h_le a) _

/--
If `f` and `g` are independent random variables with values in `ℝ≥0∞`,
then `E[f * g] = E[f] * E[g]`. However, instead of directly using the independence
of the random variables, it uses the independence of measurable spaces for the
domains of `f` and `g`. This is similar to the sigma-algebra approach to
independence. See `lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun` for
a more common variant of the product of independent variables. -/
theorem lintegral_mul_eq_lintegral_mul_lintegral_of_independent_sigmaAlgebra
    {Mf Mg mΩ : SigmaAlgebra Ω} {μ : Measure Ω} (hMf : Mf ≤ mΩ) (hMg : Mg ≤ mΩ)
    (h_ind : Indep Mf Mg μ) (h_meas_f : Measurable[Mf] f) (h_meas_g : Measurable[Mg] g) :
    ∫⁻ ω, f ω * g ω ∂μ = (∫⁻ ω, f ω ∂μ) * ∫⁻ ω, g ω ∂μ := by
  revert g
  have h_measM_f : Measurable f := h_meas_f.mono hMf le_rfl
  apply @Measurable.ennreal_induction _ Mg
  · intro c s h_s
    apply lintegral_mul_indicator_eq_lintegral_mul_lintegral_indicator hMf _ (hMg h_s) _ h_meas_f
    apply indepSets_of_indepSets_of_le_right h_ind
    rwa [singleton_subset_iff]
  · intro f' g _ h_measMg_f' _ h_ind_f' h_ind_g'
    have h_measM_f' : Measurable f' := h_measMg_f'.mono hMg le_rfl
    simp_rw [Pi.add_apply, left_distrib]
    rw [lintegral_add_left h_measM_f',
      lintegral_add_left (h_measM_f.fun_mul h_measM_f'), left_distrib, h_ind_f', h_ind_g']
  · intro f' h_meas_f' h_mono_f' h_ind_f'
    have h_measM_f' : ∀ n, Measurable (f' n) := fun n => (h_meas_f' n).mono hMg le_rfl
    simp_rw [mul_iSup]
    rw [lintegral_iSup, lintegral_iSup h_measM_f' h_mono_f', mul_iSup]
    · simp_rw [← h_ind_f']
    · exact fun n => h_measM_f.mul (h_measM_f' n)
    · exact fun n m (h_le : n ≤ m) a => mul_le_mul_right (h_mono_f' h_le a) _

/-- If `f` and `g` are independent random variables with values in `ℝ≥0∞`,
then `E[f * g] = E[f] * E[g]`. -/
theorem lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (h_meas_f : Measurable f)
    (h_meas_g : Measurable g) (h_indep_fun : f ⟂ᵢ[μ] g) :
    (∫⁻ ω, (f * g) ω ∂μ) = (∫⁻ ω, f ω ∂μ) * ∫⁻ ω, g ω ∂μ :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_independent_sigmaAlgebra
    (measurable_iff_comap_le.1 h_meas_f) (measurable_iff_comap_le.1 h_meas_g) h_indep_fun
    (Measurable.of_comap_le le_rfl) (Measurable.of_comap_le le_rfl)

/-- If `f` and `g` with values in `ℝ≥0∞` are independent and almost everywhere measurable,
then `E[f * g] = E[f] * E[g]` (slightly generalizing
`lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun`). -/
theorem lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' (h_meas_f : AEMeasurable f μ)
    (h_meas_g : AEMeasurable g μ) (h_indep_fun : f ⟂ᵢ[μ] g) :
    (∫⁻ ω, (f * g) ω ∂μ) = (∫⁻ ω, f ω ∂μ) * ∫⁻ ω, g ω ∂μ := by
  have fg_ae : f * g =ᵐ[μ] h_meas_f.mk _ * h_meas_g.mk _ := h_meas_f.ae_eq_mk.mul h_meas_g.ae_eq_mk
  rw [lintegral_congr_ae h_meas_f.ae_eq_mk, lintegral_congr_ae h_meas_g.ae_eq_mk,
    lintegral_congr_ae fg_ae]
  apply lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun h_meas_f.measurable_mk
      h_meas_g.measurable_mk
  exact h_indep_fun.congr h_meas_f.ae_eq_mk h_meas_g.ae_eq_mk

theorem lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (h_meas_f : AEMeasurable f μ)
    (h_meas_g : AEMeasurable g μ) (h_indep_fun : f ⟂ᵢ[μ] g) :
    ∫⁻ ω, f ω * g ω ∂μ = (∫⁻ ω, f ω ∂μ) * ∫⁻ ω, g ω ∂μ :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' h_meas_f h_meas_g h_indep_fun

theorem lintegral_prod_eq_prod_lintegral_of_indepFun {ι : Type*}
    (s : Finset ι) (X : ι → Ω → ℝ≥0∞) (hX : iIndepFun X μ)
    (x_mea : ∀ i, Measurable (X i)) :
    ∫⁻ ω, ∏ i ∈ s, (X i ω) ∂μ = ∏ i ∈ s, ∫⁻ ω, X i ω ∂μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, lintegral_const, measure_univ, mul_one]
  | cons j s hj ihs =>
    simp only [← Finset.prod_apply, Finset.prod_cons, ← ihs]
    apply lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
    · exact (x_mea j).aemeasurable
    · exact s.aemeasurable_prod (fun i _ ↦ (x_mea i).aemeasurable)
    · exact (iIndepFun.indepFun_finsetProd_of_notMem hX x_mea hj).symm

section Integral

variable {𝓧 𝓨 E F G : Type*} [SigmaAlgebra 𝓧] [SigmaAlgebra 𝓨]

/-- If `X` and `Y` are two independent and integrable random variables, and `B` is a function of
two variables such that `‖B x y‖ₑ ≤ C * ‖x‖ₑ * ‖y‖ₑ`, then `B X Y` is integrable.

This is useful in particular if `B` is a continuous bilinear map. -/
theorem IndepFun.integrable_op
    [TopologicalSpace E] [ContinuousENorm E] [SigmaAlgebra E] [OpensSigmaAlgebra E]
    [TopologicalSpace F] [ContinuousENorm F] [SigmaAlgebra F] [OpensSigmaAlgebra F]
    [TopologicalSpace G] [ContinuousENorm G]
    {X : Ω → E} {Y : Ω → F} (hXY : X ⟂ᵢ[μ] Y) (hX : Integrable X μ) (hY : Integrable Y μ)
    (B : E → F → G) (cB : Continuous B.uncurry) (C : ℝ≥0) (hB : ∀ x y, ‖B x y‖ₑ ≤ C * ‖x‖ₑ * ‖y‖ₑ) :
    Integrable (fun ω ↦ B (X ω) (Y ω)) μ := by
  refine ⟨cB.comp_aestronglyMeasurable₂ hX.1 hY.1, ?_⟩
  unfold HasFiniteIntegral
  calc
  _ ≤ C * ∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂μ := by
    rw [← lintegral_const_mul'' _ (by fun_prop)]
    gcongr with ω
    simp [← mul_assoc, hB]
  _ = C * ((∫⁻ ω, ‖X ω‖ₑ ∂μ) * (∫⁻ ω, ‖Y ω‖ₑ ∂μ)) := by
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hX.1.enorm hY.1.enorm
        (hXY.comp measurable_enorm measurable_enorm)]
  _ < ∞ := mul_lt_top (by finiteness) (mul_lt_top hX.2 hY.2)

/-- A continuous bilinear map applied to two independent and integrable random variables
is integrable. -/
theorem IndepFun.integrable_bilin {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SigmaAlgebra E] [OpensSigmaAlgebra E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SigmaAlgebra F] [OpensSigmaAlgebra F]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {X : Ω → E} {Y : Ω → F} (hXY : X ⟂ᵢ[μ] Y) (hX : Integrable X μ) (hY : Integrable Y μ)
    (B : E →L[𝕜] F →L[𝕜] G) :
    Integrable (fun ω ↦ B (X ω) (Y ω)) μ := by
  refine hXY.integrable_op hX hY (B · ·) (by fun_prop) ‖B‖₊ (fun x y ↦ ?_)
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  simp [B.le_opNorm₂]

/-- If `X` and `Y` are two independent random variables, `B X Y` is integrable, `Y` is not
almost-surely `0` and `c * ‖x‖ₑ * ‖y‖ₑ ≤ ‖B x y‖ₑ`, then `X` is integrable.

This is useful for the case where `B` is scalar multiplication, as it will allow to drop
integrability hypotheses. -/
theorem IndepFun.integrable_left_of_integrable_op
    [TopologicalSpace E] [ContinuousENorm E] [SigmaAlgebra E] [OpensSigmaAlgebra E]
    [NormedAddGroup F] [SigmaAlgebra F] [OpensSigmaAlgebra F]
    [TopologicalSpace G] [ContinuousENorm G]
    {X : Ω → E} {Y : Ω → F} (hXY : X ⟂ᵢ[μ] Y)
    (B : E → F → G) (c : ℝ≥0) (hc : c ≠ 0) (hB : ∀ x y, c * ‖x‖ₑ * ‖y‖ₑ ≤ ‖B x y‖ₑ)
    (h'XY : Integrable (fun ω ↦ B (X ω) (Y ω)) μ)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) (h'Y : ¬Y =ᵐ[μ] 0) :
    Integrable X μ := by
  refine ⟨hX, ?_⟩
  have I : (∫⁻ ω, ‖Y ω‖ₑ ∂μ) ≠ 0 := fun H ↦ by
    have I : (fun ω => ‖Y ω‖ₑ : Ω → ℝ≥0∞) =ᵐ[μ] 0 := (lintegral_eq_zero_iff' hY.enorm).1 H
    apply h'Y
    filter_upwards [I] with ω hω
    simpa using hω
  refine hasFiniteIntegral_iff_enorm.mpr <| lt_top_iff_ne_top.2 fun H => ?_
  have J : (‖X ·‖ₑ) ⟂ᵢ[μ] (‖Y ·‖ₑ) := hXY.comp measurable_enorm measurable_enorm
  have : ∞ < ∞ := calc
    ∞ = c * ((∫⁻ ω, ‖X ω‖ₑ ∂μ) * (∫⁻ ω, ‖Y ω‖ₑ ∂μ)) := by
      rw [H, top_mul I, mul_top (by simpa)]
    _ ≤ ∫⁻ ω, ‖B (X ω) (Y ω)‖ₑ ∂μ := by
      rw [← lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hX.enorm hY.enorm J,
        ← lintegral_const_mul'' _ (by fun_prop)]
      gcongr with ω
      simp [hB, ← mul_assoc]
    _ < ∞ := h'XY.2
  contradiction

/-- If `X` and `Y` are two independent random variables, `B X Y` is integrable, `X` is not
almost-surely `0` and `c * ‖x‖ₑ * ‖y‖ₑ ≤ ‖B x y‖ₑ`, then `Y` is integrable.

This is useful for the case where `B` is scalar multiplication, as it will allow to drop
integrability hypotheses. -/
theorem IndepFun.integrable_right_of_integrable_op
    [NormedAddGroup E] [SigmaAlgebra E] [OpensSigmaAlgebra E]
    [TopologicalSpace F] [ContinuousENorm F] [SigmaAlgebra F] [OpensSigmaAlgebra F]
    [TopologicalSpace G] [ContinuousENorm G]
    {X : Ω → E} {Y : Ω → F} (hXY : X ⟂ᵢ[μ] Y)
    (B : E → F → G) (c : ℝ≥0) (hc : c ≠ 0) (hB : ∀ x y, c * ‖x‖ₑ * ‖y‖ₑ ≤ ‖B x y‖ₑ)
    (h'XY : Integrable (fun ω ↦ B (X ω) (Y ω)) μ)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) (h'X : ¬X =ᵐ[μ] 0) :
    Integrable Y μ := by
  refine hXY.symm.integrable_left_of_integrable_op (Function.swap B) c hc (fun y x ↦ ?_)
    h'XY hY hX h'X
  grw [mul_right_comm, hB]

/-- Bilinear factorization for independent variables. The hypotheses refer to the laws of
the two variables, so they include exactly the integrals on the right-hand side. -/
theorem IndepFun.hasBochnerIntegral_bilin_comp_comp
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {f : 𝓧 → E} {g : 𝓨 → F} (hXY : X ⟂ᵢ[μ] Y)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {u : E} {v : F} (hf : HasBochnerIntegral f u (μ.map X)) (hg : HasBochnerIntegral g v (μ.map Y))
    (B : E →L[𝕜] F →L[𝕜] G) :
    HasBochnerIntegral (fun ω ↦ B (f (X ω)) (g (Y ω))) (B u v) μ := by
  have hf' := hf.comp_aemeasurable hX
  by_cases h : f ∘ X =ᵐ[μ] 0
  · have hu := hf'.unique (HasBochnerIntegral.zero.congr h.symm)
    rw [hu, map_zero, zero_apply]
    exact HasBochnerIntegral.zero.congr (h.mono fun ω hω ↦ by
      change f (X ω) = 0 at hω
      simp [hω])
  borelize E F
  have : IsProbabilityMeasure μ :=
    hf'.integrable.isProbabilityMeasure_of_indepFun (f ∘ X) (g ∘ Y) h
      (hXY.comp₀ hX hY hf.integrable.aemeasurable hg.integrable.aemeasurable)
  have hi := HasBochnerIntegral.prod_bilin B hf hg
  rw [← Measure.prod_eq_productBySections (μ.map X hX) (μ.map Y hY),
    ← hXY.map_prod_eq_prod_map_map hX hY] at hi
  exact hi.comp_aemeasurable (hX.prodMk hY)

theorem IndepFun.integral_bilin_comp_comp
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {f : 𝓧 → E} {g : 𝓨 → F} (hXY : X ⟂ᵢ[μ] Y)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hf : BochnerIntegralExists f (μ.map X)) (hg : BochnerIntegralExists g (μ.map Y))
    (B : E →L[𝕜] F →L[𝕜] G) :
    integral μ (fun ω ↦ B (f (X ω)) (g (Y ω)))
        (hXY.hasBochnerIntegral_bilin_comp_comp hX hY hf.choose_spec
          hg.choose_spec B).bochnerIntegralExists =
      B (integral μ (f ∘ X) (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists)
        (integral μ (g ∘ Y) (hg.choose_spec.comp_aemeasurable hY).bochnerIntegralExists) := by
  rw [← integral_map hX hf.integrable.1 (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists,
    ← integral_map hY hg.integrable.1 (hg.choose_spec.comp_aemeasurable hY).bochnerIntegralExists]
  exact (hXY.hasBochnerIntegral_bilin_comp_comp hX hY
    (hasBochnerIntegral_integral hf) (hasBochnerIntegral_integral hg) B).integral_eq

/-- A continuous bilinear map carries independent integrals to the integral of the paired
variables, even when none of the three spaces is complete. -/
theorem IndepFun.hasBochnerIntegral_bilin
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SigmaAlgebra E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SigmaAlgebra F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    {X : Ω → E} {Y : Ω → F} {x : E} {y : F} (hXY : X ⟂ᵢ[μ] Y)
    (hX : HasBochnerIntegral X x μ) (hY : HasBochnerIntegral Y y μ)
    (B : E →L[𝕜] F →L[𝕜] G) :
    HasBochnerIntegral (fun ω ↦ B (X ω) (Y ω)) (B x y) μ :=
  hXY.hasBochnerIntegral_bilin_comp_comp (f := id) (g := id)
    hX.integrable.aemeasurable hY.integrable.aemeasurable
    ((hasBochnerIntegral_map_iff hX.integrable.aemeasurable
      hX.integrable.aestronglyMeasurable.aestronglyMeasurable_id_map).mpr hX)
    ((hasBochnerIntegral_map_iff hY.integrable.aemeasurable
      hY.integrable.aestronglyMeasurable.aestronglyMeasurable_id_map).mpr hY) B

theorem IndepFun.integral_bilin
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SigmaAlgebra E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SigmaAlgebra F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    {X : Ω → E} {Y : Ω → F} (hXY : X ⟂ᵢ[μ] Y)
    (hX : BochnerIntegralExists X μ) (hY : BochnerIntegralExists Y μ)
    (B : E →L[𝕜] F →L[𝕜] G) :
    integral μ (fun ω ↦ B (X ω) (Y ω))
        (hXY.hasBochnerIntegral_bilin hX.choose_spec hY.choose_spec B).bochnerIntegralExists =
      B (integral μ X hX) (integral μ Y hY) :=
  (hXY.hasBochnerIntegral_bilin (hasBochnerIntegral_integral hX)
    (hasBochnerIntegral_integral hY) B).integral_eq

/-- For a bilinear map bounded below in norm and complete factor spaces, the product has
integral `v` exactly when an a.e. zero factor forces `v = 0`, or both factor integrals
exist and combine to `v`. No completeness of the output space is required. -/
theorem IndepFun.hasBochnerIntegral_bilin_iff
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SigmaAlgebra E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SigmaAlgebra F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    [CompleteSpace E] [CompleteSpace F]
    {X : Ω → E} {Y : Ω → F} {v : G} (hXY : X ⟂ᵢ[μ] Y)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (B : E →L[𝕜] F →L[𝕜] G) (c : ℝ≥0) (hc : c ≠ 0) (hB : ∀ x y, c * ‖x‖ * ‖y‖ ≤ ‖B x y‖) :
    HasBochnerIntegral (fun ω ↦ B (X ω) (Y ω)) v μ ↔
      ((X =ᵐ[μ] 0 ∨ Y =ᵐ[μ] 0) ∧ v = 0) ∨
        ∃ x y, HasBochnerIntegral X x μ ∧ HasBochnerIntegral Y y μ ∧ B x y = v := by
  have hz (h : X =ᵐ[μ] 0 ∨ Y =ᵐ[μ] 0) :
      HasBochnerIntegral (fun ω ↦ B (X ω) (Y ω)) 0 μ := by
    apply HasBochnerIntegral.zero.congr
    rcases h with h | h <;> filter_upwards [h] with ω hω <;> simp [hω]
  constructor
  · intro h
    by_cases hzero : X =ᵐ[μ] 0 ∨ Y =ᵐ[μ] 0
    · exact Or.inl ⟨hzero, h.unique (hz hzero)⟩
    have hb x y : c * ‖x‖ₑ * ‖y‖ₑ ≤ ‖B x y‖ₑ := by
      rw [← toReal_le_toReal]
      · simpa using hB x y
      all_goals finiteness
    have hx := (hXY.integrable_left_of_integrable_op (B · ·) c hc hb h.integrable
      hX hY (not_or.mp hzero).2).hasBochnerIntegral
    have hy := (hXY.integrable_right_of_integrable_op (B · ·) c hc hb h.integrable
      hX hY (not_or.mp hzero).1).hasBochnerIntegral
    exact Or.inr ⟨_, _, hx, hy, (hXY.hasBochnerIntegral_bilin hx hy B).unique h⟩
  · rintro (⟨h, rfl⟩ | ⟨x, y, hx, hy, rfl⟩)
    · exact hz h
    · exact hXY.hasBochnerIntegral_bilin hx hy B

/-- The scalar product of two independent and integrable random variables is integrable. -/
theorem IndepFun.integrable_smul
    [TopologicalSpace E] [ContinuousENorm E] [SigmaAlgebra E] [OpensSigmaAlgebra E]
    [TopologicalSpace F] [ContinuousENorm F] [SigmaAlgebra F] [OpensSigmaAlgebra F]
    [SMul E F] [ContinuousSMul E F] [ENormSMulClass E F]
    {X : Ω → E} {Y : Ω → F} (hXY : X ⟂ᵢ[μ] Y) (hX : Integrable X μ) (hY : Integrable Y μ) :
    Integrable (fun ω ↦ (X ω) • (Y ω)) μ :=
  hXY.integrable_op hX hY (· • ·) (by fun_prop) 1 (by simp [enorm_smul])

/-- The product of two independent and integrable random variables is integrable. -/
theorem IndepFun.integrable_mul
    [TopologicalSpace E] [ContinuousENorm E] [Mul E] [ContinuousMul E] [ENormSMulClass E E]
    [SigmaAlgebra E] [OpensSigmaAlgebra E]
    {X Y : Ω → E} (hXY : X ⟂ᵢ[μ] Y) (hX : Integrable X μ) (hY : Integrable Y μ) :
    Integrable (X * Y) μ := hXY.integrable_smul hX hY


@[deprecated (since := "2026-04-30")] alias IndepFun.integrable_left_of_integrable_mul :=
  IndepFun.integrable_left_of_integrable_op

@[deprecated (since := "2026-04-30")] alias IndepFun.integrable_right_of_integrable_mul :=
  IndepFun.integrable_right_of_integrable_op

lemma IndepFun.hasBochnerIntegral_smul
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SigmaAlgebra E] [BorelSpace E]
    {X : Ω → 𝕜} {Y : Ω → E} {x : 𝕜} {y : E} (hXY : X ⟂ᵢ[μ] Y)
    (hX : HasBochnerIntegral X x μ) (hY : HasBochnerIntegral Y y μ) :
    HasBochnerIntegral (X • Y) (x • y) μ :=
  hXY.hasBochnerIntegral_bilin hX hY (ContinuousLinearMap.lsmul 𝕜 𝕜)

/-- The integral of a product of independent variables is the product of their integrals. -/
lemma IndepFun.hasBochnerIntegral_mul {x y : 𝕜} (hXY : X ⟂ᵢ[μ] Y)
    (hX : HasBochnerIntegral X x μ) (hY : HasBochnerIntegral Y y μ) :
    HasBochnerIntegral (X * Y) (x * y) μ :=
  hXY.hasBochnerIntegral_smul hX hY

lemma IndepFun.integral_fun_comp_smul_comp
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {f : 𝓧 → 𝕜} {g : 𝓨 → E}
    (hXY : X ⟂ᵢ[μ] Y) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hf : BochnerIntegralExists f (μ.map X)) (hg : BochnerIntegralExists g (μ.map Y)) :
    integral μ (fun ω ↦ f (X ω) • g (Y ω))
        (hXY.hasBochnerIntegral_bilin_comp_comp hX hY hf.choose_spec hg.choose_spec
          (ContinuousLinearMap.lsmul 𝕜 𝕜)).bochnerIntegralExists =
      integral μ (f ∘ X) (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists •
        integral μ (g ∘ Y) (hg.choose_spec.comp_aemeasurable hY).bochnerIntegralExists :=
  hXY.integral_bilin_comp_comp hX hY hf hg (ContinuousLinearMap.lsmul 𝕜 𝕜)

lemma IndepFun.integral_comp_smul_comp
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {f : 𝓧 → 𝕜} {g : 𝓨 → E}
    (hXY : X ⟂ᵢ[μ] Y) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hf : BochnerIntegralExists f (μ.map X)) (hg : BochnerIntegralExists g (μ.map Y)) :
    integral μ ((f ∘ X) • (g ∘ Y))
        (hXY.hasBochnerIntegral_bilin_comp_comp hX hY hf.choose_spec hg.choose_spec
          (ContinuousLinearMap.lsmul 𝕜 𝕜)).bochnerIntegralExists =
      integral μ (f ∘ X) (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists •
        integral μ (g ∘ Y) (hg.choose_spec.comp_aemeasurable hY).bochnerIntegralExists :=
  hXY.integral_bilin_comp_comp hX hY hf hg (ContinuousLinearMap.lsmul 𝕜 𝕜)

lemma IndepFun.integral_fun_smul_eq_smul_integral
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SigmaAlgebra E] [BorelSpace E]
    {X : Ω → 𝕜} {Y : Ω → E} (hXY : X ⟂ᵢ[μ] Y)
    (hX : BochnerIntegralExists X μ) (hY : BochnerIntegralExists Y μ) :
    integral μ (fun ω ↦ X ω • Y ω)
        (hXY.hasBochnerIntegral_smul hX.choose_spec hY.choose_spec).bochnerIntegralExists =
      integral μ X hX • integral μ Y hY :=
  (hXY.hasBochnerIntegral_smul (hasBochnerIntegral_integral hX)
    (hasBochnerIntegral_integral hY)).integral_eq

lemma IndepFun.integral_smul_eq_smul_integral
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SigmaAlgebra E] [BorelSpace E]
    {X : Ω → 𝕜} {Y : Ω → E} (hXY : X ⟂ᵢ[μ] Y)
    (hX : BochnerIntegralExists X μ) (hY : BochnerIntegralExists Y μ) :
    integral μ (X • Y)
        (hXY.hasBochnerIntegral_smul hX.choose_spec hY.choose_spec).bochnerIntegralExists =
      integral μ X hX • integral μ Y hY :=
  (hXY.hasBochnerIntegral_smul (hasBochnerIntegral_integral hX)
    (hasBochnerIntegral_integral hY)).integral_eq

lemma IndepFun.integral_fun_comp_mul_comp
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {f : 𝓧 → 𝕜} {g : 𝓨 → 𝕜}
    (hXY : X ⟂ᵢ[μ] Y) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hf : BochnerIntegralExists f (μ.map X)) (hg : BochnerIntegralExists g (μ.map Y)) :
    integral μ (fun ω ↦ f (X ω) * g (Y ω))
        (hXY.hasBochnerIntegral_bilin_comp_comp hX hY hf.choose_spec hg.choose_spec
          (ContinuousLinearMap.lsmul 𝕜 𝕜)).bochnerIntegralExists =
      integral μ (f ∘ X) (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists *
        integral μ (g ∘ Y) (hg.choose_spec.comp_aemeasurable hY).bochnerIntegralExists :=
  hXY.integral_bilin_comp_comp hX hY hf hg (ContinuousLinearMap.lsmul 𝕜 𝕜)

lemma IndepFun.integral_comp_mul_comp
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {f : 𝓧 → 𝕜} {g : 𝓨 → 𝕜}
    (hXY : X ⟂ᵢ[μ] Y) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hf : BochnerIntegralExists f (μ.map X)) (hg : BochnerIntegralExists g (μ.map Y)) :
    integral μ ((f ∘ X) * (g ∘ Y))
        (hXY.hasBochnerIntegral_bilin_comp_comp hX hY hf.choose_spec hg.choose_spec
          (ContinuousLinearMap.lsmul 𝕜 𝕜)).bochnerIntegralExists =
      integral μ (f ∘ X) (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists *
        integral μ (g ∘ Y) (hg.choose_spec.comp_aemeasurable hY).bochnerIntegralExists :=
  hXY.integral_bilin_comp_comp hX hY hf hg (ContinuousLinearMap.lsmul 𝕜 𝕜)

lemma IndepFun.integral_fun_mul_eq_mul_integral (hXY : X ⟂ᵢ[μ] Y)
    (hX : BochnerIntegralExists X μ) (hY : BochnerIntegralExists Y μ) :
    integral μ (fun ω ↦ X ω * Y ω)
        (hXY.hasBochnerIntegral_mul hX.choose_spec hY.choose_spec).bochnerIntegralExists =
      integral μ X hX * integral μ Y hY :=
  (hXY.hasBochnerIntegral_mul (hasBochnerIntegral_integral hX)
    (hasBochnerIntegral_integral hY)).integral_eq

lemma IndepFun.integral_mul_eq_mul_integral (hXY : X ⟂ᵢ[μ] Y)
    (hX : BochnerIntegralExists X μ) (hY : BochnerIntegralExists Y μ) :
    integral μ (X * Y)
        (hXY.hasBochnerIntegral_mul hX.choose_spec hY.choose_spec).bochnerIntegralExists =
      integral μ X hX * integral μ Y hY :=
  (hXY.hasBochnerIntegral_mul (hasBochnerIntegral_integral hX)
    (hasBochnerIntegral_integral hY)).integral_eq

end Integral

/-- Independence of functions `f` and `g` into arbitrary types is characterized by the relation
  `E[(φ ∘ f) * (ψ ∘ g)] = E[φ ∘ f] * E[ψ ∘ g]` for all measurable `φ` and `ψ` with values in `ℝ`
  satisfying appropriate integrability conditions. -/
theorem indepFun_iff_integral_comp_mul [IsFiniteMeasure μ] {β β' : Type*} {mβ : SigmaAlgebra β}
    {mβ' : SigmaAlgebra β'} {f : Ω → β} {g : Ω → β'} {hfm : Measurable f} {hgm : Measurable g} :
    f ⟂ᵢ[μ] g ↔ ∀ {φ : β → ℝ} {ψ : β' → ℝ}, Measurable φ → Measurable ψ →
      ∀ {x y}, HasBochnerIntegral (φ ∘ f) x μ → HasBochnerIntegral (ψ ∘ g) y μ →
        HasBochnerIntegral (φ ∘ f * ψ ∘ g) (x * y) μ := by
  refine ⟨fun hfg _ _ hφ hψ _ _ ↦ (hfg.comp hφ hψ).hasBochnerIntegral_mul, ?_⟩
  rw [IndepFun_iff]
  rintro h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have h₁ := (hasBochnerIntegral_one_restrict (measure_ne_top μ _)).indicator (hfm hA)
  have h₂ := (hasBochnerIntegral_one_restrict (measure_ne_top μ _)).indicator (hgm hB)
  have h₃ := (hasBochnerIntegral_one_restrict (measure_ne_top μ _)).indicator
    (MeasurableSet.inter (hfm hA) (hgm hB))
  have h' := h (measurable_one.indicator hA) (measurable_one.indicator hB)
    (h₁.congr (.of_forall fun ω ↦ by by_cases hω : f ω ∈ A <;> simp [hω]))
    (h₂.congr (.of_forall fun ω ↦ by by_cases hω : g ω ∈ B <;> simp [hω]))
  rw [← toReal_eq_toReal_iff' (measure_ne_top μ _) (mul_ne_top (measure_ne_top μ _)
    (measure_ne_top μ _)), toReal_mul]
  exact h₃.unique (h'.congr (.of_forall fun ω ↦ by
    by_cases ha : f ω ∈ A <;> by_cases hb : g ω ∈ B <;> simp [ha, hb]))

variable {ι : Type*} [Fintype ι] {𝓧 : ι → Type*} {m𝓧 : ∀ i, SigmaAlgebra (𝓧 i)}
    {X : (i : ι) → Ω → 𝓧 i} {f : (i : ι) → 𝓧 i → 𝕜}

lemma iIndepFun.hasBochnerIntegral_prod_comp (hX : iIndepFun X μ)
    (mX : ∀ i, AEMeasurable (X i) μ) {v : ι → 𝕜}
    (hf : ∀ i, HasBochnerIntegral (f i) (v i) (μ.map (X i))) :
    HasBochnerIntegral (fun ω ↦ ∏ i, f i (X i ω)) (∏ i, v i) μ := by
  have := hX.isProbabilityMeasure
  have h := HasBochnerIntegral.fintype_prod hf
  rw [← hX.map_fun_eq_pi_map mX] at h
  have he := h.comp_aemeasurable (AEMeasurable.of_eval mX)
  exact he

lemma iIndepFun.integral_fun_prod_comp (hX : iIndepFun X μ)
    (mX : ∀ i, AEMeasurable (X i) μ)
    (hf : ∀ i, BochnerIntegralExists (f i) (μ.map (X i))) :
    integral μ (fun ω ↦ ∏ i, f i (X i ω))
        (hX.hasBochnerIntegral_prod_comp mX (fun i ↦ (hf i).choose_spec)).bochnerIntegralExists =
      ∏ i, integral μ (f i ∘ X i)
        ((hf i).choose_spec.comp_aemeasurable (mX i)).bochnerIntegralExists := by
  refine (hX.hasBochnerIntegral_prod_comp mX
    (fun i ↦ hasBochnerIntegral_integral (hf i))).integral_eq.trans ?_
  exact Finset.prod_congr rfl fun i _ ↦
    ((hasBochnerIntegral_integral (hf i)).comp_aemeasurable (mX i)).integral_eq.symm

lemma iIndepFun.integral_prod_comp (hX : iIndepFun X μ)
    (mX : ∀ i, AEMeasurable (X i) μ)
    (hf : ∀ i, BochnerIntegralExists (f i) (μ.map (X i))) :
    integral μ (∏ i, f i ∘ X i)
        ((hX.hasBochnerIntegral_prod_comp mX fun i ↦ (hf i).choose_spec).congr
          (.of_forall fun ω ↦ by simp)).bochnerIntegralExists =
      ∏ i, integral μ (f i ∘ X i)
        ((hf i).choose_spec.comp_aemeasurable (mX i)).bochnerIntegralExists := by
  refine (integral_congr_ae (g := fun ω ↦ ∏ i, f i (X i ω)) (.of_forall fun ω ↦ by simp) _).trans ?_
  exact hX.integral_fun_prod_comp mX hf

variable {X : (i : ι) → Ω → 𝕜}

lemma iIndepFun.hasBochnerIntegral_prod (hX : iIndepFun X μ) {v : ι → 𝕜}
    (h : ∀ i, HasBochnerIntegral (X i) (v i) μ) :
    HasBochnerIntegral (∏ i, X i) (∏ i, v i) μ := by
  have he := hX.hasBochnerIntegral_prod_comp (f := fun _ ↦ id)
    (fun i ↦ (h i).integrable.aemeasurable)
    (fun i ↦ (hasBochnerIntegral_map_iff (h i).integrable.aemeasurable
      aestronglyMeasurable_id).mpr (h i))
  exact he.congr (.of_forall fun ω ↦ by simp)

lemma iIndepFun.integral_prod_eq_prod_integral (hX : iIndepFun X μ)
    (h : ∀ i, BochnerIntegralExists (X i) μ) :
    integral μ (∏ i, X i)
        (hX.hasBochnerIntegral_prod (fun i ↦ (h i).choose_spec)).bochnerIntegralExists =
      ∏ i, integral μ (X i) (h i) :=
  (hX.hasBochnerIntegral_prod fun i ↦ hasBochnerIntegral_integral (h i)).integral_eq

lemma iIndepFun.integral_fun_prod_eq_prod_integral (hX : iIndepFun X μ)
    (h : ∀ i, BochnerIntegralExists (X i) μ) :
    integral μ (fun ω ↦ ∏ i, X i ω)
        ((hX.hasBochnerIntegral_prod fun i ↦ (h i).choose_spec).congr
          (.of_forall fun ω ↦ by simp)).bochnerIntegralExists =
      ∏ i, integral μ (X i) (h i) :=
  ((hX.hasBochnerIntegral_prod fun i ↦ hasBochnerIntegral_integral (h i)).congr
    (.of_forall fun ω ↦ by simp)).integral_eq

section SetIntegral

variable {Ω 𝓧 : Type*} {m mΩ : SigmaAlgebra Ω} {P : Measure Ω} [m𝓧 : SigmaAlgebra 𝓧]
  {X : Ω → 𝓧} {A : Set Ω}

lemma Indep.map_restrict_eq_smul_map (hm : m ≤ mΩ) (hind : Indep m (m𝓧.comap X) P)
    (hX : AEMeasurable X P) (hA : A ∈ m) :
    (P.restrict A).map X hX.restrict = P A • P.map X hX := by
  ext t ht
  rw [Measure.map_apply ht, Measure.restrict_apply' (hm hA), Set.inter_comm,
    (Indep_iff _ _ _).mp hind _ _ hA ⟨t, ht, rfl⟩, Measure.smul_apply,
    Measure.map_apply ht, smul_eq_mul]

lemma Indep.hasBochnerIntegral_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : m ≤ mΩ) {f : 𝓧 → E} (hind : Indep m (m𝓧.comap X) P)
    (hX : AEMeasurable X P) (hA : A ∈ m) {v : E}
    (hf : HasBochnerIntegral f v (P.map X)) (hμA : P A ≠ ∞ := by finiteness) :
    HasBochnerIntegral (f ∘ X) (P.real A • v) (P.restrict A) := by
  have he := hind.map_restrict_eq_smul_map hm hX hA
  have hi := hf.smul_measure hμA
  rw [← he] at hi
  exact hi.comp_aemeasurable hX.restrict

/-- An infinite independent event forces any integrable function of the variable to
vanish almost everywhere on the event. -/
lemma Indep.hasBochnerIntegral_restrict_of_measure_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : m ≤ mΩ) {f : 𝓧 → E} (hind : Indep m (m𝓧.comap X) P)
    (hX : AEMeasurable X P) (hA : A ∈ m) (hf : Integrable f (P.map X)) (hμA : P A = ∞) :
    HasBochnerIntegral (f ∘ X) 0 (P.restrict A) := by
  have he := hind.map_restrict_eq_smul_map hm hX hA
  have hi : Integrable f ((P.restrict A).map X hX.restrict) :=
    hf.mono_measure (Measure.map_mono_of_aemeasurable Measure.restrict_le_self hX)
  rw [hμA] at he
  rw [he] at hi
  have h := hasBochnerIntegral_top_smul_measure_iff.mpr
    ⟨integrable_top_smul_measure_iff.mp hi, rfl⟩
  rw [← he] at h
  exact h.comp_aemeasurable hX.restrict

lemma Indep.setIntegral_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : m ≤ mΩ) {f : 𝓧 → E} (hind : Indep m (m𝓧.comap X) P)
    (hX : AEMeasurable X P) (hA : A ∈ m) (hf : BochnerIntegralExists f (P.map X))
    (hμA : P A ≠ ∞ := by finiteness) :
    integral (P.restrict A) (f ∘ X)
        (hind.hasBochnerIntegral_restrict hm hX hA hf.choose_spec hμA).bochnerIntegralExists =
      P.real A •
        integral P (f ∘ X) (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists := by
  rw [← integral_map hX hf.integrable.1 (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists]
  exact (hind.hasBochnerIntegral_restrict hm hX hA (hasBochnerIntegral_integral hf) hμA).integral_eq

lemma Indep.setIntegral_eq_mul (hm : m ≤ mΩ) {f : 𝓧 → ℝ} (hind : Indep m (m𝓧.comap X) P)
    (hX : AEMeasurable X P) (hA : A ∈ m) (hf : BochnerIntegralExists f (P.map X))
    (hμA : P A ≠ ∞ := by finiteness) :
    integral (P.restrict A) (f ∘ X)
        (hind.hasBochnerIntegral_restrict hm hX hA hf.choose_spec hμA).bochnerIntegralExists =
      P.real A * integral P (f ∘ X) (hf.choose_spec.comp_aemeasurable hX).bochnerIntegralExists :=
  hind.setIntegral_eq_smul hm hX hA hf hμA

end SetIntegral

end ProbabilityTheory
