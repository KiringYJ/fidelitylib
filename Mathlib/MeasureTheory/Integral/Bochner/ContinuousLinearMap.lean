/-
Copyright (c) 2020 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov
-/
module

public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.MeasureTheory.Integral.Bochner.Real
public import Mathlib.Topology.ContinuousMap.ContinuousMapZero
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Continuous linear maps and Bochner integrals

A continuous additive map between normed real vector spaces is real-linear. Thus all
continuous semilinear maps considered here preserve existence of a Bochner integral
in the target. Even isometries need not reflect existence in an incomplete source.

Testing against continuous real linear functionals characterizes the value of an
integrable function. This reduces the change-of-density identity to real integrals
without any completeness assumption.
-/

public section

open MeasureTheory RCLike UniformSpace
open scoped ENNReal NNReal

variable {X Y E F Fₗ : Type*} [SigmaAlgebra X] {μ : Measure X} {𝕜 𝕜' : Type*} [RCLike 𝕜]
  [RCLike 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F]
  [NormedAddCommGroup Fₗ] [NormedSpace 𝕜 Fₗ] {p : ℝ≥0∞}

variable [NormedSpace ℝ F] [NormedSpace ℝ Fₗ] {σ : 𝕜 →+* 𝕜'}

namespace ContinuousLinearMap

section Lp

variable [RingHomIsometric σ]

theorem integral_compLp (L : E →SL[σ] F) (φ : Lp E p μ)
    (hφ : BochnerIntegralExists (fun x ↦ L (φ x)) μ := by bochner_integral_exists) :
    integral μ (L.compLp φ) (hφ.congr (ae_eq_symm (L.coeFn_compLp φ))) = ∫ x, L (φ x) ∂μ :=
  (integral_congr_ae (ae_eq_symm (L.coeFn_compLp φ)) hφ).symm

theorem setIntegral_compLp (L : E →SL[σ] F) (φ : Lp E p μ) {s : Set X}
    (hφ : BochnerIntegralExists (fun x ↦ L (φ x)) (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict s) (L.compLp φ)
      (hφ.congr (ae_restrict_of_ae (ae_eq_symm (L.coeFn_compLp φ)))) =
      ∫ x in s, L (φ x) ∂μ :=
  (integral_congr_ae (ae_restrict_of_ae (ae_eq_symm (L.coeFn_compLp φ))) hφ).symm

theorem continuous_integral_comp_L1 (L : E →SL[σ] F)
    (h : ∀ φ : X →₁[μ] E, BochnerIntegralExists (fun x ↦ L (φ x)) μ := by
      intro φ
      exact (L.integrable_comp (L1.integrable_coeFn φ)).bochnerIntegralExists) :
    Continuous fun φ : X →₁[μ] E ↦ integral μ (fun x ↦ L (φ x)) (h φ) := by
  apply (Completion.isUniformInducing_coe F).isInducing.continuous_iff.mpr
  convert! L1.completedIntegral.continuous.comp (L.compLpL 1 μ).continuous using 1
  funext φ
  simp only [Function.comp_apply, ← (hasBochnerIntegral_integral (h φ)).completedIntegral_eq]
  exact congrArg L1.completedIntegral
    (Lp.ext ((h φ).integrable.coeFn_toL1.trans (L.coeFn_compLpL φ).symm))

end Lp

end ContinuousLinearMap

variable [NormedSpace ℝ E]

theorem MeasureTheory.HasBochnerIntegral.continuousSemilinearMap {φ : X → E} {v : E}
    (h : HasBochnerIntegral φ v μ) (L : E →SL[σ] F) :
    HasBochnerIntegral (fun x ↦ L (φ x)) (L v) μ :=
  h.continuousLinearMap (L.toAddMonoidHom.toRealLinearMap L.continuous)

theorem MeasureTheory.BochnerIntegralExists.continuousSemilinearMap {φ : X → E}
    (h : BochnerIntegralExists φ μ) (L : E →SL[σ] F) :
    BochnerIntegralExists (fun x ↦ L (φ x)) μ :=
  (h.choose_spec.continuousSemilinearMap L).bochnerIntegralExists

namespace ContinuousLinearMap

theorem integral_comp_commSL (L : E →SL[σ] F) {φ : X → E} (hφ : BochnerIntegralExists φ μ) :
    integral μ (fun x ↦ L (φ x)) (hφ.continuousSemilinearMap L) = L (integral μ φ) :=
  ((hasBochnerIntegral_integral hφ).continuousSemilinearMap L).integral_eq

theorem integral_comp_comm (L : E →L[𝕜] Fₗ) {φ : X → E} (hφ : BochnerIntegralExists φ μ) :
    integral μ (fun x ↦ L (φ x)) (hφ.continuousSemilinearMap L) = L (integral μ φ) :=
  L.integral_comp_commSL hφ

theorem integral_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] {φ : X → H →L[𝕜] E}
    (hφ : BochnerIntegralExists φ μ) (v : H) :
    (∫ x, φ x ∂μ) v =
      integral μ (fun x ↦ φ x v) (hφ.continuousSemilinearMap (apply 𝕜 E v)) :=
  ((apply 𝕜 E v).integral_comp_comm hφ).symm

theorem _root_.ContinuousMultilinearMap.integral_apply {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace 𝕜 (M i)]
    {φ : X → ContinuousMultilinearMap 𝕜 M E} (hφ : BochnerIntegralExists φ μ) (m : ∀ i, M i) :
    (∫ x, φ x ∂μ) m = integral μ (fun x ↦ φ x m)
      (hφ.continuousSemilinearMap (ContinuousMultilinearMap.apply 𝕜 M E m)) :=
  ((ContinuousMultilinearMap.apply 𝕜 M E m).integral_comp_comm hφ).symm

/-- In a complete source, an antilipschitz map lets us verify integrability after composition. -/
theorem integral_comp_comm' [CompleteSpace E] (L : E →L[𝕜] Fₗ) {K}
    (hL : AntilipschitzWith K L) (φ : X → E) (h : Integrable (L ∘ φ) μ) :
    let hφ := (LipschitzWith.integrable_comp_iff_of_antilipschitz
      L.lipschitzWith hL L.map_zero).mp h
    integral μ (L ∘ φ) (hφ.bochnerIntegralExists.continuousSemilinearMap L) =
      L (integral μ φ hφ.bochnerIntegralExists) :=
  L.integral_comp_comm ((LipschitzWith.integrable_comp_iff_of_antilipschitz
    L.lipschitzWith hL L.map_zero).mp h).bochnerIntegralExists

theorem integral_comp_L1_comm (L : E →L[𝕜] Fₗ) (φ : X →₁[μ] E)
    (hφ : BochnerIntegralExists φ μ := by
      exact (L1.integrable_coeFn φ).bochnerIntegralExists) :
    integral μ (fun x ↦ L (φ x)) (hφ.continuousSemilinearMap L) = L (∫ x, φ x ∂μ) :=
  L.integral_comp_comm hφ

end ContinuousLinearMap

section Equiv

variable [NormedSpace 𝕜 F]

theorem LinearIsometry.integral_comp_comm (L : E →ₗᵢ[𝕜] F) (φ : X → E)
    (hφ : BochnerIntegralExists φ μ := by bochner_integral_exists) :
    integral μ (fun x ↦ L (φ x)) (hφ.continuousSemilinearMap L.toContinuousLinearMap) =
      L (∫ x, φ x ∂μ) :=
  L.toContinuousLinearMap.integral_comp_comm hφ

theorem ContinuousLinearEquiv.integral_comp_comm (L : E ≃L[𝕜] F) (φ : X → E)
    (hφ : BochnerIntegralExists φ μ := by bochner_integral_exists) :
    integral μ (fun x ↦ L (φ x)) (hφ.continuousSemilinearMap L.toContinuousLinearMap) =
      L (∫ x, φ x ∂μ) :=
  L.toContinuousLinearMap.integral_comp_comm hφ

theorem ContinuousLinearEquiv.bochnerIntegralExists_comp_iff (L : E ≃L[𝕜] F) {φ : X → E} :
    BochnerIntegralExists (fun x ↦ L (φ x)) μ ↔ BochnerIntegralExists φ μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.continuousSemilinearMap L.toContinuousLinearMap⟩
  exact (h.continuousSemilinearMap L.symm.toContinuousLinearMap).congr
    (Filter.Eventually.of_forall fun x ↦ L.symm_apply_apply _)

end Equiv

section ContinuousMap

variable [TopologicalSpace Y] [CompactSpace Y]

lemma ContinuousMap.integral_apply {f : X → C(Y, E)} (hf : BochnerIntegralExists f μ) (y : Y) :
    (∫ x, f x ∂μ) y =
      integral μ (fun x ↦ f x y) (hf.continuousLinearMap (ContinuousMap.evalCLM ℝ y)) :=
  (integral_continuousLinearMap (ContinuousMap.evalCLM ℝ y) hf).symm

open scoped ContinuousMapZero in
theorem ContinuousMapZero.integral_apply {R : Type*} [NormedCommRing R] [Zero Y]
    [NormedAlgebra ℝ R] {f : X → C(Y, R)₀} (hf : BochnerIntegralExists f μ) (y : Y) :
    (∫ (x : X), f x ∂μ) y =
      integral μ (fun x ↦ f x y) (hf.continuousLinearMap (ContinuousMapZero.evalCLM ℝ y)) :=
  (integral_continuousLinearMap (ContinuousMapZero.evalCLM ℝ y) hf).symm

end ContinuousMap

@[norm_cast]
theorem integral_ofReal {f : X → ℝ} (hf : Integrable f μ) :
    integral μ (fun x ↦ (f x : 𝕜)) hf.ofReal.bochnerIntegralExists = ↑(∫ x, f x ∂μ) :=
  (@RCLike.ofRealLI 𝕜 _).integral_comp_comm f hf.bochnerIntegralExists

@[norm_cast]
theorem integral_complex_ofReal {f : X → ℝ} (hf : Integrable f μ) :
    integral μ (fun x ↦ (f x : ℂ)) hf.ofReal.bochnerIntegralExists = ∫ x, f x ∂μ :=
  integral_ofReal hf

theorem integral_re {f : X → 𝕜} (hf : Integrable f μ) :
    integral μ (fun x ↦ RCLike.re (f x)) hf.re.bochnerIntegralExists =
      RCLike.re (∫ x, f x ∂μ) :=
  integral_continuousLinearMap (@RCLike.reCLM 𝕜 _) hf.bochnerIntegralExists

theorem integral_im {f : X → 𝕜} (hf : Integrable f μ) :
    integral μ (fun x ↦ RCLike.im (f x)) hf.im.bochnerIntegralExists =
      RCLike.im (∫ x, f x ∂μ) :=
  integral_continuousLinearMap (@RCLike.imCLM 𝕜 _) hf.bochnerIntegralExists

open scoped ComplexConjugate in
theorem integral_conj {f : X → 𝕜} (hf : Integrable f μ) :
    integral μ (fun x ↦ conj (f x))
      (hf.bochnerIntegralExists.continuousLinearMap
        (@RCLike.conjLIE 𝕜 _).toLinearIsometry.toContinuousLinearMap) =
      conj (∫ x, f x ∂μ) :=
  (@RCLike.conjLIE 𝕜 _).toLinearIsometry.integral_comp_comm f hf.bochnerIntegralExists

theorem integral_re_add_im {f : X → 𝕜} (hf : Integrable f μ) :
    ((integral μ (fun x ↦ re (f x)) hf.re.bochnerIntegralExists : ℝ) : 𝕜) +
      ((integral μ (fun x ↦ im (f x)) hf.im.bochnerIntegralExists : ℝ) : 𝕜) * RCLike.I =
        ∫ x, f x ∂μ := by
  rw [integral_re hf, integral_im hf, RCLike.re_add_im]

theorem integral_coe_re_add_coe_im {f : X → 𝕜} (hf : Integrable f μ) :
    integral μ (fun x ↦ (re (f x) : 𝕜)) hf.re.ofReal.bochnerIntegralExists +
      integral μ (fun x ↦ (im (f x) : 𝕜)) hf.im.ofReal.bochnerIntegralExists * RCLike.I =
        ∫ x, f x ∂μ := by
  rw [integral_ofReal hf.re, integral_ofReal hf.im]
  exact integral_re_add_im hf

theorem setIntegral_re_add_im {f : X → 𝕜} {i : Set X} (hf : IntegrableOn f i μ) :
    ((integral (μ.restrict i) (fun x ↦ re (f x)) hf.re.bochnerIntegralExists : ℝ) : 𝕜) +
      ((integral (μ.restrict i) (fun x ↦ im (f x)) hf.im.bochnerIntegralExists : ℝ) : 𝕜) *
        RCLike.I = integral (μ.restrict i) f (Integrable.bochnerIntegralExists hf) :=
  integral_re_add_im hf

lemma swap_integral (f : X → E × F) (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    (∫ x, f x ∂μ).swap = integral μ (fun x ↦ (f x).swap)
      (hf.continuousLinearMap (ContinuousLinearEquiv.prodComm ℝ E F).toContinuousLinearMap) :=
  ((ContinuousLinearEquiv.prodComm ℝ E F).integral_comp_comm f hf).symm

theorem fst_integral {f : X → E × F} (hf : BochnerIntegralExists f μ) :
    (∫ x, f x ∂μ).1 =
      integral μ (fun x ↦ (f x).1) (hf.continuousLinearMap (ContinuousLinearMap.fst ℝ E F)) :=
  (integral_continuousLinearMap (ContinuousLinearMap.fst ℝ E F) hf).symm

theorem snd_integral {f : X → E × F} (hf : BochnerIntegralExists f μ) :
    (∫ x, f x ∂μ).2 =
      integral μ (fun x ↦ (f x).2) (hf.continuousLinearMap (ContinuousLinearMap.snd ℝ E F)) :=
  (integral_continuousLinearMap (ContinuousLinearMap.snd ℝ E F) hf).symm

theorem MeasureTheory.HasBochnerIntegral.prodMk {f : X → E} {g : X → F} {v : E} {w : F}
    (hf : HasBochnerIntegral f v μ) (hg : HasBochnerIntegral g w μ) :
    HasBochnerIntegral (fun x ↦ (f x, g x)) (v, w) μ := by
  have h := (hf.continuousLinearMap (ContinuousLinearMap.inl ℝ E F)).add
    (hg.continuousLinearMap (ContinuousLinearMap.inr ℝ E F))
  simpa [Function.comp_def, Pi.add_def, Prod.mk_add_mk] using h

theorem MeasureTheory.BochnerIntegralExists.prodMk {f : X → E} {g : X → F}
    (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g μ) :
    BochnerIntegralExists (fun x ↦ (f x, g x)) μ :=
  (hf.choose_spec.prodMk hg.choose_spec).bochnerIntegralExists

theorem integral_pair {f : X → E} {g : X → F}
    (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g μ) :
    integral μ (fun x ↦ (f x, g x)) (hf.prodMk hg) = (∫ x, f x ∂μ, ∫ x, g x ∂μ) :=
  ((hasBochnerIntegral_integral hf).prodMk (hasBochnerIntegral_integral hg)).integral_eq

theorem integral_smul_const {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (f : X → 𝕜) (c : E) (hf : Integrable f μ := by fun_prop) :
    integral μ (fun x ↦ f x • c)
      (hf.bochnerIntegralExists.continuousSemilinearMap ((1 : 𝕜 →L[𝕜] 𝕜).smulRight c)) =
        (∫ x, f x ∂μ) • c :=
  ((1 : 𝕜 →L[𝕜] 𝕜).smulRight c).integral_comp_comm hf.bochnerIntegralExists

lemma integral_const_mul_of_integrable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {f : X → A} (hf : BochnerIntegralExists f μ)
    {c : A} :
    integral μ (fun x ↦ c * f x) (hf.continuousLinearMap (ContinuousLinearMap.mul ℝ A c)) =
      c * ∫ x, f x ∂μ :=
  integral_continuousLinearMap (ContinuousLinearMap.mul ℝ A c) hf

lemma integral_mul_const_of_integrable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {f : X → A} (hf : BochnerIntegralExists f μ)
    {c : A} :
    integral μ (fun x ↦ f x * c) (hf.continuousLinearMap ((ContinuousLinearMap.mul ℝ A).flip c)) =
      (∫ x, f x ∂μ) * c :=
  integral_continuousLinearMap ((ContinuousLinearMap.mul ℝ A).flip c) hf

/-- An integrable function integrates to a given vector if and only if every bounded real
linear functional gives the corresponding real integral. The integrability premise remains
essential, even when all scalar integrals exist. -/
theorem MeasureTheory.hasBochnerIntegral_iff_forall_dual {g : X → E} (hg : Integrable g μ)
    {v : E} :
    HasBochnerIntegral g v μ ↔
      ∀ L : E →L[ℝ] ℝ, HasBochnerIntegral (L ∘ g) (L v) μ := by
  refine ⟨fun h L ↦ h.continuousLinearMap L, fun h ↦ ⟨hg, ?_⟩⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  let J : E →L[ℝ] Completion E := Completion.toComplL
  have hJ : HasBochnerIntegral (J ∘ g) (L1.completedIntegral (hg.toL1 g)) μ := by
    rw [L1.completedIntegral_apply]
    exact (J.integrable_comp hg).hasBochnerIntegral
  exact (hJ.continuousLinearMap L).unique (h (L.comp J))

section WithDensity

private theorem integral_withDensity_real {f : X → ℝ≥0} (hf : AEMeasurable f μ) {g : X → ℝ}
    (hg : Integrable g (μ.withDensity fun x ↦ f x)) :
    integral (μ.withDensity fun x ↦ f x) g hg.bochnerIntegralExists =
      integral μ (fun x ↦ f x • g x)
        ((integrable_withDensity_iff_integrable_smul₀ hf).mp hg).bochnerIntegralExists := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      ((integrable_withDensity_iff_integrable_smul₀ hf).mp hg),
    lintegral_withDensity_eq_lintegral_mul₀' hf.coe_nnreal_ennreal hg.aemeasurable.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul₀' (g := fun x ↦ ENNReal.ofReal (-g x))
      hf.coe_nnreal_ennreal hg.neg.aemeasurable.ennreal_ofReal]
  simp only [Pi.mul_apply, NNReal.smul_def, smul_eq_mul, ← mul_neg,
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- Changing the density preserves the specifying relation, including when the target is
incomplete. Integrability transports along the density and the value is tested by real linear
functionals. -/
theorem MeasureTheory.hasBochnerIntegral_withDensity_iff {f : X → ℝ≥0} (hf : AEMeasurable f μ)
    {g : X → E} {v : E} :
    HasBochnerIntegral g v (μ.withDensity fun x ↦ f x) ↔
      HasBochnerIntegral (fun x ↦ f x • g x) v μ := by
  have hi := integrable_withDensity_iff_integrable_smul₀ (g := g) hf
  by_cases hg : Integrable g (μ.withDensity fun x ↦ f x)
  · rw [hasBochnerIntegral_iff_forall_dual hg, hasBochnerIntegral_iff_forall_dual (hi.mp hg)]
    refine forall_congr' fun L ↦ ?_
    have he : (L ∘ fun x ↦ f x • g x) = fun x ↦ f x • (L ∘ g) x := by
      ext x
      simp [NNReal.smul_def]
    have hL : Integrable (L ∘ g) (μ.withDensity fun x ↦ f x) := L.integrable_comp hg
    rw [he, ← integral_eq_iff_hasBochnerIntegral hL.bochnerIntegralExists,
      integral_withDensity_real hf hL, integral_eq_iff_hasBochnerIntegral]
  exact iff_of_false (fun h ↦ hg h.integrable) (fun h ↦ hg (hi.mpr h.integrable))

theorem MeasureTheory.bochnerIntegralExists_withDensity_iff {f : X → ℝ≥0}
    (hf : AEMeasurable f μ) {g : X → E} :
    BochnerIntegralExists g (μ.withDensity fun x ↦ f x) ↔
      BochnerIntegralExists (fun x ↦ f x • g x) μ :=
  exists_congr fun _ ↦ hasBochnerIntegral_withDensity_iff hf

theorem MeasureTheory.hasBochnerIntegral_withDensity_toReal_iff {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hf_top : ∀ᵐ x ∂μ, f x < ∞) {g : X → E} {v : E} :
    HasBochnerIntegral g v (μ.withDensity f) ↔
      HasBochnerIntegral (fun x ↦ (f x).toReal • g x) v μ := by
  rw [← withDensity_congr_ae (coe_toNNReal_ae_eq hf_top),
    hasBochnerIntegral_withDensity_iff hf.ennreal_toNNReal]
  rfl

theorem MeasureTheory.bochnerIntegralExists_withDensity_toReal_iff {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hf_top : ∀ᵐ x ∂μ, f x < ∞) {g : X → E} :
    BochnerIntegralExists g (μ.withDensity f) ↔
      BochnerIntegralExists (fun x ↦ (f x).toReal • g x) μ :=
  exists_congr fun _ ↦ hasBochnerIntegral_withDensity_toReal_iff hf hf_top

theorem integral_withDensity_eq_integral_smul₀ {f : X → ℝ≥0} (hf : AEMeasurable f μ)
    (g : X → E)
    (hg : BochnerIntegralExists g (μ.withDensity fun x ↦ f x) := by bochner_integral_exists) :
    (∫ x, g x ∂μ.withDensity (fun x ↦ f x)) =
      integral μ (fun x ↦ f x • g x) ((bochnerIntegralExists_withDensity_iff hf).mp hg) :=
  ((hasBochnerIntegral_withDensity_iff hf).mp (hasBochnerIntegral_integral hg)).integral_eq.symm

theorem integral_withDensity_eq_integral_smul {f : X → ℝ≥0} (hf : Measurable f) (g : X → E)
    (hg : BochnerIntegralExists g (μ.withDensity fun x ↦ f x) := by bochner_integral_exists) :
    (∫ x, g x ∂μ.withDensity (fun x ↦ f x)) =
      integral μ (fun x ↦ f x • g x)
        ((bochnerIntegralExists_withDensity_iff hf.aemeasurable).mp hg) :=
  integral_withDensity_eq_integral_smul₀ hf.aemeasurable g hg

theorem integral_withDensity_eq_integral_toReal_smul₀ {f : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hf_top : ∀ᵐ x ∂μ, f x < ∞) (g : X → E)
    (hg : BochnerIntegralExists g (μ.withDensity f) := by bochner_integral_exists) :
    ∫ x, g x ∂μ.withDensity f = integral μ (fun x ↦ (f x).toReal • g x)
      ((bochnerIntegralExists_withDensity_toReal_iff hf hf_top).mp hg) :=
  ((hasBochnerIntegral_withDensity_toReal_iff hf hf_top).mp
    (hasBochnerIntegral_integral hg)).integral_eq.symm

theorem integral_withDensity_eq_integral_toReal_smul {f : X → ℝ≥0∞} (hf : Measurable f)
    (hf_top : ∀ᵐ x ∂μ, f x < ∞) (g : X → E)
    (hg : BochnerIntegralExists g (μ.withDensity f) := by bochner_integral_exists) :
    ∫ x, g x ∂μ.withDensity f = integral μ (fun x ↦ (f x).toReal • g x)
      ((bochnerIntegralExists_withDensity_toReal_iff hf.aemeasurable hf_top).mp hg) :=
  integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable hf_top g hg

theorem setIntegral_withDensity_eq_setIntegral_smul₀ {f : X → ℝ≥0} {s : Set X}
    (hf : AEMeasurable f (μ.restrict s)) (g : X → E) (hs : MeasurableSet s)
    (hg : BochnerIntegralExists g ((μ.withDensity (fun x ↦ f x)).restrict s) := by
      bochner_integral_exists) :
    (∫ x in s, g x ∂μ.withDensity (fun x ↦ f x)) = integral (μ.restrict s) (fun x ↦ f x • g x)
      ((bochnerIntegralExists_withDensity_iff hf).mp
        (by rwa [← restrict_withDensity hs])) := by
  apply (integral_eq_iff_hasBochnerIntegral hg).mpr
  rw [restrict_withDensity hs, hasBochnerIntegral_withDensity_iff hf]
  exact hasBochnerIntegral_integral _

theorem setIntegral_withDensity_eq_setIntegral_toReal_smul₀ {f : X → ℝ≥0∞} {s : Set X}
    (hf : AEMeasurable f (μ.restrict s))
    (hf_top : ∀ᵐ x ∂μ.restrict s, f x < ∞) (g : X → E) (hs : MeasurableSet s)
    (hg : BochnerIntegralExists g ((μ.withDensity f).restrict s) := by
      bochner_integral_exists) :
    (∫ x in s, g x ∂μ.withDensity f) = integral (μ.restrict s) (fun x ↦ (f x).toReal • g x)
      ((bochnerIntegralExists_withDensity_toReal_iff hf hf_top).mp
        (by rwa [← restrict_withDensity hs])) := by
  apply (integral_eq_iff_hasBochnerIntegral hg).mpr
  rw [restrict_withDensity hs, hasBochnerIntegral_withDensity_toReal_iff hf hf_top]
  exact hasBochnerIntegral_integral _

theorem setIntegral_withDensity_eq_setIntegral_smul {f : X → ℝ≥0} (hf : Measurable f)
    (g : X → E) {s : Set X} (hs : MeasurableSet s)
    (hg : BochnerIntegralExists g ((μ.withDensity (fun x ↦ f x)).restrict s) := by
      bochner_integral_exists) :
    (∫ x in s, g x ∂μ.withDensity (fun x ↦ f x)) = integral (μ.restrict s) (fun x ↦ f x • g x)
      ((bochnerIntegralExists_withDensity_iff hf.aemeasurable).mp
        (by rwa [← restrict_withDensity hs])) :=
  setIntegral_withDensity_eq_setIntegral_smul₀ hf.aemeasurable g hs hg

theorem setIntegral_withDensity_eq_setIntegral_toReal_smul {f : X → ℝ≥0∞} {s : Set X}
    (hf : Measurable f)
    (hf_top : ∀ᵐ x ∂μ.restrict s, f x < ∞) (g : X → E) (hs : MeasurableSet s)
    (hg : BochnerIntegralExists g ((μ.withDensity f).restrict s) := by
      bochner_integral_exists) :
    (∫ x in s, g x ∂μ.withDensity f) = integral (μ.restrict s) (fun x ↦ (f x).toReal • g x)
      ((bochnerIntegralExists_withDensity_toReal_iff hf.aemeasurable hf_top).mp
        (by rwa [← restrict_withDensity hs])) :=
  setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf.aemeasurable hf_top g hs hg

theorem setIntegral_withDensity_eq_setIntegral_smul₀' [SFinite μ] {f : X → ℝ≥0} (s : Set X)
    (hf : AEMeasurable f (μ.restrict s)) (g : X → E)
    (hg : BochnerIntegralExists g ((μ.withDensity (fun x ↦ f x)).restrict s) := by
      bochner_integral_exists) :
    (∫ x in s, g x ∂μ.withDensity (fun x ↦ f x)) = integral (μ.restrict s) (fun x ↦ f x • g x)
      ((bochnerIntegralExists_withDensity_iff hf).mp
        (by rwa [← restrict_withDensity' s])) := by
  apply (integral_eq_iff_hasBochnerIntegral hg).mpr
  rw [restrict_withDensity' s, hasBochnerIntegral_withDensity_iff hf]
  exact hasBochnerIntegral_integral _

theorem setIntegral_withDensity_eq_setIntegral_toReal_smul₀' [SFinite μ] {f : X → ℝ≥0∞} (s : Set X)
    (hf : AEMeasurable f (μ.restrict s))
    (hf_top : ∀ᵐ x ∂μ.restrict s, f x < ∞) (g : X → E)
    (hg : BochnerIntegralExists g ((μ.withDensity f).restrict s) := by
      bochner_integral_exists) :
    (∫ x in s, g x ∂μ.withDensity f) = integral (μ.restrict s) (fun x ↦ (f x).toReal • g x)
      ((bochnerIntegralExists_withDensity_toReal_iff hf hf_top).mp
        (by rwa [← restrict_withDensity' s])) := by
  apply (integral_eq_iff_hasBochnerIntegral hg).mpr
  rw [restrict_withDensity' s, hasBochnerIntegral_withDensity_toReal_iff hf hf_top]
  exact hasBochnerIntegral_integral _

theorem setIntegral_withDensity_eq_setIntegral_toReal_smul' [SFinite μ] {f : X → ℝ≥0∞} (s : Set X)
    (hf : Measurable f)
    (hf_top : ∀ᵐ x ∂μ.restrict s, f x < ∞) (g : X → E)
    (hg : BochnerIntegralExists g ((μ.withDensity f).restrict s) := by
      bochner_integral_exists) :
    (∫ x in s, g x ∂μ.withDensity f) = integral (μ.restrict s) (fun x ↦ (f x).toReal • g x)
      ((bochnerIntegralExists_withDensity_toReal_iff hf.aemeasurable hf_top).mp
        (by rwa [← restrict_withDensity' s])) :=
  setIntegral_withDensity_eq_setIntegral_toReal_smul₀' s hf.aemeasurable hf_top g hg

end WithDensity
