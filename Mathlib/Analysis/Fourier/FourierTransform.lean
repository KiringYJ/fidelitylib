/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler, Yi-Jing Tseng
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Fourier integral and its domain

For a pairing `L` and a unitary additive character `e`, the Fourier integral at `w`
is the Bochner integral of `v ↦ e (-L v w) • f v`. The relation
`VectorFourier.HasFourierIntegral` specifies a value at one frequency. The checked
projection `VectorFourier.fourierIntegral` takes the corresponding existence proof.

With a continuous pairing and character the integrand has integrable norm and is a.e.
strongly measurable exactly when `f` is integrable. In a complete target this suffices
for all the values. In general membership in the target must also hold at each
requested frequency. The notation `𝓕` and `𝓕⁻` acts on the whole-function domain
`Real.fourierDomain`. The negative sign in the forward transform gives
the usual phase `exp (-2πi⟪v, w⟫)`.
-/

@[expose] public section

noncomputable section

local notation "𝕊" => Circle

open MeasureTheory Filter

open scoped Topology

/-! ## Fourier theory for functions on general vector spaces -/

namespace VectorFourier

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V] [SigmaAlgebra V]
  {W : Type*} [AddCommGroup W] [Module 𝕜 W]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

section Defs

/-- The Fourier integral of `f` at frequency `w` has value `z` in the given space. -/
abbrev HasFourierIntegral (e : AddChar 𝕜 𝕊) (μ : Measure V)
    (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (f : V → E) (w : W) (z : E) : Prop :=
  HasBochnerIntegral (fun v ↦ e (-L v w) • f v) z μ

/-- Existence of the Fourier integral at a single frequency. -/
abbrev FourierIntegralExists (e : AddChar 𝕜 𝕊) (μ : Measure V)
    (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (f : V → E) (w : W) : Prop :=
  BochnerIntegralExists (fun v ↦ e (-L v w) • f v) μ

/-- The Fourier transform integral of `f` at frequency `w`. -/
def fourierIntegral (e : AddChar 𝕜 𝕊) (μ : Measure V) (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (f : V → E)
    (w : W) (h : FourierIntegralExists e μ L f w) : E :=
  integral μ _ h

variable {e : AddChar 𝕜 𝕊} {μ : Measure V} {L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜} {f g : V → E}
  {w : W} {u z : E}

theorem hasFourierIntegral_fourierIntegral (h : FourierIntegralExists e μ L f w) :
    HasFourierIntegral e μ L f w (fourierIntegral e μ L f w h) :=
  hasBochnerIntegral_integral h

theorem HasFourierIntegral.congr (h : HasFourierIntegral e μ L f w z) (hfg : f =ᵐ[μ] g) :
    HasFourierIntegral e μ L g w z := by
  apply HasBochnerIntegral.congr h
  filter_upwards [hfg] with x hx using congrArg (e (-L x w) • ·) hx

theorem fourierIntegral_congr_ae (hfg : f =ᵐ[μ] g) (h : FourierIntegralExists e μ L f w) :
    fourierIntegral e μ L f w h =
      fourierIntegral e μ L g w
        (HasFourierIntegral.congr h.choose_spec hfg).bochnerIntegralExists :=
  (HasFourierIntegral.congr (hasFourierIntegral_fourierIntegral h) hfg).integral_eq.symm

theorem HasFourierIntegral.const_smul (h : HasFourierIntegral e μ L f w z) (r : ℂ) :
    HasFourierIntegral e μ L (r • f) w (r • z) := by
  refine (h.smul_of_comm r).congr (ae_of_all _ fun v ↦ ?_)
  exact smul_comm r (e (-L v w)) (f v)

theorem fourierIntegral_const_smul (r : ℂ) (h : FourierIntegralExists e μ L f w) :
    fourierIntegral e μ L (r • f) w
      (HasFourierIntegral.const_smul h.choose_spec r).bochnerIntegralExists =
      r • fourierIntegral e μ L f w h :=
  (HasFourierIntegral.const_smul (hasFourierIntegral_fourierIntegral h) r).integral_eq

theorem FourierIntegralExists.integrable_norm (h : FourierIntegralExists e μ L f w) :
    Integrable (fun x ↦ ‖f x‖) μ := by
  simpa only [Circle.norm_smul] using h.integrable.norm

theorem norm_fourierIntegral_le_integral_norm (h : FourierIntegralExists e μ L f w) :
    ‖fourierIntegral e μ L f w h‖ ≤ integral μ (fun v ↦ ‖f v‖)
      (FourierIntegralExists.integrable_norm h).bochnerIntegralExists :=
  norm_integral_le_of_norm_le (FourierIntegralExists.integrable_norm h)
    (ae_of_all _ fun _ ↦ (Circle.norm_smul _ _).le) h

theorem HasFourierIntegral.add (hf : HasFourierIntegral e μ L f w z)
    (hg : HasFourierIntegral e μ L g w u) : HasFourierIntegral e μ L (f + g) w (z + u) := by
  refine (HasBochnerIntegral.add hf hg).congr (ae_of_all _ fun v ↦ ?_)
  simp only [Pi.add_apply, smul_add]

theorem fourierIntegral_add (hf : FourierIntegralExists e μ L f w)
    (hg : FourierIntegralExists e μ L g w) :
    fourierIntegral e μ L (f + g) w
      (HasFourierIntegral.add hf.choose_spec hg.choose_spec).bochnerIntegralExists =
      fourierIntegral e μ L f w hf + fourierIntegral e μ L g w hg :=
  (HasFourierIntegral.add (hasFourierIntegral_fourierIntegral hf)
    (hasFourierIntegral_fourierIntegral hg)).integral_eq

theorem HasFourierIntegral.comp_add_right [MeasurableAdd V] [μ.IsAddRightInvariant]
    (h : HasFourierIntegral e μ L f w z) (v₀ : V) :
    HasFourierIntegral e μ L (fun x ↦ f (x + v₀)) w (e (L v₀ w) • z) := by
  have hh := HasBochnerIntegral.of_invariant (fun x ↦ x + v₀) (measurable_add_const v₀)
    (map_add_right_eq_self μ v₀) h
  refine (hh.smul_of_comm (e (L v₀ w) : ℂ)).congr (ae_of_all _ fun x ↦ ?_)
  change e (L v₀ w) • (e (-L (x + v₀) w) • f (x + v₀)) = _
  rw [← mul_smul, ← e.map_add_eq_mul, map_add L, LinearMap.add_apply,
    show L v₀ w + -(L x w + L v₀ w) = -L x w by abel]

theorem fourierIntegral_comp_add_right [MeasurableAdd V] [μ.IsAddRightInvariant]
    (h : FourierIntegralExists e μ L f w) (v₀ : V) :
    fourierIntegral e μ L (f ∘ fun v ↦ v + v₀) w
      (HasFourierIntegral.comp_add_right h.choose_spec v₀).bochnerIntegralExists =
      e (L v₀ w) • fourierIntegral e μ L f w h :=
  (HasFourierIntegral.comp_add_right (hasFourierIntegral_fourierIntegral h) v₀).integral_eq

end Defs

section Continuous

variable [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [TopologicalSpace V] [BorelSpace V]
  [TopologicalSpace W] {e : AddChar 𝕜 𝕊} {μ : Measure V} {L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜}

/-- Integrability of the weighted function is equivalent to integrability of `f`. -/
theorem fourierIntegrand_integrable_iff (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) {f : V → E} (w : W) :
    Integrable (fun v : V ↦ e (-L v w) • f v) μ ↔ Integrable f μ := by
  -- first prove one-way implication
  have aux {g : V → E} (hg : Integrable g μ) (x : W) :
      Integrable (fun v : V ↦ e (-L v x) • g v) μ := by
    have c : Continuous fun v ↦ e (-L v x) := he.comp (hL.comp (.prodMk_left _)).neg
    simp_rw [← integrable_norm_iff (c.aestronglyMeasurable.fun_smul hg.1), Circle.norm_smul]
    exact hg.norm
  -- then use it for both directions
  refine ⟨fun hf ↦ ?_, fun hf ↦ aux hf w⟩
  have := aux hf (-w)
  simp_rw [← mul_smul (e _) (e _) (f _), ← e.map_add_eq_mul, map_neg, neg_add_cancel,
    e.map_zero_eq_one, one_smul] at this -- the `(e _)` speeds up elaboration considerably
  exact this

theorem fourierIntegral_convergent_iff [CompleteSpace E] (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) {f : V → E} (w : W) :
    FourierIntegralExists e μ L f w ↔ Integrable f μ :=
  ⟨fun h ↦ (fourierIntegrand_integrable_iff he hL w).mp h.integrable,
    fun h ↦ ((fourierIntegrand_integrable_iff he hL w).mpr h).bochnerIntegralExists⟩

omit [BorelSpace V] in
theorem fourierIntegral_continuous [FirstCountableTopology W] (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) {f : V → E}
    (h : ∀ w, FourierIntegralExists e μ L f w) :
    Continuous (fun w ↦ fourierIntegral e μ L f w (h w)) := by
  refine continuous_of_dominated (F := fun w v ↦ e (-L v w) • f v) h
    (fun w ↦ ae_of_all _ fun v ↦ (Circle.norm_smul _ _).le)
    (FourierIntegralExists.integrable_norm (h 0)) ?_
  filter_upwards with v
  fun_prop

end Continuous

section Fubini

variable [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [TopologicalSpace V] [BorelSpace V]
  [TopologicalSpace W] [SigmaAlgebra W] [BorelSpace W]
  {e : AddChar 𝕜 𝕊} {μ : Measure V} {L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜}
  {ν : Measure W} [SigmaFinite μ] [SigmaFinite ν] [SecondCountableTopologyEither W V]

variable {σ : ℂ →+* ℂ} [RingHomIsometric σ]

/-- The two orders of the Fourier integral have the same value, assuming target-valued
sections almost everywhere and the specified value of one of the outer integrals. -/
theorem hasIntegral_fourierIntegral_swap
    {f : V → E} {g : W → F} (M : F →L[ℂ] E →SL[σ] G) (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) (hf : Integrable f μ) (hg : Integrable g ν)
    {u : W → G} {v : V → G} {z : G}
    (hu : ∀ᵐ ξ ∂ν, HasBochnerIntegral (fun x ↦ M (g ξ) (e (-L x ξ) • f x)) (u ξ) μ)
    (hv : ∀ᵐ x ∂μ, HasBochnerIntegral (fun ξ ↦ M (g ξ) (e (-L x ξ) • f x)) (v x) ν) :
    HasBochnerIntegral u z ν ↔ HasBochnerIntegral v z μ := by
  let K : W × V → G := fun p ↦ M (g p.1) (e (-L p.2 p.1) • f p.2)
  have h₁ : HasBochnerSectionIntegrals K u ν μ := hu
  have h₂ : HasBochnerSectionIntegrals (K ∘ Prod.swap) v μ ν := hv
  apply h₁.swap_iff h₂
  rw [← Measure.prod_eq_productBySections ν μ]
  have : Integrable (fun (p : W × V) ↦ ‖M‖ * (‖g p.1‖ * ‖f p.2‖)) (ν.prod μ) := by
    rw [Measure.prod_eq_productBySections ν μ]
    exact (hg.norm.mul_prod hf.norm).const_mul _
  apply this.mono
  · change AEStronglyMeasurable (fun p : W × V ↦ (M (g p.1) (e (-(L p.2) p.1) • f p.2))) _
    have A : AEStronglyMeasurable (fun (p : W × V) ↦ e (-L p.2 p.1) • f p.2) (ν.prod μ) := by
      rw [Measure.prod_eq_productBySections ν μ]
      refine (Continuous.aestronglyMeasurable ?_).fun_smul hf.1.comp_snd
      exact he.comp (hL.comp continuous_swap).neg
    have A_iterated := A
    rw [Measure.prod_eq_productBySections ν μ] at A_iterated
    have A' : AEStronglyMeasurable (fun p ↦ (g p.1, e (-(L p.2) p.1) • f p.2) : W × V → F × E)
      (Measure.prod ν μ) := by
      rw [Measure.prod_eq_productBySections ν μ]
      exact hg.1.comp_fst.prodMk A_iterated
    have hM : Continuous (fun q ↦ M q.1 q.2 : F × E → G) :=
      -- There is no `Continuous.clm_apply` for semilinear continuous maps
      (M.flip.cont.comp continuous_snd).clm_apply continuous_fst
    apply hM.comp_aestronglyMeasurable A' -- `exact` works, but `apply` is 10x faster!
  · filter_upwards with ⟨ξ, x⟩
    simp only [K, norm_mul, norm_norm, ge_iff_le, ← mul_assoc]
    convert! M.le_opNorm₂ (g ξ) (e (-L x ξ) • f x) using 2
    all_goals simp [Circle.norm_smul]

theorem integral_fourierIntegral_swap
    {f : V → E} {g : W → F} (M : F →L[ℂ] E →SL[σ] G) (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) (hf : Integrable f μ) (hg : Integrable g ν)
    {u : W → G} {v : V → G}
    (hu : ∀ᵐ ξ ∂ν, HasBochnerIntegral (fun x ↦ M (g ξ) (e (-L x ξ) • f x)) (u ξ) μ)
    (hv : ∀ᵐ x ∂μ, HasBochnerIntegral (fun ξ ↦ M (g ξ) (e (-L x ξ) • f x)) (v x) ν)
    (h₁ : BochnerIntegralExists u ν) (h₂ : BochnerIntegralExists v μ) :
    integral ν u h₁ = integral μ v h₂ :=
  ((hasIntegral_fourierIntegral_swap M he hL hf hg hu hv).mpr
    (hasBochnerIntegral_integral h₂)).integral_eq

/-- Self-adjointness for a bilinear pairing. The Fourier integrals may be given
by any a.e. representatives. -/
theorem integral_bilin_fourierIntegral_eq_flip
    {f : V → E} {g : W → F} (M : E →L[ℂ] F →L[ℂ] G) (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) (hf : Integrable f μ) (hg : Integrable g ν)
    {u : W → E} {v : V → F} (hu : ∀ᵐ ξ ∂ν, HasFourierIntegral e μ L f ξ (u ξ))
    (hv : ∀ᵐ x ∂μ, HasFourierIntegral e ν L.flip g x (v x))
    (h₁ : BochnerIntegralExists (fun ξ ↦ M (u ξ) (g ξ)) ν)
    (h₂ : BochnerIntegralExists (fun x ↦ M (f x) (v x)) μ) :
    integral ν (fun ξ ↦ M (u ξ) (g ξ)) h₁ = integral μ (fun x ↦ M (f x) (v x)) h₂ := by
  refine integral_fourierIntegral_swap M.flip he hL hf hg ?_ ?_ h₁ h₂
  · exact hu.mono fun ξ hξ ↦ hξ.continuousSemilinearMap (M.flip (g ξ))
  · filter_upwards [hv] with x hx
    refine (hx.continuousSemilinearMap (M (f x))).congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.map_smul_of_tower,
      LinearMap.flip_apply]
    rfl

theorem integral_fourierIntegral_smul_eq_flip
    {f : V → ℂ} {g : W → F} (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) (hf : Integrable f μ) (hg : Integrable g ν)
    {u : W → ℂ} {v : V → F} (hu : ∀ᵐ ξ ∂ν, HasFourierIntegral e μ L f ξ (u ξ))
    (hv : ∀ᵐ x ∂μ, HasFourierIntegral e ν L.flip g x (v x))
    (h₁ : BochnerIntegralExists (fun ξ ↦ u ξ • g ξ) ν)
    (h₂ : BochnerIntegralExists (fun x ↦ f x • v x) μ) :
    integral ν (fun ξ ↦ u ξ • g ξ) h₁ = integral μ (fun x ↦ f x • v x) h₂ :=
  integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.lsmul ℂ ℂ) he hL hf hg hu hv h₁ h₂

theorem integral_sesq_fourierIntegral_eq_neg_flip
    {f : V → E} {g : W → F} (M : E →L⋆[ℂ] F →L[ℂ] G) (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) (hf : Integrable f μ) (hg : Integrable g ν)
    {u : W → E} {v : V → F} (hu : ∀ᵐ ξ ∂ν, HasFourierIntegral e μ L f ξ (u ξ))
    (hv : ∀ᵐ x ∂μ, HasFourierIntegral e ν (-L.flip) g x (v x))
    (h₁ : BochnerIntegralExists (fun ξ ↦ M (u ξ) (g ξ)) ν)
    (h₂ : BochnerIntegralExists (fun x ↦ M (f x) (v x)) μ) :
    integral ν (fun ξ ↦ M (u ξ) (g ξ)) h₁ = integral μ (fun x ↦ M (f x) (v x)) h₂ := by
  refine integral_fourierIntegral_swap M.flip he hL hf hg ?_ ?_ h₁ h₂
  · exact hu.mono fun ξ hξ ↦ hξ.continuousSemilinearMap (M.flip (g ξ))
  · filter_upwards [hv] with x hx
    refine (hx.continuousSemilinearMap (M (f x))).congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [LinearMap.neg_apply, neg_neg, LinearMap.flip_apply, ContinuousLinearMap.flip_apply,
      Circle.smul_def, map_smul, map_smulₛₗ, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv,
      inv_inv]

end Fubini

lemma fourierIntegral_probChar {V W : Type*} {_ : SigmaAlgebra V}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (μ : Measure V) (f : V → E) (w : W)
    (h : FourierIntegralExists Real.probChar μ L f w) :
    fourierIntegral Real.probChar μ L f w h =
      integral μ (fun v ↦ Complex.exp (- L v w * Complex.I) • f v)
        (by simpa only [FourierIntegralExists, Circle.smul_def, Real.probChar_apply,
          Complex.ofReal_neg] using h) := by
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  simpa only [HasFourierIntegral, Circle.smul_def, Real.probChar_apply, Complex.ofReal_neg] using
    hasFourierIntegral_fourierIntegral h

end VectorFourier

namespace VectorFourier

variable {𝕜 ι E F V W : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [SigmaAlgebra V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {e : AddChar 𝕜 𝕊} {μ : Measure V} {L : V →L[𝕜] W →L[𝕜] 𝕜}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : ι → Type*} [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)]

theorem fourierIntegral_continuousLinearMap_apply
    {f : V → (F →L[ℝ] E)} {a : F} {w : W} (h : FourierIntegralExists e μ L.toLinearMap₁₂ f w) :
    fourierIntegral e μ L.toLinearMap₁₂ f w h a =
      fourierIntegral e μ L.toLinearMap₁₂ (fun x ↦ f x a) w
        (h.continuousSemilinearMap (ContinuousLinearMap.apply ℝ E a)) :=
  ContinuousLinearMap.integral_apply h a

theorem fourierIntegral_continuousMultilinearMap_apply
    {f : V → ContinuousMultilinearMap ℝ M E} {m : (i : ι) → M i} {w : W}
    (h : FourierIntegralExists e μ L.toLinearMap₁₂ f w) :
    fourierIntegral e μ L.toLinearMap₁₂ f w h m =
      fourierIntegral e μ L.toLinearMap₁₂ (fun x ↦ f x m) w
        (h.continuousSemilinearMap (ContinuousMultilinearMap.apply ℝ M E m)) :=
  ContinuousMultilinearMap.integral_apply h m

end VectorFourier

namespace Fourier

variable {𝕜 : Type*} [CommRing 𝕜] [SigmaAlgebra 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {e : AddChar 𝕜 𝕊} {μ : Measure 𝕜} {f : 𝕜 → E} {w : 𝕜}

/-- Evaluation of the Fourier integral using the multiplication pairing. -/
def fourierIntegral (e : AddChar 𝕜 𝕊) (μ : Measure 𝕜) (f : 𝕜 → E) (w : 𝕜)
    (h : VectorFourier.FourierIntegralExists e μ (LinearMap.mul 𝕜 𝕜) f w) : E :=
  VectorFourier.fourierIntegral e μ (LinearMap.mul 𝕜 𝕜) f w h

theorem fourierIntegral_def
    (h : VectorFourier.FourierIntegralExists e μ (LinearMap.mul 𝕜 𝕜) f w) :
    fourierIntegral e μ f w h = integral μ (fun v ↦ e (-(v * w)) • f v) h := rfl

theorem fourierIntegral_const_smul (r : ℂ)
    (h : VectorFourier.FourierIntegralExists e μ (LinearMap.mul 𝕜 𝕜) f w) :
    fourierIntegral e μ (r • f) w
      (VectorFourier.HasFourierIntegral.const_smul h.choose_spec r).bochnerIntegralExists =
      r • fourierIntegral e μ f w h :=
  VectorFourier.fourierIntegral_const_smul r h

theorem norm_fourierIntegral_le_integral_norm
    (h : VectorFourier.FourierIntegralExists e μ (LinearMap.mul 𝕜 𝕜) f w) :
    ‖fourierIntegral e μ f w h‖ ≤ integral μ (fun v ↦ ‖f v‖)
      (VectorFourier.FourierIntegralExists.integrable_norm h).bochnerIntegralExists :=
  VectorFourier.norm_fourierIntegral_le_integral_norm h

theorem fourierIntegral_comp_add_right [MeasurableAdd 𝕜] [μ.IsAddRightInvariant]
    (h : VectorFourier.FourierIntegralExists e μ (LinearMap.mul 𝕜 𝕜) f w) (v₀ : 𝕜) :
    fourierIntegral e μ (f ∘ fun v ↦ v + v₀) w
      (VectorFourier.HasFourierIntegral.comp_add_right h.choose_spec v₀).bochnerIntegralExists =
      e (v₀ * w) • fourierIntegral e μ f w h :=
  VectorFourier.fourierIntegral_comp_add_right h v₀

end Fourier

open scoped Real

namespace Real

open FourierTransform VectorFourier

variable {V W E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem vector_fourierIntegral_eq_integral_exp_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [SigmaAlgebra V] {W : Type*} [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (μ : Measure V) (f : V → E) (w : W) (h : FourierIntegralExists fourierChar μ L f w) :
    fourierIntegral fourierChar μ L f w h =
      integral μ (fun v ↦ Complex.exp (↑(-2 * π * L v w) * Complex.I) • f v)
        (by simpa only [FourierIntegralExists, Circle.smul_def, Real.fourierChar_apply, mul_neg,
          neg_mul] using h) := by
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  simpa only [HasFourierIntegral, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using
    hasFourierIntegral_fourierIntegral h

@[simp]
theorem fourierIntegrand_integrable_iff' {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [SigmaAlgebra V] [BorelSpace V] {μ : Measure V}
    {f : V → E} (L : V →L[ℝ] W →L[ℝ] ℝ) (w : W) :
    Integrable (fun v : V ↦ 𝐞 (- L v w) • f v) μ ↔ Integrable f μ :=
  VectorFourier.fourierIntegrand_integrable_iff (E := E) (L := L.toLinearMap₁₂)
    continuous_fourierChar L.continuous₂ _

section Apply

variable {ι F V W : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [SigmaAlgebra V] [BorelSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ : Measure V} {L : V →L[ℝ] W →L[ℝ] ℝ}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : ι → Type*} [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)]

omit [BorelSpace V] in
theorem fourierIntegral_continuousLinearMap_apply'
    {f : V → (F →L[ℝ] E)} {a : F} {w : W} (h : FourierIntegralExists 𝐞 μ L.toLinearMap₁₂ f w) :
    fourierIntegral 𝐞 μ L.toLinearMap₁₂ f w h a =
      fourierIntegral 𝐞 μ L.toLinearMap₁₂ (fun x ↦ f x a) w
        (h.continuousSemilinearMap (ContinuousLinearMap.apply ℝ E a)) :=
  VectorFourier.fourierIntegral_continuousLinearMap_apply h

omit [BorelSpace V] in
theorem fourierIntegral_continuousMultilinearMap_apply'
    {f : V → ContinuousMultilinearMap ℝ M E} {m : (i : ι) → M i} {w : W}
    (h : FourierIntegralExists 𝐞 μ L.toLinearMap₁₂ f w) :
    fourierIntegral 𝐞 μ L.toLinearMap₁₂ f w h m =
      fourierIntegral 𝐞 μ L.toLinearMap₁₂ (fun x ↦ f x m) w
        (h.continuousSemilinearMap (ContinuousMultilinearMap.apply ℝ M E m)) :=
  VectorFourier.fourierIntegral_continuousMultilinearMap_apply h

end Apply

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SigmaAlgebra V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [SigmaAlgebra W] [BorelSpace W]
  [FiniteDimensional ℝ W]

open scoped RealInnerProductSpace

@[simp] theorem fourierIntegrand_integrable_iff {μ : Measure V} {f : V → E} (w : V) :
    Integrable (fun v : V ↦ 𝐞 (- ⟪v, w⟫) • f v) μ ↔ Integrable f μ :=
  fourierIntegrand_integrable_iff' (innerSL ℝ) w

variable [FiniteDimensional ℝ V]

variable (V E) in
/-- Functions with target-valued Fourier integrals at every frequency, with respect
to the canonical volume measure and the standard real character. -/
def fourierDomain : Submodule ℂ (V → E) where
  carrier := {f | ∀ w, FourierIntegralExists 𝐞 volume (innerₗ V) f w}
  zero_mem' := by
    intro w
    exact HasBochnerIntegral.zero.bochnerIntegralExists.congr
      (ae_of_all _ fun x ↦ by simp)
  add_mem' := fun hf hg w ↦
    (HasFourierIntegral.add (hf w).choose_spec (hg w).choose_spec).bochnerIntegralExists
  smul_mem' := fun c _ hf w ↦
    (HasFourierIntegral.const_smul (hf w).choose_spec c).bochnerIntegralExists

theorem mem_fourierDomain_iff {f : V → E} :
    f ∈ fourierDomain V E ↔ ∀ w, FourierIntegralExists 𝐞 volume (innerₗ V) f w :=
  Iff.rfl

theorem mem_fourierDomain_congr {f g : V → E} (hfg : f =ᵐ[volume] g) (hf : f ∈ fourierDomain V E) :
    g ∈ fourierDomain V E :=
  mem_fourierDomain_iff.mpr fun w ↦
    (HasFourierIntegral.congr (mem_fourierDomain_iff.mp hf w).choose_spec hfg).bochnerIntegralExists

theorem integrable_of_mem_fourierDomain {f : V → E} (hf : f ∈ fourierDomain V E) :
    Integrable f :=
  (fourierIntegrand_integrable_iff 0).mp (mem_fourierDomain_iff.mp hf 0).integrable

theorem mem_fourierDomain_iff_integrable [CompleteSpace E] {f : V → E} :
    f ∈ fourierDomain V E ↔ Integrable f :=
  ⟨integrable_of_mem_fourierDomain, fun h ↦ mem_fourierDomain_iff.mpr fun w ↦
    ((fourierIntegrand_integrable_iff w).mpr h).bochnerIntegralExists⟩

/-- Regard an integrable function with values in a Banach space as an input to `𝓕`. -/
def _root_.MeasureTheory.Integrable.fourierInput [CompleteSpace E] {f : V → E} (hf : Integrable f) :
    fourierDomain V E := ⟨f, mem_fourierDomain_iff_integrable.mpr hf⟩

instance instFourierTransform : FourierTransform (fourierDomain V E) (V → E) where
  fourier f w :=
    fourierIntegral 𝐞 volume (innerₗ V) f.val w (mem_fourierDomain_iff.mp f.property w)

instance instFourierTransformInv : FourierTransformInv (fourierDomain V E) (V → E) where
  fourierInv f w := 𝓕 f (-w)

theorem hasFourierIntegral_fourier (f : fourierDomain V E) (w : V) :
    HasFourierIntegral 𝐞 volume (innerₗ V) f.val w (𝓕 f w) :=
  hasFourierIntegral_fourierIntegral (mem_fourierDomain_iff.mp f.property w)

lemma fourier_eq (f : fourierDomain V E) (w : V) :
    𝓕 f w = integral volume (fun v ↦ 𝐞 (-⟪v, w⟫) • f.val v)
      (mem_fourierDomain_iff.mp f.property w) :=
  rfl

lemma fourier_eq' (f : fourierDomain V E) (w : V) :
    𝓕 f w = integral volume (fun v ↦ Complex.exp (↑(-2 * π * ⟪v, w⟫) * Complex.I) • f.val v)
      (by
        have h : BochnerIntegralExists (fun v ↦ 𝐞 (-⟪v, w⟫) • f.val v) volume :=
          mem_fourierDomain_iff.mp f.property w
        simpa only [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using h) :=
  vector_fourierIntegral_eq_integral_exp_smul (innerₗ V) volume f.val w
    (mem_fourierDomain_iff.mp f.property w)

theorem fourier_congr_ae {f g : fourierDomain V E} (hfg : f.val =ᵐ[volume] g.val) (w : V) :
    𝓕 f w = 𝓕 g w :=
  (HasFourierIntegral.congr (hasFourierIntegral_fourier f w) hfg).unique
    (hasFourierIntegral_fourier g w)

lemma fourierInv_eq_fourier_neg (f : fourierDomain V E) (w : V) :
    𝓕⁻ f w = 𝓕 f (-w) := rfl

theorem hasFourierIntegral_fourierInv (f : fourierDomain V E) (w : V) :
    HasBochnerIntegral (fun v ↦ 𝐞 ⟪v, w⟫ • f.val v) (𝓕⁻ f w) volume := by
  refine HasBochnerIntegral.congr (hasFourierIntegral_fourier f (-w)) (ae_of_all _ fun v ↦ ?_)
  change 𝐞 (-⟪v, -w⟫) • f.val v = _
  rw [inner_neg_right, neg_neg]

lemma fourierInv_eq (f : fourierDomain V E) (w : V) :
    𝓕⁻ f w = integral volume (fun v ↦ 𝐞 ⟪v, w⟫ • f.val v)
      (hasFourierIntegral_fourierInv f w).bochnerIntegralExists :=
  (hasFourierIntegral_fourierInv f w).integral_eq.symm

lemma fourierInv_eq' (f : fourierDomain V E) (w : V) :
    𝓕⁻ f w = integral volume (fun v ↦ Complex.exp (↑(2 * π * ⟪v, w⟫) * Complex.I) • f.val v)
      (by simpa only [Circle.smul_def, Real.fourierChar_apply] using
        (hasFourierIntegral_fourierInv f w).bochnerIntegralExists) := by
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  simpa only [Circle.smul_def, Real.fourierChar_apply] using hasFourierIntegral_fourierInv f w

theorem hasFourierIntegral_comp_linearIsometry (A : W ≃ₗᵢ[ℝ] V) (f : fourierDomain V E) (w : W) :
    HasFourierIntegral 𝐞 volume (innerₗ W) (f.val ∘ A) w (𝓕 f (A w)) := by
  refine HasBochnerIntegral.congr
    ((hasFourierIntegral_fourier f (A w)).comp_measurePreserving A.measurePreserving) ?_
  filter_upwards with v
  simp [A.inner_map_map]

/-- Pull back the Fourier domain along a linear isometry equivalence. -/
def fourierDomain.compLinearIsometry (A : W ≃ₗᵢ[ℝ] V) (f : fourierDomain V E) :
    fourierDomain W E :=
  ⟨f.val ∘ A, mem_fourierDomain_iff.mpr fun w ↦
    (hasFourierIntegral_comp_linearIsometry A f w).bochnerIntegralExists⟩

lemma fourier_comp_linearIsometry (A : W ≃ₗᵢ[ℝ] V) (f : fourierDomain V E) (w : W) :
    𝓕 (fourierDomain.compLinearIsometry A f) w = 𝓕 f (A w) :=
  (hasFourierIntegral_comp_linearIsometry A f w).integral_eq

lemma fourierInv_eq_fourier_comp_neg (f : fourierDomain V E) :
    𝓕⁻ f = 𝓕 (fourierDomain.compLinearIsometry (LinearIsometryEquiv.neg ℝ) f) :=
  funext fun w ↦ (fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) f w).symm

lemma fourierInv_comm (f : fourierDomain V E) (h : 𝓕 f ∈ fourierDomain V E) :
    𝓕 (fourierDomain.compLinearIsometry (LinearIsometryEquiv.neg ℝ)
      (⟨𝓕 f, h⟩ : fourierDomain V E)) = 𝓕⁻ (⟨𝓕 f, h⟩ : fourierDomain V E) :=
  (fourierInv_eq_fourier_comp_neg (⟨𝓕 f, h⟩ : fourierDomain V E)).symm

lemma fourierInv_comp_linearIsometry (A : W ≃ₗᵢ[ℝ] V) (f : fourierDomain V E) (w : W) :
    𝓕⁻ (fourierDomain.compLinearIsometry A f) w = 𝓕⁻ f (A w) := by
  rw [fourierInv_eq_fourier_neg, fourier_comp_linearIsometry, map_neg, fourierInv_eq_fourier_neg]

private theorem inner_mul (v w : ℝ) : ⟪v, w⟫ = v * w := by
  rw [mul_comm]
  rfl

theorem fourier_real_eq (f : fourierDomain ℝ E) (w : ℝ) :
    𝓕 f w = integral volume (fun v : ℝ ↦ 𝐞 (-(v * w)) • f.val v)
      (by simpa only [inner_mul] using
        (show BochnerIntegralExists (fun v ↦ 𝐞 (-⟪v, w⟫) • f.val v) volume from
          mem_fourierDomain_iff.mp f.property w)) := by
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  refine HasBochnerIntegral.congr (hasFourierIntegral_fourier f w) (ae_of_all _ fun v ↦ ?_)
  change 𝐞 (-⟪v, w⟫) • f.val v = _
  rw [inner_mul]

theorem fourier_real_eq_integral_exp_smul (f : fourierDomain ℝ E) (w : ℝ) :
    𝓕 f w = integral volume (fun v ↦ Complex.exp (↑(-2 * π * v * w) * Complex.I) • f.val v)
      (by
        have h : BochnerIntegralExists (fun v ↦ 𝐞 (-⟪v, w⟫) • f.val v) volume :=
          mem_fourierDomain_iff.mp f.property w
        simpa only [inner_mul, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul,
          mul_assoc] using h) := by
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  refine HasBochnerIntegral.congr (hasFourierIntegral_fourier f w) (ae_of_all _ fun v ↦ ?_)
  change 𝐞 (-⟪v, w⟫) • f.val v = _
  simp only [inner_mul, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul, mul_assoc]

/-- Evaluation of a linear-map-valued function preserves the whole Fourier domain. -/
def fourierDomain.applyLinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : fourierDomain V (F →L[ℝ] E)) (a : F) : fourierDomain V E :=
  ⟨fun x ↦ f.val x a, mem_fourierDomain_iff.mpr fun w ↦
    (mem_fourierDomain_iff.mp f.property w).continuousSemilinearMap
      (ContinuousLinearMap.apply ℝ E a)⟩

theorem fourier_continuousLinearMap_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : fourierDomain V (F →L[ℝ] E)) (a : F) (w : V) :
    𝓕 f w a = 𝓕 (fourierDomain.applyLinear f a) w :=
  ContinuousLinearMap.integral_apply (mem_fourierDomain_iff.mp f.property w) a

/-- Evaluating a multilinear-map-valued function preserves the whole Fourier domain. -/
def fourierDomain.applyMultilinear {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)]
    (f : fourierDomain V (ContinuousMultilinearMap ℝ M E)) (m : ∀ i, M i) : fourierDomain V E :=
  ⟨fun x ↦ f.val x m, mem_fourierDomain_iff.mpr fun w ↦
    (mem_fourierDomain_iff.mp f.property w).continuousSemilinearMap
      (ContinuousMultilinearMap.apply ℝ M E m)⟩

theorem fourier_continuousMultilinearMap_apply {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)]
    (f : fourierDomain V (ContinuousMultilinearMap ℝ M E)) (m : ∀ i, M i) (w : V) :
    𝓕 f w m = 𝓕 (fourierDomain.applyMultilinear f m) w :=
  ContinuousMultilinearMap.integral_apply (mem_fourierDomain_iff.mp f.property w) m

theorem fourierInv_congr_ae {f g : fourierDomain V E} (h : f.val =ᵐ[volume] g.val) (x : V) :
    𝓕⁻ f x = 𝓕⁻ g x :=
  fourier_congr_ae h (-x)

open scoped BoundedContinuousFunction

variable (V E) in
/-- The subspace of `L¹` whose weighted integrals all have values in the original target. -/
def Lp.fourierDomain : Submodule ℂ (Lp (α := V) E 1) where
  carrier := {f | (f : V → E) ∈ Real.fourierDomain V E}
  zero_mem' := mem_fourierDomain_congr (Lp.coeFn_zero E 1 volume).symm
    (Real.fourierDomain V E).zero_mem
  add_mem' := by
    intro f g hf hg
    exact mem_fourierDomain_congr (Lp.coeFn_add f g).symm
      ((Real.fourierDomain V E).add_mem hf hg)
  smul_mem' := fun c f hf ↦ mem_fourierDomain_congr (Lp.coeFn_smul c f).symm
    ((Real.fourierDomain V E).smul_mem c hf)

theorem Lp.fourierDomain_eq_top [CompleteSpace E] : Lp.fourierDomain V E = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ mem_fourierDomain_iff_integrable.mpr (L1.integrable_coeFn f)

/-- The a.e. class of an integrable function in a Banach space is in the Fourier domain. -/
def Lp.fourierInput [CompleteSpace E] (f : Lp (α := V) E 1) : Lp.fourierDomain V E :=
  ⟨f, mem_fourierDomain_iff_integrable.mpr (L1.integrable_coeFn f)⟩

/-- The Fourier transform of an `L¹` class in the Fourier domain is bounded continuous. -/
def Lp.fourierTransform (f : Lp.fourierDomain V E) : V →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (𝓕 (⟨f.val, f.property⟩ : Real.fourierDomain V E))
    (VectorFourier.fourierIntegral_continuous (L := innerₗ V) Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (mem_fourierDomain_iff.mp f.property))
    ‖f.val‖ fun x ↦ (VectorFourier.norm_fourierIntegral_le_integral_norm
      (mem_fourierDomain_iff.mp f.property x)).trans_eq (L1.norm_eq_integral_norm f.val).symm

@[norm_cast]
theorem Lp.coe_fourierTransform (f : Lp.fourierDomain V E) :
    (Lp.fourierTransform f : V → E) = 𝓕 (⟨f.val, f.property⟩ : Real.fourierDomain V E) := rfl

@[simp]
theorem Lp.fourierTransform_apply (f : Lp.fourierDomain V E) (x : V) :
    Lp.fourierTransform f x = 𝓕 (⟨f.val, f.property⟩ : Real.fourierDomain V E) x := rfl

/-- Pass from a pointwise Fourier input to the corresponding `L¹` class. -/
def fourierDomain.toLp (f : fourierDomain V E) : Lp.fourierDomain V E :=
  let h := integrable_of_mem_fourierDomain f.property
  ⟨h.toL1 f.val, mem_fourierDomain_congr h.coeFn_toL1.symm f.property⟩

@[simp]
theorem fourierTransform_toLp (f : fourierDomain V E) :
    (Lp.fourierTransform (fourierDomain.toLp f) : V → E) = 𝓕 f :=
  funext fun x ↦ Real.fourier_congr_ae (integrable_of_mem_fourierDomain f.property).coeFn_toL1 x

variable (V E) in
/-- Fourier transformation is a contraction on its exact domain in `L¹`. -/
def Lp.fourierTransformCLM : Lp.fourierDomain V E →L[ℂ] V →ᵇ E :=
  LinearMap.mkContinuous
    { toFun := Lp.fourierTransform
      map_add' f g := by
        ext x
        have h := HasFourierIntegral.add
          (hasFourierIntegral_fourier (⟨f.val, f.property⟩ : Real.fourierDomain V E) x)
          (hasFourierIntegral_fourier (⟨g.val, g.property⟩ : Real.fourierDomain V E) x)
        exact (HasFourierIntegral.congr h (Lp.coeFn_add f.val g.val).symm).integral_eq
      map_smul' c f := by
        ext x
        have h := HasFourierIntegral.const_smul
          (hasFourierIntegral_fourier (⟨f.val, f.property⟩ : Real.fourierDomain V E) x) c
        exact (HasFourierIntegral.congr h (Lp.coeFn_smul c f.val).symm).integral_eq }
    1 fun f ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
      intro x
      exact (VectorFourier.norm_fourierIntegral_le_integral_norm
        (mem_fourierDomain_iff.mp f.property x)).trans_eq (L1.norm_eq_integral_norm f.val).symm

@[simp]
theorem Lp.fourierTransformCLM_apply (f : Lp.fourierDomain V E) :
    Lp.fourierTransformCLM V E f = Lp.fourierTransform f := rfl

/-- The inverse Fourier transform of an `L¹` class in the Fourier domain. -/
def Lp.fourierTransformInv (f : Lp.fourierDomain V E) : V →ᵇ E :=
  (Lp.fourierTransform f).compContinuous (-ContinuousMap.id V)

@[simp]
theorem Lp.fourierTransformInv_apply (f : Lp.fourierDomain V E) (x : V) :
    Lp.fourierTransformInv f x = 𝓕⁻ (⟨f.val, f.property⟩ : Real.fourierDomain V E) x := rfl

@[norm_cast]
theorem Lp.coe_fourierTransformInv (f : Lp.fourierDomain V E) :
    (Lp.fourierTransformInv f : V → E) = 𝓕⁻ (⟨f.val, f.property⟩ : Real.fourierDomain V E) := rfl

@[simp]
theorem Lp.fourierTransformInv_toLp (f : Real.fourierDomain V E) :
    (Lp.fourierTransformInv (Real.fourierDomain.toLp f) : V → E) = 𝓕⁻ f :=
  funext fun x ↦ Real.fourierInv_congr_ae (integrable_of_mem_fourierDomain f.property).coeFn_toL1 x

variable (V E) in
/-- The inverse Fourier transform as a continuous linear map on its exact `L¹` domain. -/
def Lp.fourierTransformInvCLM : Lp.fourierDomain V E →L[ℂ] V →ᵇ E :=
  BoundedContinuousFunction.compContinuousCLM _ ℂ (-.id V) ∘L Lp.fourierTransformCLM V E

@[simp]
theorem Lp.fourierTransformInvCLM_apply (f : Lp.fourierDomain V E) :
    Lp.fourierTransformInvCLM V E f = Lp.fourierTransformInv f := rfl

end Real
