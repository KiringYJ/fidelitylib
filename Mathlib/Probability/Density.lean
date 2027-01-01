/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ChangeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Independence.Basic

/-!
# Probability density function

A measurable function `f` is a density of `X` under `P` relative to `μ` when the law of `X`
equals `μ.withDensity f` (`MeasureTheory.IsPDF`). The class `MeasureTheory.HasPDF` says that
such a version exists. In particular, absolute continuity is required even when the law has
a Lebesgue decomposition. The reference measure is explicit.

`MeasureTheory.pdf X P μ` is the germ of those versions along `ae μ`. It requires uniqueness
of the Radon–Nikodym derivative of the law. A finite law or a semifinite reference measure
suffices once a density exists. For the exact criterion on the positive support see
`MeasureTheory.IsPDF.hasUniqueRNDeriv_iff`. The constants one and two represent the same law
over an infinite point mass but give different germs.

## Integration and independence

* `IsPDF.lintegral_mul` and `IsPDF.hasBochnerIntegral_smul_iff` change variables using any
  measurable version. For real weights, `IsPDF.ae_lt_top` gives the needed finiteness under
  a finite prior.
* `IsPDF.integral_mul_eq_integral` identifies the first moment with the expectation.
* `indepFun_iff_density_factorization` compares joint and marginal versions.
* `IsPDF.mul_of_indepFun` and `IsPDF.add_of_indepFun` give densities by convolution.

See `Mathlib.Probability.HasLaw` for `IsPDF.hasLaw` and `Mathlib.Probability.Distributions.Uniform`
for normalized indicators.
-/

@[expose] public section

open scoped MeasureTheory NNReal ENNReal

open TopologicalSpace MeasureTheory Measure ProbabilityTheory

noncomputable section

namespace MeasureTheory

variable {Ω E : Type*} [SigmaAlgebra E]

/-- A random variable `X : Ω → E` is said to have a probability density function (`HasPDF`)
with respect to the measure `ℙ` on `Ω` and `μ` on `E`
if the push-forward measure of `ℙ` along `X` is absolutely continuous with respect to `μ`
and they have a Lebesgue decomposition (`HaveLebesgueDecomposition`). -/
class HasPDF {m : SigmaAlgebra Ω} (X : Ω → E) (ℙ : Measure Ω) (μ : Measure E) :
    Prop where
  protected aemeasurable' : AEMeasurable X ℙ
  protected haveLebesgueDecomposition' :
    (map X ℙ aemeasurable').HaveLebesgueDecomposition μ
  protected absolutelyContinuous' : map X ℙ aemeasurable' ≪ μ

attribute [fun_prop] HasPDF.aemeasurable'

section HasPDF

variable {_ : SigmaAlgebra Ω} {X Y : Ω → E} {ℙ : Measure Ω} {μ : Measure E}

theorem hasPDF_iff :
    HasPDF X ℙ μ ↔ ∃ hX : AEMeasurable X ℙ,
      (map X ℙ hX).HaveLebesgueDecomposition μ ∧ map X ℙ hX ≪ μ :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

theorem hasPDF_iff_of_aemeasurable (hX : AEMeasurable X ℙ) :
    HasPDF X ℙ μ ↔ (map X ℙ hX).HaveLebesgueDecomposition μ ∧ map X ℙ hX ≪ μ := by
  rw [hasPDF_iff]
  constructor
  · rintro ⟨_, hld, hac⟩
    exact ⟨hld, hac⟩
  · rintro ⟨hld, hac⟩
    exact ⟨hX, hld, hac⟩

variable (X ℙ μ) in
@[fun_prop] theorem HasPDF.aemeasurable [HasPDF X ℙ μ] : AEMeasurable X ℙ :=
  HasPDF.aemeasurable' μ

instance HasPDF.haveLebesgueDecomposition [HasPDF X ℙ μ] :
    (map X ℙ (HasPDF.aemeasurable X ℙ μ)).HaveLebesgueDecomposition μ :=
  HasPDF.haveLebesgueDecomposition'

theorem HasPDF.absolutelyContinuous [HasPDF X ℙ μ] :
    map X ℙ (HasPDF.aemeasurable X ℙ μ) ≪ μ :=
  HasPDF.absolutelyContinuous'

/-- A random variable that `HasPDF` is quasi-measure-preserving. -/
theorem HasPDF.quasiMeasurePreserving_of_measurable (X : Ω → E) (ℙ : Measure Ω) (μ : Measure E)
    [HasPDF X ℙ μ] (h : Measurable X) : QuasiMeasurePreserving X ℙ μ :=
  { measurable := h
    absolutelyContinuous := HasPDF.absolutelyContinuous .. }

theorem HasPDF.congr (hXY : X =ᵐ[ℙ] Y) [hX : HasPDF X ℙ μ] : HasPDF Y ℙ μ :=
  ⟨(HasPDF.aemeasurable X ℙ μ).congr hXY,
    ℙ.map_congr hXY (HasPDF.aemeasurable X ℙ μ) ▸ hX.haveLebesgueDecomposition,
    ℙ.map_congr hXY (HasPDF.aemeasurable X ℙ μ) ▸ hX.absolutelyContinuous⟩

theorem HasPDF.congr_iff (hXY : X =ᵐ[ℙ] Y) : HasPDF X ℙ μ ↔ HasPDF Y ℙ μ :=
  ⟨fun _ ↦ HasPDF.congr hXY, fun _ ↦ HasPDF.congr hXY.symm⟩

/-- X `HasPDF` if there is a pdf `f` such that `map X ℙ = μ.withDensity f`. -/
theorem hasPDF_of_map_eq_withDensity (hX : AEMeasurable X ℙ) (f : E → ℝ≥0∞) (hf : AEMeasurable f μ)
    (h : map X ℙ hX = μ.withDensity f) : HasPDF X ℙ μ := by
  refine ⟨hX, ?_, ?_⟩ <;> rw [h]
  · rw [withDensity_congr_ae hf.ae_eq_mk]
    exact haveLebesgueDecomposition_withDensity μ hf.measurable_mk
  · exact withDensity_absolutelyContinuous μ f

end HasPDF

namespace pdf

variable {m : SigmaAlgebra Ω} {ℙ : Measure Ω} {μ : Measure E}

section

variable {F : Type*} [SigmaAlgebra F] {ν : Measure F} (X : Ω → E) [HasPDF X ℙ μ] {g : E → F}

/-- A random variable that `HasPDF` transformed under a `QuasiMeasurePreserving`
map also `HasPDF` if `(map g (map X ℙ)).HaveLebesgueDecomposition μ`.

`quasiMeasurePreserving_hasPDF` is more useful in the case we are working with a
probability measure and a real-valued random variable. -/
theorem quasiMeasurePreserving_hasPDF (hg : QuasiMeasurePreserving g μ ν)
    (hmap : (map g (map X ℙ (HasPDF.aemeasurable X ℙ μ))
      (hg.aemeasurable.mono_ac HasPDF.absolutelyContinuous)).HaveLebesgueDecomposition ν) :
    HasPDF (g ∘ X) ℙ ν := by
  have hgm : AEMeasurable g (map X ℙ (HasPDF.aemeasurable X ℙ μ)) :=
    hg.aemeasurable.mono_ac HasPDF.absolutelyContinuous
  rw [hasPDF_iff_of_aemeasurable
    (hg.measurable.comp_aemeasurable (HasPDF.aemeasurable X ℙ μ)),
    ← Measure.map_map (HasPDF.aemeasurable X ℙ μ) hgm]
  refine ⟨hmap, ?_⟩
  exact (HasPDF.absolutelyContinuous.map hg.1).trans hg.2

theorem quasiMeasurePreserving_hasPDF' [SFinite ℙ] [SigmaFinite ν]
    (hg : QuasiMeasurePreserving g μ ν) : HasPDF (g ∘ X) ℙ ν :=
  quasiMeasurePreserving_hasPDF X hg inferInstance

end

section Real

variable {X : Ω → ℝ}

nonrec theorem _root_.Real.hasPDF_iff [SFinite ℙ] :
    HasPDF X ℙ volume ↔ ∃ hX : AEMeasurable X ℙ, map X ℙ hX ≪ volume := by
  rw [hasPDF_iff]
  simp only [and_iff_right (inferInstance : HaveLebesgueDecomposition _ _)]

/-- A real-valued random variable `X` `HasPDF X ℙ λ` (where `λ` is the Lebesgue measure) if and
only if the push-forward measure of `ℙ` along `X` is absolutely continuous with respect to `λ`. -/
nonrec theorem _root_.Real.hasPDF_iff_of_aemeasurable [SFinite ℙ] (hX : AEMeasurable X ℙ) :
    HasPDF X ℙ volume ↔ map X ℙ hX ≪ volume := by
  rw [MeasureTheory.hasPDF_iff_of_aemeasurable hX,
    and_iff_right (inferInstance : HaveLebesgueDecomposition _ _)]

end Real

end pdf

section Versions

variable [SigmaAlgebra Ω] {X Y : Ω → E} {P : Measure Ω} {μ : Measure E} {f g : E → ℝ≥0∞}

/-- A measurable density of the entire law of an a.e. measurable random variable. -/
structure IsPDF (X : Ω → E) (P : Measure Ω) (μ : Measure E) (f : E → ℝ≥0∞) : Prop where
  aemeasurable : AEMeasurable X P
  measurable : Measurable f
  map_eq : P.map X aemeasurable = μ.withDensity f

theorem IsPDF.hasPDF (h : IsPDF X P μ f) : HasPDF X P μ :=
  hasPDF_of_map_eq_withDensity h.aemeasurable f h.measurable.aemeasurable h.map_eq

theorem IsPDF.absolutelyContinuous (h : IsPDF X P μ f) : P.map X h.aemeasurable ≪ μ :=
  h.map_eq.symm ▸ withDensity_absolutelyContinuous μ f

theorem IsPDF.congr (h : IsPDF X P μ f) (hXY : X =ᵐ[P] Y) : IsPDF Y P μ f :=
  ⟨h.aemeasurable.congr hXY, h.measurable, (P.map_congr hXY h.aemeasurable).symm.trans h.map_eq⟩

theorem IsPDF.congr_density (h : IsPDF X P μ f) (hg : Measurable g) (he : f =ᵐ[μ] g) :
    IsPDF X P μ g :=
  ⟨h.aemeasurable, hg, h.map_eq.trans (withDensity_congr_ae he)⟩

theorem IsPDF.isRNDeriv (hf : IsPDF X P μ f) : (P.map X hf.aemeasurable).IsRNDeriv μ f :=
  ⟨hf.measurable, 0, by simp, by rw [zero_add, hf.map_eq]⟩

/-- Absolute continuity makes the density of the absolutely continuous part a density of
the whole law. -/
theorem isPDF_iff_isRNDeriv [h : HasPDF X P μ] :
    IsPDF X P μ f ↔ (P.map X h.aemeasurable).IsRNDeriv μ f :=
  ⟨fun hf ↦ hf.isRNDeriv, fun hf ↦
    ⟨h.aemeasurable, hf.measurable, (hf.withDensity_eq_of_ac h.absolutelyContinuous).symm⟩⟩

theorem hasPDF_iff_exists_isPDF : HasPDF X P μ ↔ ∃ f, IsPDF X P μ f := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.hasPDF⟩
  obtain ⟨f, hf⟩ := exists_isRNDeriv (P.map X h.aemeasurable) μ
  exact ⟨f, isPDF_iff_isRNDeriv.mpr hf⟩

theorem IsPDF.map_eq_setLIntegral (h : IsPDF X P μ f) {s : Set E} (hs : MeasurableSet s) :
    P.map X h.aemeasurable s = ∫⁻ x in s, f x ∂μ := by
  rw [h.map_eq, withDensity_apply _ hs]

theorem IsPDF.setLIntegral_le_map (h : IsPDF X P μ f) (s : Set E) :
    ∫⁻ x in s, f x ∂μ ≤ P.map X h.aemeasurable s := by
  rw [h.map_eq]
  exact withDensity_apply_le _ s

theorem IsPDF.lintegral_eq_measure_univ (h : IsPDF X P μ f) :
    ∫⁻ x, f x ∂μ = P Set.univ := by
  rw [← setLIntegral_univ, ← h.map_eq_setLIntegral MeasurableSet.univ,
    map_apply MeasurableSet.univ h.aemeasurable, Set.preimage_univ]

/-- A density gives a unique class exactly when the reference measure is semifinite
on its positive support. -/
theorem IsPDF.hasUniqueRNDeriv_iff (hf : IsPDF X P μ f) :
    (P.map X hf.aemeasurable).HasUniqueRNDeriv μ ↔ Semifinite (μ.restrict {x | 0 < f x}) :=
  hf.isRNDeriv.hasUniqueRNDeriv_iff

/-- The probability density as an almost-everywhere class relative to `μ`. Use `IsPDF`
for a specified measurable version, including when uniqueness fails. -/
def pdf (X : Ω → E) (P : Measure Ω) (μ : Measure E) [h : HasPDF X P μ]
    [(P.map X h.aemeasurable).HasUniqueRNDeriv μ] : (ae μ).Germ ℝ≥0∞ :=
  (P.map X h.aemeasurable).rnDeriv μ

section Germ

variable [h : HasPDF X P μ] [(P.map X h.aemeasurable).HasUniqueRNDeriv μ]

theorem IsPDF.mem_pdf (hf : IsPDF X P μ f) : f ∈ pdf X P μ := hf.isRNDeriv.mem_rnDeriv

theorem IsPDF.mem_pdf_iff (hf : IsPDF X P μ f) :
    g ∈ pdf X P μ ↔ g =ᵐ[μ] f := Filter.Germ.mem_iff_eventuallyEq hf.mem_pdf

/-- Among a.e. measurable functions, germ membership is equivalent to recovery of the law. -/
theorem mem_pdf_iff_map_eq_withDensity (hg : AEMeasurable g μ) :
    g ∈ pdf X P μ ↔ P.map X h.aemeasurable = μ.withDensity g := by
  rw [pdf, mem_rnDeriv_iff_of_aemeasurable hg, acPart_eq_self.2 h.absolutelyContinuous, eq_comm]

theorem mem_pdf_iff_isPDF (hg : Measurable g) :
    g ∈ pdf X P μ ↔ IsPDF X P μ g :=
  (mem_rnDeriv_iff hg).trans isPDF_iff_isRNDeriv.symm

theorem pdf.congr [hy : HasPDF Y P μ] [(P.map Y hy.aemeasurable).HasUniqueRNDeriv μ]
    (hXY : X =ᵐ[P] Y) : pdf X P μ = pdf Y P μ := by
  obtain ⟨f, hf⟩ := hasPDF_iff_exists_isPDF.mp h
  exact Filter.Germ.eq_of_mem hf.mem_pdf (hf.congr hXY).mem_pdf

end Germ

theorem IsPDF.ae_lt_top [IsFiniteMeasure P] (hf : IsPDF X P μ f) : ∀ᵐ x ∂μ, f x < ∞ :=
  hf.isRNDeriv.ae_lt_top

theorem IsPDF.ofReal_toReal_ae_eq [IsFiniteMeasure P] (hf : IsPDF X P μ f) :
    (fun x ↦ ENNReal.ofReal (f x).toReal) =ᵐ[μ] f :=
  MeasureTheory.ofReal_toReal_ae_eq hf.ae_lt_top

/-- The law of the unconscious statistician for nonnegative functions. -/
theorem IsPDF.lintegral_mul (hf : IsPDF X P μ f) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ = ∫⁻ ω, g (X ω) ∂P := by
  rw [← lintegral_map' hf.aemeasurable (hg.mono_ac hf.absolutelyContinuous), hf.map_eq,
    lintegral_withDensity_eq_lintegral_mul₀ hf.measurable.aemeasurable hg]
  rfl

section Bochner

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}

theorem IsPDF.integrable_smul_iff (hf : IsPDF X P μ f) (hφ : AEStronglyMeasurable φ μ)
    (ht : ∀ᵐ x ∂μ, f x < ∞) :
    Integrable (fun x ↦ (f x).toReal • φ x) μ ↔ Integrable (φ ∘ X) P := by
  rw [← integrable_map_measure hf.aemeasurable (hφ.mono_ac hf.absolutelyContinuous),
    hf.map_eq, integrable_withDensity_iff_integrable_smul' hf.measurable ht]

/-- The weighted integral has the same value as the original integral, including in an
incomplete target space. Finiteness of the density is needed for conversion to real scalars. -/
theorem IsPDF.hasBochnerIntegral_smul_iff (hf : IsPDF X P μ f) (hφ : AEStronglyMeasurable φ μ)
    (ht : ∀ᵐ x ∂μ, f x < ∞) {v : F} :
    HasBochnerIntegral (fun x ↦ (f x).toReal • φ x) v μ ↔ HasBochnerIntegral (φ ∘ X) v P := by
  rw [← hasBochnerIntegral_withDensity_toReal_iff hf.measurable.aemeasurable ht, ← hf.map_eq]
  exact hasBochnerIntegral_map_iff hf.aemeasurable (hφ.mono_ac hf.absolutelyContinuous)

theorem IsPDF.integral_smul (hf : IsPDF X P μ f) (hφ : AEStronglyMeasurable φ μ)
    (ht : ∀ᵐ x ∂μ, f x < ∞) (hi : BochnerIntegralExists (φ ∘ X) P) :
    integral μ (fun x ↦ (f x).toReal • φ x)
        ((hf.hasBochnerIntegral_smul_iff hφ ht).mpr hi.choose_spec).bochnerIntegralExists =
      integral P (φ ∘ X) hi :=
  ((hf.hasBochnerIntegral_smul_iff hφ ht).mpr (hasBochnerIntegral_integral hi)).integral_eq

end Bochner

section Real

variable {Z : Ω → ℝ} {p : ℝ → ℝ≥0∞}

theorem IsPDF.hasBochnerIntegral_mul_iff (hp : IsPDF Z P volume p)
    (ht : ∀ᵐ x ∂volume, p x < ∞) {v : ℝ} :
    HasBochnerIntegral (fun x ↦ x * (p x).toReal) v volume ↔ HasBochnerIntegral Z v P := by
  simpa only [id, smul_eq_mul, Function.comp_def, mul_comm] using
    hp.hasBochnerIntegral_smul_iff (v := v) measurable_id.aestronglyMeasurable ht

theorem IsPDF.integral_mul_eq_integral (hp : IsPDF Z P volume p)
    (ht : ∀ᵐ x ∂volume, p x < ∞) (hi : Integrable Z P) :
    integral volume (fun x ↦ x * (p x).toReal)
        ((hp.hasBochnerIntegral_mul_iff ht).mpr hi.hasBochnerIntegral).bochnerIntegralExists =
      integral P Z hi.bochnerIntegralExists :=
  ((hp.hasBochnerIntegral_mul_iff ht).mpr
    (hasBochnerIntegral_integral hi.bochnerIntegralExists)).integral_eq

theorem IsPDF.hasFiniteIntegral_mul [IsFiniteMeasure P] (hp : IsPDF Z P volume p)
    {φ : ℝ → ℝ} (hi : ∫⁻ x, ‖φ x‖ₑ * p x ≠ ∞) :
    HasFiniteIntegral fun x ↦ φ x * (p x).toReal := by
  rw [hasFiniteIntegral_iff_enorm]
  have h : (fun x ↦ ‖φ x‖ₑ * p x) =ᵐ[volume] fun x ↦ ‖φ x * (p x).toReal‖ₑ := by
    filter_upwards [hp.ofReal_toReal_ae_eq] with x hx
    rw [enorm_mul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, hx]
  rwa [lt_top_iff_ne_top, ← lintegral_congr_ae h]

end Real

section TwoVariables

variable {F : Type*} [SigmaAlgebra F] {ν : Measure F} {Z : Ω → F}
  {p : E × F → ℝ≥0∞} {q : F → ℝ≥0∞}

/-- Independence is equivalent to factorization for any choice of measurable versions. -/
theorem indepFun_iff_density_factorization [IsFiniteMeasure P] [SigmaFinite μ] [SigmaFinite ν]
    (hp : IsPDF (fun ω ↦ (X ω, Z ω)) P (μ.prod ν) p) (hf : IsPDF X P μ f)
    (hq : IsPDF Z P ν q) :
    IndepFun X Z P ↔ p =ᵐ[μ.prod ν] fun z ↦ f z.1 * q z.2 := by
  have hprod : (P.map X hf.aemeasurable).prod (P.map Z hq.aemeasurable) =
      (μ.prod ν).withDensity (fun z ↦ f z.1 * q z.2) := by
    rw [Measure.prod_eq_productBySections (P.map X hf.aemeasurable)
      (P.map Z hq.aemeasurable), Measure.prod_eq_productBySections μ ν]
    exact productBySections_eq fun s t hs ht ↦ by
      rw [withDensity_apply _ (hs.prod ht), ← productBySections_restrict,
        lintegral_productBySections_mul hf.measurable.aemeasurable hq.measurable.aemeasurable,
        hf.map_eq_setLIntegral hs, hq.map_eq_setLIntegral ht]
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hq.aemeasurable, hprod, hp.map_eq]
  exact withDensity_eq_iff_of_sigmaFinite hp.measurable.aemeasurable
    (((hf.measurable.comp measurable_fst).mul (hq.measurable.comp measurable_snd)).aemeasurable)

/-- A joint density yields marginal versions to which the factorization test applies. -/
theorem exists_marginal_versions [IsFiniteMeasure P] [SigmaFinite μ] [SigmaFinite ν]
    (hp : IsPDF (fun ω ↦ (X ω, Z ω)) P (μ.prod ν) p) :
    ∃ f q, IsPDF X P μ f ∧ IsPDF Z P ν q ∧
      (IndepFun X Z P ↔ p =ᵐ[μ.prod ν] fun z ↦ f z.1 * q z.2) := by
  have := hp.hasPDF
  have hX : HasPDF X P μ := MeasureTheory.pdf.quasiMeasurePreserving_hasPDF'
    (μ := μ.prod ν (hasUniqueProduct_of_sigmaFinite μ ν)) (ν := μ) (g := Prod.fst)
    (fun ω ↦ (X ω, Z ω))
    (by rw [Measure.prod_eq_productBySections μ ν (h := hasUniqueProduct_of_sigmaFinite μ ν)]
        exact quasiMeasurePreserving_fst)
  have hZ : HasPDF Z P ν := MeasureTheory.pdf.quasiMeasurePreserving_hasPDF'
    (μ := μ.prod ν (hasUniqueProduct_of_sigmaFinite μ ν)) (ν := ν) (g := Prod.snd)
    (fun ω ↦ (X ω, Z ω))
    (by rw [Measure.prod_eq_productBySections μ ν (h := hasUniqueProduct_of_sigmaFinite μ ν)]
        exact quasiMeasurePreserving_snd)
  obtain ⟨f, hf⟩ := hasPDF_iff_exists_isPDF.mp hX
  obtain ⟨q, hq⟩ := hasPDF_iff_exists_isPDF.mp hZ
  exact ⟨f, q, hf, hq, indepFun_iff_density_factorization hp hf hq⟩

end TwoVariables

section Group

variable {G : Type*} [Group G] [SigmaAlgebra G] [MeasurableMul₂ G] [MeasurableInv G]
  {ν : Measure G} [IsMulLeftInvariant ν] [SFinite ν] {U V : Ω → G} {p q : G → ℝ≥0∞}

@[to_additive]
theorem IsPDF.mul_of_indepFun' (hp : IsPDF U P ν p) (hq : IsPDF V P ν q)
    (σU : SigmaFinite (P.map U hp.aemeasurable)) (σV : SigmaFinite (P.map V hq.aemeasurable))
    (hUV : IndepFun U V P) : IsPDF (U * V) P ν (p ⋆ₘₗ[ν] q) := by
  refine ⟨hp.aemeasurable.mul hq.aemeasurable,
    measurable_mlconvolution ν hp.measurable hq.measurable, ?_⟩
  rw [hUV.map_mul_eq_map_mconv_map₀' hp.aemeasurable hq.aemeasurable σU σV]
  simpa only [← hp.map_eq, ← hq.map_eq] using
    mconv_withDensity_eq_mlconvolution (μ := ν) hp.measurable hq.measurable

@[to_additive]
theorem IsPDF.mul_of_indepFun [IsFiniteMeasure P] (hp : IsPDF U P ν p) (hq : IsPDF V P ν q)
    (hUV : IndepFun U V P) : IsPDF (U * V) P ν (p ⋆ₘₗ[ν] q) :=
  hp.mul_of_indepFun' hq inferInstance inferInstance hUV

end Group

end Versions

end MeasureTheory

section Group

namespace ProbabilityTheory

variable {Ω G : Type*} {mΩ : SigmaAlgebra Ω} {ℙ : Measure Ω} [Group G] {mG : SigmaAlgebra G}
  [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [IsMulLeftInvariant μ] {X Y : Ω → G}

@[to_additive]
theorem IndepFun.mul_hasPDF' [SFinite μ] [HasPDF X ℙ μ] [HasPDF Y ℙ μ]
    (σX : SigmaFinite (ℙ.map X (HasPDF.aemeasurable X ℙ μ)))
    (σY : SigmaFinite (ℙ.map Y (HasPDF.aemeasurable Y ℙ μ))) (hXY : IndepFun X Y ℙ) :
    HasPDF (X * Y) ℙ μ := by
  have : AEMeasurable X ℙ := HasPDF.aemeasurable' μ
  have : AEMeasurable Y ℙ := HasPDF.aemeasurable' μ
  rw [hasPDF_iff_of_aemeasurable (by fun_prop),
    hXY.map_mul_eq_map_mconv_map₀' (by fun_prop) (by fun_prop) σX σY]
  refine ⟨?_, mconv_absolutelyContinuous HasPDF.absolutelyContinuous⟩
  apply HaveLebesgueDecomposition.mconv <;> exact HasPDF.absolutelyContinuous

@[to_additive]
theorem IndepFun.mul_hasPDF [SFinite μ] [HasPDF X ℙ μ] [HasPDF Y ℙ μ] [IsFiniteMeasure ℙ]
  (hXY : IndepFun X Y ℙ) : HasPDF (X * Y) ℙ μ := by
  apply hXY.mul_hasPDF' <;> apply IsFiniteMeasure.toSigmaFinite

end ProbabilityTheory

end Group
