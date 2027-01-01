/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Order.Filter.Germ.Representative
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Lebesgue decomposition

A signed measure admits a decomposition when both its Jordan parts admit one. The singular
component is unique as a signed measure. The integrable density is unique almost everywhere.
`SignedMeasure.IsRNDeriv` specifies the representatives of `SignedMeasure.rnDeriv`; the latter
is the germ of the density. For a complex measure the corresponding statements hold coordinatewise.
The proofs require no σ-finiteness of the reference measure when a decomposition is given.

For each finite positive component, a nonnegative density with finite integral is finite almost
everywhere. We first obtain a measurable representative with finite values everywhere and only
then pass to a real density. No pointwise representative is part of the public choice.
-/

@[expose] public section

noncomputable section

open scoped MeasureTheory NNReal ENNReal

open Set

variable {α : Type*} {m : SigmaAlgebra α} {μ : MeasureTheory.Measure α}

namespace MeasureTheory

namespace SignedMeasure

open Measure

/-- A signed measure `s` is said to `HaveLebesgueDecomposition` with respect to a measure `μ`
if the positive part and the negative part of `s` both `HaveLebesgueDecomposition` with
respect to `μ`. -/
class HaveLebesgueDecomposition (s : SignedMeasure α) (μ : Measure α) : Prop where
  posPart : s.toJordanDecomposition.posPart.HaveLebesgueDecomposition μ
  negPart : s.toJordanDecomposition.negPart.HaveLebesgueDecomposition μ

attribute [instance] HaveLebesgueDecomposition.posPart

attribute [instance] HaveLebesgueDecomposition.negPart

theorem not_haveLebesgueDecomposition_iff (s : SignedMeasure α) (μ : Measure α) :
    ¬s.HaveLebesgueDecomposition μ ↔
      ¬s.toJordanDecomposition.posPart.HaveLebesgueDecomposition μ ∨
        ¬s.toJordanDecomposition.negPart.HaveLebesgueDecomposition μ :=
  ⟨fun h => not_or_of_imp fun hp hn => h ⟨hp, hn⟩, fun h hl => (not_and_or.2 h) ⟨hl.1, hl.2⟩⟩

-- `inferInstance` directly does not work
-- see Note [lower instance priority]
instance (priority := 100) haveLebesgueDecomposition_of_sigmaFinite (s : SignedMeasure α)
    (μ : Measure α) [SigmaFinite μ] : s.HaveLebesgueDecomposition μ where
  posPart := inferInstance
  negPart := inferInstance

instance haveLebesgueDecomposition_neg (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] : (-s).HaveLebesgueDecomposition μ where
  posPart := by
    rw [toJordanDecomposition_neg, JordanDecomposition.neg_posPart]
    infer_instance
  negPart := by
    rw [toJordanDecomposition_neg, JordanDecomposition.neg_negPart]
    infer_instance

instance haveLebesgueDecomposition_smul (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] (r : ℝ≥0) : (r • s).HaveLebesgueDecomposition μ where
  posPart := by
    rw [toJordanDecomposition_smul, JordanDecomposition.smul_posPart]
    infer_instance
  negPart := by
    rw [toJordanDecomposition_smul, JordanDecomposition.smul_negPart]
    infer_instance

instance haveLebesgueDecomposition_smul_real (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] (r : ℝ) : (r • s).HaveLebesgueDecomposition μ := by
  by_cases! hr : 0 ≤ r
  · lift r to ℝ≥0 using hr
    exact s.haveLebesgueDecomposition_smul μ _
  · refine
      { posPart := by
          rw [toJordanDecomposition_smul_real, JordanDecomposition.real_smul_posPart_neg _ _ hr]
          infer_instance
        negPart := by
          rw [toJordanDecomposition_smul_real, JordanDecomposition.real_smul_negPart_neg _ _ hr]
          infer_instance }

/-- The singular part is the difference of the singular parts of the Jordan components. -/
def singularPart (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] : SignedMeasure α :=
  (s.toJordanDecomposition.posPart.singularPart μ).toSignedMeasure -
    (s.toJordanDecomposition.negPart.singularPart μ).toSignedMeasure

section

theorem singularPart_mutuallySingular (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] :
    s.toJordanDecomposition.posPart.singularPart μ ⟂ₘ
      s.toJordanDecomposition.negPart.singularPart μ :=
  (s.toJordanDecomposition.mutuallySingular.singularPart μ).mono le_rfl (singularPart_le _ _)

theorem singularPart_totalVariation (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] :
    (s.singularPart μ).totalVariation =
      s.toJordanDecomposition.posPart.singularPart μ +
        s.toJordanDecomposition.negPart.singularPart μ := by
  have :
    (s.singularPart μ).toJordanDecomposition =
      ⟨s.toJordanDecomposition.posPart.singularPart μ,
        s.toJordanDecomposition.negPart.singularPart μ, singularPart_mutuallySingular s μ⟩ := by
    refine JordanDecomposition.toSignedMeasure_injective ?_
    rw [toSignedMeasure_toJordanDecomposition, singularPart, JordanDecomposition.toSignedMeasure]
  rw [totalVariation, this]

nonrec theorem mutuallySingular_singularPart (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] :
    singularPart s μ ⟂ᵥ μ.toENNRealVectorMeasure := by
  rw [mutuallySingular_ennreal_iff, singularPart_totalVariation,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
  exact (mutuallySingular_singularPart _ _).add_left (mutuallySingular_singularPart _ _)

end


variable {s t : SignedMeasure α}

theorem jordanDecomposition_add_withDensity_mutuallySingular {f : α → ℝ} (hf : Measurable f)
    (htμ : t ⟂ᵥ μ.toENNRealVectorMeasure) :
    (t.toJordanDecomposition.posPart + μ.withDensity fun x : α => ENNReal.ofReal (f x)) ⟂ₘ
      t.toJordanDecomposition.negPart + μ.withDensity fun x : α => ENNReal.ofReal (-f x) := by
  rw [mutuallySingular_ennreal_iff, totalVariation_mutuallySingular_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at htμ
  exact
    ((JordanDecomposition.mutuallySingular _).add_right
          (htμ.1.mono_ac (refl _) (withDensity_absolutelyContinuous _ _))).add_left
      ((htμ.2.symm.mono_ac (withDensity_absolutelyContinuous _ _) (refl _)).add_right
        (withDensity_ofReal_mutuallySingular hf))

theorem toJordanDecomposition_eq_of_eq_add_withDensity {f : α → ℝ} (hf : Measurable f)
    (hfi : Integrable f μ) (htμ : t ⟂ᵥ μ.toENNRealVectorMeasure)
    (hadd : s = t + μ.withDensityᵥ f hfi.hasBochnerDensity) :
    s.toJordanDecomposition =
      @JordanDecomposition.mk α _
        (t.toJordanDecomposition.posPart + μ.withDensity fun x => ENNReal.ofReal (f x))
        (t.toJordanDecomposition.negPart + μ.withDensity fun x => ENNReal.ofReal (-f x))
        (by have := isFiniteMeasure_withDensity_ofReal hfi.2; infer_instance)
        (by have := isFiniteMeasure_withDensity_ofReal hfi.neg.2; infer_instance)
        (jordanDecomposition_add_withDensity_mutuallySingular hf htμ) := by
  have := isFiniteMeasure_withDensity_ofReal hfi.2
  have := isFiniteMeasure_withDensity_ofReal hfi.neg.2
  refine toJordanDecomposition_eq ?_
  simp_rw [JordanDecomposition.toSignedMeasure, hadd]
  ext i hi
  rw [_root_.sub_apply, toSignedMeasure_apply_measurable hi,
      toSignedMeasure_apply_measurable hi, measureReal_add_apply, measureReal_add_apply,
      add_sub_add_comm, ← toSignedMeasure_apply_measurable hi,
      ← toSignedMeasure_apply_measurable hi, ← _root_.sub_apply,
      ← JordanDecomposition.toSignedMeasure, toSignedMeasure_toJordanDecomposition,
      _root_.add_apply, ← toSignedMeasure_apply_measurable hi,
      ← toSignedMeasure_apply_measurable hi,
      withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hfi,
      _root_.sub_apply]

theorem haveLebesgueDecomposition_mk (μ : Measure α) {f : α → ℝ} (hf : Measurable f)
    (hfi : Integrable f μ) (htμ : t ⟂ᵥ μ.toENNRealVectorMeasure)
    (hadd : s = t + μ.withDensityᵥ f hfi.hasBochnerDensity) :
    s.HaveLebesgueDecomposition μ := by
  have htμ' := htμ
  rw [mutuallySingular_ennreal_iff] at htμ
  change _ ⟂ₘ VectorMeasure.equivMeasure.toFun (VectorMeasure.equivMeasure.invFun μ) at htμ
  rw [VectorMeasure.equivMeasure.right_inv, totalVariation_mutuallySingular_iff] at htμ
  refine
    { posPart := by
        use ⟨t.toJordanDecomposition.posPart, fun x => ENNReal.ofReal (f x)⟩
        refine ⟨hf.ennreal_ofReal, htμ.1, ?_⟩
        rw [toJordanDecomposition_eq_of_eq_add_withDensity hf hfi htμ' hadd]
      negPart := by
        use ⟨t.toJordanDecomposition.negPart, fun x => ENNReal.ofReal (-f x)⟩
        refine ⟨hf.neg.ennreal_ofReal, htμ.2, ?_⟩
        rw [toJordanDecomposition_eq_of_eq_add_withDensity hf hfi htμ' hadd] }

private theorem eq_singularPart' [s.HaveLebesgueDecomposition μ] (t : SignedMeasure α)
    {f : α → ℝ} (hf : Measurable f)
    (hfi : Integrable f μ) (htμ : t ⟂ᵥ μ.toENNRealVectorMeasure)
    (hadd : s = t + μ.withDensityᵥ f hfi.hasBochnerDensity) :
    t = s.singularPart μ := by
  have htμ' := htμ
  rw [mutuallySingular_ennreal_iff, totalVariation_mutuallySingular_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at htμ
  rw [singularPart, ← t.toSignedMeasure_toJordanDecomposition,
    JordanDecomposition.toSignedMeasure]
  congr
  · have hfpos : Measurable fun x => ENNReal.ofReal (f x) := by fun_prop
    refine eq_singularPart hfpos htμ.1 ?_
    rw [toJordanDecomposition_eq_of_eq_add_withDensity hf hfi htμ' hadd]
  · have hfneg : Measurable fun x => ENNReal.ofReal (-f x) := by fun_prop
    refine eq_singularPart hfneg htμ.2 ?_
    rw [toJordanDecomposition_eq_of_eq_add_withDensity hf hfi htμ' hadd]

/-- Given a measure `μ`, signed measures `s` and `t`, and an integrable function `f` such that
`t` is mutually singular with respect to `μ` and `s = t + μ.withDensityᵥ f hfi.hasBochnerDensity`,
we have
`t = singularPart s μ`, i.e. `t` is the singular part of the Lebesgue decomposition between
`s` and `μ`. -/
theorem eq_singularPart [s.HaveLebesgueDecomposition μ] (t : SignedMeasure α)
    (f : α → ℝ) (hfi : Integrable f μ)
    (htμ : t ⟂ᵥ μ.toENNRealVectorMeasure) (hadd : s = t + μ.withDensityᵥ f hfi.hasBochnerDensity) :
    t = s.singularPart μ :=
  eq_singularPart' t hfi.1.measurable_mk (hfi.congr hfi.1.ae_eq_mk) htμ <|
    hadd.trans (congrArg (t + ·) (WithDensityᵥEq.congr_ae hfi.hasBochnerDensity hfi.1.ae_eq_mk))

/-- A function represents the integrable density in a signed Lebesgue decomposition. -/
structure IsRNDeriv (s : SignedMeasure α) (μ : Measure α) (f : α → ℝ) : Prop where
  /-- The signed density is integrable on the entire space. -/
  integrable : Integrable f μ
  /-- The remainder after integration against this density is singular. -/
  exists_singular : ∃ t : SignedMeasure α, t ⟂ᵥ μ.toENNRealVectorMeasure ∧
    s = t + μ.withDensityᵥ f integrable.hasBochnerDensity

private theorem exists_real_density (ν μ : Measure α) [IsFiniteMeasure ν]
    [ν.HaveLebesgueDecomposition μ] :
    ∃ f : α → ℝ, ∃ hi : Integrable f μ, Measurable f ∧
      (ν.singularPart μ).toSignedMeasure + μ.withDensityᵥ f hi.hasBochnerDensity =
        ν.toSignedMeasure := by
  obtain ⟨f, hf⟩ := Measure.exists_isRNDeriv ν μ
  obtain ⟨g, hg, hgfin, hfg⟩ := hf.measurable.aemeasurable.exists_ae_eq_range_subset
    (t := Iio ∞) hf.ae_lt_top ⟨0, ENNReal.zero_lt_top⟩
  have gfin : ∀ x, g x ≠ ∞ := fun x ↦ (show g x < ∞ from hgfin (mem_range_self x)).ne
  lift g to α → ℝ≥0 using gfin
  have hd := hf.congr hg hfg
  have hgi := hd.lintegral_lt_top.ne
  have := isFiniteMeasure_withDensity hgi
  refine ⟨fun x ↦ (g x : ℝ≥0∞).toReal, integrable_toReal_of_lintegral_ne_top
    hg.aemeasurable hgi, hg.ennreal_toReal, ?_⟩
  rw [withDensityᵥ_toReal hg.aemeasurable hgi, ← toSignedMeasure_add]
  apply toSignedMeasure_congr
  exact hd.decomposition.symm

theorem exists_measurable_isRNDeriv (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] : ∃ f : α → ℝ, Measurable f ∧ s.IsRNDeriv μ f := by
  obtain ⟨f, hfi, hf, he⟩ := exists_real_density s.toJordanDecomposition.posPart μ
  obtain ⟨g, hgi, hg, he'⟩ := exists_real_density s.toJordanDecomposition.negPart μ
  refine ⟨fun x ↦ f x - g x, hf.sub hg, hfi.sub hgi,
    s.singularPart μ, s.mutuallySingular_singularPart μ, ?_⟩
  rw [withDensityᵥ_sub' hfi.hasBochnerDensity hgi.hasBochnerDensity, singularPart,
    sub_add_sub_comm, he, he', ← JordanDecomposition.toSignedMeasure,
    toSignedMeasure_toJordanDecomposition]

variable {f g : α → ℝ}

theorem IsRNDeriv.congr (hf : s.IsRNDeriv μ f) (h : f =ᵐ[μ] g) : s.IsRNDeriv μ g := by
  obtain ⟨t, ht, he⟩ := hf.exists_singular
  exact ⟨hf.integrable.congr h, t, ht,
    he.trans (congrArg (t + ·) (WithDensityᵥEq.congr_ae hf.integrable.hasBochnerDensity h))⟩

theorem IsRNDeriv.haveLebesgueDecomposition (hf : s.IsRNDeriv μ f) :
    s.HaveLebesgueDecomposition μ := by
  have hg := hf.congr hf.integrable.1.ae_eq_mk
  obtain ⟨t, ht, he⟩ := hg.exists_singular
  exact haveLebesgueDecomposition_mk μ hf.integrable.1.measurable_mk hg.integrable ht he

theorem IsRNDeriv.decomposition [s.HaveLebesgueDecomposition μ] (hf : s.IsRNDeriv μ f) :
    s.singularPart μ + μ.withDensityᵥ f hf.integrable.hasBochnerDensity = s := by
  obtain ⟨t, ht, he⟩ := hf.exists_singular
  rw [← eq_singularPart t f hf.integrable ht he]
  exact he.symm

theorem IsRNDeriv.ae_eq (hf : s.IsRNDeriv μ f) (hg : s.IsRNDeriv μ g) : f =ᵐ[μ] g := by
  have := hf.haveLebesgueDecomposition
  apply HasBochnerDensity.ae_eq_of_withDensityᵥ_eq hf.integrable.hasBochnerDensity
    hg.integrable.hasBochnerDensity
  rw [← add_right_inj (s.singularPart μ), hf.decomposition, hg.decomposition]

/-- The signed density relation determines exactly one germ. -/
theorem existsUnique_germ_isRNDeriv (s : SignedMeasure α) (μ : Measure α)
    [s.HaveLebesgueDecomposition μ] :
    ∃! φ : Filter.Germ (ae μ) ℝ, ∀ f : α → ℝ, f ∈ φ ↔ s.IsRNDeriv μ f := by
  obtain ⟨g, _, hg⟩ := s.exists_measurable_isRNDeriv μ
  refine ⟨g, fun f ↦ ?_, fun φ hφ ↦ Filter.Germ.eq_of_mem ((hφ g).2 hg) (Filter.Germ.coe_mem g)⟩
  rw [Filter.Germ.mem_coe]
  exact ⟨fun h ↦ hg.congr h.symm, fun hf ↦ hf.ae_eq hg⟩

/-- The almost-everywhere class of the signed Radon–Nikodym density. -/
def rnDeriv (s : SignedMeasure α) (μ : Measure α) [s.HaveLebesgueDecomposition μ] :
    Filter.Germ (ae μ) ℝ :=
  (existsUnique_germ_isRNDeriv s μ).exists.choose

theorem mem_rnDeriv_iff [s.HaveLebesgueDecomposition μ] :
    f ∈ s.rnDeriv μ ↔ s.IsRNDeriv μ f :=
  (existsUnique_germ_isRNDeriv s μ).exists.choose_spec f

theorem IsRNDeriv.mem_rnDeriv [s.HaveLebesgueDecomposition μ] (hf : s.IsRNDeriv μ f) :
    f ∈ s.rnDeriv μ :=
  mem_rnDeriv_iff.2 hf

theorem IsRNDeriv.withDensityᵥ_eq (hf : s.IsRNDeriv μ f) (h : s ≪ᵥ μ.toENNRealVectorMeasure) :
    μ.withDensityᵥ f hf.integrable.hasBochnerDensity = s := by
  have := hf.haveLebesgueDecomposition
  rw [absolutelyContinuous_ennreal_iff, VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
    totalVariation_absolutelyContinuous_iff] at h
  have hs : s.singularPart μ = 0 := by
    rw [singularPart, Measure.toSignedMeasure_congr (Measure.singularPart_eq_zero_of_ac h.1),
      Measure.toSignedMeasure_congr (Measure.singularPart_eq_zero_of_ac h.2), sub_self]
  simpa only [hs, zero_add] using hf.decomposition

theorem IsRNDeriv.absolutelyContinuous_iff (hf : s.IsRNDeriv μ f) :
    s ≪ᵥ μ.toENNRealVectorMeasure ↔ μ.withDensityᵥ f hf.integrable.hasBochnerDensity = s :=
  ⟨hf.withDensityᵥ_eq, fun h ↦ h ▸ withDensityᵥ_absolutelyContinuous μ _⟩

theorem IsRNDeriv.neg (hf : s.IsRNDeriv μ f) : (-s).IsRNDeriv μ (-f) := by
  obtain ⟨a, ha, he⟩ := hf.exists_singular
  refine ⟨hf.integrable.neg, -a, ha.neg_left, ?_⟩
  rw [withDensityᵥ_neg hf.integrable.hasBochnerDensity, ← neg_add, ← he]

theorem IsRNDeriv.smul (hf : s.IsRNDeriv μ f) (r : ℝ) : (r • s).IsRNDeriv μ (r • f) := by
  obtain ⟨a, ha, he⟩ := hf.exists_singular
  refine ⟨hf.integrable.smul r, r • a, ha.smul_left r, ?_⟩
  rw [withDensityᵥ_smul hf.integrable.hasBochnerDensity, ← smul_add, ← he]

theorem IsRNDeriv.add (hf : s.IsRNDeriv μ f) (hg : t.IsRNDeriv μ g) :
    (s + t).IsRNDeriv μ (f + g) := by
  obtain ⟨a, ha, he⟩ := hf.exists_singular
  obtain ⟨b, hb, he'⟩ := hg.exists_singular
  refine ⟨hf.integrable.add hg.integrable, a + b, ha.add_left hb, ?_⟩
  rw [withDensityᵥ_add hf.integrable.hasBochnerDensity hg.integrable.hasBochnerDensity,
    add_add_add_comm, ← he, ← he']

theorem IsRNDeriv.sub (hf : s.IsRNDeriv μ f) (hg : t.IsRNDeriv μ g) :
    (s - t).IsRNDeriv μ (f - g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hf.add hg.neg

instance haveLebesgueDecomposition_zero (μ : Measure α) :
    (0 : SignedMeasure α).HaveLebesgueDecomposition μ := by
  have h : IsRNDeriv (0 : SignedMeasure α) μ 0 :=
    ⟨integrable_zero _ _ μ, 0, VectorMeasure.MutuallySingular.zero_left, by simp⟩
  exact h.haveLebesgueDecomposition

instance haveLebesgueDecomposition_add [s.HaveLebesgueDecomposition μ]
    [t.HaveLebesgueDecomposition μ] : (s + t).HaveLebesgueDecomposition μ :=
  ((s.exists_measurable_isRNDeriv μ).choose_spec.2.add
    (t.exists_measurable_isRNDeriv μ).choose_spec.2).haveLebesgueDecomposition

instance haveLebesgueDecomposition_sub [s.HaveLebesgueDecomposition μ]
    [t.HaveLebesgueDecomposition μ] : (s - t).HaveLebesgueDecomposition μ := by
  rw [sub_eq_add_neg]
  infer_instance

theorem singularPart_zero (μ : Measure α) : (0 : SignedMeasure α).singularPart μ = 0 := by
  refine (eq_singularPart 0 0 (integrable_zero _ _ μ) VectorMeasure.MutuallySingular.zero_left
    ?_).symm
  rw [zero_add, withDensityᵥ_zero]

variable (s t : SignedMeasure α) (μ : Measure α)
  [s.HaveLebesgueDecomposition μ] [t.HaveLebesgueDecomposition μ]

theorem singularPart_neg : (-s).singularPart μ = -s.singularPart μ := by
  obtain ⟨f, _, hf⟩ := s.exists_measurable_isRNDeriv μ
  refine (eq_singularPart _ (-f) hf.integrable.neg (s.mutuallySingular_singularPart μ).neg_left
    ?_).symm
  rw [withDensityᵥ_neg hf.integrable.hasBochnerDensity, ← neg_add, hf.decomposition]

theorem singularPart_smul (r : ℝ) : (r • s).singularPart μ = r • s.singularPart μ := by
  obtain ⟨f, _, hf⟩ := s.exists_measurable_isRNDeriv μ
  refine (eq_singularPart _ (r • f) (hf.integrable.smul r)
    ((s.mutuallySingular_singularPart μ).smul_left r) ?_).symm
  rw [withDensityᵥ_smul hf.integrable.hasBochnerDensity, ← smul_add, hf.decomposition]

theorem singularPart_smul_nnreal (r : ℝ≥0) : (r • s).singularPart μ = r • s.singularPart μ :=
  singularPart_smul s μ (r : ℝ)

theorem singularPart_add :
    (s + t).singularPart μ = s.singularPart μ + t.singularPart μ := by
  obtain ⟨f, _, hf⟩ := s.exists_measurable_isRNDeriv μ
  obtain ⟨g, _, hg⟩ := t.exists_measurable_isRNDeriv μ
  refine (eq_singularPart _ (f + g) (hf.integrable.add hg.integrable)
    ((s.mutuallySingular_singularPart μ).add_left (t.mutuallySingular_singularPart μ)) ?_).symm
  rw [withDensityᵥ_add hf.integrable.hasBochnerDensity hg.integrable.hasBochnerDensity,
    add_add_add_comm, hf.decomposition, hg.decomposition]

theorem singularPart_sub :
    (s - t).singularPart μ = s.singularPart μ - t.singularPart μ := by
  obtain ⟨f, _, hf⟩ := s.exists_measurable_isRNDeriv μ
  obtain ⟨g, _, hg⟩ := t.exists_measurable_isRNDeriv μ
  refine (eq_singularPart _ (f - g) (hf.integrable.sub hg.integrable) ?_ ?_).symm
  · rw [sub_eq_add_neg]
    exact (s.mutuallySingular_singularPart μ).add_left (t.mutuallySingular_singularPart μ).neg_left
  rw [withDensityᵥ_sub hf.integrable.hasBochnerDensity hg.integrable.hasBochnerDensity,
    sub_add_sub_comm, hf.decomposition, hg.decomposition]

theorem rnDeriv_neg : (-s).rnDeriv μ = -s.rnDeriv μ := by
  obtain ⟨f, _, hf⟩ := s.exists_measurable_isRNDeriv μ
  rw [Filter.Germ.eq_coe_of_mem hf.mem_rnDeriv]
  exact Filter.Germ.eq_coe_of_mem hf.neg.mem_rnDeriv

theorem rnDeriv_smul (r : ℝ) : (r • s).rnDeriv μ = r • s.rnDeriv μ := by
  obtain ⟨f, _, hf⟩ := s.exists_measurable_isRNDeriv μ
  rw [Filter.Germ.eq_coe_of_mem hf.mem_rnDeriv]
  exact Filter.Germ.eq_coe_of_mem (hf.smul r).mem_rnDeriv

theorem rnDeriv_add : (s + t).rnDeriv μ = s.rnDeriv μ + t.rnDeriv μ := by
  obtain ⟨f, _, hf⟩ := s.exists_measurable_isRNDeriv μ
  obtain ⟨g, _, hg⟩ := t.exists_measurable_isRNDeriv μ
  rw [Filter.Germ.eq_coe_of_mem hf.mem_rnDeriv, Filter.Germ.eq_coe_of_mem hg.mem_rnDeriv]
  exact Filter.Germ.eq_coe_of_mem (hf.add hg).mem_rnDeriv

theorem rnDeriv_sub : (s - t).rnDeriv μ = s.rnDeriv μ - t.rnDeriv μ := by
  obtain ⟨f, _, hf⟩ := s.exists_measurable_isRNDeriv μ
  obtain ⟨g, _, hg⟩ := t.exists_measurable_isRNDeriv μ
  rw [Filter.Germ.eq_coe_of_mem hf.mem_rnDeriv, Filter.Germ.eq_coe_of_mem hg.mem_rnDeriv]
  exact Filter.Germ.eq_coe_of_mem (hf.sub hg).mem_rnDeriv

end SignedMeasure

namespace ComplexMeasure

/-- A complex measure is said to `HaveLebesgueDecomposition` with respect to a positive measure
if both its real and imaginary part `HaveLebesgueDecomposition` with respect to that measure. -/
class HaveLebesgueDecomposition (c : ComplexMeasure α) (μ : Measure α) : Prop where
  rePart : c.re.HaveLebesgueDecomposition μ
  imPart : c.im.HaveLebesgueDecomposition μ

attribute [instance] HaveLebesgueDecomposition.rePart

attribute [instance] HaveLebesgueDecomposition.imPart

-- See note [lower instance priority].
instance (priority := 100) haveLebesgueDecomposition_of_sigmaFinite (c : ComplexMeasure α)
    (μ : Measure α) [SigmaFinite μ] : c.HaveLebesgueDecomposition μ :=
  ⟨inferInstance, inferInstance⟩

/-- Complex densities are determined by their two signed coordinate densities. -/
structure IsRNDeriv (c : ComplexMeasure α) (μ : Measure α) (f : α → ℂ) : Prop where
  /-- Density of the real part. -/
  re : c.re.IsRNDeriv μ (fun x ↦ (f x).re)
  /-- Density of the imaginary part. -/
  im : c.im.IsRNDeriv μ (fun x ↦ (f x).im)

variable {c : ComplexMeasure α} {f g : α → ℂ}

theorem IsRNDeriv.integrable (hf : c.IsRNDeriv μ f) : Integrable f μ := by
  rw [← memLp_one_iff_integrable, ← memLp_re_im_iff]
  exact ⟨memLp_one_iff_integrable.2 hf.re.integrable, memLp_one_iff_integrable.2 hf.im.integrable⟩

theorem IsRNDeriv.ae_eq (hf : c.IsRNDeriv μ f) (hg : c.IsRNDeriv μ g) : f =ᵐ[μ] g := by
  filter_upwards [hf.re.ae_eq hg.re, hf.im.ae_eq hg.im] with x hr hi using Complex.ext hr hi

theorem IsRNDeriv.congr (hf : c.IsRNDeriv μ f) (h : f =ᵐ[μ] g) : c.IsRNDeriv μ g :=
  ⟨hf.re.congr (h.mono fun _ h' ↦ congrArg Complex.re h'),
    hf.im.congr (h.mono fun _ h' ↦ congrArg Complex.im h')⟩

theorem exists_measurable_isRNDeriv (c : ComplexMeasure α) (μ : Measure α)
    [c.HaveLebesgueDecomposition μ] : ∃ f : α → ℂ, Measurable f ∧ c.IsRNDeriv μ f := by
  obtain ⟨f, hf, hF⟩ := c.re.exists_measurable_isRNDeriv μ
  obtain ⟨g, hg, hG⟩ := c.im.exists_measurable_isRNDeriv μ
  refine ⟨fun x ↦ ⟨f x, g x⟩, ?_, hF, hG⟩
  convert hf.complex_ofReal.add (hg.complex_ofReal.mul_const Complex.I) using 1
  funext a
  apply Complex.ext <;> simp

/-- The complex density relation determines exactly one germ. -/
theorem existsUnique_germ_isRNDeriv (c : ComplexMeasure α) (μ : Measure α)
    [c.HaveLebesgueDecomposition μ] :
    ∃! φ : Filter.Germ (ae μ) ℂ, ∀ f : α → ℂ, f ∈ φ ↔ c.IsRNDeriv μ f := by
  obtain ⟨g, _, hg⟩ := c.exists_measurable_isRNDeriv μ
  refine ⟨g, fun f ↦ ?_, fun φ hφ ↦ Filter.Germ.eq_of_mem ((hφ g).2 hg) (Filter.Germ.coe_mem g)⟩
  rw [Filter.Germ.mem_coe]
  exact ⟨fun h ↦ hg.congr h.symm, fun hf ↦ hf.ae_eq hg⟩

/-- The almost-everywhere class of the complex Radon–Nikodym density. -/
def rnDeriv (c : ComplexMeasure α) (μ : Measure α) [c.HaveLebesgueDecomposition μ] :
    Filter.Germ (ae μ) ℂ :=
  (existsUnique_germ_isRNDeriv c μ).exists.choose

theorem mem_rnDeriv_iff [c.HaveLebesgueDecomposition μ] :
    f ∈ c.rnDeriv μ ↔ c.IsRNDeriv μ f :=
  (existsUnique_germ_isRNDeriv c μ).exists.choose_spec f

theorem IsRNDeriv.mem_rnDeriv [c.HaveLebesgueDecomposition μ] (hf : c.IsRNDeriv μ f) :
    f ∈ c.rnDeriv μ :=
  mem_rnDeriv_iff.2 hf

/-- The singular component is determined by the signed components. -/
def singularPart (c : ComplexMeasure α) (μ : Measure α) [c.HaveLebesgueDecomposition μ] :
    ComplexMeasure α :=
  (c.re.singularPart μ).toComplexMeasure (c.im.singularPart μ)

theorem IsRNDeriv.haveLebesgueDecomposition (hf : c.IsRNDeriv μ f) :
    c.HaveLebesgueDecomposition μ :=
  ⟨hf.re.haveLebesgueDecomposition, hf.im.haveLebesgueDecomposition⟩

theorem IsRNDeriv.decomposition [c.HaveLebesgueDecomposition μ] (hf : c.IsRNDeriv μ f) :
    c.singularPart μ + μ.withDensityᵥ f hf.integrable.hasBochnerDensity = c := by
  conv_rhs => rw [← c.toComplexMeasure_to_signedMeasure]
  ext i hi : 1
  rw [add_apply, SignedMeasure.toComplexMeasure_apply]
  apply Complex.ext
  · rw [Complex.add_re, withDensityᵥ_apply hf.integrable.hasBochnerDensity hi,
      ← RCLike.re_eq_complex_re, ← integral_re hf.integrable.integrableOn]
    have hd := hf.re.integrable.hasBochnerDensity
    change (c.re.singularPart μ) i + integral (μ.restrict i) (fun a ↦ (f a).re) (hd _ hi) = _
    rw [← withDensityᵥ_apply hd hi, ← _root_.add_apply, hf.re.decomposition]
    rfl
  · rw [Complex.add_im, withDensityᵥ_apply hf.integrable.hasBochnerDensity hi,
      ← RCLike.im_eq_complex_im, ← integral_im hf.integrable.integrableOn]
    have hd := hf.im.integrable.hasBochnerDensity
    change (c.im.singularPart μ) i + integral (μ.restrict i) (fun a ↦ (f a).im) (hd _ hi) = _
    rw [← withDensityᵥ_apply hd hi, ← _root_.add_apply, hf.im.decomposition]
    rfl

theorem IsRNDeriv.withDensityᵥ_eq (hf : c.IsRNDeriv μ f) (h : c ≪ᵥ μ.toENNRealVectorMeasure) :
    μ.withDensityᵥ f hf.integrable.hasBochnerDensity = c := by
  have := hf.haveLebesgueDecomposition
  obtain ⟨hr, hi⟩ := (absolutelyContinuous_ennreal_iff _ _).1 h
  have hr0 := hf.re.decomposition
  have hi0 := hf.im.decomposition
  rw [hf.re.withDensityᵥ_eq hr, add_eq_right] at hr0
  rw [hf.im.withDensityᵥ_eq hi, add_eq_right] at hi0
  have h0 : c.singularPart μ = 0 := by
    rw [singularPart, hr0, hi0]
    rfl
  simpa only [h0, zero_add] using hf.decomposition

theorem IsRNDeriv.absolutelyContinuous_iff (hf : c.IsRNDeriv μ f) :
    c ≪ᵥ μ.toENNRealVectorMeasure ↔ μ.withDensityᵥ f hf.integrable.hasBochnerDensity = c :=
  ⟨hf.withDensityᵥ_eq, fun h ↦ h ▸ Measure.withDensityᵥ_absolutelyContinuous μ _⟩

end ComplexMeasure

end MeasureTheory
