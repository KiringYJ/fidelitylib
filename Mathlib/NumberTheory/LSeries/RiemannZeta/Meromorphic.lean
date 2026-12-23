/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Meromorphic.AnalyticContinuation

/-!
# Meromorphic continuation of the Riemann zeta function

The Dirichlet series on the right half-plane determines the section
`meromorphicRiemannZeta` on the whole plane. Its germ at one has order `-1`, and on the
complement of one its evaluation agrees with `riemannZetaOn`.

The section is constructed by dividing the entire function `riemannZeta₁` by the section of
`s ↦ s - 1`. This denominator is a unit in the section ring since it has nonzero germ everywhere.
-/

@[expose] public noncomputable section

open TopologicalSpace MeromorphicSection Set

/-- The denominator germ of the Riemann and Hurwitz zeta functions never vanishes. -/
theorem zetaDenominator_ne_zero (s : ℂ) :
    AnalyticGerm.ofFun (fun z : ℂ ↦ z - 1)
      (analyticAt_id.sub analyticAt_const : AnalyticAt ℂ _ s) ≠ 0 :=
  AnalyticGerm.ofFun_ne_zero_of_preconnected (U := univ)
    (fun _ _ ↦ analyticAt_id.sub analyticAt_const) isPreconnected_univ
    (mem_univ _) (mem_univ 0) (by simp)

/-- The common denominator of the zeta functions is a unit of the section ring.
Its scalar value vanishes at one, but its germ there is nonzero. -/
def zetaDenominatorUnit : (MeromorphicSection (⊤ : Opens ℂ))ˣ :=
  unit (ofAnalyticOn (U := ⊤) (fun z : ℂ ↦ z - 1)
    (fun _ _ ↦ analyticAt_id.sub analyticAt_const))
    (fun z ↦ MeromorphicGerm.ofAnalytic_ne_zero.mpr (zetaDenominator_ne_zero z))

/-- An entire numerator nonzero at one gives a simple pole upon division by `s - 1`. -/
theorem order_zetaSection_one (A : ℂ → ℂ) (hA : Differentiable ℂ A) (h1 : A 1 ≠ 0) :
    (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ))
      (ofAnalyticOn A (fun z _ ↦ hA.analyticAt z) * (zetaDenominatorUnit⁻¹).val)).order =
        ↑(-1 : ℤ) := by
  let a := AnalyticGerm.ofFun A (hA.analyticAt 1)
  let S := ofAnalyticOn (U := ⊤) A (fun z _ ↦ hA.analyticAt z) * (zetaDenominatorUnit⁻¹).val
  have he : S * zetaDenominatorUnit.val = ofAnalyticOn A (fun z _ ↦ hA.analyticAt z) := by
    dsimp only [S]
    rw [mul_assoc, show (zetaDenominatorUnit⁻¹).val * zetaDenominatorUnit.val = 1 from
      zetaDenominatorUnit.inv_val, mul_one]
  have hg := congrArg (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ))) he
  rw [map_mul] at hg
  have h : germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) S =
      Checked.div (MeromorphicGerm.ofAnalytic a)
        (MeromorphicGerm.ofAnalytic (AnalyticGerm.coordinate 1))
        (MeromorphicGerm.ofAnalytic_ne_zero.mpr (AnalyticGerm.coordinate_ne_zero 1)).isUnit :=
    eq_div_iff.mpr hg
  have ha : a.order = 0 := (AnalyticGerm.order_eq_zero_iff _).mpr h1
  have hb := AnalyticGerm.order_coordinate_pow (z := 1) 1
  rw [pow_one] at hb
  change (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) S).order = _
  rw [h, MeromorphicGerm.order_div _ _ (AnalyticGerm.coordinate_ne_zero 1)]
  simp only [ha, hb]
  exact WithTop.checked_sub_coe (0 : ℤ) 1 _

/-- The meromorphic Riemann zeta function on the whole complex plane. -/
def meromorphicRiemannZeta : MeromorphicSection (⊤ : Opens ℂ) :=
  ofAnalyticOn riemannZeta₁ (fun s _ ↦ differentiable_riemannZeta₁.analyticAt s) *
    (zetaDenominatorUnit⁻¹).val

/-- Clearing the pole gives a global identity of sections, including the germ at one. -/
theorem meromorphicRiemannZeta_mul_sub_one :
    meromorphicRiemannZeta *
        ofAnalyticOn (fun z : ℂ ↦ z - 1) (fun _ _ ↦ analyticAt_id.sub analyticAt_const) =
      ofAnalyticOn riemannZeta₁ (fun s _ ↦ differentiable_riemannZeta₁.analyticAt s) := by
  change (_ * (zetaDenominatorUnit⁻¹).val) * zetaDenominatorUnit.val = _
  rw [mul_assoc, show (zetaDenominatorUnit⁻¹).val * zetaDenominatorUnit.val = 1 from
    zetaDenominatorUnit.inv_val, mul_one]

private theorem germ_meromorphicRiemannZeta_mul_sub_one (s : ℂ) :
    germ (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)) meromorphicRiemannZeta *
      MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun (fun z : ℂ ↦ z - 1)
        (analyticAt_id.sub analyticAt_const)) =
      MeromorphicGerm.ofAnalytic
        (AnalyticGerm.ofFun riemannZeta₁ (differentiable_riemannZeta₁.analyticAt s)) := by
  have h := congrArg (germ (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)))
    meromorphicRiemannZeta_mul_sub_one
  rw [map_mul] at h
  exact h

/-- The Riemann zeta function has a simple pole at one. -/
theorem order_meromorphicRiemannZeta_one :
    (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) meromorphicRiemannZeta).order = ↑(-1 : ℤ) :=
  order_zetaSection_one riemannZeta₁ differentiable_riemannZeta₁ (by simp)

/-- On the punctured plane, the zeta section is the section of the holomorphic zeta function. -/
theorem restrict_meromorphicRiemannZeta :
    restrict (le_top : riemannZetaDomain ≤ ⊤) meromorphicRiemannZeta =
      ofAnalyticDomain (U := riemannZetaDomain) riemannZetaOn
        (fun z ↦ analyticOn_riemannZeta z trivial) := by
  apply Subtype.ext
  funext z
  change germ (⟨z.val, mem_univ _⟩ : (⊤ : Opens ℂ)) meromorphicRiemannZeta =
    MeromorphicGerm.ofAnalytic (AnalyticGerm.ofDomain riemannZetaDomain
      riemannZetaDomain.isOpen riemannZetaOn z (analyticOn_riemannZeta z trivial))
  apply mul_right_cancel₀ (MeromorphicGerm.ofAnalytic_ne_zero.mpr (zetaDenominator_ne_zero z))
  rw [germ_meromorphicRiemannZeta_mul_sub_one, ← map_mul]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [AnalyticGerm.ofDomain, ← AnalyticGerm.ofFun_mul, AnalyticGerm.ofFun_eq_iff]
  filter_upwards [riemannZetaDomain.isOpen.mem_nhds z.property] with w hw
  have hz : Function.extend (Subtype.val : riemannZetaDomain → ℂ) riemannZetaOn 0 w =
      riemannZeta w hw := Subtype.val_injective.extend_apply _ _ (⟨w, hw⟩ : riemannZetaDomain)
  refine Eq.trans ?_ (congrArg (· * (w - 1)) hz).symm
  rw [riemannZeta_eq_inv_sub_mul hw, mul_comm, ← mul_assoc, mul_inv_cancel₀, one_mul]

/-- The regular locus of the zeta section excludes exactly one. -/
theorem mem_regularLocus_meromorphicRiemannZeta_iff (s : ℂ) :
    (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈ meromorphicRiemannZeta.regularLocus ↔ s ≠ 1 := by
  constructor
  · rintro h rfl
    have ho := (MeromorphicGerm.mem_regularSubring_iff_order_nonneg
      (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) meromorphicRiemannZeta)).mp h
    rw [order_meromorphicRiemannZeta_one] at ho
    exact (show ¬ (0 : ℤ) ≤ -1 by decide) (WithTop.coe_le_coe.mp ho)
  · intro hs
    change (⟨s, hs⟩ : riemannZetaDomain) ∈
      (restrict (le_top : riemannZetaDomain ≤ ⊤) meromorphicRiemannZeta).regularLocus
    rw [restrict_meromorphicRiemannZeta]
    exact mem_regularLocus_ofAnalyticDomain _ _ _

/-- Scalar evaluation of the meromorphic section recovers the checked zeta function. -/
@[simp] theorem eval_meromorphicRiemannZeta (s : ℂ) (hs : s ≠ 1) :
    meromorphicRiemannZeta.eval
      ⟨⟨s, mem_univ _⟩, (mem_regularLocus_meromorphicRiemannZeta_iff s).mpr hs⟩ =
    riemannZetaOn ⟨s, hs⟩ := by
  have h : IsMeromorphicContinuation (le_top : riemannZetaDomain ≤ ⊤)
      (ofAnalyticDomain riemannZetaOn (fun z ↦ analyticOn_riemannZeta z trivial))
      meromorphicRiemannZeta := restrict_meromorphicRiemannZeta
  exact (h.eval_eq ⟨⟨s, hs⟩, mem_regularLocus_ofAnalyticDomain _ _ _⟩).symm.trans
    (eval_ofAnalyticDomain _ _ _)

/-- The regular domain of the whole-plane section is exactly the scalar domain of ζ. -/
theorem regularDomain_meromorphicRiemannZeta :
    meromorphicRiemannZeta.regularDomain = riemannZetaDomain := by
  ext s
  exact (meromorphicRiemannZeta.mem_regularDomain_iff ⟨s, mem_univ _⟩).trans
    (mem_regularLocus_meromorphicRiemannZeta_iff s)

open Filter Topology in
/-- The residue of the section at its simple pole is one, computed on the punctured plane. -/
theorem meromorphicRiemannZeta_residue_one :
    Tendsto (fun s : {s : ℂ // s ≠ 1} ↦ (s.val - 1) * meromorphicRiemannZeta.eval
      ⟨⟨s.val, mem_univ _⟩, (mem_regularLocus_meromorphicRiemannZeta_iff s.val).mpr s.property⟩)
      (comap Subtype.val (𝓝 1)) (𝓝 1) := by
  have he : (fun s : {s : ℂ // s ≠ 1} ↦ meromorphicRiemannZeta.eval
      ⟨⟨s.val, mem_univ _⟩, (mem_regularLocus_meromorphicRiemannZeta_iff s.val).mpr s.property⟩) =
      riemannZetaOn := funext fun s ↦ eval_meromorphicRiemannZeta s.val s.property
  have ht : Tendsto (fun s : {s : ℂ // s ≠ 1} ↦ (s.val - 1) * riemannZetaOn s)
      (comap Subtype.val (𝓝 1)) (𝓝 1) := riemannZeta_residue_one
  rw [← he] at ht
  exact ht

/-!
## Uniqueness from the positive-integer Dirichlet series

The source can be any function with the stated sum witnesses. They determine its values
and hence its analytic germs. No pole data enter the uniqueness theorem.
-/

section

variable {f : riemannZetaSeriesDomain → ℂ}
  (hf : ∀ z : riemannZetaSeriesDomain, HasSum (riemannZetaTerm z.val) (f z))

/-- The whole-plane section of ζ continues every witnessed source on the initial half-plane. -/
theorem isMeromorphicContinuation_riemannZeta :
    IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun x ↦ analyticOnNhd_of_hasSum_riemannZeta hf x trivial))
      meromorphicRiemannZeta := by
  have h := (isRiemannZeta_iff_isAnalyticContinuation hf).mp isRiemannZeta_riemannZeta
  have h' := (isAnalyticContinuation_iff_isMeromorphicContinuation riemannZetaSeriesDomain_le
    (analyticOnNhd_of_hasSum_riemannZeta hf) analyticOn_riemannZeta).mp h
  have hD : IsMeromorphicContinuation (le_top : riemannZetaDomain ≤ ⊤)
      (ofAnalyticDomain (U := riemannZetaDomain) riemannZetaOn
        (fun z ↦ analyticOn_riemannZeta z trivial))
      meromorphicRiemannZeta := restrict_meromorphicRiemannZeta
  exact h'.trans hD

/-- The series determines the whole section, including the germ at its pole. -/
theorem IsMeromorphicContinuation.eq_meromorphicRiemannZeta
    {S : MeromorphicSection (⊤ : Opens ℂ)}
    (h : IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun x ↦ analyticOnNhd_of_hasSum_riemannZeta hf x trivial)) S) :
    S = meromorphicRiemannZeta :=
  h.unique_of_preconnected (isMeromorphicContinuation_riemannZeta hf)
    isPreconnected_univ riemannZetaSeriesDomain_nonempty

/-- Every function given by the positive-integer series on the initial half-plane has a
unique meromorphic continuation to the whole plane. -/
theorem existsUnique_meromorphicRiemannZeta :
    ∃! S : MeromorphicSection (⊤ : Opens ℂ),
      IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
        (ofAnalyticDomain f (fun x ↦ analyticOnNhd_of_hasSum_riemannZeta hf x trivial)) S :=
  ⟨_, isMeromorphicContinuation_riemannZeta hf, fun _ h ↦ h.eq_meromorphicRiemannZeta hf⟩

include hf in
/-- The pole at one prevents a holomorphic continuation of the series to the whole plane. -/
theorem not_exists_isAnalyticContinuation_riemannZeta :
    ¬ ∃ F, IsAnalyticContinuation (show (riemannZetaSeriesDomain : Set ℂ) ⊆ univ from
      subset_univ _) f F := by
  rintro ⟨F, hF⟩
  have h := (isAnalyticContinuation_iff_isMeromorphicContinuation
    (le_top : riemannZetaSeriesDomain ≤ ⊤) (analyticOnNhd_of_hasSum_riemannZeta hf)
    hF.analyticOnNhd).mp hF
  have hr : (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈ meromorphicRiemannZeta.regularLocus := by
    rw [← h.eq_meromorphicRiemannZeta hf]
    exact mem_regularLocus_ofAnalyticDomain _ _ _
  exact (mem_regularLocus_meromorphicRiemannZeta_iff 1).mp hr rfl

end
