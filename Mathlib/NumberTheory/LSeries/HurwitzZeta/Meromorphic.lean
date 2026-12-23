/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Meromorphic continuation of Hurwitz zeta

For each fixed circle shift, `HurwitzZeta.meromorphicHurwitzZeta` agrees on the punctured
plane with the holomorphic function `HurwitzZeta.hurwitzZetaOn`. Its only pole is simple,
at one, with residue one. Subtracting two sections cancels this common pole, so the
difference can be evaluated even at one.

See `Mathlib.NumberTheory.LSeries.HurwitzZeta.Digamma` for the value of this difference
in terms of digamma and the finite part of each individual Hurwitz zeta function.
-/

@[expose] public noncomputable section

open TopologicalSpace MeromorphicSection Set Complex

namespace HurwitzZeta

/-- The entire function obtained by clearing the pole of Hurwitz zeta at one. -/
def hurwitzZeta₁ (a : UnitAddCircle) (s : ℂ) : ℂ :=
  (s - 1) * hurwitzZetaRegularPart a s + reciprocalGammaℝ s

@[fun_prop]
theorem differentiable_hurwitzZeta₁ (a : UnitAddCircle) : Differentiable ℂ (hurwitzZeta₁ a) :=
  ((differentiable_id.sub_const 1).mul (differentiable_hurwitzZetaRegularPart a)).add
    differentiable_reciprocalGammaℝ

@[simp]
theorem hurwitzZeta₁_one (a : UnitAddCircle) : hurwitzZeta₁ a 1 = 1 := by
  simp [hurwitzZeta₁]

theorem hurwitzZeta₁_eq_mul (a : UnitAddCircle) {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta₁ a s = hurwitzZeta a s hs * (s - 1) := by
  rw [hurwitzZeta₁, hurwitzZeta_eq_regularPart_add hs, add_mul, div_mul_cancel₀,
    mul_comm (s - 1)]

/-- The meromorphic section of Hurwitz zeta on the whole plane for a fixed shift. -/
def meromorphicHurwitzZeta (a : UnitAddCircle) : MeromorphicSection (⊤ : Opens ℂ) :=
  ofAnalyticOn (hurwitzZeta₁ a) (fun s _ ↦ (differentiable_hurwitzZeta₁ a).analyticAt s) *
    (zetaDenominatorUnit⁻¹).val

/-- Clearing the pole gives an identity of sections, also at the germ over one. -/
theorem meromorphicHurwitzZeta_mul_sub_one (a : UnitAddCircle) :
    meromorphicHurwitzZeta a *
        ofAnalyticOn (fun z : ℂ ↦ z - 1) (fun _ _ ↦ analyticAt_id.sub analyticAt_const) =
      ofAnalyticOn (hurwitzZeta₁ a) (fun s _ ↦ (differentiable_hurwitzZeta₁ a).analyticAt s) := by
  change (_ * (zetaDenominatorUnit⁻¹).val) * zetaDenominatorUnit.val = _
  rw [mul_assoc, show (zetaDenominatorUnit⁻¹).val * zetaDenominatorUnit.val = 1 from
    zetaDenominatorUnit.inv_val, mul_one]

private theorem germ_meromorphicHurwitzZeta_mul_sub_one (a : UnitAddCircle) (s : ℂ) :
    germ (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)) (meromorphicHurwitzZeta a) *
      MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun (fun z : ℂ ↦ z - 1)
        (analyticAt_id.sub analyticAt_const)) =
      MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun (hurwitzZeta₁ a)
        ((differentiable_hurwitzZeta₁ a).analyticAt s)) := by
  have h := congrArg (germ (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)))
    (meromorphicHurwitzZeta_mul_sub_one a)
  rw [map_mul] at h
  exact h

/-- All shifts have a simple pole at one. -/
theorem order_meromorphicHurwitzZeta_one (a : UnitAddCircle) :
    (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) (meromorphicHurwitzZeta a)).order = ↑(-1 : ℤ) :=
  order_zetaSection_one _ (differentiable_hurwitzZeta₁ a) (by simp)

/-- On the punctured plane, the section restricts to the ordinary Hurwitz function. -/
theorem restrict_meromorphicHurwitzZeta (a : UnitAddCircle) :
    restrict (le_top : riemannZetaDomain ≤ ⊤) (meromorphicHurwitzZeta a) =
      ofAnalyticDomain (U := riemannZetaDomain) (hurwitzZetaOn a)
        (fun z ↦ analyticOnNhd_hurwitzZeta a z trivial) := by
  apply Subtype.ext
  funext z
  change germ (⟨z.val, mem_univ _⟩ : (⊤ : Opens ℂ)) (meromorphicHurwitzZeta a) =
    MeromorphicGerm.ofAnalytic (AnalyticGerm.ofDomain riemannZetaDomain
      riemannZetaDomain.isOpen (hurwitzZetaOn a) z (analyticOnNhd_hurwitzZeta a z trivial))
  apply mul_right_cancel₀ (MeromorphicGerm.ofAnalytic_ne_zero.mpr (zetaDenominator_ne_zero z))
  rw [germ_meromorphicHurwitzZeta_mul_sub_one, ← map_mul]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [AnalyticGerm.ofDomain, ← AnalyticGerm.ofFun_mul, AnalyticGerm.ofFun_eq_iff]
  filter_upwards [riemannZetaDomain.isOpen.mem_nhds z.property] with w hw
  have hz : Function.extend (Subtype.val : riemannZetaDomain → ℂ) (hurwitzZetaOn a) 0 w =
      hurwitzZeta a w hw := Subtype.val_injective.extend_apply _ _ (⟨w, hw⟩ : riemannZetaDomain)
  exact (hurwitzZeta₁_eq_mul a hw).trans (congrArg (· * (w - 1)) hz).symm

/-- The regular locus excludes exactly the pole at one, for every shift. -/
theorem mem_regularLocus_meromorphicHurwitzZeta_iff (a : UnitAddCircle) (s : ℂ) :
    (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈ (meromorphicHurwitzZeta a).regularLocus ↔ s ≠ 1 := by
  constructor
  · rintro h rfl
    have ho := (MeromorphicGerm.mem_regularSubring_iff_order_nonneg
      (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) (meromorphicHurwitzZeta a))).mp h
    rw [order_meromorphicHurwitzZeta_one] at ho
    exact (show ¬ (0 : ℤ) ≤ -1 by decide) (WithTop.coe_le_coe.mp ho)
  · intro hs
    change (⟨s, hs⟩ : riemannZetaDomain) ∈
      (restrict (le_top : riemannZetaDomain ≤ ⊤) (meromorphicHurwitzZeta a)).regularLocus
    rw [restrict_meromorphicHurwitzZeta]
    exact mem_regularLocus_ofAnalyticDomain _ _ _

/-- Hurwitz zeta and Riemann zeta have the same open domain of scalar evaluation. -/
theorem regularDomain_meromorphicHurwitzZeta (a : UnitAddCircle) :
    (meromorphicHurwitzZeta a).regularDomain = riemannZetaDomain := by
  ext s
  exact ((meromorphicHurwitzZeta a).mem_regularDomain_iff ⟨s, mem_univ _⟩).trans
    (mem_regularLocus_meromorphicHurwitzZeta_iff a s)

/-- Evaluation on the regular locus gives the original checked Hurwitz function. -/
@[simp] theorem eval_meromorphicHurwitzZeta (a : UnitAddCircle) (s : ℂ) (hs : s ≠ 1) :
    (meromorphicHurwitzZeta a).eval
      ⟨⟨s, mem_univ _⟩, (mem_regularLocus_meromorphicHurwitzZeta_iff a s).mpr hs⟩ =
    hurwitzZetaOn a ⟨s, hs⟩ := by
  have h : IsMeromorphicContinuation (le_top : riemannZetaDomain ≤ ⊤)
      (ofAnalyticDomain (hurwitzZetaOn a) (fun z ↦ analyticOnNhd_hurwitzZeta a z trivial))
      (meromorphicHurwitzZeta a) := restrict_meromorphicHurwitzZeta a
  exact (h.eval_eq ⟨⟨s, hs⟩, mem_regularLocus_ofAnalyticDomain _ _ _⟩).symm.trans
    (eval_ofAnalyticDomain _ _ _)

open Filter Topology in
/-- The residue at one is one, independently of the shift. -/
theorem meromorphicHurwitzZeta_residue_one (a : UnitAddCircle) :
    Tendsto (fun s : {s : ℂ // s ≠ 1} ↦ (s.val - 1) * (meromorphicHurwitzZeta a).eval
      ⟨⟨s.val, mem_univ _⟩, (mem_regularLocus_meromorphicHurwitzZeta_iff a s.val).mpr s.property⟩)
      (comap Subtype.val (𝓝 1)) (𝓝 1) := by
  have he : (fun s : {s : ℂ // s ≠ 1} ↦ (meromorphicHurwitzZeta a).eval
      ⟨⟨s.val, mem_univ _⟩, (mem_regularLocus_meromorphicHurwitzZeta_iff a s.val).mpr s.property⟩) =
      hurwitzZetaOn a := funext fun s ↦ eval_meromorphicHurwitzZeta a s.val s.property
  have ht : Tendsto (fun s : {s : ℂ // s ≠ 1} ↦ (s.val - 1) * hurwitzZetaOn a s)
      (comap Subtype.val (𝓝 1)) (𝓝 1) := hurwitzZeta_residue_one a
  rw [← he] at ht
  exact ht

/-- The common principal part cancels identically. The difference is the section of the
entire difference of the regular parts, even at the pole of each summand. -/
theorem meromorphicHurwitzZeta_sub (a b : UnitAddCircle) :
    meromorphicHurwitzZeta a - meromorphicHurwitzZeta b =
      ofAnalyticOn (fun s ↦ hurwitzZetaRegularPart a s - hurwitzZetaRegularPart b s)
        (fun s _ ↦ (differentiable_hurwitzZetaRegularPart_sub a b).analyticAt s) := by
  apply Subtype.ext
  funext z
  change germ z (meromorphicHurwitzZeta a) - germ z (meromorphicHurwitzZeta b) =
    MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _
      ((differentiable_hurwitzZetaRegularPart_sub a b).analyticAt z.val))
  apply mul_right_cancel₀ (MeromorphicGerm.ofAnalytic_ne_zero.mpr (zetaDenominator_ne_zero z))
  rw [sub_mul, germ_meromorphicHurwitzZeta_mul_sub_one,
    germ_meromorphicHurwitzZeta_mul_sub_one, ← map_mul, sub_eq_add_neg, ← map_neg, ← map_add]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [← AnalyticGerm.ofFun_neg, ← AnalyticGerm.ofFun_add, ← AnalyticGerm.ofFun_mul,
    AnalyticGerm.ofFun_eq_iff]
  refine Filter.Eventually.of_forall fun w ↦ ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, hurwitzZeta₁]
  ring

/-- The difference of the sections is regular at one. -/
theorem mem_regularLocus_meromorphicHurwitzZeta_sub_one (a b : UnitAddCircle) :
    (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈
      (meromorphicHurwitzZeta a - meromorphicHurwitzZeta b).regularLocus := by
  rw [meromorphicHurwitzZeta_sub]
  exact mem_regularLocus_ofAnalyticOn _ _ _

/-- The common pole cancels before evaluation at one. -/
theorem eval_meromorphicHurwitzZeta_sub_one (a b : UnitAddCircle) :
    (meromorphicHurwitzZeta a - meromorphicHurwitzZeta b).eval
      ⟨⟨1, mem_univ _⟩, mem_regularLocus_meromorphicHurwitzZeta_sub_one a b⟩ =
      hurwitzZetaRegularPart a 1 - hurwitzZetaRegularPart b 1 := by
  suffices ∀ h : (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈
      (meromorphicHurwitzZeta a - meromorphicHurwitzZeta b).regularLocus,
      (meromorphicHurwitzZeta a - meromorphicHurwitzZeta b).eval ⟨⟨1, mem_univ _⟩, h⟩ =
        hurwitzZetaRegularPart a 1 - hurwitzZetaRegularPart b 1 from
    this (mem_regularLocus_meromorphicHurwitzZeta_sub_one a b)
  rw [meromorphicHurwitzZeta_sub]
  exact fun _ ↦ eval_ofAnalyticOn _ _ _

/-!
## Uniqueness from any normalized source
-/

section

variable {a : UnitAddCircle} {b : ℝ} {f : riemannZetaSeriesDomain → ℂ}
  (hb : b ∈ Icc 0 1) (ha : (b : UnitAddCircle) = a)
  (hf : ∀ z : riemannZetaSeriesDomain, HasSum (hurwitzZetaTerm b z.val) (f z))

include ha in
/-- The whole-plane section extends the series given by any representative in `[0,1]`. -/
theorem isMeromorphicContinuation_hurwitzZeta :
    IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun x ↦ analyticOnNhd_of_hasSum_hurwitzZeta hb hf x trivial))
      (meromorphicHurwitzZeta a) := by
  have h := (isHurwitzZeta_iff_isAnalyticContinuation hb ha hf).mp (isHurwitzZeta_hurwitzZeta a)
  have h' := (isAnalyticContinuation_iff_isMeromorphicContinuation riemannZetaSeriesDomain_le
    (analyticOnNhd_of_hasSum_hurwitzZeta hb hf) (analyticOnNhd_hurwitzZeta a)).mp h
  have hD : IsMeromorphicContinuation (le_top : riemannZetaDomain ≤ ⊤)
      (ofAnalyticDomain (U := riemannZetaDomain) (hurwitzZetaOn a)
        (fun z ↦ analyticOnNhd_hurwitzZeta a z trivial))
      (meromorphicHurwitzZeta a) := restrict_meromorphicHurwitzZeta a
  exact h'.trans hD

include ha in
/-- Any continuation of the witnessed series agrees with the Hurwitz section, including
its germ over one. -/
theorem eq_meromorphicHurwitzZeta {S : MeromorphicSection (⊤ : Opens ℂ)}
    (h : IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun x ↦ analyticOnNhd_of_hasSum_hurwitzZeta hb hf x trivial)) S) :
    S = meromorphicHurwitzZeta a :=
  h.unique_of_preconnected (isMeromorphicContinuation_hurwitzZeta hb ha hf)
    isPreconnected_univ riemannZetaSeriesDomain_nonempty

/-- The witnessed series has a unique meromorphic extension to the entire plane. -/
theorem existsUnique_meromorphicHurwitzZeta :
    ∃! S : MeromorphicSection (⊤ : Opens ℂ),
      IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
        (ofAnalyticDomain f (fun x ↦ analyticOnNhd_of_hasSum_hurwitzZeta hb hf x trivial)) S :=
  ⟨_, isMeromorphicContinuation_hurwitzZeta hb rfl hf,
    fun _ h ↦ eq_meromorphicHurwitzZeta hb rfl hf h⟩

/-- Congruent normalized representatives yield equal sections on the initial half-plane. -/
theorem ofAnalyticDomain_eq_of_hurwitzZetaTerm {c : ℝ} {g : riemannZetaSeriesDomain → ℂ}
    (hc : c ∈ Icc 0 1) (he : (b : UnitAddCircle) = (c : UnitAddCircle))
    (hg : ∀ z : riemannZetaSeriesDomain, HasSum (hurwitzZetaTerm c z.val) (g z)) :
    ofAnalyticDomain f (fun x ↦ analyticOnNhd_of_hasSum_hurwitzZeta hb hf x trivial) =
      ofAnalyticDomain g (fun x ↦ analyticOnNhd_of_hasSum_hurwitzZeta hc hg x trivial) := by
  have hfg : f = g := funext fun z ↦
    ((hasSum_hurwitzZetaTerm_congr hb hc he).mp (hf z)).unique (hg z)
  subst g
  rfl

end

/-- The two whole-plane sections agree at the zero shift because the positive integers
index the same initial series. This also identifies the germs at one. -/
theorem meromorphicHurwitzZeta_zero : meromorphicHurwitzZeta 0 = meromorphicRiemannZeta := by
  have h := isMeromorphicContinuation_hurwitzZeta (a := 0) (b := 0) (by simp) (by simp)
    (f := riemannZetaOn ∘ inclusion riemannZetaSeriesDomain_le)
    (fun z ↦ hasSum_hurwitzZetaTerm_zero_iff.mpr (hasSum_riemannZetaOn z))
  exact h.eq_meromorphicRiemannZeta hasSum_riemannZetaOn

end HurwitzZeta
