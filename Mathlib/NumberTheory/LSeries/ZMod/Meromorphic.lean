/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Meromorphic continuation for periodic coefficients

The meromorphic section `ZMod.meromorphicLFunction` depends linearly on the coefficients.
Its residue at one is the average of a period. When this average vanishes, the section is
the embedding of the entire regular part, so cancellation takes place before evaluation.
-/

@[expose] public noncomputable section

open TopologicalSpace MeromorphicSection Set Complex

/-- If a section restricts to a holomorphic L-series continuation, then it continues any
source witnessing the same sums. This implication does not assume periodic coefficients. -/
theorem IsLSeriesContinuationFromOne.isMeromorphicContinuation {c : ℕ → ℂ}
    {D : Opens ℂ} {F : D → ℂ} (h : IsLSeriesContinuationFromOne c D F)
    {S : MeromorphicSection (⊤ : Opens ℂ)}
    (hr : restrict (le_top : D ≤ ⊤) S = ofAnalyticDomain F (fun z ↦ h.analyticOnNhd z trivial))
    {f : riemannZetaSeriesDomain → ℂ}
    (hf : ∀ z : riemannZetaSeriesDomain, LSeriesHasSum c z.val (f z)) :
    IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun z ↦ h.analyticOnNhd_source hf z trivial)) S := by
  have i : riemannZetaSeriesDomain ≤ D := h.source_subset
  have h₁ := (isLSeriesContinuationFromOne_iff_isAnalyticContinuation h.source_subset hf).mp h
  have h₂ := (isAnalyticContinuation_iff_isMeromorphicContinuation i
    (h.analyticOnNhd_source hf) h.analyticOnNhd).mp h₁
  exact h₂.trans (j := le_top) hr

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- The periodic L-function as a meromorphic section on the whole plane. -/
def meromorphicLFunction (Φ : ZMod N → ℂ) : MeromorphicSection (⊤ : Opens ℂ) :=
  ofAnalyticOn (LFunction₁ Φ) (fun s _ ↦ (differentiable_LFunction₁ Φ).analyticAt s) *
    (zetaDenominatorUnit⁻¹).val

/-- Clearing the pole gives an identity of sections, also at the germ over one. -/
theorem meromorphicLFunction_mul_sub_one (Φ : ZMod N → ℂ) :
    meromorphicLFunction Φ *
        ofAnalyticOn (fun z : ℂ ↦ z - 1) (fun _ _ ↦ analyticAt_id.sub analyticAt_const) =
      ofAnalyticOn (LFunction₁ Φ) (fun s _ ↦ (differentiable_LFunction₁ Φ).analyticAt s) := by
  change (_ * (zetaDenominatorUnit⁻¹).val) * zetaDenominatorUnit.val = _
  rw [mul_assoc, show (zetaDenominatorUnit⁻¹).val * zetaDenominatorUnit.val = 1 from
    zetaDenominatorUnit.inv_val, mul_one]

private theorem germ_meromorphicLFunction_mul_sub_one (Φ : ZMod N → ℂ) (s : ℂ) :
    germ (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)) (meromorphicLFunction Φ) *
      MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun (fun z : ℂ ↦ z - 1)
        (analyticAt_id.sub analyticAt_const)) =
      MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun (LFunction₁ Φ)
        ((differentiable_LFunction₁ Φ).analyticAt s)) := by
  have h := congrArg (germ (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)))
    (meromorphicLFunction_mul_sub_one Φ)
  rw [map_mul] at h
  exact h

/-- A nonzero period sum gives a simple pole at one. -/
theorem order_meromorphicLFunction_one (Φ : ZMod N → ℂ) (hΦ : ∑ j, Φ j ≠ 0) :
    (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) (meromorphicLFunction Φ)).order = ↑(-1 : ℤ) := by
  apply order_zetaSection_one _ (differentiable_LFunction₁ Φ)
  rw [LFunction₁_apply_one]
  exact div_ne_zero hΦ

/-- Restriction to the exact regular domain gives the analytic section of the L-function. -/
theorem restrict_meromorphicLFunction (Φ : ZMod N → ℂ) :
    restrict (le_top : LFunctionOpen Φ ≤ ⊤) (meromorphicLFunction Φ) =
      ofAnalyticDomain (U := LFunctionOpen Φ) (LFunctionOn Φ)
        (fun z ↦ analyticOnNhd_LFunctionOn Φ z trivial) := by
  apply Subtype.ext
  funext z
  change germ (⟨z.val, mem_univ _⟩ : (⊤ : Opens ℂ)) (meromorphicLFunction Φ) =
    MeromorphicGerm.ofAnalytic (AnalyticGerm.ofDomain (LFunctionOpen Φ)
      (LFunctionOpen Φ).isOpen (LFunctionOn Φ) z (analyticOnNhd_LFunctionOn Φ z trivial))
  apply mul_right_cancel₀ (MeromorphicGerm.ofAnalytic_ne_zero.mpr (zetaDenominator_ne_zero z))
  rw [germ_meromorphicLFunction_mul_sub_one, ← map_mul]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [AnalyticGerm.ofDomain, ← AnalyticGerm.ofFun_mul, AnalyticGerm.ofFun_eq_iff]
  filter_upwards [(LFunctionOpen Φ).isOpen.mem_nhds z.property] with w hw
  have hz : Function.extend (Subtype.val : LFunctionOpen Φ → ℂ) (LFunctionOn Φ) 0 w =
      LFunction Φ w hw := Subtype.val_injective.extend_apply _ _ (⟨w, hw⟩ : LFunctionOpen Φ)
  refine Eq.trans ?_ (congrArg (· * (w - 1)) hz).symm
  rw [mul_comm]
  rcases (show w ≠ 1 ∨ ∑ j, Φ j = 0 from hw) with h | h
  · exact LFunction₁_eq_mul Φ h
  · rw [LFunction_eq_regularPart_of_sum_zero h]
    simp [LFunction₁, h]

/-- The regular locus includes one exactly when the period sum vanishes. -/
theorem mem_regularLocus_meromorphicLFunction_iff (Φ : ZMod N → ℂ) (s : ℂ) :
    (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈ (meromorphicLFunction Φ).regularLocus ↔
      s ∈ LFunctionDomain Φ := by
  constructor
  · intro h
    by_contra hn
    change ¬(s ≠ 1 ∨ ∑ j, Φ j = 0) at hn
    push Not at hn
    obtain ⟨rfl, hΦ⟩ := hn
    have ho := (MeromorphicGerm.mem_regularSubring_iff_order_nonneg
      (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ)) (meromorphicLFunction Φ))).mp h
    rw [order_meromorphicLFunction_one Φ hΦ] at ho
    exact (show ¬ (0 : ℤ) ≤ -1 by decide) (WithTop.coe_le_coe.mp ho)
  · intro hs
    change (⟨s, hs⟩ : LFunctionOpen Φ) ∈
      (restrict (le_top : LFunctionOpen Φ ≤ ⊤) (meromorphicLFunction Φ)).regularLocus
    rw [restrict_meromorphicLFunction]
    exact mem_regularLocus_ofAnalyticDomain _ _ _

/-- The whole-plane section recovers the exact scalar domain. -/
theorem regularDomain_meromorphicLFunction (Φ : ZMod N → ℂ) :
    (meromorphicLFunction Φ).regularDomain = LFunctionOpen Φ := by
  ext s
  exact ((meromorphicLFunction Φ).mem_regularDomain_iff ⟨s, mem_univ _⟩).trans
    (mem_regularLocus_meromorphicLFunction_iff Φ s)

/-- Evaluation on the regular locus gives the original checked L-function. -/
@[simp] theorem eval_meromorphicLFunction (Φ : ZMod N → ℂ) (s : ℂ) (hs : s ∈ LFunctionDomain Φ) :
    (meromorphicLFunction Φ).eval
      ⟨⟨s, mem_univ _⟩, (mem_regularLocus_meromorphicLFunction_iff Φ s).mpr hs⟩ =
    LFunctionOn Φ ⟨s, hs⟩ := by
  have h : IsMeromorphicContinuation (le_top : LFunctionOpen Φ ≤ ⊤)
      (ofAnalyticDomain (U := LFunctionOpen Φ) (LFunctionOn Φ)
        (fun z ↦ analyticOnNhd_LFunctionOn Φ z trivial))
      (meromorphicLFunction Φ) := restrict_meromorphicLFunction Φ
  exact (h.eval_eq ⟨⟨s, hs⟩, mem_regularLocus_ofAnalyticDomain _ _ _⟩).symm.trans
    (eval_ofAnalyticDomain _ _ _)

open Filter Topology in
/-- The residue at one is the average over a period, including zero in the entire case. -/
theorem meromorphicLFunction_residue_one (Φ : ZMod N → ℂ) :
    Tendsto (fun s : {s : ℂ // s ≠ 1} ↦ (s.val - 1) * (meromorphicLFunction Φ).eval
      ⟨⟨s.val, mem_univ _⟩, (mem_regularLocus_meromorphicLFunction_iff Φ s.val).mpr (Or.inl s.2)⟩)
      (comap Subtype.val (𝓝 1)) (𝓝 ((∑ j, Φ j) / (N : ℂ))) := by
  have he : (fun s : {s : ℂ // s ≠ 1} ↦ (meromorphicLFunction Φ).eval
      ⟨⟨s.val, mem_univ _⟩, (mem_regularLocus_meromorphicLFunction_iff Φ s.val).mpr (Or.inl s.2)⟩) =
      (fun s : {s : ℂ // s ≠ 1} ↦ LFunction Φ s (Or.inl s.2)) :=
    funext fun s ↦ eval_meromorphicLFunction Φ s.val (Or.inl s.property)
  have ht : Tendsto (fun s : {s : ℂ // s ≠ 1} ↦
      (s.val - 1) * (fun z : {z : ℂ // z ≠ 1} ↦ LFunction Φ z (Or.inl z.2)) s)
      (comap Subtype.val (𝓝 1)) (𝓝 ((∑ j, Φ j) / (N : ℂ))) := by
    rw [Finset.sum_div]
    exact LFunction_residue_one Φ
  rw [← he] at ht
  exact ht

/-- Vanishing of the period sum cancels the common pole before evaluating at one. -/
theorem meromorphicLFunction_eq_regularPart (Φ : ZMod N → ℂ) (hΦ : ∑ j, Φ j = 0) :
    meromorphicLFunction Φ =
      ofAnalyticOn (LFunctionRegularPart Φ)
        (fun s _ ↦ (differentiable_LFunctionRegularPart Φ).analyticAt s) := by
  apply Subtype.ext
  funext z
  change germ z (meromorphicLFunction Φ) =
    MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _
      ((differentiable_LFunctionRegularPart Φ).analyticAt z.val))
  apply mul_right_cancel₀ (MeromorphicGerm.ofAnalytic_ne_zero.mpr (zetaDenominator_ne_zero z))
  rw [germ_meromorphicLFunction_mul_sub_one, ← map_mul]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [← AnalyticGerm.ofFun_mul, AnalyticGerm.ofFun_eq_iff]
  exact Filter.Eventually.of_forall fun w ↦ by simp [LFunction₁, hΦ, mul_comm]

/-- Addition in the section ring includes cancellation of poles between the summands. -/
theorem meromorphicLFunction_add (Φ Ψ : ZMod N → ℂ) :
    meromorphicLFunction (Φ + Ψ) = meromorphicLFunction Φ + meromorphicLFunction Ψ := by
  unfold meromorphicLFunction
  rw [← add_mul]
  refine congrArg (· * (zetaDenominatorUnit⁻¹).val) ?_
  apply Subtype.ext
  funext z
  change MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _ _) =
    MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _ _) +
      MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _ _)
  rw [← map_add]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [← AnalyticGerm.ofFun_add, AnalyticGerm.ofFun_eq_iff]
  refine Filter.Eventually.of_forall fun w ↦ ?_
  simp only [LFunction₁, LFunctionRegularPart, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- The zero coefficient function gives the zero section, including at one. -/
@[simp] theorem meromorphicLFunction_zero (N : ℕ) [NeZero N] :
    meromorphicLFunction (0 : ZMod N → ℂ) = 0 := by
  have h := meromorphicLFunction_add (0 : ZMod N → ℂ) 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

/-- Complex scaling of the coefficients acts by the corresponding constant section. -/
theorem meromorphicLFunction_smul (c : ℂ) (Φ : ZMod N → ℂ) :
    meromorphicLFunction (c • Φ) =
      ofAnalyticOn (fun _ ↦ c) (fun _ _ ↦ analyticAt_const) * meromorphicLFunction Φ := by
  unfold meromorphicLFunction
  rw [← mul_assoc]
  refine congrArg (· * (zetaDenominatorUnit⁻¹).val) ?_
  apply Subtype.ext
  funext z
  change MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _ _) =
    MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _ _) *
      MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _ _)
  rw [← map_mul]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [← AnalyticGerm.ofFun_mul, AnalyticGerm.ofFun_eq_iff]
  refine Filter.Eventually.of_forall fun w ↦ ?_
  simp only [LFunction₁, LFunctionRegularPart, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    mul_assoc c, ← Finset.mul_sum]
  ring

section

variable (Φ : ZMod N → ℂ) {f : riemannZetaSeriesDomain → ℂ}
  (hf : ∀ z : riemannZetaSeriesDomain, LSeriesHasSum (fun n : ℕ ↦ Φ n) z.val (f z))

/-- The periodic section extends every source with the prescribed sums. -/
theorem isMeromorphicContinuation_LFunction :
    IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun z ↦ (isLSeriesContinuationFromOne_LFunctionOn Φ).analyticOnNhd_source
        hf z trivial)) (meromorphicLFunction Φ) :=
  IsLSeriesContinuationFromOne.isMeromorphicContinuation (D := LFunctionOpen Φ)
    (isLSeriesContinuationFromOne_LFunctionOn Φ) (restrict_meromorphicLFunction Φ) hf

/-- The prescribed sums determine every germ of the periodic section. -/
theorem eq_meromorphicLFunction {S : MeromorphicSection (⊤ : Opens ℂ)}
    (h : IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun z ↦ (isLSeriesContinuationFromOne_LFunctionOn Φ).analyticOnNhd_source
        hf z trivial)) S) : S = meromorphicLFunction Φ :=
  h.unique_of_preconnected (isMeromorphicContinuation_LFunction Φ hf)
    isPreconnected_univ riemannZetaSeriesDomain_nonempty

/-- The periodic series has a unique meromorphic continuation to the whole plane. -/
theorem existsUnique_meromorphicLFunction :
    ∃! S : MeromorphicSection (⊤ : Opens ℂ),
      IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
        (ofAnalyticDomain f (fun z ↦
          (isLSeriesContinuationFromOne_LFunctionOn Φ).analyticOnNhd_source hf z trivial)) S :=
  ⟨_, isMeromorphicContinuation_LFunction Φ hf, fun _ ↦ eq_meromorphicLFunction Φ hf⟩

end

end ZMod
