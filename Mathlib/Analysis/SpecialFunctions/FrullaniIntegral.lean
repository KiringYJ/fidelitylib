/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Frullani's integral

For a locally integrable function `f : ℝ → E` on `(0, ∞)` with
`f x → L` as `x → 0⁺` and `f x → R` as `x → +∞`, and positive scales `a` and `b`,
**Frullani's integral** is
`∫ x in Ioi 0, x⁻¹ • (f (a * x) - f (b * x)) = log (b / a) • (L - R)`
when the integrand is integrable. The proof in `Frullani.hasBochnerIntegral_Ioi` shows that
the integral lies in the original target, even if the space is incomplete.

In a complete target, `Frullani.tendsto_intervalIntegral` gives the limit of the truncations
for arbitrary positive endpoints tending to zero and infinity. Only local integrability of
`f` is needed for this limit. Each truncation uses `Frullani.integralInvSMul`, with an
explicit witness of convergence on its punctured interval.
-/

public section

open Real Set Filter MeasureTheory intervalIntegral Metric

open scoped Topology Interval

namespace Frullani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
         {a b c : ℝ} {L R : E}

/-- The exact target-valued domain of the integral with weight `1 / x`. A possible zero
of the integration variable is removed before taking its reciprocal. -/
@[expose] def IntegralInvSMulExists (f : ℝ → E) (a b : ℝ) : Prop :=
  BochnerIntegralExists (fun x : ↥([[a, b]] ∩ ({0}ᶜ : Set ℝ)) ↦
    Checked.inv x.val (Ne.isUnit x.2.2) • f x.val) (volume.comap Subtype.val)

/-- The integral with weight `1 / x` on the nonzero part of the interval. -/
@[expose] noncomputable def integralInvSMul (f : ℝ → E) (a b : ℝ)
    (h : IntegralInvSMulExists f a b) : E :=
  integralSubtypeOn (fun x : ({0}ᶜ : Set ℝ) ↦
    Checked.inv x.val (Ne.isUnit x.2) • f x.val) a b
      (.of_measurable (measurableSet_singleton _).compl h)

private theorem exists_inv_extension :
    ∃ g : ℝ → ℝ, ∀ x (hx : x ≠ 0), g x = Checked.inv x hx.isUnit := by
  let g : ({0}ᶜ : Set ℝ) → ℝ := fun x ↦ Checked.inv x.val (Ne.isUnit x.2)
  exact ⟨Function.extend Subtype.val g 0, fun x hx ↦
    Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩⟩

private theorem integralInvSMulExists_iff {g : ℝ → ℝ}
    (hg : ∀ x (hx : x ≠ 0), g x = Checked.inv x hx.isUnit) :
    IntegralInvSMulExists f a b ↔ IntervalIntegralExists (fun x ↦ g x • f x) volume a b := by
  have hset : [[a, b]] ∩ ({0}ᶜ : Set ℝ) =ᵐ[volume] Ι a b := by
    refine EventuallyEq.trans ?_ Ioc_ae_eq_Icc.symm
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    exact propext (and_iff_left hx)
  have heq : (fun x : ↥([[a, b]] ∩ ({0}ᶜ : Set ℝ)) ↦
      Checked.inv x.val (Ne.isUnit x.2.2) • f x.val) =
      fun x : ↥([[a, b]] ∩ ({0}ᶜ : Set ℝ)) ↦ g x.val • f x.val := by
    funext x
    rw [hg x.val x.2.2]
  rw [IntegralInvSMulExists, heq, intervalIntegralExists_iff, ← Measure.restrict_congr_set hset]
  exact exists_congr fun _ ↦ hasBochnerIntegral_subtype_comap_iff
    (f := fun x ↦ g x • f x) (measurableSet_uIcc.inter (measurableSet_singleton _).compl)

private theorem integral_inv_smul_eq_integral {g : ℝ → ℝ}
    (hg : ∀ x (hx : x ≠ 0), g x = Checked.inv x hx.isUnit)
    (h : IntegralInvSMulExists f a b) :
    integralInvSMul f a b h =
      intervalIntegral (fun x ↦ g x • f x) a b volume ((integralInvSMulExists_iff hg).mp h) := by
  have heq : (fun x : ({0}ᶜ : Set ℝ) ↦ Checked.inv x.val (Ne.isUnit x.2) • f x.val) =
      (fun x : ({0}ᶜ : Set ℝ) ↦ g x.val • f x.val) := funext fun x ↦ by rw [hg x.val x.2]
  simp only [integralInvSMul, heq]
  exact integral_subtypeOn_eq_integral
    (fun x : ℝ ↦ g x • f x) ((volume.restrict [[a, b]]).ae_ne 0)
      ((integralInvSMulExists_iff hg).mp h)

/-- A degenerate interval carries zero mass, including at the excluded point. -/
theorem integralInvSMulExists_same (f : ℝ → E) (a : ℝ) : IntegralInvSMulExists f a a := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  exact (integralInvSMulExists_iff hg).mpr (by interval_integral_exists)

@[simp] theorem integralInvSMul_same (f : ℝ → E) (a : ℝ) :
    integralInvSMul f a a (integralInvSMulExists_same f a) = 0 := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  rw [integral_inv_smul_eq_integral hg, intervalIntegral.integral_same]

private theorem pos_of_mem_uIcc (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ [[a, b]]) :
    0 < x := (lt_min ha hb).trans_le hx.1

private theorem continuousOn_inv_extension {g : ℝ → ℝ}
    (hg : ∀ x (hx : x ≠ 0), g x = Checked.inv x hx.isUnit) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn g [[a, b]] := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (fun x : [[a, b]] ↦ g x.val) =
      fun x : [[a, b]] ↦ Checked.inv x.val (pos_of_mem_uIcc ha hb x.2).ne'.isUnit :=
    funext fun x ↦ hg x.val (pos_of_mem_uIcc ha hb x.2).ne'
  change Continuous (fun x : [[a, b]] ↦ g x.val)
  rw [heq]
  exact continuous_subtype_val.fun_inv₀

lemma intervalIntegrable_inv_smul (hf : LocallyIntegrableOn f (Ioi 0)) (ha : 0 < a)
    (hb : 0 < b) : Integrable (fun x : [[a, b]] ↦
      Checked.inv x.val ((lt_min ha hb).trans_le x.2.1).ne'.isUnit • f x.val)
      (volume.comap Subtype.val) := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  have hsub : uIcc a b ⊆ Ioi 0 := by simp [uIcc, Icc_subset_Ioi_iff, ha, hb]
  have hf_int := hf.integrableOn_compact_subset hsub isCompact_uIcc
  have hi := hf_int.continuousOn_smul (continuousOn_inv_extension hg ha hb) isCompact_uIcc
  exact ((integrableOn_iff_comap_subtypeVal measurableSet_uIcc).mp hi).congr <|
    Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, hg x.val (pos_of_mem_uIcc ha hb x.2).ne']

lemma intervalIntegrable_inv_smul_comp_mul (hf : LocallyIntegrableOn f (Ioi 0)) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    Integrable (fun x : [[a, b]] ↦
      Checked.inv x.val ((lt_min ha hb).trans_le x.2.1).ne'.isUnit • f (c * x.val))
      (volume.comap Subtype.val) := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  have hf_cint : IntervalIntegrable f volume (c * a) (c * b) :=
    intervalIntegrable_iff.mpr
      ((hf.integrableOn_compact_subset (by simp [uIcc, Icc_subset_Ioi_iff, mul_pos hc ha,
        mul_pos hc hb]) isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hf_comp : IntervalIntegrable (fun x ↦ f (c * x)) volume a b := by
    have h := hf_cint.comp_mul_left (c := c) (hc := hc.ne'.isUnit) (by finiteness) (by finiteness)
    simpa only [mul_div_cancel_left₀] using h
  have hi := hf_comp.continuousOn_smul (continuousOn_inv_extension hg ha hb)
  apply Integrable.congr ((integrableOn_iff_comap_subtypeVal measurableSet_uIcc).mp
    ((intervalIntegrable_iff' (h := by finiteness)).mp hi))
  exact Eventually.of_forall fun x ↦ by
    simp only [Function.comp_apply, hg x.val (pos_of_mem_uIcc ha hb x.2).ne']

private theorem hasIntervalIntegral_comp_mul_inv_smul {ε r : ℝ} (hc : c ≠ 0)
    {g : ℝ → ℝ} (hg : ∀ x (hx : x ≠ 0), g x = Checked.inv x hx.isUnit)
    {v : E} (hf : HasIntervalIntegral (fun x ↦ g x • f x) v volume (c * ε) (c * r)) :
    HasIntervalIntegral (fun x ↦ g x • f (c * x)) v volume ε r := by
  have h := (hf.comp_mul_left hc).smul c
  rw [smul_inv_smul₀] at h
  refine h.congr_ae ?_
  filter_upwards [(volume.restrict (uIoc ε r)).ae_ne (0 : ℝ)] with x hx
  rw [hg x hx, hg (c * x) (mul_ne_zero hc hx), smul_smul]
  congr 1
  field_simp

lemma IntegralInvSMulExists.comp_mul {ε r : ℝ} (hc : c ≠ 0)
    (h : IntegralInvSMulExists f (c * ε) (c * r)) :
    IntegralInvSMulExists (fun x ↦ f (c * x)) ε r := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  rw [integralInvSMulExists_iff hg] at h ⊢
  exact (hasIntervalIntegral_comp_mul_inv_smul hc hg h.choose_spec).intervalIntegralExists

lemma integral_comp_mul_inv_smul {ε r : ℝ} (hc : c ≠ 0)
    (h : IntegralInvSMulExists f (c * ε) (c * r)) :
    integralInvSMul (fun x ↦ f (c * x)) ε r (h.comp_mul hc) =
      integralInvSMul f (c * ε) (c * r) h := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  rw [integral_inv_smul_eq_integral hg, integral_inv_smul_eq_integral hg]
  exact (hasIntervalIntegral_comp_mul_inv_smul hc hg
    (hasIntervalIntegral_intervalIntegral ((integralInvSMulExists_iff hg).mp h)))
    |>.intervalIntegral_eq

private theorem intervalIntegrable_inv_extension_smul {g : ℝ → ℝ}
    (hg : ∀ x (hx : x ≠ 0), g x = Checked.inv x hx.isUnit) (ha : 0 < a) (hb : 0 < b)
    (h : Integrable (fun x : [[a, b]] ↦
      Checked.inv x.val (pos_of_mem_uIcc ha hb x.2).ne'.isUnit • f x.val)
      (volume.comap Subtype.val)) :
    IntervalIntegrable (fun x ↦ g x • f x) volume a b := by
  rw [intervalIntegrable_iff' (h := by finiteness),
    integrableOn_iff_comap_subtypeVal measurableSet_uIcc]
  exact h.congr (Eventually.of_forall fun x ↦ by
    simp only [Function.comp_apply, hg x.val (pos_of_mem_uIcc ha hb x.2).ne'])

section Complete

variable [CompleteSpace E]

lemma integralInvSMulExists_of_pos (hf : LocallyIntegrableOn f (Ioi 0)) (ha : 0 < a)
    (hb : 0 < b) : IntegralInvSMulExists f a b := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  have hi := intervalIntegrable_inv_extension_smul hg ha hb (intervalIntegrable_inv_smul hf ha hb)
  exact (integralInvSMulExists_iff hg).mpr hi.intervalIntegralExists

lemma integralInvSMulExists_sub_comp_mul (hf : LocallyIntegrableOn f (Ioi 0))
    (ha : 0 < a) (hb : 0 < b) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    IntegralInvSMulExists (fun x ↦ f (a * x) - f (b * x)) ε r := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  have hint {c : ℝ} (hc : 0 < c) :=
    intervalIntegrable_inv_extension_smul (f := fun x ↦ f (c * x)) hg hε hr
      (intervalIntegrable_inv_smul_comp_mul hf hε hr hc)
  apply (integralInvSMulExists_iff hg).mpr
  simp only [smul_sub]
  exact ((hint ha).sub (hint hb)).intervalIntegralExists

lemma norm_integral_inv_smul_sub_le (hf : LocallyIntegrableOn f (Ioi 0)) (ha : 0 < a)
    (hb : 0 < b) {V : E} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x ∈ uIoc a b, ‖f x - V‖ ≤ δ) :
    ‖integralInvSMul f a b (integralInvSMulExists_of_pos hf ha hb) - log (b / a) • V‖ ≤
      δ * |log (b / a)| := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  have hgc := continuousOn_inv_extension hg ha hb
  have hi := hgc.intervalIntegrable (μ := volume) |>.intervalIntegralExists
  have hlog : intervalIntegral g a b volume hi = log (b / a) := by
    rw [← integral_subtype_eq_integral g hi]
    have heq : (fun x : [[a, b]] ↦ g x.val) =
        fun x : [[a, b]] ↦ Checked.inv x.val
          (ne_of_mem_of_not_mem x.2 (notMem_uIcc_of_lt ha hb)).isUnit :=
      funext fun x ↦ hg x.val (pos_of_mem_uIcc ha hb x.2).ne'
    simp only [heq, integral_inv_of_pos ha hb]
  have hint_f := intervalIntegrable_inv_extension_smul hg ha hb
    (intervalIntegrable_inv_smul hf ha hb)
  have hint_V : IntervalIntegrable (fun x ↦ g x • V) volume a b :=
    (hgc.smul continuousOn_const).intervalIntegrable
  have hint_inv : IntervalIntegrable (fun x : ℝ ↦ g x * δ) volume a b :=
    (hgc.mul continuousOn_const).intervalIntegrable
  have hdiff : IntervalIntegralExists (fun x ↦ g x • (f x - V)) volume a b := by
    simp only [smul_sub]
    exact (hint_f.sub hint_V).intervalIntegralExists
  rw [integral_inv_smul_eq_integral hg]
  calc
    _ = ‖intervalIntegral (fun x ↦ g x • (f x - V)) a b volume hdiff‖ := by
      simp only [smul_sub, intervalIntegral.integral_sub hint_f.intervalIntegralExists
        hint_V.intervalIntegralExists, intervalIntegral.integral_smul_const g V hi, hlog]
    _ ≤ |intervalIntegral (fun x ↦ g x * δ) a b volume hint_inv.intervalIntegralExists| := by
      refine norm_integral_le_abs_of_norm_le ?_ hint_inv hdiff
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
      have hx_pos : 0 < x := pos_of_mem_uIcc ha hb (uIoc_subset_uIcc hx)
      rw [hg x hx_pos.ne', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx_pos)]
      exact mul_le_mul_of_nonneg_left (h x hx) (inv_nonneg.2 hx_pos.le)
    _ = δ * |log (b / a)| := by
      rw [intervalIntegral.integral_mul_const δ g hi, hlog, abs_mul, abs_of_nonneg hδ, mul_comm]


variable {ι : Type*} {l : Filter ι} {w : ι → Ioi (0 : ℝ)}

lemma tendsto_integral_inv_smul_of_tendsto_uniform (hf : LocallyIntegrableOn f (Ioi 0))
    (ha : 0 < a) (hb : 0 < b) {V : E}
    (huni : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ uIoc (a * (w i).val) (b * (w i).val),
      ‖f x - V‖ ≤ δ) :
    Tendsto (fun i ↦ integralInvSMul f (a * (w i).val) (b * (w i).val)
      (integralInvSMulExists_of_pos hf (mul_pos ha (w i).2) (mul_pos hb (w i).2)))
        l (𝓝 (log (b / a) • V)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set C := |log (b / a)| with hC_def
  set δ' := δ / (C + 1)
  filter_upwards [huni δ' (by positivity)] with i hbound
  let t := (w i).val
  have ht_pos : 0 < t := (w i).2
  let h := integralInvSMulExists_of_pos hf (mul_pos ha ht_pos) (mul_pos hb ht_pos)
  have hlog_eq : log (b * t / (a * t)) = log (b / a) := by
    congr 1
    field_simp
  calc dist (integralInvSMul f (a * t) (b * t) h) (log (b / a) • V)
    _ = ‖integralInvSMul f (a * t) (b * t) h - log (b / a) • V‖ := dist_eq_norm _ _
    _ = ‖integralInvSMul f (a * t) (b * t) h - log (b * t / (a * t)) • V‖ := by rw [hlog_eq]
    _ ≤ δ' * |log (b * t / (a * t))| :=
      norm_integral_inv_smul_sub_le hf (mul_pos ha ht_pos) (mul_pos hb ht_pos)
        (by positivity) hbound
    _ = δ' * C := by rw [hlog_eq]
    _ = δ * (C / (C + 1)) := by ring
    _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (lt_add_one C)) hδ
    _ = δ := mul_one δ

lemma tendsto_integral_inv_smul_nhdsWithin (hf : LocallyIntegrableOn f (Ioi 0)) (ha : 0 < a)
    (hb : 0 < b) (hL : Tendsto f (𝓝[>] 0) (𝓝 L))
    (hw : Tendsto (fun i ↦ (w i).val) l (𝓝[>] 0)) :
    Tendsto (fun i ↦ integralInvSMul f (a * (w i).val) (b * (w i).val)
      (integralInvSMulExists_of_pos hf (mul_pos ha (w i).2) (mul_pos hb (w i).2)))
        l (𝓝 (log (b / a) • L)) := by
  apply tendsto_integral_inv_smul_of_tendsto_uniform hf ha hb
  intro δ hδ
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), dist (f x) L < δ :=
    hL.eventually (ball_mem_nhds L hδ)
  rw [Filter.Eventually, mem_nhdsWithin_iff] at hev
  obtain ⟨η, hη, hη_sub⟩ := hev
  set M := max a b with hM_def
  have hM : 0 < M := lt_max_of_lt_left ha
  filter_upwards [hw.eventually
    (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hη hM)))] with i ht_bound
  let t := (w i).val
  have ht_pos : 0 < t := (w i).2
  intro x hx
  have hx_pos : 0 < x :=
    (lt_min (mul_pos ha ht_pos) (mul_pos hb ht_pos)).trans_le (uIoc_subset_uIcc hx).1
  have hx_lt_η : dist x 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    calc x
      _ ≤ max (a * t) (b * t) := (uIoc_subset_uIcc hx).2
      _ = M * t := by rw [hM_def, max_mul_of_nonneg _ _ ht_pos.le]
      _ < M * (η / M) := mul_lt_mul_of_pos_left ht_bound hM
      _ = η := mul_div_cancel₀ η (hb := hM.ne'.isUnit)
  have := hη_sub ⟨mem_ball.2 hx_lt_η, hx_pos⟩
  rw [mem_ofPred_eq, dist_eq_norm] at this
  exact le_of_lt this

/-- If `f → R` as `x → +∞` and `f` is locally integrable on `(0, ∞)`, then the weighted integral
`∫ x in a*r..b*r, x⁻¹ • f x` converges to `log(b/a) • R` as `r → +∞`. -/
lemma tendsto_integral_inv_smul_atTop (hf : LocallyIntegrableOn f (Ioi 0))
    (ha : 0 < a) (hb : 0 < b) (hR : Tendsto f atTop (𝓝 R))
    (hw : Tendsto (fun i ↦ (w i).val) l atTop) :
    Tendsto (fun i ↦ integralInvSMul f (a * (w i).val) (b * (w i).val)
      (integralInvSMulExists_of_pos hf (mul_pos ha (w i).2) (mul_pos hb (w i).2)))
        l (𝓝 (log (b / a) • R)) := by
  apply tendsto_integral_inv_smul_of_tendsto_uniform hf ha hb
  intro δ hδ
  have hev : ∀ᶠ x in atTop, dist (f x) R < δ :=
    hR.eventually (ball_mem_nhds R hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hm : 0 < min a b := lt_min ha hb
  filter_upwards [hw.eventually (eventually_ge_atTop (N / min a b))] with i ht
  let t := (w i).val
  have ht_pos : 0 < t := (w i).2
  intro x hx
  have hNx : N ≤ x :=
    calc N
      _ = min a b * (N / min a b) := by rw [← mul_div_assoc₀, mul_div_cancel_left₀]
      _ ≤ min a b * t := mul_le_mul_of_nonneg_left ht hm.le
      _ = min (a * t) (b * t) := by rw [min_mul_of_nonneg _ _ ht_pos.le]
      _ ≤ x := (uIoc_subset_uIcc hx).1
  have hdist := hN x hNx
  rw [dist_eq_norm] at hdist
  exact le_of_lt hdist

/-- **Frullani's integral**, limit form. Both endpoints of every truncation are positive,
and they can approach zero and infinity along arbitrary filters. -/
theorem tendsto_intervalIntegral (hf : LocallyIntegrableOn f (Ioi 0)) (ha : 0 < a) (hb : 0 < b)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hR : Tendsto f atTop (𝓝 R))
    {ε r : ι → Ioi (0 : ℝ)}
    (hε : Tendsto (fun i ↦ (ε i).val) l (𝓝[>] 0))
    (hr : Tendsto (fun i ↦ (r i).val) l atTop) :
    Tendsto (fun i ↦ integralInvSMul (fun x ↦ f (a * x) - f (b * x)) (ε i).val (r i).val
      (integralInvSMulExists_sub_comp_mul hf ha hb (ε i).2 (r i).2))
        l (𝓝 (log (b / a) • (L - R))) := by
  obtain ⟨g, hg⟩ := exists_inv_extension
  have hint {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
      IntervalIntegralExists (fun x ↦ g x • f x) volume p q :=
    (integralInvSMulExists_iff hg).mp (integralInvSMulExists_of_pos hf hp hq)
  rw [smul_sub]
  refine ((tendsto_integral_inv_smul_nhdsWithin hf ha hb hL hε).sub
    (tendsto_integral_inv_smul_atTop hf ha hb hR hr)).congr ?_
  intro i
  have hA := hint (mul_pos ha (ε i).2) (mul_pos ha (r i).2)
  have hB := hint (mul_pos hb (ε i).2) (mul_pos hb (r i).2)
  have hC := hint (mul_pos ha (ε i).2) (mul_pos hb (ε i).2)
  have hx := hasIntervalIntegral_comp_mul_inv_smul ha.ne' hg
    (hasIntervalIntegral_intervalIntegral hA)
  have hy := hasIntervalIntegral_comp_mul_inv_smul hb.ne' hg
    (hasIntervalIntegral_intervalIntegral hB)
  have hd := hx.sub hy
  simp only [Pi.sub_def, ← smul_sub] at hd
  simp only [integral_inv_smul_eq_integral hg]
  exact ((integral_interval_sub_interval_comm hA hB hC).symm.trans hd.intervalIntegral_eq.symm)

private theorem hasBochnerIntegral_Ioi_of_complete (hf : LocallyIntegrableOn f (Ioi 0))
    (ha : 0 < a) (hb : 0 < b)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hR : Tendsto f atTop (𝓝 R))
    (hint : Integrable (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val)))
      (volume.comap Subtype.val)) :
    HasBochnerIntegral (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val)))
      (log (b / a) • (L - R)) (volume.comap Subtype.val) := by
  obtain ⟨u, hu⟩ := exists_inv_extension
  let g (x : ℝ) := u x • (f (a * x) - f (b * x))
  have hfun : (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val))) =
      fun x : Ioi (0 : ℝ) ↦ g x.val := by
    funext x
    exact congrArg (fun v : ℝ ↦ v • (f (a * x.val) - f (b * x.val)))
      (hu x.val (mem_Ioi.mp x.2).ne').symm
  rw [hfun, hasBochnerIntegral_subtype_comap_iff (f := g) measurableSet_Ioi]
  rw [hfun] at hint
  have hg : IntegrableOn g (Ioi 0) :=
    (integrableOn_iff_comap_subtypeVal (f := g) (μ := volume) measurableSet_Ioi).mpr hint
  let ε : ℕ → Ioi (0 : ℝ) := fun n ↦ ⟨exp (-(n : ℝ)), exp_pos _⟩
  let r : ℕ → Ioi (0 : ℝ) := fun n ↦ ⟨exp n, exp_pos _⟩
  have hε : Tendsto (fun n ↦ (ε n).val) atTop (𝓝 (0 : ℝ)) :=
    tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n ↦ (r n).val) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := tendsto_intervalIntegral hf ha hb hL hR (ε := ε) (r := r)
    (tendsto_nhdsWithin_iff.mpr ⟨hε, .of_forall fun n ↦ (ε n).2⟩) hr
  have hc : AECover (volume.restrict (Ioi (0 : ℝ))) atTop
      (fun n ↦ Ioc (ε n).val (r n).val) :=
    (aecover_Ioi_of_Ioi hε).inter (aecover_Iic hr)
  refine hc.hasBochnerIntegral_of_tendsto hg (.of_forall fun n ↦ ?_) hlim
  have hle : (ε n).val ≤ (r n).val := exp_le_exp.mpr (neg_le_self (Nat.cast_nonneg _))
  have hsub : Ioc (ε n).val (r n).val ⊆ Ioi (0 : ℝ) :=
    fun _ hx ↦ (ε n).2.trans hx.1
  rw [Measure.restrict_restrict_of_subset hsub, integral_inv_smul_eq_integral hu]
  exact (hasIntervalIntegral_iff_of_le hle).mp (hasIntervalIntegral_intervalIntegral _)

end Complete

/-- **Frullani's integral**. If the difference kernel is integrable, its completed integral
is the image of `log (b / a) • (L - R)`, even when the target space is incomplete. -/
theorem hasBochnerIntegral_Ioi (hf : LocallyIntegrableOn f (Ioi 0))
    (ha : 0 < a) (hb : 0 < b)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hR : Tendsto f atTop (𝓝 R))
    (hint : Integrable (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val)))
      (volume.comap Subtype.val)) :
    HasBochnerIntegral (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val)))
      (log (b / a) • (L - R)) (volume.comap Subtype.val) := by
  let T : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hf' : LocallyIntegrableOn (T ∘ f) (Ioi 0) := by
    intro x hx
    obtain ⟨s, hs, hi⟩ := hf x hx
    exact ⟨s, hs, T.integrable_comp hi⟩
  have hc := hasBochnerIntegral_Ioi_of_complete hf' ha hb
    ((T.continuous.tendsto L).comp hL) ((T.continuous.tendsto R).comp hR)
    (by simpa only [Function.comp_def, map_smul, map_sub] using T.integrable_comp hint)
  refine ⟨hint, ?_⟩
  rw [L1.completedIntegral_apply]
  apply (T.integrable_comp hint).hasBochnerIntegral.unique
  change HasBochnerIntegral _ (T (log (b / a) • (L - R))) _
  simpa only [Function.comp_def, map_smul, map_sub] using hc

/-- **Frullani's integral** evaluated on the positive ray. -/
theorem integral_Ioi_eq (hf : LocallyIntegrableOn f (Ioi 0)) (ha : 0 < a) (hb : 0 < b)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hR : Tendsto f atTop (𝓝 R))
    (hint : Integrable (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val)))
      (volume.comap Subtype.val)) :
    integral (volume.comap Subtype.val) (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val)))
      (hasBochnerIntegral_Ioi hf ha hb hL hR hint).bochnerIntegralExists =
        log (b / a) • (L - R) :=
  (hasBochnerIntegral_Ioi hf ha hb hL hR hint).integral_eq

end Frullani
