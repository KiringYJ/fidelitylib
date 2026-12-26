/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Patrick Massot, Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.EvaluateMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Fundamental theorem of calculus

A variable-endpoint integral represents a function near the endpoints by its integral
identities on a neighborhood. The derivative theorems are local in these identities.
The second fundamental theorem constructs the integral in the target from the endpoints
of an antiderivative.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function Asymptotics

open scoped Topology ENNReal Interval NNReal

variable {ι 𝕜 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace intervalIntegral

section FTC2

variable {g' g φ : ℝ → ℝ} {a b : ℝ}

theorem hasIntervalIntegral_of_Icc (hab : a ≤ b) (h : IntegrableOn φ (Icc a b) volume) :
    HasIntervalIntegral φ (integral (volume.restrict (Icc a b)) φ
      (Integrable.bochnerIntegralExists h)) volume a b := by
  rw [hasIntervalIntegral_iff_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hasBochnerIntegral_integral _

/-- Hard part of FTC-2 for integrable derivatives, real-valued functions: one has
`g b - g a ≤ ∫ y in a..b, g' y` when `g'` is integrable.
Auxiliary lemma in the proof of `integral_eq_sub_of_hasDeriv_right_of_le`.
We give the slightly more general version that `g b - g a ≤ ∫ y in a..b, φ y` when `g' ≤ φ` and
`φ` is integrable (even if `g'` is not known to be integrable).
Version assuming that `g` is differentiable on `[a, b)`. -/
theorem sub_le_integral_of_hasDeriv_right_of_le_Ico (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hderiv : ∀ x ∈ Ico a b, HasDerivWithinAt g (g' x) (Ioi x) x)
    (φint : IntegrableOn φ (Icc a b)) (hφg : ∀ x ∈ Ico a b, g' x ≤ φ x) :
    g b - g a ≤ intervalIntegral φ a b volume
      (hasIntervalIntegral_of_Icc hab φint).intervalIntegralExists := by
  refine le_of_forall_pos_le_add fun ε εpos => ?_
  -- Bound from above `g'` by a lower-semicontinuous function `G'`.
  rcases exists_lt_lowerSemicontinuous_integral_lt φ φint εpos with
    ⟨G', f_lt_G', G'cont, G'int, G'lt_top, hG'⟩
  -- we will show by "induction" that `g t - g a ≤ ∫ u in a..t, G' u` for all `t ∈ [a, b]`.
  obtain ⟨P, hPc, hP⟩ := exists_continuousOn_primitive G'int a (left_mem_Icc.mpr hab)
  set s := {t | g t - g a ≤ P t} ∩ Icc a b
  -- the set `s` of points where this property holds is closed.
  have s_closed : IsClosed s := by
    have : ContinuousOn (fun t ↦ (g t - g a, P t)) (Icc a b) :=
      (hcont.sub continuousOn_const).prodMk hPc
    simp only [s, inter_comm]
    exact this.preimage_isClosed_of_isClosed isClosed_Icc OrderClosedTopology.isClosed_le'
  have main : Icc a b ⊆ {t | g t - g a ≤ P t} := by
    -- to show that the set `s` is all `[a, b]`, it suffices to show that any point `t` in `s`
    -- with `t < b` admits another point in `s` slightly to its right
    -- (this is a sort of real induction).
    refine s_closed.Icc_subset_of_forall_exists_gt
      (by simp [(hP a (left_mem_Icc.mpr hab)).unique .refl]) fun t ht v t_lt_v => ?_
    obtain ⟨y, g'_lt_y', y_lt_G'⟩ : ∃ y : ℝ, (g' t : EReal) < y ∧ (y : EReal) < G' t :=
      EReal.lt_iff_exists_real_btwn.1 ((EReal.coe_le_coe_iff.2 (hφg t ht.2)).trans_lt (f_lt_G' t))
    -- bound from below the increase of `∫ x in a..u, G' x` on the right of `t`, using the lower
    -- semicontinuity of `G'`.
    have I1 : ∀ᶠ u in 𝓝[>] t, (u - t) * y ≤ P u - P t := by
      have B : ∀ᶠ u in 𝓝 t, (y : EReal) < G' u := G'cont.lowerSemicontinuousAt _ _ y_lt_G'
      rcases mem_nhds_iff_exists_Ioo_subset.1 B with ⟨m, M, ⟨hm, hM⟩, H⟩
      have : Ioo t (min M b) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (lt_min hM ht.right.right)
      filter_upwards [this] with u hu
      have I : Icc t u ⊆ Icc a b := Icc_subset_Icc ht.2.1 (hu.2.le.trans (min_le_right _ _))
      have htG := hP t ⟨ht.2.1, ht.2.2.le⟩
      have huG := hP u (I (right_mem_Icc.mpr hu.1.le))
      have htu := huG.right_of_trans htG
      have hconst : HasIntervalIntegral (fun _ ↦ y) ((u - t) * y) volume t u := by
        simpa only [smul_eq_mul, integral_const] using
          (intervalIntegrable_const (μ := volume) (c := y) (a := t) (b := u)).hasIntervalIntegral
      rw [← htu.intervalIntegral_eq, ← hconst.intervalIntegral_eq]
      apply intervalIntegral.integral_mono_ae_restrict hu.1.le
        hconst.intervalIntegrable htu.intervalIntegrable
      have C1 : ∀ᵐ x : ℝ ∂volume.restrict (Icc t u), G' x < ∞ :=
        ae_mono (Measure.restrict_mono I le_rfl) G'lt_top
      have C2 : ∀ᵐ x : ℝ ∂volume.restrict (Icc t u), x ∈ Icc t u :=
        ae_restrict_mem measurableSet_Icc
      filter_upwards [C1, C2] with x G'x hx
      apply EReal.coe_le_coe_iff.1
      have : x ∈ Ioo m M := by
        simp only [hm.trans_le hx.left,
          (hx.right.trans_lt hu.right).trans_le (min_le_left M b), mem_Ioo, and_self_iff]
      refine (H this).out.le.trans_eq ?_
      exact (EReal.coe_toReal G'x.ne (f_lt_G' x).ne_bot).symm
    -- bound from above the increase of `g u - g a` on the right of `t`, using the derivative at `t`
    have I2 : ∀ᶠ u in 𝓝[>] t, g u - g t ≤ (u - t) * y := by
      have g'_lt_y : g' t < y := EReal.coe_lt_coe_iff.1 g'_lt_y'
      have hmap : map (Subtype.val : Ioi t → ℝ) (comap Subtype.val (𝓝 t)) = 𝓝[>] t := by
        rw [map_comap, Subtype.range_val, nhdsWithin]
      rw [← hmap]
      exact ((hderiv t ⟨ht.2.1, ht.2.2⟩).limsup_slope_le' self_notMem_Ioi g'_lt_y).mono
        fun u hu ↦ by
          have hpos : 0 ≤ (u : ℝ) - t := sub_nonneg.mpr u.2.le
          have hbound := mul_le_mul_of_nonneg_left hu.le hpos
          rwa [← smul_eq_mul, sub_smul_slope] at hbound
    -- combine the previous two bounds to show that `g u - g a` increases less quickly than
    -- `∫ x in a..u, G' x`.
    have I3 : ∀ᶠ u in 𝓝[>] t, g u - g t ≤ P u - P t := by
      filter_upwards [I1, I2] with u hu1 hu2 using hu2.trans hu1
    have I4 : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t (min v b) := Ioc_mem_nhdsGT <| lt_min t_lt_v ht.2.2
    -- choose a point `x` slightly to the right of `t` which satisfies the above bound
    rcases (I3.and I4).exists with ⟨x, hx, h'x⟩
    -- we check that it belongs to `s`, essentially by construction
    refine ⟨x, ?_, Ioc_subset_Ioc le_rfl (min_le_left _ _) h'x⟩
    calc
      g x - g a = g t - g a + (g x - g t) := by abel
      _ ≤ P t + (P x - P t) := add_le_add ht.1 hx
      _ = P x := by abel
  have he := (hP b (right_mem_Icc.mpr hab)).unique (hasIntervalIntegral_of_Icc hab G'int)
  rw [(hasIntervalIntegral_of_Icc hab φint).intervalIntegral_eq]
  exact (main (right_mem_Icc.mpr hab)).trans (he.trans_le hG'.le)

/-- Hard part of FTC-2 for integrable derivatives, real-valued functions: one has
`g b - g a ≤ ∫ y in a..b, g' y` when `g'` is integrable.
Auxiliary lemma in the proof of `integral_eq_sub_of_hasDeriv_right_of_le`.
We give the slightly more general version that `g b - g a ≤ ∫ y in a..b, φ y` when `g' ≤ φ` and
`φ` is integrable (even if `g'` is not known to be integrable).
Version assuming that `g` is differentiable on `(a, b)`. -/
theorem sub_le_integral_of_hasDeriv_right_of_le (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x) (φint : IntegrableOn φ (Icc a b))
    (hφg : ∀ x ∈ Ioo a b, g' x ≤ φ x) :
    g b - g a ≤ intervalIntegral φ a b volume
      (hasIntervalIntegral_of_Icc hab φint).intervalIntegralExists := by
  -- This follows from the version on a closed-open interval (applied to `[t, b)` for `t` close to
  -- `a`) and a continuity argument.
  obtain rfl | a_lt_b := hab.eq_or_lt
  · simp
  obtain ⟨P, hPc, hP⟩ := exists_continuousOn_primitive φint b (right_mem_Icc.mpr hab)
  set s := {t | g b - g t ≤ -P t} ∩ Icc a b
  have s_closed : IsClosed s := by
    have : ContinuousOn (fun t ↦ (g b - g t, -P t)) (Icc a b) :=
      (continuousOn_const.sub hcont).prodMk hPc.neg
    simp only [s, inter_comm]
    exact this.preimage_isClosed_of_isClosed isClosed_Icc isClosed_le_prod
  have A : closure (Ioc a b) ⊆ s := by
    apply s_closed.closure_subset_iff.2
    intro t ht
    refine ⟨?_, ⟨ht.1.le, ht.2⟩⟩
    change g b - g t ≤ -P t
    rw [← (hP t ⟨ht.1.le, ht.2⟩).symm.intervalIntegral_eq]
    exact
      sub_le_integral_of_hasDeriv_right_of_le_Ico ht.2 (hcont.mono (Icc_subset_Icc ht.1.le le_rfl))
        (fun x hx => hderiv x ⟨ht.1.trans_le hx.1, hx.2⟩)
        (φint.mono_set (Icc_subset_Icc ht.1.le le_rfl)) fun x hx => hφg x ⟨ht.1.trans_le hx.1, hx.2⟩
  rw [closure_Ioc a_lt_b.ne] at A
  rw [(hP a (left_mem_Icc.mpr hab)).symm.intervalIntegral_eq]
  exact (A (left_mem_Icc.2 hab)).1

/-- Auxiliary lemma in the proof of `integral_eq_sub_of_hasDeriv_right_of_le`. -/
theorem integral_le_sub_of_hasDeriv_right_of_le (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x) (φint : IntegrableOn φ (Icc a b))
    (hφg : ∀ x ∈ Ioo a b, φ x ≤ g' x) :
    intervalIntegral φ a b volume (hasIntervalIntegral_of_Icc hab φint).intervalIntegralExists ≤
      g b - g a := by
  have h := sub_le_integral_of_hasDeriv_right_of_le hab hcont.fun_neg
    (fun x hx ↦ (hderiv x hx).neg)
    φint.neg (fun x hx ↦ neg_le_neg (hφg x hx))
  have he := (hasIntervalIntegral_of_Icc hab φint).neg
  rw [he.intervalIntegral_eq] at h
  rw [(hasIntervalIntegral_of_Icc hab φint).intervalIntegral_eq]
  linarith

/-- Auxiliary lemma in the proof of `integral_eq_sub_of_hasDeriv_right_of_le`: real version -/
theorem integral_eq_sub_of_hasDeriv_right_of_le_real (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x)
    (g'int : IntegrableOn g' (Icc a b)) :
    intervalIntegral g' a b volume (hasIntervalIntegral_of_Icc hab g'int).intervalIntegralExists =
      g b - g a :=
  le_antisymm (integral_le_sub_of_hasDeriv_right_of_le hab hcont hderiv g'int fun _ _ => le_rfl)
    (sub_le_integral_of_hasDeriv_right_of_le hab hcont hderiv g'int fun _ _ => le_rfl)

variable {f f' : ℝ → E}

/-- A continuous antiderivative determines a target-valued integral, even in an incomplete
space. Testing the completed integral by real continuous linear functionals identifies
it with the image of the endpoint difference. -/
theorem hasIntervalIntegral_of_hasDeriv_right_of_le (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hint : IntervalIntegrable f' volume a b) :
    HasIntervalIntegral f' (f b - f a) volume a b := by
  rw [hasIntervalIntegral_iff_of_le hab]
  refine ⟨hint.1, ?_⟩
  rw [L1.completedIntegral_apply]
  let T : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hi := T.integrable_comp (show Integrable f' (volume.restrict (Ioc a b)) from hint.1)
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
  let g := L.comp T
  have h := (hasIntervalIntegral_iff_of_le hab).mpr (hi.hasBochnerIntegral.continuousLinearMap L)
  have hg := g.integrable_comp
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp hint)
  have hv := integral_eq_sub_of_hasDeriv_right_of_le_real hab
    (g.continuous.comp_continuousOn hcont)
    (fun x hx ↦ g.hasFDerivAt.comp_hasDerivWithinAt x (hderiv x hx)) hg
  exact h.intervalIntegral_eq.symm.trans (hv.trans (map_sub g _ _).symm)

theorem integral_eq_sub_of_hasDeriv_right_of_le (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hint : IntervalIntegrable f' volume a b) :
    intervalIntegral f' a b volume
      (hasIntervalIntegral_of_hasDeriv_right_of_le hab hcont hderiv hint).intervalIntegralExists =
        f b - f a :=
  (hasIntervalIntegral_of_hasDeriv_right_of_le hab hcont hderiv hint).intervalIntegral_eq

theorem hasIntervalIntegral_of_hasDeriv_right (hcont : ContinuousOn f (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hint : IntervalIntegrable f' volume a b) :
    HasIntervalIntegral f' (f b - f a) volume a b := by
  rcases le_total a b with hab | hba
  · simp only [uIcc_of_le hab, min_eq_left hab, max_eq_right hab] at hcont hderiv
    exact hasIntervalIntegral_of_hasDeriv_right_of_le hab hcont hderiv hint
  · simp only [uIcc_of_ge hba, min_eq_right hba, max_eq_left hba] at hcont hderiv
    simpa only [neg_sub] using
      (hasIntervalIntegral_of_hasDeriv_right_of_le hba hcont hderiv hint.symm).symm

theorem integral_eq_sub_of_hasDeriv_right (hcont : ContinuousOn f (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hint : IntervalIntegrable f' volume a b) :
    intervalIntegral f' a b volume
      (hasIntervalIntegral_of_hasDeriv_right hcont hderiv hint).intervalIntegralExists =
        f b - f a :=
  (hasIntervalIntegral_of_hasDeriv_right hcont hderiv hint).intervalIntegral_eq

theorem hasIntervalIntegral_of_hasDerivAt_of_le (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    HasIntervalIntegral f' (f b - f a) volume a b :=
  hasIntervalIntegral_of_hasDeriv_right_of_le hab hcont
    (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hint

theorem integral_eq_sub_of_hasDerivAt_of_le (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    intervalIntegral f' a b volume
      (hasIntervalIntegral_of_hasDerivAt_of_le hab hcont hderiv hint).intervalIntegralExists =
        f b - f a :=
  (hasIntervalIntegral_of_hasDerivAt_of_le hab hcont hderiv hint).intervalIntegral_eq

theorem hasIntervalIntegral_of_hasDerivAt (hderiv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) : HasIntervalIntegral f' (f b - f a) volume a b :=
  hasIntervalIntegral_of_hasDeriv_right (HasDerivAt.continuousOn hderiv)
    (fun _ hx ↦ (hderiv _ (mem_Icc_of_Ioo hx)).hasDerivWithinAt) hint

theorem integral_eq_sub_of_hasDerivAt (hderiv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    intervalIntegral f' a b volume
      (hasIntervalIntegral_of_hasDerivAt hderiv hint).intervalIntegralExists = f b - f a :=
  (hasIntervalIntegral_of_hasDerivAt hderiv hint).intervalIntegral_eq

theorem hasIntervalIntegral_of_hasDerivAt_of_tendsto (hab : a < b) {fa fb}
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hint : IntervalIntegrable f' volume a b)
    (ha : Tendsto f (𝓝[>] a) (𝓝 fa)) (hb : Tendsto f (𝓝[<] b) (𝓝 fb)) :
    HasIntervalIntegral f' (fb - fa) volume a b := by
  set F : ℝ → E := update (update f a fa) b fb
  have Fderiv : ∀ x ∈ Ioo a b, HasDerivAt F (f' x) x := by
    refine fun x hx => (hderiv x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with _ hy
    unfold F
    rw [update_of_ne hy.2.ne, update_of_ne hy.1.ne']
  have hcont : ContinuousOn F (Icc a b) := by
    rw [continuousOn_update_iff, continuousOn_update_iff, Icc_sdiff_right, Ico_sdiff_left]
    refine ⟨⟨fun z hz => (hderiv z hz).continuousAt.continuousWithinAt, ?_⟩, ?_⟩
    · exact fun _ => ha.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    · rintro -
      refine (hb.congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
      filter_upwards [Ioo_mem_nhdsLT hab] with _ hz using (update_of_ne hz.1.ne' _ _).symm
  simpa [F, hab.ne, hab.ne'] using hasIntervalIntegral_of_hasDerivAt_of_le hab.le hcont Fderiv hint


theorem integral_eq_sub_of_hasDerivAt_of_tendsto (hab : a < b) {fa fb}
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hint : IntervalIntegrable f' volume a b)
    (ha : Tendsto f (𝓝[>] a) (𝓝 fa)) (hb : Tendsto f (𝓝[<] b) (𝓝 fb)) :
    intervalIntegral f' a b volume
      (hasIntervalIntegral_of_hasDerivAt_of_tendsto hab hderiv hint ha hb).intervalIntegralExists =
        fb - fa :=
  (hasIntervalIntegral_of_hasDerivAt_of_tendsto hab hderiv hint ha hb).intervalIntegral_eq

theorem hasIntervalIntegral_deriv (hderiv : ∀ x ∈ [[a, b]], DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a b) :
    HasIntervalIntegral (deriv f) (f b - f a) volume a b :=
  hasIntervalIntegral_of_hasDerivAt (fun x hx ↦ (hderiv x hx).hasDerivAt) hint

theorem integral_deriv_eq_sub (hderiv : ∀ x ∈ [[a, b]], DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a b) :
    intervalIntegral (deriv f) a b volume
      (hasIntervalIntegral_deriv hderiv hint).intervalIntegralExists = f b - f a :=
  (hasIntervalIntegral_deriv hderiv hint).intervalIntegral_eq

theorem integral_deriv_eq_sub' (f : ℝ → E) (hderiv : deriv f = f')
    (hdiff : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x) (hcont : ContinuousOn f' (uIcc a b)) :
    intervalIntegral f' a b volume (hasIntervalIntegral_of_hasDerivAt
      (f := f) (fun x hx ↦ hderiv ▸ (hdiff x hx).hasDerivAt)
      hcont.intervalIntegrable).intervalIntegralExists = f b - f a := by
  subst f'
  exact integral_deriv_eq_sub hdiff hcont.intervalIntegrable

theorem hasIntervalIntegral_deriv_uIoo (hcont : ContinuousOn f [[a, b]])
    (hderiv : ∀ x ∈ uIoo a b, DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a b) :
    HasIntervalIntegral (deriv f) (f b - f a) volume a b :=
  hasIntervalIntegral_of_hasDeriv_right hcont
    (fun x hx ↦ (hderiv x hx).hasDerivAt.hasDerivWithinAt) hint

theorem integral_deriv_eq_sub_uIoo (hcont : ContinuousOn f [[a, b]])
    (hderiv : ∀ x ∈ uIoo a b, DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a b) :
    intervalIntegral (deriv f) a b volume
      (hasIntervalIntegral_deriv_uIoo hcont hderiv hint).intervalIntegralExists = f b - f a :=
  (hasIntervalIntegral_deriv_uIoo hcont hderiv hint).intervalIntegral_eq

/-- Oriented integral of a function on the closed interval itself. -/
noncomputable def integralSubtype {a b : ℝ} (f : [[a, b]] → E)
    (h : BochnerIntegralExists f (volume.comap Subtype.val) := by bochner_integral_exists) : E :=
  (if a ≤ b then (1 : ℝ) else -1) • integral (volume.comap Subtype.val) f h

/-- A partially defined integrand uses the trace on its actual parameter domain.
Null-measurability is required only of the portion inside the interval. -/
@[expose]
def _root_.MeasureTheory.IntervalIntegralOnExists {s : Set ℝ} (f : s → E) (a b : ℝ) : Prop :=
  NullMeasurableSet ([[a, b]] ∩ s) volume ∧
    BochnerIntegralExists (fun x : ↥([[a, b]] ∩ s) ↦ f ⟨x.val, x.2.2⟩) (volume.comap Subtype.val)

theorem _root_.MeasureTheory.IntervalIntegralOnExists.of_measurable {s : Set ℝ} {g : s → E}
    (hs : MeasurableSet s)
    (h : BochnerIntegralExists (fun x : ↥([[a, b]] ∩ s) ↦ g ⟨x.val, x.2.2⟩)
      (volume.comap Subtype.val)) : IntervalIntegralOnExists g a b :=
  ⟨(measurableSet_uIcc.inter hs).nullMeasurableSet, h⟩

theorem _root_.MeasureTheory.intervalIntegralOnExists_iff {s : Set ℝ} :
    IntervalIntegralOnExists (fun x : s ↦ f x.val) a b ↔
      NullMeasurableSet ([[a, b]] ∩ s) volume ∧
      BochnerIntegralExists f (volume.restrict ([[a, b]] ∩ s)) := by
  exact and_congr_right fun hs ↦
    exists_congr fun _ ↦ hasBochnerIntegral_subtype_comap_iff₀ hs

/-- First check the trace of the interval, then the target-valued integral. -/
syntax (name := intervalIntegralOnExistsTac) "interval_integral_on_exists" : tactic

macro_rules
  | `(tactic| interval_integral_on_exists) => `(tactic| first
    | assumption
    | refine And.intro ?_ ?_
      · first
        | assumption
        | exact MeasurableSet.nullMeasurableSet (by measurability)
        | fail "the part of the interval in the integrand's domain must be null-measurable"
      · bochner_integral_exists)

/-- The integral over the portion of the interval where the given function is defined. -/
noncomputable def integralSubtypeOn {s : Set ℝ} (f : s → E) (a b : ℝ)
    (h : IntervalIntegralOnExists f a b := by interval_integral_on_exists) : E :=
  (if a ≤ b then (1 : ℝ) else -1) •
    integral (volume.comap Subtype.val) (fun x : ↥([[a, b]] ∩ s) ↦ f ⟨x.val, x.2.2⟩) h.2

theorem integralSubtypeOn_eq_restrict {s : Set ℝ} (f : ℝ → E)
    (h : IntervalIntegralOnExists (fun x : s ↦ f x.val) a b) :
    integralSubtypeOn (fun x : s ↦ f x.val) a b h =
      (if a ≤ b then (1 : ℝ) else -1) • integral (volume.restrict ([[a, b]] ∩ s)) f
        (intervalIntegralOnExists_iff.mp h).2 := by
  unfold integralSubtypeOn
  congr 1
  exact ((hasBochnerIntegral_subtype_comap_iff₀ h.1).mp
    (hasBochnerIntegral_integral h.2)).integral_eq.symm

theorem _root_.MeasureTheory.HasIntervalIntegral.subtype {v : E}
    (h : HasIntervalIntegral f v volume a b) :
    HasBochnerIntegral (fun x : [[a, b]] ↦ f x.val) (if a ≤ b then v else -v)
      (volume.comap Subtype.val) := by
  unfold HasIntervalIntegral at h
  rw [uIoc, Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  exact h.comp_measurePreserving (measurePreserving_subtype_coe measurableSet_uIcc)

theorem nullMeasurableSet_uIcc_inter_of_ae {s : Set ℝ}
    (h : ∀ᵐ x ∂volume.restrict [[a, b]], x ∈ s) :
    NullMeasurableSet ([[a, b]] ∩ s) volume := by
  refine (show MeasurableSet [[a, b]] from measurableSet_uIcc).nullMeasurableSet.congr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIcc).mp h] with x hx
  exact propext (and_iff_left_of_imp hx).symm

theorem _root_.MeasureTheory.HasIntervalIntegral.subtypeOn {v : E}
    (h : HasIntervalIntegral f v volume a b) {s : Set ℝ}
    (he : ∀ᵐ x ∂volume.restrict [[a, b]], x ∈ s) :
    HasBochnerIntegral (fun x : ↥([[a, b]] ∩ s) ↦ f x.val) (if a ≤ b then v else -v)
      (volume.comap Subtype.val) := by
  have hset : [[a, b]] ∩ s =ᵐ[volume] [[a, b]] := by
    filter_upwards [(ae_restrict_iff' measurableSet_uIcc).mp he] with x hx
    exact propext (and_iff_left_of_imp hx)
  have h' : HasBochnerIntegral f (if a ≤ b then v else -v) (volume.restrict ([[a, b]] ∩ s)) := by
    rw [Measure.restrict_congr_set hset, uIcc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact h
  exact h'.comp_measurePreserving (measurePreserving_subtype_coe₀
    (nullMeasurableSet_uIcc_inter_of_ae he))

theorem integral_subtype_eq_integral (f : ℝ → E)
    (h : IntervalIntegralExists f volume a b := by interval_integral_exists) :
    integralSubtype (fun x : [[a, b]] ↦ f x.val) h.choose_spec.subtype.bochnerIntegralExists =
      ∫ x in a..b, f x := by
  rw [integralSubtype, (hasIntervalIntegral_intervalIntegral h).subtype.integral_eq]
  split_ifs <;> simp

theorem integral_subtypeOn_eq_integral {s : Set ℝ} (f : ℝ → E)
    (h : ∀ᵐ x ∂volume.restrict [[a, b]], x ∈ s)
    (hf : IntervalIntegralExists f volume a b := by interval_integral_exists) :
    integralSubtypeOn (fun x : s ↦ f x.val) a b
      ⟨nullMeasurableSet_uIcc_inter_of_ae h, (hf.choose_spec.subtypeOn h).bochnerIntegralExists⟩ =
      ∫ x in a..b, f x := by
  unfold integralSubtypeOn
  rw [((hasIntervalIntegral_intervalIntegral hf).subtypeOn h).integral_eq]
  split_ifs <;> simp

omit [NormedSpace ℝ E] in
theorem integrable_subtype_uIcc {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {f : [[a, b]] → E} (hf : Continuous f) : Integrable f (μ.comap Subtype.val) := by
  let F : ℝ → E := Function.extend Subtype.val f 0
  have hF (x : [[a, b]]) : F x.val = f x := Subtype.val_injective.extend_apply _ _ _
  have hFc : ContinuousOn F [[a, b]] := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hf using 1
    exact funext hF
  exact ((integrableOn_iff_comap_subtypeVal measurableSet_uIcc).mp
    hFc.integrableOn_uIcc).congr (Eventually.of_forall hF)

/-- The fundamental theorem of calculus for a function defined on the closed interval itself.
The integral of its coordinate derivative is oriented from `a` to `b`. -/
theorem hasBochnerIntegral_subtype_uIcc_of_hasDerivAt {f f' : [[a, b]] → E}
    (hcont : Continuous f)
    (hderiv : ∀ x : [[a, b]], x.val ∈ Ioo (min a b) (max a b) →
      HasDerivAt f (f' x) x Subtype.val)
    (hint : Integrable f' (volume.comap Subtype.val)) :
    HasBochnerIntegral f' (if a ≤ b then (f ⟨b, right_mem_uIcc⟩ - f ⟨a, left_mem_uIcc⟩)
      else -(f ⟨b, right_mem_uIcc⟩ - f ⟨a, left_mem_uIcc⟩)) (volume.comap Subtype.val) := by
  let F : ℝ → E := Function.extend Subtype.val f 0
  let G : ℝ → E := Function.extend Subtype.val f' 0
  have hF (x : [[a, b]]) : F x.val = f x := Subtype.val_injective.extend_apply _ _ _
  have hG (x : [[a, b]]) : G x.val = f' x := Subtype.val_injective.extend_apply _ _ _
  have hFc : ContinuousOn F [[a, b]] := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hcont using 1
    exact funext hF
  have hGi : IntervalIntegrable G volume a b := by
    rw [intervalIntegrable_iff']
    exact (integrableOn_iff_comap_subtypeVal measurableSet_uIcc).mpr
      (hint.congr (Eventually.of_forall fun x ↦ (hG x).symm))
  have hFd (x : ℝ) (hx : x ∈ Ioo (min a b) (max a b)) : HasDerivAt F (G x) x := by
    let t : [[a, b]] := ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
    have hh : HasFDerivAt (fun y : [[a, b]] ↦ F y.val)
        (ContinuousLinearMap.toSpanSingleton ℝ (f' t)) t Subtype.val := by
      simpa only [hF] using (hderiv t hx).hasFDerivAt
    rw [show G x = f' t from hG t]
    have hN : [[a, b]] ∈ 𝓝 t.val := Icc_mem_nhds hx.1 hx.2
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hasFDerivAt_iff_hasDerivAt.mp (hh.of_restrict (coord := id) (x := t) hN)
  have hFTC := hasIntervalIntegral_of_hasDeriv_right hFc
    (fun x hx ↦ (hFd x hx).hasDerivWithinAt) hGi
  have h := hFTC.subtype.congr (Eventually.of_forall hG)
  rwa [hF ⟨b, right_mem_uIcc⟩, hF ⟨a, left_mem_uIcc⟩] at h

theorem integral_subtype_uIcc_eq_sub_of_hasDerivAt {f f' : [[a, b]] → E}
    (hcont : Continuous f)
    (hderiv : ∀ x : [[a, b]], x.val ∈ Ioo (min a b) (max a b) →
      HasDerivAt f (f' x) x Subtype.val)
    (hint : Integrable f' (volume.comap Subtype.val)) :
    integralSubtype f'
      (hasBochnerIntegral_subtype_uIcc_of_hasDerivAt hcont hderiv hint).bochnerIntegralExists =
        (f ⟨b, right_mem_uIcc⟩ - f ⟨a, left_mem_uIcc⟩) := by
  rw [integralSubtype,
    (hasBochnerIntegral_subtype_uIcc_of_hasDerivAt hcont hderiv hint).integral_eq]
  split_ifs <;> simp

lemma integral_unitInterval_deriv_eq_sub [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {D : Type*} [TopologicalSpace D] {f : D → E} {coord : D → 𝕜}
    {f' : Set.Icc (0 : ℝ) 1 → E} {γ : Set.Icc (0 : ℝ) 1 → D} {z₀ z₁ : 𝕜}
    (hcont : Continuous f')
    (hderiv : ∀ t, HasDerivAt f (f' t) (γ t) coord)
    (hpath : Continuous γ := by fun_prop)
    (hcoord : ∀ t, coord (γ t) = z₀ + (t : ℝ) • z₁ := by intros; rfl) :
    ∀ h : BochnerIntegralExists f' (volume.comap Subtype.val),
    z₁ • integral (volume.comap Subtype.val) f' h =
      f (γ 1) - f (γ 0) := by
  intro hi
  classical
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ z₀ + t • z₁) z₁ t := by
    simp [hasDerivAt_iff_isLittleO, sub_smul]
  have hcurve (t : Set.Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ γ) (z₁ • f' t) t Subtype.val := by
    have hinner : HasFDerivAt (coord ∘ γ) (ContinuousLinearMap.toSpanSingleton ℝ z₁)
        t Subtype.val := by
      have heq : coord ∘ γ = fun s : Set.Icc (0 : ℝ) 1 ↦ z₀ + (s : ℝ) • z₁ :=
        funext hcoord
      rw [heq]
      exact (hline t).hasFDerivAt.comp_tendsto Subtype.val
        (continuous_subtype_val.continuousAt.tendsto.prodMap (tendsto_pure_pure _ _))
    have h := HasFDerivAtFilter.comp ((hderiv t).hasFDerivAt.restrictScalars ℝ) hinner
      (hpath.continuousAt.tendsto.prodMap (tendsto_pure_pure _ _))
    simpa using hasFDerivAt_iff_hasDerivAt.mp h
  let g : ℝ → E := Function.extend Subtype.val f' 0
  have hg (t : Set.Icc (0 : ℝ) 1) : g t = f' t :=
    Subtype.val_injective.extend_apply _ _ _
  have hgcont : ContinuousOn g (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert! hcont using 1
    exact funext hg
  let F : ℝ → E := Function.extend Subtype.val (f ∘ γ) 0
  have hF (t : Set.Icc (0 : ℝ) 1) : F t = f (γ t) :=
    Subtype.val_injective.extend_apply _ _ _
  have hFcont : ContinuousOn F (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (f ∘ γ) := continuous_iff_continuousAt.mpr fun t ↦
      (hcurve t).hasFDerivAt.continuousAt continuous_subtype_val.continuousAt
    convert! hc using 1
    exact funext hF
  have hint : IntervalIntegrable (z₁ • g) MeasureTheory.volume 0 1 :=
    (ContinuousOn.const_smul hgcont z₁).intervalIntegrable_of_Icc zero_le_one
  have hderiv' (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt F (z₁ • g t) t := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hrestriction : HasFDerivAt (fun s : Set.Icc (0 : ℝ) 1 ↦ F s)
        (ContinuousLinearMap.toSpanSingleton ℝ (z₁ • f' ⟨t, ht'⟩))
        ⟨t, ht'⟩ Subtype.val := by
      rw [show (fun s : Set.Icc (0 : ℝ) 1 ↦ F s) = f ∘ γ from funext hF]
      exact (hcurve ⟨t, ht'⟩).hasFDerivAt
    rw [hg ⟨t, ht'⟩]
    have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hF' : HasFDerivAt F (ContinuousLinearMap.toSpanSingleton ℝ (z₁ • f' ⟨t, ht'⟩)) t :=
      HasFDerivAt.of_restrict (f := F) (x := ⟨t, ht'⟩) hrestriction hmem
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hF'.hasDerivAt
  have hg' : HasIntervalIntegral g (integral (volume.comap Subtype.val) f' hi) volume 0 1 := by
    rw [hasIntervalIntegral_iff_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← map_comap_subtype_coe measurableSet_Icc]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).hasBochnerIntegral_map_iff.mpr
    exact (hasBochnerIntegral_integral hi).congr (Eventually.of_forall fun t ↦ (hg t).symm)
  have h₁ : F 1 = f (γ 1) := hF (1 : Set.Icc (0 : ℝ) 1)
  have h₀ : F 0 = f (γ 0) := hF (0 : Set.Icc (0 : ℝ) 1)
  rw [← h₁, ← h₀]
  exact (hg'.smul z₁).unique
    (hasIntervalIntegral_of_hasDerivAt_of_le zero_le_one hFcont hderiv' hint)

theorem integrableOn_deriv_right_of_nonneg (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x)
    (g'pos : ∀ x ∈ Ioo a b, 0 ≤ g' x) : IntegrableOn g' (Ioc a b) := by
  by_cases hab : a < b; swap
  · simp [Ioc_eq_empty hab]
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have meas_g' : AEMeasurable g' (volume.restrict (Ioo a b)) := by
    apply (aemeasurable_derivWithin_Ioi g _).congr
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_
    exact (hderiv x hx).derivWithin (uniqueDiffWithinAt_Ioi _)
  suffices H : (∫⁻ x in Ioo a b, ‖g' x‖₊) ≤ ENNReal.ofReal (g b - g a) from
    ⟨meas_g'.aestronglyMeasurable, H.trans_lt ENNReal.ofReal_lt_top⟩
  by_contra! H
  obtain ⟨f, fle, fint, hf⟩ :
    ∃ f : SimpleFunc ℝ ℝ≥0,
      (∀ x, f x ≤ ‖g' x‖₊) ∧
        (∫⁻ x : ℝ in Ioo a b, f x) < ∞ ∧ ENNReal.ofReal (g b - g a) < ∫⁻ x : ℝ in Ioo a b, f x :=
    exists_lt_lintegral_simpleFunc_of_lt_lintegral H
  let F : ℝ → ℝ := (↑) ∘ f
  have intF : IntegrableOn F (Ioo a b) := by
    refine ⟨f.measurable.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa only [F, hasFiniteIntegral_iff_enorm, comp_apply, NNReal.enorm_eq] using fint
  have hF := hasBochnerIntegral_integral (Integrable.bochnerIntegralExists intF)
  have A : (∫⁻ x : ℝ in Ioo a b, f x) =
      ENNReal.ofReal (integral _ _ (Integrable.bochnerIntegralExists intF)) := by
    have he := ofReal_integral_norm_eq_lintegral_enorm
      (show Integrable F (volume.restrict (Ioo a b)) from intF)
    simpa [F, Function.comp_def] using he.symm
  rw [A] at hf
  have B : integral _ _ (Integrable.bochnerIntegralExists intF) ≤ g b - g a := by
    have hF' : IntegrableOn F (Icc a b) volume := by
      rwa [integrableOn_Icc_iff_integrableOn_Ioo]
    have hV : HasIntervalIntegral F (integral _ _ (Integrable.bochnerIntegralExists intF))
        volume a b := by
      rw [hasIntervalIntegral_iff_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact hF
    rw [← hV.intervalIntegral_eq]
    refine integral_le_sub_of_hasDeriv_right_of_le hab.le hcont hderiv hF' fun x hx ↦ ?_
    convert! NNReal.coe_le_coe.2 (fle x)
    simp only [Real.norm_of_nonneg (g'pos x hx), coe_nnnorm]
  exact lt_irrefl _ (hf.trans_le (ENNReal.ofReal_le_ofReal B))

/-- When the derivative of a function is nonnegative, then it is automatically integrable,
Ioc version. -/
theorem integrableOn_deriv_of_nonneg (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (g'pos : ∀ x ∈ Ioo a b, 0 ≤ g' x) :
    IntegrableOn g' (Ioc a b) :=
  integrableOn_deriv_right_of_nonneg hcont (fun x hx => (hderiv x hx).hasDerivWithinAt) g'pos

/-- When the derivative of a function is nonnegative, then it is automatically integrable,
interval version. -/
theorem intervalIntegrable_deriv_of_nonneg (hcont : ContinuousOn g (uIcc a b))
    (hderiv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ g' x) : IntervalIntegrable g' volume a b := by
  rcases le_total a b with hab | hab
  · simp only [uIcc_of_le, min_eq_left, max_eq_right, IntervalIntegrable, hab,
      Ioc_eq_empty_of_le, integrableOn_empty, and_true] at hcont hderiv hpos ⊢
    exact integrableOn_deriv_of_nonneg hcont hderiv hpos
  · simp only [uIcc_of_ge, min_eq_right, max_eq_left, hab, IntervalIntegrable, Ioc_eq_empty_of_le,
      integrableOn_empty, true_and] at hcont hderiv hpos ⊢
    exact integrableOn_deriv_of_nonneg hcont hderiv hpos

end FTC2

end intervalIntegral
