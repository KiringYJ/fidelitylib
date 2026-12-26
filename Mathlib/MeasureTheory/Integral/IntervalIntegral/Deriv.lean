/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Patrick Massot, Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Primitive
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Differentiation of an interval primitive

The function whose derivative is taken only has to represent the integral eventually
in the relevant filters. This allows endpoint differentiation to be applied in incomplete
targets and on local domains.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function Asymptotics

open scoped Topology ENNReal Interval NNReal

variable {ι 𝕜 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace intervalIntegral

section FTC1

/-!
### Fundamental theorem of calculus, part 1, for any measure

In this section we prove a few lemmas that can be seen as versions of FTC-1 for interval integrals
w.r.t. any measure. Many theorems are formulated for one or two pairs of filters related by
`intervalIntegral.FTCFilter a l l'`. This typeclass has exactly four “real” instances:
`(a, pure a, ⊥)`, `(a, 𝓝[≥] a, 𝓝[>] a)`, `(a, 𝓝[≤] a, 𝓝[≤] a)`, `(a, 𝓝 a, 𝓝 a)`, and two instances
that are equal to the first and last “real” instances: `(a, 𝓝[{a}] a, ⊥)` and
`(a, 𝓝[univ] a, 𝓝[univ] a)`.  We use this approach to avoid repeating arguments in many very similar
cases.  Lean can automatically find both `a` and `l'` based on `l`.

The most general theorem `measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae` can be
seen as a generalization of lemma `integral_hasStrictFDerivAt` below which states strict
differentiability of `∫ x in u..v, f x` in `(u, v)` at `(a, b)` for a measurable function `f` that
is integrable on `a..b` and is continuous at `a` and `b`. The lemma is generalized in three
directions: first, `measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae` deals with any
locally finite measure `μ`; second, it works for one-sided limits/derivatives; third, it assumes
only that `f` has finite limits almost surely at `a` and `b`.

Namely, let `f` be a measurable function integrable on `a..b`. Let `(la, la')` be a pair of
`intervalIntegral.FTCFilter`s around `a`; let `(lb, lb')` be a pair of `intervalIntegral.FTCFilter`s
around `b`. Suppose that `f` has finite limits `ca` and `cb` at `la' ⊓ ae μ` and `lb' ⊓ ae μ`,
respectively.  Then
`∫ x in va..vb, f x ∂μ - ∫ x in ua..ub, f x ∂μ = ∫ x in ub..vb, cb ∂μ - ∫ x in ua..va, ca ∂μ +
  o(‖∫ x in ua..va, (1:ℝ) ∂μ‖ + ‖∫ x in ub..vb, (1:ℝ) ∂μ‖)`
as `ua` and `va` tend to `la` while `ub` and `vb` tend to `lb`.

This theorem is formulated with integral of constants instead of measures in the right-hand sides
for two reasons: first, this way we avoid `min`/`max` in the statements; second, often it is
possible to write better `simp` lemmas for these integrals, see `integral_const` and
`integral_const_of_cdf`.

In the next subsection we apply this theorem to prove various theorems about differentiability
of the integral w.r.t. Lebesgue measure. -/

/-- An auxiliary typeclass for the Fundamental theorem of calculus, part 1. It is used to formulate
theorems that work simultaneously for left and right one-sided derivatives of `∫ x in u..v, f x`. -/
class FTCFilter (a : outParam ℝ) (outer : Filter ℝ) (inner : outParam <| Filter ℝ) : Prop
    extends TendstoIxxClass Ioc outer inner where
  pure_le : pure a ≤ outer
  le_nhds : inner ≤ 𝓝 a
  [meas_gen : IsMeasurablyGenerated inner]

namespace FTCFilter


instance pure (a : ℝ) : FTCFilter a (pure a) ⊥ where
  pure_le := le_rfl
  le_nhds := bot_le

instance nhdsWithinSingleton (a : ℝ) : FTCFilter a (𝓝[{a}] a) ⊥ := by
  rw [nhdsWithin, principal_singleton, inf_eq_right.2 (pure_le_nhds a)]; infer_instance

theorem finiteAt_inner {a : ℝ} (l : Filter ℝ) {l'} [h : FTCFilter a l l'] {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] : μ.FiniteAtFilter l' :=
  (μ.finiteAt_nhds a).filter_mono h.le_nhds

instance nhds (a : ℝ) : FTCFilter a (𝓝 a) (𝓝 a) where
  pure_le := pure_le_nhds a
  le_nhds := le_rfl

instance nhdsUniv (a : ℝ) : FTCFilter a (𝓝[univ] a) (𝓝 a) := by rw [nhdsWithin_univ]; infer_instance

instance nhdsLeft (a : ℝ) : FTCFilter a (𝓝[≤] a) (𝓝[≤] a) where
  pure_le := pure_le_nhdsWithin self_mem_Iic
  le_nhds := inf_le_left

instance nhdsRight (a : ℝ) : FTCFilter a (𝓝[≥] a) (𝓝[>] a) where
  pure_le := pure_le_nhdsWithin self_mem_Ici
  le_nhds := inf_le_left

instance nhdsIcc {x a b : ℝ} [h : Fact (x ∈ Icc a b)] :
    FTCFilter x (𝓝[Icc a b] x) (𝓝[Icc a b] x) where
  pure_le := pure_le_nhdsWithin h.out
  le_nhds := inf_le_left

instance nhdsUIcc {x a b : ℝ} [h : Fact (x ∈ [[a, b]])] :
    FTCFilter x (𝓝[[[a, b]]] x) (𝓝[[[a, b]]] x) :=
  .nhdsIcc (h := h)

end FTCFilter

section

variable {f : ℝ → E} {a b : ℝ} {c ca cb : E} {l l' la la' lb lb' : Filter ℝ} {lt : Filter ι}
  {μ : Measure ℝ} {u v ua va ub vb : ι → ℝ}

/-- A local estimate for specified integral values and signed masses.
Both identities need hold only eventually along the filter. -/
theorem measure_integral_sub_linear_isLittleO_of_tendsto_ae'
    [TendstoIxxClass Ioc l l'] (hf : Tendsto f (l' ⊓ ae μ) (𝓝 c))
    (hu : Tendsto u lt l) (hv : Tendsto v lt l) {F : ι → E} {M : ι → ℝ}
    (hF : ∀ᶠ t in lt, HasIntervalIntegral f (F t) μ (u t) (v t))
    (hM : ∀ᶠ t in lt, HasIntervalIntegral (fun _ ↦ (1 : ℝ)) (M t) μ (u t) (v t)) :
    (fun t ↦ F t - M t • c) =o[lt] M := by
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  have hs : ∀ᶠ s in l'.smallSets, ∀ᵐ x ∂μ, x ∈ s → ‖f x - c‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      (eventually_smallSets_eventually.mpr (hf.eventually (Metric.closedBall_mem_nhds _ hε)))
  filter_upwards [hF, hM, (hu.Ioc hv).eventually hs, (hv.Ioc hu).eventually hs]
    with t ht hm hu' hv'
  have hc : HasIntervalIntegral (fun _ ↦ c) (M t • c) μ (u t) (v t) := by
    simpa [Function.comp_def] using hm.continuousLinearMap
      (ContinuousLinearMap.toSpanSingleton ℝ c)
  have he : HasIntervalIntegral (fun _ ↦ ε) (ε * M t) μ (u t) (v t) := by
    simpa only [smul_eq_mul, mul_one] using hm.smul ε
  have hd := ht.sub hc
  have hbound := norm_integral_le_abs_of_norm_le
    (f := f - fun _ ↦ c) (g := fun _ ↦ ε)
    ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_iff.mpr ⟨hu', hv'⟩))
    he.intervalIntegrable hd.intervalIntegralExists
  rw [hd.intervalIntegral_eq, he.intervalIntegral_eq, abs_mul, abs_of_pos hε] at hbound
  exact hbound

theorem measure_integral_sub_linear_isLittleO_of_tendsto_ae_of_le'
    [TendstoIxxClass Ioc l l'] (hf : Tendsto f (l' ⊓ ae μ) (𝓝 c))
    (hu : Tendsto u lt l) (hv : Tendsto v lt l) (huv : u ≤ᶠ[lt] v)
    {F : ι → E} {M : ι → ℝ} (hF : ∀ᶠ t in lt, HasIntervalIntegral f (F t) μ (u t) (v t))
    (hM : ∀ᶠ t in lt, HasBochnerIntegral (fun _ ↦ (1 : ℝ)) (M t)
      (μ.restrict (Ioc (u t) (v t)))) :
    (fun t ↦ F t - M t • c) =o[lt] M :=
  measure_integral_sub_linear_isLittleO_of_tendsto_ae' hf hu hv hF <|
    (huv.and hM).mono fun _ h ↦ (hasIntervalIntegral_iff_of_le h.1).mpr h.2

theorem measure_integral_sub_linear_isLittleO_of_tendsto_ae_of_ge'
    [TendstoIxxClass Ioc l l'] (hf : Tendsto f (l' ⊓ ae μ) (𝓝 c))
    (hu : Tendsto u lt l) (hv : Tendsto v lt l) (huv : v ≤ᶠ[lt] u)
    {F : ι → E} {M : ι → ℝ} (hF : ∀ᶠ t in lt, HasIntervalIntegral f (F t) μ (u t) (v t))
    (hM : ∀ᶠ t in lt, HasBochnerIntegral (fun _ ↦ (1 : ℝ)) (M t)
      (μ.restrict (Ioc (v t) (u t)))) :
    (fun t ↦ F t + M t • c) =o[lt] M := by
  simpa only [Pi.neg_apply, neg_sub, sub_neg_eq_add, add_comm] using
    (measure_integral_sub_linear_isLittleO_of_tendsto_ae_of_le' hf hv hu huv
      (F := -F) (hF.mono fun _ h ↦ h.symm) hM).neg_left

section IsLocallyFiniteMeasure

variable [IsLocallyFiniteMeasure μ]

theorem measure_integral_sub_linear_isLittleO_of_tendsto_ae [FTCFilter a l l']
    (hf : Tendsto f (l' ⊓ ae μ) (𝓝 c)) (hu : Tendsto u lt l) (hv : Tendsto v lt l)
    {F : ι → E} (hF : ∀ᶠ t in lt, HasIntervalIntegral f (F t) μ (u t) (v t)) :
    (fun t ↦ F t - ∫ _ in u t..v t, c ∂μ) =o[lt] fun t ↦ ∫ _ in u t..v t, (1 : ℝ) ∂μ := by
  have hm : ∀ᶠ t in lt, HasIntervalIntegral (fun _ ↦ (1 : ℝ))
      (∫ _ in u t..v t, (1 : ℝ) ∂μ) μ (u t) (v t) :=
    Eventually.of_forall fun _ ↦ hasIntervalIntegral_intervalIntegral _
  simpa only [integral_const' _ measure_Ioc_lt_top.ne, smul_eq_mul, mul_one] using
    measure_integral_sub_linear_isLittleO_of_tendsto_ae' hf hu hv hF hm

theorem measure_integral_sub_linear_isLittleO_of_tendsto_ae_of_le [FTCFilter a l l']
    (hf : Tendsto f (l' ⊓ ae μ) (𝓝 c)) (hu : Tendsto u lt l) (hv : Tendsto v lt l)
    (huv : u ≤ᶠ[lt] v) {F : ι → E}
    (hF : ∀ᶠ t in lt, HasIntervalIntegral f (F t) μ (u t) (v t)) :
    (fun t ↦ F t - μ.real (Ioc (u t) (v t)) • c) =o[lt] fun t ↦ μ.real (Ioc (u t) (v t)) := by
  refine measure_integral_sub_linear_isLittleO_of_tendsto_ae_of_le' hf hu hv huv hF ?_
  filter_upwards with t
  have : IsFiniteMeasure (μ.restrict (Ioc (u t) (v t))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  simpa only [measureReal_restrict_apply_univ, smul_eq_mul, mul_one] using
    (hasBochnerIntegral_const (μ := μ.restrict (Ioc (u t) (v t))) (1 : ℝ))

theorem measure_integral_sub_linear_isLittleO_of_tendsto_ae_of_ge [FTCFilter a l l']
    (hf : Tendsto f (l' ⊓ ae μ) (𝓝 c)) (hu : Tendsto u lt l) (hv : Tendsto v lt l)
    (huv : v ≤ᶠ[lt] u) {F : ι → E}
    (hF : ∀ᶠ t in lt, HasIntervalIntegral f (F t) μ (u t) (v t)) :
    (fun t ↦ F t + μ.real (Ioc (v t) (u t)) • c) =o[lt] fun t ↦ μ.real (Ioc (v t) (u t)) := by
  simpa only [Pi.neg_apply, neg_sub, sub_neg_eq_add, add_comm] using
    (measure_integral_sub_linear_isLittleO_of_tendsto_ae_of_le hf hv hu huv
      (F := -F) (hF.mono fun _ h ↦ h.symm)).neg_left

theorem measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae
    [FTCFilter a la la'] [FTCFilter b lb lb']
    (ha : Tendsto f (la' ⊓ ae μ) (𝓝 ca)) (hb : Tendsto f (lb' ⊓ ae μ) (𝓝 cb))
    (hua : Tendsto ua lt la) (hva : Tendsto va lt la)
    (hub : Tendsto ub lt lb) (hvb : Tendsto vb lt lb) {P : ℝ × ℝ → E}
    (hP : ∀ᶠ p in la ×ˢ lb, HasIntervalIntegral f (P p) μ p.1 p.2) :
    (fun t ↦ (P (va t, vb t) - P (ua t, ub t)) -
      ((∫ _ in ub t..vb t, cb ∂μ) - ∫ _ in ua t..va t, ca ∂μ)) =o[lt]
        fun t ↦ ‖∫ _ in ua t..va t, (1 : ℝ) ∂μ‖ + ‖∫ _ in ub t..vb t, (1 : ℝ) ∂μ‖ := by
  have h₁ := (hua.prodMk hub).eventually hP
  have h₂ := (hva.prodMk hub).eventually hP
  have h₃ := (hva.prodMk hvb).eventually hP
  have ha' := measure_integral_sub_linear_isLittleO_of_tendsto_ae ha hua hva
    (F := fun t ↦ P (ua t, ub t) - P (va t, ub t))
    ((h₁.and h₂).mono fun _ h ↦ h.1.left_of_trans h.2)
  have hb' := measure_integral_sub_linear_isLittleO_of_tendsto_ae hb hub hvb
    (F := fun t ↦ P (va t, vb t) - P (va t, ub t))
    ((h₃.and h₂).mono fun _ h ↦ h.1.right_of_trans h.2)
  exact (ha'.neg_left.add_add hb').congr_left fun _ ↦ by abel

theorem measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_right
    [FTCFilter b lb lb']
    (hf : Tendsto f (lb' ⊓ ae μ) (𝓝 c)) (hu : Tendsto u lt lb) (hv : Tendsto v lt lb)
    {P : ℝ → E} (hP : ∀ᶠ x in lb, HasIntervalIntegral f (P x) μ a x) :
    (fun t ↦ (P (v t) - P (u t)) - ∫ _ in u t..v t, c ∂μ) =o[lt]
      fun t ↦ ∫ _ in u t..v t, (1 : ℝ) ∂μ :=
  measure_integral_sub_linear_isLittleO_of_tendsto_ae hf hu hv
    (((hv.eventually hP).and (hu.eventually hP)).mono fun _ h ↦ h.1.right_of_trans h.2)

theorem measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_left
    [FTCFilter a la la']
    (hf : Tendsto f (la' ⊓ ae μ) (𝓝 c)) (hu : Tendsto u lt la) (hv : Tendsto v lt la)
    {P : ℝ → E} (hP : ∀ᶠ x in la, HasIntervalIntegral f (P x) μ x b) :
    (fun t ↦ (P (v t) - P (u t)) + ∫ _ in u t..v t, c ∂μ) =o[lt]
      fun t ↦ ∫ _ in u t..v t, (1 : ℝ) ∂μ := by
  have h := measure_integral_sub_linear_isLittleO_of_tendsto_ae hf hu hv
    (F := fun t ↦ P (u t) - P (v t))
    (((hu.eventually hP).and (hv.eventually hP)).mono fun _ h ↦ h.1.left_of_trans h.2)
  exact h.neg_left.congr_left fun _ ↦ by abel

end IsLocallyFiniteMeasure

end

variable {f : ℝ → E} {c ca cb : E} {l l' la la' lb lb' : Filter ℝ} {lt : Filter ι} {a b : ℝ}
  {u v ua ub va vb : ι → ℝ}

theorem integral_sub_linear_isLittleO_of_tendsto_ae [FTCFilter a l l']
    (hf : Tendsto f (l' ⊓ ae volume) (𝓝 c)) (hu : Tendsto u lt l) (hv : Tendsto v lt l)
    {F : ι → E} (hF : ∀ᶠ t in lt, HasIntervalIntegral f (F t) volume (u t) (v t)) :
    (fun t ↦ F t - (v t - u t) • c) =o[lt] (v - u) := by
  simpa only [integral_const, smul_eq_mul, mul_one] using!
    measure_integral_sub_linear_isLittleO_of_tendsto_ae hf hu hv hF

theorem integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae
    [FTCFilter a la la'] [FTCFilter b lb lb']
    (ha : Tendsto f (la' ⊓ ae volume) (𝓝 ca)) (hb : Tendsto f (lb' ⊓ ae volume) (𝓝 cb))
    (hua : Tendsto ua lt la) (hva : Tendsto va lt la)
    (hub : Tendsto ub lt lb) (hvb : Tendsto vb lt lb) {P : ℝ × ℝ → E}
    (hP : ∀ᶠ p in la ×ˢ lb, HasIntervalIntegral f (P p) volume p.1 p.2) :
    (fun t ↦ (P (va t, vb t) - P (ua t, ub t)) -
      ((vb t - ub t) • cb - (va t - ua t) • ca)) =o[lt]
        fun t ↦ ‖va t - ua t‖ + ‖vb t - ub t‖ := by
  simpa only [integral_const, smul_eq_mul, mul_one] using!
    measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae ha hb hua hva hub hvb hP

theorem integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_right
    [FTCFilter b lb lb']
    (hf : Tendsto f (lb' ⊓ ae volume) (𝓝 c)) (hu : Tendsto u lt lb) (hv : Tendsto v lt lb)
    {P : ℝ → E} (hP : ∀ᶠ x in lb, HasIntervalIntegral f (P x) volume a x) :
    (fun t ↦ P (v t) - P (u t) - (v t - u t) • c) =o[lt] (v - u) := by
  simpa only [integral_const, smul_eq_mul, mul_one] using!
    measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_right hf hu hv hP

theorem integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_left
    [FTCFilter a la la']
    (hf : Tendsto f (la' ⊓ ae volume) (𝓝 c)) (hu : Tendsto u lt la) (hv : Tendsto v lt la)
    {P : ℝ → E} (hP : ∀ᶠ x in la, HasIntervalIntegral f (P x) volume x b) :
    (fun t ↦ P (v t) - P (u t) + (v t - u t) • c) =o[lt] (v - u) := by
  simpa only [integral_const, smul_eq_mul, mul_one] using!
    measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_left hf hu hv hP

open ContinuousLinearMap (fst snd smulRight sub_apply smulRight_apply coe_fst' coe_snd' map_sub)

variable {P : ℝ → E} {Q : ℝ × ℝ → E}

/-- Differentiability of a local representative of the two-endpoint integral. -/
theorem integral_hasStrictFDerivAt_of_tendsto_ae
    (hQ : ∀ᶠ p in 𝓝 (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : Tendsto f (𝓝 a ⊓ ae volume) (𝓝 ca)) (hb : Tendsto f (𝓝 b ⊓ ae volume) (𝓝 cb)) :
    HasStrictFDerivAt Q
      ((snd ℝ ℝ ℝ).smulRight cb - (fst ℝ ℝ ℝ).smulRight ca) (a, b) := by
  rw [nhds_prod_eq] at hQ
  have h := integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae ha hb
    (continuous_snd.fst.tendsto ((a, b), (a, b)))
    (continuous_fst.fst.tendsto ((a, b), (a, b)))
    (continuous_snd.snd.tendsto ((a, b), (a, b)))
    (continuous_fst.snd.tendsto ((a, b), (a, b))) hQ
  refine .of_isLittleO <| (h.congr_left ?_).trans_isBigO ?_
  · simp [sub_smul]
  · exact isBigO_fst_prod.norm_left.add isBigO_snd_prod.norm_left

theorem integral_hasStrictFDerivAt
    (hQ : ∀ᶠ p in 𝓝 (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : ContinuousAt f a) (hb : ContinuousAt f b) :
    HasStrictFDerivAt Q
      ((snd ℝ ℝ ℝ).smulRight (f b) - (fst ℝ ℝ ℝ).smulRight (f a)) (a, b) :=
  integral_hasStrictFDerivAt_of_tendsto_ae hQ (ha.mono_left inf_le_left)
    (hb.mono_left inf_le_left)

/-- Prove unique differentiability at the endpoint of a closed ray or on the real line. -/
macro "uniqueDiffWithinAt_Ici_Iic_univ" : tactic =>
  `(tactic| (first | exact uniqueDiffOn_Ici _ _ self_mem_Ici |
    exact uniqueDiffOn_Iic _ _ self_mem_Iic | exact uniqueDiffWithinAt_univ (𝕜 := ℝ) (E := ℝ)))

theorem integral_hasFDerivAt_of_tendsto_ae
    (hQ : ∀ᶠ p in 𝓝 (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : Tendsto f (𝓝 a ⊓ ae volume) (𝓝 ca)) (hb : Tendsto f (𝓝 b ⊓ ae volume) (𝓝 cb)) :
    HasFDerivAt Q ((snd ℝ ℝ ℝ).smulRight cb - (fst ℝ ℝ ℝ).smulRight ca) (a, b) :=
  (integral_hasStrictFDerivAt_of_tendsto_ae hQ ha hb).hasFDerivAt

theorem fderiv_integral_of_tendsto_ae
    (hQ : ∀ᶠ p in 𝓝 (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : Tendsto f (𝓝 a ⊓ ae volume) (𝓝 ca)) (hb : Tendsto f (𝓝 b ⊓ ae volume) (𝓝 cb)) :
    fderiv ℝ Q (a, b) = (snd ℝ ℝ ℝ).smulRight cb - (fst ℝ ℝ ℝ).smulRight ca :=
  (integral_hasFDerivAt_of_tendsto_ae hQ ha hb).fderiv

theorem integral_hasFDerivAt
    (hQ : ∀ᶠ p in 𝓝 (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : ContinuousAt f a) (hb : ContinuousAt f b) :
    HasFDerivAt Q ((snd ℝ ℝ ℝ).smulRight (f b) - (fst ℝ ℝ ℝ).smulRight (f a)) (a, b) :=
  (integral_hasStrictFDerivAt hQ ha hb).hasFDerivAt

theorem fderiv_integral
    (hQ : ∀ᶠ p in 𝓝 (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : ContinuousAt f a) (hb : ContinuousAt f b) :
    fderiv ℝ Q (a, b) = (snd ℝ ℝ ℝ).smulRight (f b) - (fst ℝ ℝ ℝ).smulRight (f a) :=
  (integral_hasFDerivAt hQ ha hb).fderiv

theorem integral_hasFDerivWithinAt_of_tendsto_ae {s t : Set ℝ}
    [FTCFilter a (𝓝[s] a) la] [FTCFilter b (𝓝[t] b) lb]
    (hQ : ∀ᶠ p in 𝓝[s ×ˢ t] (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : Tendsto f (la ⊓ ae volume) (𝓝 ca)) (hb : Tendsto f (lb ⊓ ae volume) (𝓝 cb)) :
    HasFDerivWithinAt Q ((snd ℝ ℝ ℝ).smulRight cb - (fst ℝ ℝ ℝ).smulRight ca) (s ×ˢ t) (a, b) := by
  rw [nhdsWithin_prod_eq] at hQ
  have h := integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae ha hb
    (tendsto_const_pure.mono_right FTCFilter.pure_le : Tendsto _ _ (𝓝[s] a)) tendsto_fst
    (tendsto_const_pure.mono_right FTCFilter.pure_le : Tendsto _ _ (𝓝[t] b)) tendsto_snd hQ
  rw [← nhdsWithin_prod_eq] at h
  refine .of_isLittleO <| (h.congr_left ?_).trans_isBigO ?_
  · simp [sub_smul]
  · exact isBigO_fst_prod.norm_left.add isBigO_snd_prod.norm_left

theorem fderivWithin_integral_of_tendsto_ae {s t : Set ℝ}
    [FTCFilter a (𝓝[s] a) la] [FTCFilter b (𝓝[t] b) lb]
    (hQ : ∀ᶠ p in 𝓝[s ×ˢ t] (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : Tendsto f (la ⊓ ae volume) (𝓝 ca)) (hb : Tendsto f (lb ⊓ ae volume) (𝓝 cb))
    (hs : UniqueDiffWithinAt ℝ s a := by uniqueDiffWithinAt_Ici_Iic_univ)
    (ht : UniqueDiffWithinAt ℝ t b := by uniqueDiffWithinAt_Ici_Iic_univ) :
    fderivWithin ℝ Q (s ×ˢ t) (a, b) = (snd ℝ ℝ ℝ).smulRight cb - (fst ℝ ℝ ℝ).smulRight ca :=
  (integral_hasFDerivWithinAt_of_tendsto_ae hQ ha hb).fderivWithin (hs.prod ht)

theorem integral_hasFDerivWithinAt {s t : Set ℝ}
    [FTCFilter a (𝓝[s] a) la] [FTCFilter b (𝓝[t] b) lb]
    (hQ : ∀ᶠ p in 𝓝[s ×ˢ t] (a, b), HasIntervalIntegral f (Q p) volume p.1 p.2)
    (ha : Tendsto f la (𝓝 (f a))) (hb : Tendsto f lb (𝓝 (f b))) :
    HasFDerivWithinAt Q
      ((snd ℝ ℝ ℝ).smulRight (f b) - (fst ℝ ℝ ℝ).smulRight (f a)) (s ×ˢ t) (a, b) :=
  integral_hasFDerivWithinAt_of_tendsto_ae hQ (ha.mono_left inf_le_left)
    (hb.mono_left inf_le_left)

theorem integral_hasStrictDerivAt_of_tendsto_ae_right
    (hP : ∀ᶠ x in 𝓝 b, HasIntervalIntegral f (P x) volume a x)
    (h : Tendsto f (𝓝 b ⊓ ae volume) (𝓝 c)) :
    HasStrictDerivAt P c b :=
  .of_isLittleO <| integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_right h
    (continuous_snd.tendsto (b, b)) (continuous_fst.tendsto (b, b)) hP

theorem integral_hasStrictDerivAt_right
    (hP : ∀ᶠ x in 𝓝 b, HasIntervalIntegral f (P x) volume a x)
    (h : ContinuousAt f b) :
    HasStrictDerivAt P (f b) b :=
  integral_hasStrictDerivAt_of_tendsto_ae_right hP (h.mono_left inf_le_left)

theorem integral_hasDerivAt_of_tendsto_ae_right
    (hP : ∀ᶠ x in 𝓝 b, HasIntervalIntegral f (P x) volume a x)
    (h : Tendsto f (𝓝 b ⊓ ae volume) (𝓝 c)) :
    HasDerivAt P c b :=
  (integral_hasStrictDerivAt_of_tendsto_ae_right hP h).hasDerivAt

theorem integral_hasDerivAt_right
    (hP : ∀ᶠ x in 𝓝 b, HasIntervalIntegral f (P x) volume a x)
    (h : ContinuousAt f b) :
    HasDerivAt P (f b) b :=
  integral_hasDerivAt_of_tendsto_ae_right hP (h.mono_left inf_le_left)

theorem deriv_integral_of_tendsto_ae_right
    (hP : ∀ᶠ x in 𝓝 b, HasIntervalIntegral f (P x) volume a x)
    (h : Tendsto f (𝓝 b ⊓ ae volume) (𝓝 c)) :
    deriv P b = c :=
  (integral_hasDerivAt_of_tendsto_ae_right hP h).deriv

theorem deriv_integral_right
    (hP : ∀ᶠ x in 𝓝 b, HasIntervalIntegral f (P x) volume a x)
    (h : ContinuousAt f b) :
    deriv P b = (f b) :=
  (integral_hasDerivAt_right hP h).deriv

theorem integral_hasDerivWithinAt_of_tendsto_ae_right
    {s t : Set ℝ} [FTCFilter b (𝓝[s] b) (𝓝[t] b)]
    (hP : ∀ᶠ x in 𝓝[s] b, HasIntervalIntegral f (P x) volume a x)
    (h : Tendsto f (𝓝[t] b ⊓ ae volume) (𝓝 c)) :
    HasDerivWithinAt P c s b :=
  .of_isLittleO <| integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_right h
      (tendsto_const_pure.mono_right FTCFilter.pure_le) tendsto_id hP

theorem integral_hasDerivWithinAt_right
    {s t : Set ℝ} [FTCFilter b (𝓝[s] b) (𝓝[t] b)]
    (hP : ∀ᶠ x in 𝓝[s] b, HasIntervalIntegral f (P x) volume a x)
    (h : ContinuousWithinAt f t b) :
    HasDerivWithinAt P (f b) s b :=
  integral_hasDerivWithinAt_of_tendsto_ae_right hP (h.mono_left inf_le_left)

theorem derivWithin_integral_of_tendsto_ae_right
    {s t : Set ℝ} [FTCFilter b (𝓝[s] b) (𝓝[t] b)]
    (hP : ∀ᶠ x in 𝓝[s] b, HasIntervalIntegral f (P x) volume a x)
    (h : Tendsto f (𝓝[t] b ⊓ ae volume) (𝓝 c))
    (hs : UniqueDiffWithinAt ℝ s b := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin P s b = c :=
  (integral_hasDerivWithinAt_of_tendsto_ae_right hP h).derivWithin hs

theorem derivWithin_integral_right
    {s t : Set ℝ} [FTCFilter b (𝓝[s] b) (𝓝[t] b)]
    (hP : ∀ᶠ x in 𝓝[s] b, HasIntervalIntegral f (P x) volume a x)
    (h : ContinuousWithinAt f t b)
    (hs : UniqueDiffWithinAt ℝ s b := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin P s b = (f b) :=
  (integral_hasDerivWithinAt_right hP h).derivWithin hs

theorem integral_hasStrictDerivAt_of_tendsto_ae_left
    (hP : ∀ᶠ x in 𝓝 a, HasIntervalIntegral f (P x) volume x b)
    (h : Tendsto f (𝓝 a ⊓ ae volume) (𝓝 c)) :
    HasStrictDerivAt P (-c) a := by
  refine .of_isLittleO ?_
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_neg,
    sub_neg_eq_add, id_eq, Pi.sub_def] using!
    integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_left h
      (continuous_snd.tendsto (a, a)) (continuous_fst.tendsto (a, a)) hP

theorem integral_hasStrictDerivAt_left
    (hP : ∀ᶠ x in 𝓝 a, HasIntervalIntegral f (P x) volume x b)
    (h : ContinuousAt f a) :
    HasStrictDerivAt P (-f a) a :=
  integral_hasStrictDerivAt_of_tendsto_ae_left hP (h.mono_left inf_le_left)

theorem integral_hasDerivAt_of_tendsto_ae_left
    (hP : ∀ᶠ x in 𝓝 a, HasIntervalIntegral f (P x) volume x b)
    (h : Tendsto f (𝓝 a ⊓ ae volume) (𝓝 c)) :
    HasDerivAt P (-c) a :=
  (integral_hasStrictDerivAt_of_tendsto_ae_left hP h).hasDerivAt

theorem integral_hasDerivAt_left
    (hP : ∀ᶠ x in 𝓝 a, HasIntervalIntegral f (P x) volume x b)
    (h : ContinuousAt f a) :
    HasDerivAt P (-f a) a :=
  integral_hasDerivAt_of_tendsto_ae_left hP (h.mono_left inf_le_left)

theorem deriv_integral_of_tendsto_ae_left
    (hP : ∀ᶠ x in 𝓝 a, HasIntervalIntegral f (P x) volume x b)
    (h : Tendsto f (𝓝 a ⊓ ae volume) (𝓝 c)) :
    deriv P a = (-c) :=
  (integral_hasDerivAt_of_tendsto_ae_left hP h).deriv

theorem deriv_integral_left
    (hP : ∀ᶠ x in 𝓝 a, HasIntervalIntegral f (P x) volume x b)
    (h : ContinuousAt f a) :
    deriv P a = (-f a) :=
  (integral_hasDerivAt_left hP h).deriv

theorem integral_hasDerivWithinAt_of_tendsto_ae_left
    {s t : Set ℝ} [FTCFilter a (𝓝[s] a) (𝓝[t] a)]
    (hP : ∀ᶠ x in 𝓝[s] a, HasIntervalIntegral f (P x) volume x b)
    (h : Tendsto f (𝓝[t] a ⊓ ae volume) (𝓝 c)) :
    HasDerivWithinAt P (-c) s a := by
  refine .of_isLittleO ?_
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_neg,
    sub_neg_eq_add, id_eq, Pi.sub_def] using!
    integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae_left h
      (tendsto_const_pure.mono_right FTCFilter.pure_le) tendsto_id hP

theorem integral_hasDerivWithinAt_left
    {s t : Set ℝ} [FTCFilter a (𝓝[s] a) (𝓝[t] a)]
    (hP : ∀ᶠ x in 𝓝[s] a, HasIntervalIntegral f (P x) volume x b)
    (h : ContinuousWithinAt f t a) :
    HasDerivWithinAt P (-f a) s a :=
  integral_hasDerivWithinAt_of_tendsto_ae_left hP (h.mono_left inf_le_left)

theorem derivWithin_integral_of_tendsto_ae_left
    {s t : Set ℝ} [FTCFilter a (𝓝[s] a) (𝓝[t] a)]
    (hP : ∀ᶠ x in 𝓝[s] a, HasIntervalIntegral f (P x) volume x b)
    (h : Tendsto f (𝓝[t] a ⊓ ae volume) (𝓝 c))
    (hs : UniqueDiffWithinAt ℝ s a := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin P s a = (-c) :=
  (integral_hasDerivWithinAt_of_tendsto_ae_left hP h).derivWithin hs

theorem derivWithin_integral_left
    {s t : Set ℝ} [FTCFilter a (𝓝[s] a) (𝓝[t] a)]
    (hP : ∀ᶠ x in 𝓝[s] a, HasIntervalIntegral f (P x) volume x b)
    (h : ContinuousWithinAt f t a)
    (hs : UniqueDiffWithinAt ℝ s a := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin P s a = (-f a) :=
  (integral_hasDerivWithinAt_left hP h).derivWithin hs

variable [CompleteSpace E]

theorem _root_.Continuous.integral_hasStrictDerivAt (hf : Continuous f) (a b : ℝ) :
    HasStrictDerivAt (fun u ↦ ∫ x : ℝ in a..u, f x) (f b) b :=
  integral_hasStrictDerivAt_right
    (a := a) (Eventually.of_forall fun u ↦ (hf.intervalIntegrable a u).hasIntervalIntegral)
    hf.continuousAt

theorem _root_.Continuous.deriv_integral (f : ℝ → E) (hf : Continuous f) (a b : ℝ) :
    deriv (fun u ↦ ∫ x : ℝ in a..u, f x) b = f b :=
  (hf.integral_hasStrictDerivAt a b).hasDerivAt.deriv

theorem differentiable_integral_of_continuous (hcont : Continuous f) :
    Differentiable ℝ (fun u ↦ ∫ x in a..u, f x) := fun x ↦
  (hcont.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt

theorem differentiableOn_integral_of_continuous {s : Set ℝ} (hcont : Continuous f) :
    DifferentiableOn ℝ (fun u ↦ ∫ x in a..u, f x) s :=
  (differentiable_integral_of_continuous hcont).differentiableOn

end FTC1

end intervalIntegral
