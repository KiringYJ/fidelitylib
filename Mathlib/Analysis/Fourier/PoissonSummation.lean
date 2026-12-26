/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Topology.ContinuousMap.Periodic

/-!
# Poisson's summation formula

We prove Poisson's summation formula `∑ (n : ℤ), f n = ∑ (n : ℤ), 𝓕 f n`, where `𝓕 f` is the
Fourier transform of `f`, under the following hypotheses:
* `f` is a continuous function `ℝ → ℂ`.
* The sum `∑ (n : ℤ), 𝓕 f n` is convergent.
* For all compacts `K ⊂ ℝ`, the sum `∑ (n : ℤ), ‖f(x + n)‖` is uniformly convergent on `K`.
  See `Real.tsum_eq_tsum_fourier` for this formulation.

These hypotheses are potentially a little awkward to apply, so we also provide the less general but
easier-to-use result `Real.tsum_eq_tsum_fourier_of_rpow_decay`, in which we assume `f` and
`𝓕 f` both decay as `|x| ^ (-b)` for some `b > 1`. The local summability assumption gives
integrability on the real line and hence an input in the domain of the Fourier transform. -/

public section


noncomputable section

open Function hiding comp_apply

open Set hiding restrict_apply

open Complex

open Real

open TopologicalSpace Filter MeasureTheory Asymptotics

open scoped Real Filter FourierTransform

open ContinuousMap

/-- A sum of integral translates is periodic. -/
theorem Real.periodic_of_hasSum_comp_add_int {f F : C(ℝ, ℂ)}
    (h : HasSum (fun n : ℤ ↦ f.comp (ContinuousMap.addRight n)) F) :
    Periodic (⇑F) 1 := by
  intro x
  apply (hasSum_apply h (x + 1)).unique
  simpa only [Function.comp_def, Equiv.coe_addRight, comp_apply, coe_addRight,
    Int.cast_add, Int.cast_one, add_comm _ (1 : ℝ), ← add_assoc] using
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hasSum_apply h x)

/-- Local uniform absolute summability of the translated terms implies integrability. -/
lemma Real.integrable_of_locally_summable_comp_add {g : C(ℝ, ℂ)}
    (hm : ∀ K : Compacts ℝ, Summable fun n : ℤ ↦
      ‖(g.comp (ContinuousMap.addRight n)).restrict K‖) :
    Integrable g := by
  apply integrable_of_summable_norm_Icc
  simpa only [Compacts.coe_mk] using hm ⟨Icc 0 1, isCompact_Icc⟩

/-- A periodization is a continuous function on the circle. -/
abbrev Real.periodization {f F : C(ℝ, ℂ)}
    (hsum : HasSum (fun n : ℤ ↦ f.comp (ContinuousMap.addRight n)) F) : C(UnitAddCircle, ℂ) :=
  ⟨(Real.periodic_of_hasSum_comp_add_int hsum).lift, continuous_coinduced_dom.mpr F.continuous⟩

private lemma hasIntegral_mul_of_hasSum_comp_add {f F e : C(ℝ, ℂ)}
    (hsum : HasSum (fun n : ℤ ↦ f.comp (ContinuousMap.addRight n)) F)
    (eadd : ∀ n : ℤ, e.comp (ContinuousMap.addRight n) = e)
    (hm : ∀ K : Compacts ℝ, Summable fun n : ℤ ↦
      ‖((e * f).comp (ContinuousMap.addRight n)).restrict K‖)
    {z : ℂ} (hz : HasIntervalIntegral (fun x ↦ e x * F x) z volume 0 1) :
    HasBochnerIntegral (fun x ↦ e x * f x) z volume := by
  have hi := integrable_of_locally_summable_comp_add hm
  have hs (x : ℝ) : HasSum (fun n : ℤ ↦ (e * f).comp (ContinuousMap.addRight n) x)
      (e x * F x) := by
    simp_rw [mul_comp, eadd, mul_apply]
    exact (hasSum_apply hsum x).mul_left (e x)
  have ht := intervalIntegral.hasSum_intervalIntegral_of_summable_norm
    (u := fun n : ℤ ↦ (e * f).comp (ContinuousMap.addRight n))
    (hm ⟨uIcc 0 1, isCompact_uIcc⟩) (ae_of_all _ hs)
    (fun n ↦ (((e * f).comp (ContinuousMap.addRight n)).continuous.intervalIntegrable 0 1
      |>.intervalIntegralExists)) hz.intervalIntegralExists
  have hh := ht.unique hi.hasSum_intervalIntegral_comp_add_int
  rw [hz.intervalIntegral_eq] at hh
  rw [hh]
  exact hasBochnerIntegral_integral hi.bochnerIntegralExists

/-- The Fourier coefficients of a sum of integral translates are the restrictions of the
Fourier transform to the integers. -/
theorem Real.fourierCoeff_of_hasSum_comp_add {f F : C(ℝ, ℂ)}
    (hf : ∀ K : Compacts ℝ, Summable fun n : ℤ => ‖(f.comp (ContinuousMap.addRight n)).restrict K‖)
    (hsum : HasSum (fun n : ℤ ↦ f.comp (ContinuousMap.addRight n)) F)
    (m : ℤ) : VectorFourier.HasFourierIntegral 𝐞 volume (innerₗ ℝ) f (m : ℝ)
      (fourierCoeff (periodization hsum) m) := by
  let e : C(ℝ, ℂ) := (fourier (-m)).comp ⟨((↑) : ℝ → UnitAddCircle), continuous_quotient_mk'⟩
  have neK : ∀ (K : Compacts ℝ) (g : C(ℝ, ℂ)), ‖(e * g).restrict K‖ = ‖g.restrict K‖ := by
    have (x : ℝ) : ‖e x‖ = 1 := (AddCircle.toCircle (-m • x)).norm_coe
    intro K g
    simp_rw [norm_eq_iSup_norm, restrict_apply, mul_apply, norm_mul, this, one_mul]
  have eadd : ∀ (n : ℤ), e.comp (ContinuousMap.addRight n) = e := by
    intro n; ext1 x
    have : Periodic e 1 := Periodic.comp (fun x => AddCircle.coe_add_period 1 x) (fourier (-m))
    simpa only [mul_one] using! this.int_mul n x
  have hm (K : Compacts ℝ) :
      Summable fun n : ℤ ↦ ‖((e * f).comp (ContinuousMap.addRight n)).restrict K‖ := by
    simp_rw [mul_comp, eadd, neK]
    exact hf K
  have hi : HasIntervalIntegral (fun x ↦ e x * F x)
      (fourierCoeff (periodization hsum) m) volume 0 1 := by
    have h := HasFourierCoeff.intervalIntegral
      (hasFourierCoeff_fourierCoeff (fourierCoeffExists_continuous (periodization hsum) m)) 0
    simpa only [one_smul, zero_add, periodization, Periodic.lift_coe, e, comp_apply,
      coe_mk, smul_eq_mul] using h
  refine (hasIntegral_mul_of_hasSum_comp_add hsum eadd hm hi).congr (ae_of_all _ fun x ↦ ?_)
  change e x * f x = 𝐞 (-innerₗ ℝ x (m : ℝ)) • f x
  simp only [e, comp_apply, coe_mk, fourier_coe_apply, Circle.smul_def,
    Real.fourierChar_apply, innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Absolute summability of integer translates in the uniform norm on every compact set. -/
abbrev Real.LocallySummableIntTranslates (f : C(ℝ, ℂ)) : Prop :=
  ∀ K : Compacts ℝ, Summable fun n : ℤ ↦ ‖(f.comp (ContinuousMap.addRight n)).restrict K‖

lemma Real.summable_comp_add_int {f : C(ℝ, ℂ)}
    (hf : LocallySummableIntTranslates f)
    (x : ℝ) : Summable fun n : ℤ ↦ f (x + n) :=
  (hasSum_apply (summable_of_locally_summable_norm hf).hasSum x).summable

lemma Real.summable_mul_fourier {g : ℤ → ℂ} (hg : Summable g) (x : ℝ) :
    Summable fun n : ℤ ↦ g n * fourier n (x : UnitAddCircle) := by
  apply Summable.of_norm
  simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using hg.norm

/-- **Poisson's summation formula**. Only the integral values at integer frequencies
are used in the summability assumption. -/
theorem Real.tsum_eq_tsum_fourier {f : C(ℝ, ℂ)}
    (h_norm : LocallySummableIntTranslates f)
    {φ : ℤ → ℂ} (hφ : ∀ n : ℤ, VectorFourier.HasFourierIntegral 𝐞 volume (innerₗ ℝ)
      f (n : ℝ) (φ n)) (h_sum : Summable φ) (x : ℝ) :
    tsum (fun n : ℤ ↦ f (x + n)) _
      (Real.summable_comp_add_int (f := f) h_norm x).hasUniqueSum =
      tsum _ _ (Real.summable_mul_fourier h_sum x).hasUniqueSum := by
  have hsum := summable_of_locally_summable_norm h_norm
  let F := periodization hsum.hasSum
  have he (n : ℤ) : fourierCoeff F n = φ n :=
    (Real.fourierCoeff_of_hasSum_comp_add (f := f) h_norm hsum.hasSum n).unique (hφ n)
  have hc : Summable (fun n ↦ fourierCoeff F n) := h_sum.congr fun n ↦ (he n).symm
  have hs : HasSum (fun n : ℤ ↦ φ n * fourier n (x : UnitAddCircle))
      (F (x : UnitAddCircle)) :=
    (has_pointwise_sum_fourier_series_of_summable hc x).congr_fun fun n ↦ by
      rw [he, smul_eq_mul]
  rw [hs.tsum_eq]
  exact (hasSum_apply hsum.hasSum x).tsum_eq

section RpowDecay

variable {E : Type*} [NormedAddCommGroup E]

/-- If `f` is `O(x ^ (-b))` at infinity, then so is the function
`fun x ↦ ‖f.restrict (Icc (x + R) (x + S))‖` for any fixed `R` and `S`. -/
theorem isBigO_norm_Icc_restrict_atTop {f : C(ℝ, E)} {b : ℝ} (hb : 0 < b)
    (hf : f =O[atTop] fun x : ℝ => |x| ^ (-b)) (R S : ℝ) :
    (fun x : ℝ => ‖f.restrict (Icc (x + R) (x + S))‖) =O[atTop] fun x : ℝ => |x| ^ (-b) := by
  -- First establish an explicit estimate on decay of inverse powers.
  -- This is logically independent of the rest of the proof, but of no mathematical interest in
  -- itself, so it is proved in-line rather than being formulated as a separate lemma.
  have claim : ∀ x : ℝ, max 0 (-2 * R) < x → ∀ y : ℝ, x + R ≤ y →
      y ^ (-b) ≤ (1 / 2) ^ (-b) * x ^ (-b) := fun x hx y hy ↦ by
    rw [max_lt_iff] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [← mul_rpow] <;> try positivity
    apply rpow_le_rpow_of_nonpos <;> linarith
  -- Now the main proof.
  obtain ⟨c, hc, hc'⟩ := hf.exists_pos
  simp only [IsBigO, IsBigOWith, eventually_atTop] at hc' ⊢
  obtain ⟨d, hd⟩ := hc'
  refine ⟨c * (1 / 2) ^ (-b), ⟨max (1 + max 0 (-2 * R)) (d - R), fun x hx => ?_⟩⟩
  rw [max_le_iff] at hx
  have hx' : max 0 (-2 * R) < x := by linarith
  rw [max_lt_iff] at hx'
  rw [norm_norm, ContinuousMap.norm_le _ (by positivity)]
  refine fun y => (hd y.1 (by linarith [hx.1, y.2.1])).trans ?_
  have A : ∀ x : ℝ, 0 ≤ |x| ^ (-b) := fun x => by positivity
  rw [mul_assoc, mul_le_mul_iff_right₀ hc, norm_of_nonneg (A _), norm_of_nonneg (A _)]
  convert! claim x (by linarith only [hx.1]) y.1 y.2.1
  · apply abs_of_nonneg; linarith [y.2.1]
  · exact abs_of_pos hx'.1

theorem isBigO_norm_Icc_restrict_atBot {f : C(ℝ, E)} {b : ℝ} (hb : 0 < b)
    (hf : f =O[atBot] fun x : ℝ => |x| ^ (-b)) (R S : ℝ) :
    (fun x : ℝ => ‖f.restrict (Icc (x + R) (x + S))‖) =O[atBot] fun x : ℝ => |x| ^ (-b) := by
  have h1 : (f.comp (ContinuousMap.mk _ continuous_neg)) =O[atTop] fun x : ℝ => |x| ^ (-b) := by
    convert! hf.comp_tendsto tendsto_neg_atTop_atBot using 1
    ext1 x; simp only [Function.comp_apply, abs_neg]
  have h2 := (isBigO_norm_Icc_restrict_atTop hb h1 (-S) (-R)).comp_tendsto tendsto_neg_atBot_atTop
  have : (fun x : ℝ => |x| ^ (-b)) ∘ Neg.neg = fun x : ℝ => |x| ^ (-b) := by
    ext1 x; simp only [Function.comp_apply, abs_neg]
  rw [this] at h2
  refine (isBigO_of_le _ fun x => ?_).trans h2
  -- equality holds, but less work to prove `≤` alone
  rw [norm_norm, Function.comp_apply, norm_norm, ContinuousMap.norm_le _ (norm_nonneg _)]
  rintro ⟨x, hx⟩
  rw [ContinuousMap.restrict_apply_mk]
  refine (le_of_eq ?_).trans (ContinuousMap.norm_coe_le_norm _ ⟨-x, ?_⟩)
  · rw [ContinuousMap.restrict_apply_mk, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_mk, neg_neg]
  · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem isBigO_norm_restrict_cocompact (f : C(ℝ, E)) {b : ℝ} (hb : 0 < b)
    (hf : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-b)) (K : Compacts ℝ) :
    (fun x => ‖(f.comp (ContinuousMap.addRight x)).restrict K‖) =O[cocompact ℝ] (|·| ^ (-b)) := by
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall 0
  rw [closedBall_eq_Icc, zero_add, zero_sub] at hr
  have : ∀ x : ℝ,
      ‖(f.comp (ContinuousMap.addRight x)).restrict K‖ ≤ ‖f.restrict (Icc (x - r) (x + r))‖ := by
    intro x
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    rintro ⟨y, hy⟩
    refine (le_of_eq ?_).trans (ContinuousMap.norm_coe_le_norm _ ⟨y + x, ?_⟩)
    · simp_rw [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
    · exact ⟨by linarith [(hr hy).1], by linarith [(hr hy).2]⟩
  simp_rw [cocompact_eq_atBot_atTop, isBigO_sup] at hf ⊢
  constructor
  · refine (isBigO_of_le atBot ?_).trans (isBigO_norm_Icc_restrict_atBot hb hf.1 (-r) r)
    simp_rw [norm_norm]; exact this
  · refine (isBigO_of_le atTop ?_).trans (isBigO_norm_Icc_restrict_atTop hb hf.2 (-r) r)
    simp_rw [norm_norm]; exact this

lemma Real.summable_comp_add_int_of_rpow_decay {f : ℝ → ℂ} (hc : Continuous f)
    {b : ℝ} (hb : 1 < b) (hf : f =O[cocompact ℝ] (|·| ^ (-b))) (x : ℝ) :
    Summable fun n : ℤ ↦ f (x + n) :=
  Real.summable_comp_add_int (f := ⟨f, hc⟩) (fun K ↦ summable_of_isBigO
    (Real.summable_abs_int_rpow hb)
    ((isBigO_norm_restrict_cocompact ⟨_, hc⟩ (zero_lt_one.trans hb) hf K).comp_tendsto
      Int.tendsto_coe_cofinite)) x

lemma Real.summable_int_of_rpow_decay {f : ℝ → ℂ} {b : ℝ} (hb : 1 < b)
    (hf : f =O[cocompact ℝ] (|·| ^ (-b))) : Summable fun n : ℤ ↦ f n :=
  summable_of_isBigO (Real.summable_abs_int_rpow hb) (hf.comp_tendsto Int.tendsto_coe_cofinite)

lemma Real.integrable_of_rpow_decay {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ}
    (hb : 1 < b) (hf : f =O[cocompact ℝ] (|·| ^ (-b))) : Integrable f :=
  Real.integrable_of_locally_summable_comp_add (g := ⟨f, hc⟩) (fun K ↦ summable_of_isBigO
    (Real.summable_abs_int_rpow hb)
    ((isBigO_norm_restrict_cocompact ⟨_, hc⟩ (zero_lt_one.trans hb) hf K).comp_tendsto
      Int.tendsto_coe_cofinite))

/-- **Poisson's summation formula**, assuming that `f` decays as
`|x| ^ (-b)` for some `1 < b` and its Fourier transform is summable. -/
theorem Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable {f : ℝ → ℂ} (hc : Continuous f)
    {b : ℝ} (hb : 1 < b) (hf : IsBigO (cocompact ℝ) f fun x : ℝ => |x| ^ (-b))
    (hFf : Summable fun n : ℤ => 𝓕 (integrable_of_rpow_decay hc hb hf).fourierInput (n : ℝ))
    (x : ℝ) :
    tsum _ _ (Real.summable_comp_add_int_of_rpow_decay hc hb hf x).hasUniqueSum =
      tsum _ _ (Real.summable_mul_fourier hFf x).hasUniqueSum :=
  Real.tsum_eq_tsum_fourier (f := ⟨f, hc⟩) (fun K =>
    summable_of_isBigO (Real.summable_abs_int_rpow hb)
      ((isBigO_norm_restrict_cocompact ⟨_, hc⟩ (zero_lt_one.trans hb) hf K).comp_tendsto
    Int.tendsto_coe_cofinite))
    (fun n ↦ Real.hasFourierIntegral_fourier (integrable_of_rpow_decay hc hb hf).fourierInput
      (n : ℝ)) hFf x

/-- **Poisson's summation formula**, assuming that both `f` and its Fourier transform decay as
`|x| ^ (-b)` for some `1 < b`. (This is the one-dimensional case of Corollary VII.2.6 of Stein and
Weiss, *Introduction to Fourier analysis on Euclidean spaces*.) -/
theorem Real.tsum_eq_tsum_fourier_of_rpow_decay {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ}
    (hb : 1 < b) (hf : f =O[cocompact ℝ] (|·| ^ (-b)))
    (hFf : (𝓕 (integrable_of_rpow_decay hc hb hf).fourierInput) =O[cocompact ℝ] (|·| ^ (-b)))
    (x : ℝ) :
    tsum _ _ (Real.summable_comp_add_int_of_rpow_decay hc hb hf x).hasUniqueSum =
      tsum _ _ (Real.summable_mul_fourier
        (Real.summable_int_of_rpow_decay hb hFf) x).hasUniqueSum :=
  Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc hb hf (summable_of_isBigO
    (Real.summable_abs_int_rpow hb) (hFf.comp_tendsto Int.tendsto_coe_cofinite)) x

end RpowDecay

section Schwartz

open scoped SchwartzMap

/-- **Poisson's summation formula** for Schwartz functions. -/
theorem SchwartzMap.tsum_eq_tsum_fourier (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    tsum _ _ (Real.summable_comp_add_int_of_rpow_decay f.continuous one_lt_two
      (f.isBigO_cocompact_rpow (-2)) x).hasUniqueSum =
      tsum (fun n : ℤ ↦ 𝓕 f n * fourier n (x : UnitAddCircle)) _
        (Real.summable_mul_fourier (Real.summable_int_of_rpow_decay one_lt_two
          ((𝓕 f).isBigO_cocompact_rpow (-2))) x).hasUniqueSum := by
  -- We know that Schwartz functions are `O(‖x ^ (-b)‖)` for *every* `b`; for this argument we take
  -- `b = 2` and work with that.
  exact Real.tsum_eq_tsum_fourier_of_rpow_decay f.continuous one_lt_two
    (f.isBigO_cocompact_rpow (-2)) ((𝓕 f).isBigO_cocompact_rpow (-2)) x

end Schwartz
