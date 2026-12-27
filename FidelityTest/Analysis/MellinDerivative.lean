/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import FidelityTest.Analysis.MellinLattice
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Everywhere defined Mellin transform without a derivative in its target

Enlarge the finitely supported sequences in the lattice example by allowing tails given
by interval integrals of finite sums of nonconstant powers. The dilated and undilated
pieces cancel at one, so every Mellin value belongs to the enlarged space. The derivative
at one would require a nonzero constant weight on the tail.
-/

noncomputable section

open MeasureTheory Set Filter MellinLattice
open scoped Topology

namespace MellinDerivative

abbrev Exponent := {b : ℂ // b ≠ 0}

def weight (b : Exponent) (x : ℝ) : ℂ := (x : ℂ) ^ b.val

/-- Differentiation minus a nonzero scalar eliminates one exponential without killing
a nonzero constant. -/
private lemma exp_sum (s : Finset Exponent) (c : Exponent → ℂ) (C : ℂ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ∑ b ∈ s, c b * Complex.exp (t * b.val) = C) :
    C = 0 := by
  classical
  induction s using Finset.induction_on generalizing c C with
  | empty => simpa using h.self_of_nhds.symm
  | @insert b s hb ih =>
    suffices C * b.val = 0 from (mul_eq_zero.mp this).resolve_right b.property
    apply ih (fun i ↦ c i * (b.val - i.val))
    filter_upwards [h.eventually_nhds] with t ht
    have hd : HasDerivAt (fun y : ℝ ↦ ∑ i ∈ insert b s, c i * Complex.exp (y * i.val))
        (∑ i ∈ insert b s, c i * (Complex.exp (t * i.val) * i.val)) t := by
      refine HasDerivAt.fun_sum (fun i _ ↦ ?_)
      simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const i.val).cexp.const_mul (c i)
    have hz := hd.unique ((hasDerivAt_const t C).congr_of_eventuallyEq ht)
    rw [← ht.self_of_nhds, ← sub_zero (_ * b.val)]
    conv_rhs => rhs; rw [← hz]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_insert hb,
      mul_assoc (c b), sub_self, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    ring

private lemma weight_analytic (b : Exponent) : AnalyticAt ℝ (weight b) 1 := by
  have h : AnalyticAt ℂ (fun z : ℂ ↦ z ^ b.val) ((1 : ℝ) : ℂ) :=
    analyticAt_id.cpow analyticAt_const (by simp)
  exact h.restrictScalars.comp (Complex.ofRealCLM.analyticAt _)

private lemma no_constant {u : ℝ → ℂ} (hu : u ∈ Submodule.span ℂ (range weight))
    {C : ℂ} (h : ∀ᶠ x in 𝓝 (1 : ℝ), u x = C) : C = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  apply exp_sum c.support c
  have ht : Tendsto Real.exp (𝓝 0) (𝓝 1) := by simpa using Real.continuous_exp.tendsto 0
  filter_upwards [ht.eventually h] with t h'
  rw [← h', Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, weight, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'), ← Complex.ofReal_log (Real.exp_pos t).le,
    Real.log_exp]

/-- A nonzero analytic germ has a leading coefficient. After rescaling by its inverse,
the real part is positive just to the right of one, so the integrals cannot all vanish. -/
private lemma zero_germ {u : ℝ → ℂ} (hu : AnalyticAt ℝ u 1)
    (hz : ∀ᶠ n in atTop, HasBochnerIntegral u 0 (volume.restrict (piece n))) :
    ∀ᶠ x in 𝓝 (1 : ℝ), u x = 0 := by
  obtain ⟨p, hp⟩ := hu
  by_contra h
  have hp' := mt hp.locally_zero_iff.mpr h
  let v := (Function.swap dslope (1 : ℝ))^[p.order] u
  have hv : v 1 ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp'
  have hc : ContinuousAt v 1 := (hp.has_fpower_series_iterate_dslope_fslope _).continuousAt
  let c := Checked.inv (v 1) hv.isUnit
  have hcr : ContinuousAt (fun x ↦ (c * v x).re) 1 :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hc)
  have hpos : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < (c * v x).re :=
    hcr.eventually (lt_mem_nhds (by simp [c]))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hpos
  obtain ⟨n, hn, hi⟩ := ((a_tendsto.eventually
    (gt_mem_nhds (lt_add_of_pos_right 1 hε))).and hz).exists
  let w := fun x ↦ (c * u x).re
  have hw (x : ℝ) (hx : x ∈ piece n) : 0 < w x := by
    have hx' := (piece_subset hx).1
    have hcx : 0 < (c * v x).re := by
      apply hb
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx')]
      exact sub_lt_iff_lt_add'.mpr (hx.2.trans hn)
    change 0 < (c * u x).re
    rw [hp.eq_pow_order_mul_iterate_dslope x, mul_smul_comm, Complex.smul_re]
    exact mul_pos (pow_pos (sub_pos.mpr hx') _) hcx
  have hr : HasBochnerIntegral w 0 (volume.restrict (piece n)) := by
    simpa only [smul_zero, map_zero] using!
      (hi.smul_of_comm c).continuousLinearMap Complex.reCLM
  have hlt : 0 < (0 : ℝ) := by
    have hs : piece n ⊆ Function.support w := fun x hx ↦ (hw x hx).ne'
    conv_rhs => rw [← hr.integral_eq]
    apply (integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ico (fun x hx ↦ (hw x hx).le)) hr.integrable).mpr
    unfold piece at hs
    rw [Measure.restrict_apply' measurableSet_Ico, inter_eq_self_of_subset_right hs,
      Real.volume_Ico, ENNReal.ofReal_pos]
    exact sub_pos.mpr (a_anti n.lt_succ_self)
  exact lt_irrefl _ hlt

/-- A sequence belongs to the target if its tail consists of integrals of a common finite
linear combination of powers with nonzero exponents. -/
def target : Submodule ℂ H where
  carrier := {x | ∃ u ∈ Submodule.span ℂ (range weight),
    ∀ᶠ n in atTop, HasBochnerIntegral u (coord (n + 1) x) (volume.restrict (piece n))}
  zero_mem' := by
    refine ⟨0, Submodule.zero_mem _, .of_forall fun n ↦ ?_⟩
    rw [map_zero]
    exact HasBochnerIntegral.zero
  add_mem' := by
    rintro x y ⟨u, hu, hx⟩ ⟨v, hv, hy⟩
    refine ⟨u + v, Submodule.add_mem _ hu hv, ?_⟩
    filter_upwards [hx, hy] with n hn hm
    rw [map_add]
    exact hn.add hm
  smul_mem' := by
    rintro c x ⟨u, hu, hx⟩
    refine ⟨c • u, Submodule.smul_mem _ c hu, ?_⟩
    filter_upwards [hx] with n hn
    rw [map_smul]
    exact hn.smul_of_comm c

lemma c00_le : c00 ≤ target := by
  intro x hx
  obtain ⟨N, hN⟩ := (memℓp_zero_iff.mp hx).bddAbove
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : coord (n + 1) x = 0 := by
    by_contra he
    exact (not_le_of_gt (hn.trans_lt n.lt_succ_self)) (hN
      (show n + 1 ∈ Function.support ⇑x from he))
  rw [he]
  exact HasBochnerIntegral.zero

lemma ambient_mem (s : ℂ) : ambient s ∈ target := by
  by_cases hs : s = 1
  · subst s
    refine ⟨0, Submodule.zero_mem _, .of_forall fun n ↦ ?_⟩
    rw [ambient_coord, (factor_zero _).mpr lattice_one, zero_mul]
    exact HasBochnerIntegral.zero
  let b : Exponent := ⟨s - 1, sub_ne_zero.mpr hs⟩
  refine ⟨factor s • weight b, Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self b)), .of_forall fun n ↦ ?_⟩
  rw [ambient_coord]
  exact (has_J n s).smul_of_comm (factor s)

theorem derivative_not_mem : deriv ambient 1 ∉ target := by
  rintro ⟨u, hu, hi⟩
  have ha : AnalyticAt ℝ u 1 := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
    exact Finset.analyticAt_sum _ fun i _ ↦ analyticAt_const.smul (weight_analytic i)
  let C := -(Real.log 2 : ℂ)
  refine (neg_ne_zero.mpr log_two_ne) (no_constant hu (C := C) ?_)
  have hz : ∀ᶠ n in atTop, HasBochnerIntegral (u - fun _ ↦ C) 0 (volume.restrict (piece n)) := by
    filter_upwards [hi] with n hn
    rw [derivative_coord lattice_one n] at hn
    have hC : HasBochnerIntegral (fun _ ↦ C) (C * J n 1) (volume.restrict (piece n)) := by
      simpa only [sub_self, Complex.cpow_zero, smul_eq_mul, mul_one] using
        (has_J n 1).smul_of_comm C
    simpa only [C, sub_self] using hn.sub hC
  exact (zero_germ (ha.sub analyticAt_const) hz).mono fun _ hx ↦ sub_eq_zero.mp hx

/-- Include the original finitely supported sequences without changing their norm. -/
def includeTail : c00 →L[ℂ] target :=
  c00.subtypeL.codRestrict target fun x ↦ c00_le x.property

/-- The same compactly supported pair, with values in the enlarged subspace. -/
def enlarged : WeakFEPair target where
  f := includeTail ∘ f
  g := includeTail ∘ g
  k := pair.k
  ε := pair.ε
  f₀ := 0
  g₀ := 0
  hf_int := (locallyIntegrable_comap (f := includeTail ∘ kernel) measurableSet_Ioi).mpr
    ((includeTail.integrable_comp kernel_integrable).locallyIntegrable.locallyIntegrableOn _)
  hg_int := (locallyIntegrable_comap (f := includeTail ∘ reflected) measurableSet_Ioi).mpr
    ((includeTail.integrable_comp reflected_integrable).locallyIntegrable.locallyIntegrableOn _)
  hk := pair.hk
  hε := pair.hε
  h_feq x := by
    simpa only [Function.comp_apply, map_smul] using! congrArg includeTail (pair.h_feq x)
  hf_top r := by
    rw [← Asymptotics.isBigO_norm_left]
    simp only [sub_zero, Function.comp_apply]
    simpa only using! Asymptotics.isBigO_norm_left.mpr (strong.hf_top r)
  hg_top r := by
    rw [← Asymptotics.isBigO_norm_left]
    simp only [sub_zero, Function.comp_apply]
    simpa only using! Asymptotics.isBigO_norm_left.mpr (strong.symm.hf_top r)

lemma enlarged_strong : IsStrongFEPair enlarged := ⟨rfl, rfl⟩

def value (s : ℂ) : target := ⟨ambient s, ambient_mem s⟩

open UniformSpace in
/-- Extend the isometry to the completion and use injectivity to identify the integral. -/
private lemma descend {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (i : E →ₗᵢ[ℂ] F)
    {u : Ioi (0 : ℝ) → E} {s : ℂ} {v : E} (hu : MellinConvergent u s)
    (h : HasMellin (fun t ↦ i (u t)) s (i v)) : HasMellin u s v := by
  apply hu.hasMellin_iff_completion.mpr
  have hc : MellinConvergent (fun t ↦ (u t : Completion E)) s := by
    let T : E →L[ℝ] Completion E := Completion.toComplL
    unfold MellinConvergent at *
    simp only [← Completion.coe_smul]
    exact T.integrable_comp hu
  obtain ⟨w, hw⟩ := hc.mellinExists
  have he : i.fromCompletion w = i v :=
    ((map_mellin i.fromCompletion.toContinuousLinearMap hw).congr
      (.of_forall fun t ↦ i.fromCompletion_apply_coe (u t))).unique h
  have hw' : w = (v : Completion E) :=
    i.fromCompletion.injective (he.trans (i.fromCompletion_apply_coe v).symm)
  rw [hw'] at hw
  exact hw

theorem has_value_everywhere (s : ℂ) : HasMellin enlarged.f s (value s) :=
  descend target.subtypeₗᵢ (enlarged_strong.mellinConvergent s) (has_ambient s)

theorem not_differentiable : ¬ DifferentiableAt ℂ value 1 := by
  intro hd
  have h := target.subtypeL.hasFDerivAt.comp_hasDerivAt 1 hd.hasDerivAt
  have he : (deriv value 1 : target).val = deriv ambient 1 :=
    h.unique (ambient_diff 1).hasDerivAt
  exact derivative_not_mem (he ▸ (deriv value 1 : target).property)

/-- Even though all unweighted Mellin values exist, the logarithmically weighted
integral at one exists only in the ambient Hilbert space. -/
theorem no_log_at_one : ¬ MellinExists (fun t ↦ Real.log t.val • enlarged.f t) 1 := by
  rintro ⟨v, hv⟩
  have hz (x : ℝ) (hx : x ∉ Icc (1 : ℝ) 4) : (c00.subtypeL ∘ kernel) x = 0 := by
    simp [kernel_zero hx]
  obtain ⟨D, hD, hd⟩ := mellin_hasDerivAt_of_isBigO_rpow
    ((c00.subtypeL.integrable_comp kernel_integrable).locallyIntegrable.locallyIntegrableOn _)
    (top_decay hz 2) (by norm_num : (1 : ℂ).re < 2)
    (bottom_decay hz 0) (by norm_num)
    (M := ambient) (Eventually.of_forall has_ambient)
  have he : D = v.val := hD.unique (map_mellin target.subtypeL hv)
  apply derivative_not_mem
  rw [hd.deriv, he]
  exact v.property

theorem has_continued_value (s : ℂ) : enlarged.HasMellinValue s :=
  (enlarged_strong.hasMellinValue_iff s).mpr ⟨_, has_value_everywhere s⟩

theorem continued_not_differentiable :
    ¬ DifferentiableAt ℂ (fun s ↦ enlarged.Λ₀ s (has_continued_value s)) 1 := by
  have he : (fun s ↦ enlarged.Λ₀ s (has_continued_value s)) = value :=
    funext fun s ↦ (enlarged_strong.hasMellin_Λ₀ s (has_continued_value s)).unique
      (has_value_everywhere s)
  rw [he]
  exact not_differentiable

example : ¬ CompleteSpace target := by
  intro h
  exact continued_not_differentiable (enlarged.differentiable_Λ₀ 1)

end MellinDerivative
