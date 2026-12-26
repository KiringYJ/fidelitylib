/-
Copyright (c) 2022 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convolution

/-!
# Differentiability of a convolution of functions

Criteria for a convolution of functions to be differentiable.

## Main Results

* `HasCompactSupport.hasFDerivAt_convolution_right` and
  `HasCompactSupport.hasFDerivAt_convolution_left`: we can compute the total derivative
  of the convolution as a convolution with the total derivative of the right (left) function.
* `HasCompactSupport.contDiff_convolution_right` and
  `HasCompactSupport.contDiff_convolution_left`: the convolution is `𝒞ⁿ` if one of the functions
  is `𝒞ⁿ` with compact support and the other function in locally integrable.

-/

public section
open Set Function Filter MeasureTheory MeasureTheory.Measure TopologicalSpace

open Bornology ContinuousLinearMap Metric Topology
open scoped Pointwise NNReal Filter

universe u𝕜 uG uE uE' uE'' uF uF' uF'' uP

variable {𝕜 : Type u𝕜} {G : Type uG} {E : Type uE} {E' : Type uE'} {F : Type uF}
  {P : Type uP}

variable [NormedAddCommGroup E] [NormedAddCommGroup E']
  [NormedAddCommGroup F] {f f' : G → E} {g g' : G → E'} {x : G} {y : E}

namespace MeasureTheory

open scoped Convolution

section RCLike
variable [RCLike 𝕜]
variable [NormedSpace 𝕜 E]
variable [NormedSpace 𝕜 E']
variable [NormedSpace ℝ F] [NormedSpace 𝕜 F]
variable [SigmaAlgebra G] {μ : Measure G}
variable (L : E →L[𝕜] E' →L[𝕜] F)

variable [NormedAddCommGroup G] [BorelSpace G]

variable [NormedSpace 𝕜 G]

/-- Compute the derivative from the convolution values near the point and the
convolution of the derivative at that point. Neither output space needs completeness. -/
theorem _root_.HasCompactSupport.hasFDerivAt_convolution_right (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : ContDiff 𝕜 1 g) (x₀ : G)
    {u : G → F} {v : G →L[𝕜] F}
    (hu : ∀ᶠ x in 𝓝 x₀, HasConvolutionAt f g x L μ (u x))
    (hv : HasConvolutionAt f (fderiv 𝕜 g) x₀ (L.precompR G) μ v) :
    HasFDerivAt u v x₀ := by
  rcases hcg.eq_zero_or_finiteDimensional 𝕜 hg.continuous with (rfl | fin_dim)
  · have he : fderiv 𝕜 (0 : G → E') = 0 := fderiv_const (0 : E')
    rw [he] at hv
    rw [hv.unique hasConvolutionAt_zero_right]
    exact (hasFDerivAt_const (0 : F) x₀).congr_of_eventuallyEq
      (hu.mono fun _ h ↦ h.unique hasConvolutionAt_zero_right)
  have : ProperSpace G := FiniteDimensional.proper_rclike 𝕜 G
  set L' := L.precompR G
  have h3 : ∀ x t, HasFDerivAt (fun x => g (x - t)) (fderiv 𝕜 g (x - t)) x := fun x t ↦ by
    simpa using!
      (hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const t x))
  let K' := -tsupport (fderiv 𝕜 g) + closedBall x₀ 1
  have hK' : IsCompact K' := (hcg.fderiv 𝕜).isCompact.neg.add (isCompact_closedBall x₀ 1)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x t ↦ L' (f t) (fderiv 𝕜 g (x - t)))
    (ball_mem_nhds _ zero_lt_one) hu hv
  · filter_upwards with t x hx using
      (hcg.fderiv 𝕜).convolution_integrand_bound_right L' (hg.continuous_fderiv one_ne_zero)
        (ball_subset_closedBall hx)
  · rw [integrable_indicator_iff hK'.measurableSet]
    exact ((hf.integrableOn_isCompact hK').norm.const_mul _).mul_const _
  · exact Eventually.of_forall fun t x _ => (L _).hasFDerivAt.comp x (h3 x t)

theorem _root_.HasCompactSupport.hasFDerivAt_convolution_left [IsAddLeftInvariant μ]
    [IsNegInvariant μ] (hcf : HasCompactSupport f) (hf : ContDiff 𝕜 1 f)
    (hg : LocallyIntegrable g μ) (x₀ : G) {u : G → F} {v : G →L[𝕜] F}
    (hu : ∀ᶠ x in 𝓝 x₀, HasConvolutionAt f g x L μ (u x))
    (hv : HasConvolutionAt (fderiv 𝕜 f) g x₀ (L.precompL G) μ v) :
    HasFDerivAt u v x₀ := by
  exact hcf.hasFDerivAt_convolution_right L.flip hg hf x₀
    (hu.mono fun _ h ↦ HasConvolutionAt.flip L h) (HasConvolutionAt.flip _ hv)

end RCLike

section Real

/-! The one-variable case -/

variable [RCLike 𝕜]
variable [NormedSpace 𝕜 E]
variable [NormedSpace 𝕜 E']
variable [NormedSpace ℝ F] [NormedSpace 𝕜 F]
variable {f₀ : 𝕜 → E} {g₀ : 𝕜 → E'}
variable (L : E →L[𝕜] E' →L[𝕜] F)
variable {μ : Measure 𝕜}

theorem _root_.HasCompactSupport.hasDerivAt_convolution_right (hf : LocallyIntegrable f₀ μ)
    (hcg : HasCompactSupport g₀) (hg : ContDiff 𝕜 1 g₀) (x₀ : 𝕜) {u : 𝕜 → F} {v : F}
    (hu : ∀ᶠ x in 𝓝 x₀, HasConvolutionAt f₀ g₀ x L μ (u x))
    (hv : HasConvolutionAt f₀ (deriv g₀) x₀ L μ v) : HasDerivAt u v x₀ := by
  let M : F →L[𝕜] 𝕜 →L[𝕜] F := ContinuousLinearMap.smulRightL 𝕜 𝕜 F 1
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply hcg.hasFDerivAt_convolution_right L hf hg x₀ hu
  refine (hv.continuousSemilinearMap M).congr (ae_of_all _ fun a ↦ ?_)
  apply ContinuousLinearMap.ext_ring
  change (1 : 𝕜) • L (f₀ a) (deriv g₀ (x₀ - a)) = L (f₀ a) (deriv g₀ (x₀ - a))
  exact one_smul _ _

theorem _root_.HasCompactSupport.hasDerivAt_convolution_left
    [IsAddLeftInvariant μ] [IsNegInvariant μ]
    (hcf : HasCompactSupport f₀) (hf : ContDiff 𝕜 1 f₀) (hg : LocallyIntegrable g₀ μ) (x₀ : 𝕜)
    {u : 𝕜 → F} {v : F} (hu : ∀ᶠ x in 𝓝 x₀, HasConvolutionAt f₀ g₀ x L μ (u x))
    (hv : HasConvolutionAt (deriv f₀) g₀ x₀ L μ v) : HasDerivAt u v x₀ := by
  exact hcf.hasDerivAt_convolution_right L.flip hg hf x₀
    (hu.mono fun _ h ↦ HasConvolutionAt.flip L h) (HasConvolutionAt.flip L hv)

end Real

section WithParam

variable [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [SigmaAlgebra G] [NormedAddCommGroup G] [BorelSpace G]
  [NormedSpace 𝕜 G] [NormedAddCommGroup P] [NormedSpace 𝕜 P] {μ : Measure G}
  (L : E →L[𝕜] E' →L[𝕜] F)

/-- The derivative of the convolution `f * g` is given by `f * Dg`, when `f` is locally integrable
and `g` is `C^1` and compactly supported. Version where `g` depends on an additional parameter in an
open subset `s` of a parameter space `P` (and the compact support `k` is independent of the
parameter in `s`). -/
theorem hasFDerivAt_convolution_right_with_param {g : P → G → E'} {s : Set P} {k : Set G}
    (hs : IsOpen s) (hk : IsCompact k) (hgs : ∀ p, ∀ x, p ∈ s → x ∉ k → g p x = 0)
    (hf : LocallyIntegrable f μ) (hg : ContDiffOn 𝕜 1 ↿g (s ×ˢ univ)) (q₀ : P × G)
    (hq₀ : q₀.1 ∈ s) {u : P × G → F} {v : P × G →L[𝕜] F}
    (hu : ∀ᶠ q in 𝓝 q₀, HasConvolutionAt f (g q.1) q.2 L μ (u q))
    (hv : HasConvolutionAt f (fun x : G ↦ fderiv 𝕜 ↿g (q₀.1, x))
      q₀.2 (L.precompR (P × G)) μ v) :
    HasFDerivAt u v q₀ := by
  let g' := fderiv 𝕜 ↿g
  have A' : ∀ q : P × G, q.1 ∈ s → s ×ˢ univ ∈ 𝓝 q := fun q hq ↦ by
    apply (hs.prod isOpen_univ).mem_nhds
    simpa only [mem_prod, mem_univ, and_true] using hq
  -- The derivative of `g` vanishes away from `k`.
  have g'_zero : ∀ p x, p ∈ s → x ∉ k → g' (p, x) = 0 := by
    intro p x hp hx
    refine (hasFDerivAt_zero_of_eventually_const 0 ?_).fderiv
    have M2 : kᶜ ∈ 𝓝 x := hk.isClosed.isOpen_compl.mem_nhds hx
    have M1 : s ∈ 𝓝 p := hs.mem_nhds hp
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod M1 M2]
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    exact hgs p y hp hy
  /- We find a small neighborhood of `{q₀.1} × k` on which the derivative is uniformly bounded. This
    follows from the continuity at all points of the compact set `k`. -/
  obtain ⟨ε, C, εpos, h₀ε, hε⟩ :
      ∃ ε C, 0 < ε ∧ ball q₀.1 ε ⊆ s ∧ ∀ p x, ‖p - q₀.1‖ < ε → ‖g' (p, x)‖ ≤ C := by
    have A : IsCompact ({q₀.1} ×ˢ k) := isCompact_singleton.prod hk
    obtain ⟨t, kt, t_open, ht⟩ : ∃ t, {q₀.1} ×ˢ k ⊆ t ∧ IsOpen t ∧ IsBounded (g' '' t) := by
      have B : ContinuousOn g' (s ×ˢ univ) :=
        hg.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) le_rfl
      apply exists_isOpen_isBounded_image_of_isCompact_of_continuousOn A (hs.prod isOpen_univ) _ B
      simp only [prod_subset_prod_iff, hq₀, singleton_subset_iff, subset_univ, and_self_iff,
        true_or]
    obtain ⟨ε, εpos, hε, h'ε⟩ :
      ∃ ε : ℝ, 0 < ε ∧ thickening ε ({q₀.fst} ×ˢ k) ⊆ t ∧ ball q₀.1 ε ⊆ s := by
      obtain ⟨ε, εpos, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ thickening ε (({q₀.fst} : Set P) ×ˢ k) ⊆ t :=
        A.exists_thickening_subset_open t_open kt
      obtain ⟨δ, δpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ball q₀.1 δ ⊆ s := Metric.isOpen_iff.1 hs _ hq₀
      refine ⟨min ε δ, lt_min εpos δpos, ?_, ?_⟩
      · exact Subset.trans (thickening_mono (min_le_left _ _) _) hε
      · exact Subset.trans (ball_subset_ball (min_le_right _ _)) hδ
    obtain ⟨C, Cpos, hC⟩ : ∃ C, 0 < C ∧ g' '' t ⊆ closedBall 0 C := ht.subset_closedBall_lt 0 0
    refine ⟨ε, C, εpos, h'ε, fun p x hp => ?_⟩
    have hps : p ∈ s := h'ε (mem_ball_iff_norm.2 hp)
    by_cases hx : x ∈ k
    · have H : (p, x) ∈ t := by
        apply hε
        refine mem_thickening_iff.2 ⟨(q₀.1, x), ?_, ?_⟩
        · simp only [hx, singleton_prod, mem_image, Prod.mk_inj, true_and, exists_eq_right]
        · rw [← dist_eq_norm] at hp
          simpa only [Prod.dist_eq, εpos, dist_self, max_lt_iff, and_true] using hp
      have : g' (p, x) ∈ closedBall (0 : P × G →L[𝕜] E') C := hC (mem_image_of_mem _ H)
      rwa [mem_closedBall_zero_iff] at this
    · have : g' (p, x) = 0 := g'_zero _ _ hps hx
      rw [this]
      simpa only [norm_zero] using Cpos.le
  set K' := (-k + {q₀.2} : Set G) with K'_def
  have hK' : IsCompact K' := hk.neg.add isCompact_singleton
  obtain ⟨U, U_open, K'U, hU⟩ : ∃ U, IsOpen U ∧ K' ⊆ U ∧ IntegrableOn f U μ :=
    hf.integrableOn_nhds_isCompact hK'
  obtain ⟨δ, δpos, δε, hδ⟩ : ∃ δ, (0 : ℝ) < δ ∧ δ ≤ ε ∧ K' + ball 0 δ ⊆ U := by
    obtain ⟨V, V_mem, hV⟩ : ∃ V ∈ 𝓝 (0 : G), K' + V ⊆ U :=
      compact_open_separated_add_right hK' U_open K'U
    rcases Metric.mem_nhds_iff.1 V_mem with ⟨δ, δpos, hδ⟩
    refine ⟨min δ ε, lt_min δpos εpos, min_le_right δ ε, ?_⟩
    exact (add_subset_add_left ((ball_subset_ball (min_le_left _ _)).trans hδ)).trans hV
  let := ContinuousLinearMap.hasOpNorm (𝕜 := 𝕜) (𝕜₂ := 𝕜) (E := E)
    (F := (P × G →L[𝕜] E') →L[𝕜] P × G →L[𝕜] F) (σ₁₂ := RingHom.id 𝕜)
  let bound : G → ℝ := indicator U fun t => ‖(L.precompR (P × G))‖ * ‖f t‖ * C
  have I4 : ∀ᵐ a : G ∂μ, ∀ x : P × G, dist x q₀ < δ →
      ‖L.precompR (P × G) (f a) (g' (x.fst, x.snd - a))‖ ≤ bound a := by
    filter_upwards with a x hx
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hx
    have : (-tsupport fun a => g' (x.1, a)) + ball q₀.2 δ ⊆ U := by
      apply Subset.trans _ hδ
      rw [K'_def, add_assoc]
      apply add_subset_add
      · rw [neg_subset_neg]
        refine closure_minimal (support_subset_iff'.2 fun z hz => ?_) hk.isClosed
        apply g'_zero x.1 z (h₀ε _) hz
        rw [mem_ball_iff_norm]
        exact ((le_max_left _ _).trans_lt hx).trans_le δε
      · simp only [add_ball, thickening_singleton, zero_vadd, subset_rfl]
    apply convolution_integrand_bound_right_of_le_of_subset _ _ _ this
    · intro y
      exact hε _ _ (((le_max_left _ _).trans_lt hx).trans_le δε)
    · rw [mem_ball_iff_norm]
      exact (le_max_right _ _).trans_lt hx
  have I5 : Integrable bound μ := by
    rw [integrable_indicator_iff U_open.measurableSet]
    exact (hU.norm.const_mul _).mul_const _
  have I6 : ∀ᵐ a : G ∂μ, ∀ x : P × G, dist x q₀ < δ →
      HasFDerivAt (fun x : P × G => L (f a) (g x.1 (x.2 - a)))
        ((L (f a)).comp (g' (x.fst, x.snd - a))) x := by
    filter_upwards with a x hx
    have N : s ×ˢ univ ∈ 𝓝 (x.1, x.2 - a) := by
      apply A'
      apply h₀ε
      rw [Prod.dist_eq] at hx
      exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hx) δε
    have Z := ((hg.differentiableOn one_ne_zero).differentiableAt N).hasFDerivAt
    have Z' :
        HasFDerivAt (fun x : P × G => (x.1, x.2 - a)) (ContinuousLinearMap.id 𝕜 (P × G)) x := by
      have : (fun x : P × G => (x.1, x.2 - a)) = _root_.id - fun x => (0, a) := by
        ext x <;> simp only [Pi.sub_apply, _root_.id, Prod.fst_sub, sub_zero, Prod.snd_sub]
      rw [this]
      exact (hasFDerivAt_id x).sub_const (0, a)
    have hL : HasFDerivAt (fun y : E' ↦ L (f a) y) (L (f a)) (g x.1 (x.2 - a)) :=
      (L (f a)).hasFDerivAt
    have hcomp := hL.comp (D' := E') (f := fun q : P × G ↦ g q.1 (q.2 - a)) x
      (Z.comp (D' := P × G) (f := fun q : P × G ↦ (q.1, q.2 - a)) x Z')
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun q a ↦ (L (f a)).comp (g' (q.1, q.2 - a)))
    (ball_mem_nhds _ δpos) hu hv I4 I5 I6

/-- The smoothness induction with output universes large enough for iterated derivatives. -/
private theorem contDiffOn_convolution_right_with_param_aux
    {E' : Type max uG uP uE'} {F : Type max uG uP uF}
    [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedSpace 𝕜 E']
    [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : G → E}
    {n : ℕ∞} (L : E →L[𝕜] E' →L[𝕜] F) {g : P → G → E'} {s : Set P} {k : Set G}
    (hs : IsOpen s) (hk : IsCompact k) (hgs : ∀ p, ∀ x, p ∈ s → x ∉ k → g p x = 0)
    (hf : LocallyIntegrable f μ) (hg : ContDiffOn 𝕜 n ↿g (s ×ˢ univ))
    {u : P × G → F} (hu : ∀ q ∈ s ×ˢ (univ : Set G), HasConvolutionAt f (g q.1) q.2 L μ (u q)) :
    ContDiffOn 𝕜 n u (s ×ˢ univ) := by
  induction n using ENat.nat_induction generalizing g E' F with
  | zero =>
    rw [WithTop.coe_zero, contDiffOn_zero] at hg ⊢
    exact continuousOn_convolution_right_with_param L hk hgs hf hg hu
  | succ n ih =>
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, WithTop.coe_add,
      WithTop.coe_natCast, WithTop.coe_one] at hg ⊢
    let g' := fderiv 𝕜 (uncurry g)
    have hgs' : ∀ (p : P) (x : G), p ∈ s → x ∉ k → g' (p, x) = 0 := by
      intro p x hp hx
      apply (hasFDerivAt_zero_of_eventually_const (0 : E') _).fderiv
      have h₁ : s ∈ 𝓝 p := hs.mem_nhds hp
      have h₂ : kᶜ ∈ 𝓝 x := hk.isClosed.isOpen_compl.mem_nhds hx
      rw [nhds_prod_eq]
      filter_upwards [prod_mem_prod h₁ h₂]
      rintro ⟨p, y⟩ ⟨hp, hy⟩
      exact hgs p y hp hy
    have hs' := hs.prod (@isOpen_univ G _)
    have hg₁ := hg.one_of_succ
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hs'] at hg ⊢
    have hex (q : P × G) (hq : q ∈ s ×ˢ (univ : Set G)) : ∃ z,
        HasConvolutionAt f (fun x ↦ g' (q.1, x)) q.2 (L.precompR (P × G)) μ z := by
      have hcg : HasCompactSupport (fun x ↦ g' (q.1, x)) :=
        HasCompactSupport.intro hk fun x hx ↦ hgs' q.1 x hq.1 hx
      have hcont : Continuous (fun x ↦ g' (q.1, x)) :=
        hg.2.2.continuousOn.comp_continuous (.prodMk_right _)
          (fun _ ↦ ⟨hq.1, mem_univ _⟩)
      exact hcg.convolutionExists_right (L.precompR (P × G)) hf hcont q.2
    choose! du hdu using hex
    have A (q : P × G) (hq : q ∈ s ×ˢ (univ : Set G)) : HasFDerivAt u (du q) q :=
      hasFDerivAt_convolution_right_with_param L hs hk hgs hf hg₁ q hq.1
        (mem_of_superset (hs'.mem_nhds hq) hu) (hdu q hq)
    refine ⟨fun q hq ↦ (A q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hcont : ContDiffOn 𝕜 n du (s ×ˢ univ) := by
      apply ih (L.precompR (P × G) :) hgs' _ hdu
      exact hg.2.2
    exact hcont.congr fun q hq ↦ (A q hq).fderiv
  | top ih =>
    rw [contDiffOn_infty] at hg ⊢
    exact fun n ↦ ih n L hgs (hg n) hu

/-- A represented convolution family is smooth on every open set of parameters where the
right factors are jointly smooth and have a common compact support. -/
theorem contDiffOn_convolution_right_with_param [CompleteSpace F] {f : G → E} {n : ℕ∞}
    (L : E →L[𝕜] E' →L[𝕜] F) {g : P → G → E'} {s : Set P} {k : Set G}
    (hs : IsOpen s) (hk : IsCompact k) (hgs : ∀ p, ∀ x, p ∈ s → x ∉ k → g p x = 0)
    (hf : LocallyIntegrable f μ) (hg : ContDiffOn 𝕜 n ↿g (s ×ˢ univ))
    {u : P × G → F} (hu : ∀ q ∈ s ×ˢ (univ : Set G), HasConvolutionAt f (g q.1) q.2 L μ (u q)) :
    ContDiffOn 𝕜 n u (s ×ˢ univ) := by
  let eE' : Type max uG uP uE' := ULift.{max uG uP} E'
  let eF : Type max uG uP uF := ULift.{max uG uP} F
  let isoE' : eE' ≃L[𝕜] E' := ContinuousLinearEquiv.ulift
  let isoF : eF ≃L[𝕜] F := ContinuousLinearEquiv.ulift
  let eg : P → G → eE' := fun p x ↦ isoE'.symm (g p x)
  let eL := ContinuousLinearMap.comp
    ((ContinuousLinearEquiv.arrowCongr isoE' isoF).symm : (E' →L[𝕜] F) →L[𝕜] eE' →L[𝕜] eF) L
  have hcont : ContDiffOn 𝕜 n (isoF.symm ∘ u) (s ×ˢ univ) := by
    refine contDiffOn_convolution_right_with_param_aux.{u𝕜, uG, uE, uE', uF, uP}
      (g := eg) eL hs hk ?_ hf ?_ ?_
    · intro p x hp hx
      simp only [eg, ContinuousLinearEquiv.map_eq_zero_iff]
      exact hgs p x hp hx
    · exact isoE'.symm.contDiff.comp_contDiffOn hg
    · intro q hq
      exact (hu q hq).continuousSemilinearMap (isoF.symm : F →L[𝕜] eF)
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    isoF.contDiff.comp_contDiffOn hcont

theorem contDiffOn_convolution_right_with_param_comp [CompleteSpace F] {n : ℕ∞}
    (L : E →L[𝕜] E' →L[𝕜] F) {s : Set P} {v : P → G} (hv : ContDiffOn 𝕜 n v s)
    {f : G → E} {g : P → G → E'} {k : Set G} (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p, ∀ x, p ∈ s → x ∉ k → g p x = 0) (hf : LocallyIntegrable f μ)
    (hg : ContDiffOn 𝕜 n ↿g (s ×ˢ univ)) {u : P → F}
    (hu : ∀ p ∈ s, HasConvolutionAt f (g p) (v p) L μ (u p)) : ContDiffOn 𝕜 n u s := by
  have hex (q : P × G) (hq : q ∈ s ×ˢ (univ : Set G)) :
      ∃ z, HasConvolutionAt f (g q.1) q.2 L μ z := by
    have hcg : HasCompactSupport (g q.1) := HasCompactSupport.intro hk fun x hx ↦ hgs _ _ hq.1 hx
    have hcont : Continuous (g q.1) := hg.continuousOn.comp_continuous (.prodMk_right _)
      (fun _ ↦ ⟨hq.1, mem_univ _⟩)
    exact hcg.convolutionExists_right L hf hcont q.2
  choose! U hU using hex
  have hcont := contDiffOn_convolution_right_with_param L hs hk hgs hf hg hU
  apply (hcont.comp (contDiffOn_id.prodMk hv) (fun _ hx ↦ ⟨hx, mem_univ _⟩)).congr
  exact fun p hp ↦ (hu p hp).unique (hU (p, v p) ⟨hp, mem_univ _⟩)

theorem contDiffOn_convolution_left_with_param [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [CompleteSpace F] (L : E' →L[𝕜] E →L[𝕜] F) {f : G → E} {n : ℕ∞} {g : P → G → E'}
    {s : Set P} {k : Set G} (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p, ∀ x, p ∈ s → x ∉ k → g p x = 0) (hf : LocallyIntegrable f μ)
    (hg : ContDiffOn 𝕜 n ↿g (s ×ˢ univ)) {u : P × G → F}
    (hu : ∀ q ∈ s ×ˢ (univ : Set G), HasConvolutionAt (g q.1) f q.2 L μ (u q)) :
    ContDiffOn 𝕜 n u (s ×ˢ univ) :=
  contDiffOn_convolution_right_with_param L.flip hs hk hgs hf hg
    (fun q hq ↦ HasConvolutionAt.flip L (hu q hq))

theorem contDiffOn_convolution_left_with_param_comp [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [CompleteSpace F] (L : E' →L[𝕜] E →L[𝕜] F) {s : Set P} {n : ℕ∞} {v : P → G}
    (hv : ContDiffOn 𝕜 n v s) {f : G → E} {g : P → G → E'} {k : Set G}
    (hs : IsOpen s) (hk : IsCompact k) (hgs : ∀ p, ∀ x, p ∈ s → x ∉ k → g p x = 0)
    (hf : LocallyIntegrable f μ) (hg : ContDiffOn 𝕜 n ↿g (s ×ˢ univ)) {u : P → F}
    (hu : ∀ p ∈ s, HasConvolutionAt (g p) f (v p) L μ (u p)) : ContDiffOn 𝕜 n u s :=
  contDiffOn_convolution_right_with_param_comp L.flip hv hs hk hgs hf hg
    (fun p hp ↦ HasConvolutionAt.flip L (hu p hp))

theorem _root_.HasCompactSupport.contDiff_convolution_right [CompleteSpace F] {n : ℕ∞}
    (hcg : HasCompactSupport g) (hf : LocallyIntegrable f μ) (hg : ContDiff 𝕜 n g)
    {u : G → F} (hu : ∀ x, HasConvolutionAt f g x L μ (u x)) : ContDiff 𝕜 n u := by
  rcases exists_compact_iff_hasCompactSupport.2 hcg with ⟨k, hk, h'k⟩
  rw [← contDiffOn_univ]
  exact contDiffOn_convolution_right_with_param_comp L contDiffOn_id isOpen_univ hk
    (g := fun _ : G ↦ g) (fun _ x _ hx ↦ h'k x hx) hf (hg.comp contDiff_snd).contDiffOn
    (fun p _ ↦ hu p)

theorem _root_.HasCompactSupport.contDiff_convolution_left [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [CompleteSpace F] {n : ℕ∞} (hcf : HasCompactSupport f) (hf : ContDiff 𝕜 n f)
    (hg : LocallyIntegrable g μ) {u : G → F} (hu : ∀ x, HasConvolutionAt f g x L μ (u x)) :
    ContDiff 𝕜 n u :=
  hcf.contDiff_convolution_right L.flip hg hf (fun x ↦ HasConvolutionAt.flip L (hu x))

end WithParam

end MeasureTheory
