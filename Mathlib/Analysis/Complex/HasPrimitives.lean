/-
Copyright (c) 2024 Ian Jauslin and Alex Kontorovich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ian Jauslin, Alex Kontorovich, Oliver Nash
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex

/-!
# Primitives of Holomorphic Functions

In this file, we give conditions under which holomorphic functions have primitives. The main goal
is to prove that holomorphic functions on simply connected domains have primitives. As a first step,
we prove that holomorphic functions on disks have primitives. The approach is based on Morera's
theorem, that a continuous function (on a disk) whose integral round a rectangle vanishes on all
rectangles contained in the disk has a primitive. (Coupled with the fact that holomorphic functions
satisfy this property.) To prove Morera's theorem, we first define the `Complex.wedgeIntegral`,
which is the integral of a function over a "wedge" (a horizontal segment followed by a vertical
segment in the disk), and compute its derivative.

## Main results

* `Complex.IsConservativeOn.isExactOn_ball`: **Morera's Theorem**: On a disk, a continuous function
  whose integrals on rectangles vanish, has primitives.
* `DifferentiableOn.isExactOn_ball`: On a disk, a holomorphic function has primitives.

TODO: Extend to holomorphic functions on simply connected domains.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set

open scoped Topology Interval

namespace Complex

section AuxiliaryLemmata

variable {c z : ℂ} {r x y : ℝ}

private lemma re_add_im_mul_mem_ball (hz : z ∈ ball c r) :
    z.re + c.im * I ∈ ball c r := by
  suffices dist (z.re + c.im * I) c ≤ dist z c from lt_of_le_of_lt this hz
  rw [dist_eq_re_im, dist_eq_re_im, Real.le_sqrt (by positivity) (by positivity),
    Real.sq_sqrt (by positivity)]
  simp [sq_nonneg _]

private lemma mem_closedBall_re_aux (hw : z ∈ closedBall c r) (hx : x ∈ Ι c.re z.re) :
    x + c.im * I ∈ closedBall c r := by
  refine le_trans ?_ (mem_closedBall.mp hw)
  rw [dist_eq_re_im, dist_eq_re_im, Real.le_sqrt (by positivity) (by positivity),
    Real.sq_sqrt (by positivity)]
  suffices (x - c.re) ^ 2 ≤ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 by simpa
  cases mem_uIoc.mp hx <;> nlinarith [sq_nonneg (z.im - c.im)]

private lemma mem_closedBall_aux (z_in_ball : z ∈ closedBall c r) (y_in_I : y ∈ Ι c.im z.im) :
    z.re + y * I ∈ closedBall c r := by
  refine le_trans ?_ (mem_closedBall.mp z_in_ball)
  rw [dist_eq_re_im, dist_eq_re_im, Real.le_sqrt (by positivity) (by positivity),
    Real.sq_sqrt (by positivity)]
  suffices (y - c.im) ^ 2 ≤ (z.im - c.im) ^ 2 by simpa
  cases mem_uIoc.mp y_in_I <;> nlinarith

private lemma mem_ball_of_map_re_aux {a₁ a₂ b : ℝ} (ha₁ : a₁ + b * I ∈ ball c r)
    (ha₂ : a₂ + b * I ∈ ball c r) : (fun (x : ℝ) ↦ x + b * I) '' [[a₁, a₂]] ⊆ ball c r := by
  convert Convex.rectangle_subset (convex_ball c r) ha₁ ha₂ ?_ ?_ <;>
  simp [horizontalSegment_eq a₁ a₂ b, ha₁, ha₂, Rectangle]

private lemma mem_ball_of_map_im_aux₁ {a b₁ b₂ : ℝ} (hb₁ : a + b₁ * I ∈ ball c r)
    (hb₂ : a + b₂ * I ∈ ball c r) : (fun (y : ℝ) ↦ a + y * I) '' [[b₁, b₂]] ⊆ ball c r := by
  convert Convex.rectangle_subset (convex_ball c r) hb₁ hb₂ ?_ ?_ <;>
  simp [verticalSegment_eq a b₁ b₂, hb₁, hb₂, Rectangle]

end AuxiliaryLemmata

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open UniformSpace (Completion)

/-- The sum of the two oriented integrals in the completion is the image of `v`. The sum
may belong to the original target even if neither leg has a value there separately. -/
def HasWedgeIntegral (z w : ℂ) (f : ℂ → E) (v : E) : Prop :=
  ∃ a b : Completion E,
    HasIntervalIntegral (fun x ↦ (f (x + z.im * I) : Completion E)) a volume z.re w.re ∧
    HasIntervalIntegral (fun y ↦ (f (w.re + y * I) : Completion E)) b volume z.im w.im ∧
    a + I • b = (v : Completion E)

theorem HasWedgeIntegral.unique {z w : ℂ} {f : ℂ → E} {u v : E}
    (hu : HasWedgeIntegral z w f u) (hv : HasWedgeIntegral z w f v) : u = v := by
  obtain ⟨a, b, ha, hb, he⟩ := hu
  obtain ⟨a', b', ha', hb', he'⟩ := hv
  apply UniformSpace.Completion.coe_injective E
  rw [← he, ← he', ha.unique ha', hb.unique hb']

theorem hasWedgeIntegral_of_hasIntervalIntegral {z w : ℂ} {f : ℂ → E} {u v : E}
    (hu : HasIntervalIntegral (fun x ↦ f (x + z.im * I)) u volume z.re w.re)
    (hv : HasIntervalIntegral (fun y ↦ f (w.re + y * I)) v volume z.im w.im) :
    HasWedgeIntegral z w f (u + I • v) := by
  let T : E →L[ℝ] Completion E := UniformSpace.Completion.toComplL
  exact ⟨T u, T v, hu.continuousLinearMap T, hv.continuousLinearMap T, by
    rw [UniformSpace.Completion.coe_add, UniformSpace.Completion.coe_smul]; rfl⟩

/-- The wedge integral travels horizontally from `z` and then vertically to `w`. -/
def wedgeIntegral (z w : ℂ) (f : ℂ → E) (h : ∃ v, HasWedgeIntegral z w f v) : E :=
  h.choose

theorem HasWedgeIntegral.wedgeIntegral_eq {z w : ℂ} {f : ℂ → E} {v : E}
    (hv : HasWedgeIntegral z w f v) : wedgeIntegral z w f ⟨v, hv⟩ = v :=
  (show ∃ v, HasWedgeIntegral z w f v from ⟨v, hv⟩).choose_spec.unique hv

lemma wedgeIntegral_add_wedgeIntegral_eq {z w : ℂ} {f : ℂ → E} {u v : E}
    (hu : HasWedgeIntegral z w f u) (hv : HasWedgeIntegral w z f v)
    {a b c d : Completion E}
    (ha : HasIntervalIntegral (fun x ↦ (f (x + z.im * I) : Completion E)) a volume z.re w.re)
    (hb : HasIntervalIntegral (fun x ↦ (f (x + w.im * I) : Completion E)) b volume z.re w.re)
    (hc : HasIntervalIntegral (fun y ↦ (f (w.re + y * I) : Completion E)) c volume z.im w.im)
    (hd : HasIntervalIntegral (fun y ↦ (f (z.re + y * I) : Completion E)) d volume z.im w.im) :
    ((u + v : E) : Completion E) = a - b + I • c - I • d := by
  obtain ⟨_, _, hx, hy, he⟩ := hu
  obtain ⟨_, _, hx', hy', he'⟩ := hv
  rw [UniformSpace.Completion.coe_add, ← he, ← he', hx.unique ha, hy.unique hc,
    hx'.unique hb.symm, hy'.unique hd.symm, smul_neg]
  abel

/-- A conservative function has zero integral on every rectangular boundary in `U`.
The individual edges may have values only in the completion. -/
def IsConservativeOn (f : ℂ → E) (U : Set ℂ) : Prop :=
  ∀ z w, Rectangle z w ⊆ U → ∃ a b c d : Completion E,
    HasIntervalIntegral (fun x ↦ (f (x + z.im * I) : Completion E)) a volume z.re w.re ∧
    HasIntervalIntegral (fun x ↦ (f (x + w.im * I) : Completion E)) b volume z.re w.re ∧
    HasIntervalIntegral (fun y ↦ (f (w.re + y * I) : Completion E)) c volume z.im w.im ∧
    HasIntervalIntegral (fun y ↦ (f (z.re + y * I) : Completion E)) d volume z.im w.im ∧
    a - b + I • c - I • d = 0

/-- A function `f` `IsExactOn` in `U` if it is the complex derivative of a function on `U`.

In complex variable theory, this is also referred to as "having a primitive". -/
def IsExactOn (f : ℂ → E) (U : Set ℂ) : Prop :=
  ∃ g, ∀ z ∈ U, HasDerivAt g (f z) z

lemma IsExactOn.with_val_at {f : ℂ → E} {s : Set ℂ} (h : IsExactOn f s) (x₀ : ℂ) (y : E) :
    ∃ g, g x₀ = y ∧ ∀ x ∈ s, HasDerivAt g (f x) x := by
  obtain ⟨η, hη⟩ := h
  use fun z ↦ η z - η x₀ + y, by simp, by simpa using hη

variable {c : ℂ} {r : ℝ} {f : ℂ → E}

lemma IsConservativeOn.mono {U V : Set ℂ} (h : U ⊆ V) (hf : IsConservativeOn f V) :
    IsConservativeOn f U :=
  fun z w hzw ↦ hf z w (hzw.trans h)

theorem _root_.DifferentiableOn.isConservativeOn {U : Set ℂ} (hf : DifferentiableOn ℂ f U) :
    IsConservativeOn f U := by
  rintro z w hzw
  let T : E →L[ℂ] Completion E := UniformSpace.Completion.toComplL
  have hd : DifferentiableOn ℂ (T ∘ f) (Rectangle z w) :=
    T.differentiable.comp_differentiableOn (hf.mono hzw)
  have hx {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
      IntervalIntegralExists (fun x ↦ T (f (x + y * I))) volume z.re w.re := by
    apply IntervalIntegrable.intervalIntegralExists
    refine ContinuousOn.intervalIntegrable
      (hd.continuousOn.comp (f := fun x : ℝ ↦ x + y * I) (by fun_prop) fun x h ↦ ?_)
    simpa [Rectangle, mem_reProdIm] using And.intro h hy
  have hy {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
      IntervalIntegralExists (fun y ↦ T (f (x + y * I))) volume z.im w.im := by
    apply IntervalIntegrable.intervalIntegralExists
    refine ContinuousOn.intervalIntegrable
      (hd.continuousOn.comp (f := fun y : ℝ ↦ x + y * I) (by fun_prop) fun y h ↦ ?_)
    simpa [Rectangle, mem_reProdIm] using And.intro hx h
  obtain ⟨a, ha⟩ := hx left_mem_uIcc
  obtain ⟨b, hb⟩ := hx right_mem_uIcc
  obtain ⟨u, hu⟩ := hy right_mem_uIcc
  obtain ⟨v, hv⟩ := hy left_mem_uIcc
  exact ⟨a, b, u, v, ha, hb, hu, hv,
    integral_boundary_rect_eq_zero_of_differentiableOn _ z w hd ha hb hu hv⟩

variable [CompleteSpace E]

lemma IsExactOn.differentiableOn {U : Set ℂ} (hU : IsOpen U) (hf : IsExactOn f U) :
    DifferentiableOn ℂ f U := by
  obtain ⟨g, hg⟩ := hf
  have hg' : DifferentiableOn ℂ g U := fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt
  exact (differentiableOn_congr <| fun z hz ↦ (hg z hz).deriv).mp <| hg'.deriv hU

section ContinuousOnBall

variable (f_cont : ContinuousOn f (ball c r)) {z : ℂ} (hz : z ∈ ball c r)
include f_cont hz

private theorem exists_hasWedgeIntegral : ∃ v, HasWedgeIntegral c z f v := by
  have hz' := re_add_im_mul_mem_ball hz
  have hx : c.re + c.im * I ∈ ball c r := by simpa using mem_ball_self (x := c) (pos_of_mem_ball hz)
  have hy : z.re + z.im * I ∈ ball c r := by simpa using hz
  have hi : IntervalIntegrable (fun x ↦ f (x + c.im * I)) volume c.re z.re :=
    ((f_cont.mono (mem_ball_of_map_re_aux hx hz')).comp (by fun_prop)
      (mapsTo_image _ _)).intervalIntegrable
  have hj : IntervalIntegrable (fun y ↦ f (z.re + y * I)) volume c.im z.im :=
    ((f_cont.mono (mem_ball_of_map_im_aux₁ hz' hy)).comp (by fun_prop)
      (mapsTo_image _ _)).intervalIntegrable
  exact ⟨_, hasWedgeIntegral_of_hasIntervalIntegral hi.hasIntervalIntegral hj.hasIntervalIntegral⟩

omit f_cont [CompleteSpace E] in
/-- If a function `f` `IsConservativeOn` on a disk of center `c`, then for points `z` in this disk,
the wedge integral from `c` to `z` is additive under a detour through a nearby point `w`. -/
lemma IsConservativeOn.eventually_nhds_wedgeIntegral_sub_wedgeIntegral
    (hf : IsConservativeOn f (ball c r))
    {g : ℂ → E} (hg : ∀ w ∈ ball c r, HasWedgeIntegral c w f (g w)) :
    ∀ᶠ w in 𝓝 z, HasWedgeIntegral z w f (g w - g z) := by
  refine eventually_nhds_iff_ball.mpr ⟨r - dist z c, by simpa using hz, fun w w_in_z_ball ↦ ?_⟩
  have z_ball : ball z (r - dist z c) ⊆ ball c r := ball_subset_ball' (by simp)
  have w_mem : w ∈ ball c r := mem_of_subset_of_mem z_ball w_in_z_ball
  have wzInBall : w.re + z.im * I ∈ ball c r :=
    mem_of_subset_of_mem z_ball (re_add_im_mul_mem_ball w_in_z_ball)
  have wcInBall : w.re + c.im * I ∈ ball c r := re_add_im_mul_mem_ball w_mem
  have hU : Rectangle (z.re + c.im * I) (w.re + z.im * I) ⊆ ball c r :=
    (convex_ball c r).rectangle_subset (re_add_im_mul_mem_ball hz) wzInBall
      (by simpa using hz) (by simpa using wcInBall)
  obtain ⟨a, b, d, e, ha, hb, hd, he, h⟩ := hf _ _ hU
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, add_zero, zero_add, sub_zero] at ha hb hd he
  obtain ⟨u, v, hu, hv, huv⟩ := hg w w_mem
  obtain ⟨p, q, hp, hq, hpq⟩ := hg z hz
  refine ⟨b, -d + v, hb, hd.symm.trans hv, ?_⟩
  rw [UniformSpace.Completion.coe_sub, ← huv, ← hpq, hu.unique (hp.trans ha), hq.unique he,
    smul_add, smul_neg]
  linear_combination (norm := abel) -h

omit f_cont hz [CompleteSpace E] in
private lemma norm_sub_intervalIntegral_const_le {a b ε : ℝ} {u v : Completion E}
    {p : ℝ → Completion E} (h : HasIntervalIntegral p u volume a b)
    (hp : ∀ t ∈ Ι a b, ‖p t - v‖ ≤ ε) :
    ‖u - (b - a) • v‖ ≤ ε * |b - a| := by
  have hc : HasIntervalIntegral (fun _ ↦ v) ((b - a) • v) volume a b := by
    simpa only [intervalIntegral.integral_const] using hasIntervalIntegral_intervalIntegral
      (hasIntervalIntegral_const (μ := volume) (a := a) (b := b) v).intervalIntegralExists
  rw [← (h.sub hc).intervalIntegral_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := p - fun _ ↦ v) hp _

omit [CompleteSpace E] in
/-- A function giving the wedge integrals from the center of the disk has derivative `f z`
at every interior point. -/
theorem IsConservativeOn.hasDerivAt_wedgeIntegral (h : IsConservativeOn f (ball c r))
    {g : ℂ → E} (hg : ∀ w ∈ ball c r, HasWedgeIntegral c w f (g w)) :
    HasDerivAt g (f z) z := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim := (f_cont.continuousAt (isOpen_ball.mem_nhds hz)).eventually
    (closedBall_mem_nhds (f z) (half_pos hε))
  rw [Metric.nhds_basis_closedBall.eventually_iff] at hlim
  obtain ⟨δ, hδ, hsmall⟩ := hlim
  filter_upwards [h.eventually_nhds_wedgeIntegral_sub_wedgeIntegral hz hg,
    closedBall_mem_nhds z hδ] with w hw hwδ
  obtain ⟨u, v, hu, hv, he⟩ := hw
  let y : Completion E := f z
  have hnorm {x : ℂ} (hx : x ∈ closedBall z δ) : ‖(f x : Completion E) - y‖ ≤ ε / 2 := by
    rw [show y = (f z : Completion E) from rfl, ← UniformSpace.Completion.coe_sub,
      UniformSpace.Completion.norm_coe, ← dist_eq_norm]
    exact hsmall hx
  have h₁ := norm_sub_intervalIntegral_const_le hu
    (fun _ hx ↦ hnorm (mem_closedBall_re_aux hwδ hx))
  have h₂ := norm_sub_intervalIntegral_const_le hv
    (fun _ hx ↦ hnorm (mem_closedBall_aux hwδ hx))
  change ‖g w - g z - (w - z) • f z‖ ≤ ε * ‖w - z‖
  rw [← UniformSpace.Completion.norm_coe, UniformSpace.Completion.coe_sub, ← he,
    UniformSpace.Completion.coe_smul]
  have hs : (w - z) • y = (w.re - z.re) • y + I • (w.im - z.im) • y := by
    rw [← Complex.coe_smul, ← Complex.coe_smul (w.im - z.im), smul_smul, mul_comm I, ← add_smul]
    congr 1
    exact (re_add_im (w - z)).symm
  change ‖u + I • v - (w - z) • y‖ ≤ _
  rw [hs, add_sub_add_comm, ← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_I, one_mul]
  have hr : |w.re - z.re| ≤ ‖w - z‖ := abs_re_le_norm (w - z)
  have hi : |w.im - z.im| ≤ ‖w - z‖ := abs_im_le_norm (w - z)
  exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hr (half_pos hε).le))
    (h₂.trans (mul_le_mul_of_nonneg_left hi (half_pos hε).le))).trans_eq (by ring)

end ContinuousOnBall

/-- **Morera's theorem for a disk** On a disk, a continuous function whose integrals on rectangles
  vanish, has primitives. -/
theorem IsConservativeOn.isExactOn_ball (hf' : ContinuousOn f (ball c r))
    (hf : IsConservativeOn f (ball c r)) :
    IsExactOn f (ball c r) := by
  have hi : ∀ z ∈ ball c r, ∃ v, HasWedgeIntegral c z f v :=
    fun _ hz ↦ exists_hasWedgeIntegral hf' hz
  choose! g hg using hi
  exact ⟨g, fun _ hz ↦ hf.hasDerivAt_wedgeIntegral hf' hz hg⟩

theorem isConservativeOn_and_continuousOn_iff_isDifferentiableOn
    {U : Set ℂ} (hU : IsOpen U) :
    IsConservativeOn f U ∧ ContinuousOn f U ↔ DifferentiableOn ℂ f U := by
  refine ⟨fun ⟨hf, hf'⟩ z hz ↦ ?_, fun hf ↦ ⟨hf.isConservativeOn, hf.continuousOn⟩⟩
  obtain ⟨r, h₀, h₁⟩ : ∃ r > 0, ball z r ⊆ U := Metric.isOpen_iff.mp hU z hz
  have : DifferentiableOn ℂ f (ball z r) :=
    (IsConservativeOn.isExactOn_ball (hf'.mono h₁) (hf.mono h₁)).differentiableOn isOpen_ball
  apply (this z (mem_ball_self h₀)).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin.mpr ⟨ball z r, isOpen_ball, mem_ball_self h₀, inter_subset_left⟩

/-- **Morera's theorem for a disk** On a disk, a holomorphic function has primitives. -/
theorem _root_.DifferentiableOn.isExactOn_ball (hf : DifferentiableOn ℂ f (ball c r)) :
    IsExactOn f (ball c r) :=
  hf.isConservativeOn.isExactOn_ball hf.continuousOn

/--
**Morera's theorem for the complex plane** A continuous function on `ℂ` whose integrals on
rectangles vanish, has primitives.
-/
theorem IsConservativeOn.isExactOn_univ (h₁ : Continuous f) (h₂ : IsConservativeOn f univ) :
    IsExactOn f univ := by
  have hi : ∀ z : ℂ, ∃ v, HasWedgeIntegral 0 z f v := fun z ↦
    exists_hasWedgeIntegral (r := ‖z‖ + 1) h₁.continuousOn (by simp)
  choose g hg using hi
  refine ⟨g, fun z _ ↦ ?_⟩
  have h₃ : IsConservativeOn f (ball 0 (‖z‖ + 1)) := h₂.mono (subset_univ _)
  exact h₃.hasDerivAt_wedgeIntegral h₁.continuousOn (by simp) (fun w _ ↦ hg w)

/--
**Morera's theorem for the complex plane** A holomorphic function on `ℂ` has
primitives.
-/
theorem _root_.Differentiable.isExactOn_univ (hf : Differentiable ℂ f) : IsExactOn f univ := by
  apply IsConservativeOn.isExactOn_univ hf.continuous
    ((isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_univ).2 hf.differentiableOn).1

end Complex
