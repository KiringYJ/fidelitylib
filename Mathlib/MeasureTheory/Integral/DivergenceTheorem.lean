/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Fubini
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Divergence theorem for Bochner integral

In this file we prove the Divergence theorem for Bochner integral on a box in
`ℝⁿ⁺¹ = Fin (n + 1) → ℝ`. More precisely, we prove the following theorem.

Let `E` be a normed space. If `f : ℝⁿ⁺¹ → Eⁿ⁺¹` is
continuous on a rectangular box `[a, b] : Set ℝⁿ⁺¹`, `a ≤ b`, differentiable on its interior with
derivative `f' : ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] Eⁿ⁺¹`, and the divergence `fun x ↦ ∑ i, f' x eᵢ i`
is integrable on `[a, b]`, where `eᵢ = Pi.single i 1` is the `i`-th basis vector,
then its integral is equal to the sum of integrals of `f` over the faces of `[a, b]`,
taken with appropriate signs. Moreover, the same
is true if the function is not differentiable at countably many points of the interior of `[a, b]`.

Once we prove the general theorem, we deduce corollaries for functions `ℝ → E` and pairs of
functions `(ℝ × ℝ) → E`.

## Notation

We use the following local notation to make the statement more readable. Note that the documentation
website shows the actual terms, not those abbreviated using local notations.

* `ℝⁿ`, `ℝⁿ⁺¹`, `Eⁿ⁺¹`: `Fin n → ℝ`, `Fin (n + 1) → ℝ`, `Fin (n + 1) → E`;
* `face i`: the `i`-th face of the box `[a, b]` as a closed segment in `ℝⁿ`, namely
  `[a ∘ Fin.succAbove i, b ∘ Fin.succAbove i]`;
* `e i` : `i`-th basis vector `Pi.single i 1`;
* `frontFace i`, `backFace i`: embeddings `ℝⁿ → ℝⁿ⁺¹` corresponding to the front face
  `{x | x i = b i}` and back face `{x | x i = a i}` of the box `[a, b]`, respectively.
  They are given by `Fin.insertNth i (b i)` and `Fin.insertNth i (a i)`.

## TODO

* Add a version that assumes existence and integrability of partial derivatives.

## Tags

divergence theorem, Bochner integral
-/

public section


open Set Finset TopologicalSpace Function BoxIntegral MeasureTheory Filter

open scoped Topology Interval

universe u

namespace MeasureTheory

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {n : ℕ}

local macro:arg t:term:max noWs "ⁿ" : term => `(Fin n → $t)

local macro:arg t:term:max noWs "ⁿ⁺¹" : term => `(Fin (n + 1) → $t)

local notation "e " i => Pi.single i 1

section

/-!
### Divergence theorem for functions on `ℝⁿ⁺¹ = Fin (n + 1) → ℝ`.

In this section we use the divergence theorem for a Henstock-Kurzweil-like integral
`BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt` to prove the divergence
theorem for Bochner integral. The divergence theorem for Bochner integral
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` assumes that the function
itself is continuous on a closed box, differentiable at all but countably many points of its
interior, and the divergence is integrable on the box.

This statement differs from `BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt`
in several aspects.

* We use Bochner integral instead of a Henstock-Kurzweil integral. This modification is done in
  `MeasureTheory.integral_divergence_of_hasFDerivWithinAt_off_countable_aux₁`. As a side effect
  of this change, we need to assume that the divergence is integrable.

* We don't assume differentiability on the boundary of the box. This modification is done in
  `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_aux₂`. To prove it, we
  choose an increasing sequence of smaller boxes that cover the interior of the original box, then
  apply the previous lemma to these smaller boxes and take the limit of both sides of the equation.

* We assume `a ≤ b` instead of `∀ i, a i < b i`. This is the last step of the proof, and it is done
  in the main theorem `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`.
-/

/-- An auxiliary lemma for
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`. This is exactly
`BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt` reformulated for the
Bochner integral. -/
private theorem integral_divergence_of_hasFDerivWithinAt_off_countable_aux₁
    [CompleteSpace E] (I : Box (Fin (n + 1)))
    (f : ℝⁿ⁺¹ → Eⁿ⁺¹)
    (f' : ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] Eⁿ⁺¹) (s : Set ℝⁿ⁺¹)
    (hs : s.Countable) (Hc : ContinuousOn f (Box.Icc I))
    (Hd : ∀ x ∈ (Box.Icc I) \ s, HasFDerivWithinAt f (f' x) (Box.Icc I) x)
    (Hi : IntegrableOn (fun x => ∑ i, f' x (e i) i) (Box.Icc I))
    {u v : Fin (n + 1) → E}
    (hu : ∀ i, HasBochnerIntegral (fun x ↦ f (i.insertNth (I.upper i) x) i)
      (u i) (volume.restrict (Box.Icc (I.face i))))
    (hv : ∀ i, HasBochnerIntegral (fun x ↦ f (i.insertNth (I.lower i) x) i)
      (v i) (volume.restrict (Box.Icc (I.face i)))) :
    HasBochnerIntegral (fun x ↦ ∑ i, f' x (e i) i) (∑ i, (u i - v i))
      (volume.restrict (Box.Icc I)) := by
  refine HasBochnerIntegral.congr_set ?_ (Box.coe_ae_eq_Icc I)
  refine (integral_eq_iff_hasBochnerIntegral
    (Integrable.bochnerIntegralExists (Hi.mono_set Box.coe_subset_Icc))).mp ?_
  have A := (Hi.mono_set Box.coe_subset_Icc).hasBoxIntegral ⊥ rfl
  have B :=
    hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I f f' (s ∩ Box.Icc I)
      (hs.mono inter_subset_left) (fun x hx => Hc _ hx.2) fun x hx =>
      Hd _ ⟨hx.1, fun h => hx.2 ⟨h, hx.1⟩⟩
  refine (A.unique B).trans (sum_congr rfl fun i _ => ?_)
  refine congr_arg₂ Sub.sub ?_ ?_
  · have h := (hu i).congr_set (Box.coe_ae_eq_Icc _).symm
    exact (IntegrableOn.hasBoxIntegral h.integrable ⊥ rfl).integral_eq.trans h.integral_eq
  · have h := (hv i).congr_set (Box.coe_ae_eq_Icc _).symm
    exact (IntegrableOn.hasBoxIntegral h.integrable ⊥ rfl).integral_eq.trans h.integral_eq

private theorem tendsto_face_integral {I : Box (Fin (n + 1))}
    {J : ℕ → Box (Fin (n + 1))} (hJ : Monotone J) (hJI : ∀ k, J k ≤ I)
    (hJl : Tendsto (fun k ↦ (J k).lower) atTop (𝓝 I.lower))
    (hJu : Tendsto (fun k ↦ (J k).upper) atTop (𝓝 I.upper))
    {f : ℝⁿ⁺¹ → Eⁿ⁺¹} (Hc : ContinuousOn f (Box.Icc I)) (i : Fin (n + 1))
    {c : ℕ → ℝ} {d : ℝ} (hc : ∀ k, c k ∈ Icc (I.lower i) (I.upper i))
    (hcd : Tendsto c atTop (𝓝 d)) {z : ℕ → E} {v : E}
    (hz : ∀ k, HasBochnerIntegral (fun x ↦ f (i.insertNth (c k) x) i) (z k)
      (volume.restrict (Box.Icc ((J k).face i))))
    (hv : HasBochnerIntegral (fun x ↦ f (i.insertNth d x) i) v
      (volume.restrict (Box.Icc (I.face i)))) :
    Tendsto z atTop (𝓝 v) := by
  have hd : d ∈ Icc (I.lower i) (I.upper i) :=
    isClosed_Icc.mem_of_tendsto hcd (Eventually.of_forall hc)
  have hsub (k) := Box.le_iff_Icc.1 (Box.face_mono (hJI k) i)
  have hm : IsFiniteMeasure (volume.restrict (Box.Icc (I.face i))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (I.face i).measure_Icc_lt_top _⟩
  obtain ⟨C, hC⟩ := I.isCompact_Icc.bddAbove_image Hc.norm
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (mem_image_of_mem _ I.upper_mem_Icc))
  refine hv.tendsto_of_dominated_convergence
    (F := fun k ↦ (Box.Icc ((J k).face i)).indicator (fun x ↦ f (i.insertNth (c k) x) i))
    (.of_forall fun k ↦ ?_) (integrable_const C) (.of_forall fun k ↦ ?_) ?_
  · have hk := hz k
    rw [← Measure.restrict_restrict_of_subset (hsub k)] at hk
    exact hk.indicator ((J k).face i).measurableSet_Icc
  · exact .of_forall fun x ↦ by
      by_cases hx : x ∈ Box.Icc ((J k).face i)
      · rw [indicator_of_mem hx]
        exact (norm_le_pi_norm _ _).trans <|
          hC (mem_image_of_mem _ (I.mapsTo_insertNth_face_Icc (hc k) (hsub k hx)))
      · rwa [indicator_of_notMem hx, norm_zero]
  · have hm' : ∀ᵐ x ∂volume.restrict (Box.Icc (I.face i)), x ∈ Box.Ioo (I.face i) := by
      rw [← Measure.restrict_congr_set (Box.Ioo_ae_eq_Icc _)]
      exact ae_restrict_mem (I.face i).measurableSet_Ioo
    have hmono := (Box.monotone_face i).comp hJ
    have hIoo : (⋃ k, Box.Ioo ((J k).face i)) = Box.Ioo (I.face i) :=
      Box.iUnion_Ioo_of_tendsto hmono (tendsto_pi_nhds.2 fun j ↦
        (tendsto_pi_nhds.1 hJl) _) (tendsto_pi_nhds.2 fun j ↦ (tendsto_pi_nhds.1 hJu) _)
    filter_upwards [hm'] with x hx
    have hmap : MapsTo (fun y : ℝ ↦ (i.insertNth y x : ℝⁿ⁺¹))
        (Icc (I.lower i) (I.upper i)) (Box.Icc I) :=
      fun _ hy ↦ I.mapsTo_insertNth_face_Icc hy ((I.face i).Ioo_subset_Icc hx)
    have hcont : ContinuousOn (fun y ↦ f (i.insertNth y x) i) (Icc (I.lower i) (I.upper i)) :=
      ((continuous_apply i).comp_continuousOn Hc).comp (by fun_prop) hmap
    rw [← hIoo] at hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    refine ((hcont d hd).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hcd, Eventually.of_forall hc⟩)).congr' ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    exact (indicator_of_mem (Box.le_iff_Icc.1 (hmono hj) (((J k).face i).Ioo_subset_Icc hk))
      (fun y ↦ f (i.insertNth (c j) y) i)).symm

private theorem integral_divergence_of_hasFDerivAt_off_countable_aux₂ [CompleteSpace E]
    (I : Box (Fin (n + 1)))
    (f : ℝⁿ⁺¹ → Eⁿ⁺¹)
    (f' : ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] Eⁿ⁺¹)
    (s : Set ℝⁿ⁺¹) (hs : s.Countable) (Hc : ContinuousOn f (Box.Icc I))
    (Hd : ∀ x ∈ Box.Ioo I \ s, HasFDerivAt f (f' x) x)
    (Hi : IntegrableOn (∑ i, f' · (e i) i) (Box.Icc I))
    {u v : Fin (n + 1) → E}
    (hu : ∀ i, HasBochnerIntegral (fun x ↦ f (i.insertNth (I.upper i) x) i)
      (u i) (volume.restrict (Box.Icc (I.face i))))
    (hv : ∀ i, HasBochnerIntegral (fun x ↦ f (i.insertNth (I.lower i) x) i)
      (v i) (volume.restrict (Box.Icc (I.face i)))) :
    HasBochnerIntegral (fun x ↦ ∑ i, f' x (e i) i) (∑ i, (u i - v i))
      (volume.restrict (Box.Icc I)) := by
  /- Choose a monotone sequence `J k` of subboxes that cover the interior of `I` and prove that
    these boxes satisfy the assumptions of the previous lemma. -/
  rcases I.exists_seq_mono_tendsto with ⟨J, hJ_sub, hJl, hJu⟩
  have hJ_sub' : ∀ k, Box.Icc (J k) ⊆ Box.Icc I := fun k => (hJ_sub k).trans I.Ioo_subset_Icc
  have hJ_le : ∀ k, J k ≤ I := fun k => Box.le_iff_Icc.2 (hJ_sub' k)
  have HcJ : ∀ k, ContinuousOn f (Box.Icc (J k)) := fun k => Hc.mono (hJ_sub' k)
  have HdJ : ∀ (k), ∀ x ∈ (Box.Icc (J k)) \ s, HasFDerivWithinAt f (f' x) (Box.Icc (J k)) x :=
    fun k x hx => (Hd x ⟨hJ_sub k hx.1, hx.2⟩).hasFDerivWithinAt
  have HiJ : ∀ k, IntegrableOn (∑ i, f' · (e i) i) (Box.Icc (J k)) volume := fun k =>
    Hi.mono_set (hJ_sub' k)
  have hex (k : ℕ) (i : Fin (n + 1)) (d : ℝ) (hd : d ∈ Icc ((J k).lower i) ((J k).upper i)) :
      BochnerIntegralExists (fun x ↦ f (i.insertNth d x) i)
        (volume.restrict (Box.Icc ((J k).face i))) :=
    Integrable.bochnerIntegralExists <|
      (Box.continuousOn_face_Icc ((continuous_apply i).comp_continuousOn (HcJ k))
        hd).integrableOn_Icc
  let hU (k : ℕ) (i : Fin (n + 1)) :=
    hex k i _ (Set.right_mem_Icc.2 ((J k).lower_le_upper i))
  let hV (k : ℕ) (i : Fin (n + 1)) :=
    hex k i _ (Set.left_mem_Icc.2 ((J k).lower_le_upper i))
  have hJint (k : ℕ) := integral_divergence_of_hasFDerivWithinAt_off_countable_aux₁
    (J k) f f' s hs (HcJ k) (HdJ k) (HiJ k)
    (fun i ↦ (hU k i).choose_spec) (fun i ↦ (hV k i).choose_spec)
  obtain ⟨x, hx⟩ := Integrable.bochnerIntegralExists Hi
  have hlim : Tendsto (fun k ↦ ∑ i, ((hU k i).choose - (hV k i).choose)) atTop (𝓝 x) := by
    have hx' := hx.congr_set (Box.Ioo_ae_eq_Icc I).symm
    rw [← Box.iUnion_Ioo_of_tendsto J.monotone hJl hJu] at hx'
    exact tendsto_setIntegral_of_monotone (fun k ↦ (J k).measurableSet_Ioo)
      (Box.Ioo.comp J).monotone hx'
      (.of_forall fun k ↦ (hJint k).congr_set (Box.Ioo_ae_eq_Icc _).symm)
  have hlim' : Tendsto (fun k ↦ ∑ i, ((hU k i).choose - (hV k i).choose)) atTop
      (𝓝 (∑ i, (u i - v i))) := by
    rw [Box.Icc_eq_pi] at hJ_sub'
    refine tendsto_finsetSum _ fun i _ ↦ Tendsto.sub ?_ ?_
    · exact tendsto_face_integral J.monotone hJ_le hJl hJu Hc i
        (fun k ↦ hJ_sub' k (J k).upper_mem_Icc _ trivial) ((tendsto_pi_nhds.mp hJu) i)
        (fun k ↦ (hU k i).choose_spec) (hu i)
    · exact tendsto_face_integral J.monotone hJ_le hJl hJu Hc i
        (fun k ↦ hJ_sub' k (J k).lower_mem_Icc _ trivial) ((tendsto_pi_nhds.mp hJl) i)
        (fun k ↦ (hV k i).choose_spec) (hv i)
  rwa [← tendsto_nhds_unique hlim hlim']

variable (a b : Fin (n + 1) → ℝ)

local notation "face " i => Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)
local notation:max "frontFace " i:arg => Fin.insertNth i (b i)
local notation:max "backFace " i:arg => Fin.insertNth i (a i)

/-- **Divergence theorem** for Bochner integral. If `f : ℝⁿ⁺¹ → Eⁿ⁺¹` is continuous on a rectangular
box `[a, b] : Set ℝⁿ⁺¹`, `a ≤ b`, is differentiable on its interior with derivative
`f' : ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] Eⁿ⁺¹` and the divergence `fun x ↦ ∑ i, f' x eᵢ i` is integrable on `[a, b]`,
where `eᵢ = Pi.single i 1` is the `i`-th basis vector, then its integral is equal to the sum of
integrals of `f` over the faces of `[a, b]`, taken with appropriate signs.

Moreover, the same is true if the function is not differentiable at countably many
points of the interior of `[a, b]`.

We represent both faces `x i = a i` and `x i = b i` as the box
`face i = [a ∘ Fin.succAbove i, b ∘ Fin.succAbove i]` in `ℝⁿ`, where
`Fin.succAbove : Fin n ↪o Fin (n + 1)` is the order embedding with range `{i}ᶜ`. The restrictions
of `f : ℝⁿ⁺¹ → Eⁿ⁺¹` to these faces are given by `f ∘ backFace i` and `f ∘ frontFace i`, where
`backFace i = Fin.insertNth i (a i)` and `frontFace i = Fin.insertNth i (b i)` are embeddings
`ℝⁿ → ℝⁿ⁺¹` that take `y : ℝⁿ` and insert `a i` (resp., `b i`) as `i`-th coordinate. -/
theorem integral_divergence_of_hasFDerivAt_off_countable (hle : a ≤ b)
    (f : ℝⁿ⁺¹ → Eⁿ⁺¹) (f' : ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] Eⁿ⁺¹)
    (s : Set ℝⁿ⁺¹) (hs : s.Countable) (Hc : ContinuousOn f (Icc a b))
    (Hd : ∀ x ∈ (Set.pi univ fun i => Ioo (a i) (b i)) \ s, HasFDerivAt f (f' x) x)
    (Hi : IntegrableOn (fun x => ∑ i, f' x (e i) i) (Icc a b))
    {u v : Fin (n + 1) → E}
    (hu : ∀ i, HasBochnerIntegral (fun x ↦ f (frontFace i x) i) (u i) (volume.restrict (face i)))
    (hv : ∀ i, HasBochnerIntegral (fun x ↦ f (backFace i x) i) (v i) (volume.restrict (face i))) :
    HasBochnerIntegral (fun x ↦ ∑ i, f' x (e i) i) (∑ i, (u i - v i))
      (volume.restrict (Icc a b)) := by
  rcases em (∃ i, a i = b i) with (⟨i, hi⟩ | hne)
  · have hvol : volume (Icc a b) = 0 := by
      rw [Real.volume_Icc_pi, prod_eq_zero (Finset.mem_univ i)]
      simp [hi]
    rw [Measure.restrict_eq_zero.mpr hvol]
    suffices (∑ i, (u i - v i)) = 0 by rw [this]; exact hasBochnerIntegral_zero_measure _
    refine Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr ?_
    rcases eq_or_ne i j with (rfl | hne)
    · have hj := hu i
      rw [← hi] at hj
      exact hj.unique (hv i)
    · rcases Fin.exists_succAbove_eq hne with ⟨i, rfl⟩
      have hvol' : volume (face j) = 0 := by
        rw [Real.volume_Icc_pi, prod_eq_zero (Finset.mem_univ i)]
        simp [hi]
      have hu' := hu j
      have hv' := hv j
      rw [Measure.restrict_eq_zero.mpr hvol'] at hu' hv'
      exact (hu'.unique (hasBochnerIntegral_zero_measure _)).trans
        (hv'.unique (hasBochnerIntegral_zero_measure _)).symm
  · have hlt : ∀ i, a i < b i := fun i ↦ (hle i).lt_of_ne fun hi ↦ hne ⟨i, hi⟩
    let T : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
    let S : Eⁿ⁺¹ →L[ℝ] (Fin (n + 1) → UniformSpace.Completion E) :=
      ContinuousLinearMap.pi fun i ↦ T ∘L ContinuousLinearMap.proj i
    have hsum : IntegrableOn (fun x ↦ ∑ i, T (f' x (e i) i)) (Icc a b) := by
      simpa only [IntegrableOn, Function.comp_def, map_sum] using T.integrable_comp Hi
    have hdiv : HasBochnerIntegral (fun x ↦ ∑ i, T (f' x (e i) i))
        (∑ i, (T (u i) - T (v i))) (volume.restrict (Icc a b)) :=
      integral_divergence_of_hasFDerivAt_off_countable_aux₂ ⟨a, b, hlt⟩
        (S ∘ f) (fun x ↦ S ∘L f' x) s hs (S.continuous.comp_continuousOn Hc)
        (fun x hx ↦ S.hasFDerivAt.comp x (Hd x hx)) hsum
        (u := T ∘ u) (v := T ∘ v)
        (fun i ↦ (hu i).continuousLinearMap T) (fun i ↦ (hv i).continuousLinearMap T)
    have he : HasBochnerIntegral (fun x ↦ T (∑ i, f' x (e i) i)) (T (∑ i, (u i - v i)))
        (volume.restrict (Icc a b)) := by
      simpa only [map_sum, map_sub] using hdiv
    exact ⟨Hi, Hi.completedIntegral_eq_integral.trans he.integral_eq⟩

/-- **Divergence theorem** for a family of functions `f : Fin (n + 1) → ℝⁿ⁺¹ → E`. See also
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` for a version formulated
in terms of a vector-valued function `f : ℝⁿ⁺¹ → Eⁿ⁺¹`. -/
theorem integral_divergence_of_hasFDerivAt_off_countable' (hle : a ≤ b)
    (f : Fin (n + 1) → ℝⁿ⁺¹ → E)
    (f' : Fin (n + 1) → ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] E) (s : Set ℝⁿ⁺¹)
    (hs : s.Countable) (Hc : ∀ i, ContinuousOn (f i) (Icc a b))
    (Hd : ∀ x ∈ (pi Set.univ fun i => Ioo (a i) (b i)) \ s, ∀ (i), HasFDerivAt (f i) (f' i x) x)
    (Hi : IntegrableOn (fun x => ∑ i, f' i x (e i)) (Icc a b))
    {u v : Fin (n + 1) → E}
    (hu : ∀ i, HasBochnerIntegral (fun x ↦ f i (frontFace i x)) (u i)
      (volume.restrict (face i)))
    (hv : ∀ i, HasBochnerIntegral (fun x ↦ f i (backFace i x)) (v i)
      (volume.restrict (face i))) :
    HasBochnerIntegral (fun x ↦ ∑ i, f' i x (e i)) (∑ i, (u i - v i))
      (volume.restrict (Icc a b)) :=
  integral_divergence_of_hasFDerivAt_off_countable a b hle (fun x i => f i x)
    (fun x => ContinuousLinearMap.pi fun i => f' i x) s hs (continuousOn_pi.2 Hc)
    (fun x hx => hasFDerivAt_pi.2 (Hd x hx)) Hi hu hv

end

/-- An auxiliary lemma that is used to specialize the general divergence theorem to spaces that do
not have the form `Fin n → ℝ`. -/
theorem integral_divergence_of_hasFDerivAt_off_countable_of_equiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] [MeasureSpace F] [BorelSpace F]
    (eL : F ≃L[ℝ] ℝⁿ⁺¹) (he_ord : ∀ x y, eL x ≤ eL y ↔ x ≤ y)
    (he_vol : MeasurePreserving eL volume volume) (f : Fin (n + 1) → F → E)
    (f' : Fin (n + 1) → F → F →L[ℝ] E) (s : Set F) (hs : s.Countable) (a b : F) (hle : a ≤ b)
    (Hc : ∀ i, ContinuousOn (f i) (Icc a b))
    (Hd : ∀ x ∈ interior (Icc a b) \ s, ∀ (i), HasFDerivAt (f i) (f' i x) x) (DF : F → E)
    (hDF : ∀ x, DF x = ∑ i, f' i x (eL.symm <| e i)) (Hi : IntegrableOn DF (Icc a b))
    {u v : Fin (n + 1) → E}
    (hu : ∀ i, HasBochnerIntegral (fun x ↦ f i (eL.symm <| i.insertNth (eL b i) x)) (u i)
      (volume.restrict (Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove))))
    (hv : ∀ i, HasBochnerIntegral (fun x ↦ f i (eL.symm <| i.insertNth (eL a i) x)) (v i)
      (volume.restrict (Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove)))) :
    HasBochnerIntegral DF (∑ i, (u i - v i)) (volume.restrict (Icc a b)) := by
  have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
  have hIcc : eL ⁻¹' Icc (eL a) (eL b) = Icc a b := by
    ext1 x; simp only [Set.mem_preimage, Set.mem_Icc, he_ord]
  have hIcc' : Icc (eL a) (eL b) = eL.symm ⁻¹' Icc a b := by rw [← hIcc, eL.symm_preimage_preimage]
  have h : HasBochnerIntegral (fun x ↦ ∑ i, f' i (eL.symm x) (eL.symm <| e i))
      (∑ i, (u i - v i)) (volume.restrict (Icc (eL a) (eL b))) := by
      refine integral_divergence_of_hasFDerivAt_off_countable' (eL a) (eL b)
        ((he_ord _ _).2 hle) (fun i x => f i (eL.symm x))
        (fun i x => f' i (eL.symm x) ∘L (eL.symm : ℝⁿ⁺¹ →L[ℝ] F)) (eL.symm ⁻¹' s)
        (hs.preimage eL.symm.injective) ?_ ?_ ?_ hu hv
      · exact fun i => (Hc i).comp eL.symm.continuousOn hIcc'.subset
      · refine fun x hx i => (Hd (eL.symm x) ⟨?_, hx.2⟩ i).comp x eL.symm.hasFDerivAt
        rw [← hIcc]
        refine preimage_interior_subset_interior_preimage eL.continuous ?_
        simpa only [Set.mem_preimage, eL.apply_symm_apply, ← pi_univ_Icc,
          interior_pi_set (@finite_univ (Fin _) _), interior_Icc] using hx.1
      · rw [← he_vol.integrableOn_comp_preimage he_emb, hIcc]
        simp [← hDF, Function.comp_def, Hi]
  have h' := h.comp_measurePreserving (he_vol.restrict_preimage_emb he_emb (Icc (eL a) (eL b)))
  rw [hIcc] at h'
  exact h'.congr (.of_forall fun x ↦ by simp [hDF])

end

open scoped Interval

open ContinuousLinearMap (smulRight)

local macro:arg t:term:max noWs "¹" : term => `(Fin 1 → $t)
local macro:arg t:term:max noWs "²" : term => `(Fin 2 → $t)

/-- **Fundamental theorem of calculus, part 2**. This version assumes that `f` is continuous on the
interval and is differentiable off a countable set `s`.

See also

* `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` for a version that only assumes right
  differentiability of `f`;
* `MeasureTheory.integral_eq_of_hasDerivWithinAt_off_countable` for a version that works both
  for `a ≤ b` and `b ≤ a` at the expense of using unordered intervals instead of `Set.Icc`. -/
theorem hasIntervalIntegral_of_hasDerivAt_off_countable_of_le (f f' : ℝ → E)
    {a b : ℝ} (hle : a ≤ b) {s : Set ℝ} (hs : s.Countable) (Hc : ContinuousOn f (Icc a b))
    (Hd : ∀ x ∈ Ioo a b \ s, HasDerivAt f (f' x) x) (Hi : IntervalIntegrable f' volume a b) :
    HasIntervalIntegral f' (f b - f a) volume a b := by
  set e : ℝ ≃L[ℝ] ℝ¹ := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  set F' : ℝ → ℝ →L[ℝ] E := fun x => smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)
  have hface (d : ℝ) (i : Fin 1) :
      HasBochnerIntegral (fun x ↦ f (e.symm <| i.insertNth (e d i) x)) (f d)
        (volume.restrict (Icc (e a ∘ i.succAbove) (e b ∘ i.succAbove))) := by
    have hset : Icc (e a ∘ i.succAbove) (e b ∘ i.succAbove) = univ := by
      ext x
      simp [Set.mem_Icc]
    rw [hset, Measure.restrict_univ, volume_pi, Measure.pi_of_empty]
    convert! HasBochnerIntegral.dirac (fun x ↦ f (e.symm <| i.insertNth (e d i) x)) isEmptyElim
    simp [e, Subsingleton.elim i (0 : Fin 1)]
  have hdiv : HasBochnerIntegral f' (∑ _i : Fin 1, (f b - f a)) (volume.restrict (Icc a b)) := by
    simp only [← interior_Icc] at Hd
    refine integral_divergence_of_hasFDerivAt_off_countable_of_equiv e ?_ ?_ (fun _ ↦ f)
      (fun _ ↦ F') s hs a b hle (fun _ ↦ Hc) (fun x hx _ ↦ Hd x hx) f' ?_ ?_
      (hface b) (hface a)
    · exact fun x y ↦ (OrderIso.funUnique (Fin 1) ℝ).symm.le_iff_le
    · exact (volume_preserving_funUnique (Fin 1) ℝ).symm _
    · simp [F', e]
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at Hi
      exact Hi.congr_set_ae Ioc_ae_eq_Icc.symm
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hasIntervalIntegral_iff_of_le hle] at hdiv
  simpa using hdiv

theorem integral_eq_of_hasDerivAt_off_countable_of_le (f f' : ℝ → E)
    {a b : ℝ} (hle : a ≤ b) {s : Set ℝ} (hs : s.Countable) (Hc : ContinuousOn f (Icc a b))
    (Hd : ∀ x ∈ Ioo a b \ s, HasDerivAt f (f' x) x) (Hi : IntervalIntegrable f' volume a b) :
    intervalIntegral f' a b volume
      (hasIntervalIntegral_of_hasDerivAt_off_countable_of_le f f' hle hs Hc Hd Hi
        ).intervalIntegralExists = f b - f a :=
  (hasIntervalIntegral_of_hasDerivAt_off_countable_of_le f f' hle hs Hc Hd Hi).intervalIntegral_eq

/-- **Fundamental theorem of calculus, part 2**. This version assumes that `f` is continuous on the
interval and is differentiable off a countable set `s`.

See also `intervalIntegral.integral_eq_sub_of_hasDeriv_right` for a version that
only assumes right differentiability of `f`.
-/
theorem hasIntervalIntegral_of_hasDerivAt_off_countable (f f' : ℝ → E) {a b : ℝ}
    {s : Set ℝ} (hs : s.Countable) (Hc : ContinuousOn f [[a, b]])
    (Hd : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x)
    (Hi : IntervalIntegrable f' volume a b) : HasIntervalIntegral f' (f b - f a) volume a b := by
  rcases le_total a b with hab | hab
  · simp only [uIcc_of_le hab, min_eq_left hab, max_eq_right hab] at *
    exact hasIntervalIntegral_of_hasDerivAt_off_countable_of_le f f' hab hs Hc Hd Hi
  · simp only [uIcc_of_ge hab, min_eq_right hab, max_eq_left hab] at *
    simpa only [neg_sub] using
      (hasIntervalIntegral_of_hasDerivAt_off_countable_of_le f f' hab hs Hc Hd Hi.symm).symm

theorem integral_eq_of_hasDerivAt_off_countable (f f' : ℝ → E) {a b : ℝ}
    {s : Set ℝ} (hs : s.Countable) (Hc : ContinuousOn f [[a, b]])
    (Hd : ∀ x ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' x) x)
    (Hi : IntervalIntegrable f' volume a b) :
    intervalIntegral f' a b volume
      (hasIntervalIntegral_of_hasDerivAt_off_countable f f' hs Hc Hd Hi).intervalIntegralExists =
      f b - f a :=
  (hasIntervalIntegral_of_hasDerivAt_off_countable f f' hs Hc Hd Hi).intervalIntegral_eq

private theorem hasBochnerIntegral_funUnique {a b : ℝ¹} {f : ℝ¹ → E} {v : E}
    (hab : a ≤ b) (h : HasIntervalIntegral (fun x ↦ f fun _ ↦ x) v volume (a 0) (b 0)) :
    HasBochnerIntegral f v (volume.restrict (Icc a b)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h' := ((hasIntervalIntegral_iff_of_le (hab 0)).mp h).congr_set Ioc_ae_eq_Icc
  have hm : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have he := h'.comp_measurePreserving (hm.restrict_preimage_emb e.measurableEmbedding _)
  have hset : e ⁻¹' Icc (a 0) (b 0) = Icc a b := by
    ext x
    simp [Set.mem_Icc, Pi.le_def, e]
  rw [hset] at he
  exact he.congr (.of_forall fun x ↦ congrArg f (funext fun i ↦ by
    rw [Subsingleton.elim i (0 : Fin 1)]; rfl))

/-- The planar divergence theorem, given the four oriented boundary integrals. A common
rectangle is used for the partial derivatives, so only integrability of their sum is needed. -/
theorem integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le
    (f g : ℝ × ℝ → E)
    (f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E) (a b : ℝ × ℝ) (hle : a ≤ b) (s : Set (ℝ × ℝ)) (hs : s.Countable)
    (Hcf : ContinuousOn f (Icc a b)) (Hcg : ContinuousOn g (Icc a b))
    (Hdf : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ s, HasFDerivAt f (f' x) x)
    (Hdg : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ s, HasFDerivAt g (g' x) x)
    (Hi : IntegrableOn (fun x => f' x (1, 0) + g' x (0, 1)) (Icc a b))
    {u v w z : E}
    (hu : HasIntervalIntegral (fun x ↦ g (x, b.2)) u volume a.1 b.1)
    (hv : HasIntervalIntegral (fun x ↦ g (x, a.2)) v volume a.1 b.1)
    (hw : HasIntervalIntegral (fun y ↦ f (b.1, y)) w volume a.2 b.2)
    (hz : HasIntervalIntegral (fun y ↦ f (a.1, y)) z volume a.2 b.2) :
    HasBochnerIntegral (fun x ↦ f' x (1, 0) + g' x (0, 1)) (u - v + w - z)
      (volume.restrict (Icc a b)) := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ² := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hle' : e a ≤ e b := (OrderIso.finTwoArrowIso ℝ).symm.monotone hle
  have hdiv : HasBochnerIntegral (fun x ↦ f' x (1, 0) + g' x (0, 1))
      (∑ i : Fin 2, (![w, u] i - ![z, v] i)) (volume.restrict (Icc a b)) := by
    refine integral_divergence_of_hasFDerivAt_off_countable_of_equiv e ?_ ?_ ![f, g]
      ![f', g'] s hs a b hle ?_ (fun x hx ↦ ?_) _ ?_ Hi (u := ![w, u]) (v := ![z, v]) ?_ ?_
    · exact fun x y ↦ (OrderIso.finTwoArrowIso ℝ).symm.le_iff_le
    · exact (volume_preserving_finTwoArrow ℝ).symm _
    · exact Fin.forall_fin_two.2 ⟨Hcf, Hcg⟩
    · rw [Icc_prod_eq, interior_prod_eq, interior_Icc, interior_Icc] at hx
      exact Fin.forall_fin_two.2 ⟨Hdf x hx, Hdg x hx⟩
    · intro x; rw [Fin.sum_univ_two]; rfl
    · intro i
      apply hasBochnerIntegral_funUnique (fun j ↦ hle' _)
      fin_cases i
      · exact hw
      · exact hu
    · intro i
      apply hasBochnerIntegral_funUnique (fun j ↦ hle' _)
      fin_cases i
      · exact hz
      · exact hv
  rw [Fin.sum_univ_two] at hdiv
  convert! hdiv using 1
  change u - v + w - z = w - z + (u - v)
  abel

/-- **Divergence theorem** for functions on the plane along rectangles. It is formulated in terms of
two functions `f g : ℝ × ℝ → E` and an integral over `Icc a b = [a.1, b.1] × [a.2, b.2]`, where
`a b : ℝ × ℝ`, `a ≤ b`. When thinking of `f` and `g` as the two coordinates of a single function
`F : ℝ × ℝ → E × E` and when `E = ℝ`, this is the usual statement that the integral of the
divergence of `F` inside the rectangle equals the integral of the normal derivative of `F` along the
boundary.

See also `MeasureTheory.integral2_divergence_prod_of_hasFDerivAt` for a
version that does not assume `a ≤ b` and uses iterated interval integral instead of the integral
over `Icc a b`.

See also `integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le`
for a version that assumes differentiability out of a countable set. -/
theorem integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (f g : ℝ × ℝ → E)
    (f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E) (a b : ℝ × ℝ) (hle : a ≤ b)
    (Hcf : ContinuousOn f (Icc a b)) (Hcg : ContinuousOn g (Icc a b))
    (Hdf : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt f (f' x) x)
    (Hdg : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt g (g' x) x)
    (Hi : IntegrableOn (fun x => f' x (1, 0) + g' x (0, 1)) (Icc a b))
    {u v w z : E}
    (hu : HasIntervalIntegral (fun x ↦ g (x, b.2)) u volume a.1 b.1)
    (hv : HasIntervalIntegral (fun x ↦ g (x, a.2)) v volume a.1 b.1)
    (hw : HasIntervalIntegral (fun y ↦ f (b.1, y)) w volume a.2 b.2)
    (hz : HasIntervalIntegral (fun y ↦ f (a.1, y)) z volume a.2 b.2) :
    HasBochnerIntegral (fun x ↦ f' x (1, 0) + g' x (0, 1)) (u - v + w - z)
      (volume.restrict (Icc a b)) :=
  integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f g f' g' a b hle ∅
    (by simp) Hcf Hcg (fun x hx ↦ Hdf x hx.1)
    (fun x hx ↦ Hdg x hx.1) Hi hu hv hw hz

/-- An iterated integral over an oriented rectangle. Inner values are needed only
almost everywhere with respect to the outer interval. -/
def HasIntervalIntegral₂ (F : ℝ × ℝ → E) (v : E) (a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  ∃ g : ℝ → E, (∀ᵐ x ∂volume.restrict (Ι a₁ b₁),
    HasIntervalIntegral (fun y ↦ F (x, y)) (g x) volume a₂ b₂) ∧
    HasIntervalIntegral g v volume a₁ b₁

namespace HasIntervalIntegral₂

variable {F : ℝ × ℝ → E} {v w : E} {a₁ a₂ b₁ b₂ : ℝ}

theorem unique (h : HasIntervalIntegral₂ F v a₁ a₂ b₁ b₂)
    (h' : HasIntervalIntegral₂ F w a₁ a₂ b₁ b₂) : v = w := by
  obtain ⟨g, hg, hv⟩ := h
  obtain ⟨g', hg', hw⟩ := h'
  exact (hv.congr_ae ((hg.and hg').mono fun _ hx ↦ hx.1.unique hx.2)).unique hw

theorem zero : HasIntervalIntegral₂ (0 : ℝ × ℝ → E) 0 a₁ a₂ b₁ b₂ :=
  ⟨0, .of_forall fun _ ↦ HasIntervalIntegral.zero, HasIntervalIntegral.zero⟩

theorem neg (h : HasIntervalIntegral₂ F v a₁ a₂ b₁ b₂) :
    HasIntervalIntegral₂ (-F) (-v) a₁ a₂ b₁ b₂ := by
  obtain ⟨g, hg, hv⟩ := h
  exact ⟨-g, hg.mono fun _ hx ↦ hx.neg, hv.neg⟩

theorem symm_left (h : HasIntervalIntegral₂ F v a₁ a₂ b₁ b₂) :
    HasIntervalIntegral₂ F (-v) b₁ a₂ a₁ b₂ := by
  obtain ⟨g, hg, hv⟩ := h
  rw [uIoc_comm] at hg
  exact ⟨g, hg, hv.symm⟩

theorem symm_right (h : HasIntervalIntegral₂ F v a₁ a₂ b₁ b₂) :
    HasIntervalIntegral₂ F (-v) a₁ b₂ b₁ a₂ := by
  obtain ⟨g, hg, hv⟩ := h
  exact ⟨-g, hg.mono fun _ hx ↦ hx.symm, hv.neg⟩

theorem of_le [CompleteSpace E] (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (h : HasBochnerIntegral F v (volume.restrict (Icc a₁ b₁ ×ˢ Icc a₂ b₂))) :
    HasIntervalIntegral₂ F v a₁ a₂ b₁ b₂ := by
  rw [Measure.volume_eq_productBySections, ← Measure.productBySections_restrict] at h
  have hs := h.integrable.hasBochnerSectionIntegrals h.integrable.ae_bochnerIntegralExists
  refine ⟨_, ?_, (hasIntervalIntegral_iff_of_le h₁).mpr
    (((hs.hasBochnerIntegral_iff h.integrable).mp h).congr_set Ioc_ae_eq_Icc.symm)⟩
  rw [uIoc_of_le h₁, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hs.mono fun x hx ↦
    (hasIntervalIntegral_iff_of_le h₂).mpr (hx.congr_set Ioc_ae_eq_Icc.symm)

end HasIntervalIntegral₂

/-- **Divergence theorem** for functions on the plane. It is formulated in terms of two functions
`f g : ℝ × ℝ → E` and iterated integral `∫ x in a₁..b₁, ∫ y in a₂..b₂, _`, where
`a₁ a₂ b₁ b₂ : ℝ`. When thinking of `f` and `g` as the two coordinates of a single function
`F : ℝ × ℝ → E × E` and when `E = ℝ`, this is the usual statement that the integral of the
divergence of `F` inside the rectangle with vertices `(aᵢ, bⱼ)`, `i, j =1,2`, equals the integral of
the normal derivative of `F` along the boundary.

See also `MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le`
for a version that uses an integral over `Icc a b`, where `a b : ℝ × ℝ`, `a ≤ b`. -/
theorem integral2_divergence_prod_of_hasFDerivAt_off_countable [CompleteSpace E]
    (f g : ℝ × ℝ → E)
    (f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E) (a₁ a₂ b₁ b₂ : ℝ) (s : Set (ℝ × ℝ)) (hs : s.Countable)
    (Hcf : ContinuousOn f ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))
    (Hcg : ContinuousOn g ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))
    (Hdf : ∀ x ∈ Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Ioo (min a₂ b₂) (max a₂ b₂) \ s,
      HasFDerivAt f (f' x) x)
    (Hdg : ∀ x ∈ Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Ioo (min a₂ b₂) (max a₂ b₂) \ s,
      HasFDerivAt g (g' x) x)
    (Hi : IntegrableOn (fun x => f' x (1, 0) + g' x (0, 1)) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))
    {u v w z : E}
    (hu : HasIntervalIntegral (fun x ↦ g (x, b₂)) u volume a₁ b₁)
    (hv : HasIntervalIntegral (fun x ↦ g (x, a₂)) v volume a₁ b₁)
    (hw : HasIntervalIntegral (fun y ↦ f (b₁, y)) w volume a₂ b₂)
    (hz : HasIntervalIntegral (fun y ↦ f (a₁, y)) z volume a₂ b₂) :
    HasIntervalIntegral₂ (fun x ↦ f' x (1, 0) + g' x (0, 1)) (u - v + w - z) a₁ a₂ b₁ b₂ := by
  wlog h₁ : a₁ ≤ b₁ generalizing a₁ b₁ u v w z
  · specialize this b₁ a₁
    rw [uIcc_comm b₁ a₁, min_comm b₁ a₁, max_comm b₁ a₁] at this
    have hs := (this Hcf Hcg Hdf Hdg Hi hu.symm hv.symm hz hw (le_of_not_ge h₁)).symm_left
    convert! hs using 1
    abel
  wlog h₂ : a₂ ≤ b₂ generalizing a₂ b₂ u v w z
  · specialize this b₂ a₂
    rw [uIcc_comm b₂ a₂, min_comm b₂ a₂, max_comm b₂ a₂] at this
    have hs := (this Hcf Hcg Hdf Hdg Hi hv hu hw.symm hz.symm (le_of_not_ge h₂)).symm_right
    convert! hs using 1
    abel
  simp only [uIcc_of_le h₁, uIcc_of_le h₂, min_eq_left, max_eq_right, h₁, h₂] at Hcf Hcg Hdf Hdg Hi
  apply HasIntervalIntegral₂.of_le h₁ h₂
  rw [Icc_prod_Icc] at Hcf Hcg Hi ⊢
  exact integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f g f' g'
    (a₁, a₂) (b₁, b₂) ⟨h₁, h₂⟩ s hs Hcf Hcg Hdf Hdg Hi hu hv hw hz

/-- **Divergence theorem** for functions on the plane. It is formulated in terms of two functions
`f g : ℝ × ℝ → E` and iterated integral `∫ x in a₁..b₁, ∫ y in a₂..b₂, _`, where
`a₁ a₂ b₁ b₂ : ℝ`. When thinking of `f` and `g` as the two coordinates of a single function
`F : ℝ × ℝ → E × E` and when `E = ℝ`, this is the usual statement that the integral of the
divergence of `F` inside the rectangle with vertices `(aᵢ, bⱼ)`, `i, j = 1, 2`,
equals the integral of the normal derivative of `F` along the boundary.

See also `MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le`
for a version that uses an integral over `Icc a b`, where `a b : ℝ × ℝ`, `a ≤ b`.

See also `integral2_divergence_prod_of_hasFDerivAt_off_countable`
for a version that assumes differentiability outside of a countable set. -/
theorem integral2_divergence_prod_of_hasFDerivAt [CompleteSpace E]
    (f g : ℝ × ℝ → E)
    (f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E) (a₁ a₂ b₁ b₂ : ℝ)
    (Hcf : ContinuousOn f ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))
    (Hcg : ContinuousOn g ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))
    (Hdf : ∀ x ∈ Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Ioo (min a₂ b₂) (max a₂ b₂),
      HasFDerivAt f (f' x) x)
    (Hdg : ∀ x ∈ Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Ioo (min a₂ b₂) (max a₂ b₂),
      HasFDerivAt g (g' x) x)
    (Hi : IntegrableOn (fun x => f' x (1, 0) + g' x (0, 1)) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))
    {u v w z : E}
    (hu : HasIntervalIntegral (fun x ↦ g (x, b₂)) u volume a₁ b₁)
    (hv : HasIntervalIntegral (fun x ↦ g (x, a₂)) v volume a₁ b₁)
    (hw : HasIntervalIntegral (fun y ↦ f (b₁, y)) w volume a₂ b₂)
    (hz : HasIntervalIntegral (fun y ↦ f (a₁, y)) z volume a₂ b₂) :
    HasIntervalIntegral₂ (fun x ↦ f' x (1, 0) + g' x (0, 1)) (u - v + w - z) a₁ a₂ b₁ b₂ :=
  integral2_divergence_prod_of_hasFDerivAt_off_countable f g f' g' a₁ a₂ b₁ b₂ ∅ countable_empty
    Hcf Hcg (fun x hx ↦ Hdf x hx.1) (fun x hx ↦ Hdg x hx.1) Hi hu hv hw hz

end MeasureTheory
