/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.CircleIntegralExistence
import Mathlib.Order.Interval.Set.Infinite

/-! Restrictions of angular and interval integrals use null-measurable traces. -/

open MeasureTheory Set Metric Real
open scoped ENNReal Interval

private theorem exists_bad_angles :
    ∃ s : Set ℝ, s ⊆ Ioo (0 : ℝ) 1 ∧ ¬NullMeasurableSet s volume := by
  let D := Ioo (0 : ℝ) 1
  let r : Setoid D := {
    r := fun x y ↦ ∃ q : ℚ, x.val = y.val + q
    iseqv := by
      constructor
      · exact fun x ↦ ⟨0, by simp⟩
      · rintro x y ⟨q, hq⟩
        exact ⟨-q, by push_cast; linarith⟩
      · rintro x y z ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, by push_cast; linarith⟩ }
  let V := range (fun a : Quotient r ↦ a.out.val)
  have hV : V ⊆ D := by
    rintro _ ⟨a, rfl⟩
    exact a.out.2
  refine ⟨V, hV, fun h ↦ ?_⟩
  have hn : volume V ≠ 0 := by
    intro hz
    have hcov : D ⊆ ⋃ q : ℚ, (fun x : ℝ ↦ x + (q : ℝ)) ⁻¹' V := by
      intro x hx
      let a : Quotient r := Quotient.mk r ⟨x, hx⟩
      have he : r.r a.out ⟨x, hx⟩ := Quotient.exact (Quotient.out_eq a)
      obtain ⟨q, hq⟩ := he
      exact mem_iUnion.mpr ⟨q, a, hq⟩
    have hd : volume D = 0 := measure_mono_null hcov (measure_iUnion_null fun q ↦ by
      rw [measure_preimage_add_right, hz])
    simp [D] at hd
  obtain ⟨U, hu, hm, he⟩ := h.exists_measurable_subset_ae_eq
  have h₀ : volume U ≠ 0 := (measure_congr he).trans_ne hn
  let Q := Ioo (0 : ℚ) 1
  have : Infinite Q := Set.Ioo.infinite zero_lt_one
  let T (q : Q) := (fun x : ℝ ↦ x + (q.val : ℝ)) ⁻¹' U
  have hd : Pairwise (fun p q ↦ Disjoint (T p) (T q)) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun x hp hq ↦ ?_
    obtain ⟨a, ha⟩ := hu hp
    obtain ⟨b, hb⟩ := hu hq
    change a.out.val = x + (p.val : ℝ) at ha
    change b.out.val = x + (q.val : ℝ) at hb
    have hab : a = b := by
      have hr : r.r a.out b.out := ⟨p.val - q.val, by push_cast; linarith⟩
      exact (Quotient.out_eq a).symm.trans ((Quotient.sound hr).trans (Quotient.out_eq b))
    subst b
    exact hpq (Subtype.ext (Rat.cast_injective (α := ℝ) (add_left_cancel (ha.symm.trans hb))))
  have ht : (⋃ q, T q) ⊆ Ioo (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    have hv : x + (q.val : ℝ) ∈ Ioo (0 : ℝ) 1 := hV (hu hq)
    have hq₁ : 0 < (q.val : ℝ) := by exact_mod_cast q.2.1
    have hq₂ : (q.val : ℝ) < 1 := by exact_mod_cast q.2.2
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have ht' : volume (⋃ q, T q) < ⊤ := (measure_mono ht).trans_lt measure_Ioo_lt_top
  rw [measure_iUnion hd (fun q ↦ hm.preimage (by fun_prop))] at ht'
  simp only [T, measure_preimage_add_right, ENNReal.tsum_const_eq_top_of_ne_zero h₀] at ht'
  exact lt_irrefl _ ht'

example :
    ∃ s : Set ℝ, ¬IntervalIntegralOnExists (fun _ : s ↦ (0 : ℝ)) 0 1 := by
  obtain ⟨s, hs, hn⟩ := exists_bad_angles
  refine ⟨s, fun h ↦ hn ?_⟩
  have he : [[(0 : ℝ), 1]] ∩ s = s :=
    inter_eq_self_of_subset_right (by
      rw [uIcc_of_le zero_le_one]
      exact hs.trans Ioo_subset_Icc_self)
  exact he ▸ h.1

example :
    ∃ S : Set ℂ,
      (¬CircleIntegrableOn (fun _ : S ↦ (0 : ℂ)) 0 1) ∧
      (¬CircleIntegralOnExists (fun _ : S ↦ (0 : ℂ)) 0 1) ∧
      ¬CircleAverageOnExists (fun z : sphere (0 : ℂ) |(1 : ℝ)| ↦
        S.indicator (fun _ ↦ (1 : ℝ)) z.val) := by
  obtain ⟨s, hs, hn⟩ := exists_bad_angles
  let S := circleMap 0 1 '' s
  have hi : s ⊆ Ioc (0 : ℝ) (2 * π) := by
    intro x hx
    exact ⟨(hs hx).1, by linarith [(hs hx).2, Real.two_le_pi]⟩
  have hinj : Set.InjOn (circleMap 0 1) (Ioc (0 : ℝ) (2 * π)) := by
    rw [← uIoc_of_le Real.two_pi_pos.le]
    exact injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)
  have hbad : ¬NullMeasurableSet (circleAngles S 0 1) volume := by
    intro h
    apply hn
    refine h.congr ?_
    filter_upwards [volume.ae_ne (0 : ℝ)] with θ hθ
    apply propext
    constructor
    · rintro ⟨hθ', x, hx, he⟩
      exact (hinj (hi hx) ⟨lt_of_le_of_ne hθ'.1 hθ.symm, hθ'.2⟩ he) ▸ hx
    · exact fun h ↦ ⟨Ioc_subset_Icc_self (hi h), θ, h, rfl⟩
  refine ⟨S, fun h ↦ hbad h.1, fun h ↦ hbad h.choose_spec.1, ?_⟩
  rintro ⟨v, hv⟩
  have hm := (hasCircleAverageOn_iff_hasBochnerIntegral.mp hv).integrable.aemeasurable
  change AEMeasurable (fun θ ↦ S.indicator (fun _ ↦ (1 : ℝ))
    (circleMap 0 |(1 : ℝ)| θ)) (volume.restrict (Icc 0 (2 * π))) at hm
  rw [abs_one] at hm
  have ht := hm.nullMeasurable (measurableSet_singleton (1 : ℝ))
  have he : (fun θ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (circleMap 0 1 θ)) ⁻¹' {1} =
      circleMap 0 1 ⁻¹' S := by
    ext θ
    by_cases h : circleMap 0 1 θ ∈ S <;> simp [h]
  rw [he] at ht
  apply hbad
  rw [circleAngles, inter_comm]
  exact (nullMeasurableSet_restrict measurableSet_Icc.nullMeasurableSet).mp ht

example {s : Set ℂ} {c : ℂ} {R : ℝ} (hs : NullMeasurableSet (circleAngles s c R) volume) :
    HasCircleIntegralOn (fun _ : s ↦ (0 : ℂ)) 0 c R := by
  refine ⟨hs, HasBochnerIntegral.zero.congr (.of_forall fun _ ↦ ?_)⟩
  simp

example {s : Set ℝ} {a b : ℝ} (hs : NullMeasurableSet ([[a, b]] ∩ s) volume) :
    IntervalIntegralOnExists (fun _ : s ↦ (0 : ℝ)) a b :=
  ⟨hs, HasBochnerIntegral.zero.bochnerIntegralExists⟩

example (c : ℂ) (R : ℝ) (v : ℝ) :
    HasCircleAverageOn (fun _ : sphere c |R| ↦ v) v :=
  (HasCircleAverage.const v c R).restrict

example {s : Set ℂ} (g : s → ℂ) (c : ℂ) :
    circleIntegralOn g c 0 = 0 := HasCircleIntegralOn.zero_radius.circleIntegralOn_eq

/-- error: expected a proof of CircleIntegralOnExists on the restricted circle -/
#guard_msgs (substring := true) in
noncomputable example {s : Set ℂ} (c : ℂ) (R : ℝ) : ℂ :=
  circleIntegralOn (fun _ : s ↦ (0 : ℂ)) c R

/-- error: the part of the interval in the integrand's domain must be null-measurable -/
#guard_msgs (substring := true) in
noncomputable example {s : Set ℝ} (a b : ℝ) : ℝ :=
  intervalIntegral.integralSubtypeOn (fun _ : s ↦ (0 : ℝ)) a b

/-- error: expected a proof of CircleAverageOnExists for this function on the sphere -/
#guard_msgs (substring := true) in
noncomputable example {c : ℂ} {R : ℝ} (g : sphere c |R| → ℝ) : ℝ :=
  Real.circleAverageOn g
