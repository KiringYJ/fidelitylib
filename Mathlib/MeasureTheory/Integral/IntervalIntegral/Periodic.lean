/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Alex Kontorovich, Heather Macbeth
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals of periodic functions

In this file we prove that the half-open interval `Ioc t (t + T)` in `ℝ` is a fundamental domain of
the action of the subgroup `ℤ ∙ T` on `ℝ`.

A consequence is `AddCircle.measurePreserving_mk`: the covering map from `ℝ` to the "additive
circle" `ℝ ⧸ (ℤ ∙ T)` is measure-preserving, with respect to the restriction of Lebesgue measure to
`Ioc t (t + T)` (upstairs) and with respect to Haar measure (downstairs).

Another consequence (`Function.Periodic.intervalIntegral_add_eq` and related declarations) is that
`∫ x in t..t + T, f x = ∫ x in s..s + T, f x` for a function with period `T` whose
integral exists over one period. Existence on smaller intervals is a separate condition.
-/

@[expose] public section

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral

open scoped MeasureTheory NNReal ENNReal

/-!
## Measures and integrability on ℝ and on the circle
-/

@[fun_prop]
protected theorem AddCircle.measurable_mk' {a : ℝ} :
    Measurable (β := AddCircle a) ((↑) : ℝ → AddCircle a) :=
  Continuous.measurable <| AddCircle.continuous_mk' a

theorem isAddFundamentalDomain_Ioc {T : ℝ} (hT : 0 < T) (t : ℝ)
    (μ : Measure ℝ := by volume_tac) :
    IsAddFundamentalDomain (AddSubgroup.zmultiples T) (Ioc t (t + T)) μ := by
  refine IsAddFundamentalDomain.mk' nullMeasurableSet_Ioc fun x => ?_
  have : Bijective (codRestrict (fun n : ℤ => n • T) (AddSubgroup.zmultiples T) _) :=
    (Equiv.ofInjective (fun n : ℤ => n • T) (zsmul_left_strictMono hT).injective).bijective
  refine this.existsUnique_iff.2 ?_
  simpa only [add_comm x] using! existsUnique_add_zsmul_mem_Ioc hT x t

theorem isAddFundamentalDomain_Ioc' {T : ℝ} (hT : 0 < T) (t : ℝ) (μ : Measure ℝ := by volume_tac) :
    IsAddFundamentalDomain (AddSubgroup.op <| .zmultiples T) (Ioc t (t + T)) μ := by
  refine IsAddFundamentalDomain.mk' nullMeasurableSet_Ioc fun x => ?_
  have : Bijective (codRestrict (fun n : ℤ => n • T) (AddSubgroup.zmultiples T) _) :=
    (Equiv.ofInjective (fun n : ℤ => n • T) (zsmul_left_strictMono hT).injective).bijective
  refine (AddSubgroup.equivOp _).bijective.comp this |>.existsUnique_iff.2 ?_
  simpa using! existsUnique_add_zsmul_mem_Ioc hT x t

namespace AddCircle

variable (T : ℝ) [hT : Fact (0 < T)]

/-- Equip the "additive circle" `ℝ ⧸ (ℤ ∙ T)` with, as a standard measure, the Haar measure of total
mass `T` -/
noncomputable instance measureSpace : MeasureSpace (AddCircle T) :=
  { QuotientAddGroup.sigmaAlgebra _ with volume := ENNReal.ofReal T • addHaarMeasure ⊤ }

@[simp]
protected theorem measure_univ : volume (Set.univ : Set (AddCircle T)) = ENNReal.ofReal T := by
  dsimp [volume]
  rw [← PositiveCompacts.coe_top]
  simp [addHaarMeasure_self (G := AddCircle T), -PositiveCompacts.coe_top]

instance : IsAddHaarMeasure (volume : Measure (AddCircle T)) :=
  IsAddHaarMeasure.smul _ (by simp [hT.out]) ENNReal.ofReal_ne_top

instance isFiniteMeasure : IsFiniteMeasure (volume : Measure (AddCircle T)) where
  measure_univ_lt_top := by simp

instance : HasAddFundamentalDomain (AddSubgroup.op <| .zmultiples T) ℝ where
  ExistsIsAddFundamentalDomain := ⟨Ioc 0 (0 + T), isAddFundamentalDomain_Ioc' Fact.out 0⟩

instance : AddQuotientMeasureEqMeasurePreimage volume (volume : Measure (AddCircle T)) := by
  apply MeasureTheory.leftInvariantIsAddQuotientMeasureEqMeasurePreimage
  simp [(isAddFundamentalDomain_Ioc' hT.out 0).covolume_eq_volume, AddCircle.measure_univ]

/-- The covering map from `ℝ` to the "additive circle" `ℝ ⧸ (ℤ ∙ T)` is measure-preserving,
considered with respect to the standard measure (defined to be the Haar measure of total mass `T`)
on the additive circle, and with respect to the restriction of Lebesgue measure on `ℝ` to an
interval $(t, t + T]$. -/
protected theorem measurePreserving_mk (t : ℝ) :
    MeasurePreserving (β := AddCircle T) ((↑) : ℝ → AddCircle T)
      (volume.restrict (Ioc t (t + T))) :=
  measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage
    volume (𝓕 := Ioc t (t + T)) (isAddFundamentalDomain_Ioc' hT.out _) _

lemma add_projection_respects_measure (t : ℝ) {U : Set (AddCircle T)} (meas_U : MeasurableSet U) :
    volume U = volume (QuotientAddGroup.mk ⁻¹' U ∩ (Ioc t (t + T))) :=
  (isAddFundamentalDomain_Ioc' hT.out _).addProjection_respects_measure_apply
    (volume : Measure (AddCircle T)) meas_U

theorem volume_closedBall {x : AddCircle T} (ε : ℝ) :
    volume (Metric.closedBall x ε) = ENNReal.ofReal (min T (2 * ε)) := by
  have hT' : |T| = T := abs_eq_self.mpr hT.out.le
  let I := Ioc (-(T / 2)) (T / 2)
  have h₁ : ε < T / 2 → Metric.closedBall (0 : ℝ) ε ∩ I = Metric.closedBall (0 : ℝ) ε := by
    intro hε
    rw [inter_eq_left, Real.closedBall_eq_Icc, zero_sub, zero_add]
    rintro y ⟨hy₁, hy₂⟩; constructor <;> linarith
  have h₂ : (↑) ⁻¹' Metric.closedBall (0 : AddCircle T) ε ∩ I =
      if ε < T / 2 then Metric.closedBall (0 : ℝ) ε else I := by
    conv_rhs => rw [← if_ctx_congr (Iff.rfl : ε < T / 2 ↔ ε < T / 2) h₁ fun _ => rfl, ← hT']
    apply coe_real_preimage_closedBall_inter_eq
    simpa only [hT', Real.closedBall_eq_Icc, zero_add, zero_sub] using Ioc_subset_Icc_self
  rw [addHaar_closedBall_center, add_projection_respects_measure T (-(T / 2))
    measurableSet_closedBall, (by linarith : -(T / 2) + T = T / 2), h₂]
  by_cases hε : ε < T / 2
  · simp [hε, min_eq_right (by linarith : 2 * ε ≤ T)]
  · simp [I, hε, min_eq_left (by linarith : T ≤ 2 * ε)]

instance : IsUnifLocDoublingMeasure (volume : Measure (AddCircle T)) := by
  refine ⟨⟨Real.toNNReal 2, Filter.Eventually.of_forall fun ε x => ?_⟩⟩
  rw [volume_closedBall, volume_closedBall, ENNReal.ofNNReal_toNNReal 2,
    ← ENNReal.ofReal_mul zero_le_two]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_min_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
  exact min_le_min (by linarith [hT.out]) (le_refl _)

/-- The isomorphism `AddCircle T ≃ Ioc a (a + T)` whose inverse is the natural quotient map,
  as an equivalence of measurable spaces. -/
noncomputable def measurableEquivIoc (a : ℝ) : AddCircle T ≃ᵐ Ioc a (a + T) where
  toEquiv := equivIoc T a
  measurable_toFun := measurable_of_measurable_on_compl_singleton _
    (continuousOn_iff_continuous_domRestrict.mp <| continuousOn_of_forall_continuousAt fun _x hx =>
      continuousAt_equivIoc T a hx).measurable
  measurable_invFun := AddCircle.measurable_mk'.comp measurable_subtype_coe

/-- The isomorphism `AddCircle T ≃ Ico a (a + T)` whose inverse is the natural quotient map,
  as an equivalence of measurable spaces. -/
noncomputable def measurableEquivIco (a : ℝ) : AddCircle T ≃ᵐ Ico a (a + T) where
  toEquiv := equivIco T a
  measurable_toFun := measurable_of_measurable_on_compl_singleton _
    (continuousOn_iff_continuous_domRestrict.mp <| continuousOn_of_forall_continuousAt fun _x hx =>
      continuousAt_equivIco T a hx).measurable
  measurable_invFun := AddCircle.measurable_mk'.comp measurable_subtype_coe

/-- The equivalence `equivIoc` is measure preserving with respect to the natural volume measures. -/
lemma measurePreserving_equivIoc {a : ℝ} :
    MeasurePreserving (equivIoc T a) volume (Measure.comap Subtype.val volume) := by
  have h := (measurableEquivIoc T a).measurable
  have he : Measurable (equivIoc T a) := by
    exact h
  refine ⟨he, ?_⟩
  ext s hs
  rw [comap_apply _ Subtype.val_injective (fun _ ↦ measurableSet_Ioc.subtype_image) _ hs,
    map_apply hs he.aemeasurable, add_projection_respects_measure T a (by exact h hs)]
  congr!
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
    exists_eq_right]
  rw [and_comm, ← exists_prop]
  congr! with hx
  rw [equivIoc_coe_eq hx]

attribute [local instance] Subtype.measureSpace in
/-- The lower integral of a function over `AddCircle T` is equal to the lower integral over an
interval $(t, t + T]$ in `ℝ` of its lift to `ℝ`. -/
protected theorem lintegral_preimage (t : ℝ) (f : AddCircle T → ℝ≥0∞) :
    (∫⁻ a in Ioc t (t + T), f a) = ∫⁻ b : AddCircle T, f b := by
  have m : MeasurableSet (Ioc t (t + T)) := measurableSet_Ioc
  have := lintegral_map_equiv (μ := volume) f (measurableEquivIoc T t).symm
  simp only [measurableEquivIoc, equivIoc, QuotientAddGroup.equivIocMod, MeasurableEquiv.symm_mk,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk] at this
  rw [← (AddCircle.measurePreserving_mk T t).map_eq]
  convert! this.symm using 1
  · rw [← map_comap_subtype_coe m _]
    exact MeasurableEmbedding.lintegral_map (MeasurableEmbedding.subtype_coe m) _
  · congr 1
    have : ((↑) : Ioc t (t + T) → AddCircle T) = ((↑) : ℝ → AddCircle T) ∘ ((↑) : _ → ℝ) := by
      ext1 x; rfl
    simp_rw [this]
    rw [← Measure.map_map measurable_subtype_coe.aemeasurable
      AddCircle.measurable_mk'.aemeasurable]
    simp only [Subtype.volume_def, map_comap_subtype_coe m]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pulling back to any fundamental interval preserves the target-valued integral. -/
protected theorem hasIntervalIntegral_preimage (t : ℝ) {f : AddCircle T → E} {v : E}
    (hf : HasBochnerIntegral f v volume) :
    HasIntervalIntegral (fun x : ℝ ↦ f x) v volume t (t + T) :=
  (hasIntervalIntegral_iff_of_le (le_add_of_nonneg_right hT.out.le)).mpr
    (hf.comp_measurePreserving (AddCircle.measurePreserving_mk T t))

protected theorem integral_preimage (t : ℝ) (f : AddCircle T → E)
    (hf : BochnerIntegralExists f volume := by bochner_integral_exists) :
    integral (volume.restrict (Ioc t (t + T))) (fun x : ℝ ↦ f x)
      (hf.choose_spec.comp_measurePreserving (AddCircle.measurePreserving_mk T t)
        ).bochnerIntegralExists = ∫ x, f x :=
  ((hasBochnerIntegral_integral hf).comp_measurePreserving
    (AddCircle.measurePreserving_mk T t)).integral_eq

protected theorem intervalIntegral_preimage (t : ℝ) (f : AddCircle T → E)
    (hf : BochnerIntegralExists f volume := by bochner_integral_exists) :
    intervalIntegral (fun x : ℝ ↦ f x) t (t + T) volume
      (AddCircle.hasIntervalIntegral_preimage T t hf.choose_spec).intervalIntegralExists =
      ∫ x, f x :=
  (AddCircle.hasIntervalIntegral_preimage T t (hasBochnerIntegral_integral hf)).intervalIntegral_eq

theorem hasBochnerIntegral_liftIoc {t : ℝ} {f : ℝ → E} {v : E}
    (hf : HasIntervalIntegral f v volume t (t + T)) :
    HasBochnerIntegral (liftIoc T t f) v volume :=
  ((hasIntervalIntegral_iff_of_le (le_add_of_nonneg_right hT.out.le)).mp hf).comp_measurePreserving
    ((measurePreserving_subtype_coe measurableSet_Ioc).comp (measurePreserving_equivIoc T))

lemma integral_liftIoc_eq_intervalIntegral {t : ℝ} {f : ℝ → E}
    (hf : IntervalIntegralExists f volume t (t + T) := by interval_integral_exists) :
    integral volume (liftIoc T t f)
      (hasBochnerIntegral_liftIoc T hf.choose_spec).bochnerIntegralExists =
      ∫ a in t..t + T, f a :=
  (hasBochnerIntegral_liftIoc T (hasIntervalIntegral_intervalIntegral hf)).integral_eq

end AddCircle

/-- If a function satisfies `MemLp` on the interval `(t, t + T]`, then its lift to the AddCircle
also satisfies `MemLp` with respect to the Haar measure. -/
lemma MeasureTheory.MemLp.memLp_liftIoc {T : ℝ} [hT : Fact (0 < T)] {t : ℝ} {f : ℝ → ℂ} {p : ℝ≥0∞}
    (hLp : MemLp f p (volume.restrict (Ioc t (t + T)))) :
      MemLp (AddCircle.liftIoc T t f) p volume := by
  simp only [AddCircle.liftIoc, Set.domRestrict_def, Function.comp_def]
  apply hLp.comp_measurePreserving
  refine .comp (measurePreserving_subtype_coe measurableSet_Ioc) ?_
  exact AddCircle.measurePreserving_equivIoc T

namespace UnitAddCircle

protected theorem measure_univ : volume (Set.univ : Set UnitAddCircle) = 1 := by simp

/-- The covering map from `ℝ` to the "unit additive circle" `ℝ ⧸ ℤ` is measure-preserving,
considered with respect to the standard measure (defined to be the Haar measure of total mass 1)
on the additive circle, and with respect to the restriction of Lebesgue measure on `ℝ` to an
interval $(t, t + 1]$. -/
protected theorem measurePreserving_mk (t : ℝ) :
    MeasurePreserving (β := UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc t (t + 1))) :=
  AddCircle.measurePreserving_mk 1 t

protected theorem lintegral_preimage (t : ℝ) (f : UnitAddCircle → ℝ≥0∞) :
    (∫⁻ a in Ioc t (t + 1), f a) = ∫⁻ b : UnitAddCircle, f b :=
  AddCircle.lintegral_preimage 1 t f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

protected theorem integral_preimage (t : ℝ) (f : UnitAddCircle → E)
    (hf : BochnerIntegralExists f volume := by bochner_integral_exists) :
    integral (volume.restrict (Ioc t (t + 1))) (fun x : ℝ ↦ f x)
      (hf.choose_spec.comp_measurePreserving (UnitAddCircle.measurePreserving_mk t)
        ).bochnerIntegralExists = ∫ x, f x :=
  AddCircle.integral_preimage 1 t f hf

protected theorem intervalIntegral_preimage (t : ℝ) (f : UnitAddCircle → E)
    (hf : BochnerIntegralExists f volume := by bochner_integral_exists) :
    intervalIntegral (fun x : ℝ ↦ f x) t (t + 1) volume
      (AddCircle.hasIntervalIntegral_preimage 1 t hf.choose_spec).intervalIntegralExists =
      ∫ x, f x :=
  AddCircle.intervalIntegral_preimage 1 t f hf

end UnitAddCircle

/-!
## Interval integrability of periodic functions
-/
namespace Function

namespace Periodic

variable {E : Type*} [NormedAddCommGroup E]

variable {f : ℝ → E} {T : ℝ}

/--
A periodic function is interval integrable over every interval if it is interval integrable over one
period.
-/
theorem intervalIntegrable {t : ℝ} (h₁f : Function.Periodic f T)
    (hT : T ≠ 0) (h₂f : IntervalIntegrable f volume t (t + T)) (a₁ a₂ : ℝ) :
    IntervalIntegrable f volume a₁ a₂ := by
  wlog hT : 0 < T
  · rcases (not_lt.1 hT).eq_or_lt with h | h
    · tauto
    · have hnT : 0 < -T := neg_pos.mpr h
      nth_rw 1 [(by ring : t = (t + T) + (-T))] at h₂f
      apply this h₁f.neg hnT.ne' h₂f.symm _ _ hnT
  -- Replace [a₁, a₂] by [t - n₁ * T, t + n₂ * T], where n₁ and n₂ are natural numbers
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((t - min a₁ a₂) / T)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((max a₁ a₂ - t) / T)
  have : Set.uIcc a₁ a₂ ⊆ Set.uIcc (t - n₁ * T) (t + n₂ * T) := by
    rw [Set.uIcc_subset_uIcc_iff_le]
    constructor
    · calc min (t - n₁ * T) (t + n₂ * T)
      _ ≤ (t - n₁ * T) := by apply min_le_left
      _ ≤ min a₁ a₂ := by linarith [(div_le_iff₀ hT).1 hn₁]
    · calc max a₁ a₂
      _ ≤ t + n₂ * T := by linarith [(div_le_iff₀ hT).1 hn₂]
      _ ≤ max (t - n₁ * T) (t + n₂ * T) := by apply le_max_right
  apply IntervalIntegrable.mono_set _ this
  -- Suffices to show integrability over shifted periods
  let a : ℕ → ℝ := fun n ↦ t + ((n : _root_.Real) - (n₁ : _root_.Real)) * T
  rw [(by ring : t - n₁ * T = a 0), (by simp [a] : t + n₂ * T = a (n₁ + n₂))]
  apply IntervalIntegrable.trans_iterate
  -- Show integrability over a shifted period
  intro k hk
  convert! (IntervalIntegrable.comp_sub_right h₂f (((k : ℝ) - (n₁ : ℝ)) * T) enorm_ne_top) using 1
  · funext x
    simpa using (h₁f.sub_int_mul_eq ((k : _root_.Int) - (n₁ : _root_.Int))).symm
  · simp [a, Nat.cast_add]
    ring

/--
A periodic function is interval integrable over one full period if and only if it is interval
integrable over any other full period.

Special case of `Function.Periodic.intervalIntegrable`.
-/
theorem intervalIntegrable_iff {t₁ t₂ : ℝ} (hf : Periodic f T) :
    IntervalIntegrable f volume t₁ (t₁ + T) ↔ IntervalIntegrable f volume t₂ (t₂ + T) := by
  wlog hT : T ≠ 0
  · simp_all
  exact ⟨(hf.intervalIntegrable hT · t₂ (t₂ + T)), (hf.intervalIntegrable hT · t₁ (t₁ + T))⟩

/--
Special case of `Function.Periodic.intervalIntegrable`: A periodic function is interval integrable
over every interval if it is interval integrable over the period starting from zero.
-/
theorem intervalIntegrable₀ (h₁f : Function.Periodic f T) (hT : T ≠ 0)
    (h₂f : IntervalIntegrable f MeasureTheory.volume 0 T) (a₁ a₂ : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a₁ a₂ := by
  apply h₁f.intervalIntegrable hT (t := 0)
  simpa

/-!
## Interval integrals of periodic functions
-/

variable [NormedSpace ℝ E]

/-- Moving the starting angle of a full period preserves its integral, even when
subintervals have no integral in the target. -/
theorem hasIntervalIntegral_add {t : ℝ} {v : E} (hf : Periodic f T)
    (h : HasIntervalIntegral f v volume t (t + T)) (s : ℝ) :
    HasIntervalIntegral f v volume s (s + T) := by
  wlog hT : 0 < T generalizing T t s v
  · rcases (not_lt.mp hT).eq_or_lt with hT | hT
    · subst T
      simpa using h
    · have hv : HasIntervalIntegral f (-v) volume (t + T) (t + T + -T) := by
        simpa using h.symm
      simpa using (this hf.neg hv (s + T) (neg_pos.mpr hT)).symm
  have : Fact (0 < T) := ⟨hT⟩
  have he : AddCircle.liftIoc T t f = hf.lift := by
    funext x
    obtain ⟨y, hy, rfl⟩ := show x ∈ ((↑) : ℝ → AddCircle T) '' Ioc t (t + T) by
      rw [AddCircle.coe_image_Ioc_eq]
      trivial
    rw [AddCircle.liftIoc_coe_apply hy]
    rfl
  have h' := AddCircle.hasBochnerIntegral_liftIoc T h
  rw [he] at h'
  exact AddCircle.hasIntervalIntegral_preimage T s h'

theorem intervalIntegral_add_eq (hf : Periodic f T) (t s : ℝ)
    (h : IntervalIntegralExists f volume t (t + T) := by interval_integral_exists) :
    (∫ x in t..t + T, f x) =
      intervalIntegral f s (s + T) volume (hf.hasIntervalIntegral_add h.choose_spec s
        ).intervalIntegralExists :=
  (hf.hasIntervalIntegral_add (hasIntervalIntegral_intervalIntegral h) s).intervalIntegral_eq.symm

theorem intervalIntegral_add_eq_add (hf : Periodic f T) (t s : ℝ)
    (h : IntervalIntegralExists f volume t (t + T)) (hs : IntervalIntegralExists f volume t s) :
    intervalIntegral f t (s + T) volume
      (hs.trans (hf.hasIntervalIntegral_add h.choose_spec s).intervalIntegralExists) =
        (∫ x in t..s, f x) + ∫ x in t..t + T, f x :=
  ((hasIntervalIntegral_intervalIntegral hs).trans
    (hf.hasIntervalIntegral_add (hasIntervalIntegral_intervalIntegral h) s)).intervalIntegral_eq

theorem hasIntervalIntegral_add_zsmul {t : ℝ} {v : E} (hf : Periodic f T)
    (h : HasIntervalIntegral f v volume t (t + T)) (n : ℤ) :
    HasIntervalIntegral f (n • v) volume t (t + n • T) := by
  have hn (m : ℕ) (s : ℝ) : HasIntervalIntegral f (m • v) volume s (s + m • T) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simpa only [succ_nsmul, ← add_assoc] using
        ih.trans (hf.hasIntervalIntegral_add h (s + m • T))
  cases n with
  | ofNat n => simpa using hn n t
  | negSucc n =>
    simpa only [negSucc_zsmul, add_assoc, neg_add_cancel, add_zero] using
      (hn (n + 1) (t + -((n + 1) • T))).symm

theorem intervalIntegral_add_zsmul_eq (hf : Periodic f T) (n : ℤ) (t : ℝ)
    (h : IntervalIntegralExists f volume t (t + T) := by interval_integral_exists) :
    intervalIntegral f t (t + n • T) volume
      (hf.hasIntervalIntegral_add_zsmul h.choose_spec n).intervalIntegralExists =
        n • ∫ x in t..t + T, f x :=
  (hf.hasIntervalIntegral_add_zsmul (hasIntervalIntegral_intervalIntegral h) n).intervalIntegral_eq

section RealValued

open Filter

variable {g : ℝ → ℝ}
variable (hg : Periodic g T)
include hg

private theorem primitive_remainder (h : IntervalIntegrable g volume 0 T)
    (hT : 0 < T) (t : ℝ) :
    let p := fun r ↦ intervalIntegral g 0 r volume
      ((hg.intervalIntegrable₀ hT.ne' h) 0 r).intervalIntegralExists
    ∃ r ∈ Icc 0 T, p t = p r + ⌊t / T⌋ • p T := by
  intro p
  let r := Int.fract (t / T) * T
  refine ⟨r, mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT), ?_⟩
  have hw : HasIntervalIntegral g (p T) volume 0 (0 + T) := by
    rw [zero_add]
    exact h.hasIntervalIntegral
  have hs := (hg.intervalIntegrable₀ hT.ne' h 0 r).hasIntervalIntegral.trans
    (hg.hasIntervalIntegral_add_zsmul (hg.hasIntervalIntegral_add hw r) ⌊t / T⌋)
  rw [show r + ⌊t / T⌋ • T = t from Int.fract_div_mul_self_add_zsmul_eq T t] at hs
  exact hs.intervalIntegral_eq

private theorem primitive_bound (h : IntervalIntegrable g volume 0 T) (hT : 0 < T)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    |intervalIntegral g 0 r volume ((hg.intervalIntegrable₀ hT.ne' h) 0 r).intervalIntegralExists|
      ≤ intervalIntegral (fun x ↦ |g x|) 0 T volume h.norm.intervalIntegralExists :=
  (abs_integral_le_integral_abs hr.1 (hg.intervalIntegrable₀ hT.ne' h 0 r)).trans
    (integral_mono_interval le_rfl hr.1 hr.2 (ae_of_all _ fun _ ↦ abs_nonneg _) h.norm)

theorem sInf_add_zsmul_le_integral_of_pos (h : IntervalIntegrable g volume 0 T)
    (hT : 0 < T) (t : ℝ) :
    let p := fun r ↦ intervalIntegral g 0 r volume
      ((hg.intervalIntegrable₀ hT.ne' h) 0 r).intervalIntegralExists
    sInf (p '' Icc 0 T) + ⌊t / T⌋ • p T ≤ p t := by
  intro p
  obtain ⟨r, hr, he⟩ := hg.primitive_remainder h hT t
  have hb : BddBelow (p '' Icc 0 T) := by
    refine ⟨-intervalIntegral (fun x ↦ |g x|) 0 T volume h.norm.intervalIntegralExists, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hg.primitive_bound h hT hx)).1
  exact (add_le_add_left (csInf_le hb (mem_image_of_mem p hr)) _).trans_eq he.symm

theorem integral_le_sSup_add_zsmul_of_pos (h : IntervalIntegrable g volume 0 T)
    (hT : 0 < T) (t : ℝ) :
    let p := fun r ↦ intervalIntegral g 0 r volume
      ((hg.intervalIntegrable₀ hT.ne' h) 0 r).intervalIntegralExists
    p t ≤ sSup (p '' Icc 0 T) + ⌊t / T⌋ • p T := by
  intro p
  obtain ⟨r, hr, he⟩ := hg.primitive_remainder h hT t
  have hb : BddAbove (p '' Icc 0 T) := by
    refine ⟨intervalIntegral (fun x ↦ |g x|) 0 T volume h.norm.intervalIntegralExists, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hg.primitive_bound h hT hx)).2
  exact he.trans_le (add_le_add_left (le_csSup hb (mem_image_of_mem p hr)) _)

theorem tendsto_atTop_intervalIntegral_of_pos (h : IntervalIntegrable g volume 0 T)
    (h₀ : 0 < ∫ x in 0..T, g x) (hT : 0 < T) :
    Tendsto (fun t ↦ intervalIntegral g 0 t volume
      ((hg.intervalIntegrable₀ hT.ne' h) 0 t).intervalIntegralExists) atTop atTop := by
  let p := fun t ↦ intervalIntegral g 0 t volume
    ((hg.intervalIntegrable₀ hT.ne' h) 0 t).intervalIntegralExists
  apply tendsto_atTop_mono (hg.sInf_add_zsmul_le_integral_of_pos h hT)
  apply atTop.tendsto_atTop_add_const_left (sInf (p '' Icc 0 T))
  apply Tendsto.atTop_zsmul_const h₀
  exact tendsto_floor_atTop.comp (tendsto_id.atTop_mul_const (inv_pos.mpr hT))

theorem tendsto_atTop_intervalIntegral_of_pos' (h : IntervalIntegrable g volume 0 T)
    (h₀ : ∀ x, 0 < g x) (hT : 0 < T) :
    Tendsto (fun t ↦ intervalIntegral g 0 t volume
      ((hg.intervalIntegrable₀ hT.ne' h) 0 t).intervalIntegralExists) atTop atTop :=
  hg.tendsto_atTop_intervalIntegral_of_pos h (intervalIntegral_pos_of_pos h h₀ hT) hT

theorem tendsto_atBot_intervalIntegral_of_pos (h : IntervalIntegrable g volume 0 T)
    (h₀ : 0 < ∫ x in 0..T, g x) (hT : 0 < T) :
    Tendsto (fun t ↦ intervalIntegral g 0 t volume
      ((hg.intervalIntegrable₀ hT.ne' h) 0 t).intervalIntegralExists) atBot atBot := by
  let p := fun t ↦ intervalIntegral g 0 t volume
    ((hg.intervalIntegrable₀ hT.ne' h) 0 t).intervalIntegralExists
  apply tendsto_atBot_mono (hg.integral_le_sSup_add_zsmul_of_pos h hT)
  apply atBot.tendsto_atBot_add_const_left (sSup (p '' Icc 0 T))
  apply Tendsto.atBot_zsmul_const h₀
  exact tendsto_floor_atBot.comp (tendsto_id.atBot_mul_const (inv_pos.mpr hT))

theorem tendsto_atBot_intervalIntegral_of_pos' (h : IntervalIntegrable g volume 0 T)
    (h₀ : ∀ x, 0 < g x) (hT : 0 < T) :
    Tendsto (fun t ↦ intervalIntegral g 0 t volume
      ((hg.intervalIntegrable₀ hT.ne' h) 0 t).intervalIntegralExists) atBot atBot :=
  hg.tendsto_atBot_intervalIntegral_of_pos h (intervalIntegral_pos_of_pos h h₀ hT) hT

end RealValued

end Periodic

end Function
