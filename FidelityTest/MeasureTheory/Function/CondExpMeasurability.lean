/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith

/-!
# Descent of conditional expectations through a Borel embedding

A σ-compact normed space has Borel image in its completion. No completeness assumption
on the original space is needed in the positive test.

For the converse boundary, select a Vitali set of positive outer measure and zero inner
measure. Enlarge the Borel σ-algebra so that this set is null. In a separable subspace
of continuous functions, the location of a corner then obstructs descent. Every term
is its own conditional expectation, but the integrable limit admits no version there.
-/

open Set MeasureTheory Filter
open scoped Topology ENNReal Pointwise

noncomputable section
namespace CondExpMeasurability

section Descent

-- Neither the index type nor the measure needs countability assumptions. The two
-- σ-algebras can be unrelated, and the embedding need not respect any algebraic structure.
example {α β γ ι : Type*} [TopologicalSpace β] [TopologicalSpace γ]
    [TopologicalSpace.IsCompletelyMetrizableSpace γ]
    {m m₀ : SigmaAlgebra α} {μ : Measure[m₀] α} {j : β → γ} {g : α → β}
    (hj : Topology.IsEmbedding j) (hr : range j ∈ borel γ)
    {u : Filter ι} [NeBot u] [IsCountablyGenerated u] {F : ι → α → β}
    (hF : ∀ i, AEStronglyMeasurable[m] (F i) μ)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) u (𝓝 (g x))) :
    AEStronglyMeasurable[m] g μ :=
  hj.aestronglyMeasurable_of_tendsto_ae hr hF hg

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m m₀ : SigmaAlgebra α} {μ : Measure[m₀] α} {F G : ℕ → α → E} {f g : α → E}

-- The condition on the representative is exact even for a non-Borel image.
example {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] {j : E → Y}
    (hj : Topology.IsEmbedding j) {H : α → Y} (hH : StronglyMeasurable[m] H)
    (he : j ∘ g =ᵐ[μ] H) (hm : m ≤ m₀) (h : ∀ n, IsCondExp m μ (F n) (G n))
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (b : α → ℝ) (hb : Integrable b μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x))) :
    IsCondExp m μ f g ↔ ∃ s ∈ m, (∀ᵐ x ∂μ, x ∈ s) ∧ MapsTo H s (range j) := by
  rw [← hj.aestronglyMeasurable_iff_exists_mapsTo hH he]
  exact ⟨fun hv ↦ hv.aestronglyMeasurable,
    IsCondExp.of_tendsto_of_aestronglyMeasurable hm h hF b hb hbound hf hg⟩

open UniformSpace in
-- The embedding into the completion works, for instance, for a countable union of
-- finite-dimensional real subspaces. No output dominator or measurable limit is supplied.
example [SigmaCompactSpace E] (hm : m ≤ m₀) (h : ∀ n, IsCondExp m μ (F n) (G n))
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (b : α → ℝ) (hb : Integrable b μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x))) :
    IsCondExp m μ f g := by
  let j : E →ₗᵢ[ℝ] Completion E := Completion.toComplₗᵢ
  refine IsCondExp.of_tendsto_of_borel_range j.isometry.isEmbedding ?_ hm h hF b hb hbound hf hg
  borelize (Completion E)
  obtain ⟨K, hK, hU⟩ := isSigmaCompact_range j.continuous
  rw [← hU]
  exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet

end Descent

/-! ### A separable normed space where the limit has no version -/

/-- Pick one irrational in the unit interval from each class modulo rational translations.
The representatives have positive outer measure but contain no Borel set of positive measure. -/
private theorem exists_bad_set : ∃ V : Set ℝ, V ⊆ Ioo (0 : ℝ) 1 ∧ (∀ q : ℚ, (q : ℝ) ∉ V) ∧
    volume V ≠ 0 ∧ ∀ B : Set ℝ, MeasurableSet B → B ⊆ V → volume B = 0 := by
  let D := Ioo (0 : ℝ) 1 \ range (fun q : ℚ ↦ (q : ℝ))
  let R : Setoid D := {
    r := fun x y ↦ ∃ q : ℚ, (q : ℝ) = x.val - y.val
    iseqv := {
      refl := fun x ↦ ⟨0, by simp⟩
      symm := by
        rintro x y ⟨q, hq⟩
        exact ⟨-q, by rw [Rat.cast_neg, hq, neg_sub]⟩
      trans := by
        rintro x y z ⟨q, hq⟩ ⟨p, hp⟩
        exact ⟨q + p, by rw [Rat.cast_add, hq, hp, sub_add_sub_cancel]⟩
    }
  }
  let V := range (fun c : Quotient R ↦ c.out.val)
  have hVD : V ⊆ D := by
    rintro _ ⟨c, rfl⟩
    exact c.out.property
  refine ⟨V, hVD.trans sdiff_subset, fun q hq ↦ (hVD hq).2 ⟨q, rfl⟩, ?_, ?_⟩
  · intro hV
    have hD : D ⊆ ⋃ q : ℚ, (fun t : ℝ ↦ (q : ℝ) + t) ⁻¹' V := by
      intro x hx
      let c := Quotient.mk R (⟨x, hx⟩ : D)
      have he : R.r c.out ⟨x, hx⟩ := Quotient.exact (Quotient.out_eq c)
      obtain ⟨q, hq⟩ := he
      exact mem_iUnion.mpr ⟨q, c, (eq_sub_iff_add_eq.mp hq).symm⟩
    have hnull : volume D = 0 := measure_mono_null hD
      (measure_iUnion_null fun q ↦ (measure_preimage_add volume (q : ℝ) V).trans hV)
    have hrat := (countable_range fun q : ℚ ↦ (q : ℝ)).measure_zero volume
    have hI : volume (Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null (subset_sdiff_union _ _) (measure_union_null hnull hrat)
    simp [Real.volume_Ioo] at hI
  · intro B hB hBV
    by_contra hpos
    have hsub := Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hB (pos_of_ne_zero hpos)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsub
    obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
    have hqB : (q : ℝ) ∈ B - B := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq]
      exact hqε
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp hqB
    obtain ⟨c, rfl⟩ := hBV hx
    obtain ⟨d, rfl⟩ := hBV hy
    have hcd : c = d := (Quotient.out_eq c).symm.trans
      ((Quotient.sound (show R.r c.out d.out from ⟨q, hxy.symm⟩)).trans (Quotient.out_eq d))
    rw [hcd, sub_self] at hxy
    exact hq.ne hxy

/-- Enlarge the Borel sigma-algebra so that almost every point is in [0,1] ∖ V.
The restriction to the Borel sets is ordinary Lebesgue measure on [0,1]. -/
private theorem exists_extension (V : Set ℝ)
    (hnull : ∀ B : Set ℝ, MeasurableSet B → B ⊆ V → volume B = 0) :
    ∃ (m₀ : SigmaAlgebra ℝ) (μ : Measure[m₀] ℝ),
      borel ℝ ≤ m₀ ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 ∧ x ∉ V) ∧
      ∀ B : Set ℝ, B ∈ borel ℝ → μ B = volume (B ∩ Icc (0 : ℝ) 1) := by
  let I := Icc (0 : ℝ) 1
  let T := I \ V
  let ρ := OuterMeasure.restrict T (volume : Measure ℝ).toOuterMeasure
  have hρ (B : Set ℝ) : ρ B = volume (B ∩ T) := by
    exact (OuterMeasure.restrict_apply _ _ _).trans (Measure.toOuterMeasure_apply _ _)
  let μ : Measure[ρ.caratheodory] ℝ := ρ.toMeasure (ms := ρ.caratheodory) le_rfl
  have hm : borel ℝ ≤ ρ.caratheodory := by
    intro B hB
    apply (ρ.isCaratheodory_iff).mpr
    intro A
    rw [hρ, hρ, hρ, show A ∩ B ∩ T = A ∩ T ∩ B by ext; simp [and_assoc, and_comm],
      show (A \ B) ∩ T = (A ∩ T) \ B by ext; simp [and_assoc, and_comm]]
    exact (measure_inter_add_sdiff (μ := volume) (A ∩ T) hB).symm
  have hT : Tᶜ ∈ ρ.caratheodory := by
    apply (ρ.isCaratheodory_iff).mpr
    intro A
    rw [hρ, hρ, hρ, show A ∩ Tᶜ ∩ T = ∅ by ext; simp,
      show (A \ Tᶜ) ∩ T = A ∩ T by ext; simp]
    simp
  have hμ (B : Set ℝ) (hB : MeasurableSet B) : μ B = volume (B ∩ I) := by
    rw [toMeasure_apply (ms := ρ.caratheodory) ρ le_rfl (hm hB), hρ]
    let H := toMeasurable volume (B ∩ T)
    have hH : MeasurableSet H := measurableSet_toMeasurable _ _
    have he : volume ((B ∩ I) \ H) = 0 := by
      refine hnull _ ((hB.inter measurableSet_Icc).diff hH) ?_
      intro x hx
      by_contra hn
      exact hx.2 (subset_toMeasurable _ _ ⟨hx.1.1, hx.1.2, hn⟩)
    apply le_antisymm (measure_mono (inter_subset_inter_right B sdiff_subset))
    rw [← measure_inter_add_sdiff (μ := volume) (B ∩ I) hH, he, add_zero]
    exact (measure_mono (inter_subset_right (s := B ∩ I) (t := H))).trans_eq
      (measure_toMeasurable (B ∩ T))
  refine ⟨ρ.caratheodory, μ, hm, ⟨?_⟩, ?_, hμ⟩
  · rw [hμ _ MeasurableSet.univ, univ_inter, Real.volume_Icc]
    simp
  · change ∀ᵐ x ∂μ, x ∈ T
    rw [ae_iff]
    change μ Tᶜ = 0
    rw [toMeasure_apply (ms := ρ.caratheodory) ρ le_rfl hT, hρ, compl_inter_self, measure_empty]

/-- Round down to multiples of 1/(n+1). Each approximation preserves the unit interval. -/
private theorem exists_grid : ∃ q : ℕ → ℝ → ℚ, (∀ n, Measurable (q n)) ∧
    (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, (q n x : ℝ) ∈ Icc (0 : ℝ) 1) ∧
    ∀ x : ℝ, Tendsto (fun n ↦ (q n x : ℝ)) atTop (𝓝 x) := by
  let d : ℕ → ℤ := fun n ↦ (n : ℤ) + 1
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hp (n : ℕ) : (0 : ℝ) < d n := Int.cast_pos.mpr (hd n)
  let q : ℕ → ℝ → ℚ := fun n x ↦ Rat.fractionInt ⌊x * (d n : ℝ)⌋ (d n) (hd n).ne'
  have cast (n : ℕ) (x : ℝ) : (q n x : ℝ) =
      Checked.div (⌊x * (d n : ℝ)⌋ : ℝ) (d n : ℝ) (hp n).ne'.isUnit :=
    Rat.cast_fractionInt ..
  have le (n : ℕ) (x : ℝ) : (q n x : ℝ) ≤ x := by
    rw [cast, div_le_iff₀ (hp n)]
    exact Int.floor_le _
  refine ⟨q, ?_, ?_, ?_⟩
  · intro n
    exact (measurable_of_countable (fun a : ℤ ↦ Rat.fractionInt a (d n) (hd n).ne')).comp
      (measurable_id.mul_const (d n : ℝ)).floor
  · intro n x hx
    refine ⟨?_, (le n x).trans hx.2⟩
    rw [cast, le_div_iff₀ (hp n), zero_mul]
    exact Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg hx.1 (hp n).le))
  · intro x
    have htop : Tendsto (fun n ↦ (d n : ℝ)) atTop atTop := by
      simpa only [d, Int.cast_add, Int.cast_natCast, Int.cast_one, Function.comp_def,
        Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hl : Tendsto (fun n ↦ x - Checked.inv (d n : ℝ) (hp n).ne'.isUnit)
        atTop (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub (htop.fun_inv_tendsto_atTop (h0 := fun n ↦ (hp n).ne'.isUnit))
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ (fun n ↦ le n x)
    intro n
    change x - Checked.inv (d n : ℝ) (hp n).ne'.isUnit ≤ (q n x : ℝ)
    rw [cast, le_div_iff₀ (hp n), sub_mul, inv_mul_cancel₀]
    exact sub_le_iff_le_add.mpr (Int.lt_floor_add_one _).le

/-- The ambient Banach space of continuous functions on the unit interval. -/
private abbrev Target := C(Set.Icc (0 : ℝ) 1, ℝ)

/-- At each point of V the symmetric second difference vanishes for all sufficiently
small increments. The radius may depend on both the function and the point. -/
private def midpointSubspace (V : Set ℝ) : Submodule ℝ Target where
  carrier := {f | ∀ v : Icc (0 : ℝ) 1, (v : ℝ) ∈ V →
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
      ∀ (hp : (v : ℝ) + h ∈ Icc (0 : ℝ) 1) (hm : (v : ℝ) - h ∈ Icc (0 : ℝ) 1),
        f ⟨_, hp⟩ + f ⟨_, hm⟩ = f v + f v}
  zero_mem' := by
    intro v _
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ rfl⟩
  add_mem' := by
    intro f g hf hg v hv
    obtain ⟨a, ha, hfa⟩ := hf v hv
    obtain ⟨b, hb, hgb⟩ := hg v hv
    refine ⟨min a b, lt_min ha hb, fun h hh hd hp hm ↦ ?_⟩
    simp only [ContinuousMap.add_apply]
    rw [add_add_add_comm, hfa h hh (lt_min_iff.mp hd).1 hp hm,
      hgb h hh (lt_min_iff.mp hd).2 hp hm, add_add_add_comm]
  smul_mem' := by
    intro c f hf v hv
    obtain ⟨d, hd, hfd⟩ := hf v hv
    refine ⟨d, hd, fun h hh he hp hm ↦ ?_⟩
    simp only [ContinuousMap.smul_apply, ← smul_add, hfd h hh he hp hm]

/-- A moving corner at x violates the midpoint identity precisely when x belongs to V. -/
private theorem exists_curve (V : Set ℝ) (hV : V ⊆ Ioo (0 : ℝ) 1) :
    ∃ (E : Submodule ℝ Target) (J : ℝ → Target),
      Continuous J ∧ (∀ x ∈ Icc (0 : ℝ) 1, ‖J x‖ ≤ 1) ∧ ∀ x, J x ∈ E ↔ x ∉ V := by
  let J : ℝ → Target := fun x ↦
    ⟨fun s ↦ |(s : ℝ) - x|, (continuous_subtype_val.sub continuous_const).abs⟩
  refine ⟨midpointSubspace V, J, ?_, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((continuous_subtype_val.comp continuous_snd).sub continuous_fst).abs
  · intro x hx
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun s ↦ ?_
    change ‖|(s : ℝ) - x|‖ ≤ 1
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [s.property.1, s.property.2, hx.1, hx.2]
  · intro hJ hx
    obtain ⟨hx₀, hx₁⟩ := hV hx
    obtain ⟨d, hd, hfd⟩ := hJ ⟨x, hx₀.le, hx₁.le⟩ hx
    obtain ⟨h, hh, hlt⟩ := exists_between (lt_min hd (lt_min hx₀ (sub_pos.mpr hx₁)))
    obtain ⟨hlt, hhx⟩ := lt_min_iff.mp hlt
    obtain ⟨h₀, h₁⟩ := lt_min_iff.mp hhx
    have hp : x + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hm : x - h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have he := hfd h hh hlt hp hm
    change |x + h - x| + |x - h - x| = |x - x| + |x - x| at he
    rw [abs_of_pos (by linarith : 0 < x + h - x),
      abs_of_neg (by linarith : x - h - x < 0), sub_self, abs_zero] at he
    linarith
  · intro hx v hv
    have hne : (v : ℝ) ≠ x := fun he ↦ hx (he ▸ hv)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨x - v, sub_pos.mpr hlt, fun h hh hd hp hm ↦ ?_⟩
      change |(v : ℝ) + h - x| + |(v : ℝ) - h - x| = |(v : ℝ) - x| + |(v : ℝ) - x|
      rw [abs_of_neg (by linarith : (v : ℝ) + h - x < 0),
        abs_of_neg (by linarith : (v : ℝ) - h - x < 0), abs_of_neg (sub_neg.mpr hlt)]
      linarith
    · refine ⟨(v : ℝ) - x, sub_pos.mpr hlt, fun h hh hd hp hm ↦ ?_⟩
      change |(v : ℝ) + h - x| + |(v : ℝ) - h - x| = |(v : ℝ) - x| + |(v : ℝ) - x|
      rw [abs_of_pos (by linarith : 0 < (v : ℝ) + h - x),
        abs_of_pos (by linarith : 0 < (v : ℝ) - h - x), abs_of_pos (sub_pos.mpr hlt)]
      linarith

/-- If a linear embedding makes the function relatively measurable, every version
must agree with the function, by uniqueness after applying the embedding. -/
private theorem no_version {α E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {m m₀ : SigmaAlgebra α} {μ : Measure[m₀] α} {f : α → E}
    (hm : m ≤ m₀) (j : E →L[ℝ] B) (hinj : Function.Injective j)
    (hf : Integrable f μ) (hj : AEStronglyMeasurable[m] (j ∘ f) μ)
    (hbad : ¬ AEStronglyMeasurable[m] f μ) :
    ¬ ∃ g, IsCondExp m μ f g := by
  rintro ⟨g, hg⟩
  have hjf := j.integrable_comp hf
  have he := (hg.comp_continuousLinearMap hf j).ae_eq hm hjf (isCondExp_self hj)
  apply hbad
  apply hg.aestronglyMeasurable.congr
  filter_upwards [he] with x hx
  exact hinj hx

/-- The example takes G = F and g = f. Even a different E-valued version is impossible. -/
private theorem counterexample :
    ∃ (m₀ : SigmaAlgebra ℝ) (μ : Measure[m₀] ℝ) (E : Submodule ℝ Target)
      (F : ℕ → ℝ → E) (f : ℝ → E),
      borel ℝ ≤ m₀ ∧ IsProbabilityMeasure μ ∧
      TopologicalSpace.SeparableSpace E ∧ ¬ CompleteSpace E ∧
      (∀ n, StronglyMeasurable[borel ℝ] (F n)) ∧
      (∀ n, IsCondExp (borel ℝ) μ (F n) (F n)) ∧
      (∀ n, AEStronglyMeasurable (F n) μ) ∧
      Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ ∧
      (∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) ∧
      Integrable f μ ∧ ¬ AEStronglyMeasurable[borel ℝ] f μ ∧
      ¬ ∃ g, IsCondExp (borel ℝ) μ f g := by
  classical
  obtain ⟨V, hV, hirr, hpos, hnull⟩ := exists_bad_set
  obtain ⟨E, J, hJ, hnorm, hE⟩ := exists_curve V hV
  obtain ⟨q, hq, hqI, hqLim⟩ := exists_grid
  let j := E.subtypeL
  let w : ℚ → E := fun r ↦ ⟨J r, (hE r).mpr (hirr r)⟩
  let F : ℕ → ℝ → E := fun n ↦ w ∘ q n
  let f : ℝ → E := fun x ↦
    if hx : x ∈ Icc (0 : ℝ) 1 ∧ x ∉ V then ⟨J x, (hE x).mpr hx.2⟩ else 0
  have hf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1 ∧ x ∉ V) : j (f x) = J x := by
    simp only [f, dite_eq_left hx]
    rfl
  have hF (n : ℕ) : StronglyMeasurable[borel ℝ] (F n) :=
    (StronglyMeasurable.of_discrete (f := w)).comp_measurable (hq n)
  have hJm : StronglyMeasurable[borel ℝ] J := hJ.stronglyMeasurable
  obtain ⟨m₀, μ, hm, hprob, hT, hμ⟩ := exists_extension V hnull
  have hself (n : ℕ) : IsCondExp (borel ℝ) μ (F n) (F n) :=
    isCondExp_self (hF n).aestronglyMeasurable
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((hF n).mono hm).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ 1 :=
    hT.mono fun x hx ↦ hnorm _ (hqI n x hx.1)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) := by
    filter_upwards [hT] with x hx
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n ↦ J (q n x)) atTop (𝓝 (j (f x)))
    rw [hf _ hx]
    exact (hJ.tendsto x).comp (hqLim x)
  have hone : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const _
  have hj : j ∘ f =ᵐ[μ] J := hT.mono fun x hx ↦ hf x hx
  have hint : Integrable f μ := by
    refine hone.mono' (aestronglyMeasurable_of_tendsto_ae _ hmeas hlim) ?_
    filter_upwards [hT] with x hx
    change ‖j (f x)‖ ≤ 1
    rw [hf x hx]
    exact hnorm x hx.1
  have hjEmb : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal
  have hbad : ¬ AEStronglyMeasurable[borel ℝ] f μ := by
    rw [hjEmb.aestronglyMeasurable_iff_exists_mapsTo hJm hj]
    rintro ⟨s, hs, hsμ, hmem⟩
    have hc : μ sᶜ = 0 := ae_iff.mp hsμ
    rw [hμ _ ((borel ℝ).compl_mem hs)] at hc
    apply hpos
    refine measure_mono_null ?_ hc
    intro x hx
    refine ⟨fun hxs ↦ ?_, (hV hx).1.le, (hV hx).2.le⟩
    obtain ⟨u, hu⟩ := hmem hxs
    exact (hE x).mp (by rw [← hu]; exact u.property) hx
  refine ⟨m₀, μ, E, F, f, hm, hprob, inferInstance, ?_, hF, hself, hmeas, hone, hbound,
    hlim, hint, hbad, ?_⟩
  · intro hcomplete
    exact hbad (IsCondExp.of_tendsto hm hself hmeas _ hone hbound hlim hlim).aestronglyMeasurable
  · exact no_version hm j hjEmb.injective hint
      (hJm.aestronglyMeasurable.congr hj.symm) hbad

-- Deleting only the relative measurability premise fails already in universe zero.
example :
    ¬ ∀ {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {m m₀ : SigmaAlgebra α} {μ : Measure[m₀] α} {f g : α → E}, m ≤ m₀ →
      ∀ {F G : ℕ → α → E}, (∀ n, IsCondExp m μ (F n) (G n)) →
      (∀ n, AEStronglyMeasurable (F n) μ) → ∀ bF : α → ℝ, Integrable bF μ →
      (∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bF x) →
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) →
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x))) →
      IsCondExp m μ f g := by
  intro claim
  obtain ⟨m₀, μ, E, F, f, hm, _, _, _, _, hself, hmeas, hone, hbound, hlim, _, _, hnone⟩ :=
    counterexample
  exact hnone ⟨f, claim hm hself hmeas _ hone hbound hlim hlim⟩

end CondExpMeasurability
