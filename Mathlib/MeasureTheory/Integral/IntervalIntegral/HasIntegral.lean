/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Patrick Massot, Sébastien Gouëzel, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Evaluation
public import Mathlib.MeasureTheory.Integral.Bochner.Measure
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Topology

import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Existence of oriented interval integrals

The notation `∫ x in a..b, f x ∂μ` asks for a value in the target. The domain is
`IntervalIntegralExists f μ a b`. The predicate `IntervalIntegrable` only concerns integrability
of the norm and a.e. strong measurability. When the target is complete it implies existence.

`HasIntervalIntegral f v μ a b` specifies a value by the Bochner integral on
`Set.uIoc a b`, with sign determined by orientation. Both `IntervalIntegrable` and
`IntervalIntegralExists` are symmetric and transitive. Any two of the three integrals on
`a..b`, `b..c` and `a..c` determine the third, even in an incomplete target. The existence of
the integral on the whole interval alone need not ensure existence on either piece.

The half-open convention counts each atom at a subdivision point exactly once.
In particular, for a probability measure `μ` the integral of the constant one is the
difference of the cumulative distribution function at the two endpoints.
-/

@[expose] public section


noncomputable section

open MeasureTheory Set Filter Function TopologicalSpace

open scoped Topology Filter ENNReal Interval NNReal

variable {ι 𝕜 ε ε' E F A : Type*} [NormedAddCommGroup E]
  [TopologicalSpace ε] [ENormedAddMonoid ε] [TopologicalSpace ε'] [ENormedAddMonoid ε']

/-!
### Integrability on an interval
-/


/-- A function `f` is called *interval integrable* with respect to a measure `μ` on an unordered
interval `a..b` if it is integrable on both intervals `(a, b]` and `(b, a]`. One of these
intervals is always empty, so this property is equivalent to `f` being integrable on
`(min a b, max a b]`. -/
def IntervalIntegrable (f : ℝ → ε) (μ : Measure ℝ) (a b : ℝ) : Prop :=
  IntegrableOn f (Ioc a b) μ ∧ IntegrableOn f (Ioc b a) μ

/-!
## Basic iff's for `IntervalIntegrable`
-/
section

variable [PseudoMetrizableSpace ε] {f : ℝ → ε} {a b : ℝ} {μ : Measure ℝ}

/-- A function is interval integrable with respect to a given measure `μ` on `a..b` if and
  only if it is integrable on `uIoc a b` with respect to `μ`. This is an equivalent
  definition of `IntervalIntegrable`. -/
theorem intervalIntegrable_iff : IntervalIntegrable f μ a b ↔ IntegrableOn f (Ι a b) μ := by
  rw [uIoc_eq_union, integrableOn_union, IntervalIntegrable]

/-- If a function is interval integrable with respect to a given measure `μ` on `a..b` then
  it is integrable on `uIoc a b` with respect to `μ`. -/
theorem IntervalIntegrable.def' (h : IntervalIntegrable f μ a b) : IntegrableOn f (Ι a b) μ :=
  intervalIntegrable_iff.mp h

theorem intervalIntegrable_congr_ae {g : ℝ → ε} (h : f =ᵐ[μ.restrict (Ι a b)] g) :
    IntervalIntegrable f μ a b ↔ IntervalIntegrable g μ a b := by
  rw [intervalIntegrable_iff, integrableOn_congr_fun_ae h, intervalIntegrable_iff]

theorem intervalIntegrable_congr_uIoo [NullSingletonClass μ] {g : ℝ → ε} (h : EqOn f g (uIoo a b)) :
    IntervalIntegrable f μ a b ↔ IntervalIntegrable g μ a b := by
  apply intervalIntegrable_congr_ae
  rw [uIoc, ← restrict_Ioo_eq_restrict_Ioc]
  apply ae_restrict_of_forall_mem measurableSet_Ioo h

theorem IntervalIntegrable.congr_ae {g : ℝ → ε} (hf : IntervalIntegrable f μ a b)
    (h : f =ᵐ[μ.restrict (Ι a b)] g) :
    IntervalIntegrable g μ a b := by
  rwa [← intervalIntegrable_congr_ae h]

theorem IntervalIntegrable.congr_uIoo [NullSingletonClass μ] {g : ℝ → ε}
    (hf : IntervalIntegrable f μ a b) (h : EqOn f g (uIoo a b)) : IntervalIntegrable g μ a b :=
  intervalIntegrable_congr_uIoo h |>.mp hf

theorem intervalIntegrable_congr {g : ℝ → ε} (h : EqOn f g (Ι a b)) :
    IntervalIntegrable f μ a b ↔ IntervalIntegrable g μ a b :=
  intervalIntegrable_congr_ae <| (ae_restrict_mem measurableSet_uIoc).mono h

alias ⟨IntervalIntegrable.congr, _⟩ := intervalIntegrable_congr

/-- Interval integrability is invariant when functions change along discrete sets. -/
theorem IntervalIntegrable.congr_codiscreteWithin {g : ℝ → ε} [NullSingletonClass μ]
    (h : f =ᶠ[codiscreteWithin (Ι a b)] g) (hf : IntervalIntegrable f μ a b) :
    IntervalIntegrable g μ a b :=
  hf.congr_ae (ae_restrict_le_codiscreteWithin measurableSet_Ioc h)

/-- Interval integrability is invariant when functions change along discrete sets. -/
theorem intervalIntegrable_congr_codiscreteWithin {g : ℝ → ε} [NullSingletonClass μ]
    (h : f =ᶠ[codiscreteWithin (Ι a b)] g) :
    IntervalIntegrable f μ a b ↔ IntervalIntegrable g μ a b :=
  ⟨(IntervalIntegrable.congr_codiscreteWithin h ·),
    (IntervalIntegrable.congr_codiscreteWithin h.symm ·)⟩

theorem intervalIntegrable_iff_integrableOn_Ioc_of_le (hab : a ≤ b) :
    IntervalIntegrable f μ a b ↔ IntegrableOn f (Ioc a b) μ := by
  rw [intervalIntegrable_iff, uIoc_of_le hab]

theorem intervalIntegrable_iff' [NullSingletonClass μ] (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f μ a b ↔ IntegrableOn f (uIcc a b) μ := by
  rw [intervalIntegrable_iff, ← Icc_min_max, uIoc, integrableOn_Icc_iff_integrableOn_Ioc h]

theorem intervalIntegrable_iff_integrableOn_Icc_of_le [NullSingletonClass μ]
    (hab : a ≤ b) (ha : ‖f a‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f μ a b ↔ IntegrableOn f (Icc a b) μ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc ha]

theorem intervalIntegrable_iff_integrableOn_Ico_of_le [NullSingletonClass μ]
    (hab : a ≤ b) (ha : ‖f a‖ₑ ≠ ∞ := by finiteness) (hb : ‖f b‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f μ a b ↔ IntegrableOn f (Ico a b) μ := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab ha,
    integrableOn_Icc_iff_integrableOn_Ico hb]

theorem intervalIntegrable_iff_integrableOn_Ioo_of_le [NullSingletonClass μ]
    (hab : a ≤ b) (ha : ‖f a‖ₑ ≠ ∞ := by finiteness) (hb : ‖f b‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f μ a b ↔ IntegrableOn f (Ioo a b) μ := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab ha,
    integrableOn_Icc_iff_integrableOn_Ioo ha hb]

omit [PseudoMetrizableSpace ε] in
/-- If a function is integrable with respect to a given measure `μ` then it is interval integrable
  with respect to `μ` on `uIcc a b`. -/
theorem MeasureTheory.Integrable.intervalIntegrable (hf : Integrable f μ) :
    IntervalIntegrable f μ a b :=
  ⟨hf.integrableOn, hf.integrableOn⟩

omit [PseudoMetrizableSpace ε] in
theorem MeasureTheory.IntegrableOn.intervalIntegrable (hf : IntegrableOn f [[a, b]] μ) :
    IntervalIntegrable f μ a b :=
  ⟨hf.mono_set (Ioc_subset_Icc_self.trans Icc_subset_uIcc),
    hf.mono_set (Ioc_subset_Icc_self.trans Icc_subset_uIcc')⟩

theorem intervalIntegrable_const_iff {c : ε} (hc : ‖c‖ₑ ≠ ⊤ := by finiteness) :
    IntervalIntegrable (fun _ => c) μ a b ↔ c = 0 ∨ μ (Ι a b) < ∞ := by
  simp [intervalIntegrable_iff, integrableOn_const_iff hc]

@[simp]
theorem intervalIntegrable_const [IsLocallyFiniteMeasure μ] {c : E} :
    IntervalIntegrable (fun _ => c) μ a b :=
  intervalIntegrable_const_iff (by simp) |>.2 <| Or.inr measure_Ioc_lt_top

protected theorem IntervalIntegrable.zero : IntervalIntegrable (0 : ℝ → E) μ a b :=
  (intervalIntegrable_const_iff <| by finiteness).mpr <| .inl rfl

end

/-!
## Basic properties of interval integrability
- interval integrability is symmetric, reflexive, transitive
- monotonicity and strong measurability of the interval integral
- if `f` is interval integrable, so are its absolute value and norm
- arithmetic properties
-/
namespace IntervalIntegrable

section

variable {f : ℝ → ε} {a b c d : ℝ} {μ ν : Measure ℝ}

@[symm]
nonrec theorem symm (h : IntervalIntegrable f μ a b) : IntervalIntegrable f μ b a :=
  h.symm

theorem symm_iff : IntervalIntegrable f μ a b ↔ IntervalIntegrable f μ b a := ⟨.symm, .symm⟩

@[refl, simp]
theorem refl : IntervalIntegrable f μ a a := by constructor <;> simp

variable [PseudoMetrizableSpace ε]

@[trans]
theorem trans {a b c : ℝ} (hab : IntervalIntegrable f μ a b) (hbc : IntervalIntegrable f μ b c) :
    IntervalIntegrable f μ a c :=
  ⟨(hab.1.union hbc.1).mono_set Ioc_subset_Ioc_union_Ioc,
    (hbc.2.union hab.2).mono_set Ioc_subset_Ioc_union_Ioc⟩

theorem trans_iff (h : b ∈ [[a, c]]) :
    IntervalIntegrable f μ a c ↔ IntervalIntegrable f μ a b ∧ IntervalIntegrable f μ b c := by
  simp only [intervalIntegrable_iff, ← integrableOn_union, uIoc_union_uIoc h]

theorem trans_iterate_Ico {a : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hint : ∀ k ∈ Ico m n, IntervalIntegrable f μ (a k) (a <| k + 1)) :
    IntervalIntegrable f μ (a m) (a n) := by
  revert hint
  refine Nat.le_induction ?_ ?_ n hmn
  · simp
  · intro p hp IH h
    exact (IH fun k hk => h k (Ico_subset_Ico_right p.le_succ hk)).trans (h p (by simp [hp]))

theorem trans_iterate {a : ℕ → ℝ} {n : ℕ}
    (hint : ∀ k < n, IntervalIntegrable f μ (a k) (a <| k + 1)) :
    IntervalIntegrable f μ (a 0) (a n) :=
  trans_iterate_Ico bot_le fun k hk => hint k hk.2

theorem neg {f : ℝ → E} (h : IntervalIntegrable f μ a b) : IntervalIntegrable (-f) μ a b :=
  ⟨h.1.neg, h.2.neg⟩

omit [PseudoMetrizableSpace ε] in
theorem enorm (h : IntervalIntegrable f μ a b) : IntervalIntegrable (‖f ·‖ₑ) μ a b :=
  ⟨h.1.enorm, h.2.enorm⟩

theorem norm {f : ℝ → E} (h : IntervalIntegrable f μ a b) : IntervalIntegrable (‖f ·‖) μ a b :=
  ⟨h.1.norm, h.2.norm⟩

theorem intervalIntegrable_enorm_iff {μ : Measure ℝ} {a b : ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict (Ι a b))) :
    IntervalIntegrable (fun t => ‖f t‖ₑ) μ a b ↔ IntervalIntegrable f μ a b := by
  simp_rw [intervalIntegrable_iff, IntegrableOn, integrable_enorm_iff hf]

theorem intervalIntegrable_norm_iff {f : ℝ → E} {μ : Measure ℝ} {a b : ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict (Ι a b))) :
    IntervalIntegrable (fun t => ‖f t‖) μ a b ↔ IntervalIntegrable f μ a b := by
  simp_rw [intervalIntegrable_iff, IntegrableOn, integrable_norm_iff hf]

theorem abs {f : ℝ → ℝ} (h : IntervalIntegrable f μ a b) :
    IntervalIntegrable (fun x => |f x|) μ a b :=
  h.norm

theorem mono (hf : IntervalIntegrable f ν a b) (h1 : [[c, d]] ⊆ [[a, b]]) (h2 : μ ≤ ν) :
    IntervalIntegrable f μ c d :=
  intervalIntegrable_iff.mpr <| hf.def'.mono (uIoc_subset_uIoc_of_uIcc_subset_uIcc h1) h2

theorem mono_measure (hf : IntervalIntegrable f ν a b) (h : μ ≤ ν) : IntervalIntegrable f μ a b :=
  hf.mono Subset.rfl h

theorem mono_set (hf : IntervalIntegrable f μ a b) (h : [[c, d]] ⊆ [[a, b]]) :
    IntervalIntegrable f μ c d :=
  hf.mono h le_rfl

theorem mono_set_ae (hf : IntervalIntegrable f μ a b) (h : Ι c d ≤ᵐ[μ] Ι a b) :
    IntervalIntegrable f μ c d :=
  intervalIntegrable_iff.mpr <| hf.def'.mono_set_ae h

theorem mono_set' (hf : IntervalIntegrable f μ a b) (hsub : Ι c d ⊆ Ι a b) :
    IntervalIntegrable f μ c d :=
  hf.mono_set_ae <| Eventually.of_forall hsub

theorem mono_fun_enorm [PseudoMetrizableSpace ε'] {g : ℝ → ε'}
    (hf : IntervalIntegrable f μ a b) (hgm : AEStronglyMeasurable g (μ.restrict (Ι a b)))
    (hle : (‖g ·‖ₑ) ≤ᵐ[μ.restrict (Ι a b)] (‖f ·‖ₑ)) : IntervalIntegrable g μ a b :=
  intervalIntegrable_iff.2 <| hf.def'.integrable.mono_enorm hgm hle

theorem mono_fun {f : ℝ → E} [NormedAddCommGroup F] {g : ℝ → F} (hf : IntervalIntegrable f μ a b)
    (hgm : AEStronglyMeasurable g (μ.restrict (Ι a b)))
    (hle : (fun x => ‖g x‖) ≤ᵐ[μ.restrict (Ι a b)] fun x => ‖f x‖) : IntervalIntegrable g μ a b :=
  intervalIntegrable_iff.2 <| hf.def'.integrable.mono hgm hle

-- XXX: the best spelling of this lemma may look slightly different (e.gl, with different domain)
theorem mono_fun_enorm' {f : ℝ → ε} {g : ℝ → ℝ≥0∞} (hg : IntervalIntegrable g μ a b)
    (hfm : AEStronglyMeasurable f (μ.restrict (Ι a b)))
    (hle : (fun x => ‖f x‖ₑ) ≤ᵐ[μ.restrict (Ι a b)] g) : IntervalIntegrable f μ a b :=
  intervalIntegrable_iff.2 <| hg.def'.integrable.mono_enorm hfm hle

theorem mono_fun' {f : ℝ → E} {g : ℝ → ℝ} (hg : IntervalIntegrable g μ a b)
    (hfm : AEStronglyMeasurable f (μ.restrict (Ι a b)))
    (hle : (fun x => ‖f x‖) ≤ᵐ[μ.restrict (Ι a b)] g) : IntervalIntegrable f μ a b :=
  intervalIntegrable_iff.2 <| hg.def'.integrable.mono' hfm hle

omit [PseudoMetrizableSpace ε] in
protected theorem aestronglyMeasurable (h : IntervalIntegrable f μ a b) :
    AEStronglyMeasurable f (μ.restrict (Ioc a b)) :=
  h.1.aestronglyMeasurable

omit [PseudoMetrizableSpace ε] in
protected theorem aestronglyMeasurable' (h : IntervalIntegrable f μ a b) :
    AEStronglyMeasurable f (μ.restrict (Ioc b a)) :=
  h.2.aestronglyMeasurable

omit [PseudoMetrizableSpace ε] in
protected theorem aestronglyMeasurable_restrict_uIoc (h : IntervalIntegrable f μ a b) :
    AEStronglyMeasurable f (μ.restrict (uIoc a b)) := by
  by_cases hab : a ≤ b
  · rw [uIoc_of_le hab]; exact h.aestronglyMeasurable
  · rw [uIoc_of_ge (by linarith)]; exact h.aestronglyMeasurable'

end

variable [NormedRing A] {f g : ℝ → ε} {a b : ℝ} {μ : Measure ℝ}

theorem smul {R : Type*} [NormedAddCommGroup R] [SMulZeroClass R E] [IsBoundedSMul R E] {f : ℝ → E}
    (h : IntervalIntegrable f μ a b) (r : R) :
    IntervalIntegrable (r • f) μ a b :=
  ⟨h.1.smul r, h.2.smul r⟩

@[simp]
theorem add [ContinuousAdd ε] (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ a b) :
    IntervalIntegrable (fun x => f x + g x) μ a b :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

@[simp]
theorem sub {f g : ℝ → E} (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ a b) :
    IntervalIntegrable (fun x => f x - g x) μ a b :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem sum {ε} [TopologicalSpace ε] [ENormedAddCommMonoid ε] [ContinuousAdd ε]
    (s : Finset ι) {f : ι → ℝ → ε} (h : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (∑ i ∈ s, f i) μ a b :=
  ⟨integrable_finsetSum' s fun i hi => (h i hi).1, integrable_finsetSum' s fun i hi => (h i hi).2⟩

/-- Finite sums of interval integrable functions are interval integrable. -/
@[simp]
protected theorem finsum
    {ε} [TopologicalSpace ε] [ENormedAddCommMonoid ε] [ContinuousAdd ε]
    {f : ι → ℝ → ε} (hf : Function.HasFiniteSupport f)
    (h : ∀ i, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (∑ᶠ i, f i) μ a b := by
  rw [finsum_eq_sum f hf]
  exact IntervalIntegrable.sum _ fun i _ ↦ h i

section Mul

theorem mul_continuousOn {f g : ℝ → A} (hf : IntervalIntegrable f μ a b)
    (hg : ContinuousOn g [[a, b]]) : IntervalIntegrable (fun x => f x * g x) μ a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.mul_continuousOn_of_subset hg measurableSet_Ioc isCompact_uIcc Ioc_subset_Icc_self

theorem continuousOn_mul {f g : ℝ → A} (hf : IntervalIntegrable f μ a b)
    (hg : ContinuousOn g [[a, b]]) : IntervalIntegrable (fun x => g x * f x) μ a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.continuousOn_mul_of_subset hg isCompact_uIcc measurableSet_Ioc Ioc_subset_Icc_self

@[simp]
theorem const_mul {f : ℝ → A} (hf : IntervalIntegrable f μ a b) (c : A) :
    IntervalIntegrable (fun x => c * f x) μ a b :=
  hf.continuousOn_mul continuousOn_const

@[simp]
theorem mul_const {f : ℝ → A} (hf : IntervalIntegrable f μ a b) (c : A) :
    IntervalIntegrable (fun x => f x * c) μ a b :=
  hf.mul_continuousOn continuousOn_const

end Mul

section SMul

variable {f : ℝ → 𝕜} {g : ℝ → E} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

theorem smul_continuousOn (hf : IntervalIntegrable f μ a b)
    (hg : ContinuousOn g [[a, b]]) : IntervalIntegrable (fun x => f x • g x) μ a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.smul_continuousOn_of_subset hg measurableSet_Ioc isCompact_uIcc Ioc_subset_Icc_self

theorem continuousOn_smul (hg : IntervalIntegrable g μ a b)
    (hf : ContinuousOn f [[a, b]]) : IntervalIntegrable (fun x => f x • g x) μ a b := by
  rw [intervalIntegrable_iff] at hg ⊢
  exact hg.continuousOn_smul_of_subset hf isCompact_uIcc measurableSet_Ioc Ioc_subset_Icc_self

end SMul

@[simp]
theorem div_const {𝕜 : Type*} {f : ℝ → 𝕜} [NormedDivisionRing 𝕜] (h : IntervalIntegrable f μ a b)
    (c : 𝕜) {hc : IsUnit c} : IntervalIntegrable (fun x => f x / c) μ a b := by
  simpa only [div_eq_mul_inv₀] using mul_const h c⁻¹

variable [PseudoMetrizableSpace ε]

theorem comp_mul_left (hf : IntervalIntegrable f volume a b) {c : ℝ} {hc : IsUnit c}
    (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness)
    (h' : ‖f (c * min (a / c) (b / c))‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable (fun x => f (c * x)) volume (a / c) (b / c) := by
  rw [intervalIntegrable_iff' h] at hf
  rw [intervalIntegrable_iff' h'] at ⊢
  have hi : c⁻¹ ≠ 0 := hc.inv₀.ne_zero
  have hmeasure : ENNReal.ofReal |c⁻¹| ≠ 0 :=
    fun hz ↦ (not_le_of_gt (abs_pos.mpr hi)) (ENNReal.ofReal_eq_zero.mp hz)
  have A : MeasurableEmbedding fun x => x * c⁻¹ :=
    (Homeomorph.mulRight₀ _ hi).isClosedEmbedding.measurableEmbedding
  rw [← Real.smul_map_volume_mul_right hi, IntegrableOn, Measure.restrict_smul,
    integrable_smul_measure hmeasure ENNReal.ofReal_ne_top,
    ← IntegrableOn, MeasurableEmbedding.integrableOn_map_iff A]
  convert! hf using 1
  · ext x
    simp [← mul_assoc, mul_comm c x]
  · rw [preimage_mul_const_uIcc hi]
    simp [div_eq_mul_inv₀, inv_inv₀]

-- Note that `h'` is **not** implied by `h` if `c` is negative.
-- TODO: generalise this lemma to enorms!
theorem comp_mul_left_iff {f : ℝ → E} {c : ℝ} {hc : IsUnit c}
    (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness)
    (h' : ‖f (c * min (a / c) (b / c))‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable (fun x ↦ f (c * x)) volume (a / c) (b / c) ↔
      IntervalIntegrable f volume a b := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ hi.comp_mul_left h h'⟩
  have hinv := hc.inv₀
  have ha : a / c / c⁻¹ = a := by simp only [div_div₀, mul_inv_cancel₀, div_one₀]
  have hb : b / c / c⁻¹ = b := by simp only [div_div₀, mul_inv_cancel₀, div_one₀]
  have hcancel (x : ℝ) : c * (c⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀, one_mul]
  simpa only [ha, hb, hcancel] using hi.comp_mul_left (c := c⁻¹) (hc := hinv) h'
    (by simpa only [ha, hb, hcancel] using h)

theorem comp_mul_right (hf : IntervalIntegrable f volume a b) {c : ℝ} {hc : IsUnit c}
    (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness)
    (h' : ‖f (c * min (a / c) (b / c))‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable (fun x => f (x * c)) volume (a / c) (b / c) := by
  simpa only [mul_comm] using comp_mul_left hf h h'

theorem comp_add_right (hf : IntervalIntegrable f volume a b) (c : ℝ)
    (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable (fun x ↦ f (x + c)) volume (a - c) (b - c) := by
  have h' : ‖f (min (a - c) (b - c) + c)‖ₑ ≠ ⊤ := by
    rw [min_sub_sub_right, sub_add, sub_self, sub_zero]
    exact h
  wlog hab : a ≤ b generalizing a b
  · apply IntervalIntegrable.symm (this hf.symm ?_ ?_ (le_of_not_ge hab))
    · rw [min_comm]; exact h
    · rw [min_comm]; exact h'
  rw [intervalIntegrable_iff' h] at hf
  rw [intervalIntegrable_iff' h'] at ⊢
  have A : MeasurableEmbedding fun x => x + c :=
    (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  rw [← map_add_right_eq_self volume c] at hf
  convert! (MeasurableEmbedding.integrableOn_map_iff A).mp hf using 1
  rw [preimage_add_const_uIcc]

theorem comp_add_right_iff {c : ℝ} (h : ‖f (min a b + c)‖ₑ ≠ ⊤ := by finiteness) :
    IntervalIntegrable (fun x ↦ f (x + c)) volume a b
      ↔ IntervalIntegrable f volume (a + c) (b + c) where
  mp hf := by simpa using hf.comp_add_right (-c)
  mpr hf := by
    have : ‖f (min (a + c) (b + c))‖ₑ ≠ ⊤ := by rwa [min_add_add_right]
    simpa using hf.comp_add_right c

theorem comp_add_left (hf : IntervalIntegrable f volume a b) (c : ℝ)
    (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable (fun x ↦ f (c + x)) volume (a - c) (b - c) := by
  simpa [add_comm] using IntervalIntegrable.comp_add_right hf c h

theorem comp_add_left_iff {c : ℝ} (h : ‖f (min a b)‖ₑ ≠ ⊤ := by finiteness) :
    IntervalIntegrable (fun x ↦ f (c + x)) volume (a - c) (b - c)
      ↔ IntervalIntegrable f volume a b := by
  simp_rw [add_comm c]
  rw [IntervalIntegrable.comp_add_right_iff (by grind)]
  simp

theorem comp_sub_right (hf : IntervalIntegrable f volume a b) (c : ℝ)
    (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable (fun x ↦ f (x - c)) volume (a + c) (b + c) := by
  simpa only [sub_neg_eq_add] using! IntervalIntegrable.comp_add_right hf (-c) h

theorem comp_sub_right_iff {c : ℝ} (h : ‖f (min a b)‖ₑ ≠ ⊤ := by finiteness) :
    IntervalIntegrable (fun x ↦ f (x - c)) volume (a + c) (b + c)
      ↔ IntervalIntegrable f volume a b := by
  simp_rw [sub_eq_add_neg]
  rw [IntervalIntegrable.comp_add_right_iff (by grind)]
  simp

-- TODO: generalise this lemma to enorms!
theorem iff_comp_neg {f : ℝ → E} (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f volume a b ↔ IntervalIntegrable (fun x ↦ f (-x)) volume (-a) (-b) := by
  simpa only [neg_one_mul, div_neg₀, div_one₀] using
    (comp_mul_left_iff (c := -1) (hc := isUnit_one.neg) h (by finiteness)).symm

-- TODO: generalise this lemma to enorms!
theorem comp_sub_left {f : ℝ → E} (hf : IntervalIntegrable f volume a b) (c : ℝ)
    (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable (fun x ↦ f (c - x)) volume (c - a) (c - b) := by
  simpa only [neg_sub, ← sub_eq_add_neg] using (iff_comp_neg (by simp)).mp (hf.comp_add_left c h)

-- TODO: generalise this lemma to enorms!
theorem comp_sub_left_iff {f : ℝ → E} (c : ℝ) (h : ‖f (min a b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable (fun x => f (c - x)) volume (c - a) (c - b) ↔
      IntervalIntegrable f volume a b :=
  ⟨fun h ↦ by simpa using h.comp_sub_left c, (.comp_sub_left · c h)⟩

end IntervalIntegrable

/-!
## Continuous functions are interval integrable
-/
section

variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

theorem ContinuousOn.intervalIntegrable {u : ℝ → E} {a b : ℝ} (hu : ContinuousOn u (uIcc a b)) :
    IntervalIntegrable u μ a b :=
  (ContinuousOn.integrableOn_Icc hu).intervalIntegrable

theorem ContinuousOn.intervalIntegrable_of_Icc {u : ℝ → E} {a b : ℝ} (h : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) : IntervalIntegrable u μ a b :=
  ContinuousOn.intervalIntegrable ((uIcc_of_le h).symm ▸ hu)

/-- A continuous function on `ℝ` is `IntervalIntegrable` with respect to any locally finite measure
`ν` on ℝ. -/
theorem Continuous.intervalIntegrable {u : ℝ → E} (hu : Continuous u) (a b : ℝ) :
    IntervalIntegrable u μ a b :=
  hu.continuousOn.intervalIntegrable

end

/-!
## Monotone and antitone functions are integral integrable
-/
section

variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] [ConditionallyCompleteLinearOrder E]
  [OrderTopology E] [SecondCountableTopology E]

theorem MonotoneOn.intervalIntegrable {u : ℝ → E} {a b : ℝ} (hu : MonotoneOn u (uIcc a b)) :
    IntervalIntegrable u μ a b := by
  rw [intervalIntegrable_iff]
  exact (hu.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self

theorem AntitoneOn.intervalIntegrable {u : ℝ → E} {a b : ℝ} (hu : AntitoneOn u (uIcc a b)) :
    IntervalIntegrable u μ a b := by
  rw [intervalIntegrable_iff]
  exact (hu.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self

theorem Monotone.intervalIntegrable {u : ℝ → E} {a b : ℝ} (hu : Monotone u) :
    IntervalIntegrable u μ a b :=
  (hu.monotoneOn _).intervalIntegrable

theorem Antitone.intervalIntegrable {u : ℝ → E} {a b : ℝ} (hu : Antitone u) :
    IntervalIntegrable u μ a b :=
  (hu.antitoneOn _).intervalIntegrable

end

/-!
## Interval integrability of functions with even or odd parity
-/
section

variable {f : ℝ → E}

/-- An even function is interval integrable (with respect to the volume measure) on every interval
of the form `0..x` if it is interval integrable (with respect to the volume measure) on every
interval of the form `0..x`, for positive `x`.

See `intervalIntegrable_of_even` for a stronger result. -/
lemma intervalIntegrable_of_even₀ (h₁f : ∀ x, f x = f (-x))
    (h₂f : ∀ x, 0 < x → IntervalIntegrable f volume 0 x)
    {t : ℝ} (ht : ‖f (min 0 t)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f volume 0 t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [IntervalIntegrable.iff_comp_neg ht]
    conv => arg 1; intro t; rw [← h₁f]
    simp [h₂f (-t) (by simp [h])]
  · rw [h]
  · exact h₂f t h

/-- An even function is interval integrable (with respect to the volume measure) on every interval
if it is interval integrable (with respect to the volume measure) on every interval of the form
`0..x`, for positive `x`. -/
theorem intervalIntegrable_of_even
    (h₁f : ∀ x, f x = f (-x)) (h₂f : ∀ x, 0 < x → IntervalIntegrable f volume 0 x) {a b : ℝ}
    (ha : ‖f (min 0 a)‖ₑ ≠ ∞ := by finiteness) (hb : ‖f (min 0 b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f volume a b :=
  -- Split integral and apply lemma
  (intervalIntegrable_of_even₀ h₁f h₂f ha).symm.trans (b := 0)
    (intervalIntegrable_of_even₀ h₁f h₂f hb)

/-- An odd function is interval integrable (with respect to the volume measure) on every interval
of the form `0..x` if it is interval integrable (with respect to the volume measure) on every
interval of the form `0..x`, for positive `x`.

See `intervalIntegrable_of_odd` for a stronger result. -/
lemma intervalIntegrable_of_odd₀ (h₁f : ∀ x, -f x = f (-x))
    (h₂f : ∀ x, 0 < x → IntervalIntegrable f volume 0 x) {t : ℝ}
    (ht : ‖f (min 0 t)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f volume 0 t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [IntervalIntegrable.iff_comp_neg]
    conv => arg 1; intro t; rw [← h₁f]
    apply IntervalIntegrable.neg
    simp [h₂f (-t) (by simp [h])]
  · rw [h]
  · exact h₂f t h

/-- An odd function is interval integrable (with respect to the volume measure) on every interval
iff it is interval integrable (with respect to the volume measure) on every interval of the form
`0..x`, for positive `x`. -/
theorem intervalIntegrable_of_odd
    (h₁f : ∀ x, -f x = f (-x)) (h₂f : ∀ x, 0 < x → IntervalIntegrable f volume 0 x) {a b : ℝ}
    (ha : ‖f (min 0 a)‖ₑ ≠ ∞ := by finiteness) (hb : ‖f (min 0 b)‖ₑ ≠ ∞ := by finiteness) :
    IntervalIntegrable f volume a b :=
  -- Split integral and apply lemma
  (intervalIntegrable_of_odd₀ h₁f h₂f ha).symm.trans (intervalIntegrable_of_odd₀ h₁f h₂f hb)

end

/-!
## Limits of intervals
-/

/-- Let `l'` be a measurably generated filter; let `l` be a of filter such that each `s ∈ l'`
eventually includes `Ioc u v` as both `u` and `v` tend to `l`. Let `μ` be a measure finite at `l'`.

Suppose that `f : ℝ → E` has a finite limit at `l' ⊓ ae μ`. Then `f` is interval integrable on
`u..v` provided that both `u` and `v` tend to `l`.

Typeclass instances allow Lean to find `l'` based on `l` but not vice versa, so
`apply Tendsto.eventually_intervalIntegrable_ae` will generate goals `Filter ℝ` and
`TendstoIxxClass Ioc ?m_1 l'`. -/
theorem Filter.Tendsto.eventually_intervalIntegrable_ae {f : ℝ → E} {μ : Measure ℝ}
    {l l' : Filter ℝ} (hfm : StronglyMeasurableAtFilter f l' μ) [TendstoIxxClass Ioc l l']
    [IsMeasurablyGenerated l'] (hμ : μ.FiniteAtFilter l') {c : E} (hf : Tendsto f (l' ⊓ ae μ) (𝓝 c))
    {u v : ι → ℝ} {lt : Filter ι} (hu : Tendsto u lt l) (hv : Tendsto v lt l) :
    ∀ᶠ t in lt, IntervalIntegrable f μ (u t) (v t) :=
  have := (hf.integrableAtFilter_ae hfm hμ).eventually
  ((hu.Ioc hv).eventually this).and <| (hv.Ioc hu).eventually this

/-- Let `l'` be a measurably generated filter; let `l` be a of filter such that each `s ∈ l'`
eventually includes `Ioc u v` as both `u` and `v` tend to `l`. Let `μ` be a measure finite at `l'`.

Suppose that `f : ℝ → E` has a finite limit at `l`. Then `f` is interval integrable on `u..v`
provided that both `u` and `v` tend to `l`.

Typeclass instances allow Lean to find `l'` based on `l` but not vice versa, so
`apply Tendsto.eventually_intervalIntegrable` will generate goals `Filter ℝ` and
`TendstoIxxClass Ioc ?m_1 l'`. -/
theorem Filter.Tendsto.eventually_intervalIntegrable {f : ℝ → E} {μ : Measure ℝ} {l l' : Filter ℝ}
    (hfm : StronglyMeasurableAtFilter f l' μ) [TendstoIxxClass Ioc l l'] [IsMeasurablyGenerated l']
    (hμ : μ.FiniteAtFilter l') {c : E} (hf : Tendsto f l' (𝓝 c)) {u v : ι → ℝ} {lt : Filter ι}
    (hu : Tendsto u lt l) (hv : Tendsto v lt l) : ∀ᶠ t in lt, IntervalIntegrable f μ (u t) (v t) :=
  (hf.mono_left inf_le_left).eventually_intervalIntegrable_ae hfm hμ hu hv

/-! ### Existence in the target -/

namespace MeasureTheory

variable [NormedSpace ℝ E] {f : ℝ → E}
  {v w : E} {μ : Measure ℝ} {a b c : ℝ}

/-- The oriented integral of `f` from `a` to `b` is `v`. The underlying measure is restricted
to the half-open interval with the smaller endpoint excluded. -/
def HasIntervalIntegral (f : ℝ → E) (v : E) (μ : Measure ℝ) (a b : ℝ) : Prop :=
  HasBochnerIntegral f (if a ≤ b then v else -v) (μ.restrict (Ι a b))

/-- Existence in the given target of the oriented integral from `a` to `b`. -/
def IntervalIntegralExists (f : ℝ → E) (μ : Measure ℝ) (a b : ℝ) : Prop :=
  ∃ v, HasIntervalIntegral f v μ a b

theorem HasIntervalIntegral.intervalIntegralExists (h : HasIntervalIntegral f v μ a b) :
    IntervalIntegralExists f μ a b :=
  ⟨v, h⟩

theorem HasIntervalIntegral.intervalIntegrable (h : HasIntervalIntegral f v μ a b) :
    IntervalIntegrable f μ a b :=
  intervalIntegrable_iff.mpr (HasBochnerIntegral.integrable h)

theorem HasIntervalIntegral.unique (h : HasIntervalIntegral f v μ a b)
    (h' : HasIntervalIntegral f w μ a b) : v = w := by
  have he := HasBochnerIntegral.unique h h'
  by_cases hab : a ≤ b <;> simpa [hab] using he

theorem hasIntervalIntegral_iff_of_le (hab : a ≤ b) :
    HasIntervalIntegral f v μ a b ↔ HasBochnerIntegral f v (μ.restrict (Ioc a b)) := by
  rw [HasIntervalIntegral, uIoc_of_le hab, ite_eq_left hab]

theorem HasIntervalIntegral.refl : HasIntervalIntegral f 0 μ a a := by
  rw [hasIntervalIntegral_iff_of_le le_rfl, Ioc_self, Measure.restrict_empty]
  exact HasBochnerIntegral.zero.congr (by simp [Filter.EventuallyEq])

@[simp]
theorem hasIntervalIntegral_self_iff : HasIntervalIntegral f v μ a a ↔ v = 0 :=
  ⟨fun h ↦ h.unique .refl, fun h ↦ h.symm ▸ HasIntervalIntegral.refl⟩

theorem hasIntervalIntegral_iff_of_ge (hba : b ≤ a) :
    HasIntervalIntegral f v μ a b ↔ HasBochnerIntegral f (-v) (μ.restrict (Ioc b a)) := by
  rcases hba.eq_or_lt with rfl | h
  · rw [← hasIntervalIntegral_iff_of_le le_rfl, hasIntervalIntegral_self_iff,
      hasIntervalIntegral_self_iff, neg_eq_zero]
  · rw [HasIntervalIntegral, uIoc_of_ge h.le, ite_eq_right h.not_ge]

theorem HasIntervalIntegral.symm (h : HasIntervalIntegral f v μ a b) :
    HasIntervalIntegral f (-v) μ b a := by
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_ge hab, neg_neg]
    exact (hasIntervalIntegral_iff_of_le hab).mp h
  · exact (hasIntervalIntegral_iff_of_le hba).mpr ((hasIntervalIntegral_iff_of_ge hba).mp h)

private theorem HasIntervalIntegral.trans_of_le (h₁ : HasIntervalIntegral f v μ a b)
    (h₂ : HasIntervalIntegral f w μ b c) (hac : a ≤ c) :
    HasIntervalIntegral f (v + w) μ a c := by
  rw [hasIntervalIntegral_iff_of_le hac]
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab] at h₁
    rcases le_total b c with hbc | hcb
    · rw [hasIntervalIntegral_iff_of_le hbc] at h₂
      rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
      exact h₁.union h₂ (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    · rw [hasIntervalIntegral_iff_of_ge hcb] at h₂
      rw [← Ioc_union_Ioc_eq_Ioc hac hcb] at h₁
      simpa only [sub_neg_eq_add] using
        h₁.left_of_union h₂ (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
  · rw [hasIntervalIntegral_iff_of_ge hba] at h₁
    rw [hasIntervalIntegral_iff_of_le (hba.trans hac), ← Ioc_union_Ioc_eq_Ioc hba hac] at h₂
    simpa only [sub_neg_eq_add, add_comm w v] using
      h₂.right_of_union h₁ (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc

/-- Addition of adjacent interval integrals in any endpoint order. -/
theorem HasIntervalIntegral.trans (h₁ : HasIntervalIntegral f v μ a b)
    (h₂ : HasIntervalIntegral f w μ b c) : HasIntervalIntegral f (v + w) μ a c := by
  rcases le_total a c with hac | hca
  · exact h₁.trans_of_le h₂ hac
  · simpa only [neg_add_rev, neg_neg] using (h₂.symm.trans_of_le h₁.symm hca).symm

theorem HasIntervalIntegral.left_of_trans (h : HasIntervalIntegral f v μ a c)
    (h₂ : HasIntervalIntegral f w μ b c) : HasIntervalIntegral f (v - w) μ a b := by
  rw [sub_eq_add_neg]
  exact h.trans h₂.symm

theorem HasIntervalIntegral.right_of_trans (h : HasIntervalIntegral f v μ a c)
    (h₁ : HasIntervalIntegral f w μ a b) : HasIntervalIntegral f (v - w) μ b c := by
  rw [sub_eq_add_neg, add_comm]
  exact h₁.symm.trans h

/-- Existence depends on the actual restricted measure, independently of orientation. -/
theorem intervalIntegralExists_iff :
    IntervalIntegralExists f μ a b ↔ BochnerIntegralExists f (μ.restrict (Ι a b)) := by
  constructor
  · rintro ⟨v, hv⟩
    exact HasBochnerIntegral.bochnerIntegralExists hv
  · rintro ⟨v, hv⟩
    by_cases hab : a ≤ b
    · exact ⟨v, by simpa only [HasIntervalIntegral, ite_eq_left hab] using hv⟩
    · exact ⟨-v, by simpa only [HasIntervalIntegral, ite_eq_right hab, neg_neg] using hv⟩

namespace IntervalIntegralExists

theorem intervalIntegrable (h : IntervalIntegralExists f μ a b) : IntervalIntegrable f μ a b :=
  h.choose_spec.intervalIntegrable

@[simp]
theorem refl : IntervalIntegralExists f μ a a :=
  HasIntervalIntegral.refl.intervalIntegralExists

theorem symm (h : IntervalIntegralExists f μ a b) : IntervalIntegralExists f μ b a :=
  h.choose_spec.symm.intervalIntegralExists

theorem trans (h₁ : IntervalIntegralExists f μ a b) (h₂ : IntervalIntegralExists f μ b c) :
    IntervalIntegralExists f μ a c :=
  (h₁.choose_spec.trans h₂.choose_spec).intervalIntegralExists

theorem left_of_trans (h : IntervalIntegralExists f μ a c) (h₂ : IntervalIntegralExists f μ b c) :
    IntervalIntegralExists f μ a b :=
  h.trans h₂.symm

theorem right_of_trans (h : IntervalIntegralExists f μ a c) (h₁ : IntervalIntegralExists f μ a b) :
    IntervalIntegralExists f μ b c :=
  h₁.symm.trans h

end IntervalIntegralExists
variable {g : ℝ → E}

namespace HasIntervalIntegral

theorem congr_ae (h : HasIntervalIntegral f v μ a b) (hfg : f =ᵐ[μ.restrict (Ι a b)] g) :
    HasIntervalIntegral g v μ a b :=
  HasBochnerIntegral.congr h hfg

theorem add (h : HasIntervalIntegral f v μ a b) (h' : HasIntervalIntegral g w μ a b) :
    HasIntervalIntegral (f + g) (v + w) μ a b := by
  rcases le_total a b with hab | hba
  · simp only [hasIntervalIntegral_iff_of_le hab] at *
    exact h.add h'
  · simp only [hasIntervalIntegral_iff_of_ge hba] at *
    rw [neg_add]
    exact h.add h'

theorem neg (h : HasIntervalIntegral f v μ a b) :
    HasIntervalIntegral (-f) (-v) μ a b := by
  rcases le_total a b with hab | hba
  · simp only [hasIntervalIntegral_iff_of_le hab] at *
    exact h.neg
  · simp only [hasIntervalIntegral_iff_of_ge hba] at *
    exact h.neg

theorem sub (h : HasIntervalIntegral f v μ a b) (h' : HasIntervalIntegral g w μ a b) :
    HasIntervalIntegral (f - g) (v - w) μ a b := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℝ → E} {z : ι → E}
    (h : ∀ i ∈ s, HasIntervalIntegral (u i) (z i) μ a b) :
    HasIntervalIntegral (∑ i ∈ s, u i) (∑ i ∈ s, z i) μ a b := by
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab]
    exact HasBochnerIntegral.sum fun i hi ↦ (hasIntervalIntegral_iff_of_le hab).mp (h i hi)
  · rw [hasIntervalIntegral_iff_of_ge hba, ← Finset.sum_neg_distrib]
    exact HasBochnerIntegral.sum fun i hi ↦ (hasIntervalIntegral_iff_of_ge hba).mp (h i hi)

theorem continuousLinearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : HasIntervalIntegral f v μ a b) (T : E →L[ℝ] F) :
    HasIntervalIntegral (T ∘ f) (T v) μ a b := by
  rcases le_total a b with hab | hba
  · simp only [hasIntervalIntegral_iff_of_le hab] at *
    exact h.continuousLinearMap T
  · simp only [hasIntervalIntegral_iff_of_ge hba] at *
    rw [← map_neg]
    exact h.continuousLinearMap T

theorem smul {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    [SMulCommClass ℝ R E] (h : HasIntervalIntegral f v μ a b) (r : R) :
    HasIntervalIntegral (fun x ↦ r • f x) (r • v) μ a b :=
  h.continuousLinearMap (r • ContinuousLinearMap.id ℝ E)

end HasIntervalIntegral

namespace IntervalIntegralExists

theorem congr_ae (h : IntervalIntegralExists f μ a b) (hfg : f =ᵐ[μ.restrict (Ι a b)] g) :
    IntervalIntegralExists g μ a b :=
  (h.choose_spec.congr_ae hfg).intervalIntegralExists

theorem add (h : IntervalIntegralExists f μ a b) (h' : IntervalIntegralExists g μ a b) :
    IntervalIntegralExists (f + g) μ a b :=
  (h.choose_spec.add h'.choose_spec).intervalIntegralExists

theorem neg (h : IntervalIntegralExists f μ a b) : IntervalIntegralExists (-f) μ a b :=
  h.choose_spec.neg.intervalIntegralExists

theorem sub (h : IntervalIntegralExists f μ a b) (h' : IntervalIntegralExists g μ a b) :
    IntervalIntegralExists (f - g) μ a b :=
  (h.choose_spec.sub h'.choose_spec).intervalIntegralExists

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℝ → E}
    (h : ∀ i ∈ s, IntervalIntegralExists (u i) μ a b) :
    IntervalIntegralExists (∑ i ∈ s, u i) μ a b := by
  classical
  have hs : HasIntervalIntegral (∑ i ∈ s.attach, u i.val)
      (∑ i ∈ s.attach, (h i.val i.property).choose) μ a b :=
    HasIntervalIntegral.sum (u := fun i : s ↦ u i.val) (fun i _ ↦ (h i.val i.property).choose_spec)
  rw [Finset.sum_attach] at hs
  exact hs.intervalIntegralExists

theorem continuousLinearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IntervalIntegralExists f μ a b) (T : E →L[ℝ] F) :
    IntervalIntegralExists (T ∘ f) μ a b :=
  (h.choose_spec.continuousLinearMap T).intervalIntegralExists

theorem smul {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    [SMulCommClass ℝ R E] (h : IntervalIntegralExists f μ a b) (r : R) :
    IntervalIntegralExists (fun x ↦ r • f x) μ a b :=
  (h.choose_spec.smul r).intervalIntegralExists

theorem bochnerIntegralExists (h : IntervalIntegralExists f μ a b) :
    BochnerIntegralExists f (μ.restrict (Ι a b)) :=
  intervalIntegralExists_iff.mp h

theorem bochnerIntegralExists_of_le (h : IntervalIntegralExists f μ a b) (hab : a ≤ b) :
    BochnerIntegralExists f (μ.restrict (Ioc a b)) :=
  ((hasIntervalIntegral_iff_of_le hab).mp h.choose_spec).bochnerIntegralExists

end IntervalIntegralExists

theorem _root_.IntervalIntegrable.intervalIntegralExists [CompleteSpace E]
    (hf : IntervalIntegrable f μ a b) : IntervalIntegralExists f μ a b :=
  intervalIntegralExists_iff.mpr (Integrable.bochnerIntegralExists hf.def')

theorem HasIntervalIntegral.zero : HasIntervalIntegral (0 : ℝ → E) 0 μ a b := by
  simp only [HasIntervalIntegral, neg_zero, ite_self]
  exact HasBochnerIntegral.zero

theorem IntervalIntegralExists.zero : IntervalIntegralExists (0 : ℝ → E) μ a b :=
  HasIntervalIntegral.zero.intervalIntegralExists

theorem hasIntervalIntegral_zero_measure (f : ℝ → E) :
    HasIntervalIntegral f 0 (0 : Measure ℝ) a b := by
  simp only [HasIntervalIntegral, Measure.restrict_zero, neg_zero, ite_self]
  exact hasBochnerIntegral_zero_measure f

theorem intervalIntegralExists_const_iff (v : E) :
    IntervalIntegralExists (fun _ ↦ v) μ a b ↔ v = 0 ∨ μ (Ι a b) ≠ ∞ := by
  rw [intervalIntegralExists_iff, bochnerIntegralExists_const_iff,
    isFiniteMeasure_restrict]

theorem hasIntervalIntegral_const_of_ne_top (v : E) (hμ : μ (Ι a b) ≠ ∞) :
    HasIntervalIntegral (fun _ ↦ v) ((μ.real (Ioc a b) - μ.real (Ioc b a)) • v) μ a b := by
  have : IsFiniteMeasure (μ.restrict (Ι a b)) := isFiniteMeasure_restrict.mpr hμ
  have h := hasBochnerIntegral_const (μ := μ.restrict (Ι a b)) v
  rw [measureReal_restrict_apply_univ] at h
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab, Ioc_eq_empty hab.not_gt, measureReal_empty, sub_zero]
    rwa [uIoc_of_le hab] at h
  · rw [hasIntervalIntegral_iff_of_ge hba, Ioc_eq_empty hba.not_gt, measureReal_empty, zero_sub,
      neg_smul, neg_neg]
    rwa [uIoc_of_ge hba] at h

theorem hasIntervalIntegral_const [IsLocallyFiniteMeasure μ] (v : E) :
    HasIntervalIntegral (fun _ ↦ v) ((μ.real (Ioc a b) - μ.real (Ioc b a)) • v) μ a b :=
  hasIntervalIntegral_const_of_ne_top v measure_Ioc_lt_top.ne

/-- Infer common exact interval domains with bounded search. -/
syntax (name := intervalIntegralExistsTac) "interval_integral_exists" : tactic

macro_rules
  | `(tactic| interval_integral_exists) => `(tactic| first
    | assumption
    | exact MeasureTheory.HasIntervalIntegral.intervalIntegralExists (by assumption)
    | exact MeasureTheory.IntervalIntegralExists.refl
    | exact MeasureTheory.IntervalIntegralExists.zero
    | exact (MeasureTheory.hasIntervalIntegral_zero_measure _).intervalIntegralExists
    | exact (MeasureTheory.hasIntervalIntegral_const _).intervalIntegralExists
    | exact (MeasureTheory.hasIntervalIntegral_const_of_ne_top _
        (by assumption)).intervalIntegralExists
    | exact IntervalIntegrable.intervalIntegralExists (by assumption)
    | exact MeasureTheory.IntervalIntegralExists.symm (by assumption)
    | exact MeasureTheory.IntervalIntegralExists.trans (by assumption) (by assumption)
    | exact MeasureTheory.intervalIntegralExists_iff.mpr (by bochner_integral_exists)
    | exact IntervalIntegrable.intervalIntegralExists
        (ContinuousOn.intervalIntegrable (by assumption))
    | exact IntervalIntegrable.intervalIntegralExists
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    | exact IntervalIntegrable.intervalIntegralExists
        (by fun_prop (disch := first | assumption | fun_prop))
    | fail "expected a proof of IntervalIntegralExists for this function, measure and interval")

end MeasureTheory

variable [NormedSpace ℝ E]

/-- The oriented integral over the half-open interval between `a` and `b`. For `b < a` the
sign of the integral is reversed. The domain proof ensures that the value lies in `E`.
An omitted measure in the interval binder always denotes real Lebesgue measure. -/
def intervalIntegral (f : ℝ → E) (a b : ℝ) (μ : Measure ℝ)
    (h : IntervalIntegralExists f μ a b := by interval_integral_exists) : E :=
  h.choose

@[inherit_doc intervalIntegral]
notation3 (prettyPrint := false) "∫ "(...)" in "a".."b", "r:60:(scoped f => f)" ∂"μ:70 =>
  intervalIntegral r a b μ

@[inherit_doc intervalIntegral]
notation3 (prettyPrint := false) "∫ "(...)" in "a".."b", "r:60:(scoped f =>
  intervalIntegral f a b (@MeasureTheory.volume ℝ Real.measureSpace)) => r

/-- Print the interval binder with the measure of integration visible. -/
@[app_unexpander intervalIntegral]
meta def intervalIntegralUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ (fun $x:ident ↦ $body) $a $b $μ $_) => `(∫ $x:ident in $a..$b, $body ∂$μ)
  | `($_ (fun ($x:ident : $α) ↦ $body) $a $b $μ $_) =>
    `(∫ $x:ident : $α in $a..$b, $body ∂$μ)
  | _ => throw ()

variable {f : ℝ → E} {v : E} {μ : Measure ℝ} {a b : ℝ}

theorem hasIntervalIntegral_intervalIntegral (h : IntervalIntegralExists f μ a b) :
    HasIntervalIntegral f (intervalIntegral f a b μ h) μ a b :=
  h.choose_spec

theorem intervalIntegral_eq_iff_hasIntervalIntegral (h : IntervalIntegralExists f μ a b) :
    intervalIntegral f a b μ h = v ↔ HasIntervalIntegral f v μ a b :=
  ⟨fun e ↦ e ▸ hasIntervalIntegral_intervalIntegral h, fun h' ↦
    (hasIntervalIntegral_intervalIntegral h).unique h'⟩

theorem MeasureTheory.HasIntervalIntegral.intervalIntegral_eq (h : HasIntervalIntegral f v μ a b) :
    intervalIntegral f a b μ = v :=
  (intervalIntegral_eq_iff_hasIntervalIntegral _).mpr h

theorem IntervalIntegrable.hasIntervalIntegral [CompleteSpace E] (hf : IntervalIntegrable f μ a b) :
    HasIntervalIntegral f (∫ x in a..b, f x ∂μ) μ a b :=
  hasIntervalIntegral_intervalIntegral hf.intervalIntegralExists
