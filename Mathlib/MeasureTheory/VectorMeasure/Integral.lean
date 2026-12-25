/-
Copyright (c) 2025 Yoh Tanimoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoh Tanimoto, Yongxi Lin, Sébastien Gouëzel, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.FiniteEventIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Integrating a function against a vector measure

Let `B : E →L[ℝ] F →L[ℝ] G` be a continuous bilinear pairing and `μ` an `F`-valued vector
measure. On an event `s` of finite variation, the integral of the indicator with value `x`
is `B x (μ s)`. This action extends continuously to all of L¹ with values in the completion
of `G`. The relation `VectorMeasure.HasIntegral` specifies an integral in `G`, and
`VectorMeasure.IntegralExists` is the exact domain of `VectorMeasure.integral`.

Integrability against `μ.variation` is required even if the pairing vanishes.
Other notions of integration can apply under weaker hypotheses. For example, a vector measure
with values in ℓ∞ on ℕ can assign to each singleton the vector `eₙ / (n + 1)`. These vectors
sum unconditionally but their norms have infinite sum. The constant one is then outside the
variation-integrable domain.

## Notations

* `∫ᵛ x, f x ∂[B; μ]`: the `G`-valued integral of an `E`-valued function `f` against the `F`-valued
  vector measure `μ` paired through `B`.
* `∫ᵛ x, f x ∂•μ`: the special case where `f` is a real-valued function and `μ` is an `F`-valued
  vector measure, with the pairing being the scalar multiplication by `ℝ`.
* `∫ᵛ x, f x ∂<•μ`: the special case where `f` is an `E`-valued function and `μ` is a signed
  measure, with the pairing being the flip of scalar multiplication.
* `∫ᵛ x in s, f x ∂[B; μ]`: the `G`-valued integral of an `E`-valued function `f` against
  the `F`-valued vector measure `μ` paired through `B`, on the set `s`.
* `∫ᵛ x in s, f x ∂•μ`: the special case where `f` is a real-valued function and `μ` is
  an `F`-valued vector measure, with the pairing being the scalar multiplication by `ℝ`.
* `∫ᵛ x in s, f x ∂<•μ`: the special case where `f` is an `E`-valued function and `μ` is a signed
  measure, with the pairing being the flip of scalar multiplication.

-/

public section

open UniformSpace Set MeasureTheory VectorMeasure ContinuousLinearMap Filter Topology
open scoped ENNReal NNReal

variable {ι X Y E F G : Type*} {mX : SigmaAlgebra X} [SigmaAlgebra Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace MeasureTheory

section Pairing

/-- The composition of the vector measure with the linear pairing, giving the reference
vector measure. -/
@[expose]
noncomputable def VectorMeasure.transpose (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) :
    VectorMeasure X (E →L[ℝ] G) := μ.mapRange B.flip.toAddMonoidHom B.flip.continuous

theorem VectorMeasure.norm_transpose_le (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G)
    (s : mX) : ‖μ.transpose B s‖ ≤ ‖B‖ * ‖μ s‖ := by
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg _)) fun x ↦ ?_
  change ‖B x (μ s)‖ ≤ ‖B‖ * ‖μ s‖ * ‖x‖
  rw [mul_right_comm]
  exact le_opNorm₂ _ _ _

/-- The pairing evaluated against the mass of a finite-variation event. -/
theorem VectorMeasure.dominated (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) :
    Measure.FiniteEvent.Dominated (fun s : μ.variation.FiniteEvent ↦ μ.transpose B s) ‖B‖ := by
  constructor
  · intro s t h
    exact VectorMeasure.of_union h s.measurableSet t.measurableSet
  · intro s
    exact (μ.norm_transpose_le B s.1).trans (mul_le_mul_of_nonneg_left
      (norm_measure_le_variation s.measure_ne_top) (norm_nonneg B))

end Pairing

namespace VectorMeasure

variable (μ ν : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) {C : E →L[ℝ] F →L[ℝ] G}
  {f g : X → E} {φ : X → Y}

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma transpose_zero : (0 : VectorMeasure X F).transpose B = 0 := by
  simp [transpose]

set_option backward.isDefEq.respectTransparency.types false in
lemma transpose_restrict (s : Set X) :
    (μ.restrict s).transpose B = (μ.transpose B).restrict s := by
  by_cases hs : MeasurableSet s
  · ext t ht : 1
    simp [VectorMeasure.restrict_apply, hs, ht, transpose]
  · simp [restrict_not_measurable _ hs]

set_option backward.isDefEq.respectTransparency.types false in
lemma transpose_map : (μ.map φ).transpose B = (μ.transpose B).map φ := by
  by_cases hφ : Measurable φ; swap
  · simp [map, hφ]
  ext s hs
  simp [transpose, map_apply, hs, hφ]

set_option backward.isDefEq.respectTransparency.types false in
lemma transpose_add :
    (μ + ν).transpose B = μ.transpose B + ν.transpose B := by
  simp [transpose]

lemma transpose_smul (c : ℝ) :
    (c • μ).transpose B = c • μ.transpose B := by
  simp [transpose, mapRange_smul]

set_option backward.isDefEq.respectTransparency.types false in
lemma transpose_dirac (x : X) (v : F) :
    (dirac x v).transpose B = dirac x (B.flip v) := by
  ext s hs : 1
  by_cases hx : x ∈ s <;> simp [transpose, hx, hs]

set_option backward.isDefEq.respectTransparency.types false in
lemma variation_transpose_le :
    (μ.transpose B).variation ≤ ‖B‖₊ • μ.variation := by
  apply variation_le_of_forall_enorm_le (fun s hs ↦ ?_)
  apply opENorm_le_bound _ (fun x ↦ ?_)
  simp only [transpose, mapRange_apply, LinearMap.toAddMonoidHom_coe, coe_coe, flip_apply,
    Measure.smul_apply, Measure.nnreal_smul_coe_apply]
  grw [le_opENorm, le_opENorm, enorm_measure_le_variation, ← enorm_eq_nnnorm]
  exact le_of_eq (by ring)

lemma absolutelyContinuous_variation_transpose (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) :
    (μ.transpose B).variation ≪ μ.variation :=
  Measure.absolutelyContinuous_of_le_smul (variation_transpose_le μ B)

instance [IsFiniteMeasure μ.variation] :
    IsFiniteMeasure (μ.transpose B).variation :=
  isFiniteMeasure_of_le _ (variation_transpose_le μ B)

lemma variation_transpose_eq_smul [Nontrivial E] {C : ℝ≥0}
    (hB : ∀ x y, ‖B x y‖₊ = C * ‖x‖₊ * ‖y‖₊) :
    (μ.transpose B).variation = C • μ.variation := by
  apply le_antisymm
  · apply (variation_transpose_le _ _).trans
    gcongr
    apply opNNNorm_le_bound _ _ (fun x ↦ opNNNorm_le_bound _ _ (fun y ↦ by simp [hB]))
  · rcases eq_or_ne C 0 with rfl | hC
    · simp [Measure.zero_le]
    have hCunit : IsUnit C := hC.isUnit
    suffices μ.variation ≤ C⁻¹ • (μ.transpose B).variation by
      grw [this, smul_smul, mul_inv_cancel₀, one_smul]
    apply variation_le_of_forall_enorm_le (fun s hs ↦ ?_)
    have : ‖μ s‖ₑ ≤ C⁻¹ • ‖(μ.transpose B) s‖ₑ := by
      obtain ⟨x, hx⟩ : ∃ (x : E), x ≠ 0 := exists_ne 0
      have : ‖B.flip (μ s) x‖₊ ≤ ‖B.flip (μ s)‖₊ * ‖x‖₊ := le_opNNNorm _ _
      simp only [flip_apply, hB] at this
      rw [mul_right_comm, mul_le_mul_iff_left₀ (by simpa), ← le_div_iff₀' (by positivity),
        div_eq_inv_mul₀, ← ENNReal.coe_le_coe] at this
      exact this
    grw [this, enorm_measure_le_variation, Measure.smul_apply]

lemma variation_transpose_eq [Nontrivial E] (hB : ∀ x y, ‖B x y‖₊ = ‖x‖₊ * ‖y‖₊) :
    (μ.transpose B).variation = μ.variation := by
  have : μ.variation = (1 : ℝ≥0) • μ.variation := by simp
  rw [this]
  apply variation_transpose_eq_smul
  simpa using hB

/-- Control of the variation of the vector measure which appears in the integral of scalar functions
with respect to a vector measure. -/
@[simp] lemma variation_transpose_lsmul :
    (μ.transpose (ContinuousLinearMap.lsmul ℝ ℝ)).variation = μ.variation := by
  apply variation_transpose_eq
  simp [nnnorm_smul, mul_comm]

/-- Control of the variation of the vector measure which appears in the integral of a vector
function with respect to a signed measure. -/
@[simp] lemma variation_transpose_lsmul_flip [Nontrivial E] {μ : SignedMeasure X} :
    (μ.transpose (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip).variation = μ.variation := by
  apply variation_transpose_eq
  simp [nnnorm_smul, mul_comm]

/-- `f : X → E` is integrable with respect to `μ` if it is integrable with
respect to `μ.variation`. -/
protected abbrev Integrable (μ : VectorMeasure X F) (f : X → E) : Prop :=
  MeasureTheory.Integrable f μ.variation

/-- `f : X → E` is integrable with respect to `μ` on `s` if it is integrable with
respect to the vector measure `μ.restrict s`. When `s` is measurable, this is equivalent to
integrability with respect to `μ.variation.restrict s`. -/
protected abbrev IntegrableOn
    (μ : VectorMeasure X F) (f : X → E) (s : Set X) : Prop :=
  (μ.restrict s).Integrable f

variable {μ ν B}

@[simp]
theorem transpose_zero_cbm (μ : VectorMeasure X F) :
    μ.transpose (0 : E →L[ℝ] F →L[ℝ] G) = 0 := by
  ext
  simp [transpose]

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem transpose_add_vectorMeasure (μ ν : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) :
    (μ + ν).transpose B = μ.transpose B + ν.transpose B := by
  simp [transpose]

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem transpose_add_cbm (μ : VectorMeasure X F) (B C : E →L[ℝ] F →L[ℝ] G) :
    μ.transpose (B + C) = μ.transpose B + μ.transpose C := by
  ext
  simp [transpose]

@[simp]
theorem transpose_finsetSum_vectorMeasure (μ : ι → VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G)
    (s : Finset ι) :
    (∑ i ∈ s, μ i).transpose B = ∑ i ∈ s, (μ i).transpose B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [Finset.sum_insert, his, ih]

@[simp]
theorem transpose_finsetSum_cbm (μ : VectorMeasure X F) (B : ι → E →L[ℝ] F →L[ℝ] G) (s : Finset ι) :
    μ.transpose (∑ i ∈ s, B i) = ∑ i ∈ s, μ.transpose (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [Finset.sum_insert, his, ih]

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem transpose_neg_vectorMeasure (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) :
    (-μ).transpose B = - (μ.transpose B) := by
  ext
  simp [transpose]

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem transpose_neg_cbm (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) :
    μ.transpose (-B) = - (μ.transpose B) := by
  ext
  simp [transpose]

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem transpose_sub_vectorMeasure (μ ν : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) :
    (μ - ν).transpose B = μ.transpose B - ν.transpose B := by
  ext
  simp [transpose]

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem transpose_sub_cbm (μ : VectorMeasure X F) (B C : E →L[ℝ] F →L[ℝ] G) :
    μ.transpose (B - C) = μ.transpose B - μ.transpose C := by
  ext
  simp [transpose]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[to_fun] lemma Integrable.add (hf : μ.Integrable f) (hg : μ.Integrable g) :
    μ.Integrable (f + g) :=
  MeasureTheory.Integrable.add hf hg

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[to_fun] lemma Integrable.neg (hf : μ.Integrable f) :
    μ.Integrable (-f) :=
  MeasureTheory.Integrable.neg hf

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[to_fun] lemma Integrable.sub (hf : μ.Integrable f) (hg : μ.Integrable g) :
    μ.Integrable (f - g) :=
  MeasureTheory.Integrable.sub hf hg

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[to_fun] lemma Integrable.smul {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (c : 𝕜) (hf : μ.Integrable f) :
    μ.Integrable (c • f) :=
  MeasureTheory.Integrable.smul c hf

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Integrable.finsetSum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, μ.Integrable (f i)) : μ.Integrable (∑ i ∈ s, f i) :=
  integrable_finsetSum' s hf

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Integrable.fun_finsetSum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, μ.Integrable (f i)) : μ.Integrable (fun x ↦ ∑ i ∈ s, f i x) :=
  integrable_finsetSum s hf

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/- `simpNF` complains that this lemma can be proved by `simp`, because the `simp`-generated lemma
unfolds the abbrev `VectorMeasure.Integrable`. TODO: fix `simp`. See lean4#13958. -/
@[nolint simpNF, simp]
lemma Integrable.zero_vectorMeasure : (0 : VectorMeasure X F).Integrable f := by
  simp [VectorMeasure.Integrable]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Integrable.add_vectorMeasure (hμ : μ.Integrable f) (hν : ν.Integrable f) :
    (μ + ν).Integrable f := by
  apply Integrable.mono_measure (integrable_add_measure.2 ⟨hμ, hν⟩)
  grw [variation_add_le]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Integrable.neg_vectorMeasure (hμ : μ.Integrable f) :
    (-μ).Integrable f :=
  Integrable.mono_measure hμ (by simp)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Integrable.sub_vectorMeasure (hμ : μ.Integrable f) (hν : ν.Integrable f) :
    (μ - ν).Integrable f := by
  convert hμ.add_vectorMeasure hν.neg_vectorMeasure using 1
  exact sub_eq_add_neg μ ν

omit [NormedSpace ℝ E] in
lemma Integrable.smul_vectorMeasure (hμ : μ.Integrable f) (c : ℝ) :
    (c • μ).Integrable f := by
  apply Integrable.mono_measure (Integrable.smul_measure_nnreal hμ (c := ‖c‖₊))
  simp [variation_smul]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Integrable.finsetSum_vectorMeasure {ι : Type*} {μ : ι → VectorMeasure X F} {s : Finset ι}
    (h : ∀ i ∈ s, (μ i).Integrable f) :
    (∑ i ∈ s, μ i).Integrable f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp, ha, not_false_eq_true,
        Finset.sum_insert] at h ⊢
      exact h.1.add_vectorMeasure (ih h.2)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Integrable.restrict (hf : μ.Integrable f) {s : Set X} :
    (μ.restrict s).Integrable f := by
  by_cases hs : MeasurableSet s
  · simpa [VectorMeasure.Integrable, transpose_restrict, variation_restrict hs] using
      MeasureTheory.Integrable.restrict hf
  · simp [restrict_not_measurable _ hs]

/-- The variation-integrable function `f` has pairing integral `v` in the given target. -/
protected abbrev HasIntegral (μ : VectorMeasure X F) (f : X → E) (B : E →L[ℝ] F →L[ℝ] G)
    (v : G) : Prop :=
  (μ.dominated B).HasIntegral f v

/-- The pairing integral exists in the original output space. -/
protected abbrev IntegralExists (μ : VectorMeasure X F) (f : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) : Prop :=
  (μ.dominated B).IntegralExists f

variable {v w : G}

theorem Integrable.integralExists [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G)
    (hf : μ.Integrable f) : μ.IntegralExists f B :=
  ((μ.dominated B).hasIntegral_of_integrable hf).integralExists

theorem integralExists_iff (hf : μ.Integrable f) :
    μ.IntegralExists f B ↔
      (μ.dominated B).completedToL1 (hf.toL1 f) ∈ range ((↑) : G → Completion G) :=
  (μ.dominated B).integralExists_iff hf

theorem integralExists_iff_integrable [CompleteSpace G] :
    μ.IntegralExists f B ↔ μ.Integrable f :=
  (μ.dominated B).integralExists_iff_integrable

namespace HasIntegral

theorem zero : μ.HasIntegral (0 : X → E) B 0 :=
  Measure.FiniteEvent.Dominated.HasIntegral.zero _

theorem zero_fun : μ.HasIntegral (fun _ ↦ (0 : E)) B 0 := zero

theorem indicator_const (s : Set X) (hs : MeasurableSet s) (hμs : μ.variation s ≠ ∞) (x : E) :
    μ.HasIntegral (s.indicator fun _ ↦ x) B (B x (μ s)) :=
  (μ.dominated B).hasIntegral_indicator (.ofSet s hs hμs) x

theorem const [IsFiniteMeasure μ.variation] (x : E) :
    μ.HasIntegral (fun _ ↦ x) B (B x (μ univ)) := by
  simpa only [Set.indicator_univ] using
    (indicator_const (B := B) univ .univ (measure_ne_top μ.variation _) x)

theorem simple (s : SimpleFunc X E) (hs : μ.Integrable s) :
    μ.HasIntegral s B (∑ x ∈ s.nonzeroRange, B x.val (μ (s ⁻¹' {x.val}))) :=
  (μ.dominated B).hasIntegral_simple s hs

theorem zero_vectorMeasure : (0 : VectorMeasure X F).HasIntegral f B 0 :=
  (zero (B := B) (μ := 0)).congr (by simp [EventuallyEq])

theorem dirac' {a : X} {u : F} (hfm : StronglyMeasurable f) :
    (VectorMeasure.dirac a u).HasIntegral f B (B (f a) u) := by
  borelize E
  have h : f =ᵐ[(VectorMeasure.dirac a u).variation] fun _ ↦ f a := by
    rw [variation_dirac]
    exact Measure.ae_smul_measure (ae_eq_dirac' hfm.measurable) _
  simpa using (const (μ := VectorMeasure.dirac a u) (B := B) (f a)).congr h.symm

theorem dirac [MeasurableSingletonClass X] {a : X} {u : F} :
    (VectorMeasure.dirac a u).HasIntegral f B (B (f a) u) := by
  have h : f =ᵐ[(VectorMeasure.dirac a u).variation] fun _ ↦ f a := by
    rw [variation_dirac]
    exact Measure.ae_smul_measure (ae_eq_dirac f) _
  simpa using (const (μ := VectorMeasure.dirac a u) (B := B) (f a)).congr h.symm

theorem sum {s : Finset ι} {u : ι → X → E} {z : ι → G}
    (h : ∀ i ∈ s, μ.HasIntegral (u i) B (z i)) :
    μ.HasIntegral (∑ i ∈ s, u i) B (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end HasIntegral

/-- Solve routine target-valued existence goals from local evidence or special cases. -/
syntax (name := vectorIntegralExists) "vector_integral_exists" : tactic

macro_rules
  | `(tactic| vector_integral_exists) => `(tactic| with_reducible first
    | assumption
    | exact MeasureTheory.VectorMeasure.HasIntegral.zero_fun.integralExists
    | exact MeasureTheory.VectorMeasure.HasIntegral.zero.integralExists
    | exact MeasureTheory.VectorMeasure.HasIntegral.zero_vectorMeasure.integralExists
    | exact (MeasureTheory.VectorMeasure.HasIntegral.const _).integralExists
    | exact MeasureTheory.VectorMeasure.HasIntegral.dirac.integralExists
    | exact (MeasureTheory.VectorMeasure.HasIntegral.dirac' (by assumption)).integralExists
    | exact MeasureTheory.VectorMeasure.Integrable.integralExists _ (by assumption)
    | exact (MeasureTheory.VectorMeasure.HasIntegral.simple _ (by assumption)).integralExists
    | exact MeasureTheory.VectorMeasure.Integrable.integralExists _
        (MeasureTheory.L1.integrable_coeFn _)
    | fail "supply a proof of VectorMeasure.IntegralExists for this pairing and vector measure")

/-- The integral of `f` against a vector measure `μ`, with values paired by `B`.
The proof certifies variation integrability and existence in the original output space. -/
noncomputable def integral (μ : VectorMeasure X F) (f : X → E) (B : E →L[ℝ] F →L[ℝ] G)
    (h : μ.IntegralExists f B := by vector_integral_exists) : G :=
  (μ.dominated B).setToFun f h

/-- The pairing integral on an event. Existence is checked against the restricted measure. -/
noncomputable abbrev integralOn (μ : VectorMeasure X F) (s : Set X) (f : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) (_hs : MeasurableSet s := by
      first | measurability | fail "restrict a vector measure to a measurable event")
    (h : (μ.restrict s).IntegralExists f B := by vector_integral_exists) : G :=
  (μ.restrict s).integral f B h

@[inherit_doc integral]
notation3 (prettyPrint := false) "∫ᵛ "(...)", "r:60:(scoped f => f)" ∂["B:65"; "μ:65"]" =>
  integral μ r B

/-- The special case of the pairing integral where the pairing is just the scalar multiplication by
`ℝ` on `F` and `f` is real-valued. The resulting integral is `F`-valued.-/
notation3 (prettyPrint := false) "∫ᵛ "(...)", "r:60:(scoped f => f)" ∂•"μ:70 =>
  integral μ r (lsmul ℝ ℝ)

/-- The special case of the pairing integral where the pairing is just the flip of scalar
multiplication by `ℝ` on `F` and `f` is `F`-valued and `μ` is a signed measure.
The resulting integral is `F`-valued.-/
notation3 (prettyPrint := false) "∫ᵛ "(...)", "r:60:(scoped f => f)" ∂<•"μ:70 =>
  integral μ r (lsmul ℝ ℝ).flip

@[inherit_doc integral]
notation3 (prettyPrint := false) "∫ᵛ "(...)" in "s", "r:60:(scoped f => f)" ∂["B:70"; "μ:70"]" =>
  integralOn μ s r B

/-- The special case of the pairing integral in a set where the pairing is just the scalar
multiplication by `ℝ` on `F` and `f` is real-valued. The resulting integral is `F`-valued.-/
notation3 (prettyPrint := false) "∫ᵛ "(...)" in "s", "r:60:(scoped f => f)" ∂•"μ:70 =>
  integralOn μ s r (lsmul ℝ ℝ)

/-- The special case of the pairing integral in a set where the pairing is just the flip of the
scalar multiplication by `ℝ` on `F` and `f` is `F`-valued and `μ` is a signed measure.
The resulting integral is `F`-valued.-/
notation3 (prettyPrint := false) "∫ᵛ "(...)" in "s", "r:60:(scoped f => f)" ∂<•"μ:70 =>
  integralOn μ s r (lsmul ℝ ℝ).flip

/-- Display the pairing and measure of a checked vector integral. -/
@[app_unexpander MeasureTheory.VectorMeasure.integral]
meta def integralUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $μ (fun $x:ident ↦ $body) $B $_) => `(∫ᵛ $x:ident, $body ∂[$B; $μ])
  | `($_ $μ (fun ($x:ident : $α) ↦ $body) $B $_) => `(∫ᵛ $x:ident : $α, $body ∂[$B; $μ])
  | _ => throw ()

/-- Display the event of a checked restricted vector integral. -/
@[app_unexpander MeasureTheory.VectorMeasure.integralOn]
meta def integralOnUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $μ $s (fun $x:ident ↦ $body) $B $_ $_) => `(∫ᵛ $x:ident in $s, $body ∂[$B; $μ])
  | `($_ $μ $s (fun ($x:ident : $α) ↦ $body) $B $_ $_) =>
    `(∫ᵛ $x:ident : $α in $s, $body ∂[$B; $μ])
  | _ => throw ()

theorem integral_eq_iff (h : μ.IntegralExists f B) :
    μ.integral f B h = v ↔ μ.HasIntegral f B v :=
  (μ.dominated B).setToFun_eq_iff h

theorem hasIntegral_integral (h : μ.IntegralExists f B) :
    μ.HasIntegral f B (μ.integral f B h) :=
  (μ.dominated B).hasIntegral_setToFun h

theorem integral_eq_toL1 [CompleteSpace G] (h : μ.IntegralExists f B) :
    μ.integral f B h = (μ.dominated B).toL1 (h.integrable.toL1 f) :=
  (μ.dominated B).setToFun_eq_toL1 h

@[simp]
theorem integral_zero : μ.integral 0 B HasIntegral.zero.integralExists = 0 :=
  (integral_eq_iff _).mpr HasIntegral.zero

@[simp]
theorem integral_zero_vectorMeasure :
    (0 : VectorMeasure X F).integral f B HasIntegral.zero_vectorMeasure.integralExists = 0 :=
  (integral_eq_iff _).mpr HasIntegral.zero_vectorMeasure

@[simp]
theorem integral_const [IsFiniteMeasure μ.variation] (c : E) :
    μ.integral (fun _ ↦ c) B (HasIntegral.const c).integralExists = B c (μ univ) :=
  (integral_eq_iff _).mpr (HasIntegral.const c)

theorem integral_congr_ae (h : f =ᵐ[μ.variation] g) (hf : μ.IntegralExists f B) :
    μ.integral f B hf = μ.integral g B (hf.choose_spec.congr h).integralExists :=
  ((hasIntegral_integral hf).congr h).unique (hasIntegral_integral _)

theorem integral_eq_zero_of_ae (hf : f =ᵐ[μ.variation] 0) :
    μ.integral f B (HasIntegral.zero.congr hf.symm).integralExists = 0 :=
  (integral_eq_iff _).mpr (HasIntegral.zero.congr hf.symm)

theorem integral_add (hf : μ.IntegralExists f B) (hg : μ.IntegralExists g B) :
    μ.integral (f + g) B (hf.choose_spec.add hg.choose_spec).integralExists =
      μ.integral f B hf + μ.integral g B hg :=
  (integral_eq_iff _).mpr ((hasIntegral_integral hf).add (hasIntegral_integral hg))

theorem integral_fun_add (hf : μ.IntegralExists f B) (hg : μ.IntegralExists g B) :
    μ.integral (fun x ↦ f x + g x) B (hf.choose_spec.add hg.choose_spec).integralExists =
      μ.integral f B hf + μ.integral g B hg :=
  integral_add hf hg

theorem integral_sub (hf : μ.IntegralExists f B) (hg : μ.IntegralExists g B) :
    μ.integral (f - g) B (hf.choose_spec.sub hg.choose_spec).integralExists =
      μ.integral f B hf - μ.integral g B hg :=
  (integral_eq_iff _).mpr ((hasIntegral_integral hf).sub (hasIntegral_integral hg))

theorem integral_fun_sub (hf : μ.IntegralExists f B) (hg : μ.IntegralExists g B) :
    μ.integral (fun x ↦ f x - g x) B (hf.choose_spec.sub hg.choose_spec).integralExists =
      μ.integral f B hf - μ.integral g B hg :=
  integral_sub hf hg

@[integral_simps]
theorem integral_neg (hf : μ.IntegralExists f B) :
    μ.integral (-f) B hf.choose_spec.neg.integralExists = -μ.integral f B hf :=
  (integral_eq_iff _).mpr (hasIntegral_integral hf).neg

@[integral_simps]
theorem integral_fun_neg (hf : μ.IntegralExists f B) :
    μ.integral (fun x ↦ -f x) B hf.choose_spec.neg.integralExists = -μ.integral f B hf :=
  integral_neg hf

@[integral_simps]
theorem integral_smul (c : ℝ) (hf : μ.IntegralExists f B) :
    μ.integral (c • f) B (hf.choose_spec.smul c).integralExists = c • μ.integral f B hf :=
  (integral_eq_iff _).mpr ((hasIntegral_integral hf).smul c)

@[integral_simps]
theorem integral_fun_smul (c : ℝ) (hf : μ.IntegralExists f B) :
    μ.integral (fun x ↦ c • f x) B (hf.choose_spec.smul c).integralExists = c • μ.integral f B hf :=
  integral_smul c hf

theorem hasIntegral_finsetSum (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, μ.IntegralExists (f i) B) :
    μ.HasIntegral (∑ i ∈ s, f i) B (∑ i ∈ s.attach, μ.integral (f i.1) B (hf i.1 i.2)) := by
  simpa only [Finset.sum_attach] using HasIntegral.sum (s := s.attach)
    (u := fun i ↦ f i.1) (z := fun i ↦ μ.integral (f i.1) B (hf i.1 i.2))
    (fun i _ ↦ hasIntegral_integral (hf i.1 i.2))

theorem integral_finsetSum (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, μ.IntegralExists (f i) B) :
    μ.integral (∑ i ∈ s, f i) B (hasIntegral_finsetSum s hf).integralExists =
      ∑ i ∈ s.attach, μ.integral (f i.1) B (hf i.1 i.2) :=
  (integral_eq_iff _).mpr (hasIntegral_finsetSum s hf)

@[simp]
theorem integral_dirac' {a : X} {u : F} (hfm : StronglyMeasurable f) :
    (VectorMeasure.dirac a u).integral f B (HasIntegral.dirac' hfm).integralExists = B (f a) u :=
  (integral_eq_iff _).mpr (HasIntegral.dirac' hfm)

@[simp]
theorem integral_dirac [MeasurableSingletonClass X] {a : X} {u : F} :
    (VectorMeasure.dirac a u).integral f B HasIntegral.dirac.integralExists = B (f a) u :=
  (integral_eq_iff _).mpr HasIntegral.dirac

theorem HasIntegral.of_isEmpty [IsEmpty X] : μ.HasIntegral f B 0 :=
  HasIntegral.zero.congr (Eventually.of_forall fun x ↦ isEmptyElim x)

theorem integral_of_isEmpty [IsEmpty X] :
    μ.integral f B HasIntegral.of_isEmpty.integralExists = 0 :=
  (integral_eq_iff _).mpr HasIntegral.of_isEmpty

theorem HasIntegral.unique_space [Unique X] : μ.HasIntegral f B (B (f default) (μ univ)) :=
  (HasIntegral.const _).congr
    (Eventually.of_forall fun x ↦ congrArg f (Subsingleton.elim default x))

theorem integral_unique [Unique X] :
    μ.integral f B HasIntegral.unique_space.integralExists = B (f default) (μ univ) :=
  (integral_eq_iff _).mpr HasIntegral.unique_space

@[fun_prop]
theorem continuous_integral [CompleteSpace G] :
    Continuous fun u : X →₁[μ.variation] E ↦
      μ.integral u B (Integrable.integralExists B (L1.integrable_coeFn _)) := by
  simp only [integral_eq_toL1, MeasureTheory.Integrable.toL1_coeFn]
  exact (μ.dominated B).toL1.continuous

theorem HasIntegral.indicator₂ {β : Type*} {u : β → X → E} {z : β → G} {s : Set β}
    (h : ∀ b ∈ s, μ.HasIntegral (u b) B (z b)) (b : β) :
    μ.HasIntegral (fun x ↦ s.indicator (u · x) b) B (s.indicator z b) := by
  by_cases hb : b ∈ s
  · simpa only [Set.indicator_of_mem hb] using h b hb
  · simpa only [Set.indicator_of_notMem hb] using (HasIntegral.zero_fun (μ := μ) (B := B))

lemma integral_indicator₂ {β : Type*} (u : β → X → E) (s : Set β) (b : β)
    (hu : ∀ i, μ.IntegralExists (u i) B) :
    μ.integral (fun x ↦ s.indicator (u · x) b) B (HasIntegral.indicator₂ (s := s)
      (u := u) (z := fun i ↦ μ.integral (u i) B (hu i))
      (fun i _ ↦ hasIntegral_integral (hu i)) b).integralExists =
        s.indicator (fun i ↦ μ.integral (u i) B (hu i)) b :=
  (integral_eq_iff _).mpr (HasIntegral.indicator₂ (u := u)
    (z := fun i ↦ μ.integral (u i) B (hu i)) (fun i _ ↦ hasIntegral_integral (hu i)) b)

section ChangeMeasure

variable {ρ σ : Measure X} {c : ℝ≥0∞}

/-- Pull an L¹ class back to a measure dominated by a finite multiple of the original one. -/
private noncomputable def toL1OfLE (hc : c ≠ ∞) (h : ρ ≤ c • σ) :
    (X →₁[σ] E) →L[ℝ] (X →₁[ρ] E) where
  toFun f := ((L1.integrable_coeFn f).of_measure_le_smul hc h).toL1 f
  map_add' f g := by
    apply Lp.ext
    refine (Integrable.coeFn_toL1 _).trans ?_
    refine ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_add f g)).trans ?_
    exact ((Integrable.coeFn_toL1 _).add (Integrable.coeFn_toL1 _)).symm.trans
      (Lp.coeFn_add _ _).symm
  map_smul' r f := by
    apply Lp.ext
    refine (Integrable.coeFn_toL1 _).trans ?_
    refine ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul r f)).trans ?_
    exact ((Integrable.coeFn_toL1 _).const_smul r).symm.trans (Lp.coeFn_smul _ _).symm
  cont := continuous_L1_toL1 c hc h

private theorem toL1OfLE_toL1 (hc : c ≠ ∞) (h : ρ ≤ c • σ)
    (hf : MeasureTheory.Integrable f σ) :
    toL1OfLE hc h (hf.toL1 f) = (hf.of_measure_le_smul hc h).toL1 f := by
  apply Lp.ext
  exact ((L1.integrable_coeFn (hf.toL1 f)).of_measure_le_smul hc h).coeFn_toL1.trans
    (((Measure.absolutelyContinuous_of_le_smul h).ae_eq hf.coeFn_toL1).trans
      (Integrable.coeFn_toL1 _).symm)

private theorem toL1OfLE_indicatorConstLp (hc : c ≠ ∞) (h : ρ ≤ c • σ)
    (s : σ.FiniteEvent) (x : E) :
    toL1OfLE hc h (indicatorConstLp 1 s.measurableSet s.measure_ne_top x) =
      indicatorConstLp 1 s.measurableSet ((s.smulMeasure hc).ofLE h).measure_ne_top x := by
  apply Lp.ext
  let u := indicatorConstLp 1 s.measurableSet s.measure_ne_top x
  exact ((L1.integrable_coeFn u).of_measure_le_smul hc h).coeFn_toL1.trans
    (((Measure.absolutelyContinuous_of_le_smul h).ae_eq indicatorConstLp_coeFn).trans
      indicatorConstLp_coeFn.symm)

private theorem eq_on_indicators {A D : (X →₁[σ] E) →L[ℝ] Completion G}
    (h : ∀ s : σ.FiniteEvent, ∀ x : E,
      A (indicatorConstLp 1 s.measurableSet s.measure_ne_top x) =
        D (indicatorConstLp 1 s.measurableSet s.measure_ne_top x)) : A = D := by
  ext1 u
  induction u using Lp.induction (hp_ne_top := ENNReal.one_ne_top) with
  | @indicatorConst x s hs hσs => exact h (.ofSet s hs hσs.ne) x
  | add _ _ _ hf hg => rw [_root_.map_add, _root_.map_add, hf, hg]
  | isClosed => exact isClosed_eq A.continuous D.continuous

private noncomputable def completedAlong (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G)
    (hc : c ≠ ∞) (h : μ.variation ≤ c • σ) :
    (X →₁[σ] E) →L[ℝ] Completion G :=
  (μ.dominated B).completedToL1.comp (toL1OfLE hc h)

private theorem completedAlong_apply (hc : c ≠ ∞) (h : μ.variation ≤ c • σ)
    (hf : MeasureTheory.Integrable f σ) :
    completedAlong μ B hc h (hf.toL1 f) =
      (μ.dominated B).completedToL1 ((hf.of_measure_le_smul hc h).toL1 f) := by
  rw [completedAlong, ContinuousLinearMap.comp_apply, toL1OfLE_toL1]

private theorem completedAlong_indicator (hc : c ≠ ∞) (h : μ.variation ≤ c • σ)
    (s : σ.FiniteEvent) (x : E) :
    completedAlong μ B hc h (indicatorConstLp 1 s.measurableSet s.measure_ne_top x) =
      (B x (μ s) : Completion G) := by
  rw [completedAlong, ContinuousLinearMap.comp_apply, toL1OfLE_indicatorConstLp]
  exact (μ.dominated B).completedToL1_indicatorConstLp ((s.smulMeasure hc).ofLE h) x

end ChangeMeasure

namespace HasIntegral

theorem add_vectorMeasure (hμ : μ.HasIntegral f B v) (hν : ν.HasIntegral f B w) :
    (μ + ν).HasIntegral f B (v + w) := by
  let ρ := μ.variation + ν.variation
  have h₁ : μ.variation ≤ (1 : ℝ≥0∞) • ρ := by
    rw [one_smul]
    exact Measure.le_add_right le_rfl
  have h₂ : ν.variation ≤ (1 : ℝ≥0∞) • ρ := by
    rw [one_smul]
    exact Measure.le_add_left le_rfl
  have h₃ : (μ + ν).variation ≤ (1 : ℝ≥0∞) • ρ := by
    rw [one_smul]
    exact variation_add_le
  have he : completedAlong (μ + ν) B ENNReal.one_ne_top h₃ =
      completedAlong μ B ENNReal.one_ne_top h₁ + completedAlong ν B ENNReal.one_ne_top h₂ := by
    apply eq_on_indicators
    intro s x
    rw [_root_.add_apply, completedAlong_indicator, completedAlong_indicator,
      completedAlong_indicator, _root_.add_apply, _root_.map_add, Completion.coe_add]
  have hi : MeasureTheory.Integrable f ρ := hμ.integrable.add_measure hν.integrable
  refine ⟨hi.mono_measure variation_add_le, ?_⟩
  rw [← completedAlong_apply ENNReal.one_ne_top h₃ hi, he, _root_.add_apply,
    completedAlong_apply, completedAlong_apply, hμ.completedToL1_eq, hν.completedToL1_eq,
    Completion.coe_add]

theorem smul_vectorMeasure (hμ : μ.HasIntegral f B v) (c : ℝ) :
    (c • μ).HasIntegral f B (c • v) := by
  have h : (c • μ).variation ≤ ‖c‖ₑ • μ.variation := by
    rw [variation_smul]
    exact le_rfl
  have he : completedAlong (c • μ) B enorm_ne_top h = c • (μ.dominated B).completedToL1 := by
    apply eq_on_indicators
    intro s x
    rw [_root_.smul_apply, completedAlong_indicator, (μ.dominated B).completedToL1_indicatorConstLp]
    change (↑(B x ((c • μ) s)) : Completion G) = c • (B x (μ s) : Completion G)
    rw [_root_.smul_apply, _root_.map_smul, Completion.coe_smul]
  refine ⟨hμ.integrable.of_measure_le_smul enorm_ne_top h, ?_⟩
  rw [← completedAlong_apply enorm_ne_top h hμ.integrable, he, _root_.smul_apply,
    hμ.completedToL1_eq, Completion.coe_smul]

theorem neg_vectorMeasure (hμ : μ.HasIntegral f B v) : (-μ).HasIntegral f B (-v) := by
  simpa only [neg_one_smul] using (smul_vectorMeasure hμ (-1))

theorem sub_vectorMeasure (hμ : μ.HasIntegral f B v) (hν : ν.HasIntegral f B w) :
    (μ - ν).HasIntegral f B (v - w) := by
  simpa only [sub_eq_add_neg] using (add_vectorMeasure hμ (neg_vectorMeasure hν))

end HasIntegral

theorem integral_add_vectorMeasure (hμ : μ.IntegralExists f B) (hν : ν.IntegralExists f B) :
    (μ + ν).integral f B
      (HasIntegral.add_vectorMeasure hμ.choose_spec hν.choose_spec).integralExists =
      μ.integral f B hμ + ν.integral f B hν :=
  (integral_eq_iff _).mpr
    (HasIntegral.add_vectorMeasure (hasIntegral_integral hμ) (hasIntegral_integral hν))

theorem integral_sub_vectorMeasure (hμ : μ.IntegralExists f B) (hν : ν.IntegralExists f B) :
    (μ - ν).integral f B
      (HasIntegral.sub_vectorMeasure hμ.choose_spec hν.choose_spec).integralExists =
      μ.integral f B hμ - ν.integral f B hν :=
  (integral_eq_iff _).mpr
    (HasIntegral.sub_vectorMeasure (hasIntegral_integral hμ) (hasIntegral_integral hν))

@[integral_simps]
theorem integral_neg_vectorMeasure (hμ : μ.IntegralExists f B) :
    (-μ).integral f B (HasIntegral.neg_vectorMeasure hμ.choose_spec).integralExists =
      -μ.integral f B hμ :=
  (integral_eq_iff _).mpr (HasIntegral.neg_vectorMeasure (hasIntegral_integral hμ))

@[simp]
theorem integral_smul_vectorMeasure (hμ : μ.IntegralExists f B) (c : ℝ) :
    (c • μ).integral f B (HasIntegral.smul_vectorMeasure hμ.choose_spec c).integralExists =
      c • μ.integral f B hμ :=
  (integral_eq_iff _).mpr (HasIntegral.smul_vectorMeasure (hasIntegral_integral hμ) c)

@[simp]
theorem integral_smul_nnreal_vectorMeasure (hμ : μ.IntegralExists f B) (c : ℝ≥0) :
    (c • μ).integral f B (HasIntegral.smul_vectorMeasure hμ.choose_spec c).integralExists =
      c • μ.integral f B hμ :=
  integral_smul_vectorMeasure hμ (c : ℝ)

theorem HasIntegral.finsetSum_vectorMeasure {s : Finset ι} {u : ι → VectorMeasure X F} {z : ι → G}
    (h : ∀ i ∈ s, (u i).HasIntegral f B (z i)) :
    (∑ i ∈ s, u i).HasIntegral f B (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasIntegral.zero_vectorMeasure
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact HasIntegral.add_vectorMeasure (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem hasIntegral_finsetSum_vectorMeasure {u : ι → VectorMeasure X F} {s : Finset ι}
    (h : ∀ i ∈ s, (u i).IntegralExists f B) :
    (∑ i ∈ s, u i).HasIntegral f B (∑ i ∈ s.attach, (u i.1).integral f B (h i.1 i.2)) := by
  simpa only [Finset.sum_attach] using HasIntegral.finsetSum_vectorMeasure (s := s.attach)
    (u := fun i ↦ u i.1) (z := fun i ↦ (u i.1).integral f B (h i.1 i.2))
    (fun i _ ↦ hasIntegral_integral (h i.1 i.2))

theorem integral_finsetSum_vectorMeasure {u : ι → VectorMeasure X F} {s : Finset ι}
    (h : ∀ i ∈ s, (u i).IntegralExists f B) :
    (∑ i ∈ s, u i).integral f B (hasIntegral_finsetSum_vectorMeasure h).integralExists =
      ∑ i ∈ s.attach, (u i.1).integral f B (h i.1 i.2) :=
  (integral_eq_iff _).mpr (hasIntegral_finsetSum_vectorMeasure h)

namespace HasIntegral

theorem zero_cbm (hf : μ.Integrable f) :
    μ.HasIntegral f (0 : E →L[ℝ] F →L[ℝ] G) 0 := by
  have he : (μ.dominated (0 : E →L[ℝ] F →L[ℝ] G)).completedToL1 = 0 := by
    apply eq_on_indicators
    intro s x
    rw [Measure.FiniteEvent.Dominated.completedToL1_indicatorConstLp]
    simp
  refine ⟨hf, ?_⟩
  rw [he, Completion.coe_zero]
  rfl

theorem add_cbm (hB : μ.HasIntegral f B v) (hC : μ.HasIntegral f C w) :
    μ.HasIntegral f (B + C) (v + w) := by
  have he : (μ.dominated (B + C)).completedToL1 =
      (μ.dominated B).completedToL1 + (μ.dominated C).completedToL1 := by
    apply eq_on_indicators
    intro s x
    simp only [_root_.add_apply,
      Measure.FiniteEvent.Dominated.completedToL1_indicatorConstLp, transpose_add_cbm,
      _root_.add_apply, Completion.coe_add]
  refine ⟨hB.integrable, ?_⟩
  rw [he, _root_.add_apply, hB.completedToL1_eq, hC.completedToL1_eq, Completion.coe_add]

theorem neg_cbm (hB : μ.HasIntegral f B v) : μ.HasIntegral f (-B) (-v) := by
  have he : (μ.dominated (-B)).completedToL1 = -(μ.dominated B).completedToL1 := by
    apply eq_on_indicators
    intro s x
    simp only [_root_.neg_apply,
      Measure.FiniteEvent.Dominated.completedToL1_indicatorConstLp, transpose_neg_cbm,
      _root_.neg_apply, Completion.coe_neg]
  refine ⟨hB.integrable, ?_⟩
  rw [he, _root_.neg_apply, hB.completedToL1_eq, Completion.coe_neg]

theorem sub_cbm (hB : μ.HasIntegral f B v) (hC : μ.HasIntegral f C w) :
    μ.HasIntegral f (B - C) (v - w) := by
  simpa only [sub_eq_add_neg] using add_cbm hB (neg_cbm hC)

end HasIntegral

@[simp]
theorem integral_zero_cbm (hf : μ.Integrable f) :
    μ.integral f (0 : E →L[ℝ] F →L[ℝ] G) (HasIntegral.zero_cbm hf).integralExists = 0 :=
  (integral_eq_iff _).mpr (HasIntegral.zero_cbm hf)

theorem integral_add_cbm (hB : μ.IntegralExists f B) (hC : μ.IntegralExists f C) :
    μ.integral f (B + C) (HasIntegral.add_cbm hB.choose_spec hC.choose_spec).integralExists =
      μ.integral f B hB + μ.integral f C hC :=
  (integral_eq_iff _).mpr (HasIntegral.add_cbm (hasIntegral_integral hB) (hasIntegral_integral hC))

@[integral_simps]
theorem integral_neg_cbm (hB : μ.IntegralExists f B) :
    μ.integral f (-B) (HasIntegral.neg_cbm hB.choose_spec).integralExists = -μ.integral f B hB :=
  (integral_eq_iff _).mpr (HasIntegral.neg_cbm (hasIntegral_integral hB))

theorem integral_sub_cbm (hB : μ.IntegralExists f B) (hC : μ.IntegralExists f C) :
    μ.integral f (B - C) (HasIntegral.sub_cbm hB.choose_spec hC.choose_spec).integralExists =
      μ.integral f B hB - μ.integral f C hC :=
  (integral_eq_iff _).mpr (HasIntegral.sub_cbm (hasIntegral_integral hB) (hasIntegral_integral hC))

theorem HasIntegral.finsetSum_cbm {s : Finset ι} {u : ι → E →L[ℝ] F →L[ℝ] G} {z : ι → G}
    (hf : μ.Integrable f) (h : ∀ i ∈ s, μ.HasIntegral f (u i) (z i)) :
    μ.HasIntegral f (∑ i ∈ s, u i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasIntegral.zero_cbm hf
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact HasIntegral.add_cbm (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem hasIntegral_finsetSum_cbm {u : ι → E →L[ℝ] F →L[ℝ] G} {s : Finset ι}
    (hf : μ.Integrable f) (h : ∀ i ∈ s, μ.IntegralExists f (u i)) :
    μ.HasIntegral f (∑ i ∈ s, u i) (∑ i ∈ s.attach, μ.integral f (u i.1) (h i.1 i.2)) := by
  simpa only [Finset.sum_attach] using HasIntegral.finsetSum_cbm (s := s.attach)
    (u := fun i ↦ u i.1) (z := fun i ↦ μ.integral f (u i.1) (h i.1 i.2))
    hf (fun i _ ↦ hasIntegral_integral (h i.1 i.2))

theorem integral_finsetSum_cbm {u : ι → E →L[ℝ] F →L[ℝ] G} {s : Finset ι}
    (hf : μ.Integrable f) (h : ∀ i ∈ s, μ.IntegralExists f (u i)) :
    μ.integral f (∑ i ∈ s, u i) (hasIntegral_finsetSum_cbm hf h).integralExists =
      ∑ i ∈ s.attach, μ.integral f (u i.1) (h i.1 i.2) :=
  (integral_eq_iff _).mpr (hasIntegral_finsetSum_cbm hf h)

theorem HasIntegral.norm_le_lintegral_norm (h : μ.HasIntegral f B v) :
    ‖v‖ ≤ ‖B‖ * ENNReal.toReal (∫⁻ a, ENNReal.ofReal ‖f a‖ ∂μ.variation) := by
  have h' := h.norm_le (norm_nonneg B)
  rw [Integrable.norm_toL1_eq_lintegral_norm] at h'
  exact h'

theorem norm_integral_le_lintegral_norm (hf : μ.IntegralExists f B) :
    ‖μ.integral f B hf‖ ≤ ‖B‖ * ENNReal.toReal (∫⁻ a, ENNReal.ofReal ‖f a‖ ∂μ.variation) :=
  HasIntegral.norm_le_lintegral_norm (hasIntegral_integral hf)

theorem norm_integral_le_integral_norm (hf : μ.IntegralExists f B) :
    ‖μ.integral f B hf‖ ≤ ‖B‖ * ∫ a, ‖f a‖ ∂μ.variation := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun a ↦ norm_nonneg _)
    hf.integrable.aestronglyMeasurable.norm]
  exact norm_integral_le_lintegral_norm hf

theorem enorm_integral_le_lintegral_enorm (hf : μ.IntegralExists f B) :
    ‖μ.integral f B hf‖ₑ ≤ ‖B‖ₑ * ∫⁻ a, ‖f a‖ₑ ∂μ.variation := by
  apply (ENNReal.toReal_le_toReal enorm_ne_top
    (ENNReal.mul_ne_top enorm_ne_top hf.integrable.hasFiniteIntegral.ne)).mp
  rw [toReal_enorm, ENNReal.toReal_mul, toReal_enorm]
  simpa only [ofReal_norm] using norm_integral_le_lintegral_norm hf

theorem dist_integral_le_lintegral_edist (hf : μ.IntegralExists f B)
    (hg : μ.IntegralExists g B) :
    dist (μ.integral f B hf) (μ.integral g B hg) ≤
      ‖B‖ * (∫⁻ a, edist (f a) (g a) ∂μ.variation).toReal := by
  rw [dist_eq_norm, ← integral_sub hf hg]
  simpa only [edist_eq_enorm_sub, Pi.sub_apply, ofReal_norm] using
    norm_integral_le_lintegral_norm (hf.choose_spec.sub hg.choose_spec).integralExists

theorem edist_integral_le_lintegral_edist (hf : μ.IntegralExists f B)
    (hg : μ.IntegralExists g B) :
    edist (μ.integral f B hf) (μ.integral g B hg) ≤
      ‖B‖ₑ * ∫⁻ a, edist (f a) (g a) ∂μ.variation := by
  rw [edist_dist]
  apply ENNReal.ofReal_le_of_le_toReal
  rw [ENNReal.toReal_mul, toReal_enorm]
  exact dist_integral_le_lintegral_edist hf hg

theorem frequently_ae_ne_zero_of_integral_ne_zero {hf : μ.IntegralExists f B}
    (h : μ.integral f B hf ≠ 0) : ∃ᶠ a in ae μ.variation, f a ≠ 0 :=
  fun h' ↦ h (integral_eq_zero_of_ae (h'.mono fun _ ↦ not_not.mp))

theorem exists_ne_zero_of_integral_ne_zero {hf : μ.IntegralExists f B}
    (h : μ.integral f B hf ≠ 0) : ∃ a, f a ≠ 0 :=
  (frequently_ae_ne_zero_of_integral_ne_zero h).exists

theorem transpose_dominated (μ : VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G) :
    Measure.FiniteEvent.Dominated
      (fun s : (μ.transpose B).variation.FiniteEvent ↦ μ.transpose B s) 1 := by
  refine ⟨fun s t h ↦ VectorMeasure.of_union h s.measurableSet t.measurableSet, fun s ↦ ?_⟩
  rw [one_mul]
  exact norm_measure_le_variation s.measure_ne_top

private theorem hasIntegral_of_le_smul {ρ σ : Measure X}
    {T : ρ.FiniteEvent → E →L[ℝ] G} {U : σ.FiniteEvent → E →L[ℝ] G} {c d : ℝ} {r : ℝ≥0∞}
    (hT : Measure.FiniteEvent.Dominated T c) (hU : Measure.FiniteEvent.Dominated U d)
    (hr : r ≠ ∞) (hle : σ ≤ r • ρ) (he : ∀ s : ρ.FiniteEvent,
      T s = U ((s.smulMeasure hr).ofLE hle))
    (h : hT.HasIntegral f v) : hU.HasIntegral f v := by
  have hL : hT.completedToL1 = hU.completedToL1.comp (toL1OfLE hr hle) := by
    apply eq_on_indicators
    intro s x
    rw [hT.completedToL1_indicatorConstLp, he, ContinuousLinearMap.comp_apply,
      toL1OfLE_indicatorConstLp]
    exact (hU.completedToL1_indicatorConstLp ((s.smulMeasure hr).ofLE hle) x).symm
  refine ⟨h.integrable.of_measure_le_smul hr hle, ?_⟩
  rw [← toL1OfLE_toL1 hr hle h.integrable, ← ContinuousLinearMap.comp_apply, ← hL]
  exact h.completedToL1_eq

private theorem hasIntegral_change_variation {ρ σ : Measure X} {k : ℝ≥0}
    (η : VectorMeasure X (E →L[ℝ] G)) {c : ℝ}
    (hT : Measure.FiniteEvent.Dominated (fun s : ρ.FiniteEvent ↦ η s) c)
    (hU : Measure.FiniteEvent.Dominated (fun s : σ.FiniteEvent ↦ η s) 1)
    (hle : σ ≤ k • ρ) (h : hT.HasIntegral f v) : hU.HasIntegral f v := by
  have h' : σ ≤ (k : ℝ≥0∞) • ρ := by rwa [Measure.coe_nnreal_smul]
  exact hasIntegral_of_le_smul hT hU ENNReal.coe_ne_top h' (fun _ ↦ rfl) h

/-- Changing the controlling measure preserves a previously certified integral. -/
theorem HasIntegral.transpose (h : μ.HasIntegral f B v) :
    (transpose_dominated μ B).HasIntegral f v :=
  hasIntegral_change_variation (μ.transpose B) (μ.dominated B) (transpose_dominated μ B)
    (variation_transpose_le μ B) h

theorem enorm_integral_le_lintegral_enorm_transpose (hf : μ.IntegralExists f B) :
    ‖μ.integral f B hf‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂(μ.transpose B).variation := by
  have h := HasIntegral.transpose (hasIntegral_integral hf)
  apply (ENNReal.toReal_le_toReal enorm_ne_top h.integrable.hasFiniteIntegral.ne).mp
  have hb := h.norm_le zero_le_one
  rw [one_mul, Integrable.norm_toL1_eq_lintegral_enorm] at hb
  rw [toReal_enorm]
  exact hb

theorem norm_integral_le_of_norm_le_const [IsFiniteMeasure μ.variation]
    {C : ℝ} (h : ∀ᵐ x ∂μ.variation, ‖f x‖ ≤ C)
    (hf : μ.IntegralExists f B) :
    ‖μ.integral f B hf‖ ≤ C * ‖B‖ * μ.variation.real univ := calc
  ‖μ.integral f B hf‖
  _ ≤ ‖B‖ * (∫⁻ a, ENNReal.ofReal ‖f a‖ ∂μ.variation).toReal :=
    norm_integral_le_lintegral_norm hf
  _ ≤ ‖B‖ * (∫⁻ a, ENNReal.ofReal C ∂μ.variation).toReal := by
    gcongr 1
    apply ENNReal.toReal_mono
    · simp only [lintegral_const, ne_eq]
      finiteness
    · apply lintegral_mono_ae
      filter_upwards [h] with x hx using ENNReal.ofReal_mono hx
  _ = ‖B‖ * (C * μ.variation.real univ) := by
    by_cases hμ : μ.variation = 0
    · simp [hμ]
    have : (ae μ.variation).NeBot := ae_neBot.mpr hμ
    have hC : 0 ≤ C := by
      obtain ⟨x, hx⟩ := h.exists
      exact (norm_nonneg _).trans hx
    simp [ENNReal.toReal_ofReal hC, Measure.real]
  _ = C * ‖B‖ * μ.variation.real univ := by ring

theorem enorm_integral_le_of_enorm_le_const
    {C : ℝ≥0∞} (h : ∀ᵐ x ∂μ.variation, ‖f x‖ₑ ≤ C)
    (hf : μ.IntegralExists f B) :
    ‖μ.integral f B hf‖ₑ ≤ C * ‖B‖ₑ * μ.variation univ := by
  apply (enorm_integral_le_lintegral_enorm hf).trans
  rw [mul_comm C, mul_assoc]
  gcongr
  exact (lintegral_mono_ae h).trans (by simp)

theorem nndist_integral_add_vectorMeasure_le_lintegral
    (h₁ : μ.IntegralExists f B) (h₂ : ν.IntegralExists f B) :
    (nndist (μ.integral f B h₁) ((μ + ν).integral f B
      (HasIntegral.add_vectorMeasure h₁.choose_spec h₂.choose_spec).integralExists) : ℝ≥0∞) ≤
      ‖B‖ₑ * ∫⁻ x, ‖f x‖ₑ ∂ν.variation := by
  rw [integral_add_vectorMeasure h₁ h₂, nndist_comm, nndist_eq_nnnorm, add_sub_cancel_left]
  exact enorm_integral_le_lintegral_enorm h₂
variable {β : Type*} [SigmaAlgebra β] {φ : X → β} {a : X}

lemma variation_transpose_map_le (hφ : Measurable φ) :
    ((μ.map φ).transpose B).variation ≤
      Measure.map φ (μ.transpose B).variation hφ.aemeasurable := by
  grw [transpose_map, variation_map_le hφ]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Integrable.map {β : Type*} [SigmaAlgebra β] {φ : X → β}
    {f : β → E} (hφ : Measurable φ)
    (hfm : AEStronglyMeasurable f (μ.variation.map φ hφ.aemeasurable))
    (h : μ.Integrable (f ∘ φ)) : (μ.map φ).Integrable f := by
  simp_rw [VectorMeasure.Integrable] at h ⊢
  apply ((integrable_map_measure hφ.aemeasurable hfm).2 h).mono_measure
  apply variation_map_le hφ

theorem HasIntegral.map {β : Type*} [SigmaAlgebra β] {φ : X → β} {f : β → E}
    (h : μ.HasIntegral (f ∘ φ) B v) (hφ : Measurable φ)
    (hfm : AEStronglyMeasurable f (μ.variation.map φ hφ.aemeasurable)) :
    (μ.map φ).HasIntegral f B v := by
  let ρ := μ.variation.map φ hφ.aemeasurable
  have hm : MeasurePreserving φ μ.variation ρ := ⟨hφ, rfl⟩
  have hρ : (μ.map φ).variation ≤ (1 : ℝ≥0∞) • ρ := by
    rw [one_smul]
    exact variation_map_le hφ
  let P : (β →₁[ρ] E) →L[ℝ] X →₁[μ.variation] E :=
    (Lp.compMeasurePreservingₗᵢ ℝ φ hm).toContinuousLinearMap
  have he : completedAlong (μ.map φ) B ENNReal.one_ne_top hρ =
      (μ.dominated B).completedToL1.comp P := by
    apply eq_on_indicators
    intro s x
    rw [completedAlong_indicator, ContinuousLinearMap.comp_apply, VectorMeasure.map_apply _ hφ
      s.measurableSet]
    let t : μ.variation.FiniteEvent := .ofSet (φ ⁻¹' (s : Set β))
      (s.measurableSet.preimage hφ) (by
        rw [hm.measure_preimage s.measurableSet.nullMeasurableSet]
        exact s.measure_ne_top)
    exact ((μ.dominated B).completedToL1_indicatorConstLp t x).symm
  have hi : MeasureTheory.Integrable f ρ :=
    (integrable_map_measure hφ.aemeasurable hfm).mpr h.integrable
  refine ⟨hi.of_measure_le_smul ENNReal.one_ne_top hρ, ?_⟩
  rw [← completedAlong_apply ENNReal.one_ne_top hρ hi, he, ContinuousLinearMap.comp_apply]
  exact h.completedToL1_eq

theorem integral_map {β : Type*} [SigmaAlgebra β]
    {φ : X → β} (hφ : Measurable φ) {f : β → E}
    (hfm : AEStronglyMeasurable f (μ.variation.map φ hφ.aemeasurable))
    (hf : μ.IntegralExists (f ∘ φ) B) :
    (μ.map φ).integral f B (HasIntegral.map hf.choose_spec hφ hfm).integralExists =
      μ.integral (f ∘ φ) B hf :=
  (integral_eq_iff _).mpr (HasIntegral.map (hasIntegral_integral hf) hφ hfm)

theorem _root_.MeasurableEmbedding.variation_transpose_map (hφ : MeasurableEmbedding φ) :
    ((μ.map φ).transpose B).variation =
      (μ.transpose B).variation.map φ hφ.measurable.aemeasurable := by
  rw [transpose_map, hφ.variation_map]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem _root_.MeasurableEmbedding.integrable_map_vectorMeasure
    (hφ : MeasurableEmbedding φ) {f : β → E} :
    (μ.map φ).Integrable f ↔ μ.Integrable (f ∘ φ) := by
  simp_rw [VectorMeasure.Integrable, ← hφ.integrable_map_iff, hφ.variation_map]

theorem _root_.MeasurableEmbedding.integral_map_vectorMeasure
    (hφ : MeasurableEmbedding φ) {f : β → E} (hf : μ.IntegralExists (f ∘ φ) B) :
    (μ.map φ).integral f B (HasIntegral.map hf.choose_spec hφ.measurable
      (hφ.aestronglyMeasurable_map_iff.mpr hf.integrable.aestronglyMeasurable)).integralExists =
      μ.integral (f ∘ φ) B hf :=
  integral_map hφ.measurable
    (hφ.aestronglyMeasurable_map_iff.mpr hf.integrable.aestronglyMeasurable) hf

theorem _root_.Topology.IsClosedEmbedding.integral_map_vectorMeasure
    [TopologicalSpace X] [BorelSpace X]
    [TopologicalSpace β] [BorelSpace β] (hφ : IsClosedEmbedding φ)
    {f : β → E} (hf : μ.IntegralExists (f ∘ φ) B) :
    (μ.map φ).integral f B (HasIntegral.map hf.choose_spec hφ.measurableEmbedding.measurable
      (hφ.measurableEmbedding.aestronglyMeasurable_map_iff.mpr
        hf.integrable.aestronglyMeasurable)).integralExists = μ.integral (f ∘ φ) B hf :=
  hφ.measurableEmbedding.integral_map_vectorMeasure hf

theorem integral_map_equiv (e : X ≃ᵐ β) (f : β → E) (hf : μ.IntegralExists (f ∘ e) B) :
    (μ.map e).integral f B (HasIntegral.map hf.choose_spec e.measurable
      (e.measurableEmbedding.aestronglyMeasurable_map_iff.mpr
        hf.integrable.aestronglyMeasurable)).integralExists = μ.integral (f ∘ e) B hf :=
  e.measurableEmbedding.integral_map_vectorMeasure hf

theorem HasIntegral.tendsto_of_L1 {l : Filter ι} {u : ι → X → E} {z : ι → G}
    (h : μ.HasIntegral f B v) (hu : ∀ i, μ.HasIntegral (u i) B (z i))
    (ht : Tendsto (fun i ↦ ∫⁻ x, ‖u i x - f x‖ₑ ∂μ.variation) l (𝓝 0)) :
    Tendsto z l (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₀ : Tendsto (fun i ↦ ‖B‖ * (∫⁻ x, ‖u i x - f x‖ₑ ∂μ.variation).toReal) l (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).const_mul ‖B‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
    (fun i ↦ norm_nonneg _) fun i ↦ ?_
  simpa only [Pi.sub_apply, ofReal_norm] using
    HasIntegral.norm_le_lintegral_norm ((hu i).sub h)

theorem tendsto_integral_of_L1 {l : Filter ι} {u : ι → X → E}
    (hf : μ.IntegralExists f B) (hu : ∀ i, μ.IntegralExists (u i) B)
    (ht : Tendsto (fun i ↦ ∫⁻ x, ‖u i x - f x‖ₑ ∂μ.variation) l (𝓝 0)) :
    Tendsto (fun i ↦ μ.integral (u i) B (hu i)) l (𝓝 (μ.integral f B hf)) :=
  HasIntegral.tendsto_of_L1 (hasIntegral_integral hf) (fun i ↦ hasIntegral_integral (hu i)) ht

theorem tendsto_integral_of_L1' {l : Filter ι} {u : ι → X → E}
    (hf : μ.IntegralExists f B) (hu : ∀ i, μ.IntegralExists (u i) B)
    (ht : Tendsto (fun i ↦ eLpNorm (u i - f) 1 μ.variation) l (𝓝 0)) :
    Tendsto (fun i ↦ μ.integral (u i) B (hu i)) l (𝓝 (μ.integral f B hf)) := by
  apply tendsto_integral_of_L1 hf hu
  simpa only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply] using ht

/-- Dominated convergence holds in an incomplete target when the given integrals exist there. -/
theorem tendsto_integral_of_dominated_convergence {u : ℕ → X → E} (bound : X → ℝ)
    (h_meas : ∀ n, AEStronglyMeasurable (u n) μ.variation)
    (h_int : Integrable bound μ.variation)
    (h_bound : ∀ n, ∀ᵐ a ∂μ.variation, ‖u n a‖ ≤ bound a)
    (h_lim : ∀ᵐ a ∂μ.variation, Tendsto (fun n ↦ u n a) atTop (𝓝 (f a)))
    (hu : ∀ n, μ.IntegralExists (u n) B) (hf : μ.IntegralExists f B) :
    Tendsto (fun n ↦ μ.integral (u n) B (hu n)) atTop (𝓝 (μ.integral f B hf)) := by
  apply tendsto_integral_of_L1 hf hu
  simpa only [ofReal_norm] using
    tendsto_lintegral_norm_of_dominated_convergence h_meas h_int.hasFiniteIntegral h_bound h_lim

/-- Dominated convergence along a countably generated filter. -/
theorem tendsto_integral_filter_of_dominated_convergence {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → X → E} (bound : X → ℝ)
    (h_meas : ∀ᶠ n in l, AEStronglyMeasurable (u n) μ.variation)
    (h_bound : ∀ᶠ n in l, ∀ᵐ a ∂μ.variation, ‖u n a‖ ≤ bound a)
    (h_int : Integrable bound μ.variation)
    (h_lim : ∀ᵐ a ∂μ.variation, Tendsto (fun n ↦ u n a) l (𝓝 (f a)))
    (hu : ∀ n, μ.IntegralExists (u n) B) (hf : μ.IntegralExists f B) :
    Tendsto (fun n ↦ μ.integral (u n) B (hu n)) l (𝓝 (μ.integral f B hf)) := by
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hx.eventually (h_meas.and h_bound))
  rw [← tendsto_add_atTop_iff_nat k]
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hk _ (self_le_add_left k n)).1) h_int
    (fun n ↦ (hk _ (self_le_add_left k n)).2) ?_ (fun n ↦ hu (x (n + k))) hf
  filter_upwards [h_lim] with a ha
  exact (ha.comp hx).comp (tendsto_add_atTop_nat k)

theorem tendsto_integral_filter_of_norm_le_const {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → X → E} [IsFiniteMeasure μ.variation]
    (h_meas : ∀ᶠ n in l, AEStronglyMeasurable (u n) μ.variation)
    (h_bound : ∃ c, ∀ᶠ n in l, ∀ᵐ a ∂μ.variation, ‖u n a‖ ≤ c)
    (h_lim : ∀ᵐ a ∂μ.variation, Tendsto (fun n ↦ u n a) l (𝓝 (f a)))
    (hu : ∀ n, μ.IntegralExists (u n) B) (hf : μ.IntegralExists f B) :
    Tendsto (fun n ↦ μ.integral (u n) B (hu n)) l (𝓝 (μ.integral f B hf)) := by
  obtain ⟨c, hc⟩ := h_bound
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ c) h_meas hc
    (integrable_const c) h_lim hu hf

/-- Dominated convergence for series of functions with certified pairing integrals. -/
theorem hasSum_integral_of_dominated_convergence [Countable ι] {u : ι → X → E}
    (bound : ι → X → ℝ)
    (h_bound : ∀ n, ∀ᵐ a ∂μ.variation, ‖u n a‖ ≤ bound n a)
    {b : X → ℝ} (bound_sum : ∀ᵐ a ∂μ.variation, HasSum (fun n ↦ bound n a) (b a))
    (hb : Integrable b μ.variation)
    (h_lim : ∀ᵐ a ∂μ.variation, HasSum (fun n ↦ u n a) (f a))
    (hu : ∀ n, μ.IntegralExists (u n) B) (hf : μ.IntegralExists f B) :
    HasSum (fun n ↦ μ.integral (u n) B (hu n)) (μ.integral f B hf) := by
  have hs (s : Finset ι) : μ.HasIntegral (fun a ↦ ∑ i ∈ s, u i a) B
      (∑ i ∈ s, μ.integral (u i) B (hu i)) := by
    refine (HasIntegral.sum (u := u) (z := fun i ↦ μ.integral (u i) B (hu i))
      (s := s) (fun i _ ↦ hasIntegral_integral (hu i))).congr ?_
    exact Eventually.of_forall fun a ↦ Finset.sum_apply _ _ _
  refine (tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun s ↦ (hs s).integrable.aestronglyMeasurable) ?_ hb h_lim
    (fun s ↦ (hs s).integralExists) hf).congr' ?_
  · filter_upwards with s
    filter_upwards [eventually_countable_forall.2 h_bound, bound_sum] with a ha has
    exact (norm_sum_le_of_le _ fun n _ ↦ ha n).trans
      (sum_le_hasSum _ (fun i _ ↦ (norm_nonneg _).trans (ha i)) has)
  · exact Eventually.of_forall fun s ↦ (integral_eq_iff _).mpr (hs s)

/-- Vector integration commutes with an a.e. sum of absolutely integrable terms. -/
theorem hasSum_integral [Countable ι] {u : ι → X → E}
    (h : ∑' i, ∫⁻ a : X, ‖u i a‖ₑ ∂μ.variation ≠ ∞)
    (h_lim : ∀ᵐ a ∂μ.variation, HasSum (fun i ↦ u i a) (f a))
    (hu : ∀ i, μ.IntegralExists (u i) B) (hf : μ.IntegralExists f B) :
    HasSum (fun i ↦ μ.integral (u i) B (hu i)) (μ.integral f B hf) := by
  have hmeas i : AEMeasurable (‖u i ·‖ₑ) μ.variation :=
    (hu i).integrable.aestronglyMeasurable.enorm
  rw [← lintegral_tsum hmeas] at h
  have hm := AEMeasurable.tsum (L := .unconditional ι) hmeas
  refine hasSum_integral_of_dominated_convergence (fun i a ↦ ‖u i a‖)
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) ?_
    (integrable_toReal_of_lintegral_ne_top hm h) h_lim hu hf
  filter_upwards [ae_lt_top' hm h] with x hx
  simpa using ENNReal.hasSum_toReal hx.ne

variable {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]

theorem continuousWithinAt_of_dominated {u : Z → X → E} {x₀ : Z} {bound : X → ℝ} {s : Set Z}
    (h_bound : ∀ᶠ x in 𝓝[s] x₀, ∀ᵐ a ∂μ.variation, ‖u x a‖ ≤ bound a)
    (hb : Integrable bound μ.variation)
    (h_cont : ∀ᵐ a ∂μ.variation, ContinuousWithinAt (fun x ↦ u x a) s x₀)
    (hu : ∀ x, μ.IntegralExists (u x) B) :
    ContinuousWithinAt (fun x ↦ μ.integral (u x) B (hu x)) s x₀ :=
  tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun x ↦ (hu x).integrable.aestronglyMeasurable)
    h_bound hb h_cont hu (hu x₀)

theorem continuousAt_of_dominated {u : Z → X → E} {x₀ : Z} {bound : X → ℝ}
    (h_bound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ a ∂μ.variation, ‖u x a‖ ≤ bound a)
    (hb : Integrable bound μ.variation)
    (h_cont : ∀ᵐ a ∂μ.variation, ContinuousAt (fun x ↦ u x a) x₀)
    (hu : ∀ x, μ.IntegralExists (u x) B) :
    ContinuousAt (fun x ↦ μ.integral (u x) B (hu x)) x₀ :=
  tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun x ↦ (hu x).integrable.aestronglyMeasurable)
    h_bound hb h_cont hu (hu x₀)

theorem continuous_of_dominated {u : Z → X → E} {bound : X → ℝ}
    (h_bound : ∀ x, ∀ᵐ a ∂μ.variation, ‖u x a‖ ≤ bound a)
    (hb : Integrable bound μ.variation)
    (h_cont : ∀ᵐ a ∂μ.variation, Continuous (fun x ↦ u x a))
    (hu : ∀ x, μ.IntegralExists (u x) B) :
    Continuous (fun x ↦ μ.integral (u x) B (hu x)) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_of_dominated
    (Eventually.of_forall h_bound) hb (h_cont.mono fun _ ↦ Continuous.continuousAt) hu

theorem continuousOn_of_dominated {u : Z → X → E} {bound : X → ℝ} {s : Set Z}
    (h_bound : ∀ x ∈ s, ∀ᵐ a ∂μ.variation, ‖u x a‖ ≤ bound a)
    (hb : Integrable bound μ.variation)
    (h_cont : ∀ᵐ a ∂μ.variation, ContinuousOn (fun x ↦ u x a) s)
    (hu : ∀ x, μ.IntegralExists (u x) B) :
    ContinuousOn (fun x ↦ μ.integral (u x) B (hu x)) s := by
  intro x hx
  refine continuousWithinAt_of_dominated ?_ hb ?_ hu
  · filter_upwards [self_mem_nhdsWithin] with y hy using h_bound y hy
  · filter_upwards [h_cont] with a ha using ha x hx

/-- A finite positive measure viewed as a signed measure gives precisely the Bochner relation. -/
theorem hasIntegral_toSignedMeasure_iff {ρ : Measure X} [IsFiniteMeasure ρ] {f : X → G} :
    ρ.toSignedMeasure.HasIntegral f (lsmul ℝ ℝ).flip v ↔ HasBochnerIntegral f v ρ := by
  have hρ : ρ.toSignedMeasure.variation ≤ (1 : ℝ≥0∞) • ρ := by simp
  have he : completedAlong ρ.toSignedMeasure (lsmul ℝ ℝ (E := G)).flip ENNReal.one_ne_top hρ =
      L1.completedIntegral := by
    apply eq_on_indicators
    intro s x
    rw [completedAlong_indicator, L1.completedIntegral_indicatorConstLp, flip_apply,
      Measure.toSignedMeasure_apply_measurable s.measurableSet]
    rfl
  constructor
  · intro h
    have hf : MeasureTheory.Integrable f ρ := by simpa using h.integrable
    refine ⟨hf, ?_⟩
    rw [← he, completedAlong_apply]
    exact h.completedToL1_eq
  · intro h
    refine ⟨h.integrable.of_measure_le_smul ENNReal.one_ne_top hρ, ?_⟩
    rw [← completedAlong_apply ENNReal.one_ne_top hρ h.integrable, he, h.completedIntegral_eq]

theorem integral_toSignedMeasure {ρ : Measure X} [IsFiniteMeasure ρ] {f : X → G}
    (hf : BochnerIntegralExists f ρ) :
    ρ.toSignedMeasure.integral f (lsmul ℝ ℝ).flip
      (hasIntegral_toSignedMeasure_iff.mpr hf.choose_spec).integralExists = hf.choose :=
  (integral_eq_iff _).mpr (hasIntegral_toSignedMeasure_iff.mpr hf.choose_spec)

end VectorMeasure

end MeasureTheory
