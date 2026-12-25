/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.FiniteEvent

/-!
# Integrating simple functions against actions on finite events

An integrable simple function has finite-measure fibers at all its nonzero values.
For a linear action on each finite event, `Measure.FiniteEvent.applySimple` sums these actions
on the corresponding values. The zero fiber may have infinite measure and is never evaluated.
-/

@[expose] public section

noncomputable section

open Set Filter Finset
open scoped ENNReal

namespace MeasureTheory

variable {α E F G : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

local infixr:25 " →ₛ " => SimpleFunc

namespace SimpleFunc

open scoped Classical in
/-- The nonzero values taken by a simple function. -/
def nonzeroRange (f : α →ₛ E) : Finset {x : E // x ≠ 0} :=
  f.range.subtype (· ≠ 0)

open scoped Classical in
@[simp]
theorem mem_nonzeroRange {f : α →ₛ E} {x : {x : E // x ≠ 0}} :
    x ∈ f.nonzeroRange ↔ x.val ∈ f.range :=
  Finset.mem_subtype

/-- The fiber over a nonzero value of an integrable simple function is a finite event. -/
def finiteFiber (f : α →ₛ E) (hf : Integrable f μ) (x : E) (hx : x ≠ 0) : μ.FiniteEvent :=
  .ofSet (f ⁻¹' {x}) (f.measurableSet_fiber x) (f.measure_preimage_lt_top_of_integrable hf hx).ne

@[simp]
theorem coe_finiteFiber (f : α →ₛ E) (hf : Integrable f μ) (x : E) (hx : x ≠ 0) :
    (f.finiteFiber hf x hx : Set α) = f ⁻¹' {x} :=
  rfl

theorem integrable_map_of_map_zero {f : α →ₛ E} (hf : Integrable f μ)
    {g : E → F} (hg : g 0 = 0) : Integrable (f.map g) μ :=
  ((integrable_iff_finMeasSupp.mp hf).map hg).integrable

theorem norm_toL1_eq_sum_finiteFiber (f : α →ₛ E) (hf : Integrable f μ) :
    ‖hf.toL1 f‖ =
      ∑ x ∈ f.nonzeroRange, μ.real (f.finiteFiber hf x.val x.property) * ‖x.val‖ := by
  classical
  rw [Integrable.norm_toL1_eq_lintegral_enorm]
  have h := SimpleFunc.map_apply (‖·‖ₑ) f
  simp_rw [← h]
  rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.map_lintegral]
  have hsum : ∑ x ∈ f.nonzeroRange, ‖x.val‖ₑ * μ (f ⁻¹' {x.val}) =
      ∑ x ∈ f.range, ‖x‖ₑ * μ (f ⁻¹' {x}) := by
    rw [nonzeroRange, Finset.sum_subtype_eq_sum_filter (fun x : E ↦ ‖x‖ₑ * μ (f ⁻¹' {x}))]
    exact Finset.sum_filter_of_ne fun x _ ↦ mt fun hx ↦ by simp [hx]
  rw [← hsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_comm, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    rfl
  · intro x _
    exact ENNReal.mul_ne_top enorm_ne_top (f.finiteFiber hf x.val x.property).measure_ne_top

end SimpleFunc

namespace Measure.FiniteEvent

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Apply a finite-event action to an integrable simple function. Each summand uses the action
on the fiber of a nonzero value, applied to that value. -/
def applySimple (T : μ.FiniteEvent → E →L[ℝ] F) (f : α →ₛ E) (hf : Integrable f μ) : F :=
  ∑ x ∈ f.nonzeroRange, T (f.finiteFiber hf x.val x.property) x.val

variable {T U : μ.FiniteEvent → E →L[ℝ] F}

@[simp]
theorem applySimple_zero_left (f : α →ₛ E) (hf : Integrable f μ) :
    applySimple (0 : μ.FiniteEvent → E →L[ℝ] F) f hf = 0 := by
  simp [applySimple]

theorem applySimple_add_left (T U : μ.FiniteEvent → E →L[ℝ] F) (f : α →ₛ E)
    (hf : Integrable f μ) : applySimple (T + U) f hf = applySimple T f hf + applySimple U f hf := by
  simp [applySimple, Finset.sum_add_distrib]

theorem applySimple_smul_left (T : μ.FiniteEvent → E →L[ℝ] F) (c : ℝ) (f : α →ₛ E)
    (hf : Integrable f μ) : applySimple (c • T) f hf = c • applySimple T f hf := by
  simp [applySimple, Finset.smul_sum]

omit [NormedSpace ℝ E] in
private theorem finiteFiber_map [DecidableEq E] {f : α →ₛ G} (hf : Integrable f μ)
    {g : G → E} (hg : g 0 = 0) (y : {y : E // y ≠ 0}) :
    (f.map g).finiteFiber (SimpleFunc.integrable_map_of_map_zero hf hg) y.val y.property =
      biUnion {x ∈ f.nonzeroRange | g x.val = y.val}
        (fun x ↦ f.finiteFiber hf x.val x.property) := by
  apply ext
  ext a
  simp only [SimpleFunc.coe_finiteFiber, coe_biUnion, Set.mem_iUnion, Finset.mem_filter,
    SimpleFunc.mem_nonzeroRange, Set.mem_preimage, Set.mem_singleton_iff, SimpleFunc.map_apply]
  constructor
  · intro h
    have ha : f a ≠ 0 := fun h0 ↦ y.property (h.symm.trans ((congrArg g h0).trans hg))
    exact ⟨⟨f a, ha⟩, ⟨f.mem_range_self a, h⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, ha⟩
    exact (congrArg g ha).trans hx

/-- Compute the action on a zero-preserving image using the original nonzero fibers.
The map may identify distinct nonzero values or send them to zero. -/
theorem Additive.applySimple_map (hT : Additive T) {f : α →ₛ G} (hf : Integrable f μ)
    {g : G → E} (hg : g 0 = 0) :
    applySimple T (f.map g) (SimpleFunc.integrable_map_of_map_zero hf hg) =
      ∑ x ∈ f.nonzeroRange, T (f.finiteFiber hf x.val x.property) (g x.val) := by
  classical
  let S := fun x : {x : G // x ≠ 0} ↦ f.finiteFiber hf x.val x.property
  have part (y : {y : E // y ≠ 0}) :
      T ((f.map g).finiteFiber (SimpleFunc.integrable_map_of_map_zero hf hg) y.val y.property)
        y.val = ∑ x ∈ f.nonzeroRange, if g x.val = y.val then T (S x) (g x.val) else 0 := by
    rw [finiteFiber_map hf hg y, ← Finset.sum_filter, hT.map_biUnion]
    · simp only [_root_.sum_apply]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    · intro x _ z _ hxz
      exact Set.disjoint_left.mpr fun _ hx hz ↦
        hxz (Subtype.ext ((show f _ = x.val from hx).symm.trans hz))
  unfold applySimple
  simp_rw [part]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  by_cases hx0 : g x.val = 0
  · simp [hx0]
  let y : {y : E // y ≠ 0} := ⟨g x.val, hx0⟩
  have hy : y ∈ (f.map g).nonzeroRange := by
    obtain ⟨a, ha⟩ := SimpleFunc.mem_range.mp (SimpleFunc.mem_nonzeroRange.mp hx)
    exact SimpleFunc.mem_nonzeroRange.mpr (SimpleFunc.mem_range.mpr ⟨a, congrArg g ha⟩)
  have hiff (z : {z : E // z ≠ 0}) : g x.val = z.val ↔ y = z :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  simp only [hiff, Finset.sum_ite_eq, ite_eq_left hy]
  rfl

theorem Additive.applySimple_add (hT : Additive T) {f g : α →ₛ E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    applySimple T (f + g) (hf.add hg) = applySimple T f hf + applySimple T g hg := by
  have hfg := SimpleFunc.integrable_pair hf hg
  have expand (k : E × E → E) (hk : k 0 = 0) (s : α →ₛ E) (hs : Integrable s μ)
      (he : s = (f.pair g).map k) :
      applySimple T s hs = ∑ x ∈ (f.pair g).nonzeroRange,
        T ((f.pair g).finiteFiber hfg x.val x.property) (k x.val) := by
    subst s
    exact hT.applySimple_map hfg hk
  refine (expand (fun p ↦ p.1 + p.2) (zero_add _) (f + g) (hf.add hg)
    (SimpleFunc.add_eq_map₂ f g)).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (expand Prod.fst Prod.fst_zero f hf (f.map_fst_pair g).symm).symm
    (expand Prod.snd Prod.snd_zero g hg (f.map_snd_pair g).symm).symm)
  simp only [map_add, Finset.sum_add_distrib]

theorem Additive.applySimple_smul (hT : Additive T) {f : α →ₛ E} (hf : Integrable f μ)
    (c : ℝ) : applySimple T (c • f) (hf.smul c) = c • applySimple T f hf := by
  refine (hT.applySimple_map (g := (c • ·)) hf (smul_zero c)).trans ?_
  simp only [applySimple, Finset.smul_sum, map_smul]

theorem Additive.applySimple_smul_of_comm {𝕜 : Type*} [SMulZeroClass 𝕜 E] [DistribSMul 𝕜 F]
    (hT : Additive T) (hsmul : ∀ c : 𝕜, ∀ A x, T A (c • x) = c • T A x)
    {f : α →ₛ E} (hf : Integrable f μ) (c : 𝕜) (hcf : Integrable (c • f) μ) :
    applySimple T (c • f) hcf = c • applySimple T f hf := by
  refine (hT.applySimple_map (g := (c • ·)) hf (smul_zero c)).trans ?_
  simp only [applySimple, Finset.smul_sum, hsmul]

theorem Additive.applySimple_congr (hT : Additive T)
    (hzero : ∀ A : μ.FiniteEvent, μ A = 0 → T A = 0)
    {f g : α →ₛ E} (hf : Integrable f μ) (h : f =ᵐ[μ] g) :
    applySimple T f hf = applySimple T g (hf.congr h) := by
  have hfg := SimpleFunc.integrable_pair hf (hf.congr h)
  refine (hT.applySimple_map hfg Prod.fst_zero).trans
    (Eq.trans ?_ (hT.applySimple_map hfg Prod.snd_zero).symm)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.val.1 = x.val.2
  · rw [hx]
  have hnull : μ ((f.pair g).finiteFiber hfg x.val x.property) = 0 := by
    rw [EventuallyEq, ae_iff] at h
    refine measure_mono_null (fun a ha ↦ ?_) h
    change (f a, g a) = x.val at ha
    exact fun he ↦ hx (ha ▸ he)
  rw [hzero _ hnull]
  simp

theorem Additive.applySimple_indicator (hT : Additive T) (A : μ.FiniteEvent) (x : E)
    {f : α →ₛ E} (hf : Integrable f μ) (h : ⇑f = (A : Set α).indicator (fun _ ↦ x)) :
    applySimple T f hf = T A x := by
  classical
  have hval (y : {y : E // y ≠ 0}) (hy : y ∈ f.nonzeroRange) : y.val = x := by
    obtain ⟨a, ha⟩ := SimpleFunc.mem_range.mp (SimpleFunc.mem_nonzeroRange.mp hy)
    rw [h, Set.indicator_apply] at ha
    split at ha
    · exact ha.symm
    · exact (y.property ha.symm).elim
  unfold applySimple
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact Finset.sum_eq_zero fun y hy ↦ (y.property ((hval y hy).trans hx)).elim
  let y : {y : E // y ≠ 0} := ⟨x, hx⟩
  have hfiber : f.finiteFiber hf y.val y.property = A := by
    apply ext
    ext a
    by_cases ha : a ∈ A <;> simp [h, ha, Ne.symm hx, y]
  rw [Finset.sum_eq_single y]
  · exact congrArg (fun B ↦ T B x) hfiber
  · exact fun z hz hne ↦ (hne (Subtype.ext (hval z hz))).elim
  · intro hy
    have he : A = ∅ := by
      apply ext
      refine Set.eq_empty_of_forall_notMem fun a ha ↦ hy ?_
      refine SimpleFunc.mem_nonzeroRange.mpr (SimpleFunc.mem_range.mpr ⟨a, ?_⟩)
      rw [h, Set.indicator_of_mem ha]
    rw [hfiber, he, hT.map_empty_eq_zero]
    rfl

theorem Dominated.norm_applySimple_le {C : ℝ} (hT : Dominated T C) {f : α →ₛ E}
    (hf : Integrable f μ) : ‖applySimple T f hf‖ ≤ C * ‖hf.toL1 f‖ := by
  rw [SimpleFunc.norm_toL1_eq_sum_finiteFiber, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [← mul_assoc]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hT.norm_le _) (norm_nonneg _))

theorem applySimple_nonneg [PartialOrder E] [PartialOrder F] [IsOrderedAddMonoid F]
    (hT : ∀ A x, 0 ≤ x → 0 ≤ T A x) {f : α →ₛ E} (hf : Integrable f μ) (h : 0 ≤ f) :
    0 ≤ applySimple T f hf := by
  refine Finset.sum_nonneg fun x hx ↦ hT _ _ ?_
  obtain ⟨a, ha⟩ := SimpleFunc.mem_range.mp (SimpleFunc.mem_nonzeroRange.mp hx)
  exact ha ▸ h a

end Measure.FiniteEvent

end MeasureTheory
