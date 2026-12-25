/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral

/-!
# Order properties of target-valued integrals

The positive cone of the target need only be closed in the target itself.
Approximation by nonnegative simple functions avoids choosing an order on the completion.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

variable {α E : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]
  [IsOrderedModule ℝ E] [ClosedIciTopology E]
  {f g : α → E} {v w : E}

open Lp Lp.simpleFunc in
theorem HasBochnerIntegral.nonneg (h : HasBochnerIntegral f v μ) (hf : 0 ≤ᵐ[μ] f) :
    0 ≤ v := by
  have hpos : 0 ≤ h.integrable.toL1 f := by
    rw [← Lp.coeFn_le]
    exact (Lp.coeFn_zero E 1 μ).trans_le (hf.trans_eq h.integrable.coeFn_toL1.symm)
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_coeSimpleFuncNonnegToLpNonneg 1 μ E ENNReal.one_ne_top
      ⟨h.integrable.toL1 f, hpos⟩)
  choose s hs using hu
  have ht' : Tendsto (fun n ↦ ((s n).val : α →₁[μ] E)) atTop (𝓝 (h.integrable.toL1 f)) := by
    rw [← funext hs] at ht
    exact (continuous_subtype_val.tendsto _).comp ht
  have hv := (hasBochnerIntegral_iff_tendsto_of_approximation h.integrable
    (s := fun n ↦ (s n).val) ht').mp h
  refine ge_of_tendsto' hv fun n ↦ ?_
  rw [L1.SimpleFunc.integral_eq_integral]
  refine SimpleFunc.integral_nonneg ?_ _
  have hp : 0 ≤ ((s n).val : α →₁[μ] E) := (s n).property
  rw [← Lp.coeFn_le] at hp
  exact (Lp.coeFn_zero E 1 μ).symm.trans_le (hp.trans_eq (toSimpleFunc_eq_toFun _).symm)

theorem HasBochnerIntegral.mono (h : HasBochnerIntegral f v μ) (h' : HasBochnerIntegral g w μ)
    (hfg : f ≤ᵐ[μ] g) : v ≤ w := by
  rw [← sub_nonneg]
  apply (h'.sub h).nonneg
  filter_upwards [hfg] with x hx using sub_nonneg.mpr hx

theorem HasBochnerIntegral.nonpos (h : HasBochnerIntegral f v μ) (hf : f ≤ᵐ[μ] 0) :
    v ≤ 0 :=
  h.mono .zero hf

theorem HasBochnerIntegral.monotoneOn {β : Type*} [Preorder β] {F : α → β → E} {V : β → E}
    {s : Set β} (h : ∀ b ∈ s, HasBochnerIntegral (F · b) (V b) μ)
    (hF : ∀ᵐ x ∂μ, MonotoneOn (F x) s) : MonotoneOn V s := by
  intro a ha b hb hab
  exact (h a ha).mono (h b hb) (hF.mono fun _ hx ↦ hx ha hb hab)

theorem HasBochnerIntegral.antitoneOn {β : Type*} [Preorder β] {F : α → β → E} {V : β → E}
    {s : Set β} (h : ∀ b ∈ s, HasBochnerIntegral (F · b) (V b) μ)
    (hF : ∀ᵐ x ∂μ, AntitoneOn (F x) s) : AntitoneOn V s := by
  intro a ha b hb hab
  exact (h b hb).mono (h a ha) (hF.mono fun _ hx ↦ hx ha hb hab)

theorem HasBochnerIntegral.convexOn {β : Type*} [AddCommMonoid β] [Module ℝ β]
    {F : α → β → E} {V : β → E} {s : Set β} (hs : Convex ℝ s)
    (h : ∀ b ∈ s, HasBochnerIntegral (F · b) (V b) μ)
    (hF : ∀ᵐ x ∂μ, ConvexOn ℝ s (F x)) : ConvexOn ℝ s V := by
  refine convexOn_iff.2 ⟨hs, ?_⟩
  intro x hx y hy p q hp hq hpq
  refine (h _ (hs hx hy hp hq hpq)).mono (((h x hx).smul p).add ((h y hy).smul q)) ?_
  filter_upwards [hF] with a ha using ha.map_combo_le hx hy hp hq hpq

theorem HasBochnerIntegral.concaveOn {β : Type*} [AddCommMonoid β] [Module ℝ β]
    {F : α → β → E} {V : β → E} {s : Set β} (hs : Convex ℝ s)
    (h : ∀ b ∈ s, HasBochnerIntegral (F · b) (V b) μ)
    (hF : ∀ᵐ x ∂μ, ConcaveOn ℝ s (F x)) : ConcaveOn ℝ s V := by
  simp_rw [← neg_convexOn_iff] at hF ⊢
  exact HasBochnerIntegral.convexOn hs (fun b hb ↦ (h b hb).neg) hF

end MeasureTheory
