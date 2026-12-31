/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Oriented product laws beyond s-finiteness

The first kernel is Borel counting measure on the reals, which is not s-finite
(`Counterexample.CondCDF.not_sFinite_count`). A singleton parameter makes the measurability
obligation automatic for the original products. Only those inputs receive local instances.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace KernelCompProdClosure

section Domains

variable {α β γ δ : Type*} [SigmaAlgebra α] [SigmaAlgebra β] [SigmaAlgebra γ] [SigmaAlgebra δ]
  {κ : Kernel α β} {η : Kernel (α × β) γ} [κ.HasCompProd η]

example {η' : Kernel (α × β) γ} [κ.HasCompProd η'] :
    κ ⊗ₖ (η + η') = κ ⊗ₖ η + κ ⊗ₖ η' :=
  Kernel.compProd_add_right _ _ _

example {ι : Type*} [Countable ι] (ρ : ι → Kernel (α × β) γ) [∀ i, κ.HasCompProd (ρ i)] :
    κ ⊗ₖ Kernel.sum ρ = Kernel.sum (fun i ↦ κ ⊗ₖ ρ i) :=
  Kernel.compProd_sum_right

example {s : Set β} {t : Set γ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    κ.restrict hs ⊗ₖ η.restrict ht = (κ ⊗ₖ η).restrict (hs.prod ht) :=
  Kernel.compProd_restrict hs ht

example {f : δ → γ} (hf : MeasurableEmbedding f) :
    (κ ⊗ₖ η).comapRight (MeasurableEmbedding.id.prodMap hf) = κ ⊗ₖ η.comapRight hf :=
  Kernel.comapRight_compProd_id_prod _ _ hf

example {ξ : Kernel (α × β × γ) δ}
    [η.HasCompProd (ξ.comap MeasurableEquiv.prodAssoc (MeasurableEquiv.measurable _))]
    [(κ ⊗ₖ η).HasCompProd ξ] :
    (κ ⊗ₖ (η ⊗ₖ ξ.comap MeasurableEquiv.prodAssoc (MeasurableEquiv.measurable _))).map
      MeasurableEquiv.prodAssoc.symm = κ ⊗ₖ η ⊗ₖ ξ :=
  Kernel.compProd_assoc

end Domains

private abbrev counts := Kernel.const Unit (Measure.count : Measure ℝ)

private lemma countDomain (η : Kernel (Unit × ℝ) Bool) : counts.HasCompProd η where
  hasCompProd_apply _ := by rw [counts, Kernel.const_apply]; infer_instance
  measurable_lintegral _ _ := measurable_of_countable _

private abbrev atom (b : Bool) : Kernel (Unit × ℝ) Bool :=
  Kernel.deterministic (fun _ ↦ b) measurable_const

local instance (b : Bool) : counts.HasCompProd (atom b) := countDomain _

private lemma atom_mass (x : ℝ) (b c : Bool) :
    (counts ⊗ₖ atom b) () ({x} ×ˢ {c}) = if b = c then 1 else 0 := by
  rw [Kernel.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _)]
  simp [counts, atom, Kernel.deterministic_apply, Set.indicator_apply]

example (x : ℝ) (b : Bool) :
    (counts ⊗ₖ (atom false + atom true)) () ({x} ×ˢ {b}) = 1 := by
  rw [Kernel.compProd_add_right, FunLike.coe_add, Pi.add_apply, Measure.add_apply,
    atom_mass, atom_mass]
  cases b <;> simp

private def terms : ℕ → Kernel (Unit × ℝ) Bool
  | 0 => atom false
  | 1 => atom true
  | _ + 2 => 0

local instance (n : ℕ) : counts.HasCompProd (terms n) := countDomain _

example (x : ℝ) (b : Bool) :
    (counts ⊗ₖ Kernel.sum terms) () ({x} ×ˢ {b}) = 1 := by
  rw [Kernel.compProd_sum_right, Kernel.sum_apply' _ _
    ((measurableSet_singleton x).prod (measurableSet_singleton b))]
  rw [tsum_eq_single (if b then 1 else 0)]
  · cases b <;> simp [terms, atom_mass, -singleton_prod_singleton]
  · rintro (_ | (_ | n)) hn <;> cases b <;>
      simp_all [terms, atom_mass, -singleton_prod_singleton]

example (η : Empty → Kernel (Unit × ℝ) Bool) :
    letI : ∀ i, counts.HasCompProd (η i) := fun i ↦ nomatch i
    counts ⊗ₖ Kernel.sum η = 0 := by
  let : ∀ i, counts.HasCompProd (η i) := fun i ↦ nomatch i
  rw [Kernel.compProd_sum_right]
  ext a s hs
  rw [Kernel.sum_apply' _ _ hs]
  simp

private abbrev fair : Kernel (Unit × ℝ) Bool :=
  Kernel.const _ ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true))

local instance : counts.HasCompProd fair := countDomain _

example :
    counts.restrict (measurableSet_singleton 0) ⊗ₖ fair =
      (counts ⊗ₖ fair).restrict ((measurableSet_singleton 0).prod MeasurableSet.univ) :=
  Kernel.compProd_restrict_left (measurableSet_singleton 0)

example :
    counts ⊗ₖ fair.restrict (measurableSet_singleton true) =
      (counts ⊗ₖ fair).restrict (MeasurableSet.univ.prod (measurableSet_singleton true)) :=
  Kernel.compProd_restrict_right (measurableSet_singleton true)

-- Restriction preserves the atom's original mass.
example :
    (counts.restrict (measurableSet_singleton 0) ⊗ₖ
      fair.restrict (measurableSet_singleton true)) () =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((0 : ℝ), true) := by
  rw [Kernel.compProd_restrict, Kernel.restrict_apply, singleton_prod_singleton,
    Measure.restrict_singleton, ← singleton_prod_singleton,
    Kernel.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _)]
  simp [fair, counts]

-- The embedding omits the false atom, even when the original kernel has mass there.
example (x : ℝ) :
    (Kernel.comapRight (counts ⊗ₖ fair)
      (MeasurableEmbedding.id.prodMap
        (MeasurableEmbedding.subtype_coe (measurableSet_singleton true)))) ()
      ({x} ×ˢ univ) = (2 : ℝ≥0∞)⁻¹ := by
  rw [Kernel.comapRight_compProd_id_prod _ _
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton true)),
    Kernel.compProd_apply_prod (measurableSet_singleton _) .univ]
  simp_rw [Kernel.comapRight_apply' _ _ _ .univ, image_univ, Subtype.range_coe]
  simp [fair, counts]

-- Pulling back the product needs just its original orientation.
example (η : Kernel Unit Bool) (f : ℝ → Unit) (hf : Measurable f) :
    letI := countDomain (Kernel.prodMkRight ℝ η)
    (counts ×ₖ η).comap f hf = counts.comap f hf ×ₖ η.comap f hf := by
  let := countDomain (Kernel.prodMkRight ℝ η)
  exact Kernel.comap_prod counts η hf

private abbrev last : Kernel (Unit × ℝ × Bool) Bool :=
  Kernel.deterministic (fun _ ↦ true) measurable_const

local instance : (counts ⊗ₖ atom false).HasCompProd last where
  hasCompProd_apply _ := inferInstance
  measurable_lintegral _ _ := measurable_of_countable _

-- No fourth domain is supplied. Both associations give counting on the same graph.
example {s : Set ((ℝ × Bool) × Bool)} (hs : MeasurableSet s) :
    ((counts ⊗ₖ (atom false ⊗ₖ last.comap MeasurableEquiv.prodAssoc
      (MeasurableEquiv.measurable _))).map MeasurableEquiv.prodAssoc.symm) () s =
      Measure.count {x : ℝ | ((x, false), true) ∈ s} := by
  have ht : MeasurableSet {p : ℝ × Bool | (p, true) ∈ s} :=
    (measurable_id.prodMk measurable_const) hs
  rw [Kernel.compProd_assoc, Kernel.compProd_deterministic_apply _ hs,
    Kernel.compProd_deterministic_apply _ ht, counts, Kernel.const_apply]
  rfl

end KernelCompProdClosure
