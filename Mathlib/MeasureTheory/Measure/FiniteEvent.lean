/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.CompleteLattice

/-!
# Events of finite measure

A set function on `μ.FiniteEvent` can be evaluated on measurable sets of finite measure, even
when `μ` has infinite total mass. The domain is closed under finite unions. For example, an
integrable simple function supplies such an event for each of its nonzero fibers.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} {m : SigmaAlgebra α} {μ ν : Measure α}

/-- The events of finite measure in the σ-algebra of `μ`. -/
def FiniteEvent (μ : Measure α) : Type _ := {A : m // μ A ≠ ∞}

namespace FiniteEvent

instance : SetLike μ.FiniteEvent α where
  coe A := A.1
  coe_injective _ _ h := Subtype.ext (Subtype.ext h)

@[ext]
theorem ext {A B : μ.FiniteEvent} (h : (A : Set α) = (B : Set α)) : A = B :=
  SetLike.coe_injective h

@[measurability]
theorem measurableSet (A : μ.FiniteEvent) : MeasurableSet (A : Set α) :=
  A.1.property

@[simp]
theorem measure_ne_top (A : μ.FiniteEvent) : μ A ≠ ∞ :=
  A.property

/-- Bundle a measurable set and its finite-mass proof as an event. -/
def ofSet (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : μ.FiniteEvent :=
  ⟨⟨s, hs⟩, hμs⟩

@[simp]
theorem coe_ofSet (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    (ofSet s hs hμs : Set α) = s :=
  rfl

instance : EmptyCollection μ.FiniteEvent :=
  ⟨ofSet ∅ .empty (by simp)⟩

@[simp]
theorem coe_empty : ((∅ : μ.FiniteEvent) : Set α) = ∅ :=
  rfl

instance : Union μ.FiniteEvent where
  union A B := ofSet ((A : Set α) ∪ (B : Set α)) (A.measurableSet.union B.measurableSet)
    (measure_union_ne_top A.measure_ne_top B.measure_ne_top)

@[simp]
theorem coe_union (A B : μ.FiniteEvent) :
    ((A ∪ B : μ.FiniteEvent) : Set α) = (A : Set α) ∪ (B : Set α) :=
  rfl

theorem measure_union {A B : μ.FiniteEvent} (h : Disjoint (A : Set α) (B : Set α)) :
    μ (A ∪ B : μ.FiniteEvent) = μ A + μ B :=
  MeasureTheory.measure_union h B.measurableSet

variable {ι : Type*}

/-- The union of a finite family of events of finite measure. -/
def biUnion (s : Finset ι) (S : ι → μ.FiniteEvent) : μ.FiniteEvent :=
  ofSet (⋃ i ∈ s, (S i : Set α))
    (s.finite_toSet.measurableSet_biUnion fun i _ ↦ (S i).measurableSet)
    (measure_biUnion_ne_top s.finite_toSet fun i _ ↦ (S i).measure_ne_top)

@[simp]
theorem coe_biUnion (s : Finset ι) (S : ι → μ.FiniteEvent) :
    (biUnion s S : Set α) = ⋃ i ∈ s, (S i : Set α) :=
  rfl

@[simp]
theorem biUnion_empty (S : ι → μ.FiniteEvent) : biUnion ∅ S = ∅ := by
  apply ext
  simp

theorem biUnion_insert [DecidableEq ι] (i : ι) (s : Finset ι) (S : ι → μ.FiniteEvent) :
    biUnion (insert i s) S = S i ∪ biUnion s S :=
  ext (Finset.set_biUnion_insert i s fun j ↦ (S j : Set α))

/-- Regard a finite event of `μ` as one of `ν` if every finite event of `μ` has finite
`ν`-measure. The underlying measurable set stays fixed. -/
def transport (A : μ.FiniteEvent) (h : ∀ s : Set α, MeasurableSet s → μ s ≠ ∞ → ν s ≠ ∞) :
    ν.FiniteEvent :=
  ⟨A.1, h A A.measurableSet A.measure_ne_top⟩

@[simp]
theorem coe_transport (A : μ.FiniteEvent) (h : ∀ s : Set α, MeasurableSet s → μ s ≠ ∞ → ν s ≠ ∞) :
    (A.transport h : Set α) = (A : Set α) :=
  rfl

@[simp]
theorem transport_empty (h : ∀ s : Set α, MeasurableSet s → μ s ≠ ∞ → ν s ≠ ∞) :
    (∅ : μ.FiniteEvent).transport h = ∅ :=
  rfl

@[simp]
theorem transport_union (A B : μ.FiniteEvent)
    (h : ∀ s : Set α, MeasurableSet s → μ s ≠ ∞ → ν s ≠ ∞) :
    (A ∪ B).transport h = A.transport h ∪ B.transport h :=
  rfl

/-- An event of finite measure for `ν` has finite measure for every smaller measure. -/
def ofLE (A : ν.FiniteEvent) (h : μ ≤ ν) : μ.FiniteEvent :=
  A.transport fun s _ hs ↦ ne_top_of_le_ne_top hs (h s)

@[simp]
theorem coe_ofLE (A : ν.FiniteEvent) (h : μ ≤ ν) :
    (A.ofLE h : Set α) = (A : Set α) :=
  rfl

end FiniteEvent

end MeasureTheory.Measure
