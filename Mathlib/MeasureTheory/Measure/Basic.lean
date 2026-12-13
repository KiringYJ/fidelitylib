/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Measure spaces

The definition of a measure and a measure space are in `MeasureTheory.MeasureSpaceDef`, with
only a few basic properties. This file provides many more properties of these objects related to
set operations.
This separation allows the measurability tactic to import only the file `MeasureSpaceDef`, and to
be available in `MeasureSpace` (through `SigmaAlgebra`).

Given a measurable space `α`, a measure on `α` is a function that sends measurable sets to the
extended nonnegative reals that satisfies the following conditions:
1. `μ ∅ = 0`;
2. `μ` is countably additive. This means that the measure of a countable union of pairwise disjoint
   sets is equal to the measure of the individual sets.

Every measure can be canonically extended to an outer measure, so that it assigns values to
all subsets, not just the measurable subsets. On the other hand, an outer measure that is countably
additive on measurable sets can be restricted to measurable sets to obtain a measure.
In this file a measure is defined to be an outer measure that is countably additive on
measurable sets, with the additional assumption that the outer measure is the canonical
extension of the restricted measure.

## Implementation notes

Given `μ : Measure α`, `μ s` is the value of the *outer measure* applied to `s`.
This conveniently allows us to apply the measure to sets without proving that they are measurable.
We get countable subadditivity for all sets, but only countable additivity for measurable sets.

You often don't want to define a measure via its constructor.
Two ways that are sometimes more convenient:
* `Measure.ofMeasurable` is a way to define a measure by only giving its value on measurable sets
  and proving the properties (1) and (2) mentioned above.
* `OuterMeasure.toMeasure` is a way of obtaining a measure from an outer measure by showing that
  all measurable sets in the measurable space are Carathéodory measurable.

To prove that two measures are equal, there are multiple options:
* `ext`: two measures are equal if they are equal on all measurable sets.
* `ext_of_generateFrom_of_iUnion`: two measures are equal if they are equal on a π-system generating
  the measurable sets, if the π-system contains a spanning increasing sequence of sets where the
  measures take finite value (in particular the measures are σ-finite). This is a special case of
  the more general `ext_of_generateFrom_of_cover`
* `ext_of_generate_finite`: two finite measures are equal if they are equal on a π-system
  generating the measurable sets. This is a special case of `ext_of_generateFrom_of_iUnion` using
  `C ∪ {univ}`, but is easier to work with.

A `MeasureSpace` is a class that is a measurable space with a canonical measure.
The measure is denoted `volume`.

## References

* <https://en.wikipedia.org/wiki/Measure_(mathematics)>
* <https://en.wikipedia.org/wiki/Almost_everywhere>

## Tags

measure, almost everywhere, measure space
-/

public section

open Set Function Filter ENNReal
open scoped symmDiff

namespace MeasureTheory

variable {α β ι : Type*} {m : SigmaAlgebra α} {μ : Measure α} {s s₁ s₂ s₃ t u : Set α}

explicit_theorem
/-- A measure is additive on two disjoint sets when the second set is measurable. -/
measure_union.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    {μ : MeasureTheory.Measure.{u_1} α m}
    let sets := Set.{u_1} α;
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets
      (Set.instCompleteAtomicBooleanAlgebra.{u_1} α);
    let order := ChainCompletePartialOrder.toPartialOrder.{u_1} sets
      (ChainCompletePartialOrder.instOfCompleteLattice.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean));
    let bot := HeytingAlgebra.toOrderBot.{u_1} sets (Order.Frame.toHeytingAlgebra.{u_1} sets
      (CompleteDistribLattice.toFrame.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteDistribLattice.{u_1} sets boolean)));
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} (MeasureTheory.Measure.{u_1} α m)
      sets (fun _s : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    {s₁ : sets} {s₂ : sets} (hd : Disjoint.{u_1} sets order bot s₁ s₂)
    (h : MeasurableSet.{u_1} α m s₂) :
    Eq.{1} ENNReal (measure (union s₁ s₂)) (plus (measure s₁) (measure s₂)) :=
  MeasureTheory.measure_union₀.{u_1} α m μ s₁ s₂
    (MeasurableSet.nullMeasurableSet.{u_1} α m μ s₂ h)
    (Disjoint.aedisjoint.{u_1} α m μ s₁ s₂ hd)
end_theorem

explicit_theorem
/-- A measure is additive on two disjoint sets when the first set is measurable. -/
measure_union'.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    {μ : MeasureTheory.Measure.{u_1} α m}
    let sets := Set.{u_1} α;
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets
      (Set.instCompleteAtomicBooleanAlgebra.{u_1} α);
    let order := ChainCompletePartialOrder.toPartialOrder.{u_1} sets
      (ChainCompletePartialOrder.instOfCompleteLattice.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean));
    let bot := HeytingAlgebra.toOrderBot.{u_1} sets (Order.Frame.toHeytingAlgebra.{u_1} sets
      (CompleteDistribLattice.toFrame.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteDistribLattice.{u_1} sets boolean)));
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} (MeasureTheory.Measure.{u_1} α m)
      sets (fun _s : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    {s₁ : sets} {s₂ : sets} (hd : Disjoint.{u_1} sets order bot s₁ s₂)
    (h : MeasurableSet.{u_1} α m s₁) :
    Eq.{1} ENNReal (measure (union s₁ s₂)) (plus (measure s₁) (measure s₂)) :=
  MeasureTheory.measure_union₀'.{u_1} α m μ s₁ s₂
    (MeasurableSet.nullMeasurableSet.{u_1} α m μ s₁ h)
    (Disjoint.aedisjoint.{u_1} α m μ s₁ s₂ hd)
end_theorem

explicit_theorem
/-- Splitting `s` along the measurable set `t` gives `μ (s ∩ t) + μ (s \ t) = μ s`. -/
measure_inter_add_sdiff.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    {μ : MeasureTheory.Measure.{u_1} α m}
    let sets := Set.{u_1} α;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} (MeasureTheory.Measure.{u_1} α m)
      sets (fun _s : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    {t : sets} (s : sets) (ht : MeasurableSet.{u_1} α m t)
    let inside := Inter.inter.{u_1} sets (Set.instInter.{u_1} α) s t;
    let outside := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α) s t; :
    Eq.{1} ENNReal (plus (measure inside) (measure outside)) (measure s) :=
  MeasureTheory.measure_inter_add_sdiff₀.{u_1} α m μ t s
    (MeasurableSet.nullMeasurableSet.{u_1} α m μ t ht)
end_theorem

@[deprecated (since := "2026-06-03")] alias measure_inter_add_diff := measure_inter_add_sdiff

explicit_theorem
/-- The measures of the parts of `s` outside and inside the measurable set `t` sum to `μ s`. -/
measure_sdiff_add_inter.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    {μ : MeasureTheory.Measure.{u_1} α m}
    let sets := Set.{u_1} α;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} (MeasureTheory.Measure.{u_1} α m)
      sets (fun _s : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    {t : sets} (s : sets) (ht : MeasurableSet.{u_1} α m t)
    let inside := Inter.inter.{u_1} sets (Set.instInter.{u_1} α) s t;
    let outside := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α) s t;
    let magma := AddCommSemigroup.toAddCommMagma.{0} ENNReal
      (AddCommMonoid.toAddCommSemigroup.{0} ENNReal ENNReal.instAddCommMonoid);
    let sum := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal
      (instHAdd.{0} ENNReal (AddCommMagma.toAdd.{0} ENNReal magma)); :
    Eq.{1} ENNReal (plus (measure outside) (measure inside)) (measure s) :=
  Eq.trans.{1} ENNReal (sum (measure outside) (measure inside))
    (sum (measure inside) (measure outside)) (measure s)
    (add_comm.{0} ENNReal magma (measure outside) (measure inside))
    (MeasureTheory.measure_inter_add_sdiff.{u_1} α m μ t s ht)
end_theorem

@[deprecated (since := "2026-06-03")] alias measure_diff_add_inter := measure_sdiff_add_inter

theorem measure_sdiff_eq_top (hs : μ s = ∞) (ht : μ t ≠ ∞) : μ (s \ t) = ∞ := by
  contrapose! hs
  exact ((measure_mono (subset_sdiff_union s t)).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hs.lt_top, ht.lt_top⟩))).ne

@[deprecated (since := "2026-06-03")] alias measure_diff_eq_top := measure_sdiff_eq_top

theorem measure_union_add_inter (s : Set α) (ht : MeasurableSet t) :
    μ (s ∪ t) + μ (s ∩ t) = μ s + μ t := by
  rw [← measure_inter_add_sdiff (s ∪ t) ht, Set.union_inter_cancel_right, union_sdiff_right, ←
    measure_inter_add_sdiff s ht]
  ac_rfl

theorem measure_union_add_inter' (hs : MeasurableSet s) (t : Set α) :
    μ (s ∪ t) + μ (s ∩ t) = μ s + μ t := by
  rw [union_comm, inter_comm, measure_union_add_inter t hs, add_comm]

explicit_theorem
/-- The measure of the symmetric difference of null-measurable sets
is the sum of the measures of their two set differences. -/
measure_symmDiff_eq.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    (hs : MeasureTheory.NullMeasurableSet.{u_1} α m s μ)
    (ht : MeasureTheory.NullMeasurableSet.{u_1} α m t μ)
    let eq := Eq.{1} ENNReal;
    let atomicBoolean := Set.instCompleteAtomicBooleanAlgebra.{u_1} α;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets atomicBoolean;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let generalizedBoolean :=
      BooleanAlgebra.toGeneralizedBooleanAlgebra.{u_1} sets (Set.instBooleanAlgebra.{u_1} α);
    let booleanDiff :=
      SDiff.sdiff.{u_1} sets
        (GeneralizedBooleanAlgebra.toSDiff.{u_1} sets generalizedBoolean);
    let setMax :=
      SemilatticeSup.toMax.{u_1} sets
        (Lattice.toSemilatticeSup.{u_1} sets
          (ConditionallyCompleteLattice.toLattice.{u_1} sets
            (CompleteLattice.toConditionallyCompleteLattice.{u_1} sets
              (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean))));
    let symmetricDiff := symmDiff.{u_1} sets setMax (Set.instSDiff.{u_1} α); :
    eq (measure (symmetricDiff s t)) (plus (measure (sdiff s t)) (measure (sdiff t s))) :=
  MeasureTheory.measure_union₀.{u_1} α m μ (booleanDiff s t) (sdiff t s)
    (MeasureTheory.NullMeasurableSet.diff.{u_1} α m μ t s ht hs)
    (Disjoint.aedisjoint.{u_1} α m μ (booleanDiff s t) (booleanDiff t s)
      (disjoint_sdiff_sdiff.{u_1} sets s t generalizedBoolean))
end_theorem

lemma measure_symmDiff_le (s t u : Set α) :
    μ (s ∆ u) ≤ μ (s ∆ t) + μ (t ∆ u) := by
  grw [← measure_union_le, symmDiff_triangle s t u]; rfl

explicit_theorem
/-- The symmetric difference of a finite-measure set and an infinite-measure set
has infinite measure. -/
measure_symmDiff_eq_top.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    let top := Top.top.{0} ENNReal ENNReal.instTop;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (hs : Ne.{1} ENNReal (measure s) top)
    let eq := Eq.{1} ENNReal;
    (ht : eq (measure t) top)
    let atomicBoolean := Set.instCompleteAtomicBooleanAlgebra.{u_1} α;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets atomicBoolean;
    let setMax :=
      SemilatticeSup.toMax.{u_1} sets
        (Lattice.toSemilatticeSup.{u_1} sets
          (ConditionallyCompleteLattice.toLattice.{u_1} sets
            (CompleteLattice.toConditionallyCompleteLattice.{u_1} sets
              (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean))));
    let symmetricDiff := symmDiff.{u_1} sets setMax (Set.instSDiff.{u_1} α); :
    eq (measure (symmetricDiff s t)) top :=
  MeasureTheory.measure_mono_top.{u_1} α m μ (sdiff t s) (symmetricDiff s t)
    (Set.subset_union_right.{u_1} α (sdiff s t) (sdiff t s))
    (MeasureTheory.measure_sdiff_eq_top.{u_1} α m μ t s ht hs)
end_theorem

explicit_theorem
/-- The measures of a measurable set and its complement sum to the total mass. -/
measure_add_measure_compl.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    {μ : MeasureTheory.Measure.{u_1} α m}
    let sets := Set.{u_1} α;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} (MeasureTheory.Measure.{u_1} α m)
      sets (fun _s : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    {s : sets} (h : MeasurableSet.{u_1} α m s)
    let complement := Compl.compl.{u_1} sets (Set.instCompl.{u_1} α) s; :
    Eq.{1} ENNReal (plus (measure s) (measure complement)) (measure (Set.univ.{u_1} α)) :=
  MeasureTheory.measure_add_measure_compl₀.{u_1} α m μ s
    (MeasurableSet.nullMeasurableSet.{u_1} α m μ s h)
end_theorem

explicit_theorem
/-- Countable additivity for a pairwise a.e.-disjoint family of null-measurable sets. -/
measure_biUnion₀.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures} {s : Set.{u_2} β}
    let sets := Set.{u_1} α;
    {f : β → sets}
    (hs : Set.Countable.{u_2} β s)
    let pair := Function.onFun.{(u_2 + 1), (u_1 + 1), 1} β sets Prop
      (MeasureTheory.AEDisjoint.{u_1} α m μ) f;
    (hd : Set.Pairwise.{u_2} β s pair)
    let mem := Membership.mem.{u_2, u_2} β (Set.{u_2} β) (Set.instMembership.{u_2} β) s;
    (h : ∀ b : β, mem b → MeasureTheory.NullMeasurableSet.{u_1} α m (f b) μ)
    let elements := Set.Elem.{u_2} β s;
    let val := Subtype.val.{(u_2 + 1)} β (fun b : β => mem b);
    let property := Subtype.property.{(u_2 + 1)} β (fun b : β => mem b);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let indexedUnion := Set.iUnion.{u_1, (u_2 + 1)} α β
      (fun b : β => Set.iUnion.{u_1, 0} α (mem b) (fun _h : mem b => f b));
    let restricted := fun b : elements => f (val b);
    let subtypeUnion := Set.iUnion.{u_1, (u_2 + 1)} α elements restricted;
    let total := tsum.{0, u_2} ENNReal elements ENNReal.instAddCommMonoid
      ENNReal.instTopologicalSpace
      (fun b : elements => measure (f (val b))) (SummationFilter.unconditional.{u_2} elements); :
    Eq.{1} ENNReal (measure indexedUnion) total :=
  Eq.trans.{1} ENNReal (measure indexedUnion) (measure subtypeUnion) total
    (congrArg.{(u_1 + 1), 1} sets ENNReal indexedUnion subtypeUnion measure
      (Set.biUnion_eq_iUnion.{u_2, u_1} β α s (fun b : β => fun _h : mem b => f b)))
    (MeasureTheory.measure_iUnion₀.{u_2, u_1} elements α m μ
      (Encodable.countable.{u_2} elements (Set.Countable.toEncodable.{u_2} β s hs)) restricted
      (Set.Pairwise.on_injective.{u_2, u_2} β elements pair val s hd
        (Subtype.coe_injective.{(u_2 + 1)} β (fun b : β => mem b)) property)
      (fun b : elements => h (val b) (property b)))
end_theorem

explicit_theorem
/-- Countable additivity for a pairwise disjoint, measurable family indexed by a set. -/
measure_biUnion.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let indexSets := Set.{u_2} β;
    {s : indexSets}
    let sets := Set.{u_1} α;
    {f : β → sets}
    (hs : Set.Countable.{u_2} β s)
    let atomicBoolean := Set.instCompleteAtomicBooleanAlgebra.{u_1} α;
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets atomicBoolean;
    let order :=
      ChainCompletePartialOrder.toPartialOrder.{u_1} sets
        (ChainCompletePartialOrder.instOfCompleteLattice.{u_1} sets
          (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean));
    let bottom :=
      HeytingAlgebra.toOrderBot.{u_1} sets
        (Order.Frame.toHeytingAlgebra.{u_1} sets
          (CompleteDistribLattice.toFrame.{u_1} sets
            (CompleteBooleanAlgebra.toCompleteDistribLattice.{u_1} sets boolean)));
    (hd : Set.PairwiseDisjoint.{u_1, u_2} sets β order bottom s f)
    let mem := Membership.mem.{u_2, u_2} β indexSets (Set.instMembership.{u_2} β);
    (h : ∀ b : β, (mem s b) → MeasurableSet.{u_1} α m (f b))
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ; :
    Eq.{1} ENNReal
      (measure
        (Set.iUnion.{u_1, (u_2 + 1)} α β
          (fun b : β => Set.iUnion.{u_1, 0} α (mem s b) (fun _x : mem s b => f b))))
      (tsum.{0, u_2} ENNReal (Set.Elem.{u_2} β s) ENNReal.instAddCommMonoid
        ENNReal.instTopologicalSpace
        (fun p : Set.Elem.{u_2} β s =>
          measure (f (Subtype.val.{(u_2 + 1)} β (fun x : β => mem s x) p)))
        (SummationFilter.unconditional.{u_2} (Set.Elem.{u_2} β s))) :=
  MeasureTheory.measure_biUnion₀.{u_1, u_2} α β m μ s f hs
    (Set.PairwiseDisjoint.aedisjoint.{u_2, u_1} β α m μ f s hd)
    (fun b : β => fun hb : mem s b => MeasurableSet.nullMeasurableSet.{u_1} α m μ (f b) (h b hb))
end_theorem

theorem measure_sUnion₀ {S : Set (Set α)} (hs : S.Countable) (hd : S.Pairwise (AEDisjoint μ))
    (h : ∀ s ∈ S, NullMeasurableSet s μ) : μ (⋃₀ S) = ∑' s : S, μ s := by
  rw [sUnion_eq_biUnion, measure_biUnion₀ hs hd h]

theorem measure_sUnion {S : Set (Set α)} (hs : S.Countable) (hd : S.Pairwise Disjoint)
    (h : ∀ s ∈ S, MeasurableSet s) : μ (⋃₀ S) = ∑' s : S, μ s := by
  rw [sUnion_eq_biUnion, measure_biUnion hs hd h]

theorem measure_biUnion_finset₀ {s : Finset ι} {f : ι → Set α}
    (hd : Set.Pairwise (↑s) (AEDisjoint μ on f)) (hm : ∀ b ∈ s, NullMeasurableSet (f b) μ) :
    μ (⋃ b ∈ s, f b) = ∑ p ∈ s, μ (f p) := by
  rw [← Finset.sum_attach, Finset.attach_eq_univ, ← tsum_fintype (L := .unconditional s)]
  exact measure_biUnion₀ s.countable_toSet hd hm

explicit_theorem
/-- Finite additivity for a pairwise disjoint, measurable family indexed by a finset. -/
measure_biUnion_finset.{u_1, u_3} {α : Type u_1}
    {ι : Type u_3}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    {s : Finset.{u_3} ι}
    let sets := Set.{u_1} α;
    {f : ι → sets}
    let atomicBoolean := Set.instCompleteAtomicBooleanAlgebra.{u_1} α;
    let toSet := SetLike.coe.{u_3, u_3} (Finset.{u_3} ι) ι (Finset.instSetLike.{u_3} ι);
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets atomicBoolean;
    let order :=
      ChainCompletePartialOrder.toPartialOrder.{u_1} sets
        (ChainCompletePartialOrder.instOfCompleteLattice.{u_1} sets
          (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean));
    let bottom :=
      HeytingAlgebra.toOrderBot.{u_1} sets
        (Order.Frame.toHeytingAlgebra.{u_1} sets
          (CompleteDistribLattice.toFrame.{u_1} sets
            (CompleteBooleanAlgebra.toCompleteDistribLattice.{u_1} sets boolean)));
    (hd : Set.PairwiseDisjoint.{u_1, u_3} sets ι order bottom (toSet s) f)
    let mem :=
      Membership.mem.{u_3, u_3} ι (Finset.{u_3} ι)
        (SetLike.instMembership.{u_3, u_3} (Finset.{u_3} ι) ι (Finset.instSetLike.{u_3} ι));
    (hm : ∀ b : ι, (mem s b) → MeasurableSet.{u_1} α m (f b))
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ; :
    Eq.{1} ENNReal
      (measure
        (Set.iUnion.{u_1, (u_3 + 1)} α ι
          (fun b : ι => Set.iUnion.{u_1, 0} α (mem s b) (fun _x : mem s b => f b))))
      (Finset.sum.{u_3, 0} ι ENNReal ENNReal.instAddCommMonoid s (fun p : ι => measure (f p))) :=
  MeasureTheory.measure_biUnion_finset₀.{u_1, u_3} α ι m μ s f
    (Set.PairwiseDisjoint.aedisjoint.{u_3, u_1} ι α m μ f (toSet s) hd)
    (fun b : ι => fun hb : mem s b => MeasurableSet.nullMeasurableSet.{u_1} α m μ (f b) (hm b hb))
end_theorem

/-- The measure of an a.e. disjoint union (even uncountable) of null-measurable sets is at least
the sum of the measures of the sets. -/
theorem tsum_meas_le_meas_iUnion_of_disjoint₀ (μ : Measure α)
    {As : ι → Set α} (As_mble : ∀ i : ι, NullMeasurableSet (As i) μ)
    (As_disj : Pairwise (AEDisjoint μ on As)) : (∑' i, μ (As i)) ≤ μ (⋃ i, As i) := by
  rw [ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
  intro s
  simp only [← measure_biUnion_finset₀ (fun _i _hi _j _hj hij => As_disj hij) fun i _ => As_mble i]
  gcongr
  exact iUnion_subset fun _ ↦ Subset.rfl

explicit_theorem
/-- The measure of a disjoint union (even uncountable) of measurable sets is at least the sum of
the measures of the sets. -/
tsum_meas_le_meas_iUnion_of_disjoint.{u_1, u_3} {α : Type u_1}
    {ι : Type u_3}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    (μ : measures)
    let sets := Set.{u_1} α;
    {As : ι → sets}
    (As_mble : ∀ i : ι, MeasurableSet.{u_1} α m (As i))
    let atomicBoolean := Set.instCompleteAtomicBooleanAlgebra.{u_1} α;
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets atomicBoolean;
    let order :=
      ChainCompletePartialOrder.toPartialOrder.{u_1} sets
        (ChainCompletePartialOrder.instOfCompleteLattice.{u_1} sets
          (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean));
    let bottom :=
      HeytingAlgebra.toOrderBot.{u_1} sets
        (Order.Frame.toHeytingAlgebra.{u_1} sets
          (CompleteDistribLattice.toFrame.{u_1} sets
            (CompleteBooleanAlgebra.toCompleteDistribLattice.{u_1} sets boolean)));
    let disjoint := Disjoint.{u_1} sets order bottom;
    (As_disj : Pairwise.{u_3} ι (Function.onFun.{(u_3 + 1), (u_1 + 1), 1} ι sets Prop disjoint As))
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ; :
    LE.le.{0} ENNReal ENNReal.instLE
      (tsum.{0, u_3} ENNReal ι ENNReal.instAddCommMonoid ENNReal.instTopologicalSpace
        (fun i : ι => measure (As i)) (SummationFilter.unconditional.{u_3} ι))
      (measure (Set.iUnion.{u_1, (u_3 + 1)} α ι (fun i : ι => As i))) :=
  MeasureTheory.tsum_meas_le_meas_iUnion_of_disjoint₀.{u_1, u_3} α ι m μ As
    (fun i : ι => MeasurableSet.nullMeasurableSet.{u_1} α m μ (As i) (As_mble i))
    (fun x : ι =>
      fun x' : ι =>
        fun h : Ne.{(u_3 + 1)} ι x x' =>
          Disjoint.aedisjoint.{u_1} α m μ (As x) (As x') (As_disj x x' h))
end_theorem

/-- If `s` is a countable set, then the measure of its preimage can be found as the sum of measures
of the fibers `f ⁻¹' {y}`. -/
theorem tsum_measure_preimage_singleton {s : Set β} (hs : s.Countable) {f : α → β}
    (hf : ∀ y ∈ s, MeasurableSet (f ⁻¹' {y})) : (∑' b : s, μ (f ⁻¹' {↑b})) = μ (f ⁻¹' s) := by
  rw [← Set.biUnion_preimage_singleton, measure_biUnion hs (pairwiseDisjoint_fiber f s) hf]

lemma measure_preimage_eq_zero_iff_of_countable {s : Set β} {f : α → β} (hs : s.Countable) :
    μ (f ⁻¹' s) = 0 ↔ ∀ x ∈ s, μ (f ⁻¹' {x}) = 0 := by
  rw [← biUnion_preimage_singleton, measure_biUnion_null_iff hs]

/-- If `s` is a `Finset`, then the measure of its preimage can be found as the sum of measures
of the fibers `f ⁻¹' {y}`. -/
theorem sum_measure_preimage_singleton (s : Finset β) {f : α → β}
    (hf : ∀ y ∈ s, MeasurableSet (f ⁻¹' {y})) : (∑ b ∈ s, μ (f ⁻¹' {b})) = μ (f ⁻¹' ↑s) := by
  simp only [← measure_biUnion_finset (pairwiseDisjoint_fiber f s) hf,
    Finset.set_biUnion_preimage_singleton]

@[simp] lemma sum_measure_singleton {s : Finset α} [MeasurableSingletonClass α] :
    ∑ x ∈ s, μ {x} = μ s := by
  trans ∑ x ∈ s, μ (id ⁻¹' {x})
  · simp
  rw [sum_measure_preimage_singleton]
  · simp
  · simp

explicit_theorem
/-- Removing a set whose intersection with the original set is null preserves measure. -/
measure_sdiff_null'.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s₁ : sets}
    {s₂ : sets}
    let eq := Eq.{1} ENNReal;
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let zero := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (h : eq (measure (inter s₁ s₂)) zero)
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let ae :=
      MeasureTheory.ae.{u_1, u_1} α measures (MeasureTheory.Measure.instFunLike.{u_1} α m)
        (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ;
    let aeEq := Filter.EventuallyEqSet.{u_1} α ae; :
    eq (measure (sdiff s₁ s₂)) (measure s₁) :=
  MeasureTheory.measure_congr.{u_1, u_1} α measures (MeasureTheory.Measure.instFunLike.{u_1} α m)
    (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ (sdiff s₁ s₂) s₁
    (Iff.mpr (aeEq (sdiff s₁ s₂) s₁) (eq (measure (inter s₁ s₂)) zero)
      (MeasureTheory.sdiff_ae_eq_self.{u_1, u_1} α measures
        (MeasureTheory.Measure.instFunLike.{u_1} α m)
        (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ s₁ s₂) h)
end_theorem

@[deprecated (since := "2026-06-03")] alias measure_diff_null' := measure_sdiff_null'

explicit_theorem
/-- A null-measurable set and the part of another set outside it have
measures summing to the measure of their union. -/
measure_add_sdiff.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets} (hs : MeasureTheory.NullMeasurableSet.{u_1} α m s μ) (t : sets)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let outside := sdiff t s;
    let total := plus (measure s) (measure outside); :
    Eq.{1} ENNReal total (measure (union s t)) :=
  Eq.trans.{1} ENNReal total (measure (union s outside)) (measure (union s t))
    (Eq.symm.{1} ENNReal (measure (union s outside)) total
      (MeasureTheory.measure_union₀'.{u_1} α m μ s outside hs
        (Disjoint.aedisjoint.{u_1} α m μ s outside (Set.disjoint_sdiff_right.{u_1} α s t))))
    (congrArg.{(u_1 + 1), 1} sets ENNReal (union s outside) (union s t) measure
      (Set.union_sdiff_self.{u_1} α s t))
end_theorem

@[deprecated (since := "2026-06-03")] alias measure_add_diff := measure_add_sdiff

explicit_theorem
/-- Removing a finite null-measurable set leaves the monus of its measure
from the measure of the union. -/
measure_sdiff'.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α;
    {t : sets} (s : sets) (hm : MeasureTheory.NullMeasurableSet.{u_1} α m t μ)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (h_fin : Ne.{1} ENNReal (measure t) (Top.top.{0} ENNReal ENNReal.instTop))
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let magma := AddCommSemigroup.toAddCommMagma.{0} ENNReal
      (AddCommMonoid.toAddCommSemigroup.{0} ENNReal ENNReal.instAddCommMonoid);
    let addComm := add_comm.{0} ENNReal magma;
    let trans := Eq.trans.{1} ENNReal;
    let outside := measure (sdiff s t);
    let total := measure (union s t); :
    Eq.{1} ENNReal outside (ENNReal.monus total (measure t)) :=
  ENNReal.eq_monus_of_add_eq outside total (measure t) h_fin
    (trans (plus outside (measure t)) (plus (measure t) outside) total
      (addComm outside (measure t))
      (trans (plus (measure t) outside) (measure (union t s)) total
        (MeasureTheory.measure_add_sdiff.{u_1} α m μ t hm s)
        (congrArg.{(u_1 + 1), 1} sets ENNReal (union t s) (union s t) measure
          (Set.union_comm.{u_1} α t s))))
end_theorem

@[deprecated (since := "2026-06-03")] alias measure_diff' := measure_sdiff'

explicit_theorem
/-- For nested sets, the measure of the difference is the extended-real monus
when the smaller set is null-measurable and has finite measure. -/
measure_sdiff.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s₁ : sets}
    {s₂ : sets}
    (h : LE.le.{u_1} sets (Set.instLE.{u_1} α) s₂ s₁)
    (h₂ : MeasureTheory.NullMeasurableSet.{u_1} α m s₂ μ)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (h_fin : Ne.{1} ENNReal (measure s₂) (Top.top.{0} ENNReal ENNReal.instTop))
    let eq := Eq.{1} ENNReal;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let subtract := fun a : sets => ENNReal.monus (measure a) (measure s₂); :
    eq (measure (sdiff s₁ s₂)) (ENNReal.monus (measure s₁) (measure s₂)) :=
  Eq.trans.{1} ENNReal (measure (sdiff s₁ s₂)) (subtract (union s₁ s₂)) (subtract s₁)
    (MeasureTheory.measure_sdiff'.{u_1} α m μ s₂ s₁ h₂ h_fin)
    (congrArg.{(u_1 + 1), 1} sets ENNReal (union s₁ s₂) s₁ subtract
      (Set.union_eq_self_of_subset_right.{u_1} α s₁ s₂ h))
end_theorem

@[deprecated (since := "2026-06-03")] alias measure_diff := measure_sdiff

explicit_theorem
/-- The extended-real monus of two measures is bounded by the measure of the
first set minus the second. -/
le_measure_sdiff.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s₁ : sets}
    {s₂ : sets}
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ; :
    le (ENNReal.monus (measure s₁) (measure s₂)) (measure (sdiff s₁ s₂)) :=
  Iff.mpr (le (ENNReal.monus (measure s₁) (measure s₂)) (measure (sdiff s₁ s₂)))
    (le (measure s₁) (plus (measure s₂) (measure (sdiff s₁ s₂))))
    (ENNReal.monus_le_iff_left (measure s₁) (measure s₂) (measure (sdiff s₁ s₂)))
    (LE.le.trans.{0} ENNReal preorder
      (measure s₁) (plus (measure (inter s₁ s₂)) (measure (sdiff s₁ s₂)))
      (plus (measure s₂) (measure (sdiff s₁ s₂)))
      (MeasureTheory.measure_le_inter_add_sdiff.{u_1, u_1} α measures funLike outer μ s₁ s₂)
      (add_le_add.{0} ENNReal (measure (inter s₁ s₂)) (measure s₂) (measure (sdiff s₁ s₂))
        (measure (sdiff s₁ s₂)) ENNReal.instAdd
        preorder
        (IsOrderedAddMonoid.toAddLeftMono.{0} ENNReal ENNReal.instAddCommMonoid
          preorder
          ENNReal.instIsOrderedAddMonoid)
        (IsOrderedAddMonoid.toAddRightMono.{0} ENNReal ENNReal.instAddCommMonoid
          preorder
          ENNReal.instIsOrderedAddMonoid)
        (MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ (inter s₁ s₂) s₂
          (Set.inter_subset_right.{u_1} α s₁ s₂))
        (le_refl.{0} ENNReal preorder
          (measure (sdiff s₁ s₂)))))
end_theorem

@[deprecated (since := "2026-06-03")] alias le_measure_diff := le_measure_sdiff

explicit_theorem
/-- The measure of the symmetric difference bounds the extended-real monus
of the two measures. -/
le_measure_symmDiff.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s₁ : sets}
    {s₂ : sets}
    let atomicBoolean := Set.instCompleteAtomicBooleanAlgebra.{u_1} α;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets atomicBoolean;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let setMax :=
      SemilatticeSup.toMax.{u_1} sets
        (Lattice.toSemilatticeSup.{u_1} sets
          (ConditionallyCompleteLattice.toLattice.{u_1} sets
            (CompleteLattice.toConditionallyCompleteLattice.{u_1} sets
              (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean))));
    let symmetricDiff := symmDiff.{u_1} sets setMax (Set.instSDiff.{u_1} α); :
    LE.le.{0} ENNReal ENNReal.instLE (ENNReal.monus (measure s₁) (measure s₂))
      (measure (symmetricDiff s₁ s₂)) :=
  le_trans.{0} ENNReal (PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder)
    (ENNReal.monus (measure s₁) (measure s₂))
    (measure (sdiff s₁ s₂)) (measure (symmetricDiff s₁ s₂))
    (MeasureTheory.le_measure_sdiff.{u_1} α m μ s₁ s₂)
    (MeasureTheory.measure_mono.{u_1, u_1} α measures (MeasureTheory.Measure.instFunLike.{u_1} α m)
      (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ (sdiff s₁ s₂) (symmetricDiff s₁ s₂)
      (Set.subset_union_left.{u_1} α (sdiff s₁ s₂) (sdiff s₂ s₁)))
end_theorem

explicit_theorem
/-- If the measure of the symmetric difference of two sets is finite,
then one has infinite measure if and only if the other one does. -/
measure_eq_top_iff_of_symmDiff.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α; {s : sets} {t : sets}
    let top := Top.top.{0} ENNReal ENNReal.instTop;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets
      (Set.instCompleteAtomicBooleanAlgebra.{u_1} α);
    let setMax :=
      SemilatticeSup.toMax.{u_1} sets
        (Lattice.toSemilatticeSup.{u_1} sets
          (ConditionallyCompleteLattice.toLattice.{u_1} sets
            (CompleteLattice.toConditionallyCompleteLattice.{u_1} sets
              (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean))));
    let symmetricDiff := symmDiff.{u_1} sets setMax (Set.instSDiff.{u_1} α);
    (hμst : Ne.{1} ENNReal (measure (symmetricDiff s t)) top)
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let sInfinite := Eq.{1} ENNReal (measure s) top;
    let tInfinite := Eq.{1} ENNReal (measure t) top; :
    Iff sInfinite tInfinite :=
  Iff.intro sInfinite tInfinite
    (fun hs : sInfinite =>
      Classical.byContradiction tInfinite (fun ht : Not tInfinite =>
        hμst (MeasureTheory.measure_mono_top.{u_1} α m μ (sdiff s t) (symmetricDiff s t)
          (Set.subset_union_left.{u_1} α (sdiff s t) (sdiff t s))
          (MeasureTheory.measure_sdiff_eq_top.{u_1} α m μ s t hs ht))))
    (fun ht : tInfinite =>
      Classical.byContradiction sInfinite (fun hs : Not sInfinite =>
        hμst (MeasureTheory.measure_symmDiff_eq_top.{u_1} α m μ s t hs ht)))
end_theorem

explicit_theorem
/-- If the measure of the symmetric difference of two sets is finite,
then one has finite measure if and only if the other one does. -/
measure_ne_top_iff_of_symmDiff.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    let top := Top.top.{0} ENNReal ENNReal.instTop;
    let boolean :=
      CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets
        (Set.instCompleteAtomicBooleanAlgebra.{u_1} α);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let setMax :=
      SemilatticeSup.toMax.{u_1} sets
        (Lattice.toSemilatticeSup.{u_1} sets
          (ConditionallyCompleteLattice.toLattice.{u_1} sets
            (CompleteLattice.toConditionallyCompleteLattice.{u_1} sets
              (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean))));
    let symmetricDiff := symmDiff.{u_1} sets setMax (Set.instSDiff.{u_1} α);
    (hμst : Ne.{1} ENNReal (measure (symmetricDiff s t)) top) :
    Iff (Ne.{1} ENNReal (measure s) top) (Ne.{1} ENNReal (measure t) top) :=
  Iff.ne.{1, 1} ENNReal ENNReal (measure s) top (measure t) top
    (MeasureTheory.measure_eq_top_iff_of_symmDiff.{u_1} α m μ s t hμst)
end_theorem

explicit_theorem
/-- A strict bound on the larger set's measure gives the corresponding
strict bound on the measure of the set difference. -/
measure_sdiff_lt_of_lt_add.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α; {s : sets} {t : sets}
    (hs : MeasureTheory.NullMeasurableSet.{u_1} α m s μ)
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (hst : subset s t)
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    (hs' : Ne.{1} ENNReal (measure s) (Top.top.{0} ENNReal ENNReal.instTop))
    {ε : ENNReal}
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let lt := LT.lt.{0} ENNReal (Preorder.toLT.{0} ENNReal preorder);
    (h : lt (measure t) (plus (measure s) ε))
    let magma := AddCommSemigroup.toAddCommMagma.{0} ENNReal
      (AddCommMonoid.toAddCommSemigroup.{0} ENNReal ENNReal.instAddCommMonoid);
    let addComm := add_comm.{0} ENNReal magma;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let mono := MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ;
    let difference := measure (SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α) t s);
    let massMonus := ENNReal.monus (measure t) (measure s); :
    lt difference ε :=
  Eq.mpr.{0} (lt difference ε) (lt massMonus ε)
    (congrArg.{1, 1} ENNReal Prop difference massMonus (fun r : ENNReal => lt r ε)
      (MeasureTheory.measure_sdiff.{u_1} α m μ t s hst hs hs'))
    (ENNReal.monus_lt_of_lt_add (measure t) ε (measure s) (mono s t hst)
      (Eq.mp.{0} (lt (measure t) (plus (measure s) ε)) (lt (measure t) (plus ε (measure s)))
        (congrArg.{1, 1} ENNReal Prop (plus (measure s) ε) (plus ε (measure s)) (lt (measure t))
          (addComm (measure s) ε)) h))
end_theorem

@[deprecated (since := "2026-06-03")] alias measure_diff_lt_of_lt_add := measure_sdiff_lt_of_lt_add

explicit_theorem
/-- For nested sets, the measure of the difference is bounded exactly
when the corresponding additive bound holds for the larger set. -/
measure_sdiff_le_iff_le_add.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α; {s : sets} {t : sets}
    (hs : MeasureTheory.NullMeasurableSet.{u_1} α m s μ)
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (hst : subset s t)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (hs' : Ne.{1} ENNReal (measure s) (Top.top.{0} ENNReal ENNReal.instTop))
    {ε : ENNReal}
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let difference := measure (SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α) t s);
    let massMonus := ENNReal.monus (measure t) (measure s);
    let bound := le (measure t) (plus (measure s) ε); :
    Iff (le difference ε) bound :=
  Eq.mpr.{0} (Iff (le difference ε) bound) (Iff (le massMonus ε) bound)
    (congrArg.{1, 1} ENNReal Prop difference massMonus (fun r : ENNReal => Iff (le r ε) bound)
      (MeasureTheory.measure_sdiff.{u_1} α m μ t s hst hs hs'))
    (ENNReal.monus_le_iff_left (measure t) (measure s) ε)
end_theorem

@[deprecated (since := "2026-06-03")]
alias measure_diff_le_iff_le_add := measure_sdiff_le_iff_le_add

explicit_theorem
/-- Nested sets have equal measure when their set difference is null. -/
measure_eq_measure_of_null_sdiff.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    (hst : LE.le.{u_1} sets (Set.instLE.{u_1} α) s t)
    let eq := Eq.{1} ENNReal;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let zero := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (h_nullsdiff : eq (measure (sdiff t s)) zero)
    let ae :=
      MeasureTheory.ae.{u_1, u_1} α measures (MeasureTheory.Measure.instFunLike.{u_1} α m)
        (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ;
    let aeSubset := Filter.EventuallySubset.{u_1} α ae; :
    eq (measure s) (measure t) :=
  MeasureTheory.measure_congr.{u_1, u_1} α measures (MeasureTheory.Measure.instFunLike.{u_1} α m)
    (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ s t
    (Filter.EventuallySubset.antisymm.{u_1} α s t ae (LE.le.eventuallySubset.{u_1} α ae s t hst)
      (Iff.mpr (aeSubset t s) (eq (measure (sdiff t s)) zero)
        (MeasureTheory.ae_le_set.{u_1, u_1} α measures (MeasureTheory.Measure.instFunLike.{u_1} α m)
          (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ t s) h_nullsdiff))
end_theorem

@[deprecated (since := "2026-06-03")]
alias measure_eq_measure_of_null_diff := measure_eq_measure_of_null_sdiff

explicit_theorem
/-- All three nested sets have equal measure if the
difference of the outer sets is null. -/
measure_eq_measure_of_between_null_sdiff.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α; {s₁ : sets} {s₂ : sets} {s₃ : sets}
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (h12 : subset s₁ s₂) (h23 : subset s₂ s₃)
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let eq := Eq.{1} ENNReal;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let zero := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero);
    (h_nullsdiff : eq (measure (sdiff s₃ s₁)) zero)
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let mono := MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ;
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let m₁ := measure s₁;
    let m₂ := measure s₂;
    let m₃ := measure s₃;
    let antisymm := LE.le.antisymm.{0} ENNReal ENNReal.instPartialOrder;
    let leTrans := LE.le.trans.{0} ENNReal preorder; :
    And (eq m₁ m₂) (eq m₂ m₃) :=
  have ends : eq m₁ m₃ := MeasureTheory.measure_eq_measure_of_null_sdiff.{u_1} α m μ s₁ s₃
    (Set.Subset.trans.{u_1} α s₁ s₂ s₃ h12 h23) h_nullsdiff;
  have le31 : le m₃ m₁ :=
    Eq.le.{0} ENNReal preorder m₃ m₁ (Eq.symm.{1} ENNReal m₁ m₃ ends);
  have le12 : le m₁ m₂ := mono s₁ s₂ h12;
  have le23 : le m₂ m₃ := mono s₂ s₃ h23;
  And.intro (eq m₁ m₂) (eq m₂ m₃)
    (antisymm m₁ m₂ le12 (leTrans m₂ m₃ m₁ le23 le31))
    (antisymm m₂ m₃ le23 (leTrans m₃ m₁ m₂ le31 le12))
end_theorem

@[deprecated (since := "2026-06-03")]
alias measure_eq_measure_of_between_null_diff := measure_eq_measure_of_between_null_sdiff

explicit_theorem
/-- If the difference of the outer sets in a nested triple is null,
the two smaller sets have equal measure. -/
measure_eq_measure_smaller_of_between_null_sdiff.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s₁ : sets}
    {s₂ : sets}
    {s₃ : sets}
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (h12 : subset s₁ s₂)
    (h23 : subset s₂ s₃)
    let eq := Eq.{1} ENNReal;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (h_nullsdiff :
      eq (measure (SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α) s₃ s₁))
        (OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero))) :
    eq (measure s₁) (measure s₂) :=
  And.left (eq (measure s₁) (measure s₂)) (eq (measure s₂) (measure s₃))
    (MeasureTheory.measure_eq_measure_of_between_null_sdiff.{u_1} α m μ s₁ s₂ s₃
      h12 h23 h_nullsdiff)
end_theorem

@[deprecated (since := "2026-06-03")]
alias measure_eq_measure_smaller_of_between_null_diff :=
  measure_eq_measure_smaller_of_between_null_sdiff

explicit_theorem
/-- If the difference of the outer sets in a nested triple is null,
the two larger sets have equal measure. -/
measure_eq_measure_larger_of_between_null_sdiff.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s₁ : sets}
    {s₂ : sets}
    {s₃ : sets}
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (h12 : subset s₁ s₂)
    (h23 : subset s₂ s₃)
    let eq := Eq.{1} ENNReal;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (h_nullsdiff :
      eq (measure (SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α) s₃ s₁))
        (OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero))) :
    eq (measure s₂) (measure s₃) :=
  And.right (eq (measure s₁) (measure s₂)) (eq (measure s₂) (measure s₃))
    (MeasureTheory.measure_eq_measure_of_between_null_sdiff.{u_1} α m μ s₁ s₂ s₃
      h12 h23 h_nullsdiff)
end_theorem

@[deprecated (since := "2026-06-03")]
alias measure_eq_measure_larger_of_between_null_diff :=
  measure_eq_measure_larger_of_between_null_sdiff

explicit_theorem
/-- The measure of the complement of a finite null-measurable set is the
monus of its measure from the total mass. -/
measure_compl₀.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets} (h : MeasureTheory.NullMeasurableSet.{u_1} α m s μ)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (hs : Ne.{1} ENNReal (measure s) (Top.top.{0} ENNReal ENNReal.instTop))
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let magma := AddCommSemigroup.toAddCommMagma.{0} ENNReal
      (AddCommMonoid.toAddCommSemigroup.{0} ENNReal ENNReal.instAddCommMonoid);
    let addComm := add_comm.{0} ENNReal magma;
    let part := measure s;
    let outside := measure (Compl.compl.{u_1} sets (Set.instCompl.{u_1} α) s);
    let total := measure (Set.univ.{u_1} α); :
    Eq.{1} ENNReal outside (ENNReal.monus total part) :=
  ENNReal.eq_monus_of_add_eq outside total part hs
    (Eq.trans.{1} ENNReal (plus outside part) (plus part outside) total
      (addComm outside part)
      (MeasureTheory.measure_add_measure_compl₀.{u_1} α m μ s h))
end_theorem

explicit_theorem
/-- The measure of the complement of a measurable set of finite measure is the
extended-real monus of the total mass and the measure of the set. -/
measure_compl.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    (h₁ : MeasurableSet.{u_1} α m s)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (h_fin : Ne.{1} ENNReal (measure s) (Top.top.{0} ENNReal ENNReal.instTop)) :
    Eq.{1} ENNReal (measure (Compl.compl.{u_1} sets (Set.instCompl.{u_1} α) s))
      (ENNReal.monus (measure (Set.univ.{u_1} α)) (measure s)) :=
  MeasureTheory.measure_compl₀.{u_1} α m μ s (MeasurableSet.nullMeasurableSet.{u_1} α m μ s h₁)
    h_fin
end_theorem

explicit_theorem
/-- Intersecting a set with another preserves measure if the part removed is null. -/
measure_inter_conull'.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    let eq := Eq.{1} ENNReal;
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let zero := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (ht : eq (measure (sdiff s t)) zero)
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let compl := Compl.compl.{u_1} sets (Set.instCompl.{u_1} α);
    let inside := inter s t;
    let outside := sdiff s (compl t); :
    eq (measure inside) (measure s) :=
  Eq.trans.{1} ENNReal (measure inside) (measure outside) (measure s)
    (congrArg.{(u_1 + 1), 1} sets ENNReal inside outside measure
      (Eq.symm.{(u_1 + 1)} sets outside inside (Set.sdiff_compl.{u_1} α s t)))
    (MeasureTheory.measure_sdiff_null'.{u_1} α m μ s (compl t) ht)
end_theorem

explicit_theorem
/-- Intersecting with a conull set preserves measure. -/
measure_inter_conull.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    let eq := Eq.{1} ENNReal;
    let compl := Compl.compl.{u_1} sets (Set.instCompl.{u_1} α);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (ht :
      eq (measure (compl t))
        (OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero)))
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let inside := inter s t;
    let outside := sdiff s (compl t); :
    eq (measure inside) (measure s) :=
  Eq.trans.{1} ENNReal (measure inside) (measure outside) (measure s)
    (congrArg.{(u_1 + 1), 1} sets ENNReal inside outside measure
      (Eq.symm.{(u_1 + 1)} sets outside inside (Set.sdiff_compl.{u_1} α s t)))
    (MeasureTheory.measure_sdiff_null.{u_1, u_1} α measures
      (MeasureTheory.Measure.instFunLike.{u_1} α m)
      (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ s (compl t) ht)
end_theorem

explicit_theorem
/-- A union agrees almost everywhere with its left set exactly
when the right set is almost everywhere included in the left set. -/
@[simp]
union_ae_eq_left_iff_ae_subset.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α; {s : sets} {t : sets}
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let ae := MeasureTheory.ae.{u_1, u_1} α measures funLike outer μ;
    let aeEq := Filter.EventuallyEqSet.{u_1} α ae;
    let aeSubset := Filter.EventuallySubset.{u_1} α ae;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let zero := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero);
    let eq := Eq.{1} ENNReal;
    let both := union s t;
    let newPart := sdiff both s;
    let difference := sdiff t s;
    let nullNewPart := eq (measure newPart) zero;
    let nullDifference := eq (measure difference) zero;
    let nullReverse := eq (measure (sdiff s both)) zero;
    let differenceNull := MeasureTheory.ae_le_set.{u_1, u_1} α measures funLike outer μ;
    let agreement := aeEq both s;
    let inclusion := aeSubset t s; :
    Iff agreement inclusion :=
  have sameNull : Eq.{1} Prop nullNewPart nullDifference :=
    congrArg.{(u_1 + 1), 1} sets Prop newPart difference (fun r : sets => eq (measure r) zero)
      (Set.union_sdiff_left.{u_1} α s t);
  Iff.intro agreement inclusion
    (fun h : agreement =>
      Iff.mpr inclusion nullDifference (differenceNull t s)
        (Eq.mp.{0} nullNewPart nullDifference sameNull
          (And.left nullNewPart nullReverse
            (Iff.mp agreement (And nullNewPart nullReverse)
              (MeasureTheory.ae_eq_set.{u_1, u_1} α measures funLike outer μ both s) h))))
    (fun h : inclusion =>
      Filter.EventuallySubset.antisymm.{u_1} α both s ae
        (Iff.mpr (aeSubset both s) nullNewPart (differenceNull both s)
          (Eq.mpr.{0} nullNewPart nullDifference sameNull
            (Iff.mp inclusion nullDifference (differenceNull t s) h)))
        (Filter.EventuallySubset.of_subset.{u_1} α ae s both (Set.subset_union_left.{u_1} α s t)))
end_theorem

explicit_theorem
/-- A union agrees almost everywhere with its right set exactly
when the left set is almost everywhere included in the right set. -/
@[simp]
union_ae_eq_right_iff_ae_subset.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α; {s : sets} {t : sets}
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let ae := MeasureTheory.ae.{u_1, u_1} α measures funLike outer μ;
    let aeEq := Filter.EventuallyEqSet.{u_1} α ae;
    let aeSubset := Filter.EventuallySubset.{u_1} α ae;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let inclusion := aeSubset s t;
    let original := Iff (aeEq (union s t) t) inclusion;
    let reversed := Iff (aeEq (union t s) t) inclusion; :
    original :=
  Eq.mpr.{0} original reversed
    (congrArg.{(u_1 + 1), 1} sets Prop (union s t) (union t s)
      (fun r : sets => Iff (aeEq r t) inclusion) (Set.union_comm.{u_1} α s t))
    (MeasureTheory.union_ae_eq_left_iff_ae_subset.{u_1} α m μ t s)
end_theorem

theorem ae_eq_of_ae_subset_of_measure_ge (h₁ : s ≤ᵐ[μ] t) (h₂ : μ t ≤ μ s)
    (hsm : NullMeasurableSet s μ) (ht : μ t ≠ ∞) : s =ᵐ[μ] t := by
  refine eventuallySubset_antisymm_iff.mpr ⟨h₁, ae_le_set.mpr ?_⟩
  replace h₂ : μ t = μ s := h₂.antisymm (measure_mono_ae h₁)
  replace ht : μ s ≠ ∞ := h₂ ▸ ht
  rw [measure_sdiff' t hsm ht, measure_congr (union_ae_eq_left_iff_ae_subset.mpr h₁),
    h₂, ENNReal.monus_self]

explicit_theorem
/-- If `s ⊆ t`, `μ t ≤ μ s`, `μ t ≠ ∞`, and `s` is measurable, then `s =ᵐ[μ] t`. -/
ae_eq_of_subset_of_measure_ge.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    (h₁ : LE.le.{u_1} sets (Set.instLE.{u_1} α) s t)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (h₂ : LE.le.{0} ENNReal ENNReal.instLE (measure t) (measure s))
    (hsm : MeasureTheory.NullMeasurableSet.{u_1} α m s μ)
    (ht : Ne.{1} ENNReal (measure t) (Top.top.{0} ENNReal ENNReal.instTop))
    let ae :=
      MeasureTheory.ae.{u_1, u_1} α measures (MeasureTheory.Measure.instFunLike.{u_1} α m)
        (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ;
    let aeEq := Filter.EventuallyEqSet.{u_1} α ae; :
    aeEq s t :=
  MeasureTheory.ae_eq_of_ae_subset_of_measure_ge.{u_1} α m μ s t
    (LE.le.eventuallySubset.{u_1} α ae s t h₁) h₂ hsm ht
end_theorem

theorem measure_iUnion_congr_of_subset {ι : Sort*} [Countable ι] {s : ι → Set α} {t : ι → Set α}
    (hsub : ∀ i, s i ⊆ t i) (h_le : ∀ i, μ (t i) ≤ μ (s i)) : μ (⋃ i, s i) = μ (⋃ i, t i) := by
  refine le_antisymm (by gcongr; apply hsub) ?_
  by_cases! htop : ∃ i, μ (t i) = ∞
  · rcases htop with ⟨i, hi⟩
    calc
      μ (⋃ i, t i) ≤ ∞ := le_top
      _ ≤ μ (s i) := hi ▸ h_le i
      _ ≤ μ (⋃ i, s i) := measure_mono <| subset_iUnion _ _
  set M := toMeasurable μ
  have H : ∀ b, M (t b) ∩ M (⋃ b, s b) =ᵐ[μ] M (t b) := by
    refine fun b => ae_eq_of_subset_of_measure_ge inter_subset_left ?_ ?_ ?_
    · calc
        μ (M (t b)) = μ (t b) := measure_toMeasurable _
        _ ≤ μ (s b) := h_le b
        _ ≤ μ (M (t b) ∩ M (⋃ b, s b)) :=
          measure_mono <|
            subset_inter ((hsub b).trans <| subset_toMeasurable _ _)
              ((subset_iUnion _ _).trans <| subset_toMeasurable _ _)
    · measurability
    · rw [measure_toMeasurable]
      exact htop b
  calc
    μ (⋃ b, t b) ≤ μ (⋃ b, M (t b)) := measure_mono (iUnion_mono fun b => subset_toMeasurable _ _)
    _ = μ (⋃ b, M (t b) ∩ M (⋃ b, s b)) :=
      measure_congr <| .symm <| .countable_iUnion H
    _ ≤ μ (M (⋃ b, s b)) := measure_mono (iUnion_subset fun b => inter_subset_right)
    _ = μ (⋃ b, s b) := measure_toMeasurable _

explicit_theorem
/-- Simultaneously replacing each of two sets by a superset of equal
measure preserves the measure of their union. -/
measure_union_congr_of_subset.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m; {μ : measures}
    let sets := Set.{u_1} α; {s₁ : sets} {s₂ : sets} {t₁ : sets} {t₂ : sets}
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (hs : subset s₁ s₂)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    (hsμ : le (measure s₂) (measure s₁))
    (ht : subset t₁ t₂)
    (htμ : le (measure t₂) (measure t₁))
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let congr := congrArg.{(u_1 + 1), 1} sets ENNReal;
    let trans := Eq.trans.{1} ENNReal;
    let both₁ := union s₁ t₁; let both₂ := union s₂ t₂;
    let choose := cond.{(u_1 + 1)} sets;
    let family₁ := fun i : Bool => choose i s₁ t₁;
    let family₂ := fun i : Bool => choose i s₂ t₂;
    let indexed₁ := Set.iUnion.{u_1, 1} α Bool family₁;
    let indexed₂ := Set.iUnion.{u_1, 1} α Bool family₂; :
    Eq.{1} ENNReal (measure both₁) (measure both₂) :=
  trans (measure both₁) (measure indexed₁) (measure both₂)
    (congr both₁ indexed₁ measure (Set.union_eq_iUnion.{u_1} α s₁ t₁))
    (trans (measure indexed₁) (measure indexed₂) (measure both₂)
      (MeasureTheory.measure_iUnion_congr_of_subset.{u_1, 1} α m μ Bool Bool.countable
        family₁ family₂
        (Iff.mpr (∀ i : Bool, subset (family₁ i) (family₂ i)) (And (subset t₁ t₂) (subset s₁ s₂))
          (Bool.forall_bool (fun i : Bool => subset (family₁ i) (family₂ i)))
          (And.intro (subset t₁ t₂) (subset s₁ s₂) ht hs))
        (Iff.mpr (∀ i : Bool, le (measure (family₂ i)) (measure (family₁ i)))
          (And (le (measure t₂) (measure t₁)) (le (measure s₂) (measure s₁)))
          (Bool.forall_bool (fun i : Bool => le (measure (family₂ i)) (measure (family₁ i))))
          (And.intro (le (measure t₂) (measure t₁)) (le (measure s₂) (measure s₁)) htμ hsμ)))
      (congr indexed₂ both₂ measure
        (Eq.symm.{(u_1 + 1)} sets both₂ indexed₂ (Set.union_eq_iUnion.{u_1} α s₂ t₂))))
end_theorem

explicit_theorem
/-- Replacing a countable family's sets by their measurable hulls preserves the union's
measure. -/
@[simp]
measure_iUnion_toMeasurable.{u_1, u_4} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    {ι : Sort u_4}
    [_ as inst : Countable.{u_4} ι]
    let sets := Set.{u_1} α;
    (s : ι → sets)
    let iUnion := Set.iUnion.{u_1, u_4} α ι;
    let measurableHull := MeasureTheory.toMeasurable.{u_1} α m μ;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ; :
    Eq.{1} ENNReal (measure (iUnion (fun i : ι => measurableHull (s i))))
      (measure (iUnion (fun i : ι => s i))) :=
  Eq.symm.{1} ENNReal (measure (iUnion (fun i : ι => s i)))
    (measure (iUnion (fun i : ι => measurableHull (s i))))
    (MeasureTheory.measure_iUnion_congr_of_subset.{u_1, u_4} α m μ ι inst s
      (fun i : ι => measurableHull (s i))
      (fun _i : ι => MeasureTheory.subset_toMeasurable.{u_1} α m μ (s _i))
      (fun _i : ι =>
        Eq.le.{0} ENNReal (PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder)
          (measure (measurableHull (s _i))) (measure (s _i))
          (MeasureTheory.measure_toMeasurable.{u_1} α m μ (s _i))))
end_theorem

explicit_theorem
/-- Replacing the sets in a countably indexed union by their measurable hulls preserves measure. -/
measure_biUnion_toMeasurable.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures} {I : Set.{u_2} β}
    (hc : Set.Countable.{u_2} β I)
    let sets := Set.{u_1} α;
    (s : β → sets)
    let elements := Set.Elem.{u_2} β I;
    let mem := Membership.mem.{u_2, u_2} β (Set.{u_2} β) (Set.instMembership.{u_2} β) I;
    let val := Subtype.val.{(u_2 + 1)} β (fun b : β => mem b);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let measurableHull := MeasureTheory.toMeasurable.{u_1} α m μ;
    let indexedUnion := Set.iUnion.{u_1, (u_2 + 1)} α β;
    let union := indexedUnion (fun b : β => Set.iUnion.{u_1, 0} α (mem b) (fun _h : mem b => s b));
    let hullUnion := indexedUnion (fun b : β =>
      Set.iUnion.{u_1, 0} α (mem b) (fun _h : mem b => measurableHull (s b)));
    let subtypeUnion := Set.iUnion.{u_1, (u_2 + 1)} α elements;
    let restricted := fun b : elements => s (val b);
    let restrictedHull := fun b : elements => measurableHull (s (val b));
    let subUnion := subtypeUnion restricted;
    let subHullUnion := subtypeUnion restrictedHull;
    let trans := Eq.trans.{1} ENNReal; :
    Eq.{1} ENNReal (measure hullUnion) (measure union) :=
  trans (measure hullUnion) (measure subHullUnion) (measure union)
    (congrArg.{(u_1 + 1), 1} sets ENNReal hullUnion subHullUnion measure
      (Set.biUnion_eq_iUnion.{u_2, u_1} β α I
        (fun b : β => fun _h : mem b => measurableHull (s b))))
    (trans (measure subHullUnion) (measure subUnion) (measure union)
      (MeasureTheory.measure_iUnion_toMeasurable.{u_1, (u_2 + 1)} α m μ elements
        (Encodable.countable.{u_2} elements (Set.Countable.toEncodable.{u_2} β I hc)) restricted)
      (congrArg.{(u_1 + 1), 1} sets ENNReal subUnion union measure
        (Eq.symm.{(u_1 + 1)} sets union subUnion
          (Set.biUnion_eq_iUnion.{u_2, u_1} β α I (fun b : β => fun _h : mem b => s b)))))
end_theorem

explicit_theorem
/-- The left set in a union may be replaced by its measurable hull without changing the
measure. -/
@[simp]
measure_toMeasurable_union.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    let measurableHull := MeasureTheory.toMeasurable.{u_1} α m μ;
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ; :
    Eq.{1} ENNReal (measure (union (measurableHull s) t)) (measure (union s t)) :=
  Eq.symm.{1} ENNReal (measure (union s t)) (measure (union (measurableHull s) t))
    (MeasureTheory.measure_union_congr_of_subset.{u_1} α m μ s (measurableHull s) t t
      (MeasureTheory.subset_toMeasurable.{u_1} α m μ s)
      (Eq.le.{0} ENNReal preorder
        (measure (measurableHull s)) (measure s) (MeasureTheory.measure_toMeasurable.{u_1} α m μ s))
      (Set.Subset.rfl.{u_1} α t)
      (le_rfl.{0} ENNReal preorder (measure t)))
end_theorem

explicit_theorem
/-- The right set in a union may be replaced by its measurable hull without changing the
measure. -/
@[simp]
measure_union_toMeasurable.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    let measurableHull := MeasureTheory.toMeasurable.{u_1} α m μ;
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ; :
    Eq.{1} ENNReal (measure (union s (measurableHull t))) (measure (union s t)) :=
  Eq.symm.{1} ENNReal (measure (union s t)) (measure (union s (measurableHull t)))
    (MeasureTheory.measure_union_congr_of_subset.{u_1} α m μ s s t (measurableHull t)
      (Set.Subset.rfl.{u_1} α s)
      (le_rfl.{0} ENNReal preorder (measure s))
      (MeasureTheory.subset_toMeasurable.{u_1} α m μ t)
      (Eq.le.{0} ENNReal preorder
        (measure (measurableHull t)) (measure t)
        (MeasureTheory.measure_toMeasurable.{u_1} α m μ t)))
end_theorem

theorem sum_measure_le_measure_univ {s : Finset ι} {t : ι → Set α}
    (h : ∀ i ∈ s, NullMeasurableSet (t i) μ) (H : Set.Pairwise s (AEDisjoint μ on t)) :
    (∑ i ∈ s, μ (t i)) ≤ μ (univ : Set α) := by
  rw [← measure_biUnion_finset₀ H h]
  exact measure_mono (subset_univ _)

theorem tsum_measure_le_measure_univ {s : ι → Set α} (hs : ∀ i, NullMeasurableSet (s i) μ)
    (H : Pairwise (AEDisjoint μ on s)) : ∑' i, μ (s i) ≤ μ (univ : Set α) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s =>
    sum_measure_le_measure_univ (fun i _hi => hs i) fun i _hi j _hj hij => H hij

/-- Pigeonhole principle for measure spaces: if `∑' i, μ (s i) > μ univ`, then
one of the intersections `s i ∩ s j` is not empty. -/
theorem exists_nonempty_inter_of_measure_univ_lt_tsum_measure
    (μ : Measure α) {s : ι → Set α} (hs : ∀ i, NullMeasurableSet (s i) μ)
    (H : μ (univ : Set α) < ∑' i, μ (s i)) : ∃ i j, i ≠ j ∧ (s i ∩ s j).Nonempty := by
  contrapose! H
  apply tsum_measure_le_measure_univ hs
  intro i j hij
  exact (disjoint_iff_inter_eq_empty.mpr (H i j hij)).aedisjoint

/-- Pigeonhole principle for measure spaces: if `s` is a `Finset` and
`∑ i ∈ s, μ (t i) > μ univ`, then one of the intersections `t i ∩ t j` is not empty. -/
theorem exists_nonempty_inter_of_measure_univ_lt_sum_measure (μ : Measure α)
    {s : Finset ι} {t : ι → Set α} (h : ∀ i ∈ s, NullMeasurableSet (t i) μ)
    (H : μ (univ : Set α) < ∑ i ∈ s, μ (t i)) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ _h : i ≠ j, (t i ∩ t j).Nonempty := by
  contrapose! H
  apply sum_measure_le_measure_univ h
  intro i hi j hj hij
  exact (disjoint_iff_inter_eq_empty.mpr (H i hi j hj hij)).aedisjoint

/-- If two sets `s` and `t` are included in a set `u`, and `μ s + μ t > μ u`,
then `s` intersects `t`. Version assuming that `t` is measurable. -/
theorem nonempty_inter_of_measure_lt_add (μ : Measure α)
    (ht : MeasurableSet t) (h's : s ⊆ u) (h't : t ⊆ u) (h : μ u < μ s + μ t) :
    (s ∩ t).Nonempty := by
  rw [← Set.not_disjoint_iff_nonempty_inter]
  contrapose! h
  calc
    μ s + μ t = μ (s ∪ t) := (measure_union h ht).symm
    _ ≤ μ u := measure_mono (union_subset h's h't)

/-- If two sets `s` and `t` are included in a set `u`, and `μ s + μ t > μ u`,
then `s` intersects `t`. Version assuming that `s` is measurable. -/
theorem nonempty_inter_of_measure_lt_add' (μ : Measure α)
    (hs : MeasurableSet s) (h's : s ⊆ u) (h't : t ⊆ u) (h : μ u < μ s + μ t) :
    (s ∩ t).Nonempty := by
  rw [add_comm] at h
  rw [inter_comm]
  exact nonempty_inter_of_measure_lt_add μ hs h't h's h

/-- If `u` is a superset of `t` with the same (finite) measure (both sets possibly non-measurable),
then for any measurable set `s` one also has `μ (t ∩ s) = μ (u ∩ s)`. -/
theorem Measure.measure_inter_eq_of_measure_eq (hs : MeasurableSet s) (h : μ t = μ u)
    (htu : t ⊆ u) (ht_ne_top : μ t ≠ ∞) : μ (t ∩ s) = μ (u ∩ s) := by
  rw [h] at ht_ne_top
  refine le_antisymm (by gcongr) ?_
  have A : μ (u ∩ s) + μ (u \ s) ≤ μ (t ∩ s) + μ (u \ s) :=
    calc
      μ (u ∩ s) + μ (u \ s) = μ u := measure_inter_add_sdiff _ hs
      _ = μ t := h.symm
      _ = μ (t ∩ s) + μ (t \ s) := (measure_inter_add_sdiff _ hs).symm
      _ ≤ μ (t ∩ s) + μ (u \ s) := by gcongr
  have B : μ (u \ s) ≠ ∞ := (lt_of_le_of_lt (measure_mono sdiff_subset) ht_ne_top.lt_top).ne
  exact ENNReal.le_of_add_le_add_right B A

lemma Measure.measure_inter_eq_of_ae (h : ∀ᵐ a ∂μ, a ∈ t) :
    μ (t ∩ s) = μ s := by
  refine le_antisymm (measure_mono inter_subset_right) ?_
  apply EventuallySubset.measure_le
  filter_upwards [h] with x hx h'x using ⟨hx, h'x⟩

explicit_theorem
/-- The measurable superset `toMeasurable μ t` of `t` (which has the same measure as `t`)
satisfies, for any measurable set `s`, the equality `μ (toMeasurable μ t ∩ s) = μ (u ∩ s)`.
Here, we require that the measure of `t` is finite. The conclusion holds without this assumption
when the measure is s-finite (for example when it is σ-finite),
see `measure_toMeasurable_inter_of_sFinite`. -/
Measure.measure_toMeasurable_inter.{u_1} {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets}
    {t : sets}
    (hs : MeasurableSet.{u_1} α m s)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    (ht : Ne.{1} ENNReal (measure t) (Top.top.{0} ENNReal ENNReal.instTop))
    let symm := Eq.symm.{1} ENNReal;
    let measurableHull := MeasureTheory.toMeasurable.{u_1} α m μ;
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α); :
    Eq.{1} ENNReal (measure (inter (measurableHull t) s)) (measure (inter t s)) :=
  symm (measure (inter t s)) (measure (inter (measurableHull t) s))
    (MeasureTheory.Measure.measure_inter_eq_of_measure_eq.{u_1} α m μ s t (measurableHull t) hs
      (symm (measure (measurableHull t)) (measure t)
        (MeasureTheory.measure_toMeasurable.{u_1} α m μ t))
      (MeasureTheory.subset_toMeasurable.{u_1} α m μ t) ht)
end_theorem

explicit_theorem
/-- The measure of a set chosen by membership agrees with the corresponding indicator. -/
measure_if.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets} {x : β} {t : Set.{u_2} β}
    let member := Membership.mem.{u_2, u_2} β (Set.{u_2} β) (Set.instMembership.{u_2} β) t x;
    [_ as decision : Decidable member]
    let empty := EmptyCollection.emptyCollection.{u_1} sets (Set.instEmptyCollection.{u_1} α);
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let chosen := ite.{(u_1 + 1)} sets member decision s empty;
    let mass := fun _x : β => measure s;
    let indicatorMass := Set.indicator.{u_2, 0} β ENNReal ENNReal.instZero t mass x;
    let eq := Eq.{1} ENNReal;
    let trans := Eq.trans.{1} ENNReal;
    let symm := Eq.symm.{1} ENNReal;
    let zero := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero); :
    eq (measure chosen) indicatorMass :=
  dite.{0} (eq (measure chosen) indicatorMass) member decision
    (fun h : member =>
      trans (measure chosen) (measure s) indicatorMass
        (congrArg.{(u_1 + 1), 1} sets ENNReal chosen s measure
          (ite_eq_left.{(u_1 + 1)} member decision h sets s empty))
        (symm indicatorMass (measure s)
          (Set.indicator_of_mem.{u_2, 0} β ENNReal ENNReal.instZero t x h mass)))
    (fun h : Not member =>
      trans (measure chosen) (measure empty) indicatorMass
        (congrArg.{(u_1 + 1), 1} sets ENNReal chosen empty measure
          (ite_eq_right.{(u_1 + 1)} member decision h sets s empty))
        (trans (measure empty) zero indicatorMass
          (MeasureTheory.measure_empty.{u_1, u_1} α measures funLike
            (MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m) μ)
          (symm indicatorMass zero
            (Set.indicator_of_notMem.{u_2, 0} β ENNReal ENNReal.instZero t x h mass))))
end_theorem

/-- On a countable space, two measures are equal if they agree on every indistinguishability
class. -/
lemma ext_of_indistinguishabilityClasses [Countable α] {ν : Measure α}
    (h : ∀ x, μ ((inferInstance : SigmaAlgebra α).indistinguishabilityClass x) =
      ν ((inferInstance : SigmaAlgebra α).indistinguishabilityClass x)) : μ = ν := by
  let m := (inferInstance : SigmaAlgebra α)
  ext s hs
  have h1 : s = ⋃ x ∈ s, m.indistinguishabilityClass x := by
    ext y
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hy⟩ ↦ ?_⟩
    · exact ⟨y, hy, m.self_mem_indistinguishabilityClass y⟩
    · exact m.mem_of_mem_indistinguishabilityClass hy hs hx
  rw [← sUnion_image] at h1
  rw [h1]
  have h_count : (m.indistinguishabilityClass '' s).Countable := s.to_countable.image _
  have h_disj : (m.indistinguishabilityClass '' s).Pairwise Disjoint := by
    intro t ht t' ht' h_eq
    obtain ⟨y, hys, hy⟩ := ht
    obtain ⟨y', hy's, hy'⟩ := ht'
    rw [← hy, ← hy'] at h_eq ⊢
    refine m.disjoint_indistinguishabilityClass_of_notMem fun hyy' ↦ h_eq ?_
    exact m.indistinguishabilityClass_eq_of_mem hyy'
  have h_meas (t) (ht : t ∈ m.indistinguishabilityClass '' s) : MeasurableSet t := by
    obtain ⟨x, hxs, hx⟩ := ht
    rw [← hx]
    exact SigmaAlgebra.indistinguishabilityClass_mem_of_countable x
  rw [measure_sUnion h_count h_disj h_meas, measure_sUnion h_count h_disj h_meas]
  congr with s'
  have hs' := s'.2
  obtain ⟨x, hxs, hx⟩ := hs'
  rw [← hx]
  exact h x

end MeasureTheory
