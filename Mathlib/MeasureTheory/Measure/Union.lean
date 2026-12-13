/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Measures of unions and intersections

Finite additivity, countable unions of almost everywhere disjoint sets and sums of measures
of fibers. The results apply to sets in a fixed measurable space.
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

end MeasureTheory
