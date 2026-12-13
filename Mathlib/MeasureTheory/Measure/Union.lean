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

namespace MeasureTheory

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

explicit_theorem
measure_sdiff_eq_top.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    {μ : MeasureTheory.Measure.{u_1} α m}
    let sets := Set.{u_1} α;
    {s : sets} {t : sets}
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} (MeasureTheory.Measure.{u_1} α m)
      sets (fun _s : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let top := Top.top.{0} ENNReal ENNReal.instTop;
    let eq := Eq.{1} ENNReal;
    (hs : eq (measure s) top) (ht : Ne.{1} ENNReal (measure t) top)
    let diff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α) s t;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α) diff t;
    let infinite := eq (measure diff) top; :
    infinite :=
  Classical.byContradiction infinite (fun hd : Not infinite =>
    (MeasureTheory.measure_union_ne_top.{u_1} α m μ diff t hd ht)
      (MeasureTheory.measure_mono_top.{u_1} α m μ s union
        (Set.subset_sdiff_union.{u_1} α s t) hs))
end_theorem

@[deprecated (since := "2026-06-03")] alias measure_diff_eq_top := measure_sdiff_eq_top

explicit_theorem
measure_union_add_inter.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    {μ : MeasureTheory.Measure.{u_1} α m}
    let sets := Set.{u_1} α;
    {t : sets} (s : sets) (ht : MeasurableSet.{u_1} α m t)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} (MeasureTheory.Measure.{u_1} α m)
      sets (fun _s : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α) s t;
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α) s t;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal
      (instHAdd.{0} ENNReal ENNReal.instAdd); :
    Eq.{1} ENNReal (plus (measure union) (measure inter)) (plus (measure s) (measure t)) :=
  MeasureTheory.measure_union_add_inter₀.{u_1} α m μ t s
    (MeasurableSet.nullMeasurableSet.{u_1} α m μ t ht)
end_theorem

explicit_theorem
measure_union_add_inter'.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    {μ : MeasureTheory.Measure.{u_1} α m}
    let sets := Set.{u_1} α;
    {s : sets} (hs : MeasurableSet.{u_1} α m s) (t : sets)
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} (MeasureTheory.Measure.{u_1} α m)
      sets (fun _s : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m) μ;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α) s t;
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α) s t;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal
      (instHAdd.{0} ENNReal ENNReal.instAdd); :
    Eq.{1} ENNReal (plus (measure union) (measure inter)) (plus (measure s) (measure t)) :=
  MeasureTheory.measure_union_add_inter₀'.{u_1} α m μ s
    (MeasurableSet.nullMeasurableSet.{u_1} α m μ s hs) t
end_theorem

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

explicit_theorem
measure_symmDiff_le.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    (s : sets) (t : sets) (u : sets)
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets
      (Set.instCompleteAtomicBooleanAlgebra.{u_1} α);
    let setMax :=
      SemilatticeSup.toMax.{u_1} sets
        (Lattice.toSemilatticeSup.{u_1} sets
          (ConditionallyCompleteLattice.toLattice.{u_1} sets
            (CompleteLattice.toConditionallyCompleteLattice.{u_1} sets
              (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean))));
    let symmetricDiff := symmDiff.{u_1} sets setMax (Set.instSDiff.{u_1} α);
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let st := symmetricDiff s t;
    let tu := symmetricDiff t u;
    let su := symmetricDiff s u;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α) st tu;
    let sum := plus (measure st) (measure tu);
    let coheyting := CoheytingAlgebra.toGeneralizedCoheytingAlgebra.{u_1} sets
      (Order.Coframe.toCoheytingAlgebra.{u_1} sets (CompleteDistribLattice.toCoframe.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteDistribLattice.{u_1} sets boolean))); :
    LE.le.{0} ENNReal ENNReal.instLE (measure su) sum :=
  le_trans.{0} ENNReal (PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder)
    (measure su) (measure union) sum
    (MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ su union
      (symmDiff_triangle.{u_1} sets coheyting s t u))
    (MeasureTheory.measure_union_le.{u_1, u_1} α measures funLike outer μ st tu)
end_theorem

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

explicit_theorem
measure_sUnion₀.{u_1}
    {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    let collections := Set.{u_1} sets;
    {S : collections} (hs : Set.Countable.{u_1} sets S)
    let disjoint := MeasureTheory.AEDisjoint.{u_1} α m μ;
    (hd : Set.Pairwise.{u_1} sets S disjoint)
    let mem := Membership.mem.{u_1, u_1} sets collections (Set.instMembership.{u_1} sets) S;
    (h : ∀ s : sets, mem s → MeasureTheory.NullMeasurableSet.{u_1} α m s μ)
    let elements := Set.Elem.{u_1} sets S;
    let val := Subtype.val.{(u_1 + 1)} sets (fun s : sets => mem s);
    let union := Set.sUnion.{u_1} α S;
    let indexed := Set.iUnion.{u_1, (u_1 + 1)} α sets
      (fun s : sets => Set.iUnion.{u_1, 0} α (mem s) (fun _h : mem s => s));
    let total := tsum.{0, u_1} ENNReal elements ENNReal.instAddCommMonoid
      ENNReal.instTopologicalSpace (fun s : elements => measure (val s))
      (SummationFilter.unconditional.{u_1} elements); :
    Eq.{1} ENNReal (measure union) total :=
  Eq.trans.{1} ENNReal (measure union) (measure indexed) total
    (congrArg.{(u_1 + 1), 1} sets ENNReal union indexed measure
      (Set.sUnion_eq_biUnion.{u_1} α S))
    (MeasureTheory.measure_biUnion₀.{u_1, u_1} α sets m μ S (id.{(u_1 + 1)} sets) hs hd h)
end_theorem

explicit_theorem
measure_sUnion.{u_1}
    {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    let collections := Set.{u_1} sets;
    {S : collections} (hs : Set.Countable.{u_1} sets S)
    let atomicBoolean := Set.instCompleteAtomicBooleanAlgebra.{u_1} α;
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets atomicBoolean;
    let order := ChainCompletePartialOrder.toPartialOrder.{u_1} sets
      (ChainCompletePartialOrder.instOfCompleteLattice.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean));
    let bottom := HeytingAlgebra.toOrderBot.{u_1} sets
      (Order.Frame.toHeytingAlgebra.{u_1} sets
        (CompleteDistribLattice.toFrame.{u_1} sets
          (CompleteBooleanAlgebra.toCompleteDistribLattice.{u_1} sets boolean)));
    let disjoint := Disjoint.{u_1} sets order bottom;
    (hd : Set.Pairwise.{u_1} sets S disjoint)
    let mem := Membership.mem.{u_1, u_1} sets collections (Set.instMembership.{u_1} sets) S;
    (h : ∀ s : sets, mem s → MeasurableSet.{u_1} α m s)
    let elements := Set.Elem.{u_1} sets S;
    let val := Subtype.val.{(u_1 + 1)} sets (fun s : sets => mem s);
    let union := Set.sUnion.{u_1} α S;
    let indexed := Set.iUnion.{u_1, (u_1 + 1)} α sets
      (fun s : sets => Set.iUnion.{u_1, 0} α (mem s) (fun _h : mem s => s));
    let total := tsum.{0, u_1} ENNReal elements ENNReal.instAddCommMonoid
      ENNReal.instTopologicalSpace (fun s : elements => measure (val s))
      (SummationFilter.unconditional.{u_1} elements); :
    Eq.{1} ENNReal (measure union) total :=
  Eq.trans.{1} ENNReal (measure union) (measure indexed) total
    (congrArg.{(u_1 + 1), 1} sets ENNReal union indexed measure
      (Set.sUnion_eq_biUnion.{u_1} α S))
    (MeasureTheory.measure_biUnion.{u_1, u_1} α sets m μ S (id.{(u_1 + 1)} sets) hs hd h)
end_theorem

explicit_theorem
measure_biUnion_finset₀.{u_1, u_3}
    {α : Type u_1} {ι : Type u_3} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures} {s : Finset.{u_3} ι}
    let sets := Set.{u_1} α;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    {f : ι → sets}
    let toSet := SetLike.coe.{u_3, u_3} (Finset.{u_3} ι) ι (Finset.instSetLike.{u_3} ι);
    let pair := Function.onFun.{(u_3 + 1), (u_1 + 1), 1} ι sets Prop
      (MeasureTheory.AEDisjoint.{u_1} α m μ) f;
    (hd : Set.Pairwise.{u_3} ι (toSet s) pair)
    let mem := Membership.mem.{u_3, u_3} ι (Finset.{u_3} ι)
      (SetLike.instMembership.{u_3, u_3} (Finset.{u_3} ι) ι (Finset.instSetLike.{u_3} ι)) s;
    (hm : ∀ b : ι, mem b → MeasureTheory.NullMeasurableSet.{u_1} α m (f b) μ)
    let union := Set.iUnion.{u_1, (u_3 + 1)} α ι
      (fun b : ι => Set.iUnion.{u_1, 0} α (mem b) (fun _h : mem b => f b));
    let measureF := fun b : ι => measure (f b);
    let total := Finset.sum.{u_3, 0} ι ENNReal ENNReal.instAddCommMonoid s measureF;
    let members := Subtype.{(u_3 + 1)} ι (fun b : ι => mem b);
    let val := Subtype.val.{(u_3 + 1)} ι (fun b : ι => mem b);
    let summand := fun b : members => measureF (val b);
    let filter := SummationFilter.unconditional.{u_3} members;
    let series := tsum.{0, u_3} ENNReal members ENNReal.instAddCommMonoid
      ENNReal.instTopologicalSpace summand filter;
    let finite := Finset.Subtype.fintype.{u_3} ι s;
    let memberFinsets := Finset.{u_3} members;
    let sum := fun t : memberFinsets =>
      Finset.sum.{u_3, 0} members ENNReal ENNReal.instAddCommMonoid t summand;
    let univ := Finset.univ.{u_3} members finite;
    let attach := Finset.attach.{u_3} ι s;
    let trans := Eq.trans.{1} ENNReal; :
    Eq.{1} ENNReal (measure union) total :=
  trans (measure union) series total
    (MeasureTheory.measure_biUnion₀.{u_1, u_3} α ι m μ (toSet s) f
      (Finset.countable_toSet.{u_3} ι s) hd hm)
    (trans series (sum univ) total
      (tsum_fintype.{0, u_3} ENNReal members ENNReal.instAddCommMonoid
        ENNReal.instTopologicalSpace filter (SummationFilter.instLeAtTopUnconditional.{u_3} members)
        finite summand)
      (trans (sum univ) (sum attach) total
        (congrArg.{(u_3 + 1), 1} memberFinsets ENNReal univ attach sum
          (Eq.symm.{(u_3 + 1)} memberFinsets attach univ (Finset.attach_eq_univ.{u_3} ι s)))
        (Finset.sum_attach.{u_3, 0} ι ENNReal ENNReal.instAddCommMonoid s measureF)))
end_theorem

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

explicit_theorem
/-- The measure of an a.e. disjoint union (even uncountable) of null-measurable sets is at least
the sum of the measures of the sets. -/
tsum_meas_le_meas_iUnion_of_disjoint₀.{u_1, u_3}
    {α : Type u_1} {ι : Type u_3} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    (μ : measures)
    let sets := Set.{u_1} α;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    {As : ι → sets}
    (As_mble : ∀ i : ι, MeasureTheory.NullMeasurableSet.{u_1} α m (As i) μ)
    let pair := Function.onFun.{(u_3 + 1), (u_1 + 1), 1} ι sets Prop
      (MeasureTheory.AEDisjoint.{u_1} α m μ) As;
    (As_disj : Pairwise.{u_3} ι pair)
    let measureF := fun i : ι => measure (As i);
    let series := tsum.{0, u_3} ENNReal ι ENNReal.instAddCommMonoid ENNReal.instTopologicalSpace
      measureF (SummationFilter.unconditional.{u_3} ι);
    let union := Set.iUnion.{u_1, (u_3 + 1)} α ι (fun i : ι => As i);
    let value := measure union;
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let bounded := fun x : ENNReal => le x value;
    let finiteSets := Finset.{u_3} ι;
    let sum := fun s : finiteSets =>
      Finset.sum.{u_3, 0} ι ENNReal ENNReal.instAddCommMonoid s measureF;
    let lattice := CompletelyDistribLattice.toCompleteLattice.{0} ENNReal
      (CompleteLinearOrder.toCompletelyDistribLattice.{0} ENNReal ENNReal.instCompleteLinearOrder);
    let supSet := CompleteSemilatticeSup.toSupSet.{0} ENNReal
      (CompleteLattice.toCompleteSemilatticeSup.{0} ENNReal lattice);
    let supremum := iSup.{0, (u_3 + 1)} ENNReal finiteSets supSet sum;
    let mem := Membership.mem.{u_3, u_3} ι finiteSets
      (SetLike.instMembership.{u_3, u_3} finiteSets ι (Finset.instSetLike.{u_3} ι));
    let restricted := fun s : finiteSets => fun i : ι =>
      Set.iUnion.{u_1, 0} α (mem s i) (fun _h : mem s i => As i);
    let finiteUnion := fun s : finiteSets => Set.iUnion.{u_1, (u_3 + 1)} α ι (restricted s);
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m; :
    le series value :=
  Eq.mpr.{0} (bounded series) (bounded supremum)
    (congrArg.{1, 1} ENNReal Prop series supremum bounded
      (ENNReal.tsum_eq_iSup_sum.{u_3} ι measureF))
    (iSup_le.{0, (u_3 + 1)} ENNReal finiteSets lattice sum value
      (fun s : finiteSets =>
        Eq.mp.{0} (bounded (measure (finiteUnion s))) (bounded (sum s))
          (congrArg.{1, 1} ENNReal Prop (measure (finiteUnion s)) (sum s) bounded
            (MeasureTheory.measure_biUnion_finset₀.{u_1, u_3} α ι m μ s As
              (fun i : ι => fun _hi : mem s i => fun j : ι => fun _hj : mem s j =>
                fun h : Ne.{(u_3 + 1)} ι i j => As_disj i j h)
              (fun i : ι => fun _hi : mem s i => As_mble i)))
          (MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ (finiteUnion s) union
            (Set.iUnion_subset.{u_1, (u_3 + 1)} α ι (restricted s) union
              (fun i : ι =>
                Set.iUnion_subset.{u_1, 0} α (mem s i) (fun _h : mem s i => As i) union
                  (fun _h : mem s i => Set.subset_iUnion.{u_1, (u_3 + 1)} α ι As i))))))
end_theorem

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

explicit_theorem
/-- If `s` is a countable set, then the measure of its preimage can be found as the sum of measures
of the fibers `f ⁻¹' {y}`. -/
tsum_measure_preimage_singleton.{u_1, u_2}
    {α : Type u_1} {β : Type u_2} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    let indexSets := Set.{u_2} β;
    {s : indexSets} (hs : Set.Countable.{u_2} β s) {f : α → β}
    let singleton := Singleton.singleton.{u_2, u_2} β indexSets (Set.instSingletonSet.{u_2} β);
    let preimage := Set.preimage.{u_1, u_2} α β f;
    let fibers := fun x : β => preimage (singleton x);
    let mem := Membership.mem.{u_2, u_2} β indexSets (Set.instMembership.{u_2} β) s;
    (hf : ∀ y : β, mem y → MeasurableSet.{u_1} α m (preimage (singleton y)))
    let union := Set.iUnion.{u_1, (u_2 + 1)} α β
      (fun y : β => Set.iUnion.{u_1, 0} α (mem y) (fun _h : mem y => fibers y));
    let elements := Set.Elem.{u_2} β s;
    let val := Subtype.val.{(u_2 + 1)} β (fun y : β => mem y);
    let total := tsum.{0, u_2} ENNReal elements ENNReal.instAddCommMonoid
      ENNReal.instTopologicalSpace (fun y : elements => measure (preimage (singleton (val y))))
      (SummationFilter.unconditional.{u_2} elements); :
    Eq.{1} ENNReal total (measure (preimage s)) :=
  Eq.trans.{1} ENNReal total (measure union) (measure (preimage s))
    (Eq.symm.{1} ENNReal (measure union) total
      (MeasureTheory.measure_biUnion.{u_1, u_2} α β m μ s fibers hs
        (Set.pairwiseDisjoint_fiber.{u_2, u_1} β α f s) hf))
    (congrArg.{(u_1 + 1), 1} sets ENNReal union (preimage s) measure
      (Set.biUnion_preimage_singleton.{u_1, u_2} α β f s))
end_theorem

explicit_theorem
measure_preimage_eq_zero_iff_of_countable.{u_1, u_2}
    {α : Type u_1} {β : Type u_2} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    let indexSets := Set.{u_2} β;
    {s : indexSets} {f : α → β} (hs : Set.Countable.{u_2} β s)
    let singleton := Singleton.singleton.{u_2, u_2} β indexSets (Set.instSingletonSet.{u_2} β);
    let preimage := Set.preimage.{u_1, u_2} α β f;
    let fibers := fun x : β => preimage (singleton x);
    let mem := Membership.mem.{u_2, u_2} β indexSets (Set.instMembership.{u_2} β) s;
    let union := Set.iUnion.{u_1, (u_2 + 1)} α β
      (fun y : β => Set.iUnion.{u_1, 0} α (mem y) (fun _h : mem y => fibers y));
    let zero := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero);
    let eq := Eq.{1} ENNReal;
    let isNull := fun t : sets => eq (measure t) zero;
    let fiberwise := ∀ x : β, mem x → eq (measure (preimage (singleton x))) zero;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m; :
    Iff (eq (measure (preimage s)) zero) fiberwise :=
  Iff.trans (isNull (preimage s)) (isNull union) fiberwise
    (Iff.symm (isNull union) (isNull (preimage s))
      (Iff.of_eq (isNull union) (isNull (preimage s))
        (congrArg.{(u_1 + 1), 1} sets Prop union (preimage s) isNull
          (Set.biUnion_preimage_singleton.{u_1, u_2} α β f s))))
    (MeasureTheory.measure_biUnion_null_iff.{u_1, u_2, u_1} α β measures funLike outer μ s hs
      fibers)
end_theorem

explicit_theorem
/-- If `s` is a `Finset`, then the measure of its preimage can be found as the sum of measures
of the fibers `f ⁻¹' {y}`. -/
sum_measure_preimage_singleton.{u_1, u_2}
    {α : Type u_1} {β : Type u_2} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    let finiteSets := Finset.{u_2} β;
    (s : finiteSets) {f : α → β}
    let indexSets := Set.{u_2} β;
    let singleton := Singleton.singleton.{u_2, u_2} β indexSets (Set.instSingletonSet.{u_2} β);
    let preimage := Set.preimage.{u_1, u_2} α β f;
    let fibers := fun x : β => preimage (singleton x);
    let setLike := Finset.instSetLike.{u_2} β;
    let support := SetLike.coe.{u_2, u_2} finiteSets β setLike s;
    let mem := Membership.mem.{u_2, u_2} β finiteSets
      (SetLike.instMembership.{u_2, u_2} finiteSets β setLike) s;
    (hf : ∀ y : β, mem y → MeasurableSet.{u_1} α m (preimage (singleton y)))
    let union := Set.iUnion.{u_1, (u_2 + 1)} α β
      (fun y : β => Set.iUnion.{u_1, 0} α (mem y) (fun _h : mem y => fibers y));
    let total := Finset.sum.{u_2, 0} β ENNReal ENNReal.instAddCommMonoid s
      (fun y : β => measure (preimage (singleton y))); :
    Eq.{1} ENNReal total (measure (preimage support)) :=
  Eq.trans.{1} ENNReal total (measure union) (measure (preimage support))
    (Eq.symm.{1} ENNReal (measure union) total
      (MeasureTheory.measure_biUnion_finset.{u_1, u_2} α β m μ s fibers
        (Set.pairwiseDisjoint_fiber.{u_2, u_1} β α f support) hf))
    (congrArg.{(u_1 + 1), 1} sets ENNReal union (preimage support) measure
      (Finset.set_biUnion_preimage_singleton.{u_1, u_2} α β f s))
end_theorem

explicit_theorem
@[simp]
sum_measure_singleton.{u_1}
    {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun _s : sets => ENNReal) funLike μ;
    let finiteSets := Finset.{u_1} α;
    {s : finiteSets} [_ as singletons : MeasurableSingletonClass.{u_1} α m]
    let setLike := Finset.instSetLike.{u_1} α;
    let mem := Membership.mem.{u_1, u_1} α finiteSets
      (SetLike.instMembership.{u_1, u_1} finiteSets α setLike) s;
    let singleton := Singleton.singleton.{u_1, u_1} α sets (Set.instSingletonSet.{u_1} α); :
    Eq.{1} ENNReal
      (Finset.sum.{u_1, 0} α ENNReal ENNReal.instAddCommMonoid s
        (fun x : α => measure (singleton x)))
      (measure (SetLike.coe.{u_1, u_1} finiteSets α setLike s)) :=
  MeasureTheory.sum_measure_preimage_singleton.{u_1, u_1} α α m μ s (id.{(u_1 + 1)} α)
    (fun x : α => fun _h : mem x => MeasurableSet.singleton.{u_1} α m singletons x)
end_theorem

end MeasureTheory
