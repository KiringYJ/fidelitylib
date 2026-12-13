/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.MeasureTheory.Measure.Union
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Measure of a set difference

This file relates the measure of a difference to extended nonnegative subtraction. It also
gives criteria for almost everywhere equality and bounds using symmetric differences.
-/

public section

namespace MeasureTheory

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

explicit_theorem
ae_eq_of_ae_subset_of_measure_ge.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets} {t : sets}
    let like := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let ae := MeasureTheory.ae.{u_1, u_1} α measures like outer μ;
    let aeSubset := Filter.EventuallySubset.{u_1} α ae;
    let aeEq := Filter.EventuallyEqSet.{u_1} α ae;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun x : sets => ENNReal)
      like μ;
    let top := Top.top.{0} ENNReal ENNReal.instTop;
    (h₁ : aeSubset s t)
    (h₂ : LE.le.{0} ENNReal ENNReal.instLE (measure t) (measure s))
    (hsm : MeasureTheory.NullMeasurableSet.{u_1} α m s μ) (ht : Ne.{1} ENNReal (measure t) top)
    let eq := LE.le.antisymm.{0} ENNReal ENNReal.instPartialOrder (measure t) (measure s) h₂
      (MeasureTheory.measure_mono_ae.{u_1, u_1} α measures like outer μ s t h₁);
    let finite := Eq.subst.{1} ENNReal (fun x : ENNReal => Ne.{1} ENNReal x top)
      (measure t) (measure s) eq ht;
    let diff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α) t s;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α) t s;
    let zero := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero);
    let trans := Eq.trans.{1} ENNReal;
    let unionEq := trans (measure union) (measure t) (measure s)
      (MeasureTheory.measure_congr.{u_1, u_1} α measures like outer μ union t
        (Iff.mpr (aeEq union t) (aeSubset s t)
          (MeasureTheory.union_ae_eq_left_iff_ae_subset.{u_1} α m μ t s) h₁)) eq;
    let subtract := fun x : ENNReal => ENNReal.monus x (measure s);
    let null := trans (measure diff) (subtract (measure union)) zero
      (MeasureTheory.measure_sdiff'.{u_1} α m μ s t hsm finite)
      (trans (subtract (measure union)) (subtract (measure s)) zero
        (congrArg.{1, 1} ENNReal ENNReal (measure union) (measure s) subtract unionEq)
        (ENNReal.monus_self (measure s))); :
    aeEq s t :=
  Iff.mpr (aeEq s t) (And (aeSubset s t) (aeSubset t s))
    (Filter.eventuallySubset_antisymm_iff.{u_1} α s t ae)
    (And.intro (aeSubset s t) (aeSubset t s) h₁
      (Iff.mpr (aeSubset t s) (Eq.{1} ENNReal (measure diff) zero)
        (MeasureTheory.ae_le_set.{u_1, u_1} α measures like outer μ t s) null))
end_theorem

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

end MeasureTheory
