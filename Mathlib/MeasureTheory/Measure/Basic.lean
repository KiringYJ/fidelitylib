/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.MeasureTheory.Measure.Difference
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

namespace MeasureTheory

explicit_theorem
/-- Enlarging each set in a countable family without increasing its measure preserves the
measure of the union. -/
measure_iUnion_congr_of_subset.{u_1, u_4}
    {α : Type u_1}
    {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    {ι : Sort u_4}
    [_ as inst : Countable.{u_4} ι]
    let sets := Set.{u_1} α;
    {s : ι → sets}
    {t : ι → sets}
    (hsub : ∀ i : ι, LE.le.{u_1} sets (Set.instLE.{u_1} α) (s i) (t i))
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure :=
      DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _x : sets => ENNReal)
        funLike μ;
    (h_le : ∀ i : ι, le (measure (t i)) (measure (s i)))
    let eq := Eq.{1} ENNReal;
    let iUnion := Set.iUnion.{u_1, u_4} α ι;
    let top := Top.top.{0} ENNReal ENNReal.instTop;
    let M := MeasureTheory.toMeasurable.{u_1} α m μ;
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let ae := MeasureTheory.ae.{u_1, u_1} α measures funLike outer μ;
    let atomicBoolean := Set.instCompleteAtomicBooleanAlgebra.{u_1} α;
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets atomicBoolean;
    let order :=
      ChainCompletePartialOrder.toPartialOrder.{u_1} sets
        (ChainCompletePartialOrder.instOfCompleteLattice.{u_1} sets
          (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean));
    let sTrans := LE.le.trans.{u_1} sets (PartialOrder.toPreorder.{u_1} sets order);
    let mTrans :=
      LE.le.trans.{0} ENNReal
        (PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder);
    let mMono := MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ;
    let mCongr := MeasureTheory.measure_congr.{u_1, u_1} α measures funLike outer μ;
    let belowTop := le_top.{0} ENNReal ENNReal.instLE ENNReal.instOrderTop;
    let hullSub := MeasureTheory.subset_toMeasurable.{u_1} α m μ;
    let hullEq := MeasureTheory.measure_toMeasurable.{u_1} α m μ;
    let hullMeasurable := MeasureTheory.measurableSet_toMeasurable.{u_1} α m μ;
    let S := iUnion (fun i : ι => s i);
    let T := iUnion (fun i : ι => t i);
    let MS := M S;
    let A := fun i : ι => M (t i);
    let B := fun i : ι => inter (A i) MS;
    let UA := iUnion A;
    let UB := iUnion B;
    let aeUnion :=
      Filter.EventuallyEqSet.countable_iUnion.{u_4, u_1} ι α ae
        (MeasureTheory.instCountableInterFilterAe.{u_1, u_1} α measures funLike outer μ)
        inst B A;
    let p := fun i : ι => eq (measure (t i)) top;
    let anyTop := Exists.{u_4} ι p;
    let goal := le (measure T) (measure S); :
    eq (measure (iUnion (fun i : ι => s i))) (measure (iUnion (fun i : ι => t i))) :=
  le_antisymm.{0} ENNReal ENNReal.instPartialOrder (measure S) (measure T)
    (mMono S T
      (Set.iUnion_mono''.{u_1, u_4} α ι (fun i : ι => s i) (fun i : ι => t i) hsub))
    (dite.{0} goal anyTop (Classical.propDecidable anyTop)
      (fun he : anyTop =>
        Exists.casesOn.{u_4} ι p (fun _h : anyTop => goal) he
          (fun i : ι =>
            fun hi : p i =>
              mTrans (measure T) (measure (s i)) (measure S)
                (mTrans (measure T) top (measure (s i))
                  (belowTop (measure T))
                  (Eq.subst.{1} ENNReal (fun x : ENNReal => le x (measure (s i)))
                    (measure (t i)) top hi (h_le i)))
                (mMono (s i) S (Set.subset_iUnion.{u_1, u_4} α ι s i))))
      (fun hn : Not anyTop =>
        mTrans (measure T) (measure UA) (measure S)
          (mMono T UA
            (Set.iUnion_mono.{u_1, u_4} α ι t A (fun i : ι => hullSub (t i))))
          (Eq.subst.{1} ENNReal (fun x : ENNReal => le x (measure S))
            (measure UB) (measure UA)
            (mCongr UB UA
              (aeUnion
                (fun i : ι =>
                  MeasureTheory.ae_eq_of_subset_of_measure_ge.{u_1} α m μ (B i) (A i)
                    (Set.inter_subset_left.{u_1} α (A i) MS)
                    (mTrans (measure (A i)) (measure (s i)) (measure (B i))
                      (Eq.subst.{1} ENNReal (fun x : ENNReal => le x (measure (s i)))
                        (measure (t i)) (measure (A i))
                        (Eq.symm.{1} ENNReal (measure (A i)) (measure (t i)) (hullEq (t i)))
                        (h_le i))
                      (mMono (s i) (B i)
                        (Set.subset_inter.{u_1} α (A i) MS (s i)
                          (sTrans (s i) (t i) (A i) (hsub i) (hullSub (t i)))
                          (sTrans (s i) S MS
                            (Set.subset_iUnion.{u_1, u_4} α ι s i) (hullSub S)))))
                    (MeasurableSet.nullMeasurableSet.{u_1} α m μ (B i)
                      (MeasurableSet.inter.{u_1} α m (A i) MS
                        (hullMeasurable (t i)) (hullMeasurable S)))
                    (Eq.subst.{1} ENNReal (fun x : ENNReal => Ne.{1} ENNReal x top)
                      (measure (t i)) (measure (A i))
                      (Eq.symm.{1} ENNReal (measure (A i)) (measure (t i)) (hullEq (t i)))
                      (fun hi : p i => hn (Exists.intro.{u_4} ι p i hi))))))
            (Eq.subst.{1} ENNReal (fun x : ENNReal => le (measure UB) x)
              (measure MS) (measure S) (hullEq S)
              (mMono UB MS
                (Set.iUnion_subset.{u_1, u_4} α ι B MS
                  (fun i : ι => Set.inter_subset_right.{u_1} α (A i) MS)))))))
end_theorem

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

explicit_theorem
/-- The sum of a finite almost everywhere disjoint family of null-measurable sets
is bounded by the total mass. -/
sum_measure_le_measure_univ.{u_1, u_3} {α : Type u_1} {ι : Type u_3} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    let finsets := Finset.{u_3} ι;
    let setLike := Finset.instSetLike.{u_3} ι;
    let inFinset := Membership.mem.{u_3, u_3} ι finsets
      (SetLike.instMembership.{u_3, u_3} finsets ι setLike);
    let toSet := SetLike.coe.{u_3, u_3} finsets ι setLike;
    {s : finsets} {t : ι → sets}
    let nullMeasurable := MeasureTheory.NullMeasurableSet.{u_1} α m;
    (h : ∀ i : ι, inFinset s i → nullMeasurable (t i) μ)
    let pairOn := Function.onFun.{(u_3 + 1), (u_1 + 1), 1} ι sets Prop
      (MeasureTheory.AEDisjoint.{u_1} α m μ);
    (H : Set.Pairwise.{u_3} ι (toSet s) (pairOn t))
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let mono := MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ;
    let univ := Set.univ.{u_1} α;
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let sum := Finset.sum.{u_3, 0} ι ENNReal ENNReal.instAddCommMonoid;
    let total := sum s (fun i : ι => measure (t i));
    let covered := Set.iUnion.{u_1, (u_3 + 1)} α ι (fun i : ι =>
      Set.iUnion.{u_1, 0} α (inFinset s i) (fun _hi : inFinset s i => t i));
    let bounded := fun r : ENNReal => le r (measure univ); :
    le total (measure univ) :=
  Eq.mp.{0} (bounded (measure covered)) (bounded total)
    (congrArg.{1, 1} ENNReal Prop (measure covered) total bounded
      (MeasureTheory.measure_biUnion_finset₀.{u_1, u_3} α ι m μ s t H h))
    (mono covered univ (Set.subset_univ.{u_1} α covered))
end_theorem

explicit_theorem
/-- The sum of an almost everywhere disjoint family of null-measurable sets is
bounded by the total mass. -/
tsum_measure_le_measure_univ.{u_1, u_3} {α : Type u_1} {ι : Type u_3} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : ι → sets}
    let nullMeasurable := MeasureTheory.NullMeasurableSet.{u_1} α m;
    (hs : ∀ i : ι, nullMeasurable (s i) μ)
    let pairOn := Function.onFun.{(u_3 + 1), (u_1 + 1), 1} ι sets Prop
      (MeasureTheory.AEDisjoint.{u_1} α m μ);
    (H : Pairwise.{u_3} ι (pairOn s))
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let univ := Set.univ.{u_1} α;
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let total := tsum.{0, u_3} ENNReal ι ENNReal.instAddCommMonoid ENNReal.instTopologicalSpace
      (fun i : ι => measure (s i)) (SummationFilter.unconditional.{u_3} ι);
    let finsets := Finset.{u_3} ι;
    let setLike := Finset.instSetLike.{u_3} ι;
    let inFinset := Membership.mem.{u_3, u_3} ι finsets
      (SetLike.instMembership.{u_3, u_3} finsets ι setLike);
    let toSet := SetLike.coe.{u_3, u_3} finsets ι setLike;
    let mem := Membership.mem.{u_3, u_3} ι (Set.{u_3} ι) (Set.instMembership.{u_3} ι);
    let sum := Finset.sum.{u_3, 0} ι ENNReal ENNReal.instAddCommMonoid;
    let lattice := CompletelyDistribLattice.toCompleteLattice.{0} ENNReal
      (CompleteLinearOrder.toCompletelyDistribLattice.{0} ENNReal ENNReal.instCompleteLinearOrder);
    let supSet := CompleteSemilatticeSup.toSupSet.{0} ENNReal
      (CompleteLattice.toCompleteSemilatticeSup.{0} ENNReal lattice);
    let weights := fun i : ι => measure (s i);
    let partialSums := fun indices : finsets => sum indices weights;
    let supremum := iSup.{0, (u_3 + 1)} ENNReal finsets supSet partialSums;
    let bounded := fun r : ENNReal => le r (measure univ); :
    le total (measure univ) :=
  Eq.mpr.{0} (bounded total) (bounded supremum)
    (congrArg.{1, 1} ENNReal Prop total supremum bounded
      (ENNReal.tsum_eq_iSup_sum.{u_3} ι weights))
    (iSup_le.{0, (u_3 + 1)} ENNReal finsets lattice partialSums (measure univ)
      (fun indices : finsets =>
        MeasureTheory.sum_measure_le_measure_univ.{u_1, u_3} α ι m μ indices s
          (fun i : ι => fun _hi : inFinset indices i => hs i)
          (fun i : ι => fun _hi : mem (toSet indices) i =>
            fun j : ι => fun _hj : mem (toSet indices) j =>
              fun hij : Ne.{(u_3 + 1)} ι i j => H i j hij)))
end_theorem

explicit_theorem
/-- Pigeonhole principle for measure spaces: if `∑' i, μ (s i) > μ univ`, then
one of the intersections `s i ∩ s j` is not empty. -/
exists_nonempty_inter_of_measure_univ_lt_tsum_measure.{u_1, u_3}
    {α : Type u_1} {ι : Type u_3} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    (μ : measures)
    let sets := Set.{u_1} α;
    {s : ι → sets}
    let nullMeasurable := MeasureTheory.NullMeasurableSet.{u_1} α m;
    (hs : ∀ i : ι, nullMeasurable (s i) μ)
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let univ := Set.univ.{u_1} α;
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let lt := LT.lt.{0} ENNReal (Preorder.toLT.{0} ENNReal preorder);
    let total := tsum.{0, u_3} ENNReal ι ENNReal.instAddCommMonoid ENNReal.instTopologicalSpace
      (fun i : ι => measure (s i)) (SummationFilter.unconditional.{u_3} ι);
    (H : lt (measure univ) total)
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let nonempty := Set.Nonempty.{u_1} α;
    let existsIndex := Exists.{(u_3 + 1)} ι;
    let witness := Exists.intro.{(u_3 + 1)} ι;
    let distinct := Ne.{(u_3 + 1)} ι;
    let order := SemilatticeInf.toPartialOrder.{u_1} sets
      (Lattice.toSemilatticeInf.{u_1} sets
        (DistribLattice.toLattice.{u_1} sets (Set.instDistribLattice.{u_1} α)));
    let orderLE := Preorder.toLE.{u_1} sets (PartialOrder.toPreorder.{u_1} sets order);
    let bot := BoundedOrder.toOrderBot.{u_1} sets orderLE (Set.instBoundedOrder.{u_1} α);
    let disjoint := Disjoint.{u_1} sets order bot;
    let empty := EmptyCollection.emptyCollection.{u_1} sets (Set.instEmptyCollection.{u_1} α);
    let emptySet := fun a : sets => Eq.{(u_1 + 1)} sets a empty;
    let remaining := fun i : ι => fun j : ι =>
      And (distinct i j) (nonempty (inter (s i) (s j)));
    let row := fun i : ι =>
      existsIndex (fun j : ι => And (distinct i j) (nonempty (inter (s i) (s j))));
    let found := existsIndex row; :
    found :=
  Classical.byContradiction found (fun impossible : Not found =>
    not_le_of_gt.{0} ENNReal preorder (measure univ) total H
      (MeasureTheory.tsum_measure_le_measure_univ.{u_1, u_3} α ι m μ s hs
        (fun i : ι => fun j : ι => fun hij : distinct i j =>
          Disjoint.aedisjoint.{u_1} α m μ (s i) (s j)
            (Iff.mpr (disjoint (s i) (s j)) (emptySet (inter (s i) (s j)))
              (Set.disjoint_iff_inter_eq_empty.{u_1} α (s i) (s j))
              (Iff.mp (Not (nonempty (inter (s i) (s j)))) (emptySet (inter (s i) (s j)))
                (Set.not_nonempty_iff_eq_empty.{u_1} α (inter (s i) (s j)))
                (fun meet : nonempty (inter (s i) (s j)) =>
                  impossible (witness row i
                    (witness (remaining i) j
                      (And.intro (distinct i j) (nonempty (inter (s i) (s j))) hij meet)))))))))
end_theorem

explicit_theorem
/-- Pigeonhole principle for measure spaces: if `s` is a `Finset` and
`∑ i ∈ s, μ (t i) > μ univ`, then one of the intersections `t i ∩ t j` is not empty. -/
exists_nonempty_inter_of_measure_univ_lt_sum_measure.{u_1, u_3}
    {α : Type u_1} {ι : Type u_3} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    (μ : measures)
    let sets := Set.{u_1} α;
    let finsets := Finset.{u_3} ι;
    let setLike := Finset.instSetLike.{u_3} ι;
    let inFinset := Membership.mem.{u_3, u_3} ι finsets
      (SetLike.instMembership.{u_3, u_3} finsets ι setLike);
    let toSet := SetLike.coe.{u_3, u_3} finsets ι setLike;
    let mem := Membership.mem.{u_3, u_3} ι (Set.{u_3} ι) (Set.instMembership.{u_3} ι);
    {s : finsets} {t : ι → sets}
    let nullMeasurable := MeasureTheory.NullMeasurableSet.{u_1} α m;
    (h : ∀ i : ι, inFinset s i → nullMeasurable (t i) μ)
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let univ := Set.univ.{u_1} α;
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let lt := LT.lt.{0} ENNReal (Preorder.toLT.{0} ENNReal preorder);
    let sum := Finset.sum.{u_3, 0} ι ENNReal ENNReal.instAddCommMonoid;
    let total := sum s (fun i : ι => measure (t i));
    (H : lt (measure univ) total)
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let nonempty := Set.Nonempty.{u_1} α;
    let existsIndex := Exists.{(u_3 + 1)} ι;
    let witness := Exists.intro.{(u_3 + 1)} ι;
    let distinct := Ne.{(u_3 + 1)} ι;
    let order := SemilatticeInf.toPartialOrder.{u_1} sets
      (Lattice.toSemilatticeInf.{u_1} sets
        (DistribLattice.toLattice.{u_1} sets (Set.instDistribLattice.{u_1} α)));
    let orderLE := Preorder.toLE.{u_1} sets (PartialOrder.toPreorder.{u_1} sets order);
    let bot := BoundedOrder.toOrderBot.{u_1} sets orderLE (Set.instBoundedOrder.{u_1} α);
    let disjoint := Disjoint.{u_1} sets order bot;
    let empty := EmptyCollection.emptyCollection.{u_1} sets (Set.instEmptyCollection.{u_1} α);
    let emptySet := fun a : sets => Eq.{(u_1 + 1)} sets a empty;
    let member := inFinset s;
    let remaining := fun i : ι => fun j : ι =>
      And (member j) (Exists.{0} (distinct i j)
        (fun _h : distinct i j => nonempty (inter (t i) (t j))));
    let row := fun i : ι => And (member i)
      (existsIndex (fun j : ι => And (member j) (Exists.{0} (distinct i j)
        (fun _h : distinct i j => nonempty (inter (t i) (t j))))));
    let found := existsIndex row; :
    found :=
  Classical.byContradiction found (fun impossible : Not found =>
    not_le_of_gt.{0} ENNReal preorder (measure univ) total H
      (MeasureTheory.sum_measure_le_measure_univ.{u_1, u_3} α ι m μ s t h
        (fun i : ι => fun hi : mem (toSet s) i =>
          fun j : ι => fun hj : mem (toSet s) j => fun hij : distinct i j =>
            Disjoint.aedisjoint.{u_1} α m μ (t i) (t j)
              (Iff.mpr (disjoint (t i) (t j)) (emptySet (inter (t i) (t j)))
                (Set.disjoint_iff_inter_eq_empty.{u_1} α (t i) (t j))
                (Iff.mp (Not (nonempty (inter (t i) (t j)))) (emptySet (inter (t i) (t j)))
                  (Set.not_nonempty_iff_eq_empty.{u_1} α (inter (t i) (t j)))
                  (fun meet : nonempty (inter (t i) (t j)) =>
                    have unequalMeeting : Exists.{0} (distinct i j)
                        (fun _h : distinct i j => nonempty (inter (t i) (t j))) :=
                      Exists.intro.{0} (distinct i j)
                        (fun _h : distinct i j => nonempty (inter (t i) (t j))) hij meet;
                    impossible (witness row i
                      (And.intro (member i) (existsIndex (remaining i)) hi
                        (witness (remaining i) j
                          (And.intro (member j) (Exists.{0} (distinct i j)
                            (fun _h : distinct i j => nonempty (inter (t i) (t j))))
                            hj unequalMeeting))))))))))
end_theorem

explicit_theorem
/-- If two sets `s` and `t` are included in a set `u`, and `μ s + μ t > μ u`,
then `s` intersects `t`. Version assuming that `t` is measurable. -/
nonempty_inter_of_measure_lt_add.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let sets := Set.{u_1} α;
    {s : sets} {t : sets} {u : sets}
    let measures := MeasureTheory.Measure.{u_1} α m;
    (μ : measures)
    (ht : MeasurableSet.{u_1} α m t)
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (h's : subset s u) (h't : subset t u)
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let lt := LT.lt.{0} ENNReal (Preorder.toLT.{0} ENNReal preorder);
    let total := plus (measure s) (measure t);
    (h : lt (measure u) total)
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let nonempty := Set.Nonempty.{u_1} α;
    let order := SemilatticeInf.toPartialOrder.{u_1} sets
      (Lattice.toSemilatticeInf.{u_1} sets
        (DistribLattice.toLattice.{u_1} sets (Set.instDistribLattice.{u_1} α)));
    let orderLE := Preorder.toLE.{u_1} sets (PartialOrder.toPreorder.{u_1} sets order);
    let bot := BoundedOrder.toOrderBot.{u_1} sets orderLE (Set.instBoundedOrder.{u_1} α);
    let disjoint := Disjoint.{u_1} sets order bot;
    let union := Union.union.{u_1} sets (Set.instUnion.{u_1} α);
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let mono := MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ;
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let both := union s t;
    let bounded := fun r : ENNReal => le r (measure u); :
    nonempty (inter s t) :=
  Iff.mp (Not (disjoint s t)) (nonempty (inter s t))
    (Set.not_disjoint_iff_nonempty_inter.{u_1} α s t)
    (fun hd : disjoint s t =>
      not_le_of_gt.{0} ENNReal preorder (measure u) total h
        (Eq.mp.{0} (bounded (measure both)) (bounded total)
          (congrArg.{1, 1} ENNReal Prop (measure both) total bounded
            (MeasureTheory.measure_union.{u_1} α m μ s t hd ht))
          (mono both u (Set.union_subset.{u_1} α s t u h's h't))))
end_theorem

explicit_theorem
/-- If two sets `s` and `t` are included in a set `u`, and `μ s + μ t > μ u`,
then `s` intersects `t`. Version assuming that `s` is measurable. -/
nonempty_inter_of_measure_lt_add'.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let sets := Set.{u_1} α;
    {s : sets} {t : sets} {u : sets}
    let measures := MeasureTheory.Measure.{u_1} α m;
    (μ : measures)
    (hs : MeasurableSet.{u_1} α m s)
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (h's : subset s u) (h't : subset t u)
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let lt := LT.lt.{0} ENNReal (Preorder.toLT.{0} ENNReal preorder);
    let total := plus (measure s) (measure t);
    (h : lt (measure u) total)
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let nonempty := Set.Nonempty.{u_1} α;
    let magma := AddCommSemigroup.toAddCommMagma.{0} ENNReal
      (AddCommMonoid.toAddCommSemigroup.{0} ENNReal ENNReal.instAddCommMonoid);
    let comm := add_comm.{0} ENNReal magma;
    let reversed := plus (measure t) (measure s); :
    nonempty (inter s t) :=
  Eq.mp.{0} (nonempty (inter t s)) (nonempty (inter s t))
    (congrArg.{(u_1 + 1), 1} sets Prop (inter t s) (inter s t) nonempty
      (Set.inter_comm.{u_1} α t s))
    (MeasureTheory.nonempty_inter_of_measure_lt_add.{u_1} α m t s u μ hs h't h's
      (Eq.mp.{0} (lt (measure u) total) (lt (measure u) reversed)
        (congrArg.{1, 1} ENNReal Prop total reversed (lt (measure u))
          (comm (measure s) (measure t))) h))
end_theorem

explicit_theorem
/-- If `u` is a superset of `t` with the same (finite) measure (both sets possibly non-measurable),
then for any measurable set `s` one also has `μ (t ∩ s) = μ (u ∩ s)`. -/
Measure.measure_inter_eq_of_measure_eq.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets} {t : sets} {u : sets}
    (hs : MeasurableSet.{u_1} α m s)
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let eq := Eq.{1} ENNReal;
    (h : eq (measure t) (measure u))
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    (htu : subset t u)
    let top := Top.top.{0} ENNReal ENNReal.instTop;
    let isFinite := Ne.{1} ENNReal;
    (ht_ne_top : isFinite (measure t) top)
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let sdiff := SDiff.sdiff.{u_1} sets (Set.instSDiff.{u_1} α);
    let plus := HAdd.hAdd.{0, 0, 0} ENNReal ENNReal ENNReal (instHAdd.{0} ENNReal ENNReal.instAdd);
    let le := LE.le.{0} ENNReal ENNReal.instLE;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let mono := MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ;
    let preorder := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let trans := Eq.trans.{1} ENNReal;
    let symm := Eq.symm.{1} ENNReal;
    let inT := inter t s;
    let inU := inter u s;
    let outT := sdiff t s;
    let outU := sdiff u s;
    let splitT := plus (measure inT) (measure outT);
    let splitU := plus (measure inU) (measure outU);
    let comparison := plus (measure inT) (measure outU);
    let finite := fun r : ENNReal => isFinite r top;
    let bounded := fun r : ENNReal => le r comparison; :
    eq (measure inT) (measure inU) :=
  have fullSetFinite : finite (measure u) :=
    Eq.mp.{0} (finite (measure t)) (finite (measure u))
      (congrArg.{1, 1} ENNReal Prop (measure t) (measure u) finite h) ht_ne_top;
  have outsideFinite : finite (measure outU) :=
    ne_top_of_le_ne_top.{0} ENNReal ENNReal.instPartialOrder ENNReal.instOrderTop
      (measure outU) (measure u) fullSetFinite (mono outU u (Set.sdiff_subset.{u_1} α u s));
  have splitEq : eq splitU splitT :=
    trans splitU (measure u) splitT
      (MeasureTheory.measure_inter_add_sdiff.{u_1} α m μ s u hs)
      (trans (measure u) (measure t) splitT (symm (measure t) (measure u) h)
        (symm splitT (measure t) (MeasureTheory.measure_inter_add_sdiff.{u_1} α m μ s t hs)));
  have splitLe : le splitT comparison :=
    add_le_add.{0} ENNReal (measure inT) (measure inT) (measure outT) (measure outU)
      ENNReal.instAdd preorder
      (IsOrderedAddMonoid.toAddLeftMono.{0} ENNReal ENNReal.instAddCommMonoid preorder
        ENNReal.instIsOrderedAddMonoid)
      (IsOrderedAddMonoid.toAddRightMono.{0} ENNReal ENNReal.instAddCommMonoid preorder
        ENNReal.instIsOrderedAddMonoid)
      (le_refl.{0} ENNReal preorder (measure inT))
      (mono outT outU (Set.sdiff_subset_sdiff_left.{u_1} α t u s htu));
  le_antisymm.{0} ENNReal ENNReal.instPartialOrder (measure inT) (measure inU)
    (mono inT inU (Set.inter_subset_inter_left.{u_1} α t u s htu))
    (ENNReal.le_of_add_le_add_right (measure outU) (measure inU) (measure inT) outsideFinite
      (Eq.mpr.{0} (bounded splitU) (bounded splitT)
        (congrArg.{1, 1} ENNReal Prop splitU splitT bounded splitEq) splitLe))
end_theorem

explicit_theorem
/-- Intersecting with an almost everywhere full set preserves mass. -/
Measure.measure_inter_eq_of_ae.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures}
    let sets := Set.{u_1} α;
    {s : sets} {t : sets}
    let funLike := MeasureTheory.Measure.instFunLike.{u_1} α m;
    let measure := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets (fun _s : sets => ENNReal)
      funLike μ;
    let outer := MeasureTheory.Measure.instOuterMeasureClass.{u_1} α m;
    let mono := MeasureTheory.measure_mono.{u_1, u_1} α measures funLike outer μ;
    let mem := Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α);
    let ae := MeasureTheory.ae.{u_1, u_1} α measures funLike outer μ;
    let inT := fun a : α => mem t a;
    (h : Filter.Eventually.{u_1} α inT ae)
    let inter := Inter.inter.{u_1} sets (Set.instInter.{u_1} α);
    let inside := inter t s;
    let inclusion := fun a : α => mem s a → mem inside a; :
    Eq.{1} ENNReal (measure inside) (measure s) :=
  le_antisymm.{0} ENNReal ENNReal.instPartialOrder (measure inside) (measure s)
    (mono inside s (Set.inter_subset_right.{u_1} α t s))
    (Filter.EventuallySubset.measure_le.{u_1, u_1} α measures funLike outer μ s inside
      (Filter.Eventually.mono.{u_1} α inT inclusion ae h
        (fun a : α => fun ha : mem t a => fun hs : mem s a =>
          And.intro (mem t a) (mem s a) ha hs)))
end_theorem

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

explicit_theorem
/-- On a countable space, two measures are equal if they agree on every indistinguishability
class. -/
ext_of_indistinguishabilityClasses.{u_1} {α : Type u_1} {m : SigmaAlgebra.{u_1} α}
    let sets := Set.{u_1} α;
    let measures := MeasureTheory.Measure.{u_1} α m;
    {μ : measures} [_ as countable : Countable.{(u_1 + 1)} α] {ν : measures}
    let classes := SigmaAlgebra.indistinguishabilityClass.{u_1} α
      (inferInstance.{(u_1 + 1)} (SigmaAlgebra.{u_1} α) m);
    let mass := DFunLike.coe.{(u_1 + 1), (u_1 + 1), 1} measures sets
      (fun t : sets => ENNReal) (MeasureTheory.Measure.instFunLike.{u_1} α m);
    (h : ∀ x : α, Eq.{1} ENNReal (mass μ (classes x)) (mass ν (classes x)))
    let equalMass := fun t : sets => Eq.{1} ENNReal (mass μ t) (mass ν t);
    let measurable := MeasurableSet.{u_1} α m;
    let subset := LE.le.{u_1} sets (Set.instLE.{u_1} α);
    let boolean := CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets
      (Set.instCompleteAtomicBooleanAlgebra.{u_1} α);
    let order := ChainCompletePartialOrder.toPartialOrder.{u_1} sets
      (ChainCompletePartialOrder.instOfCompleteLattice.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets boolean));
    let bottom := HeytingAlgebra.toOrderBot.{u_1} sets
      (Order.Frame.toHeytingAlgebra.{u_1} sets
        (CompleteDistribLattice.toFrame.{u_1} sets
          (CompleteBooleanAlgebra.toCompleteDistribLattice.{u_1} sets boolean)));
    let disjoint := Disjoint.{u_1} sets order bottom;
    let unequal := Ne.{(u_1 + 1)} sets;
    let family := Set.image.{u_1, u_1} α sets classes;
    let union := fun s : sets => Set.sUnion.{u_1} α (family s);
    let index := fun s : sets => Set.Elem.{u_1} sets (family s);
    let term := fun s : sets => fun ρ : measures => fun t : index s =>
      mass ρ (Subtype.val.{(u_1 + 1)} sets (family s) t);
    let summation := fun s : sets => SummationFilter.unconditional.{u_1} (index s);
    let total := fun s : sets => fun f : index s → ENNReal =>
      tsum.{0, u_1} ENNReal (index s) ENNReal.instAddCommMonoid ENNReal.instTopologicalSpace
        f (summation s); :
    Eq.{(u_1 + 1)} measures μ ν :=
  MeasureTheory.Measure.ext.{u_1} α m μ ν (fun s : sets => fun hs : measurable s =>
    have forClasses : ∀ P : sets → Prop,
        (∀ x : α, (s x) → P (classes x)) → ∀ t : sets, (family s t) → P t :=
      fun P : sets → Prop => fun onClass : ∀ x : α, (s x) → P (classes x) =>
        Iff.mpr (∀ t : sets, (family s t) → P t) (∀ x : α, (s x) → P (classes x))
          (Set.forall_mem_image.{u_1, u_1} α sets classes s P) onClass;
    have cover : Eq.{(u_1 + 1)} sets s (union s) :=
      Set.Subset.antisymm.{u_1} α s (union s)
        (fun y : α => fun hy : s y => Set.mem_sUnion_of_mem.{u_1} α y (classes y) (family s)
          (SigmaAlgebra.self_mem_indistinguishabilityClass.{u_1} α m y)
          (Set.mem_image_of_mem.{u_1, u_1} α sets classes y s hy))
        (Iff.mpr (subset (union s) s) (∀ t : sets, (family s t) → subset t s)
          (Set.sUnion_subset_iff.{u_1} α (family s) s)
          (forClasses (fun t : sets => subset t s) (fun x : α => fun hx : s x =>
            SigmaAlgebra.indistinguishabilityClass_subset.{u_1} α m s x hs hx)));
    have countFamily : Set.Countable.{u_1} sets (family s) :=
      Set.Countable.image.{u_1, u_1} α sets s
        (Set.to_countable.{u_1} α s (SetCoe.countable.{u_1} α countable s)) classes;
    have separate : Set.Pairwise.{u_1} sets (family s) disjoint :=
      fun a : sets => fun ha : family s a => fun b : sets => fun hb : family s b =>
        forClasses (fun t : sets => (unequal t b) → disjoint t b)
          (fun x : α => fun hx : s x =>
            forClasses (fun t : sets => (unequal (classes x) t) → disjoint (classes x) t)
              (fun y : α => fun hy : s y =>
                fun different : unequal (classes x) (classes y) =>
                SigmaAlgebra.disjoint_indistinguishabilityClass_of_notMem.{u_1} α m x y
                  (fun hxy : classes y x =>
                    different (SigmaAlgebra.indistinguishabilityClass_eq_of_mem.{u_1} α m x y hxy)))
              b hb) a ha;
    have measurableFamily : ∀ t : sets, (family s t) → measurable t :=
      forClasses measurable (fun x : α => fun hx : s x =>
        SigmaAlgebra.indistinguishabilityClass_mem_of_countable.{u_1} α m countable x);
    have sumMass : ∀ ρ : measures, Eq.{1} ENNReal (mass ρ (union s)) (total s (term s ρ)) :=
      fun ρ : measures => MeasureTheory.measure_sUnion.{u_1} α m ρ (family s)
        countFamily separate measurableFamily;
    have sumEq : Eq.{1} ENNReal (total s (term s μ)) (total s (term s ν)) :=
      tsum_congr.{0, u_1} ENNReal (index s) ENNReal.instAddCommMonoid ENNReal.instTopologicalSpace
        (summation s) (term s μ) (term s ν)
        (fun t : index s => forClasses equalMass (fun x : α => fun hx : s x => h x)
          (Subtype.val.{(u_1 + 1)} sets (family s) t)
          (Subtype.property.{(u_1 + 1)} sets (family s) t));
    Eq.ndrec.{0, (u_1 + 1)} sets (union s) equalMass
      (Eq.trans.{1} ENNReal (mass μ (union s)) (total s (term s μ)) (mass ν (union s)) (sumMass μ)
        (Eq.trans.{1} ENNReal (total s (term s μ)) (total s (term s ν)) (mass ν (union s)) sumEq
          (Eq.symm.{1} ENNReal (mass ν (union s)) (total s (term s ν)) (sumMass ν))))
      s (Eq.symm.{(u_1 + 1)} sets s (union s) cover))
end_theorem

end MeasureTheory
