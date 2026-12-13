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

open Set Function Filter ENNReal
open scoped symmDiff

namespace MeasureTheory

variable {α β ι : Type*} {m : SigmaAlgebra α} {μ : Measure α} {s s₁ s₂ s₃ t u : Set α}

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
