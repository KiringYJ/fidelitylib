/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Order.GeneralizedBooleanSubalgebra
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.SetAccumulate

/-! # Semirings and rings of sets

A semi-ring of sets `C` (in the sense of measure theory) is a family of sets containing `∅`,
stable by intersection and such that for all `s, t ∈ C`, `t \ s` is equal to a disjoint union of
finitely many sets in `C`. Note that a semi-ring of sets may not contain unions.

An important example of a semi-ring of sets is intervals in `ℝ`. The intersection of two intervals
is an interval (possibly empty). The union of two intervals may not be an interval.
The set difference of two intervals may not be an interval, but it will be a disjoint union of
two intervals.

A ring of sets is a set of sets containing `∅`, stable by union, set difference and intersection.

## Members and decompositions

* `IsSetSemiring` and `IsSetRing` test external families. For a bundled `SemiringOfSets`
  use `S.inter A B` for intersection, and `S.exists_finpartition_sdiff A B` to obtain a
  partition of a difference. For a finite cover, `IsSetSemiring.exists_disjoint_refinement`
  assigns disjoint pieces to the indices, allowing repeated sets and empty blocks.
* A ring is a `GeneralizedBooleanSubalgebra (Set α)`. Members support `⊥`, `⊔`, `⊓`,
  relative difference, `Finset.sup` and nonempty `Finset.inf'`. The whole space can be absent.
  Forgetting to `R.toSemiringOfSets` preserves the member type.
* `S.inclusion` embeds members into `S.generatedRing`, the ring of finite unions.
  See `Mathlib.MeasureTheory.Measure.AddContent` for independence of sums from partitions.
-/

public section

open Finset Set

namespace MeasureTheory

variable {α : Type*} {C : Set (Set α)} {s t : Set α}

/-- A semi-ring of sets `C` is a family of sets containing `∅`, stable by intersection and such that
for all `s, t ∈ C`, `s \ t` is equal to a disjoint union of finitely many sets in `C`. -/
structure IsSetSemiring (C : Set (Set α)) : Prop where
  empty_mem : ∅ ∈ C
  inter_mem : ∀ s ∈ C, ∀ t ∈ C, s ∩ t ∈ C
  sdiff_eq_sUnion' : ∀ s ∈ C, ∀ t ∈ C,
    ∃ I : Finset (Set α), ↑I ⊆ C ∧ PairwiseDisjoint (I : Set (Set α)) id ∧ s \ t = ⋃₀ I

/-- A ring of sets `C` is a family of sets containing `∅`, stable by union and set difference.
It is then also stable by intersection (see `IsSetRing.inter_mem`). -/
structure IsSetRing (C : Set (Set α)) : Prop where
  empty_mem : ∅ ∈ C
  union_mem ⦃s t : Set α⦄ : s ∈ C → t ∈ C → s ∪ t ∈ C
  sdiff_mem ⦃s t : Set α⦄ : s ∈ C → t ∈ C → s \ t ∈ C

namespace IsSetRing

lemma inter_mem (hC : IsSetRing C) (hs : s ∈ C) (ht : t ∈ C) : s ∩ t ∈ C := by
  rw [← sdiff_sdiff_right_self]; exact hC.sdiff_mem hs (hC.sdiff_mem hs ht)

lemma isSetSemiring (hC : IsSetRing C) : IsSetSemiring C where
  empty_mem := hC.empty_mem
  inter_mem := fun _ hs _ ht => hC.inter_mem hs ht
  sdiff_eq_sUnion' := by
    refine fun s hs t ht => ⟨{s \ t}, ?_, ?_, ?_⟩
    · simp only [coe_singleton, Set.singleton_subset_iff]
      exact hC.sdiff_mem hs ht
    · simp only [coe_singleton, pairwiseDisjoint_singleton]
    · simp only [coe_singleton, sUnion_singleton]

lemma biUnion_mem {ι : Type*} (hC : IsSetRing C) {s : ι → Set α}
    (S : Finset ι) (hs : ∀ n ∈ S, s n ∈ C) :
    ⋃ i ∈ S, s i ∈ C := by
  classical
  induction S using Finset.induction with
  | empty => simp [hC.empty_mem]
  | insert i S _ h =>
    simp_rw [← Finset.mem_coe, Finset.coe_insert, Set.biUnion_insert]
    refine hC.union_mem (hs i (mem_insert_self i S)) ?_
    exact h (fun n hnS ↦ hs n (mem_insert_of_mem hnS))

lemma biInter_mem {ι : Type*} (hC : IsSetRing C) {s : ι → Set α}
    (S : Finset ι) (hS : S.Nonempty) (hs : ∀ n ∈ S, s n ∈ C) :
    ⋂ i ∈ S, s i ∈ C := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton => simpa using hs
  | cons i S hiS _ h =>
    simp_rw [← Finset.mem_coe, Finset.coe_cons, Set.biInter_insert]
    simp only [cons_eq_insert, Finset.mem_insert, forall_eq_or_imp] at hs
    refine hC.inter_mem hs.1 ?_
    exact h (fun n hnS ↦ hs.2 n hnS)

lemma finsetSup_mem (hC : IsSetRing C) {ι : Type*} {s : ι → Set α} {t : Finset ι}
    (hs : ∀ i ∈ t, s i ∈ C) :
    t.sup s ∈ C := by
  simpa using biUnion_mem hC _ hs

lemma partialSups_mem {ι : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    (hC : IsSetRing C) {s : ι → Set α} (hs : ∀ n, s n ∈ C) (n : ι) :
    partialSups s n ∈ C := by
  simpa only [partialSups_apply, sup'_eq_sup] using hC.finsetSup_mem (fun i hi ↦ hs i)

lemma disjointed_mem {ι : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    (hC : IsSetRing C) {s : ι → Set α} (hs : ∀ j, s j ∈ C) (i : ι) :
    disjointed s i ∈ C :=
  disjointedRec (fun _ j ht ↦ hC.sdiff_mem ht <| hs j) (hs i)

theorem iUnion_le_mem (hC : IsSetRing C) {s : ℕ → Set α} (hs : ∀ n, s n ∈ C) (n : ℕ) :
    (⋃ i ≤ n, s i) ∈ C := by
  induction n with
  | zero => simp [hs 0]
  | succ n hn => rw [biUnion_le_succ]; exact hC.union_mem hn (hs _)

theorem iInter_le_mem (hC : IsSetRing C) {s : ℕ → Set α} (hs : ∀ n, s n ∈ C) (n : ℕ) :
    (⋂ i ≤ n, s i) ∈ C := by
  induction n with
  | zero => simp [hs 0]
  | succ n hn => rw [biInter_le_succ]; exact hC.inter_mem hn (hs _)

theorem accumulate_mem (hC : IsSetRing C) {s : ℕ → Set α} (hs : ∀ i, s i ∈ C) (n : ℕ) :
    accumulate s n ∈ C := by
  induction n with
  | zero => simp [hs 0]
  | succ n hn => rw [accumulate_succ]; exact hC.union_mem hn (hs _)

end IsSetRing

namespace IsSetRing

/-- Bundle a ring of sets as a generalized Boolean subalgebra of the powerset algebra. -/
@[expose] def toGeneralizedBooleanSubalgebra (hC : IsSetRing C) :
    GeneralizedBooleanSubalgebra (Set α) :=
  GeneralizedBooleanSubalgebra.ofBotSupSDiff C hC.empty_mem
    (fun _ hs _ ht ↦ hC.union_mem hs ht) hC.sdiff_mem

@[simp]
theorem coe_toGeneralizedBooleanSubalgebra (hC : IsSetRing C) :
    (hC.toGeneralizedBooleanSubalgebra : Set (Set α)) = C := rfl

end IsSetRing

/-- A generalized Boolean subalgebra of a powerset is a ring of sets. -/
theorem _root_.GeneralizedBooleanSubalgebra.isSetRing
    (C : GeneralizedBooleanSubalgebra (Set α)) : IsSetRing (C : Set (Set α)) where
  empty_mem := C.bot_mem
  union_mem := by
    intro s t hs ht
    exact C.sup_mem hs ht
  sdiff_mem := by
    intro s t hs ht
    exact C.sdiff_mem hs ht

@[simp]
theorem _root_.GeneralizedBooleanSubalgebra.toGeneralizedBooleanSubalgebra_isSetRing
    (C : GeneralizedBooleanSubalgebra (Set α)) :
    C.isSetRing.toGeneralizedBooleanSubalgebra = C := by ext; rfl

namespace IsSetSemiring

lemma isPiSystem (hC : IsSetSemiring C) : IsPiSystem C := fun s hs t ht _ ↦ hC.inter_mem s hs t ht

theorem exists_finpartition_sdiff (hC : IsSetSemiring C) (hs : s ∈ C) (ht : t ∈ C) :
    ∃ P : Finpartition (s \ t), ↑P.parts ⊆ C := by
  obtain ⟨I, hIC, hI, hst⟩ := hC.sdiff_eq_sUnion' s hs t ht
  refine ⟨.ofErase I (supIndep_iff_pairwiseDisjoint.mpr hI) ?_, ?_⟩
  · rw [sup_id_eq_sSup, sSup_eq_sUnion, hst]
  · grw [Finpartition.ofErase_parts, Finset.erase_subset, hIC]

@[deprecated (since := "2026-06-03")] alias exists_finpartition_diff := exists_finpartition_sdiff

theorem mem_supClosure_iff (hC : IsSetSemiring C) :
    s ∈ supClosure C ↔ ∃ P : Finpartition s, ↑P.parts ⊆ C where
  mp := by
    rintro ⟨S, hS, hSC, rfl⟩
    rw [sup'_eq_sup]
    clear hS
    induction S using Finset.induction with
    | empty =>
      rw [sup_empty]
      exact ⟨.empty _, hSC⟩
    | insert s S _ ih =>
      rw [coe_insert, insert_subset_iff] at hSC
      obtain ⟨hsC, hSC⟩ := hSC
      obtain ⟨P, hP⟩ := ih hSC
      rw [sup_insert, sup_comm, id]
      rcases eq_or_ne s ⊥ with rfl | hs
      · rw [sup_bot_eq]; exact ⟨P, hP⟩
      choose Q hQ using show ∀ t ∈ (P.avoid s).parts, ∃ Q : Finpartition t, ↑Q.parts ⊆ C by
        simp_rw [Finpartition.mem_avoid]
        rintro _ ⟨t, ht, -, rfl⟩
        exact hC.exists_finpartition_sdiff (hP ht) hsC
      exists P.avoid s |>.bind Q |>.extend hs disjoint_sdiff_left (sdiff_sup_self _ _)
      rw [Finpartition.extend_parts, coe_insert, insert_subset_iff, Finpartition.bind_parts,
        coe_biUnion, iUnion₂_subset_iff, Subtype.forall]
      exact ⟨hsC, fun t ht _ => hQ t ht⟩
  mpr := by
    intro ⟨P, hP⟩
    rw [← P.sup_parts, sup_id_set_eq_sUnion]
    exact supClosed_supClosure.sSup_mem
      (Finset.finite_toSet _)
      (subset_supClosure hC.empty_mem)
      (hP.trans subset_supClosure)

theorem sdiff_mem_supClosure (hC : IsSetSemiring C) (hs : s ∈ C) (ht : t ∈ C) :
    s \ t ∈ supClosure C :=
  hC.mem_supClosure_iff.mpr <| hC.exists_finpartition_sdiff hs ht

@[deprecated (since := "2026-06-03")] alias diff_mem_supClosure := sdiff_mem_supClosure

theorem isSetRing_supClosure (hC : IsSetSemiring C) : IsSetRing (supClosure C) where
  empty_mem := subset_supClosure hC.empty_mem
  union_mem _ _ h₁ h₂ := supClosed_supClosure h₁ h₂
  sdiff_mem := by
    rintro s _ hs ⟨T, hT, hTC, rfl⟩
    rw [sup'_eq_sup]
    clear hT
    induction T using Finset.induction generalizing s with
    | empty => simpa
    | insert t T _ ih =>
      simp_rw [sup_insert, id, sup_eq_union, ← sdiff_sdiff]
      rw [coe_insert, insert_subset_iff] at hTC
      obtain ⟨htC, hTC⟩ := hTC
      refine ih ?_ hTC
      obtain ⟨S, hS, hSC, rfl⟩ := hs
      rw [sup'_eq_sup, ← Finset.sup_sdiff_right]
      refine supClosed_supClosure.finsetSup_mem hS fun s hs => ?_
      exact hC.sdiff_mem_supClosure (hSC hs) htC

/-- The ring generated by a semiring of sets, bundled as a generalized Boolean subalgebra.
Its carrier is the existing finite-union closure `supClosure C`. -/
@[expose] def supClosureSubalgebra (hC : IsSetSemiring C) :
    GeneralizedBooleanSubalgebra (Set α) :=
  hC.isSetRing_supClosure.toGeneralizedBooleanSubalgebra

@[simp]
theorem coe_supClosureSubalgebra (hC : IsSetSemiring C) :
    (hC.supClosureSubalgebra : Set (Set α)) = supClosure C := rfl

/-- For a semiring of sets, finite-union closure agrees with generalized Boolean subalgebra
closure. -/
@[simp]
theorem supClosureSubalgebra_eq_closure (hC : IsSetSemiring C) :
    hC.supClosureSubalgebra = GeneralizedBooleanSubalgebra.closure C := by
  apply le_antisymm
  · exact supClosure_min GeneralizedBooleanSubalgebra.subset_closure
      (GeneralizedBooleanSubalgebra.closure C).supClosed
  · exact GeneralizedBooleanSubalgebra.closure_le.2 subset_supClosure

/-- The finite-union closure of a semiring is the least generalized Boolean subalgebra
containing it. -/
theorem supClosureSubalgebra_le_iff (hC : IsSetSemiring C)
    (R : GeneralizedBooleanSubalgebra (Set α)) : hC.supClosureSubalgebra ≤ R ↔ C ⊆ R := by
  rw [hC.supClosureSubalgebra_eq_closure, GeneralizedBooleanSubalgebra.closure_le]

section Refinement

variable {I : Finset (Set α)}

/-- A finite union may be removed from a semiring member by partitioning the remainder. -/
theorem exists_finpartition_sdiff_sUnion (hC : IsSetSemiring C) (hs : s ∈ C) (hI : ↑I ⊆ C) :
    ∃ P : Finpartition (s \ ⋃₀ I), ↑P.parts ⊆ C := by
  rw [← hC.mem_supClosure_iff, ← sSup_eq_sUnion, ← sup_id_eq_sSup]
  have hC' := hC.isSetRing_supClosure
  exact hC'.sdiff_mem (subset_supClosure hs) <| hC'.finsetSup_mem <| hI.trans subset_supClosure

/-- A disjoint presentation of the remainder after removing a finite union. -/
lemma exists_disjoint_finset_sdiff_eq (hC : IsSetSemiring C) (hs : s ∈ C) (hI : ↑I ⊆ C) :
    ∃ J : Finset (Set α), ↑J ⊆ C ∧ PairwiseDisjoint (J : Set (Set α)) id ∧
      s \ ⋃₀ I = ⋃₀ J := by
  obtain ⟨P, hP⟩ := hC.exists_finpartition_sdiff_sUnion hs hI
  exact ⟨P.parts, hP, P.disjoint, P.sup_parts.symm.trans (sup_id_eq_sSup _)⟩

/-- The common refinement consists of the nonempty intersections of parts. -/
lemma mem_parts_inf_iff (P Q : Finpartition s) :
    t ∈ (P ⊓ Q).parts ↔ t ≠ ∅ ∧ ∃ u ∈ P.parts, ∃ v ∈ Q.parts, u ∩ v = t := by
  rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    exact ⟨u, (Finset.mem_product.mp huv).1, v, (Finset.mem_product.mp huv).2, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩

/-- Two partitions into semiring members have a common refinement into semiring members. -/
theorem parts_inf_subset (hC : IsSetSemiring C) {P Q : Finpartition s}
    (hP : ↑P.parts ⊆ C) (hQ : ↑Q.parts ⊆ C) : ↑(P ⊓ Q).parts ⊆ C := by
  intro t ht
  obtain ⟨-, u, hu, v, hv, rfl⟩ := (mem_parts_inf_iff P Q).mp ht
  exact hC.inter_mem u (hP hu) v (hQ hv)

open Order in
/-- Refine a finite cover into disjoint semiring pieces grouped by their original index.
An index can receive no parts, even when its set is nonempty. Repeated sets are allowed. -/
theorem exists_disjoint_refinement {ι : Type*} [Finite ι] {f : ι → Set α}
    (hC : IsSetSemiring C) (hf : ∀ i, f i ∈ C) :
    ∃ K : ι → Finset (Set α), Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
      (∀ i, ↑(K i) ⊆ C) ∧ PairwiseDisjoint (⋃ i, (K i : Set (Set α))) id ∧
      (∀ i, ⋃₀ K i ⊆ f i) ∧ (∀ i, ∅ ∉ K i) ∧
      ⋃ i, f i = ⋃₀ (⋃ i, (K i : Set (Set α))) := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let g := fun j ↦ f (e.symm j)
  have hg : ∀ i, disjointed g (e i) ∈ supClosure C :=
    fun i ↦ hC.isSetRing_supClosure.disjointed_mem (fun _ ↦ subset_supClosure (hf _)) _
  choose P hP using fun i ↦ hC.mem_supClosure_iff.mp (hg i)
  have hd {i j : ι} (hij : i ≠ j) {u v : Set α} (hu : u ∈ (P i).parts)
      (hv : v ∈ (P j).parts) : Disjoint u v :=
    Disjoint.mono ((P i).le hu) ((P j).le hv) (disjoint_disjointed g (e.injective.ne hij))
  refine ⟨fun i ↦ (P i).parts, fun i j hij ↦ Finset.disjoint_iff_ne.mpr ?_, hP,
    ?_, ?_, fun i ↦ (P i).bot_notMem, ?_⟩
  · exact fun u hu v hv ↦ (hd hij hu hv).ne ((P i).ne_bot hu)
  · intro u hu v hv huv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hv
    obtain rfl | hij := eq_or_ne i j
    · exact (P i).disjoint hi hj huv
    exact hd hij hi hj
  · intro i
    rw [← Finset.sup_id_set_eq_sUnion, Finpartition.sup_parts]
    simpa [g] using disjointed_subset g (e i)
  · simp_rw [sUnion_iUnion, ← Finset.sup_id_set_eq_sUnion, Finpartition.sup_parts,
      ← iSup_eq_iUnion, e.surjective.iSup_comp, iSup_disjointed]
    exact (e.symm.surjective.iSup_comp f).symm

end Refinement

private lemma _root_.Set.Ioc_mem_ofPred_Ioc_le [LinearOrder α] (u v : α) :
    Set.Ioc u v ∈ {s : Set α | ∃ u v, u ≤ v ∧ s = Set.Ioc u v} :=
  ⟨u, max u v, by grind, by grind⟩

/-- The set of open-closed intervals is a semi-ring of sets. -/
protected lemma Ioc [LinearOrder α] [Nonempty α] :
    IsSetSemiring {s : Set α | ∃ u v, u ≤ v ∧ s = Set.Ioc u v} where
  empty_mem := by
    inhabit α
    exact ⟨default, default, le_rfl, by simp⟩
  inter_mem := by
    rintro s ⟨u, v, huv, rfl⟩ t ⟨u', v', hu'v', rfl⟩
    rw [Set.Ioc_inter_Ioc]
    apply Ioc_mem_ofPred_Ioc_le
  sdiff_eq_sUnion' := by
    rintro s ⟨u, v, huv, rfl⟩ t ⟨u', v', hu'v', rfl⟩
    rcases le_or_gt u' u with hu | hu
    · rcases Ioc_mem_ofPred_Ioc_le (max u v') v with ⟨u'', v'', h'', heq⟩
      exists {Set.Ioc u'' v''}
      grind [coe_singleton, pairwiseDisjoint_singleton]
    rcases le_or_gt v v' with hv | hv
    · rcases Ioc_mem_ofPred_Ioc_le u (min u' v) with ⟨u'', v'', h'', heq⟩
      exists {Set.Ioc u'' v''}
      grind [coe_singleton, pairwiseDisjoint_singleton]
    rw [show Set.Ioc u v \ Set.Ioc u' v' = Set.Ioc u u' ∪ Set.Ioc v' v by grind]
    refine ⟨{Set.Ioc u u', Set.Ioc v' v}, by grind, ?_, by simp⟩
    intro a ha b hb hab
    grind

end IsSetSemiring

/-- A semiring of sets. A difference may admit many partitions into members. -/
structure SemiringOfSets (α : Type*) where
  /-- The underlying family. -/
  carrier : Set (Set α)
  /-- Closure and decomposition laws. -/
  isSetSemiring : IsSetSemiring carrier

namespace SemiringOfSets

instance : SetLike (SemiringOfSets α) (Set α) where
  coe := carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[ext] theorem ext {S T : SemiringOfSets α} (h : ∀ s, s ∈ S ↔ s ∈ T) : S = T :=
  SetLike.ext h

variable (S : SemiringOfSets α)

/-- The empty member. -/
@[expose] def empty : S := ⟨∅, S.isSetSemiring.empty_mem⟩

/-- Intersection of members. -/
@[expose] def inter (A B : S) : S :=
  ⟨A.val ∩ B.val, S.isSetSemiring.inter_mem _ A.property _ B.property⟩

@[simp] theorem val_empty : S.empty.val = ∅ := rfl

@[simp] theorem val_inter (A B : S) : (S.inter A B).val = A.val ∩ B.val := rfl

/-- The least ring containing the semiring. -/
@[expose] def generatedRing : GeneralizedBooleanSubalgebra (Set α) :=
  S.isSetSemiring.supClosureSubalgebra

theorem generatedRing_le_iff (R : GeneralizedBooleanSubalgebra (Set α)) :
    S.generatedRing ≤ R ↔ S.carrier ⊆ R :=
  S.isSetSemiring.supClosureSubalgebra_le_iff R

theorem mem_generatedRing_iff :
    s ∈ S.generatedRing ↔ ∃ P : Finpartition s, ↑P.parts ⊆ S.carrier :=
  S.isSetSemiring.mem_supClosure_iff

/-- Regard a semiring member as a member of its generated ring. -/
@[expose] def inclusion (A : S) : S.generatedRing := ⟨A.val, subset_supClosure A.property⟩

@[simp] theorem val_inclusion (A : S) : (S.inclusion A).val = A.val := rfl

@[simp] theorem inclusion_empty : S.inclusion S.empty = ⊥ := rfl

@[simp] theorem inclusion_inter (A B : S) :
    S.inclusion (S.inter A B) = S.inclusion A ⊓ S.inclusion B := rfl

theorem exists_finpartition_sdiff (A B : S) :
    ∃ P : Finpartition (A.val \ B.val), ↑P.parts ⊆ S.carrier :=
  S.isSetSemiring.exists_finpartition_sdiff A.property B.property

end SemiringOfSets

end MeasureTheory

namespace GeneralizedBooleanSubalgebra

open MeasureTheory

variable {α ι : Type*} (R : GeneralizedBooleanSubalgebra (Set α))

/-- Forget union and difference closure without changing the members. -/
@[expose] def toSemiringOfSets : SemiringOfSets α :=
  ⟨R, R.isSetRing.isSetSemiring⟩

@[simp] theorem toSemiringOfSets_empty : R.toSemiringOfSets.empty = (⊥ : R) := rfl

@[simp] theorem toSemiringOfSets_inter (A B : R) : R.toSemiringOfSets.inter A B = A ⊓ B := rfl

@[simp] theorem generatedRing_toSemiringOfSets : R.toSemiringOfSets.generatedRing = R := by
  refine le_antisymm ((R.toSemiringOfSets.generatedRing_le_iff R).mpr Subset.rfl) ?_
  exact subset_supClosure

@[simp] theorem val_finsetSup (I : Finset ι) (A : ι → R) :
    (I.sup A).val = ⋃ i ∈ I, (A i).val :=
  (Finset.apply_sup_eq_sup_comp Subtype.val (fun _ _ ↦ rfl) rfl).trans
    (Finset.sup_set_eq_biUnion _ _)

/-- Realize `Finset.inf'` as intersection. Nonemptiness matters because the ambient
whole space need not belong to the ring. -/
@[simp] theorem val_finsetInf' (I : Finset ι) (hI : I.Nonempty) (A : ι → R) :
    (I.inf' hI A).val = ⋂ i ∈ I, (A i).val := by
  rw [Finset.apply_inf'_eq_inf'_comp hI Subtype.val (fun _ _ ↦ rfl),
    Finset.inf'_eq_inf, Finset.inf_set_eq_iInter]
  rfl

end GeneralizedBooleanSubalgebra

namespace MeasureTheory.SemiringOfSets

variable {α : Type*} (S : SemiringOfSets α)

theorem exists_finpartition_sdiff_sUnion (A : S) (I : Finset S) :
    ∃ P : Finpartition (A.val \ ⋃ B ∈ I, B.val), ↑P.parts ⊆ S.carrier := by
  rw [← S.mem_generatedRing_iff, ← show (I.sup S.inclusion).val = ⋃ B ∈ I, B.val from
    S.generatedRing.val_finsetSup I S.inclusion]
  exact (S.inclusion A \ I.sup S.inclusion).property

end MeasureTheory.SemiringOfSets
