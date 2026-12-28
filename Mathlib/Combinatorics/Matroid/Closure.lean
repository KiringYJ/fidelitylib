/-
Copyright (c) 2024 Peter Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Nelson
-/
module

public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Order.Closure
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Matroid Closure

A flat (`IsFlat`) of a matroid `M` is a combinatorial analogue of a subspace of a vector space,
and is defined to be a subset `F` of the ground set of `M` such that for each basis
`I` for `F`, every set having `I` as a basis is contained in `F`.

The *closure* of a set `X` in a matroid `M` is the intersection of all flats of `M` containing `X`.
This is a combinatorial analogue of the linear span of a set of vectors.

For `M : Matroid α`, the operator `M.closure` acts on the lattice `Iic M.E`.
Lift a set with `⟨X, hX⟩` when `hX : X ⊆ M.E`. Its closure is again grounded, so
iteration and lattice operations retain the same domain. The ambient predicate
`M.IsFlat` characterizes the fixed points. A spanning set is a grounded set whose
closure is the whole ground.

## Naming conventions

In lemma names, the words `spanning` and `isFlat` are used as suffixes,
for instance we have `ground_spanning` rather than `spanning_ground`.
-/

@[expose] public section

assert_not_exists Field

open Set
namespace Matroid

variable {ι α : Type*} {M : Matroid α} {F X Y : Set α} {e f : α}

section IsFlat

/-- A flat is a maximal set having a given basis -/
@[mk_iff]
structure IsFlat (M : Matroid α) (F : Set α) : Prop where
  subset_of_isBasis_of_isBasis : ∀ ⦃I X⦄, M.IsBasis I F → M.IsBasis I X → X ⊆ F
  subset_ground : F ⊆ M.E

attribute [aesop unsafe 20% (rule_sets := [Matroid])] IsFlat.subset_ground

@[simp] lemma ground_isFlat (M : Matroid α) : M.IsFlat M.E :=
  ⟨fun _ _ _ ↦ IsBasis.subset_ground, Subset.rfl⟩

lemma IsFlat.iInter {ι : Type*} [Nonempty ι] {Fs : ι → Set α}
    (hFs : ∀ i, M.IsFlat (Fs i)) : M.IsFlat (⋂ i, Fs i) := by
  refine ⟨fun I X hI hIX ↦ subset_iInter fun i ↦ ?_,
    (iInter_subset _ (Classical.arbitrary _)).trans (hFs _).subset_ground⟩
  obtain ⟨J, hIJ, hJ⟩ := hI.indep.subset_isBasis_of_subset (hI.subset.trans (iInter_subset _ i))
  refine subset_union_right.trans ((hFs i).1 (X := Fs i ∪ X) hIJ ?_)
  convert! hIJ.isBasis_union (hIX.isBasis_union_of_subset hIJ.indep hJ) using 1
  rw [← union_assoc, union_eq_self_of_subset_right hIJ.subset]

/-- The property of being a flat gives rise to a `ClosureOperator` on the subsets of `M.E`,
in which the `IsClosed` sets correspond to flats.
(We can't define such an operator on all of `Set α`,
since this would incorrectly force `univ` to always be a flat.) -/
def closure (M : Matroid α) : ClosureOperator (Iic M.E) :=
  ClosureOperator.ofCompletePred (fun F ↦ M.IsFlat F.1) fun s hs ↦ by
    obtain (rfl | hne) := s.eq_empty_or_nonempty
    · simp
    have _ := hne.coe_sort
    convert! IsFlat.iInter (M := M) (Fs := fun (F : s) ↦ F.1.1) (fun F ↦ hs F.1 F.2)
    ext
    aesop

lemma isFlat_iff_isClosed : M.IsFlat F ↔ ∃ h : F ⊆ M.E, M.closure.IsClosed ⟨F, h⟩ := by
  simpa [closure] using IsFlat.subset_ground

lemma isClosed_iff_isFlat {F : Iic M.E} : M.closure.IsClosed F ↔ M.IsFlat F := by
  simp [closure]

end IsFlat

section Closure

variable {X Y : Iic M.E}

/-- The least flat containing a grounded subset, realized in the ambient set. -/
lemma closure_def (M : Matroid α) (X : Iic M.E) :
    (M.closure X).val = ⋂₀ {F | M.IsFlat F ∧ X.val ⊆ F} := by
  refine subset_antisymm (subset_sInter fun F hF ↦ ?_) ?_
  · have h : M.closure.IsClosed ⟨F, hF.1.subset_ground⟩ := isClosed_iff_isFlat.mpr hF.1
    exact (M.closure.monotone (show X ≤ ⟨F, hF.1.subset_ground⟩ from hF.2)).trans_eq
      h.closure_eq
  · exact sInter_subset_of_mem ⟨isClosed_iff_isFlat.mp (M.closure.isClosed_closure X),
      M.closure.le_closure X⟩

@[aesop unsafe 10% (rule_sets := [Matroid])]
lemma closure_subset_ground (M : Matroid α) (X : Iic M.E) : (M.closure X).val ⊆ M.E :=
  (M.closure X).property

@[simp] lemma ground_subset_closure_iff : M.E ⊆ (M.closure X).val ↔ (M.closure X).val = M.E := by
  simp [M.closure_subset_ground X, subset_antisymm_iff]

lemma mem_closure_iff_forall_mem_isFlat (X : Iic M.E) :
    e ∈ (M.closure X).val ↔ ∀ F, M.IsFlat F → X.val ⊆ F → e ∈ F := by
  simp_rw [M.closure_def X, mem_sInter, mem_ofPred, and_imp]

lemma subset_closure_iff_forall_subset_isFlat (X : Iic M.E) :
    F ⊆ (M.closure X).val ↔ ∀ Y, M.IsFlat Y → X.val ⊆ Y → F ⊆ Y := by
  simp_rw [M.closure_def X, subset_sInter_iff, mem_ofPred, and_imp]

lemma subset_closure (M : Matroid α) (X : Iic M.E) : X.val ⊆ (M.closure X).val :=
  M.closure.le_closure X

lemma isFlat_iff_closure_eq : M.IsFlat X.val ↔ M.closure X = X :=
  isClosed_iff_isFlat.symm.trans M.closure.isClosed_iff

lemma IsFlat.closure (hF : M.IsFlat F) : (M.closure ⟨F, hF.subset_ground⟩).val = F :=
  congrArg Subtype.val ((isFlat_iff_closure_eq (X := ⟨F, hF.subset_ground⟩)).mp hF)

@[simp] lemma isFlat_closure (X : Iic M.E) : M.IsFlat (M.closure X).val :=
  isClosed_iff_isFlat.mp (M.closure.isClosed_closure X)

lemma closure_ground (M : Matroid α) : (M.closure ⊤).val = M.E :=
  congrArg Subtype.val M.closure.closure_top

lemma closure_subset_closure (M : Matroid α) {X Y : Iic M.E} (h : X.val ⊆ Y.val) :
    (M.closure X).val ⊆ (M.closure Y).val :=
  M.closure.monotone (show X ≤ Y from h)

lemma closure_closure (M : Matroid α) (X : Iic M.E) :
    (M.closure (M.closure X)).val = (M.closure X).val :=
  congrArg Subtype.val (M.closure.idempotent X)

lemma closure_subset_closure_of_subset_closure (hXY : X.val ⊆ (M.closure Y).val) :
    (M.closure X).val ⊆ (M.closure Y).val :=
  (M.closure_subset_closure hXY).trans_eq (M.closure_closure Y)

lemma closure_subset_closure_iff_subset_closure :
    (M.closure X).val ⊆ (M.closure Y).val ↔ X.val ⊆ (M.closure Y).val :=
  ⟨(M.subset_closure X).trans, closure_subset_closure_of_subset_closure⟩

lemma subset_closure_of_subset (M : Matroid α) {Y : Iic M.E} (hXY : F ⊆ Y.val) :
    F ⊆ (M.closure Y).val :=
  hXY.trans (M.subset_closure Y)

lemma exists_of_closure_ssubset (hXY : (M.closure X).val ⊂ (M.closure Y).val) :
    ∃ e ∈ Y.val, e ∉ (M.closure X).val := by
  by_contra! hcon
  exact hXY.not_subset (M.closure_subset_closure_of_subset_closure (X := Y) hcon)

lemma mem_closure_of_mem (M : Matroid α) {X : Iic M.E} (h : e ∈ X.val) :
    e ∈ (M.closure X).val :=
  (M.subset_closure X) h

lemma notMem_of_mem_sdiff_closure (he : e ∈ M.E \ (M.closure X).val) : e ∉ X.val :=
  fun heX ↦ he.2 <| M.subset_closure X heX

@[aesop unsafe 10% (rule_sets := [Matroid])]
lemma mem_ground_of_mem_closure (he : e ∈ (M.closure X).val) : e ∈ M.E :=
  (M.closure_subset_ground _) he

@[simp] lemma closure_union_closure_left_eq (M : Matroid α) (X Y : Iic M.E) :
    (M.closure ⟨(M.closure X).val ∪ Y.val,
      union_subset (M.closure X).property Y.property⟩).val =
    (M.closure ⟨X.val ∪ Y.val,
      union_subset X.property Y.property⟩).val :=
  congrArg Subtype.val (M.closure.closure_sup_closure_left X Y)

@[simp] lemma closure_union_closure_right_eq (M : Matroid α) (X Y : Iic M.E) :
    (M.closure ⟨X.val ∪ (M.closure Y).val,
      union_subset X.property (M.closure Y).property⟩).val =
    (M.closure ⟨X.val ∪ Y.val,
      union_subset X.property Y.property⟩).val :=
  congrArg Subtype.val (M.closure.closure_sup_closure_right X Y)

lemma closure_closure_union_closure_eq_closure_union (M : Matroid α) (X Y : Iic M.E) :
    (M.closure ⟨(M.closure X).val ∪ (M.closure Y).val,
      union_subset (M.closure X).property (M.closure Y).property⟩).val =
    (M.closure ⟨X.val ∪ Y.val,
      union_subset X.property Y.property⟩).val :=
  congrArg Subtype.val (M.closure.closure_sup_closure X Y)

lemma closure_union_congr_left {X' : Iic M.E}
    (h : (M.closure X).val = (M.closure X').val) :
    (M.closure ⟨X.val ∪ Y.val,
      union_subset X.property Y.property⟩).val =
    (M.closure ⟨X'.val ∪ Y.val,
      union_subset X'.property Y.property⟩).val := by
  change (M.closure (X ⊔ Y)).val = (M.closure (X' ⊔ Y)).val
  rw [← M.closure.closure_sup_closure_left X Y, show M.closure X = M.closure X' from
    Subtype.ext h, M.closure.closure_sup_closure_left]

lemma closure_union_congr_right {Y' : Iic M.E}
    (h : (M.closure Y).val = (M.closure Y').val) :
    (M.closure ⟨X.val ∪ Y.val,
      union_subset X.property Y.property⟩).val =
    (M.closure ⟨X.val ∪ Y'.val,
      union_subset X.property Y'.property⟩).val := by
  change (M.closure (X ⊔ Y)).val = (M.closure (X ⊔ Y')).val
  rw [← M.closure.closure_sup_closure_right X Y, show M.closure Y = M.closure Y' from
    Subtype.ext h, M.closure.closure_sup_closure_right]

@[simp] lemma closure_insert_closure_eq_closure_insert (M : Matroid α) (e : α) (X : Iic M.E)
    (he : e ∈ M.E) :
    (M.closure ⟨insert e (M.closure X).val, insert_subset he (M.closure X).property⟩).val =
      (M.closure ⟨insert e X.val, insert_subset he X.property⟩).val :=
  congrArg Subtype.val (M.closure.closure_sup_closure_right
    ⟨{e}, singleton_subset_iff.mpr he⟩ X)

lemma closure_insert_congr_right (h : (M.closure X).val = (M.closure Y).val) (he : e ∈ M.E) :
    (M.closure ⟨insert e X.val, insert_subset he X.property⟩).val =
      (M.closure ⟨insert e Y.val, insert_subset he Y.property⟩).val :=
  closure_union_congr_right (X := ⟨{e}, singleton_subset_iff.mpr he⟩) h

@[simp] lemma closure_union_closure_empty_eq (M : Matroid α) (X : Iic M.E) :
    (M.closure X).val ∪ (M.closure ⊥).val = (M.closure X).val :=
  union_eq_self_of_subset_right (M.closure.monotone (bot_le : ⊥ ≤ X))

@[simp] lemma closure_empty_union_closure_eq (M : Matroid α) (X : Iic M.E) :
    (M.closure ⊥).val ∪ (M.closure X).val = (M.closure X).val := by
  rw [union_comm, closure_union_closure_empty_eq]

lemma closure_insert_eq_of_mem_closure (he : e ∈ (M.closure X).val) :
    (M.closure ⟨insert e X.val, insert_subset (mem_ground_of_mem_closure he) X.property⟩).val =
      (M.closure X).val := by
  rw [← M.closure_insert_closure_eq_closure_insert _ _ (mem_ground_of_mem_closure he)]
  exact (congrArg (fun Z ↦ (M.closure Z).val) (Subtype.ext (insert_eq_of_mem he))).trans
    (M.closure_closure X)

lemma mem_closure_self (M : Matroid α) (e : α) (he : e ∈ M.E) :
    e ∈ (M.closure ⟨{e}, singleton_subset_iff.mpr he⟩).val :=
  M.subset_closure _ (mem_singleton e)

lemma closure_iSup_congr (Xs Ys : ι → Iic M.E)
    (h : ∀ i, M.closure (Xs i) = M.closure (Ys i)) :
    M.closure (⨆ i, Xs i) = M.closure (⨆ i, Ys i) := by
  rw [← M.closure.closure_iSup_closure Xs, ← M.closure.closure_iSup_closure Ys]
  exact congrArg M.closure (iSup_congr h)

lemma closure_biSup_congr (M : Matroid α) (Xs Ys : ι → Iic M.E) (A : Set ι)
    (h : ∀ i ∈ A, M.closure (Xs i) = M.closure (Ys i)) :
    M.closure (⨆ i ∈ A, Xs i) = M.closure (⨆ i ∈ A, Ys i) := by
  rw [← M.closure.closure_iSup₂_closure (fun i (_ : i ∈ A) ↦ Xs i),
    ← M.closure.closure_iSup₂_closure (fun i (_ : i ∈ A) ↦ Ys i)]
  exact congrArg M.closure (iSup_congr fun i ↦ iSup_congr (h i))

end Closure

section Indep

variable {ι : Sort*} {I J B : Set α} {x : α}

lemma Indep.closure_eq_setOfPred_isBasis_insert (hI : M.Indep I) :
    (M.closure ⟨I, hI.subset_ground⟩).val = {x | M.IsBasis I (insert x I)} := by
  set F := {x | M.IsBasis I (insert x I)}
  have hIF : M.IsBasis I F := hI.isBasis_setOfPred_insert_isBasis
  have hF : M.IsFlat F := by
    refine ⟨fun J X hJF hJX e heX ↦ show M.IsBasis _ _ from ?_, hIF.subset_ground⟩
    exact (hIF.isBasis_of_isBasis_of_subset_of_subset (hJX.isBasis_union hJF) hJF.subset
      (hIF.subset.trans subset_union_right)).isBasis_subset (subset_insert _ _)
      (insert_subset (Or.inl heX) (hIF.subset.trans subset_union_right))
  rw [subset_antisymm_iff, closure_def, subset_sInter_iff, and_iff_right (sInter_subset_of_mem _)]
  · rintro F' ⟨hF', hIF'⟩ e (he : M.IsBasis I (insert e I))
    obtain ⟨J, hJ, hIJ⟩ := hI.subset_isBasis_of_subset hIF' hF'.2
    exact (hF'.1 hJ (he.isBasis_union_of_subset hJ.indep hIJ)) (Or.inr (mem_insert _ _))
  exact ⟨hF, hIF.subset⟩

lemma Indep.insert_isBasis_iff_mem_closure (hI : M.Indep I) :
    M.IsBasis I (insert e I) ↔ e ∈ (M.closure ⟨I, hI.subset_ground⟩).val := by
  rw [hI.closure_eq_setOfPred_isBasis_insert, mem_ofPred]

lemma Indep.isBasis_closure (hI : M.Indep I) :
    M.IsBasis I (M.closure ⟨I, hI.subset_ground⟩).val := by
  rw [hI.closure_eq_setOfPred_isBasis_insert]; exact hI.isBasis_setOfPred_insert_isBasis

lemma IsBasis.closure_eq_closure (h : M.IsBasis I X) :
    (M.closure ⟨I, h.indep.subset_ground⟩).val = (M.closure ⟨X, h.subset_ground⟩).val := by
  refine subset_antisymm (M.closure_subset_closure h.subset) ?_
  apply M.closure_subset_closure_of_subset_closure
  rw [h.indep.closure_eq_setOfPred_isBasis_insert]
  exact fun e he ↦ h.isBasis_subset (subset_insert _ _) (insert_subset he h.subset)

lemma IsBasis.closure_eq_right {X : Iic M.E} (h : M.IsBasis I (M.closure X).val) :
    (M.closure ⟨I, h.indep.subset_ground⟩).val = (M.closure X).val :=
  h.closure_eq_closure.trans (congrArg Subtype.val (M.closure.idempotent X))

lemma IsBasis'.closure_eq_closure (h : M.IsBasis' I X) :
    (M.closure ⟨I, h.indep.subset_ground⟩).val =
      (M.closure ⟨X ∩ M.E, inter_subset_right⟩).val :=
  h.isBasis_inter_ground.closure_eq_closure

lemma IsBasis.subset_closure (h : M.IsBasis I X) :
    X ⊆ (M.closure ⟨I, h.indep.subset_ground⟩).val := by
  rw [h.closure_eq_closure]
  exact M.subset_closure ⟨X, h.subset_ground⟩

lemma IsBasis'.isBasis_closure_right (h : M.IsBasis' I X) :
    M.IsBasis I (M.closure ⟨X ∩ M.E, inter_subset_right⟩).val := by
  rw [← h.closure_eq_closure]
  exact h.indep.isBasis_closure

lemma IsBasis.isBasis_closure_right (h : M.IsBasis I X) :
    M.IsBasis I (M.closure ⟨X, h.subset_ground⟩).val := by
  rw [← h.closure_eq_closure]
  exact h.indep.isBasis_closure

lemma Indep.mem_closure_iff (hI : M.Indep I) :
    x ∈ (M.closure ⟨I, hI.subset_ground⟩).val ↔ M.Dep (insert x I) ∨ x ∈ I := by
  rwa [hI.closure_eq_setOfPred_isBasis_insert, mem_ofPred, isBasis_insert_iff]

lemma Indep.mem_closure_iff' (hI : M.Indep I) :
    x ∈ (M.closure ⟨I, hI.subset_ground⟩).val ↔ x ∈ M.E ∧ (M.Indep (insert x I) → x ∈ I) := by
  rw [hI.mem_closure_iff, dep_iff, insert_subset_iff, and_iff_left hI.subset_ground,
    imp_iff_not_or]
  have := hI.subset_ground
  aesop

lemma Indep.insert_dep_iff (hI : M.Indep I) :
    M.Dep (insert e I) ↔ e ∈ (M.closure ⟨I, hI.subset_ground⟩).val \ I := by
  rw [mem_sdiff, hI.mem_closure_iff, or_and_right, and_not_self_iff, or_false,
    iff_self_and, imp_not_comm]
  intro heI; rw [insert_eq_of_mem heI]; exact hI.not_dep

lemma Indep.mem_closure_iff_of_notMem (hI : M.Indep I) (heI : e ∉ I) :
    e ∈ (M.closure ⟨I, hI.subset_ground⟩).val ↔ M.Dep (insert e I) := by
  rw [hI.insert_dep_iff, mem_sdiff, and_iff_left heI]

lemma Indep.notMem_closure_iff (hI : M.Indep I) (he : e ∈ M.E := by aesop_mat) :
    e ∉ (M.closure ⟨I, hI.subset_ground⟩).val ↔ M.Indep (insert e I) ∧ e ∉ I := by
  rw [hI.mem_closure_iff, dep_iff, insert_subset_iff, and_iff_right he,
    and_iff_left hI.subset_ground]; tauto

lemma Indep.notMem_closure_iff_of_notMem (hI : M.Indep I) (heI : e ∉ I)
    (he : e ∈ M.E := by aesop_mat) :
    e ∉ (M.closure ⟨I, hI.subset_ground⟩).val ↔ M.Indep (insert e I) := by
  rw [hI.notMem_closure_iff, and_iff_left heI]

lemma Indep.insert_indep_iff_of_notMem (hI : M.Indep I) (heI : e ∉ I) :
    M.Indep (insert e I) ↔ e ∈ M.E \ (M.closure ⟨I, hI.subset_ground⟩).val := by
  rw [mem_sdiff, hI.mem_closure_iff_of_notMem heI, dep_iff, not_and, not_imp_not, insert_subset_iff,
    and_iff_left hI.subset_ground]
  exact ⟨fun h ↦ ⟨h.subset_ground (mem_insert e I), fun _ ↦ h⟩, fun h ↦ h.2 h.1⟩

lemma Indep.insert_indep_iff (hI : M.Indep I) :
    M.Indep (insert e I) ↔ e ∈ M.E \ (M.closure ⟨I, hI.subset_ground⟩).val ∨ e ∈ I := by
  obtain (h | h) := em (e ∈ I)
  · simp_rw [insert_eq_of_mem h, iff_true_intro hI, true_iff, iff_true_intro h, or_true]
  rw [hI.insert_indep_iff_of_notMem h, or_iff_left h]

lemma insert_indep_iff : M.Indep (insert e I) ↔
    ∃ hI : M.Indep I, e ∉ I → e ∈ M.E \ (M.closure ⟨I, hI.subset_ground⟩).val := by
  constructor
  · intro h
    have hI := h.subset (subset_insert e I)
    exact ⟨hI, fun he ↦ (hI.insert_indep_iff_of_notMem he).mp h⟩
  rintro ⟨hI, h⟩
  exact hI.insert_indep_iff.mpr (or_iff_not_imp_right.mpr h)

/-- This can be used for rewriting if the LHS is inside a binder and it is unknown
whether `f = e`. -/
lemma Indep.insert_sdiff_indep_iff (hI : M.Indep (I \ {e})) (heI : e ∈ I) :
    M.Indep (insert f I \ {e}) ↔ f ∈ M.E \ (M.closure ⟨I \ {e}, hI.subset_ground⟩).val ∨ f ∈ I := by
  obtain rfl | hne := eq_or_ne e f
  · simp [hI, heI]
  rw [← insert_sdiff_singleton_comm hne.symm, hI.insert_indep_iff, mem_sdiff_singleton,
    and_iff_left hne.symm]

lemma Indep.isBasis_of_subset_of_subset_closure (hI : M.Indep I) (hIX : I ⊆ X)
    (hXI : X ⊆ (M.closure ⟨I, hI.subset_ground⟩).val) : M.IsBasis I X :=
  hI.isBasis_closure.isBasis_subset hIX hXI

lemma isBasis_iff_indep_subset_closure : M.IsBasis I X ↔
    ∃ hI : M.Indep I, I ⊆ X ∧ X ⊆ (M.closure ⟨I, hI.subset_ground⟩).val :=
  ⟨fun h ↦ ⟨h.indep, h.subset, h.subset_closure⟩,
    fun ⟨hI, hIX, hXI⟩ ↦ hI.isBasis_of_subset_of_subset_closure hIX hXI⟩

lemma Indep.isBase_of_ground_subset_closure (hI : M.Indep I)
    (h : M.E ⊆ (M.closure ⟨I, hI.subset_ground⟩).val) :
    M.IsBase I := by
  rw [← isBasis_ground_iff]; exact hI.isBasis_of_subset_of_subset_closure hI.subset_ground h

lemma IsBase.closure_eq (hB : M.IsBase B) : (M.closure ⟨B, hB.subset_ground⟩).val = M.E :=
  (M.closure ⟨B, hB.subset_ground⟩).property.antisymm hB.isBasis_ground.subset_closure

lemma IsBase.closure_of_superset {X : Iic M.E} (hB : M.IsBase B) (hBX : B ⊆ X.val) :
    (M.closure X).val = M.E :=
  (M.closure X).property.antisymm (hB.closure_eq.symm.subset.trans
    (M.closure_subset_closure (X := ⟨B, hB.subset_ground⟩) (Y := X) hBX))

lemma isBase_iff_indep_closure_eq : M.IsBase B ↔
    ∃ hB : M.Indep B, (M.closure ⟨B, hB.subset_ground⟩).val = M.E :=
  ⟨fun h ↦ ⟨h.indep, h.closure_eq⟩,
    fun ⟨hB, heq⟩ ↦ hB.isBase_of_ground_subset_closure heq.symm.subset⟩

lemma IsBase.exchange_base_of_notMem_closure (hB : M.IsBase B) (he : e ∈ B)
    (hf : f ∉ (M.closure ⟨B \ {e}, sdiff_subset.trans hB.subset_ground⟩).val)
    (hfE : f ∈ M.E := by aesop_mat) :
    M.IsBase (insert f (B \ {e})) := by
  obtain rfl | hne := eq_or_ne f e
  · simpa [he]
  have ⟨hi, hfB⟩ : M.Indep (insert f (B \ {e})) ∧ f ∉ B := by
    simpa [(hB.indep.sdiff _).notMem_closure_iff, hne] using hf
  exact hB.exchange_isBase_of_indep hfB hi

lemma Indep.isBase_iff_ground_subset_closure (hI : M.Indep I) :
    M.IsBase I ↔ M.E ⊆ (M.closure ⟨I, hI.subset_ground⟩).val :=
  ⟨fun h ↦ h.closure_eq.symm.subset, hI.isBase_of_ground_subset_closure⟩

lemma Indep.closure_inter_eq_self_of_subset (hI : M.Indep I) (hJI : J ⊆ I) :
    (M.closure ⟨J, hJI.trans hI.subset_ground⟩).val ∩ I = J := by
  have hJ := hI.subset hJI
  rw [subset_antisymm_iff, and_iff_left (subset_inter (M.subset_closure ⟨J, hJ.subset_ground⟩) hJI)]
  rintro e ⟨heJ, heI⟩
  exact hJ.isBasis_closure.mem_of_insert_indep heJ (hI.subset (insert_subset heI hJI))

/-- For a nonempty collection of subsets of a given independent set,
the closure of the intersection is the intersection of the closure. -/
lemma Indep.closure_sInter_eq_biInter_closure_of_forall_subset {Js : Set (Set α)} (hI : M.Indep I)
    (hne : Js.Nonempty) (hIs : ∀ J ∈ Js, J ⊆ I) :
    (M.closure ⟨⋂₀ Js, (sInter_subset_of_mem hne.some_mem).trans
      ((hIs _ hne.some_mem).trans hI.subset_ground)⟩).val =
      ⋂ J, ⋂ hJ : J ∈ Js, (M.closure ⟨J, (hIs _ hJ).trans hI.subset_ground⟩).val := by
  rw [subset_antisymm_iff, subset_iInter₂_iff]
  have hiX : ⋂₀ Js ⊆ I := (sInter_subset_of_mem hne.some_mem).trans (hIs _ hne.some_mem)
  have hiI := hI.subset hiX
  refine ⟨ fun X hX ↦ M.closure_subset_closure (sInter_subset_of_mem hX),
    fun e he ↦ by_contra fun he' ↦ ?_⟩
  rw [mem_iInter₂] at he
  have heEI : e ∈ M.E \ I := by
    refine ⟨(M.closure ⟨hne.some, (hIs _ hne.some_mem).trans hI.subset_ground⟩).property
      (he _ hne.some_mem), fun heI ↦ he' ?_⟩
    refine M.subset_closure ⟨⋂₀ Js, hiI.subset_ground⟩ (fun X hX' ↦ ?_)
    rw [← hI.closure_inter_eq_self_of_subset (hIs X hX')]
    exact ⟨he X hX', heI⟩
  rw [hiI.notMem_closure_iff_of_notMem (notMem_subset hiX heEI.2)] at he'
  obtain ⟨J, hJI, heJ⟩ := he'.subset_isBasis_of_subset (insert_subset_insert hiX)
    (insert_subset heEI.1 hI.subset_ground)
  have hIb : M.IsBasis I (insert e I) := by
    rw [hI.insert_isBasis_iff_mem_closure]
    exact M.closure_subset_closure (X := ⟨_, (hIs _ hne.some_mem).trans hI.subset_ground⟩)
      (Y := ⟨I, hI.subset_ground⟩) (hIs _ hne.some_mem) (he _ hne.some_mem)
  obtain ⟨f, hfIJ, hfb⟩ := hJI.exchange hIb ⟨heJ (mem_insert e _), heEI.2⟩
  obtain rfl := hI.eq_of_isBasis (hfb.isBasis_subset (insert_subset hfIJ.1
    (by (rw [sdiff_subset_iff, singleton_union]; exact hJI.subset))) (subset_insert _ _))
  refine hfIJ.2 (heJ (mem_insert_of_mem _ fun X hX' ↦ by_contra fun hfX ↦ ?_))
  obtain (hd | heX) := ((hI.subset (hIs X hX')).mem_closure_iff).mp (he _ hX')
  · refine (hJI.indep.subset (insert_subset (heJ (mem_insert _ _)) ?_)).not_dep hd
    specialize hIs _ hX'
    rw [← singleton_union, ← sdiff_subset_iff, sdiff_singleton_eq_self hfX] at hIs
    exact hIs.trans sdiff_subset
  exact heEI.2 (hIs _ hX' heX)

lemma closure_iInter_eq_iInter_closure_of_iUnion_indep [Nonempty ι] (Is : ι → Set α)
    (h : M.Indep (⋃ i, Is i)) :
    (M.closure ⟨⋂ i, Is i, (iInter_subset _ (Classical.arbitrary ι)).trans
      ((subset_iUnion Is _).trans h.subset_ground)⟩).val =
      ⋂ i, (M.closure ⟨Is i, (subset_iUnion Is i).trans h.subset_ground⟩).val := by
  have h' := h.closure_sInter_eq_biInter_closure_of_forall_subset (range_nonempty Is)
    (by simp [subset_iUnion])
  simp only [sInter_range] at h'
  refine h'.trans ?_
  ext e
  simp only [mem_iInter]
  exact ⟨fun he i ↦ he _ (mem_range_self i), fun he J ⟨i, hi⟩ ↦ by subst J; exact he i⟩

lemma closure_sInter_eq_biInter_closure_of_sUnion_indep (Is : Set (Set α)) (hIs : Is.Nonempty)
    (h : M.Indep (⋃₀ Is)) :
    (M.closure ⟨⋂₀ Is, (sInter_subset_of_mem hIs.some_mem).trans
      ((subset_sUnion_of_mem hIs.some_mem).trans h.subset_ground)⟩).val =
      ⋂ I, ⋂ hi : I ∈ Is, (M.closure ⟨I, (subset_sUnion_of_mem hi).trans h.subset_ground⟩).val :=
  h.closure_sInter_eq_biInter_closure_of_forall_subset hIs (fun _ ↦ subset_sUnion_of_mem)

lemma closure_biInter_eq_biInter_closure_of_biUnion_indep {ι : Type*} {A : Set ι} (hA : A.Nonempty)
    {I : ι → Set α} (h : M.Indep (⋃ i ∈ A, I i)) :
    (M.closure ⟨⋂ i ∈ A, I i, (biInter_subset_of_mem hA.some_mem).trans
      ((subset_biUnion_of_mem hA.some_mem).trans h.subset_ground)⟩).val =
      ⋂ i, ⋂ hi : i ∈ A,
        (M.closure ⟨I i, (subset_biUnion_of_mem hi).trans h.subset_ground⟩).val := by
  have := hA.coe_sort
  have h' := closure_iInter_eq_iInter_closure_of_iUnion_indep (M := M)
    (Is := fun i : A ↦ I i) (by simpa)
  simpa only [iInter_subtype] using h'

lemma Indep.closure_iInter_eq_biInter_closure_of_forall_subset [Nonempty ι] {Js : ι → Set α}
    (hI : M.Indep I) (hJs : ∀ i, Js i ⊆ I) :
    (M.closure ⟨⋂ i, Js i, (iInter_subset _ (Classical.arbitrary ι)).trans
      ((hJs _).trans hI.subset_ground)⟩).val =
      ⋂ i, (M.closure ⟨Js i, (hJs i).trans hI.subset_ground⟩).val :=
  closure_iInter_eq_iInter_closure_of_iUnion_indep _ (hI.subset <| by simpa)

lemma Indep.closure_inter_eq_inter_closure (h : M.Indep (I ∪ J)) :
    (M.closure ⟨I ∩ J, inter_subset_left.trans (subset_union_left.trans h.subset_ground)⟩).val =
      (M.closure ⟨I, subset_union_left.trans h.subset_ground⟩).val ∩
        (M.closure ⟨J, subset_union_right.trans h.subset_ground⟩).val := by
  have h' := h.closure_sInter_eq_biInter_closure_of_forall_subset
    (show ({I, J} : Set (Set α)).Nonempty from ⟨I, by simp⟩) (by simp)
  simpa using h'

lemma Indep.inter_isBasis_biInter {ι : Type*} (hI : M.Indep I) {X : ι → Set α} {A : Set ι}
    (hA : A.Nonempty) (h : ∀ i ∈ A, M.IsBasis ((X i) ∩ I) (X i)) :
    M.IsBasis ((⋂ i ∈ A, X i) ∩ I) (⋂ i ∈ A, X i) := by
  refine (hI.inter_left _).isBasis_of_subset_of_subset_closure inter_subset_left ?_
  simp_rw [← biInter_inter hA,
  closure_biInter_eq_biInter_closure_of_biUnion_indep hA (I := fun i ↦ (X i) ∩ I)
      (hI.subset (by simp)), subset_iInter_iff]
  exact fun i hiA ↦ (biInter_subset_of_mem hiA).trans (h i hiA).subset_closure

lemma Indep.inter_isBasis_iInter [Nonempty ι] {X : ι → Set α} (hI : M.Indep I)
    (h : ∀ i, M.IsBasis ((X i) ∩ I) (X i)) : M.IsBasis ((⋂ i, X i) ∩ I) (⋂ i, X i) := by
  convert!
    hI.inter_isBasis_biInter (ι := PLift ι) univ_nonempty (X := fun i ↦ X i.down)
      (by simpa using fun (i : PLift ι) ↦ h i.down) <;>
  · simp only [mem_univ, iInter_true]
    exact (iInter_plift_down X).symm

lemma Indep.inter_isBasis_sInter {Xs : Set (Set α)} (hI : M.Indep I) (hXs : Xs.Nonempty)
    (h : ∀ X ∈ Xs, M.IsBasis (X ∩ I) X) : M.IsBasis (⋂₀ Xs ∩ I) (⋂₀ Xs) := by
  rw [sInter_eq_biInter]
  exact hI.inter_isBasis_biInter hXs h

lemma isBasis_iff_isBasis_closure_of_subset {X : Iic M.E} (hIX : I ⊆ X.val) :
    M.IsBasis I X.val ↔ M.IsBasis I (M.closure X).val :=
  ⟨fun h ↦ h.isBasis_closure_right, fun h ↦ h.isBasis_subset hIX (M.subset_closure X)⟩

lemma isBasis_iff_isBasis_closure_of_subset' (hIX : I ⊆ X) :
    M.IsBasis I X ↔ ∃ hX : X ⊆ M.E, M.IsBasis I (M.closure ⟨X, hX⟩).val :=
  ⟨fun h ↦ ⟨h.subset_ground, h.isBasis_closure_right⟩,
    fun ⟨hX, h⟩ ↦ h.isBasis_subset hIX (M.subset_closure ⟨X, hX⟩)⟩

lemma isBasis'_iff_isBasis_closure : M.IsBasis' I X ↔
    M.IsBasis I (M.closure ⟨X ∩ M.E, inter_subset_right⟩).val ∧ I ⊆ X := by
  rw [isBasis'_iff_isBasis_inter_ground]
  exact ⟨fun h ↦ ⟨h.isBasis_closure_right, h.subset.trans inter_subset_left⟩,
    fun h ↦ h.1.isBasis_subset (subset_inter h.2 h.1.indep.subset_ground)
      (M.subset_closure ⟨X ∩ M.E, inter_subset_right⟩)⟩

lemma exists_isBasis_inter_ground_isBasis_closure (M : Matroid α) (X : Set α) :
    ∃ I, M.IsBasis I (X ∩ M.E) ∧
      M.IsBasis I (M.closure ⟨X ∩ M.E, inter_subset_right⟩).val := by
  obtain ⟨I, hI⟩ := M.exists_isBasis (X ∩ M.E)
  exact ⟨_, hI, hI.isBasis_closure_right⟩

lemma IsBasis.isBasis_of_closure_eq_closure {Y : Iic M.E} (hI : M.IsBasis I X) (hY : I ⊆ Y.val)
    (h : (M.closure ⟨X, hI.subset_ground⟩).val = (M.closure Y).val) : M.IsBasis I Y.val := by
  refine hI.indep.isBasis_of_subset_of_subset_closure hY ?_
  rw [hI.closure_eq_closure, h]
  exact M.subset_closure Y

lemma isBasis_union_iff_indep_closure : M.IsBasis I (I ∪ X) ↔
    ∃ hI : M.Indep I, X ⊆ (M.closure ⟨I, hI.subset_ground⟩).val :=
  ⟨fun h ↦ ⟨h.indep, subset_union_right.trans h.subset_closure⟩, fun ⟨hI, hXI⟩ ↦
    hI.isBasis_closure.isBasis_subset subset_union_left
      (union_subset (M.subset_closure ⟨I, hI.subset_ground⟩) hXI)⟩

lemma isBasis_iff_indep_closure : M.IsBasis I X ↔
    ∃ hI : M.Indep I, X ⊆ (M.closure ⟨I, hI.subset_ground⟩).val ∧ I ⊆ X :=
  ⟨fun h ↦ ⟨h.indep, h.subset_closure, h.subset⟩, fun ⟨hI, hXI, hIX⟩ ↦
    hI.isBasis_of_subset_of_subset_closure hIX hXI⟩

lemma Indep.inter_isBasis_closure_iff_subset_closure_inter {X : Set α} (hI : M.Indep I) :
    M.IsBasis (X ∩ I) X ↔ X ⊆ (M.closure ⟨X ∩ I, inter_subset_right.trans hI.subset_ground⟩).val :=
  ⟨IsBasis.subset_closure, (hI.inter_left X).isBasis_of_subset_of_subset_closure inter_subset_left⟩

lemma IsBasis.closure_inter_isBasis_closure (h : M.IsBasis (X ∩ I) X) (hI : M.Indep I) :
    M.IsBasis ((M.closure ⟨X, h.subset_ground⟩).val ∩ I) (M.closure ⟨X, h.subset_ground⟩).val := by
  have heq : (M.closure ⟨X, h.subset_ground⟩).val ∩ I = X ∩ I := by
    rw [← h.closure_eq_closure]
    exact hI.closure_inter_eq_self_of_subset inter_subset_right
  rw [heq]
  exact h.isBasis_closure_right

lemma IsBasis.eq_of_closure_subset (hI : M.IsBasis I X) (hJI : J ⊆ I)
    (hJ : X ⊆ (M.closure ⟨J, hJI.trans hI.indep.subset_ground⟩).val) :
    J = I := by
  rw [← hI.indep.closure_inter_eq_self_of_subset hJI, inter_eq_self_of_subset_right]
  exact hI.subset.trans hJ

lemma IsBasis.insert_isBasis_insert_of_notMem_closure (hIX : M.IsBasis I X)
    (heI : e ∉ (M.closure ⟨I, hIX.indep.subset_ground⟩).val)
    (heE : e ∈ M.E := by aesop_mat) : M.IsBasis (insert e I) (insert e X) :=
  hIX.insert_isBasis_insert <| hIX.indep.insert_indep_iff.2 <| .inl ⟨heE, heI⟩

@[simp] lemma empty_isBasis_iff : M.IsBasis ∅ X ↔ X ⊆ (M.closure ⊥).val :=
  ⟨fun h ↦ h.subset_closure, M.empty_indep.isBasis_of_subset_of_subset_closure (empty_subset X)⟩

lemma indep_iff_forall_notMem_closure_sdiff (hI : I ⊆ M.E) :
    M.Indep I ↔ ∀ ⦃e⦄, e ∈ I → e ∉ (M.closure ⟨I \ {e}, sdiff_subset.trans hI⟩).val := by
  refine ⟨fun h e heI he ↦ ?_, fun h ↦ ?_⟩
  · exact ((h.closure_inter_eq_self_of_subset (J := I \ {e}) sdiff_subset).subset ⟨he, heI⟩).2 rfl
  obtain ⟨J, hJ⟩ := M.exists_isBasis I hI
  suffices I = J by rw [this]; exact hJ.indep
  refine hJ.subset.antisymm' fun e he ↦ by_contra fun heJ ↦ h he ?_
  exact M.closure_subset_closure (X := ⟨J, hJ.indep.subset_ground⟩)
    (Y := ⟨I \ {e}, sdiff_subset.trans hI⟩) (subset_sdiff_singleton hJ.subset heJ)
    (hJ.subset_closure he)

/-- An ambient set is independent if it is grounded and each element is outside
the closure of the remaining elements. -/
lemma indep_iff_forall_notMem_closure_sdiff' :
    M.Indep I ↔ ∃ hI : I ⊆ M.E, ∀ e ∈ I, e ∉ (M.closure ⟨I \ {e}, sdiff_subset.trans hI⟩).val :=
  ⟨fun h ↦ ⟨h.subset_ground, (indep_iff_forall_notMem_closure_sdiff h.subset_ground).mp h⟩,
    fun ⟨hI, h⟩ ↦ (indep_iff_forall_notMem_closure_sdiff hI).mpr h⟩

lemma Indep.notMem_closure_sdiff_of_mem (hI : M.Indep I) (he : e ∈ I) :
    e ∉ (M.closure ⟨I \ {e}, sdiff_subset.trans hI.subset_ground⟩).val :=
  (indep_iff_forall_notMem_closure_sdiff hI.subset_ground).mp hI he

lemma Indep.closure_insert_sdiff_eq_of_mem_closure (hI : M.Indep I)
    (hf : f ∈ (M.closure ⟨I, hI.subset_ground⟩).val)
    (he : e ∈ (M.closure ⟨insert f I \ {e},
      sdiff_subset.trans (insert_subset (mem_ground_of_mem_closure hf) hI.subset_ground)⟩).val) :
    (M.closure ⟨insert f I \ {e},
      sdiff_subset.trans (insert_subset (mem_ground_of_mem_closure hf) hI.subset_ground)⟩).val =
        (M.closure ⟨I, hI.subset_ground⟩).val := by
  apply subset_antisymm <;> apply closure_subset_closure_of_subset_closure
  · exact sdiff_subset.trans (insert_subset hf (M.subset_closure ⟨I, hI.subset_ground⟩))
  · intro a haI
    obtain rfl | ne := eq_or_ne a e
    · exact he
    · exact M.subset_closure _ ⟨.inr haI, ne⟩

lemma Indep.indep_insert_sdiff_of_mem_closure (hI : M.Indep I)
    (hfI : f ∈ (M.closure ⟨I, hI.subset_ground⟩).val)
    (he : e ∈ (M.closure ⟨insert f I \ {e},
      sdiff_subset.trans (insert_subset (mem_ground_of_mem_closure hfI) hI.subset_ground)⟩).val)
    (heI : e ∈ insert f I) : M.Indep (insert f I \ {e}) := by
  obtain rfl | heI := mem_insert_iff.mp heI
  · exact hI.subset (by simp)
  rw [Indep.insert_sdiff_indep_iff (hI.subset (sdiff_subset ..)) heI]
  refine .inl ⟨mem_ground_of_mem_closure hfI, fun h ↦ hI.notMem_closure_sdiff_of_mem heI ?_⟩
  apply Set.mem_of_mem_of_subset he
  apply closure_subset_closure_of_subset_closure
  rintro x ⟨rfl | hx, hne⟩
  · exact h
  · exact M.subset_closure _ ⟨hx, hne⟩

lemma IsBasis.isBasis_insert_sdiff_of_mem_closure (hB : M.IsBasis B X) (hfX : f ∈ X)
    (he : e ∈ (M.closure ⟨insert f B \ {e},
      sdiff_subset.trans (insert_subset (hB.subset_ground hfX) hB.indep.subset_ground)⟩).val)
    (heB : e ∈ insert f B) : M.IsBasis (insert f B \ {e}) X := by
  have hf := hB.subset_closure hfX
  exact (hB.indep.indep_insert_sdiff_of_mem_closure hf he heB).isBasis_of_subset_of_subset_closure
    (sdiff_subset.trans (insert_subset hfX hB.subset))
    (hB.subset_closure.trans_eq (hB.indep.closure_insert_sdiff_eq_of_mem_closure hf he).symm)

lemma IsBase.isBase_insert_sdiff_of_mem_closure (hB : M.IsBase B) (hf : f ∈ M.E)
    (he : e ∈ (M.closure ⟨insert f B \ {e},
      sdiff_subset.trans (insert_subset hf hB.subset_ground)⟩).val)
    (heB : e ∈ insert f B) : M.IsBase (insert f B \ {e}) :=
  isBasis_ground_iff.mp <| (isBasis_ground_iff.mpr hB).isBasis_insert_sdiff_of_mem_closure hf he heB

lemma closure_sdiff_eq_self {X : Iic M.E}
    (h : Y ⊆ (M.closure ⟨X.val \ Y, sdiff_subset.trans X.property⟩).val) :
    M.closure ⟨X.val \ Y, sdiff_subset.trans X.property⟩ = M.closure X := by
  refine le_antisymm (M.closure.monotone (show X.val \ Y ⊆ X.val from sdiff_subset))
    (ClosureOperator.le_closure_iff.mp ?_)
  intro e he
  by_cases heY : e ∈ Y
  · exact h heY
  · exact M.subset_closure ⟨X.val \ Y, sdiff_subset.trans X.property⟩ ⟨he, heY⟩

lemma closure_sdiff_singleton_eq_closure {X : Iic M.E}
    (h : e ∈ (M.closure ⟨X.val \ {e}, sdiff_subset.trans X.property⟩).val) :
    M.closure ⟨X.val \ {e}, sdiff_subset.trans X.property⟩ = M.closure X :=
  closure_sdiff_eq_self (singleton_subset_iff.mpr h)

lemma indep_iff_forall_closure_sdiff_ne (hI : I ⊆ M.E) :
    M.Indep I ↔ ∀ ⦃e⦄, e ∈ I →
      M.closure ⟨I \ {e}, sdiff_subset.trans hI⟩ ≠ M.closure ⟨I, hI⟩ := by
  rw [indep_iff_forall_notMem_closure_sdiff hI]
  refine ⟨fun h e heI h_eq ↦ h heI ?_, fun h e heI hin ↦ h heI ?_⟩
  · rw [h_eq]
    exact M.subset_closure ⟨I, hI⟩ heI
  · exact closure_sdiff_singleton_eq_closure (X := ⟨I, hI⟩) (e := e) hin

lemma Indep.union_indep_iff_forall_notMem_closure_right (hI : M.Indep I) (hJ : M.Indep J) :
    M.Indep (I ∪ J) ↔ ∀ e ∈ J \ I, e ∉ (M.closure ⟨I ∪ (J \ {e}),
      union_subset hI.subset_ground (sdiff_subset.trans hJ.subset_ground)⟩).val := by
  refine ⟨fun h e heJ hecl ↦ h.notMem_closure_sdiff_of_mem (.inr heJ.1) ?_, fun h ↦ ?_⟩
  · apply Set.mem_of_mem_of_subset hecl
    apply M.closure_subset_closure
    exact union_subset (subset_sdiff_singleton subset_union_left heJ.2)
      (sdiff_subset_sdiff_left subset_union_right)
  obtain ⟨K, hKIJ, hK⟩ := hI.subset_isBasis_of_subset (show I ⊆ I ∪ J from subset_union_left)
  obtain rfl | hssu := hKIJ.subset.eq_or_ssubset
  · exact hKIJ.indep
  exfalso
  obtain ⟨e, heI, heK⟩ := exists_of_ssubset hssu
  have heJI : e ∈ J \ I := ⟨heI.resolve_left (notMem_subset hK heK), notMem_subset hK heK⟩
  refine h _ heJI ?_
  apply Set.mem_of_mem_of_subset (hKIJ.subset_closure heI)
  apply M.closure_subset_closure
  intro x hx
  exact (hKIJ.subset hx).imp_right fun hxJ ↦ ⟨hxJ, fun hxe ↦ heK <| hxe ▸ hx⟩

lemma Indep.union_indep_iff_forall_notMem_closure_left (hI : M.Indep I) (hJ : M.Indep J) :
    M.Indep (I ∪ J) ↔ ∀ e ∈ I \ J, e ∉ (M.closure ⟨(I \ {e}) ∪ J,
      union_subset (sdiff_subset.trans hI.subset_ground) hJ.subset_ground⟩).val := by
  rw [union_comm I J, hJ.union_indep_iff_forall_notMem_closure_right hI]
  refine forall_congr' fun e ↦ forall_congr' fun _ ↦ ?_
  have h : (⟨J ∪ (I \ {e}), union_subset hJ.subset_ground
      (sdiff_subset.trans hI.subset_ground)⟩ : Iic M.E) =
      ⟨(I \ {e}) ∪ J, union_subset (sdiff_subset.trans hI.subset_ground) hJ.subset_ground⟩ :=
    Subtype.ext (union_comm _ _)
  rw [h]

lemma Indep.closure_ssubset_closure (hI : M.Indep I) (hJI : J ⊂ I) :
    (M.closure ⟨J, hJI.subset.trans hI.subset_ground⟩).val ⊂
      (M.closure ⟨I, hI.subset_ground⟩).val := by
  obtain ⟨e, heI, heJ⟩ := exists_of_ssubset hJI
  refine ⟨M.closure_subset_closure hJI.subset, fun hss ↦ heJ ?_⟩
  exact (hI.closure_inter_eq_self_of_subset hJI.subset).subset ⟨hss (M.subset_closure _ heI), heI⟩

lemma indep_iff_forall_closure_ssubset_of_ssubset (hI : I ⊆ M.E) :
    M.Indep I ↔ ∀ ⦃J⦄ (hJI : J ⊂ I),
      (M.closure ⟨J, hJI.subset.trans hI⟩).val ⊂ (M.closure ⟨I, hI⟩).val := by
  refine ⟨fun h _ ↦ h.closure_ssubset_closure, fun h ↦ (indep_iff_forall_closure_sdiff_ne hI).2 ?_⟩
  exact fun e heI h_eq ↦ (h (sdiff_singleton_ssubset.2 heI)).ne (congrArg Subtype.val h_eq)

lemma Indep.closure_sdiff_ssubset (hI : M.Indep I) (hX : (I ∩ X).Nonempty) :
    (M.closure ⟨I \ X, sdiff_subset.trans hI.subset_ground⟩).val ⊂
      (M.closure ⟨I, hI.subset_ground⟩).val := by
  refine hI.closure_ssubset_closure <| sdiff_subset.ssubset_of_ne fun h ↦ ?_
  rw [sdiff_eq_left, disjoint_iff_inter_eq_empty] at h
  simp [h] at hX

lemma Indep.closure_sdiff_singleton_ssubset (hI : M.Indep I) (he : e ∈ I) :
    (M.closure ⟨I \ {e}, sdiff_subset.trans hI.subset_ground⟩).val ⊂
      (M.closure ⟨I, hI.subset_ground⟩).val :=
  hI.closure_ssubset_closure (sdiff_singleton_ssubset.2 he)

end Indep

section insert

variable {X : Iic M.E}

lemma mem_closure_insert (hf : f ∈ M.E) (he : e ∉ (M.closure X).val)
    (hef : e ∈ (M.closure ⟨insert f X.val, insert_subset hf X.property⟩).val) :
    f ∈ (M.closure ⟨insert e X.val,
      insert_subset (mem_ground_of_mem_closure hef) X.property⟩).val := by
  have heE := mem_ground_of_mem_closure hef
  obtain ⟨I, hI⟩ := M.exists_isBasis X.val X.property
  have heI : e ∉ (M.closure ⟨I, hI.indep.subset_ground⟩).val := by
    rwa [hI.closure_eq_closure]
  obtain ⟨hei, hne⟩ := (hI.indep.notMem_closure_iff heE).mp heI
  by_contra hfX
  have hfI : f ∉ (M.closure ⟨insert e I, hei.subset_ground⟩).val := fun h ↦
    hfX (M.closure_subset_closure (X := ⟨insert e I, hei.subset_ground⟩)
      (insert_subset_insert hI.subset) h)
  obtain ⟨hfe, hfn⟩ := (hei.notMem_closure_iff hf).mp hfI
  have hfe' : M.Indep (insert e (insert f I)) := by rwa [insert_comm]
  have hefI := hfe'.subset (subset_insert _ _)
  have hef' : e ∈ (M.closure ⟨insert f I, hefI.subset_ground⟩).val := by
    apply Set.mem_of_mem_of_subset hef
    apply closure_subset_closure_of_subset_closure
    exact insert_subset (M.subset_closure _ (mem_insert _ _))
      (hI.subset_closure.trans (M.closure_subset_closure (X := ⟨I, hI.indep.subset_ground⟩)
        (subset_insert _ _)))
  have hefn : e ∉ insert f I := by
    rintro (rfl | h)
    · exact hfn (mem_insert _ _)
    · exact hne h
  exact ((hefI.notMem_closure_iff heE).mpr ⟨hfe', hefn⟩) hef'

lemma closure_exchange (hf : f ∈ M.E)
    (he : e ∈ (M.closure ⟨insert f X.val, insert_subset hf X.property⟩).val \ (M.closure X).val) :
    f ∈ (M.closure ⟨insert e X.val,
      insert_subset (mem_ground_of_mem_closure he.1) X.property⟩).val \ (M.closure X).val := by
  refine ⟨mem_closure_insert hf he.2 he.1, fun h ↦ he.2 ?_⟩
  apply Set.mem_of_mem_of_subset he.1
  exact closure_subset_closure_of_subset_closure (insert_subset h (M.subset_closure X))

lemma closure_exchange_iff (he : e ∈ M.E) (hf : f ∈ M.E) :
    e ∈ (M.closure ⟨insert f X.val, insert_subset hf X.property⟩).val \ (M.closure X).val ↔
      f ∈ (M.closure ⟨insert e X.val, insert_subset he X.property⟩).val \ (M.closure X).val :=
  ⟨closure_exchange hf, closure_exchange he⟩

lemma closure_insert_congr (hf : f ∈ M.E)
    (he : e ∈ (M.closure ⟨insert f X.val, insert_subset hf X.property⟩).val \ (M.closure X).val) :
    M.closure ⟨insert e X.val, insert_subset (mem_ground_of_mem_closure he.1) X.property⟩ =
      M.closure ⟨insert f X.val, insert_subset hf X.property⟩ := by
  apply le_antisymm <;> apply ClosureOperator.le_closure_iff.mp
  · exact insert_subset he.1 ((subset_insert f X.val).trans
      (M.subset_closure ⟨insert f X.val, insert_subset hf X.property⟩))
  · exact insert_subset (closure_exchange hf he).1 ((subset_insert e X.val).trans
      (M.subset_closure ⟨insert e X.val,
        insert_subset (mem_ground_of_mem_closure he.1) X.property⟩))

lemma subset_closure_sdiff_iff_closure_eq (h : Y ⊆ X.val) :
    Y ⊆ (M.closure ⟨X.val \ Y, sdiff_subset.trans X.property⟩).val ↔
      M.closure ⟨X.val \ Y, sdiff_subset.trans X.property⟩ = M.closure X := by
  refine ⟨closure_sdiff_eq_self, fun h' ↦ ?_⟩
  rw [h']
  exact h.trans (M.subset_closure X)

lemma mem_closure_sdiff_singleton_iff_closure (he : e ∈ X.val) :
    e ∈ (M.closure ⟨X.val \ {e}, sdiff_subset.trans X.property⟩).val ↔
      M.closure ⟨X.val \ {e}, sdiff_subset.trans X.property⟩ = M.closure X := by
  rw [← subset_closure_sdiff_iff_closure_eq (X := X) (singleton_subset_iff.mpr he),
    singleton_subset_iff]

end insert

lemma ext_closure {M₁ M₂ : Matroid α} (hE : M₁.E = M₂.E)
    (h : ∀ X : Iic M₁.E, (M₁.closure X).val =
      (M₂.closure ⟨X.val, (show X.val ⊆ M₁.E from X.property).trans_eq hE⟩).val) : M₁ = M₂ := by
  refine ext_indep hE fun I hI ↦ ?_
  rw [indep_iff_forall_notMem_closure_sdiff hI,
    indep_iff_forall_notMem_closure_sdiff (hI.trans_eq hE)]
  exact forall_congr' fun e ↦ forall_congr' fun _ ↦ by rw [h]

section Spanning

variable {S T I B : Set α}

/-- A spanning set is a subset of the ground whose closure is the whole ground.
Equivalently, it is a grounded set containing a base. -/
@[mk_iff]
structure Spanning (M : Matroid α) (S : Set α) : Prop where
  subset_ground : S ⊆ M.E
  closure_eq : (M.closure ⟨S, subset_ground⟩).val = M.E

attribute [aesop unsafe 10% (rule_sets := [Matroid])] Spanning.subset_ground

lemma spanning_iff_closure_eq (hS : S ⊆ M.E := by aesop_mat) :
    M.Spanning S ↔ (M.closure ⟨S, hS⟩).val = M.E :=
  ⟨Spanning.closure_eq, fun h ↦ ⟨hS, h⟩⟩

@[simp] lemma closure_spanning_iff {S : Iic M.E} :
    M.Spanning (M.closure S).val ↔ M.Spanning S.val := by
  rw [spanning_iff_closure_eq (M.closure S).property, spanning_iff_closure_eq S.property]
  exact iff_of_eq (congrArg (fun T : Iic M.E ↦ T.val = M.E) (M.closure.idempotent S))

lemma spanning_iff_ground_subset_closure (hS : S ⊆ M.E := by aesop_mat) :
    M.Spanning S ↔ M.E ⊆ (M.closure ⟨S, hS⟩).val := by
  rw [spanning_iff_closure_eq hS, ground_subset_closure_iff]

lemma not_spanning_iff_closure_ssubset (hS : S ⊆ M.E := by aesop_mat) :
    ¬M.Spanning S ↔ (M.closure ⟨S, hS⟩).val ⊂ M.E := by
  rw [spanning_iff_closure_eq hS, ssubset_iff_subset_ne,
    and_iff_right (M.closure_subset_ground ⟨S, hS⟩)]

lemma Spanning.superset (hS : M.Spanning S) (hST : S ⊆ T) (hT : T ⊆ M.E := by aesop_mat) :
    M.Spanning T :=
  (spanning_iff_ground_subset_closure hT).2 <|
    hS.closure_eq.symm.subset.trans
      (M.closure.monotone (show (⟨S, hS.subset_ground⟩ : Iic M.E) ≤ ⟨T, hT⟩ from hST))

lemma Spanning.closure_eq_of_superset (hS : M.Spanning S) {T : Iic M.E} (hST : S ⊆ T.val) :
    (M.closure T).val = M.E :=
  (hS.superset hST T.property).closure_eq

lemma Spanning.union_left (hS : M.Spanning S) (hX : X ⊆ M.E := by aesop_mat) : M.Spanning (S ∪ X) :=
  hS.superset subset_union_left

lemma Spanning.union_right (hS : M.Spanning S) (hX : X ⊆ M.E := by aesop_mat) :
    M.Spanning (X ∪ S) :=
  hS.superset subset_union_right

lemma IsBase.spanning (hB : M.IsBase B) : M.Spanning B :=
  ⟨hB.subset_ground, hB.closure_eq⟩

lemma ground_spanning (M : Matroid α) : M.Spanning M.E :=
  ⟨Subset.rfl, M.closure_ground⟩

lemma IsBase.spanning_of_superset (hB : M.IsBase B) (hBX : B ⊆ X) (hX : X ⊆ M.E := by aesop_mat) :
    M.Spanning X :=
  hB.spanning.superset hBX

/-- A version of `Matroid.spanning_iff_exists_isBase_subset` in which the `S ⊆ M.E` condition
appears in the RHS of the equivalence rather than as a hypothesis. -/
lemma spanning_iff_exists_isBase_subset' : M.Spanning S ↔ (∃ B, M.IsBase B ∧ B ⊆ S) ∧ S ⊆ M.E := by
  refine ⟨fun h ↦ ⟨?_, h.subset_ground⟩, fun ⟨⟨B, hB, hBS⟩, hSE⟩ ↦ hB.spanning.superset hBS⟩
  obtain ⟨B, hB⟩ := M.exists_isBasis S
  have hB' := hB.isBasis_closure_right
  rw [h.closure_eq, isBasis_ground_iff] at hB'
  exact ⟨B, hB', hB.subset⟩

lemma spanning_iff_exists_isBase_subset (hS : S ⊆ M.E := by aesop_mat) :
    M.Spanning S ↔ ∃ B, M.IsBase B ∧ B ⊆ S := by
  rw [spanning_iff_exists_isBase_subset', and_iff_left hS]

lemma Spanning.exists_isBase_subset (hS : M.Spanning S) : ∃ B, M.IsBase B ∧ B ⊆ S := by
  rwa [spanning_iff_exists_isBase_subset] at hS

lemma coindep_iff_compl_spanning (hI : I ⊆ M.E := by aesop_mat) :
    M.Coindep I ↔ M.Spanning (M.E \ I) := by
  rw [coindep_iff_exists, spanning_iff_exists_isBase_subset]

lemma spanning_iff_compl_coindep (hS : S ⊆ M.E := by aesop_mat) :
    M.Spanning S ↔ M.Coindep (M.E \ S) := by
  rw [coindep_iff_compl_spanning, sdiff_sdiff_cancel_left hS]

lemma Coindep.compl_spanning (hI : M.Coindep I) : M.Spanning (M.E \ I) :=
  (coindep_iff_compl_spanning hI.subset_ground).mp hI

lemma coindep_iff_closure_compl_eq_ground (hK : X ⊆ M.E := by aesop_mat) :
    M.Coindep X ↔ (M.closure ⟨M.E \ X, sdiff_subset⟩).val = M.E := by
  rw [coindep_iff_compl_spanning, spanning_iff_closure_eq]

lemma Coindep.closure_compl (hX : M.Coindep X) : (M.closure ⟨M.E \ X, sdiff_subset⟩).val = M.E :=
  (coindep_iff_closure_compl_eq_ground hX.subset_ground).mp hX

lemma Indep.isBase_of_spanning (hI : M.Indep I) (hIs : M.Spanning I) : M.IsBase I := by
  obtain ⟨B, hB, hBI⟩ := hIs.exists_isBase_subset; rwa [← hB.eq_of_subset_indep hI hBI]

lemma Spanning.isBase_of_indep (hIs : M.Spanning I) (hI : M.Indep I) : M.IsBase I :=
  hI.isBase_of_spanning hIs

lemma Indep.eq_of_spanning_subset (hI : M.Indep I) (hS : M.Spanning S) (hSI : S ⊆ I) : S = I :=
  ((hI.subset hSI).isBase_of_spanning hS).eq_of_subset_indep hI hSI

lemma IsBasis.spanning_iff_spanning (hIX : M.IsBasis I X) : M.Spanning I ↔ M.Spanning X := by
  rw [spanning_iff_closure_eq, spanning_iff_closure_eq, hIX.closure_eq_closure]

lemma Spanning.isBase_restrict_iff (hS : M.Spanning S) :
    (M ↾ ⟨S, hS.subset_ground⟩).val.IsBase B ↔ M.IsBase B ∧ B ⊆ S := by
  rw [Matroid.isBase_restrict_iff]
  refine ⟨fun h ↦ ⟨?_, h.subset⟩, fun h ↦ h.1.indep.isBasis_of_subset_of_subset_closure h.2 ?_⟩
  · exact h.indep.isBase_of_spanning <| by rwa [h.spanning_iff_spanning]
  rw [h.1.closure_eq]
  exact hS.subset_ground

lemma Spanning.compl_coindep (hS : M.Spanning S) : M.Coindep (M.E \ S) := by
  rwa [← spanning_iff_compl_coindep]

lemma IsBasis.isBase_of_spanning (hIX : M.IsBasis I X) (hX : M.Spanning X) : M.IsBase I :=
  hIX.indep.isBase_of_spanning <| by rwa [hIX.spanning_iff_spanning]

lemma Indep.exists_isBase_subset_spanning (hI : M.Indep I) (hS : M.Spanning S) (hIS : I ⊆ S) :
    ∃ B, M.IsBase B ∧ I ⊆ B ∧ B ⊆ S := by
  obtain ⟨B, hB⟩ := hI.subset_isBasis_of_subset hIS
  exact ⟨B, hB.1.isBase_of_spanning hS, hB.2, hB.1.subset⟩

lemma IsRestriction.isBase_iff_of_spanning {N : Matroid α} (hR : N ≤r M) (hN : M.Spanning N.E) :
    N.IsBase B ↔ M.IsBase B ∧ B ⊆ N.E := by
  obtain ⟨R, rfl⟩ := hR.exists_eq_restrict
  exact (show M.Spanning R.val from hN).isBase_restrict_iff

lemma ext_spanning {M M' : Matroid α} (h : M.E = M'.E)
    (hsp : ∀ S, S ⊆ M.E → (M.Spanning S ↔ M'.Spanning S)) : M = M' := by
  have hsp' : M.Spanning = M'.Spanning := by
    ext S
    refine (em (S ⊆ M.E)).elim (fun hSE ↦ by rw [hsp _ hSE])
      (fun hSE ↦ iff_of_false (fun h ↦ hSE h.subset_ground)
      (fun h' ↦ hSE (h'.subset_ground.trans h.symm.subset)))
  rw [← dual_inj, ext_iff_indep, dual_ground, dual_ground, and_iff_right h]
  intro I hIE
  rw [← coindep_def, ← coindep_def, coindep_iff_compl_spanning, coindep_iff_compl_spanning, hsp', h]

lemma IsBase.eq_of_superset_spanning (hB : M.IsBase B) (hX : M.Spanning X) (hXB : X ⊆ B) : B = X :=
  have ⟨B', hB', hB'X⟩ := hX.exists_isBase_subset
  subset_antisymm (by rwa [← hB'.eq_of_subset_isBase hB (hB'X.trans hXB)]) hXB

theorem isBase_iff_minimal_spanning : M.IsBase B ↔ Minimal M.Spanning B := by
  rw [minimal_subset_iff]
  refine ⟨fun h ↦ ⟨h.spanning, fun _ ↦ h.eq_of_superset_spanning⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := h.exists_isBase_subset
  rwa [h' hB'.spanning hBB']

theorem Spanning.isBase_of_minimal (hX : M.Spanning X) (h : ∀ ⦃Y⦄, M.Spanning Y → Y ⊆ X → X = Y) :
    M.IsBase X := by
  rwa [isBase_iff_minimal_spanning, minimal_subset_iff, and_iff_right hX]

end Spanning

section Constructions

-- Simplify the closure before rewriting the ground in its dependent domain.

variable {S : Set α}

/-- Closure in a restriction is the trace of the parent closure on the retained ground.
The proof compares independent sets and applies also to infinite rank. -/
@[simp↓] lemma restrict_closure_eq (M : Matroid α) {R : Set.Iic M.E}
    (X : Iic (M ↾ R).val.E) :
    ((M ↾ R).val.closure X).val =
      (M.closure ⟨X.val, Subset.trans X.property R.property⟩).val ∩ R.val := by
  obtain ⟨I, hI⟩ := (M ↾ R).val.exists_isBasis X.val X.property
  have hI' := (isBasis_restrict_iff.mp hI).1
  ext e
  rw [← hI.closure_eq_closure, ← hI'.closure_eq_closure, hI.indep.mem_closure_iff',
    mem_inter_iff, hI'.indep.mem_closure_iff', restrict_ground_eq, restrict_indep_iff]
  exact ⟨fun ⟨he, h⟩ ↦ ⟨⟨R.property he, fun hi ↦ h ⟨hi, insert_subset he hI.indep.subset_ground⟩⟩,
    he⟩, fun ⟨⟨_, h⟩, he⟩ ↦ ⟨he, fun hi ↦ h hi.1⟩⟩

/-- Adjoining loops adds the new elements to the closure of every set. -/
@[simp↓] lemma extendByLoops_closure_eq (M : Matroid α) (E : Set.Ici M.E)
    (X : Iic (M.extendByLoops E).E) :
    ((M.extendByLoops E).closure X).val =
      (M.closure ⟨X.val ∩ M.E, inter_subset_right⟩).val ∪ (E.val \ M.E) := by
  obtain ⟨I, hI⟩ := (M.extendByLoops E).exists_isBasis X.val X.property
  have hI' := (extendByLoops_isBasis_iff.mp hI).1.isBasis_inter_ground
  ext e
  rw [← hI.closure_eq_closure, ← hI'.closure_eq_closure, hI.indep.mem_closure_iff',
    mem_union, hI'.indep.mem_closure_iff', extendByLoops_ground, extendByLoops_indep_iff, mem_sdiff]
  by_cases he : e ∈ M.E
  · simp [he, E.property he]
  have hdep : ¬ M.Indep (insert e I) := fun h ↦ he (h.subset_ground (mem_insert ..))
  simp [he, hdep]

@[simp↓] lemma emptyOn_closure_eq (X : Iic (emptyOn α).E) : ((emptyOn α).closure X).val = ∅ :=
  subset_antisymm ((emptyOn α).closure X).property (empty_subset _)

@[simp↓] lemma loopyOn_closure_eq (E : Set α) (X : Iic (loopyOn E).E) :
    ((loopyOn E).closure X).val = E := by
  refine (extendByLoops_closure_eq (emptyOn α) ⟨E, empty_subset _⟩ X).trans ?_
  rw [emptyOn_closure_eq]
  change ∅ ∪ (E \ ∅) = E
  simp

@[simp] lemma loopyOn_spanning_iff {E : Set α} : (loopyOn E).Spanning X ↔ X ⊆ E :=
  ⟨Spanning.subset_ground, fun h ↦ ⟨h, loopyOn_closure_eq _ _⟩⟩

@[simp↓] lemma freeOn_closure_eq (E : Set α) (X : Iic (freeOn E).E) :
    ((freeOn E).closure X).val = X.val := by
  refine subset_antisymm (fun e he ↦ ?_) ((freeOn E).subset_closure X)
  obtain ⟨heE, h⟩ := (freeOn_indep (show X.val ⊆ E from X.property)).mem_closure_iff'.mp he
  exact h (freeOn_indep (insert_subset heE X.property))

@[simp↓] lemma uniqueBaseOn_closure_eq (I E : Set α) (X : Iic (uniqueBaseOn I E).E) :
    ((uniqueBaseOn I E).closure X).val = (X.val ∩ I ∩ E) ∪ (E \ I) := by
  refine (extendByLoops_closure_eq (freeOn (I ∩ E)) ⟨E, inter_subset_right⟩ X).trans ?_
  rw [freeOn_closure_eq]
  change X.val ∩ (I ∩ E) ∪ (E \ (I ∩ E)) = _
  ext e
  simp only [mem_union, mem_inter_iff, mem_sdiff]
  tauto

lemma closure_empty_eq_ground_iff : (M.closure ⊥).val = M.E ↔ M = loopyOn M.E := by
  refine ⟨fun h ↦ ext_closure rfl ?_, fun h ↦ by rw [h, loopyOn_closure_eq, loopyOn_ground]⟩
  intro X
  rw [loopyOn_closure_eq]
  exact subset_antisymm (M.closure X).property
    (h.symm.subset.trans (M.closure.monotone (bot_le : ⊥ ≤ X)))

@[simp↓] lemma comap_closure_eq {β : Type*} (M : Matroid β) (f : α → β)
    (X : Iic (M.comap f).E) :
    ((M.comap f).closure X).val =
      f ⁻¹' (M.closure ⟨f '' X.val, image_subset_iff.mpr X.property⟩).val := by
  obtain ⟨I, hI⟩ := (M.comap f).exists_isBasis X.val X.property
  obtain ⟨hI', hIinj, -⟩ := comap_isBasis_iff.1 hI
  simp_rw [← hI.closure_eq_closure, ← hI'.closure_eq_closure, Set.ext_iff,
    hI.indep.mem_closure_iff', comap_ground_eq, mem_preimage, hI'.indep.mem_closure_iff',
    comap_indep_iff, and_imp, mem_image, and_congr_right_iff, ← image_insert_eq]
  -- the lemma now easily follows by considering elements/non-elements of `I` separately.
  intro x hxE
  by_cases hxI : x ∈ I
  · simp [hxI, show ∃ y ∈ I, f y = f x from ⟨x, hxI, rfl⟩]
  simp [hxI, injOn_insert hxI, hIinj]

/-- The inverse image must be taken inside the source ground, since the map need only
be injective there. -/
@[simp↓] lemma map_closure_eq {β : Type*} (M : Matroid α) (f : α → β) (hf)
    (X : Iic (M.map f hf).E) :
    ((M.map f hf).closure X).val =
      f '' (M.closure ⟨f ⁻¹' X.val ∩ M.E, inter_subset_right⟩).val := by
  suffices aux : ∀ ⦃I⦄ (hI : M.Indep I),
      ((M.map f hf).closure ⟨f '' I, (hI.map f hf).subset_ground⟩).val =
        f '' (M.closure ⟨I, hI.subset_ground⟩).val by
    obtain ⟨I, hI⟩ := M.exists_isBasis (f ⁻¹' X.val ∩ M.E)
    have hIX : (M.map f hf).IsBasis (f '' I) X.val := by
      have h := hI.map hf
      rw [image_preimage_inter, inter_eq_self_of_subset_left (show X.val ⊆ f '' M.E from
        X.property)] at h
      exact h
    rw [← hIX.closure_eq_closure, ← hI.closure_eq_closure, aux hI.indep]
  -- Let `I` be independent, and transform the goal using closure/independence lemmas
  refine fun I hI ↦ Set.ext fun e ↦ ?_
  rw [(hI.map f hf).mem_closure_iff']
  simp only [map_ground, mem_image, map_indep_iff,
    forall_exists_index, and_imp, hI.mem_closure_iff']
  -- The goal now easily follows from the invariance of independence under maps.
  constructor
  · rintro ⟨⟨x, hxE, rfl⟩, h2⟩
    refine ⟨x, ⟨hxE, fun hI' ↦ ?_⟩, rfl⟩
    obtain ⟨y, hyI, hfy⟩ := h2 _ hI' image_insert_eq.symm
    rw [hf.eq_iff (hI.subset_ground hyI) hxE] at hfy
    rwa [← hfy]
  rintro ⟨x, ⟨hxE, hxi⟩, rfl⟩
  refine ⟨⟨x, hxE, rfl⟩, fun J hJ hJI ↦ ⟨x, hxi ?_, rfl⟩⟩
  replace hJ := hJ.map f hf
  have hrw := image_insert_eq ▸ hJI
  rwa [← hrw, map_image_indep_iff (insert_subset hxE hI.subset_ground)] at hJ

lemma restrict_spanning_iff {R : Set.Iic M.E} (hSR : S ⊆ R.val) :
    (M ↾ R).val.Spanning S ↔ R.val ⊆ (M.closure ⟨S, hSR.trans R.property⟩).val := by
  rw [spanning_iff_closure_eq (M := (M ↾ R).val) hSR, restrict_closure_eq]
  exact inter_eq_right

lemma restrict_spanning_iff' {R : Set.Iic M.E} :
    (M ↾ R).val.Spanning S ↔ ∃ hSR : S ⊆ R.val,
      R.val ⊆ (M.closure ⟨S, hSR.trans R.property⟩).val :=
  ⟨fun h ↦ ⟨h.subset_ground, (restrict_spanning_iff (M := M) (R := R) h.subset_ground).mp h⟩,
    fun ⟨hSR, h⟩ ↦ (restrict_spanning_iff (M := M) (R := R) hSR).mpr h⟩

end Constructions

end Matroid
