/-
Copyright (c) 2025 Peter Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Nelson
-/
module

public import Mathlib.Combinatorics.Matroid.Closure

/-!
# Finite-rank sets

`Matroid.IsRkFinite M X` means that every basis of `X ∩ M.E` is finite,
or equivalently that the restriction of `M` to `X ∩ M.E` is `Matroid.RankFinite`.
Sets in a matroid with `IsRkFinite` are the largest class of sets for which one can do nontrivial
integer arithmetic involving the rank function.

Only the elements of `X` in `M.E` can occur in an independent subset of `X`. This gives an
ambient predicate on all sets, invariant under intersection with the ground.
-/

@[expose] public section

variable {α : Type*} {M : Matroid α} {X Y I : Set α} {e : α}

open Set

namespace Matroid

/-- An ambient set has finite rank if its intersection with the ground has a finite basis. -/
def IsRkFinite (M : Matroid α) (X : Set α) : Prop :=
  (M ↾ ⟨X ∩ M.E, inter_subset_right⟩).val.RankFinite

lemma IsRkFinite.rankFinite (hX : M.IsRkFinite X) :
    (M ↾ ⟨X ∩ M.E, inter_subset_right⟩).val.RankFinite :=
  hX

@[simp] lemma RankFinite.isRkFinite [RankFinite M] (X : Set α) : M.IsRkFinite X :=
  inferInstanceAs (M ↾ ⟨X ∩ M.E, inter_subset_right⟩).val.RankFinite

lemma IsBasis'.finite_iff_isRkFinite (hI : M.IsBasis' I X) : I.Finite ↔ M.IsRkFinite X := by
  refine ⟨fun h ↦ ⟨I, hI.isBase_restrict, h⟩, fun h ↦ ?_⟩
  have := h.rankFinite
  exact hI.isBase_restrict.finite

alias ⟨_, IsBasis'.finite_of_isRkFinite⟩ := IsBasis'.finite_iff_isRkFinite

lemma IsBasis.finite_iff_isRkFinite (hI : M.IsBasis I X) : I.Finite ↔ M.IsRkFinite X :=
  hI.isBasis'.finite_iff_isRkFinite

alias ⟨_, IsBasis.finite_of_isRkFinite⟩ := IsBasis.finite_iff_isRkFinite

lemma IsBasis'.isRkFinite_of_finite (hI : M.IsBasis' I X) (hIfin : I.Finite) : M.IsRkFinite X :=
  hI.finite_iff_isRkFinite.mp hIfin

lemma IsBasis.isRkFinite_of_finite (hI : M.IsBasis I X) (hIfin : I.Finite) : M.IsRkFinite X :=
  hI.finite_iff_isRkFinite.mp hIfin

/-- A basis' of an `IsRkFinite` set is finite. -/
lemma IsRkFinite.finite_of_isBasis' (h : M.IsRkFinite X) (hI : M.IsBasis' I X) : I.Finite :=
  hI.finite_of_isRkFinite h

lemma IsRkFinite.finite_of_isBasis (h : M.IsRkFinite X) (hI : M.IsBasis I X) : I.Finite :=
  h.finite_of_isBasis' hI.isBasis'

/-- An `IsRkFinite` set has a finite basis' -/
lemma IsRkFinite.exists_finite_isBasis' (h : M.IsRkFinite X) : ∃ I, M.IsBasis' I X ∧ I.Finite :=
  let ⟨I, hI, hf⟩ := h.rankFinite.exists_finite_isBase
  ⟨I, isBase_restrict_inter_ground_iff.mp hI, hf⟩

/-- An `IsRkFinite` set has a finset basis' -/
lemma IsRkFinite.exists_finset_isBasis' (h : M.IsRkFinite X) : ∃ (I : Finset α), M.IsBasis' I X :=
  let ⟨I, hI, hIfin⟩ := h.exists_finite_isBasis'
  ⟨hIfin.toFinset, by simpa⟩

/-- A set satisfies `IsRkFinite` iff it has a finite basis' -/
lemma isRkFinite_iff_exists_isBasis' : M.IsRkFinite X ↔ ∃ I, M.IsBasis' I X ∧ I.Finite :=
  ⟨IsRkFinite.exists_finite_isBasis', fun ⟨_, hIX, hI⟩ ↦ hIX.isRkFinite_of_finite hI⟩

@[simp]
lemma isRkFinite_restrict_iff {R : Set.Iic M.E} :
    (M ↾ R).val.IsRkFinite X ↔ M.IsRkFinite (X ∩ R.val) := by
  simp_rw [isRkFinite_iff_exists_isBasis', isBasis'_restrict_iff]

@[simp]
lemma isRkFinite_extendByLoops_iff {E : Set.Ici M.E} :
    (M.extendByLoops E).IsRkFinite X ↔ M.IsRkFinite X := by
  simp_rw [isRkFinite_iff_exists_isBasis', extendByLoops_isBasis'_iff]

lemma IsRkFinite.subset (h : M.IsRkFinite X) (hXY : Y ⊆ X) : M.IsRkFinite Y := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' Y
  obtain ⟨J, hJ, hIJ⟩ := hI.indep.subset_isBasis'_of_subset (hI.subset.trans hXY)
  exact hI.isRkFinite_of_finite <| (hJ.finite_of_isRkFinite h).subset hIJ

@[simp]
lemma isRkFinite_inter_ground_iff : M.IsRkFinite (X ∩ M.E) ↔ M.IsRkFinite X :=
  let ⟨_I, hI⟩ := M.exists_isBasis' X
  ⟨fun h ↦ hI.isRkFinite_of_finite (hI.isBasis_inter_ground.finite_of_isRkFinite h),
    fun h ↦ h.subset inter_subset_left⟩

lemma IsRkFinite.inter_ground (h : M.IsRkFinite X) : M.IsRkFinite (X ∩ M.E) :=
  isRkFinite_inter_ground_iff.2 h

lemma isRkFinite_iff (hX : X ⊆ M.E := by aesop_mat) :
    M.IsRkFinite X ↔ ∃ I, M.IsBasis I X ∧ I.Finite := by
  simp_rw [isRkFinite_iff_exists_isBasis', M.isBasis'_iff_isBasis hX]

lemma Indep.isRkFinite_iff_finite (hI : M.Indep I) : M.IsRkFinite I ↔ I.Finite :=
  hI.isBasis_self.finite_iff_isRkFinite.symm

alias ⟨Indep.finite_of_isRkFinite, _⟩ := Indep.isRkFinite_iff_finite

@[simp]
lemma isRkFinite_of_finite (M : Matroid α) (hX : X.Finite) : M.IsRkFinite X :=
  let ⟨_, hI⟩ := M.exists_isBasis' X
  hI.isRkFinite_of_finite (hX.subset hI.subset)

lemma Indep.subset_finite_isBasis'_of_subset_of_isRkFinite (hI : M.Indep I) (hIX : I ⊆ X)
    (hX : M.IsRkFinite X) : ∃ J, M.IsBasis' J X ∧ I ⊆ J ∧ J.Finite :=
  (hI.subset_isBasis'_of_subset hIX).imp fun _ hJ => ⟨hJ.1, hJ.2, hJ.1.finite_of_isRkFinite hX⟩

lemma Indep.subset_finite_isBasis_of_subset_of_isRkFinite (hI : M.Indep I) (hIX : I ⊆ X)
    (hX : M.IsRkFinite X) (hXE : X ⊆ M.E := by aesop_mat) : ∃ J, M.IsBasis J X ∧ I ⊆ J ∧ J.Finite :=
  (hI.subset_isBasis_of_subset hIX).imp fun _ hJ => ⟨hJ.1, hJ.2, hJ.1.finite_of_isRkFinite hX⟩

lemma isRkFinite_singleton : M.IsRkFinite {e} := by
  simp

lemma IsRkFinite.empty (M : Matroid α) : M.IsRkFinite ∅ :=
  isRkFinite_of_finite M finite_empty

lemma IsRkFinite.finite_of_indep_subset (hX : M.IsRkFinite X) (hI : M.Indep I) (hIX : I ⊆ X) :
    I.Finite :=
  hI.finite_of_isRkFinite <| hX.subset hIX

@[simp]
lemma isRkFinite_ground_iff_rankFinite : M.IsRkFinite M.E ↔ M.RankFinite := by
  have h : (⟨M.E ∩ M.E, inter_subset_right⟩ : Set.Iic M.E) = ⟨M.E, Subset.rfl⟩ :=
    Subtype.ext (inter_self M.E)
  rw [IsRkFinite, h, restrict_ground_eq_self]

lemma isRkFinite_ground (M : Matroid α) [RankFinite M] : M.IsRkFinite M.E := by
  rwa [isRkFinite_ground_iff_rankFinite]

/-- Finite rank tests exactly the independent subsets of the ambient input. -/
lemma isRkFinite_iff_forall_indep :
    M.IsRkFinite X ↔ ∀ ⦃I⦄, I ⊆ X → M.Indep I → I.Finite := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  exact ⟨fun h _ hJX hJ ↦ h.finite_of_indep_subset hJ hJX,
    fun h ↦ hI.isRkFinite_of_finite (h hI.subset hI.indep)⟩

lemma Indep.finite_of_subset_isRkFinite (hI : M.Indep I) (hIX : I ⊆ X) (hX : M.IsRkFinite X) :
    I.Finite :=
  hX.finite_of_indep_subset hI hIX

lemma IsRkFinite.closure {X : Iic M.E} (h : M.IsRkFinite X.val) :
    M.IsRkFinite (M.closure X).val :=
  let ⟨_, hI⟩ := M.exists_isBasis X.val X.property
  hI.isBasis_closure_right.isRkFinite_of_finite <| hI.finite_of_isRkFinite h

@[simp]
lemma isRkFinite_closure_iff {X : Iic M.E} :
    M.IsRkFinite (M.closure X).val ↔ M.IsRkFinite X.val :=
  ⟨fun h ↦ h.subset (M.subset_closure X), fun h ↦ h.closure⟩

lemma IsRkFinite.union (hX : M.IsRkFinite X) (hY : M.IsRkFinite Y) : M.IsRkFinite (X ∪ Y) := by
  obtain ⟨I, hI, hIfin⟩ := hX.exists_finite_isBasis'
  obtain ⟨J, hJ, hJfin⟩ := hY.exists_finite_isBasis'
  let U : Iic M.E := ⟨I ∪ J, union_subset hI.indep.subset_ground hJ.indep.subset_ground⟩
  rw [← isRkFinite_inter_ground_iff, union_inter_distrib_right]
  refine ((M.isRkFinite_of_finite (hIfin.union hJfin)).closure (X := U)).subset ?_
  exact union_subset
    (hI.isBasis_inter_ground.subset_closure.trans (M.closure_subset_closure subset_union_left))
    (hJ.isBasis_inter_ground.subset_closure.trans (M.closure_subset_closure subset_union_right))

lemma IsRkFinite.isRkFinite_union_iff (hX : M.IsRkFinite X) :
    M.IsRkFinite (X ∪ Y) ↔ M.IsRkFinite Y :=
  ⟨fun h ↦ h.subset subset_union_right, fun h ↦ hX.union h⟩

lemma IsRkFinite.isRkFinite_sdiff_iff (hX : M.IsRkFinite X) :
    M.IsRkFinite (Y \ X) ↔ M.IsRkFinite Y := by
  rw [← hX.isRkFinite_union_iff, union_sdiff_self, hX.isRkFinite_union_iff]

@[deprecated (since := "2026-06-03")]
alias IsRkFinite.isRkFinite_diff_iff := IsRkFinite.isRkFinite_sdiff_iff

lemma IsRkFinite.inter_right (hX : M.IsRkFinite X) : M.IsRkFinite (X ∩ Y) :=
  hX.subset inter_subset_left

lemma IsRkFinite.inter_left (hX : M.IsRkFinite X) : M.IsRkFinite (Y ∩ X) :=
  hX.subset inter_subset_right

lemma IsRkFinite.diff (hX : M.IsRkFinite X) : M.IsRkFinite (X \ Y) :=
  hX.subset sdiff_subset

lemma IsRkFinite.insert (hX : M.IsRkFinite X) (e : α) : M.IsRkFinite (insert e X) := by
  rw [← union_singleton]
  exact hX.union M.isRkFinite_singleton

@[simp]
lemma isRkFinite_insert_iff {e : α} : M.IsRkFinite (insert e X) ↔ M.IsRkFinite X := by
  rw [← singleton_union, isRkFinite_singleton.isRkFinite_union_iff]

@[simp]
lemma IsRkFinite.sdiff_singleton_iff : M.IsRkFinite (X \ {e}) ↔ M.IsRkFinite X := by
  rw [isRkFinite_singleton.isRkFinite_sdiff_iff]

@[deprecated (since := "2026-06-03")]
alias IsRkFinite.diff_singleton_iff := IsRkFinite.sdiff_singleton_iff

lemma isRkFinite_set (M : Matroid α) [RankFinite M] (X : Set α) : M.IsRkFinite X :=
  let ⟨_, hI⟩ := M.exists_isBasis' X
  hI.isRkFinite_of_finite hI.indep.finite

/-- A union of finitely many `IsRkFinite` sets is `IsRkFinite`. -/
lemma IsRkFinite.iUnion {ι : Type*} [Finite ι] {Xs : ι → Set α} (h : ∀ i, M.IsRkFinite (Xs i)) :
    M.IsRkFinite (⋃ i, Xs i) := by
  choose Is hIs using fun i ↦ M.exists_isBasis' (Xs i)
  have hfin : (⋃ i, Is i).Finite := finite_iUnion <| fun i ↦ (h i).finite_of_isBasis' (hIs i)
  let U : Iic M.E := ⟨⋃ i, Is i, iUnion_subset fun i ↦ (hIs i).indep.subset_ground⟩
  refine isRkFinite_inter_ground_iff.1 <| ((M.isRkFinite_of_finite hfin).closure (X := U)).subset ?_
  rw [iUnion_inter, iUnion_subset_iff]
  exact fun i ↦ (hIs i).isBasis_inter_ground.subset_closure.trans <| M.closure_subset_closure <|
    subset_iUnion Is i

end Matroid
