/-
Copyright (c) 2025 Peter Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Nelson
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Delete
public import Mathlib.Tactic.TautoSet

/-!
# Matroid Contraction

Instead of deleting the elements of `X : Set α` from `M : Matroid α`, we can contract them.
The *contraction* of `X` from `M`, denoted `M ／ X`, is the matroid on ground set `M.E \ X`
in which a set `I` is independent if and only if `I ∪ J` is independent in `M`,
where `J` is an arbitrarily chosen basis for `X`. Contraction corresponds to contracting
edges in graphic matroids (hence the name) and corresponds to projecting to a quotient
space in the case of linearly representable matroids. It is an important notion in both
these settings.

We can also define contraction much more tersely in terms of deletion and duality
with `M ／ X = (M✶ ＼ X)✶`: that is, contraction is the dual operation of deletion.
While this is perhaps less intuitive, we use this very concise expression as the definition,
and prove with the lemma `Matroid.IsBasis.contract_indep_iff` that this is equivalent to
the more verbose definition above.

## Main Declarations

* `Matroid.contract M C`, written `M ／ C`, is the matroid on ground set `M.E \ C` in which a set
  `I ⊆ M.E \ C` is independent if and only if `I ∪ J` is independent in `M`,
  where `J` is an arbitrary basis for `C`.
* `Matroid.contract_dual M C : (M ／ X)✶ = M✶ ＼ X`; the dual of contraction is deletion.
* `Matroid.delete_dual M C : (M ＼ X)✶ = M✶ ／ X`; the dual of deletion is contraction.
* `Matroid.IsBasis.contract_indep_iff`; if `I` is a basis for `C`, then the independent
  sets of `M ／ C` are exactly the `J ⊆ M.E \ C` for which `I ∪ J` is independent in `M`.
* `Matroid.contract_delete_comm` : `M ／ C ＼ D = M ＼ D ／ C` for disjoint `C` and `D`.

## Naming conventions

Mirroring the convention for deletion, we use the abbreviation `contractElem` in lemma names
to refer to the contraction `M ／ {e}` of a single element `e : α` from `M : Matroid α`.
-/

@[expose] public section

open Set

variable {α : Type*} {M : Matroid α} {e : α} {I J R D B X Y K : Set α}

namespace Matroid

section Contract

variable {C C₁ C₂ : Set α}

/-- The contraction `M ／ C` is the matroid on `M.E \ C` in which a set `I ⊆ M.E \ C` is independent
if and only if `I ∪ J` is independent, where `J` is an arbitrarily chosen basis for `C`.
It is also equal by definition to `(M✶ ＼ C)✶`; see `Matroid.IsBasis.contract_indep_iff` for
a proof that its independent sets are the claimed ones. -/
def contract (M : Matroid α) (C : Set α) : Matroid α := (M✶ ＼ C)✶

/-- `M ／ C` refers to the contraction of a set `C` from the matroid `M`. -/
scoped infixl:75 " ／ " => Matroid.contract

@[simp] lemma contract_ground (M : Matroid α) (C : Set α) : (M ／ C).E = M.E \ C := rfl

lemma dual_delete_dual (M : Matroid α) (X : Set α) : (M✶ ＼ X)✶ = M ／ X := rfl

@[simp]
lemma dual_delete (M : Matroid α) (X : Set α) : (M ＼ X)✶ = M✶ ／ X := by
  rw [← dual_dual M, dual_delete_dual, dual_dual]

@[simp]
lemma dual_contract (M : Matroid α) (X : Set α) : (M ／ X)✶ = M✶ ＼ X := by
  rw [← dual_delete_dual, dual_dual]

lemma dual_contract_dual (M : Matroid α) (X : Set α) : (M✶ ／ X)✶ = M ＼ X := by
  simp

@[simp]
lemma contract_contract (M : Matroid α) (C₁ C₂ : Set α) : M ／ C₁ ／ C₂ = M ／ (C₁ ∪ C₂) := by
  simp [← dual_inj]

lemma contract_comm (M : Matroid α) (C₁ C₂ : Set α) : M ／ C₁ ／ C₂ = M ／ C₂ ／ C₁ := by
  simp [union_comm]

lemma dual_contract_delete (M : Matroid α) (X Y : Set α) : (M ／ X ＼ Y)✶ = M✶ ＼ X ／ Y := by
  simp

lemma dual_delete_contract (M : Matroid α) (X Y : Set α) : (M ＼ X ／ Y)✶ = M✶ ／ X ＼ Y := by
  simp

lemma contract_eq_self_iff : M ／ C = M ↔ Disjoint C M.E := by
  rw [← dual_delete_dual, ← dual_inj, dual_dual, delete_eq_self_iff, dual_ground]

lemma contractElem_eq_self (he : e ∉ M.E) : M ／ {e} = M := by
  rw [← dual_delete_dual, deleteElem_eq_self (by simpa), dual_dual]

@[simp] lemma contract_empty (M : Matroid α) : M ／ ∅ = M := by
  rw [← dual_delete_dual, delete_empty, dual_dual]

lemma contract_contract_eq_contract_sdiff (M : Matroid α) (C₁ C₂ : Set α) :
    M ／ C₁ ／ C₂ = M ／ C₁ ／ (C₂ \ C₁) := by
  simp

@[deprecated (since := "2026-06-03")]
alias contract_contract_eq_contract_diff := contract_contract_eq_contract_sdiff

lemma contract_eq_contract_iff : M ／ C₁ = M ／ C₂ ↔ C₁ ∩ M.E = C₂ ∩ M.E := by
  rw [← dual_delete_dual, ← dual_delete_dual, dual_inj, delete_eq_delete_iff, dual_ground]

@[simp] lemma contract_inter_ground_eq (M : Matroid α) (C : Set α) : M ／ (C ∩ M.E) = M ／ C := by
  rw [← dual_delete_dual, ← dual_ground, delete_inter_ground_eq, dual_delete_dual]

@[aesop unsafe 10% (rule_sets := [Matroid])]
lemma contract_ground_subset_ground (M : Matroid α) (C : Set α) : (M ／ C).E ⊆ M.E :=
  (M.contract_ground C).trans_subset sdiff_subset

/-! ### Independence and Coindependence -/

lemma coindep_contract_iff : (M ／ C).Coindep X ↔ M.Coindep X ∧ Disjoint X C := by
  rw [coindep_def, dual_contract, delete_indep_iff, ← coindep_def]

lemma Coindep.coindep_contract_of_disjoint (hX : M.Coindep X) (hXC : Disjoint X C) :
    (M ／ C).Coindep X :=
  coindep_contract_iff.2 ⟨hX, hXC⟩

@[simp] lemma contract_isCocircuit_iff :
    (M ／ C).IsCocircuit K ↔ M.IsCocircuit K ∧ Disjoint K C := by
  rw [isCocircuit_def, dual_contract, delete_isCircuit_iff]

lemma Indep.contract_isBase_iff (hI : M.Indep I) :
    (M ／ I).IsBase B ↔ M.IsBase (B ∪ I) ∧ Disjoint B I := by
  have hs : M✶.Spanning (M.E \ I) := by
    rwa [← dual_ground, ← coindep_iff_compl_spanning, dual_coindep_iff]
  have hbase {A : Set α} : M✶.IsBasis A (M.E \ I) ↔ M✶.IsBase A ∧ A ⊆ M.E \ I :=
    (isBase_restrict_iff (M := M✶) (R := ⟨M.E \ I, hs.subset_ground⟩)).symm.trans
      hs.isBase_restrict_iff
  rw [← dual_delete_dual, dual_isBase_iff', delete_ground, dual_ground, delete_isBase_iff,
    subset_sdiff, ← and_assoc, and_congr_left_iff, ← dual_dual M, dual_isBase_iff', dual_dual,
    dual_dual, union_comm, dual_ground, union_subset_iff, and_iff_right hI.subset_ground,
    and_congr_left_iff, sdiff_sdiff, hbase,
    and_iff_left (sdiff_subset_sdiff_right subset_union_left)]
  simp

lemma Indep.contract_indep_iff (hI : M.Indep I) :
    (M ／ I).Indep J ↔ Disjoint J I ∧ M.Indep (J ∪ I) := by
  simp_rw [indep_iff, hI.contract_isBase_iff, union_subset_iff]
  exact ⟨fun ⟨B, ⟨hBI, hdj⟩, hJB⟩ ↦ ⟨disjoint_of_subset_left hJB hdj, _, hBI,
    hJB.trans subset_union_left, subset_union_right⟩,
    fun ⟨hdj, B, hB, hJB, hIB⟩ ↦ ⟨B \ I,⟨by simpa [union_eq_self_of_subset_right hIB],
      disjoint_sdiff_left⟩, subset_sdiff.2 ⟨hJB, hdj⟩ ⟩⟩

lemma IsNonloop.contractElem_indep_iff (he : M.IsNonloop e) :
    (M ／ {e}).Indep I ↔ e ∉ I ∧ M.Indep (insert e I) := by
  simp [he.indep.contract_indep_iff]

lemma Indep.union_indep_iff_contract_indep (hI : M.Indep I) :
    M.Indep (I ∪ J) ↔ (M ／ I).Indep (J \ I) := by
  rw [hI.contract_indep_iff, and_iff_right disjoint_sdiff_left, sdiff_union_self, union_comm]

lemma Indep.diff_indep_contract_of_subset (hJ : M.Indep J) (hIJ : I ⊆ J) :
    (M ／ I).Indep (J \ I) := by
  rwa [← (hJ.subset hIJ).union_indep_iff_contract_indep, union_eq_self_of_subset_left hIJ]

lemma Indep.contract_dep_iff (hI : M.Indep I) :
    (M ／ I).Dep J ↔ Disjoint J I ∧ M.Dep (J ∪ I) := by
  rw [dep_iff, hI.contract_indep_iff, dep_iff, contract_ground, subset_sdiff, disjoint_comm,
    union_subset_iff, and_iff_left hI.subset_ground]
  tauto

/-! ### Bases -/

/-- Contracting a set is the same as contracting a basis for the set, and deleting the rest. -/
lemma IsBasis.contract_eq_contract_delete (hI : M.IsBasis I X) : M ／ X = M ／ I ＼ (X \ I) := by
  nth_rw 1 [← sdiff_union_of_subset hI.subset, ← dual_inj, dual_contract_delete, dual_contract,
    union_comm, ← delete_delete, ext_iff_indep]
  refine ⟨rfl, fun J hJ ↦ ?_⟩
  have hss : X \ I ⊆ (M✶ ＼ I).coloops := fun e he ↦ by
    rw [← dual_contract, dual_coloops, ← IsLoop, ← singleton_dep, hI.indep.contract_dep_iff,
      singleton_union, and_iff_right (by simpa using he.2), hI.indep.insert_dep_iff,
      hI.closure_eq_closure]
    exact sdiff_subset_sdiff_left (M.subset_closure ⟨X, hI.subset_ground⟩) he
  rw [((coloops_indep _).subset hss).contract_indep_iff, delete_indep_iff,
    union_indep_iff_indep_of_subset_coloops hss, and_comm]

lemma Indep.union_isBasis_union_of_contract_isBasis (hI : M.Indep I) (hB : (M ／ I).IsBasis J X) :
    M.IsBasis (J ∪ I) (X ∪ I) := by
  simp_rw [IsBasis, hI.contract_indep_iff, contract_ground, subset_sdiff,
    maximal_subset_iff, and_imp] at hB
  refine hB.1.1.1.2.isBasis_of_maximal_subset (union_subset_union_left _ hB.1.1.2)
    fun K hK hKJ hKX ↦ ?_
  rw [union_subset_iff] at hKJ
  rw [hB.1.2 (t := K \ I) disjoint_sdiff_left (by simpa [sdiff_union_of_subset hKJ.2])
    (sdiff_subset_iff.2 (by rwa [union_comm])) (subset_sdiff.2 ⟨hKJ.1, hB.1.1.1.1⟩),
    sdiff_union_of_subset hKJ.2]

lemma IsBasis'.contract_isBasis'_sdiff_sdiff_of_subset (hIX : M.IsBasis' I X) (hJI : J ⊆ I) :
    (M ／ J).IsBasis' (I \ J) (X \ J) := by
  suffices ∀ ⦃K⦄, Disjoint K J → M.Indep (K ∪ J) → K ⊆ X → I ⊆ K ∪ J → K ⊆ I by
    simpa +contextual [IsBasis', (hIX.indep.subset hJI).contract_indep_iff,
      subset_sdiff, maximal_subset_iff, disjoint_sdiff_left,
      union_eq_self_of_subset_right hJI, hIX.indep, sdiff_subset.trans hIX.subset,
      sdiff_subset_iff, subset_antisymm_iff, union_comm J]
  exact fun K hJK hKJi hKX hIJK ↦ by
    simp [hIX.eq_of_subset_indep hKJi hIJK (union_subset hKX (hJI.trans hIX.subset))]

@[deprecated (since := "2026-06-03")]
alias IsBasis'.contract_isBasis'_diff_diff_of_subset :=
  IsBasis'.contract_isBasis'_sdiff_sdiff_of_subset

lemma IsBasis'.contract_isBasis'_sdiff_of_subset (hIX : M.IsBasis' I X) (hJI : J ⊆ I) :
    (M ／ J).IsBasis' (I \ J) X := by
  simpa [isBasis'_iff_isBasis_inter_ground, inter_sdiff_assoc, ← sdiff_inter_distrib_right] using
    (hIX.contract_isBasis'_sdiff_sdiff_of_subset hJI).isBasis_inter_ground

@[deprecated (since := "2026-06-03")]
alias IsBasis'.contract_isBasis'_diff_of_subset := IsBasis'.contract_isBasis'_sdiff_of_subset

lemma IsBasis.contract_isBasis_sdiff_sdiff_of_subset (hIX : M.IsBasis I X) (hJI : J ⊆ I) :
    (M ／ J).IsBasis (I \ J) (X \ J) := by
  have h := (hIX.isBasis'.contract_isBasis'_sdiff_of_subset hJI).isBasis_inter_ground
  rwa [contract_ground, ← inter_sdiff_assoc, inter_eq_self_of_subset_left hIX.subset_ground] at h

@[deprecated (since := "2026-06-03")]
alias IsBasis.contract_isBasis_diff_diff_of_subset := IsBasis.contract_isBasis_sdiff_sdiff_of_subset

lemma IsBasis.contract_sdiff_isBasis_sdiff (hIX : M.IsBasis I X) (hJY : M.IsBasis J Y)
    (hIJ : I ⊆ J) : (M ／ I).IsBasis (J \ I) (Y \ X) := by
  refine (hJY.contract_isBasis_sdiff_sdiff_of_subset hIJ).isBasis_subset ?_ ?_
  · rw [subset_sdiff, and_iff_right (sdiff_subset.trans hJY.subset),
      hIX.eq_of_subset_indep (hJY.indep.inter_right X) (subset_inter hIJ hIX.subset)
      inter_subset_right, sdiff_self_inter]
    exact disjoint_sdiff_left
  refine sdiff_subset_sdiff_right hIX.subset

@[deprecated (since := "2026-06-03")]
alias IsBasis.contract_diff_isBasis_diff := IsBasis.contract_sdiff_isBasis_sdiff

lemma IsBasis'.contract_isBasis_union_union (h : M.IsBasis' (J ∪ I) (X ∪ I))
    (hJI : Disjoint J I) (hXI : Disjoint X I) : (M ／ I).IsBasis' J X := by
  simpa [hJI.sdiff_eq_left, hXI.sdiff_eq_left] using
    h.contract_isBasis'_sdiff_sdiff_of_subset subset_union_right

lemma IsBasis.contract_isBasis_union_union (h : M.IsBasis (J ∪ I) (X ∪ I))
    (hJI : Disjoint J I) (hXI : Disjoint X I) : (M ／ I).IsBasis J X := by
  refine (isBasis'_iff_isBasis ?_).1 <| h.isBasis'.contract_isBasis_union_union hJI hXI
  rw [contract_ground, subset_sdiff, and_iff_left hXI]
  exact subset_union_left.trans h.subset_ground

lemma IsBasis'.contract_eq_contract_delete (hI : M.IsBasis' I X) : M ／ X = M ／ I ＼ (X \ I) := by
  rw [← contract_inter_ground_eq, hI.isBasis_inter_ground.contract_eq_contract_delete, eq_comm,
    ← delete_inter_ground_eq, contract_ground, sdiff_eq, sdiff_eq, ← inter_inter_distrib_right,
    ← sdiff_eq]

lemma IsBasis'.contract_indep_iff (hI : M.IsBasis' I X) :
    (M ／ X).Indep J ↔ M.Indep (J ∪ I) ∧ Disjoint X J := by
  rw [hI.contract_eq_contract_delete, delete_indep_iff, hI.indep.contract_indep_iff,
    and_comm, ← and_assoc, ← disjoint_union_right, sdiff_union_self,
    union_eq_self_of_subset_right hI.subset, and_comm, disjoint_comm]

lemma IsBasis.contract_indep_iff (hI : M.IsBasis I X) :
    (M ／ X).Indep J ↔ M.Indep (J ∪ I) ∧ Disjoint X J :=
  hI.isBasis'.contract_indep_iff

lemma IsBasis'.contract_dep_iff (hI : M.IsBasis' I X) {D : Set α} :
    (M ／ X).Dep D ↔ M.Dep (D ∪ I) ∧ Disjoint X D := by
  rw [hI.contract_eq_contract_delete, delete_dep_iff, hI.indep.contract_dep_iff, and_comm,
    ← and_assoc, ← disjoint_union_right, sdiff_union_of_subset hI.subset, disjoint_comm, and_comm]

lemma IsBasis.contract_dep_iff (hI : M.IsBasis I X) {D : Set α} :
    (M ／ X).Dep D ↔ M.Dep (D ∪ I) ∧ Disjoint X D :=
  hI.isBasis'.contract_dep_iff

lemma IsBasis.contract_indep_iff_of_disjoint (hI : M.IsBasis I X) (hdj : Disjoint X J) :
    (M ／ X).Indep J ↔ M.Indep (J ∪ I) := by
  rw [hI.contract_indep_iff, and_iff_left hdj]

lemma IsBasis.contract_indep_sdiff_iff (hI : M.IsBasis I X) :
    (M ／ X).Indep (J \ X) ↔ M.Indep ((J \ X) ∪ I) := by
  rw [hI.contract_indep_iff, and_iff_left disjoint_sdiff_right]

@[deprecated (since := "2026-06-03")]
alias IsBasis.contract_indep_diff_iff := IsBasis.contract_indep_sdiff_iff

lemma IsBasis'.contract_indep_sdiff_iff (hI : M.IsBasis' I X) :
    (M ／ X).Indep (J \ X) ↔ M.Indep ((J \ X) ∪ I) := by
  rw [hI.contract_indep_iff, and_iff_left disjoint_sdiff_right]

@[deprecated (since := "2026-06-03")]
alias IsBasis'.contract_indep_diff_iff := IsBasis'.contract_indep_sdiff_iff

lemma IsBasis.contract_isBasis_of_isBasis' (h : M.IsBasis I X) (hJC : M.IsBasis' J C)
    (h_ind : M.Indep (I \ C ∪ J)) : (M ／ C).IsBasis (I \ C) (X \ C) := by
  have hIX := h.subset
  have hJCss := hJC.subset
  rw [hJC.contract_eq_contract_delete, delete_isBasis_iff]
  refine ⟨contract_isBasis_union_union (h_ind.isBasis_of_subset_of_subset_closure ?_ ?_) ?_ ?_, ?_⟩
  rotate_left
  · let U : Iic M.E := ⟨I \ C ∪ J, h_ind.subset_ground⟩
    have hJU : J ⊆ (M.closure U).val := subset_union_right.trans (M.subset_closure U)
    have hCU := hJC.isBasis_inter_ground.subset_closure.trans
      (M.closure_subset_closure_of_subset_closure (X := ⟨J, hJC.indep.subset_ground⟩) hJU)
    have hIU : I ⊆ (M.closure U).val := by
      have hIE := h.indep.subset_ground
      have hleft : I \ C ⊆ (M.closure U).val := subset_union_left.trans (M.subset_closure U)
      tauto_set
    exact union_subset (sdiff_subset.trans (h.subset_closure.trans
      (M.closure_subset_closure_of_subset_closure (X := ⟨I, h.indep.subset_ground⟩) hIU))) hJU
  all_goals tauto_set

lemma IsBasis'.contract_isBasis' (h : M.IsBasis' I X) (hJC : M.IsBasis' J C)
    (h_ind : M.Indep (I \ C ∪ J)) : (M ／ C).IsBasis' (I \ C) (X \ C) := by
  rw [isBasis'_iff_isBasis_inter_ground, contract_ground, ← sdiff_inter_distrib_right]
  exact h.isBasis_inter_ground.contract_isBasis_of_isBasis' hJC h_ind

lemma IsBasis.contract_isBasis (h : M.IsBasis I X) (hJC : M.IsBasis J C)
    (h_ind : M.Indep (I \ C ∪ J)) : (M ／ C).IsBasis (I \ C) (X \ C) :=
  h.contract_isBasis_of_isBasis' hJC.isBasis' h_ind

lemma IsBasis.contract_isBasis_of_disjoint (h : M.IsBasis I X) (hJC : M.IsBasis J C)
    (hdj : Disjoint C X) (h_ind : M.Indep (I ∪ J)) : (M ／ C).IsBasis I X := by
  have h' := h.contract_isBasis hJC
  rwa [(hdj.mono_right h.subset).sdiff_eq_right, hdj.sdiff_eq_right, imp_iff_right h_ind] at h'

lemma IsBasis'.contract_isBasis_of_indep (h : M.IsBasis' I X) (h_ind : M.Indep (I ∪ J)) :
    (M ／ J).IsBasis' (I \ J) (X \ J) :=
  h.contract_isBasis' (h_ind.subset subset_union_right).isBasis_self.isBasis' (by simpa)

lemma IsBasis.contract_isBasis_of_indep (h : M.IsBasis I X) (h_ind : M.Indep (I ∪ J)) :
    (M ／ J).IsBasis (I \ J) (X \ J) :=
  h.contract_isBasis (h_ind.subset subset_union_right).isBasis_self (by simpa)

lemma IsBasis.contract_isBasis_of_disjoint_indep (h : M.IsBasis I X) (hdj : Disjoint J X)
    (h_ind : M.Indep (I ∪ J)) : (M ／ J).IsBasis I X := by
  rw [← hdj.sdiff_eq_right, ← (hdj.mono_right h.subset).sdiff_eq_right]
  exact h.contract_isBasis_of_indep h_ind

lemma Indep.of_contract (hI : (M ／ C).Indep I) : M.Indep I :=
  ((M.exists_isBasis' C).choose_spec.contract_indep_iff.1 hI).1.subset subset_union_left

lemma Dep.of_contract (h : (M ／ C).Dep X) (hC : C ⊆ M.E := by aesop_mat) : M.Dep (C ∪ X) := by
  rw [Dep, and_iff_left (union_subset hC (h.subset_ground.trans sdiff_subset))]
  intro hi
  rw [Dep, (hi.subset subset_union_left).contract_indep_iff, union_comm,
    and_iff_left hi] at h
  exact h.1 (subset_sdiff.1 h.2).2

/-! ### Finiteness -/

instance contract_finite [M.Finite] : (M ／ C).Finite := by
  rw [← dual_delete_dual]
  infer_instance

instance contract_rankFinite [RankFinite M] : RankFinite (M ／ C) :=
  let ⟨B, hB⟩ := (M ／ C).exists_isBase
  ⟨B, hB, hB.indep.of_contract.finite⟩

instance contract_finitary [Finitary M] : Finitary (M ／ C) := by
  obtain ⟨J, hJ⟩ := M.exists_isBasis' C
  suffices (M ／ J).Finitary by
    rw [hJ.contract_eq_contract_delete]
    infer_instance
  exact ⟨fun I hI ↦ hJ.indep.contract_indep_iff.2  ⟨disjoint_left.2 fun e heI ↦
    ((hI {e} (by simpa) (by simp)).subset_ground rfl).2,
    indep_of_forall_finite_subset_indep _ fun K hK hKfin ↦
      (hJ.indep.contract_indep_iff.1 <| hI (K ∩ I)
      inter_subset_right (hKfin.inter_of_left _)).2.subset (by tauto_set)⟩⟩

/-! ### Loops and Coloops -/

lemma contract_eq_delete_of_subset_loops (hX : X ⊆ M.loops) : M ／ X = M ＼ X := by
  simp [(empty_isBasis_iff.2 hX).contract_eq_contract_delete]

lemma contract_eq_delete_of_subset_coloops (hX : X ⊆ M.coloops) : M ／ X = M ＼ X := by
  rw [← dual_inj, dual_delete, contract_eq_delete_of_subset_loops hX, dual_contract]

@[simp]
lemma contract_isLoop_iff_mem_closure :
    (M ／ C).IsLoop e ↔ e ∈ (M.closure ⟨C ∩ M.E, inter_subset_right⟩).val ∧ e ∉ C := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' C
  rw [hI.contract_eq_contract_delete, delete_isLoop_iff, ← singleton_dep,
    hI.indep.contract_dep_iff, singleton_union, hI.indep.insert_dep_iff, hI.closure_eq_closure]
  by_cases heI : e ∈ I
  · simp [heI, hI.subset heI]
  simp [heI, and_comm]

@[simp]
lemma contract_loops_eq (M : Matroid α) (C : Set α) :
    (M ／ C).loops = (M.closure ⟨C ∩ M.E, inter_subset_right⟩).val \ C := by
  simp [Set.ext_iff, ← isLoop_iff, contract_isLoop_iff_mem_closure]

@[simp]
lemma contract_coloops_eq (M : Matroid α) (C : Set α) : (M ／ C).coloops = M.coloops \ C := by
  rw [← dual_delete_dual, dual_coloops, delete_loops_eq, dual_loops]

@[simp]
lemma contract_isColoop_iff : (M ／ C).IsColoop e ↔ M.IsColoop e ∧ e ∉ C := by
  simp [isColoop_iff_mem_coloops]

lemma IsNonloop.of_contract (h : (M ／ C).IsNonloop e) : M.IsNonloop e := by
  rw [← indep_singleton] at h ⊢
  exact h.of_contract

@[simp]
lemma contract_isNonloop_iff :
    (M ／ C).IsNonloop e ↔ e ∈ M.E \ (M.closure ⟨C ∩ M.E, inter_subset_right⟩).val := by
  rw [isNonloop_iff_mem_compl_loops, contract_ground, contract_loops_eq]
  refine ⟨fun ⟨he,heC⟩ ↦ ⟨he.1, fun h ↦ heC ⟨h, he.2⟩⟩,
    fun h ↦ ⟨⟨h.1, fun heC ↦ h.2 ?_⟩, fun h' ↦ h.2 h'.1⟩⟩
  exact (M.subset_closure ⟨C ∩ M.E, inter_subset_right⟩) ⟨heC, h.1⟩

lemma IsBasis.sdiff_subset_loops_contract (hIX : M.IsBasis I X) : X \ I ⊆ (M ／ I).loops := by
  have h : (⟨I ∩ M.E, inter_subset_right⟩ : Iic M.E) = ⟨I, hIX.indep.subset_ground⟩ :=
    Subtype.ext (inter_eq_self_of_subset_left hIX.indep.subset_ground)
  rw [contract_loops_eq, h]
  exact sdiff_subset_sdiff_left hIX.subset_closure

@[deprecated (since := "2026-06-03")]
alias IsBasis.diff_subset_loops_contract := IsBasis.sdiff_subset_loops_contract

/-! ### Closure -/

/-- Contracting the closure of a set is the same as contracting the set,
and then deleting the rest of its elements. -/
lemma contract_closure_eq_contract_delete (M : Matroid α) (C : Iic M.E) :
    M ／ (M.closure C).val = M ／ C.val ＼ ((M.closure C).val \ C.val) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis C.val C.property
  rw [hI.isBasis_closure_right.contract_eq_contract_delete, hI.contract_eq_contract_delete,
    delete_delete, union_comm, sdiff_union_sdiff_cancel (M.subset_closure C) hI.subset]

/-- Closure in the contraction uses the part of the contracted set in the parent ground. -/
@[simp↓]
lemma contract_closure_eq (M : Matroid α) (C : Set α) (X : Iic (M ／ C).E) :
    ((M ／ C).closure X).val = (M.closure ⟨X.val ∪ (C ∩ M.E),
      union_subset (Subset.trans X.property sdiff_subset) inter_subset_right⟩).val \ C := by
  let U : Iic M.E :=
    ⟨X.val ∪ (C ∩ M.E), union_subset (Subset.trans X.property sdiff_subset) inter_subset_right⟩
  have hX : X.val ⊆ M.E \ C := X.property
  have h₁ : (⟨X.val ∩ (M ／ C).E, inter_subset_right⟩ : Iic (M ／ C).E) = X :=
    Subtype.ext (inter_eq_self_of_subset_left X.property)
  have h₂ : (⟨(C ∪ X.val) ∩ M.E, inter_subset_right⟩ : Iic M.E) = U := by
    apply Subtype.ext
    change (C ∪ X.val) ∩ M.E = X.val ∪ (C ∩ M.E)
    tauto_set
  have h := congrArg loops (M.contract_contract C X.val)
  rw [contract_loops_eq, contract_loops_eq, h₁, h₂] at h
  have hmin := (M ／ C).subset_closure X
  have hparent : X.val ⊆ (M.closure U).val := subset_union_left.trans (M.subset_closure U)
  change ((M ／ C).closure X).val = (M.closure U).val \ C
  tauto_set

/-- For a grounded contraction, close the union in the parent and remove the contracted set
to obtain a subset of the contracted ground. -/
lemma contract_closure_eq_of_subset_ground (M : Matroid α) (C : Iic M.E)
    (X : Iic (M ／ C.val).E) :
    (M ／ C.val).closure X =
      ⟨(M.closure ⟨X.val ∪ C.val,
        union_subset (Subset.trans X.property sdiff_subset) C.property⟩).val \ C.val,
        sdiff_subset_sdiff_left (M.closure _).property⟩ := by
  have h : (⟨X.val ∪ (C.val ∩ M.E),
      union_subset (Subset.trans X.property sdiff_subset) inter_subset_right⟩ : Iic M.E) =
      ⟨X.val ∪ C.val, union_subset (Subset.trans X.property sdiff_subset) C.property⟩ :=
    Subtype.ext (congrArg (X.val ∪ ·) (inter_eq_self_of_subset_left C.property))
  apply Subtype.ext
  rw [contract_closure_eq, h]

/-- The flats of a contraction lift to the parent flats containing the contracted set. -/
lemma contract_isFlat_iff (M : Matroid α) (C : Iic M.E) (X : Iic (M ／ C.val).E) :
    (M ／ C.val).IsFlat X.val ↔ M.IsFlat (X.val ∪ C.val) := by
  let U : Iic M.E := ⟨X.val ∪ C.val, union_subset (Subset.trans X.property sdiff_subset) C.property⟩
  rw [isFlat_iff_closure_eq (X := X), contract_closure_eq_of_subset_ground,
    isFlat_iff_closure_eq (X := U), Subtype.ext_iff, Subtype.ext_iff]
  change (M.closure U).val \ C.val = X.val ↔ (M.closure U).val = X.val ∪ C.val
  have hX : X.val ⊆ M.E \ C.val := X.property
  have hC : C.val ⊆ (M.closure U).val := subset_union_right.trans (M.subset_closure U)
  constructor <;> intro h <;> tauto_set

lemma contract_spanning_iff (hC : C ⊆ M.E := by aesop_mat) :
    (M ／ C).Spanning X ↔ M.Spanning (X ∪ C) ∧ Disjoint X C := by
  by_cases hX : X ⊆ M.E \ C
  · have hU := union_subset (hX.trans sdiff_subset) hC
    rw [spanning_iff_closure_eq hX, M.contract_closure_eq_of_subset_ground ⟨C, hC⟩ ⟨X, hX⟩,
      spanning_iff_closure_eq hU, and_iff_left (subset_sdiff.mp hX).2]
    change (M.closure ⟨X ∪ C, hU⟩).val \ C = M.E \ C ↔ _
    have hsub : C ⊆ (M.closure ⟨X ∪ C, hU⟩).val :=
      subset_union_right.trans (M.subset_closure ⟨X ∪ C, hU⟩)
    constructor <;> intro h <;> tauto_set
  exact iff_of_false (fun h ↦ hX h.subset_ground) fun h ↦
    hX (subset_sdiff.mpr ⟨subset_union_left.trans h.1.subset_ground, h.2⟩)

/-- A version of `Matroid.contract_spanning_iff` without the ground-set hypothesis. -/
lemma contract_spanning_iff' : (M ／ C).Spanning X ↔ M.Spanning (X ∪ (C ∩ M.E)) ∧ Disjoint X C := by
  rw [← contract_inter_ground_eq, contract_spanning_iff, and_congr_right_iff]
  refine fun h ↦ ⟨fun hdj ↦ ?_, Disjoint.mono_right inter_subset_left⟩
  rw [← sdiff_union_inter C M.E, disjoint_union_right, and_iff_left hdj]
  exact disjoint_sdiff_right.mono_left (subset_union_left.trans h.subset_ground)

lemma Spanning.contract (hX : M.Spanning X) (C : Set α) : (M ／ C).Spanning (X \ C) := by
  have hXE := hX.subset_ground
  rw [contract_spanning_iff', and_iff_left disjoint_sdiff_left]
  exact hX.superset (by tauto_set) (by tauto_set)

lemma Spanning.contract_eq_loopyOn (hX : M.Spanning X) : M ／ X = loopyOn (M.E \ X) := by
  have h : (⟨X ∩ M.E, inter_subset_right⟩ : Iic M.E) = ⟨X, hX.subset_ground⟩ :=
    Subtype.ext (inter_eq_self_of_subset_left hX.subset_ground)
  rw [eq_loopyOn_iff_loops_eq, contract_loops_eq, h, hX.closure_eq]
  exact ⟨rfl, rfl⟩

/-! ### Circuits -/

lemma IsCircuit.contract_isCircuit (hK : M.IsCircuit K) (hC : C ⊂ K) :
    (M ／ C).IsCircuit (K \ C) := by
  suffices ∀ e ∈ K, e ∉ C → M.Indep (K \ {e} ∪ C) by
    simpa [isCircuit_iff_dep_forall_sdiff_singleton_indep, sdiff_sdiff_comm (s := K) (t := C),
    dep_iff, (hK.ssubset_indep hC).contract_indep_iff, sdiff_subset_sdiff_left hK.subset_ground,
    disjoint_sdiff_left, sdiff_union_of_subset hC.subset, hK.not_indep]
  exact fun e heK heC ↦ (hK.sdiff_singleton_indep heK).subset <| by
    simp [subset_sdiff_singleton hC.subset heC]

lemma IsCircuit.contractElem_isCircuit (hC : M.IsCircuit C) (hnt : C.Nontrivial) (heC : e ∈ C) :
    (M ／ {e}).IsCircuit (C \ {e}) :=
  hC.contract_isCircuit (ssubset_of_ne_of_subset hnt.ne_singleton.symm (by simpa))

lemma IsCircuit.contract_dep (hK : M.IsCircuit K) (hCK : Disjoint C K) : (M ／ C).Dep K := by
  obtain ⟨I, hI⟩ := M.exists_isBasis (C ∩ M.E)
  rw [← contract_inter_ground_eq, Dep, hI.contract_indep_iff,
    and_iff_left (hCK.mono_left inter_subset_left), contract_ground, subset_sdiff,
    and_iff_left (hCK.symm.mono_right inter_subset_left), and_iff_left hK.subset_ground]
  exact fun hi ↦ hK.dep.not_indep (hi.subset subset_union_left)

lemma IsCircuit.contract_dep_of_not_subset (hK : M.IsCircuit K) {C : Set α} (hKC : ¬ K ⊆ C) :
    (M ／ C).Dep (K \ C) := by
  have h' := hK.contract_isCircuit (C := C ∩ K) (inter_subset_right.ssubset_of_ne (by simpa))
  simp only [sdiff_inter_self_eq_sdiff] at h'
  have hwin := h'.contract_dep (C := C \ K) disjoint_sdiff_sdiff
  rwa [contract_contract, inter_union_sdiff] at hwin

lemma IsCircuit.contract_sdiff_isCircuit (hC : M.IsCircuit C) (hK : K.Nonempty) (hKC : K ⊆ C) :
    (M ／ (C \ K)).IsCircuit K := by
  simpa [inter_eq_self_of_subset_right hKC] using hC.contract_isCircuit (C := C \ K) <|
    by rwa [sdiff_ssubset_left_iff, inter_eq_self_of_subset_right hKC]

@[deprecated (since := "2026-06-03")]
alias IsCircuit.contract_diff_isCircuit := IsCircuit.contract_sdiff_isCircuit

/-- If `C` is a circuit of `M ／ K`, then `M` has a circuit in the interval `[C, C ∪ K]`. -/
lemma IsCircuit.exists_subset_isCircuit_of_contract (hC : (M ／ K).IsCircuit C) :
    ∃ C', M.IsCircuit C' ∧ C ⊆ C' ∧ C' ⊆ C ∪ K := by
  wlog hKi : M.Indep K generalizing K with aux
  · obtain ⟨I, hI⟩ := M.exists_isBasis' K
    rw [hI.contract_eq_contract_delete, delete_isCircuit_iff] at hC
    obtain ⟨C', hC', hCC', hC'ss⟩ := aux hC.1 hI.indep
    exact ⟨C', hC', hCC', hC'ss.trans (union_subset_union_right _ hI.subset)⟩
  obtain ⟨hCE : C ⊆ M.E, hCK : Disjoint C K⟩ := subset_sdiff.1 hC.subset_ground
  obtain ⟨C', hC'ss, hC'⟩ := (hKi.contract_dep_iff.1 hC.dep).2.exists_isCircuit_subset
  refine ⟨C', hC', ?_, hC'ss⟩
  have hdep2 : (M ／ K).Dep (C' \ K) := by
    rw [hKi.contract_dep_iff, and_iff_right disjoint_sdiff_left]
    refine hC'.dep.superset (by simp)
  rw [← (hC.eq_of_dep_subset hdep2 (sdiff_subset_iff.2 (union_comm _ _ ▸ hC'ss)))]
  exact sdiff_subset

lemma IsCocircuit.of_contract (hK : (M ／ C).IsCocircuit K) : M.IsCocircuit K := by
  rw [isCocircuit_def, dual_contract] at hK
  exact hK.of_delete

lemma IsCocircuit.delete_isCocircuit {D : Set α} (hK : M.IsCocircuit K) (hD : D ⊂ K) :
    (M ＼ D).IsCocircuit (K \ D) := by
  rw [isCocircuit_def, dual_delete]
  exact hK.isCircuit.contract_isCircuit hD

lemma IsCocircuit.delete_sdiff_isCocircuit {X : Set α} (hK : M.IsCocircuit K) (hXK : X ⊆ K)
    (hX : X.Nonempty) : (M ＼ (K \ X)).IsCocircuit X := by
  rw [isCocircuit_def, dual_delete]
  exact hK.isCircuit.contract_sdiff_isCircuit hX hXK

@[deprecated (since := "2026-06-03")]
alias IsCocircuit.delete_diff_isCocircuit := IsCocircuit.delete_sdiff_isCocircuit

/-! ### Commutativity -/

lemma contract_delete_sdiff (M : Matroid α) (C D : Set α) : M ／ C ＼ D = M ／ C ＼ (D \ C) := by
  rw [delete_eq_delete_iff, contract_ground, sdiff_eq, sdiff_eq, ← inter_inter_distrib_right,
    inter_assoc]

@[deprecated (since := "2026-06-03")] alias contract_delete_diff := contract_delete_sdiff

/-- To restrict a contraction to `R`, first restrict the parent to `R.val ∪ (C ∩ M.E)`.
Contracting `C` in this intermediate restriction leaves exactly the ground `R.val`. -/
lemma contract_restrict_eq_restrict_contract (M : Matroid α) (R : Set.Iic (M ／ C).E) :
    (M ／ C ↾ R).val =
      (M ↾ ⟨R.val ∪ (C ∩ M.E), union_subset
        (Set.Subset.trans R.property (M.contract_ground_subset_ground C))
        inter_subset_right⟩).val ／ C := by
  have hR : R.val ⊆ M.E \ C := R.property
  let S : Set.Iic M.E :=
    ⟨R.val ∪ (C ∩ M.E), union_subset (hR.trans sdiff_subset) inter_subset_right⟩
  obtain ⟨J, hJ⟩ := M.exists_isBasis' C
  have hJS : (M ↾ S).val.IsBasis' J C := by
    rw [isBasis'_restrict_iff, isBasis'_iff_isBasis_inter_ground,
      show C ∩ S.val ∩ M.E = C ∩ M.E by dsimp [S]; tauto_set]
    exact hJ.isBasis_inter_ground
  change (M ／ C ↾ R).val = (M ↾ S).val ／ C
  refine ext_indep ?_ fun I (hI : I ⊆ R.val) ↦ ?_
  · change R.val = (R.val ∪ (C ∩ M.E)) \ C
    ext e
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    exact ⟨fun he ↦ ⟨Or.inl he, (hR he).2⟩,
      fun he ↦ he.1.resolve_right fun h ↦ he.2 h.1⟩
  have hIJ : I ∪ J ⊆ S.val :=
    union_subset_union hI hJ.isBasis_inter_ground.subset
  rw [restrict_indep_iff, and_iff_left hI, hJ.contract_indep_iff, hJS.contract_indep_iff,
    restrict_indep_iff, and_iff_left hIJ]

/-- Restriction commutes with contraction when the retained ground contains the
contracted elements of the parent. Elements of `C` outside `M.E` have no effect. -/
lemma restrict_contract_eq_contract_restrict (M : Matroid α) (R : Set.Iic M.E)
    (hCR : C ∩ M.E ⊆ R.val) :
    (M ↾ R).val ／ C = (M ／ C ↾ ⟨R.val \ C, sdiff_subset_sdiff_left R.property⟩).val := by
  rw [contract_restrict_eq_restrict_contract]
  apply congrArg (fun S : Set.Iic M.E ↦ (M ↾ S).val ／ C)
  apply Subtype.ext
  change R.val = R.val \ C ∪ (C ∩ M.E)
  have hCE : C ∩ M.E = R.val ∩ C :=
    Subset.antisymm (subset_inter hCR inter_subset_left)
      (subset_inter inter_subset_right (inter_subset_left.trans R.property))
  rw [hCE, sdiff_union_inter]

/-- Contraction and deletion commute for disjoint sets. -/
lemma contract_delete_comm (M : Matroid α) (hCD : Disjoint C D) : M ／ C ＼ D = M ＼ D ／ C := by
  let R : Set.Iic M.E := ⟨M.E \ D, sdiff_subset⟩
  have hCR : C ∩ M.E ⊆ R.val :=
    subset_sdiff.mpr ⟨inter_subset_right, hCD.mono_left inter_subset_left⟩
  rw [delete_eq_restrict, delete_eq_restrict, restrict_contract_eq_contract_restrict M R hCR]
  apply congrArg (fun S : Set.Iic (M ／ C).E ↦ (M ／ C ↾ S).val)
  apply Subtype.ext
  exact Set.sdiff_sdiff_comm

/-- A version of `contract_delete_comm` without the disjointness hypothesis,
and hence a less simple RHS. -/
lemma contract_delete_comm' (M : Matroid α) (C D : Set α) : M ／ C ＼ D = M ＼ (D \ C) ／ C := by
  rw [contract_delete_sdiff, contract_delete_comm _ disjoint_sdiff_right]

lemma delete_contract_eq_sdiff (M : Matroid α) (D C : Set α) : M ＼ D ／ C = M ＼ D ／ (C \ D) := by
  rw [contract_eq_contract_iff, delete_ground, ← sdiff_inter_distrib_right, sdiff_eq, sdiff_eq,
    inter_assoc]

@[deprecated (since := "2026-06-03")] alias delete_contract_eq_diff := delete_contract_eq_sdiff

/-- A version of `delete_contract_comm'` without the disjointness hypothesis,
and hence a less simple RHS. -/
lemma delete_contract_comm' (M : Matroid α) (D C : Set α) : M ＼ D ／ C = M ／ (C \ D) ＼ D := by
  rw [delete_contract_eq_sdiff, ← contract_delete_comm _ disjoint_sdiff_left]

/-- A version of `contract_delete_contract` without the disjointness hypothesis,
and hence a less simple RHS. -/
lemma contract_delete_contract' (M : Matroid α) (C D C' : Set α) :
    M ／ C ＼ D ／ C' = M ／ (C ∪ C' \ D) ＼ D := by
  rw [delete_contract_eq_sdiff, ← contract_delete_comm _ disjoint_sdiff_left, contract_contract]

lemma contract_delete_contract (M : Matroid α) (C D C' : Set α) (h : Disjoint C' D) :
    M ／ C ＼ D ／ C' = M ／ (C ∪ C') ＼ D := by rw [contract_delete_contract', sdiff_eq_left.mpr h]

/-- A version of `contract_delete_contract_delete` without the disjointness hypothesis,
and hence a less simple RHS. -/
lemma contract_delete_contract_delete' (M : Matroid α) (C D C' D' : Set α) :
    M ／ C ＼ D ／ C' ＼ D' = M ／ (C ∪ C' \ D) ＼ (D ∪ D') := by
  rw [contract_delete_contract', delete_delete]

lemma contract_delete_contract_delete (M : Matroid α) (C D C' D' : Set α) (h : Disjoint C' D) :
    M ／ C ＼ D ／ C' ＼ D' = M ／ (C ∪ C') ＼ (D ∪ D') := by
  rw [contract_delete_contract_delete', sdiff_eq_left.mpr h]

/-- A version of `delete_contract_delete` without the disjointness hypothesis,
and hence a less simple RHS. -/
lemma delete_contract_delete' (M : Matroid α) (D C D' : Set α) :
    M ＼ D ／ C ＼ D' = M ／ (C \ D) ＼ (D ∪ D') := by
  rw [delete_contract_comm', delete_delete]

lemma delete_contract_delete (M : Matroid α) (D C D' : Set α) (h : Disjoint C D) :
    M ＼ D ／ C ＼ D' = M ／ C ＼ (D ∪ D') := by
  rw [delete_contract_delete', sdiff_eq_left.mpr h]

end Contract

end Matroid
