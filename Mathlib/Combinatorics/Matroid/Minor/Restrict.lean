/-
Copyright (c) 2023 Peter Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Nelson
-/
module

public import Mathlib.Combinatorics.Matroid.Dual

/-!
# Matroid restriction

For a subset `R : Set.Iic M.E` of the ground set, `M ↾ R` is the restriction of `M` to `R`.
Its underlying matroid `(M ↾ R).val` has ground `R.val` and independent sets exactly
the independent subsets of `R.val` in `M`. In particular, its bases are the bases of
`R.val` in `M`. This construction also works for infinite ground sets.

Write `N ≤r M` when the ground of `N` lies in that of `M` and independence in `N`
is induced by `M`. The proof `(M ↾ R).property` records this relation. The restriction
order on `Matroidᵣ α` is separate from the minor order on `Matroid α`.
The order isomorphism `M.restrictOrderIso` identifies the subsets of `M.E` with
the restrictions of `M`.

To enlarge the ground to a superset `E : Set.Ici M.E` while keeping the same bases,
use `M.extendByLoops E`. Each new element is a loop. For an arbitrary ambient set `X`,
one can first restrict to `X ∩ M.E` and then explicitly extend the result to `X`.

## References

* Bruhn, Diestel, Kriesell, Pendavingh and Wollan,
  [Axioms for infinite matroids][infiniteMatroids], Theorem 3.4.

[infiniteMatroids]: https://www.math.uni-hamburg.de/home/diestel/papers/matroidaxioms.pdf
-/

@[expose] public section

assert_not_exists Field

open Set

namespace Matroid

variable {α : Type*} {M N : Matroid α} {I X Y : Set α}

/-- A restriction has a smaller or equal ground and inherits independence on that ground. -/
def IsRestriction (N M : Matroid α) : Prop :=
  N.E ⊆ M.E ∧ ∀ I, N.Indep I ↔ M.Indep I ∧ I ⊆ N.E

/-- A proper restriction of a matroid. -/
def IsStrictRestriction (N M : Matroid α) : Prop := IsRestriction N M ∧ ¬ IsRestriction M N

/-- `N ≤r M` means that `N` is a restriction of `M`. -/
scoped infix:50 " ≤r " => IsRestriction

/-- `N <r M` means that `N` is a proper restriction of `M`. -/
scoped infix:50 " <r " => IsStrictRestriction

theorem IsRestriction.subset (h : N ≤r M) : N.E ⊆ M.E := h.1

theorem IsRestriction.indep_iff (h : N ≤r M) : N.Indep I ↔ M.Indep I ∧ I ⊆ N.E := h.2 I

theorem IsRestriction.refl : M ≤r M :=
  ⟨Subset.rfl, fun _ ↦ ⟨fun h ↦ ⟨h, h.subset_ground⟩, And.left⟩⟩

theorem IsRestriction.trans {P : Matroid α} (h : N ≤r M) (h' : M ≤r P) : N ≤r P := by
  refine ⟨h.subset.trans h'.subset, fun I ↦ ?_⟩
  rw [h.indep_iff, h'.indep_iff, and_assoc]
  exact and_congr_right fun _ ↦ and_iff_right_of_imp fun hI ↦ hI.trans h.subset

theorem IsRestriction.antisymm (h : N ≤r M) (h' : M ≤r N) : N = M :=
  ext_indep (h.subset.antisymm h'.subset) fun _ hI ↦ h.indep_iff.trans (and_iff_left hI)

section restrict

/-- The `IndepMatroid` whose independent sets are the independent subsets of `R`. -/
@[simps] def restrictIndepMatroid (M : Matroid α) (R : Set.Iic M.E) : IndepMatroid α where
  E := R.val
  Indep I := M.Indep I ∧ I ⊆ R.val
  indep_empty := ⟨M.empty_indep, empty_subset _⟩
  indep_subset := fun _ _ h hIJ ↦ ⟨h.1.subset hIJ, hIJ.trans h.2⟩
  indep_aug := by
    rintro I I' ⟨hI, hIY⟩ (hIn : ¬ M.IsBasis' I R.val) (hI' : M.IsBasis' I' R.val)
    rw [isBasis'_iff_isBasis R.property] at hIn hI'
    obtain ⟨B', hB', rfl⟩ := hI'.exists_isBase
    obtain ⟨B, hB, hIB, hBIB'⟩ := hI.exists_isBase_subset_union_isBase hB'
    rw [hB'.inter_isBasis_iff_compl_inter_isBasis_dual R.property, sdiff_inter_sdiff] at hI'
    have hss : M.E \ (B' ∪ R.val) ⊆ M.E \ (B ∪ R.val) := by
      apply sdiff_subset_sdiff_right
      rw [union_subset_iff, and_iff_left subset_union_right, union_comm]
      exact hBIB'.trans (union_subset_union_left _ hIY)
    have hi : M✶.Indep (M.E \ (B ∪ R.val)) := by
      rw [dual_indep_iff_exists]
      exact ⟨B, hB, disjoint_of_subset_right subset_union_left disjoint_sdiff_left⟩
    have h_eq := hI'.eq_of_subset_indep hi hss
      (sdiff_subset_sdiff_right subset_union_right)
    rw [h_eq, ← sdiff_inter_sdiff,
      ← hB.inter_isBasis_iff_compl_inter_isBasis_dual R.property] at hI'
    obtain ⟨J, hJ, hIJ⟩ := hI.subset_isBasis_of_subset
      (subset_inter hIB hIY) (inter_subset_right.trans R.property)
    obtain rfl := hI'.indep.eq_of_isBasis hJ
    have hIJ' : I ⊂ B ∩ R.val := hIJ.ssubset_of_ne (fun he ↦ hIn (by rwa [he]))
    obtain ⟨e, he⟩ := exists_of_ssubset hIJ'
    exact ⟨e, ⟨⟨(hBIB' he.1.1).elim (fun h ↦ (he.2 h).elim) id, he.1.2⟩, he.2⟩,
      hI'.indep.subset (insert_subset he.1 hIJ), insert_subset he.1.2 hIY⟩
  indep_maximal := by
    rintro A hAR I ⟨hI, _⟩ hIA
    obtain ⟨J, hJ, hIJ⟩ := hI.subset_isBasis'_of_subset hIA
    use J
    simp only [hIJ, and_assoc, maximal_subset_iff, hJ.indep, hJ.subset, and_imp, true_and,
      hJ.subset.trans hAR]
    exact fun K hK _ hKA hJK ↦ hJ.eq_of_subset_indep hK hJK hKA
  subset_ground _ := And.right

/-- Restriction to a subset of the ground, together with its restriction-order witness. -/
def restrict (M : Matroid α) (R : Set.Iic M.E) : {N : Matroid α // N ≤r M} :=
  ⟨(M.restrictIndepMatroid R).matroid, R.property, fun _ ↦ Iff.rfl⟩

/-- `M ↾ R` restricts `M` to the grounded subset `R`. -/
scoped infixl:65 " ↾ " => Matroid.restrict

variable {R : Set.Iic M.E}

@[simp] theorem restrict_ground_eq : (M ↾ R).val.E = R.val := rfl

@[simp] theorem restrict_indep_iff :
    (M ↾ R).val.Indep I ↔ M.Indep I ∧ I ⊆ R.val := Iff.rfl

theorem Indep.indep_restrict_of_subset (h : M.Indep I) (hIR : I ⊆ R.val) :
    (M ↾ R).val.Indep I :=
  restrict_indep_iff.mpr ⟨h, hIR⟩

theorem Indep.of_restrict (hI : (M ↾ R).val.Indep I) : M.Indep I :=
  (restrict_indep_iff.1 hI).1

theorem restrict_finite (hR : R.val.Finite) : (M ↾ R).val.Finite := ⟨hR⟩

@[simp] theorem restrict_dep_iff : (M ↾ R).val.Dep X ↔ ¬ M.Indep X ∧ X ⊆ R.val := by
  rw [Dep, restrict_indep_iff, restrict_ground_eq]
  tauto

@[simp] theorem restrict_ground_eq_self (M : Matroid α) :
    (M ↾ ⟨M.E, Subset.rfl⟩).val = M :=
  ext_indep rfl fun _ hI ↦ restrict_indep_iff.trans (and_iff_left hI)

theorem restrict_restrict_eq (M : Matroid α) (R : Set.Iic M.E) (T : Set.Iic R.val) :
    ((M ↾ R).val ↾ T).val =
      (M ↾ ⟨T.val, Set.Subset.trans T.property R.property⟩).val := by
  refine ext_indep rfl fun I _ ↦ ?_
  change (M.Indep I ∧ I ⊆ R.val) ∧ I ⊆ T.val ↔ M.Indep I ∧ I ⊆ T.val
  exact and_congr_left fun hI ↦ and_iff_left (hI.trans T.property)

@[simp] theorem isBase_restrict_iff : (M ↾ R).val.IsBase I ↔ M.IsBasis I R.val :=
  isBasis'_iff_isBasis R.property

theorem isBase_restrict_inter_ground_iff :
    (M ↾ ⟨X ∩ M.E, inter_subset_right⟩).val.IsBase I ↔ M.IsBasis' I X :=
  isBase_restrict_iff.trans isBasis'_iff_isBasis_inter_ground.symm

theorem IsBasis'.isBase_restrict (hI : M.IsBasis' I X) :
    (M ↾ ⟨X ∩ M.E, inter_subset_right⟩).val.IsBase I :=
  isBase_restrict_inter_ground_iff.mpr hI

theorem IsBasis.isBase_restrict (hI : M.IsBasis I X) :
    (M ↾ ⟨X, hI.subset_ground⟩).val.IsBase I :=
  isBase_restrict_iff.mpr hI

instance restrict_rankFinite [M.RankFinite] (R : Set.Iic M.E) : (M ↾ R).val.RankFinite :=
  let ⟨_, hB⟩ := (M ↾ R).val.exists_isBase
  hB.rankFinite_of_finite (hB.indep.of_restrict.finite)

instance restrict_finitary [Finitary M] (R : Set.Iic M.E) : Finitary (M ↾ R).val := by
  refine ⟨fun I hI ↦ ?_⟩
  simp only [restrict_indep_iff] at *
  rw [indep_iff_forall_finite_subset_indep]
  exact ⟨fun J hJ hJfin ↦ (hI J hJ hJfin).1,
    fun e heI ↦ singleton_subset_iff.1 (hI _ (by simpa) (toFinite _)).2⟩

theorem isBasis'_restrict_iff :
    (M ↾ R).val.IsBasis' I X ↔ M.IsBasis' I (X ∩ R.val) := by
  simp_rw [IsBasis', maximal_iff, restrict_indep_iff, subset_inter_iff, and_imp]
  tauto

theorem isBasis_restrict_iff : (M ↾ R).val.IsBasis I X ↔ M.IsBasis I X ∧ X ⊆ R.val := by
  rw [isBasis_iff_isBasis'_subset_ground, isBasis'_restrict_iff, restrict_ground_eq,
    and_congr_left_iff]
  intro hXR
  rw [inter_eq_self_of_subset_left hXR, isBasis'_iff_isBasis (hXR.trans R.property)]

theorem IsBasis.isBasis_restrict_of_subset (hI : M.IsBasis I X) (hXR : X ⊆ R.val) :
    (M ↾ R).val.IsBasis I X :=
  isBasis_restrict_iff.mpr ⟨hI, hXR⟩

theorem restrict_eq_restrict_iff {S : Set.Iic N.E} :
    (M ↾ R).val = (N ↾ S).val ↔
      R.val = S.val ∧ ∀ I, I ⊆ R.val → (M.Indep I ↔ N.Indep I) := by
  rw [ext_iff_indep, restrict_ground_eq, restrict_ground_eq, and_congr_right_iff]
  intro he
  simp only [restrict_indep_iff, ← he]
  exact forall_congr' fun _ ↦ forall_congr' fun hi ↦ by simp only [and_iff_left hi]

@[simp] theorem restrict_eq_self_iff : (M ↾ R).val = M ↔ R.val = M.E :=
  ⟨fun h ↦ congrArg Matroid.E h, fun h ↦
    ext_indep h fun _ hI ↦ restrict_indep_iff.trans (and_iff_left hI)⟩

end restrict

section IsRestriction

/-- A type synonym for matroids with the isRestriction order.
(The `PartialOrder` on `Matroid α` is reserved for the minor order) -/
@[ext] structure Matroidᵣ (α : Type*) where ofMatroid ::
  /-- The underlying `Matroid` -/
  toMatroid : Matroid α

instance {α : Type*} : CoeOut (Matroidᵣ α) (Matroid α) where
  coe := Matroidᵣ.toMatroid

@[simp] theorem Matroidᵣ.coe_inj {M₁ M₂ : Matroidᵣ α} :
    (M₁ : Matroid α) = (M₂ : Matroid α) ↔ M₁ = M₂ := Matroidᵣ.ext_iff.symm

instance {α : Type*} : PartialOrder (Matroidᵣ α) where
  le M N := M.toMatroid ≤r N.toMatroid
  le_refl M := IsRestriction.refl (M := M.toMatroid)
  le_trans M N P h h' := IsRestriction.trans
    (N := M.toMatroid) (M := N.toMatroid) (P := P.toMatroid) h h'
  le_antisymm M N h h' := Matroidᵣ.ext
    (IsRestriction.antisymm (N := M.toMatroid) (M := N.toMatroid) h h')

@[simp] protected theorem Matroidᵣ.le_iff {M M' : Matroidᵣ α} :
    M ≤ M' ↔ (M : Matroid α) ≤r (M' : Matroid α) := Iff.rfl

@[simp] protected theorem Matroidᵣ.lt_iff {M M' : Matroidᵣ α} :
    M < M' ↔ (M : Matroid α) <r (M' : Matroid α) := Iff.rfl

theorem ofMatroid_le_iff {M M' : Matroid α} :
    Matroidᵣ.ofMatroid M ≤ Matroidᵣ.ofMatroid M' ↔ M ≤r M' := by
  simp

theorem ofMatroid_lt_iff {M M' : Matroid α} :
    Matroidᵣ.ofMatroid M < Matroidᵣ.ofMatroid M' ↔ M <r M' := by
  simp

theorem restrict_isRestriction (M : Matroid α) (R : Set.Iic M.E) :
    (M ↾ R).val ≤r M :=
  (M ↾ R).property

theorem IsRestriction.eq_restrict (h : N ≤r M) : (M ↾ ⟨N.E, h.subset⟩).val = N :=
  ext_indep rfl fun _ _ ↦ h.indep_iff.symm

theorem IsRestriction.exists_eq_restrict (h : N ≤r M) :
    ∃ R : Set.Iic M.E, N = (M ↾ R).val :=
  ⟨⟨N.E, h.subset⟩, h.eq_restrict.symm⟩

theorem isRestriction_iff_exists : N ≤r M ↔ ∃ R : Set.Iic M.E, N = (M ↾ R).val := by
  refine ⟨IsRestriction.exists_eq_restrict, ?_⟩
  rintro ⟨R, rfl⟩
  exact (M ↾ R).property

/-- A grounded subset determines exactly one restriction. -/
theorem existsUnique_restrict (M : Matroid α) (R : Set.Iic M.E) :
    ∃! N : Matroid α, N ≤r M ∧ N.E = R.val := by
  refine ⟨(M ↾ R).val, ⟨(M ↾ R).property, rfl⟩, fun N h ↦ ext_indep h.2 fun I _ ↦ ?_⟩
  rw [h.1.indep_iff, restrict_indep_iff, h.2]

theorem IsRestriction.of_subset (M : Matroid α) {R S : Set.Iic M.E} (h : R ≤ S) :
    (M ↾ R).val ≤r (M ↾ S).val := by
  refine ⟨h, fun I ↦ ?_⟩
  rw [restrict_indep_iff, restrict_indep_iff, restrict_ground_eq, and_assoc]
  exact and_congr_right fun _ ↦ (and_iff_right_of_imp fun hI ↦ hI.trans h).symm

/-- Restrictions of a fixed matroid are ordered exactly by their grounds. -/
def restrictOrderIso (M : Matroid α) : Set.Iic M.E ≃o Set.Iic (Matroidᵣ.ofMatroid M) where
  toFun R := ⟨Matroidᵣ.ofMatroid (M ↾ R).val, (M ↾ R).property⟩
  invFun N := ⟨N.val.toMatroid.E, (show N.val.toMatroid ≤r M from N.property).subset⟩
  left_inv _ := rfl
  right_inv N := Subtype.ext (Matroidᵣ.ext (IsRestriction.eq_restrict N.property))
  map_rel_iff' := by
    intro R S
    change (M ↾ R).val ≤r (M ↾ S).val ↔ R ≤ S
    exact ⟨fun h ↦ h.subset, IsRestriction.of_subset M⟩

@[simp] theorem restrictOrderIso_apply (M : Matroid α) (R : Set.Iic M.E) :
    (M.restrictOrderIso R).val.toMatroid = (M ↾ R).val := rfl

@[simp] theorem restrictOrderIso_symm_apply (M : Matroid α) (N : Set.Iic (Matroidᵣ.ofMatroid M)) :
    (M.restrictOrderIso.symm N).val = N.val.toMatroid.E := rfl

theorem IsStrictRestriction.isRestriction (h : N <r M) : N ≤r M :=
  h.1

theorem IsStrictRestriction.ne (h : N <r M) : N ≠ M := by
  rintro rfl; rw [← ofMatroid_lt_iff] at h; simp at h

theorem IsStrictRestriction.irrefl (M : Matroid α) : ¬ (M <r M) :=
  fun h ↦ h.ne rfl

theorem IsStrictRestriction.ssubset (h : N <r M) : N.E ⊂ M.E := by
  refine h.isRestriction.subset.ssubset_of_ne fun he ↦ h.ne ?_
  exact ext_indep he fun _ hI ↦ h.isRestriction.indep_iff.trans (and_iff_left hI)

theorem IsStrictRestriction.eq_restrict (h : N <r M) :
    (M ↾ ⟨N.E, h.isRestriction.subset⟩).val = N :=
  h.isRestriction.eq_restrict

theorem IsStrictRestriction.exists_eq_restrict (h : N <r M) :
    ∃ R : Set.Iic M.E, R.val ⊂ M.E ∧ N = (M ↾ R).val :=
  ⟨⟨N.E, h.isRestriction.subset⟩, h.ssubset, h.eq_restrict.symm⟩

theorem IsRestriction.isStrictRestriction_of_ne (h : N ≤r M) (hne : N ≠ M) : N <r M :=
  ⟨h, fun h' ↦ hne <| h.antisymm h'⟩

theorem IsRestriction.eq_or_isStrictRestriction (h : N ≤r M) : N = M ∨ N <r M := by
  simpa using eq_or_lt_of_le (ofMatroid_le_iff.2 h)

theorem IsRestriction.isStrictRestriction_of_ground_ne (h : N ≤r M) (hne : N.E ≠ M.E) :
    N <r M :=
  h.isStrictRestriction_of_ne fun he ↦ hne (congrArg Matroid.E he)

theorem restrict_isStrictRestriction {R : Set.Iic M.E} (hR : R.val ⊂ M.E) :
    (M ↾ R).val <r M :=
  (M ↾ R).property.isStrictRestriction_of_ground_ne hR.ne

theorem IsStrictRestriction.of_ssubset (M : Matroid α) {R S : Set.Iic M.E} (h : R < S) :
    (M ↾ R).val <r (M ↾ S).val :=
  (IsRestriction.of_subset M h.le).isStrictRestriction_of_ground_ne fun he ↦ h.ne (Subtype.ext he)

theorem IsRestriction.finite [M.Finite] (h : N ≤r M) : N.Finite :=
  ⟨M.ground_finite.subset h.subset⟩

theorem IsRestriction.rankFinite [RankFinite M] (h : N ≤r M) : N.RankFinite := by
  obtain ⟨R, rfl⟩ := h.exists_eq_restrict
  infer_instance

theorem IsRestriction.finitary [Finitary M] (h : N ≤r M) : N.Finitary := by
  obtain ⟨R, rfl⟩ := h.exists_eq_restrict
  infer_instance

theorem finite_setOfPred_isRestriction (M : Matroid α) [M.Finite] : {N | N ≤r M}.Finite := by
  have : _root_.Finite (Set.Iic M.E) := M.ground_finite.finite_subsets.to_subtype
  refine (Set.finite_range fun R : Set.Iic M.E ↦ (M ↾ R).val).subset ?_
  intro N hN
  obtain ⟨R, rfl⟩ := (show N ≤r M from hN).exists_eq_restrict
  exact ⟨R, rfl⟩

theorem Indep.of_isRestriction (hI : N.Indep I) (hNM : N ≤r M) : M.Indep I :=
  (hNM.indep_iff.mp hI).1

theorem Indep.indep_isRestriction (hI : M.Indep I) (hNM : N ≤r M) (hIN : I ⊆ N.E) :
    N.Indep I :=
  hNM.indep_iff.mpr ⟨hI, hIN⟩

theorem IsRestriction.isBasis_iff (h : N ≤r M) : N.IsBasis I X ↔ M.IsBasis I X ∧ X ⊆ N.E := by
  obtain ⟨R, rfl⟩ := h.exists_eq_restrict
  exact isBasis_restrict_iff

theorem IsBasis.isBasis_isRestriction (hI : M.IsBasis I X) (hNM : N ≤r M) (hX : X ⊆ N.E) :
    N.IsBasis I X :=
  hNM.isBasis_iff.mpr ⟨hI, hX⟩

theorem IsBasis.of_isRestriction (hI : N.IsBasis I X) (hNM : N ≤r M) : M.IsBasis I X :=
  (hNM.isBasis_iff.mp hI).1

theorem IsRestriction.base_iff (h : N ≤r M) {B : Set α} : N.IsBase B ↔ M.IsBasis B N.E := by
  obtain ⟨R, rfl⟩ := h.exists_eq_restrict
  exact isBase_restrict_iff

theorem IsBase.isBasis_of_isRestriction (hI : N.IsBase I) (hNM : N ≤r M) : M.IsBasis I N.E :=
  hNM.base_iff.mp hI

theorem IsRestriction.dep_iff (h : N ≤r M) : N.Dep X ↔ M.Dep X ∧ X ⊆ N.E := by
  obtain ⟨R, rfl⟩ := h.exists_eq_restrict
  rw [restrict_dep_iff, restrict_ground_eq, Dep, and_assoc]
  exact and_congr_right fun _ ↦ (and_iff_right_of_imp fun hX ↦ hX.trans R.property).symm

theorem Dep.of_isRestriction (hX : N.Dep X) (hNM : N ≤r M) : M.Dep X :=
  (hNM.dep_iff.mp hX).1

theorem Dep.dep_isRestriction (hX : M.Dep X) (hNM : N ≤r M) (hXE : X ⊆ N.E := by aesop_mat) :
    N.Dep X :=
  hNM.dep_iff.mpr ⟨hX, hXE⟩

end IsRestriction

section extendByLoops

/-- Extend a matroid to a specified larger ground, keeping exactly the same independent sets
and bases. Every new element is therefore a loop. -/
def extendByLoops (M : Matroid α) (E : Set.Ici M.E) : Matroid α where
  E := E.val
  IsBase := M.IsBase
  Indep := M.Indep
  indep_iff' := M.indep_iff'
  exists_isBase := M.exists_isBase
  isBase_exchange := M.isBase_exchange
  maximality := by
    intro X _ I hI hIX
    obtain ⟨J, hJ, hIJ⟩ := hI.subset_isBasis'_of_subset hIX
    exact ⟨J, hIJ, hJ⟩
  subset_ground B h := (M.subset_ground B h).trans E.property

variable {E : Set.Ici M.E}

@[simp] theorem extendByLoops_ground : (M.extendByLoops E).E = E.val := rfl

@[simp] theorem extendByLoops_indep_iff : (M.extendByLoops E).Indep I ↔ M.Indep I := Iff.rfl

@[simp] theorem extendByLoops_isBase_iff : (M.extendByLoops E).IsBase I ↔ M.IsBase I := Iff.rfl

@[simp] theorem extendByLoops_isBasis'_iff : (M.extendByLoops E).IsBasis' I X ↔ M.IsBasis' I X :=
  Iff.rfl

theorem extendByLoops_isBasis_iff :
    (M.extendByLoops E).IsBasis I X ↔ M.IsBasis' I X ∧ X ⊆ E.val := Iff.rfl

instance extendByLoops_rankFinite [M.RankFinite] (E : Set.Ici M.E) :
    (M.extendByLoops E).RankFinite :=
  ⟨RankFinite.exists_finite_isBase (M := M)⟩

instance extendByLoops_finitary [M.Finitary] (E : Set.Ici M.E) :
    (M.extendByLoops E).Finitary :=
  ⟨Finitary.indep_of_forall_finite (M := M)⟩

theorem isRestriction_extendByLoops (M : Matroid α) (E : Set.Ici M.E) :
    M ≤r M.extendByLoops E :=
  ⟨E.property, fun _ ↦ ⟨fun h ↦ ⟨h, h.subset_ground⟩, And.left⟩⟩

@[simp] theorem extendByLoops_isRestriction_iff : M.extendByLoops E ≤r M ↔ E.val = M.E :=
  ⟨fun h ↦ h.subset.antisymm E.property, fun h ↦
    ⟨h.subset, fun _ ↦ ⟨fun hi ↦ ⟨hi, hi.subset_ground⟩, And.left⟩⟩⟩

@[simp] theorem extendByLoops_ground_eq_self (M : Matroid α) :
    M.extendByLoops ⟨M.E, Subset.rfl⟩ = M := rfl

/-- Independent sets on an arbitrary target ground are obtained by first restricting
to its intersection with the original ground and then adjoining the missing loops. -/
theorem restrict_extendByLoops_indep_iff :
    ((M ↾ ⟨X ∩ M.E, inter_subset_right⟩).val.extendByLoops ⟨X, inter_subset_left⟩).Indep I ↔
      M.Indep I ∧ I ⊆ X := by
  rw [extendByLoops_indep_iff, restrict_indep_iff, subset_inter_iff, and_congr_right_iff]
  exact fun hI ↦ and_iff_left hI.subset_ground

/-- The prescribed ground and the induced independence predicate uniquely determine
the restriction followed by loop extension, even when the target contains new elements. -/
theorem eq_restrict_extendByLoops_iff (M : Matroid α) (X : Set α) :
    N = (M ↾ ⟨X ∩ M.E, inter_subset_right⟩).val.extendByLoops ⟨X, inter_subset_left⟩ ↔
      N.E = X ∧ ∀ I, N.Indep I ↔ M.Indep I ∧ I ⊆ X := by
  refine ⟨?_, fun h ↦ ext_indep h.1 fun I _ ↦ ?_⟩
  · rintro rfl
    exact ⟨rfl, fun _ ↦ restrict_extendByLoops_indep_iff⟩
  · exact (h.2 I).trans restrict_extendByLoops_indep_iff.symm

theorem isBasis'_iff_isBasis_extendByLoops_univ :
    M.IsBasis' I X ↔ (M.extendByLoops ⟨univ, subset_univ _⟩).IsBasis I X := by
  rw [extendByLoops_isBasis_iff, and_iff_left (subset_univ _)]

end extendByLoops

/-!
### `IsBasis` and `IsBase`
The lemmas below use `(M ↾ R).val.IsBase I ↔ M.IsBasis I R.val` to transfer facts about
`Matroid.IsBase` to facts about `Matroid.IsBasis`.
These statements complement `Mathlib.Combinatorics.Matroid.Basic`. Their proofs use restriction.
-/

section IsBasis

variable {B J : Set α} {e : α}

theorem IsBasis.transfer (hIX : M.IsBasis I X) (hJX : M.IsBasis J X) (hXY : X ⊆ Y)
    (hJY : M.IsBasis J Y) : M.IsBasis I Y :=
  (isBase_restrict_iff (R := ⟨Y, hJY.subset_ground⟩)).mp <|
    hJY.isBase_restrict.isBase_of_isBasis_superset hJX.subset (hIX.isBasis_restrict_of_subset hXY)

theorem IsBasis.isBasis_of_isBasis_of_subset_of_subset (hI : M.IsBasis I X) (hJ : M.IsBasis J Y)
    (hJX : J ⊆ X) (hIY : I ⊆ Y) : M.IsBasis I Y := by
  have hI' := hI.isBasis_subset (subset_inter hI.subset hIY) inter_subset_left
  have hJ' := hJ.isBasis_subset (subset_inter hJX hJ.subset) inter_subset_right
  exact hI'.transfer hJ' inter_subset_right hJ

theorem Indep.exists_isBasis_subset_union_isBasis (hI : M.Indep I) (hIX : I ⊆ X)
    (hJ : M.IsBasis J X) : ∃ I', M.IsBasis I' X ∧ I ⊆ I' ∧ I' ⊆ I ∪ J := by
  obtain ⟨I', hI', hII', hI'IJ⟩ :=
    (hI.indep_restrict_of_subset (R := ⟨X, hJ.subset_ground⟩) hIX).exists_isBase_subset_union_isBase
      hJ.isBase_restrict
  rw [isBase_restrict_iff] at hI'
  exact ⟨I', hI', hII', hI'IJ⟩

theorem Indep.exists_insert_of_not_isBasis (hI : M.Indep I) (hIX : I ⊆ X) (hI' : ¬M.IsBasis I X)
    (hJ : M.IsBasis J X) : ∃ e ∈ J \ I, M.Indep (insert e I) := by
  obtain ⟨e, he, hi⟩ := (hI.indep_restrict_of_subset (R := ⟨X, hJ.subset_ground⟩) hIX)
    |>.exists_insert_of_not_isBase (fun h ↦ hI' (isBase_restrict_iff.mp h)) hJ.isBase_restrict
  exact ⟨e, he, (restrict_indep_iff.mp hi).1⟩

theorem IsBasis.isBase_of_isBase_subset (hIX : M.IsBasis I X) (hB : M.IsBase B) (hBX : B ⊆ X) :
    M.IsBase I :=
  hB.isBase_of_isBasis_superset hBX hIX

theorem IsBasis.exchange (hIX : M.IsBasis I X) (hJX : M.IsBasis J X) (he : e ∈ I \ J) :
    ∃ f ∈ J \ I, M.IsBasis (insert f (I \ {e})) X := by
  obtain ⟨y, hy, h⟩ := hIX.isBase_restrict.exchange hJX.isBase_restrict he
  exact ⟨y, hy, by rwa [isBase_restrict_iff] at h⟩

theorem IsBasis.eq_exchange_of_sdiff_eq_singleton (hI : M.IsBasis I X) (hJ : M.IsBasis J X)
    (hIJ : I \ J = {e}) : ∃ f ∈ J \ I, J = insert f I \ {e} :=
  hI.isBase_restrict.eq_exchange_of_sdiff_eq_singleton hJ.isBase_restrict hIJ

@[deprecated (since := "2026-06-03")]
alias IsBasis.eq_exchange_of_diff_eq_singleton := IsBasis.eq_exchange_of_sdiff_eq_singleton

theorem IsBasis'.encard_eq_encard (hI : M.IsBasis' I X) (hJ : M.IsBasis' J X) :
    I.encard = J.encard :=
  hI.isBase_restrict.encard_eq_encard_of_isBase hJ.isBase_restrict

theorem IsBasis.encard_eq_encard (hI : M.IsBasis I X) (hJ : M.IsBasis J X) : I.encard = J.encard :=
  hI.isBasis'.encard_eq_encard hJ.isBasis'

/-- Any independent set can be extended into a larger independent set. -/
theorem Indep.augment (hI : M.Indep I) (hJ : M.Indep J) (hIJ : I.encard < J.encard) :
    ∃ e ∈ J \ I, M.Indep (insert e I) := by
  by_contra! he
  have hb : M.IsBasis I (I ∪ J) := by
    simp_rw [hI.isBasis_iff_forall_insert_dep subset_union_left, union_sdiff_left, mem_sdiff,
      and_imp, dep_iff, insert_subset_iff, and_iff_left hI.subset_ground]
    exact fun e heJ heI ↦ ⟨he e ⟨heJ, heI⟩, hJ.subset_ground heJ⟩
  obtain ⟨J', hJ', hJJ'⟩ := hJ.subset_isBasis_of_subset I.subset_union_right
  rw [← hJ'.encard_eq_encard hb] at hIJ
  exact hIJ.not_ge (encard_mono hJJ')

lemma Indep.augment_finset {I J : Finset α} (hI : M.Indep I) (hJ : M.Indep J)
    (hIJ : I.card < J.card) : ∃ e ∈ J, e ∉ I ∧ M.Indep (insert e I) := by
  obtain ⟨x, hx, hxI⟩ := hI.augment hJ (by simpa [encard_eq_coe_toFinset_card])
  simp only [mem_sdiff, Finset.mem_coe] at hx
  exact ⟨x, hx.1, hx.2, hxI⟩

end IsBasis

end Matroid
