import Mathlib.Algebra.Homology.EulerCharacteristic

/-!
# Strict Euler characteristics

These tests ensure that the Euler characteristic of a graded module is defined exactly for graded
modules of finite rank, so that an infinite rank support or an object of infinite rank no longer
gives the value `0`, and that over a division ring the domain is finite total dimension.
-/

open CategoryTheory ComplexShape

/-- A graded vector space over `ℚ` with `ℚ²` in degree `0`, `ℚ` in degree `1`, and `0` elsewhere. -/
private noncomputable def X : GradedObject ℤ (ModuleCat.{0} ℚ) := fun i ↦
  ModuleCat.of ℚ (Fin (if i = 0 then 2 else if i = 1 then 1 else 0) → ℚ)

private lemma X_finrank (i : ℤ) :
    Module.finrank ℚ (X i) = if i = 0 then 2 else if i = 1 then 1 else 0 := by
  exact Module.finrank_fin_fun ℚ

private lemma X_hasFiniteRank : GradedObject.HasFiniteRank X := by
  rw [GradedObject.hasFiniteRank_iff_finiteDimensional]
  refine ⟨fun i ↦ by unfold X; infer_instance,
    (Set.toFinite ({0, 1} : Set ℤ)).subset fun i hi ↦ ?_⟩
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  simp only [Set.mem_ofPred_eq, X, h.1, h.2, ↓reduceIte] at hi
  exact not_nontrivial _ hi

example : GradedObject.eulerChar (up ℤ) X X_hasFiniteRank = 1 := by
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ _ {0, 1}]
  · simp [X_finrank]
  · intro i hi
    simp only [GradedObject.finrankSupport, Function.mem_support, X_finrank] at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra h
    simp [not_or.1 h] at hi

/-- `ℚ` in every degree has infinite rank support, so it has no Euler characteristic. Its former
Euler characteristic was `0`. -/
example : ¬GradedObject.HasFiniteRank (fun _ : ℤ ↦ ModuleCat.of ℚ ℚ) := by
  rintro ⟨-, h⟩
  apply Set.infinite_univ (α := ℤ)
  convert h
  ext i
  simp [GradedObject.finrankSupport]

/-- An object of infinite rank has no rank to add, so it has no Euler characteristic. -/
example : ¬GradedObject.HasFiniteRank (fun _ : Unit ↦ ModuleCat.of ℚ (ℕ →₀ ℚ)) := by
  rintro ⟨h, -⟩
  have := h ()
  simp at this

/-!
## Alternating identity and zero maps

With one copy of ℚ in each nonnegative degree, the outgoing boundary has dimension one
in even degrees and zero in odd degrees. The arithmetic below tests the cutoff formula.
The graded objects test the domain of each Euler characteristic independently.
They do not compute the homology of a complex.
-/

private def cutoff (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i

private lemma cutoff_even (k : ℕ) : cutoff (2 * k) = 1 := by
  induction k with
  | zero => simp [cutoff]
  | succ k ih =>
    unfold cutoff at *
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_add, pow_mul]

private lemma cutoff_odd (k : ℕ) : cutoff (2 * k + 1) = 0 := by
  unfold cutoff
  rw [Finset.sum_range_succ, ← cutoff, cutoff_even]
  simp [pow_add, pow_mul]

-- Replacing the last term by the kernel removes precisely the signed outgoing boundary.
example (n : ℕ) : cutoff n - (-1 : ℤ) ^ n * (if Even n then 1 else 0) = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [cutoff_even, pow_mul]
  · simp [cutoff_odd]

example : ¬GradedObject.HasFiniteRank (fun _ : ℕ ↦ ModuleCat.of ℚ ℚ) := by
  rintro ⟨-, h⟩
  apply Set.infinite_univ (α := ℕ)
  convert h
  ext i
  simp [GradedObject.finrankSupport]

private noncomputable def twoTerms : GradedObject ℕ (ModuleCat.{0} ℚ) := fun i ↦
  ModuleCat.of ℚ (Fin (if i < 2 then 1 else 0) → ℚ)

private lemma twoTerms_finrank (i : ℕ) :
    Module.finrank ℚ (twoTerms i) = if i < 2 then 1 else 0 :=
  Module.finrank_fin_fun ℚ

private lemma twoTerms_support : GradedObject.finrankSupport twoTerms ⊆ ↑(Finset.range 2) := by
  rw [GradedObject.finrankSupport_subset_iff]
  simp [twoTerms_finrank]

private lemma twoTerms_finite : GradedObject.HasFiniteRank twoTerms :=
  ⟨fun i ↦ Module.rank_lt_aleph0_iff.mpr (by unfold twoTerms; infer_instance),
    (Finset.range 2).finite_toSet.subset twoTerms_support⟩

example : cutoff 0 = 1 ∧ GradedObject.eulerChar (up ℕ) twoTerms twoTerms_finite = 0 := by
  refine ⟨cutoff_even 0, ?_⟩
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ _ _ twoTerms_support]
  simp [Finset.sum_range_succ, twoTerms_finrank]

-- Two nonzero degrees alone do not justify taking a difference of infinite ranks.
private noncomputable def infiniteTerms : GradedObject ℕ (ModuleCat.{0} ℚ) := fun i ↦
  if i < 2 then ModuleCat.of ℚ (ℕ →₀ ℚ) else ModuleCat.of ℚ (Fin 0 → ℚ)

example : {i | Nontrivial (infiniteTerms i)}.Finite ∧
    ¬GradedObject.HasFiniteRank infiniteTerms := by
  constructor
  · refine (Finset.range 2).finite_toSet.subset fun i hi ↦ ?_
    by_contra h
    simp only [Finset.mem_coe, Finset.mem_range] at h
    simp only [Set.mem_ofPred_eq, infiniteTerms, ite_eq_right h] at hi
    exact not_nontrivial _ hi
  · intro h
    have := h.rank_lt_aleph0 0
    change Module.rank ℚ (ModuleCat.of ℚ (ℕ →₀ ℚ)) < Cardinal.aleph0 at this
    simp at this

-- The zero graded family representing the homology has its own finite-rank witness.
private noncomputable def zeroHomology : GradedObject ℕ (ModuleCat.{0} ℚ) :=
  fun _ ↦ ModuleCat.of ℚ (Fin 0 → ℚ)

private lemma zeroHomology_finite : GradedObject.HasFiniteRank zeroHomology := by
  rw [GradedObject.hasFiniteRank_iff_finiteDimensional]
  refine ⟨fun i ↦ by unfold zeroHomology; infer_instance, Set.finite_empty.subset fun _ hi ↦ ?_⟩
  exact (not_nontrivial (ModuleCat.of ℚ (Fin 0 → ℚ)) hi).elim

example : GradedObject.eulerChar (up ℕ) zeroHomology zeroHomology_finite = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h : Module.finrank ℚ (zeroHomology i) = 0 := Module.finrank_fin_fun ℚ
  rw [h, Nat.cast_zero, mul_zero]
