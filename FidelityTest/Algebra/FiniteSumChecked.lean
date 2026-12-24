/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Inverse
import Mathlib.Data.ZMod.Basic

/-!
# Checked finite sums and products

Check the domain of each fold before applying a homomorphism or combining binders.
-/

open Function

noncomputable section

section
variable {ι M N : Type*}

example [CommMonoid M] [CommMonoid N] (g : M →* N) (f : ι → M)
    (hf : HasFiniteMulSupport f) : g (∏ᶠ i, f i) = ∏ᶠ i, g (f i) :=
  g.map_finprod hf

example [AddCommMonoid M] [AddCommMonoid N] (g : M →+ N) (f : ι → M)
    (hf : HasFiniteSupport f) : g (∑ᶠ i, f i) = ∑ᶠ i, g (f i) :=
  g.map_finsum hf

-- The finite branch of topological summation uses the intersection in this order.
-- No finiteness is assumed outside the filter support s.
example [AddCommMonoid M] (s : Set ι) (f : ι → M) (h : (support f ∩ s).Finite) :
    finsum (s.indicator f) ((finite_support_indicator s f).mpr (by rwa [Set.inter_comm])) =
      ∑ i ∈ h.toFinset, f i := by
  have hs : (s ∩ support f).Finite := by rwa [Set.inter_comm]
  rw [← finsum_mem_def s f hs, finsum_mem_eq_sum f hs]
  exact congrArg (fun t : Finset ι ↦ ∑ i ∈ t, f i) (by ext; simp [and_comm])

end

example {ι : Type*} [Finite ι] (f : ι → ℕ) :
    (∑ᶠ i, f i) = finsum f f.support.toFinite := rfl

example {ι : Type*} [Finite ι] (f : ι → ℕ) :
    (∏ᶠ i, f i) = finprod f f.mulSupport.toFinite := rfl

example {p : Prop} [Decidable p] (f : p → ℕ) :
    (∑ᶠ h : p, f h) = if h : p then f h else 0 :=
  finsum_eq_dif f

example (s : Set ℕ) (f : ℕ → ℕ) (hs : (s ∩ support f).Finite) :
    (∑ᶠ i ∈ s, f i) = finsum (s.indicator f) ((finite_support_indicator s f).mpr hs) :=
  finsum_mem_def s f hs

example (s : Set ℕ) (f : ℕ → ℕ) (hs : s.Finite) :
    (∏ᶠ i ∈ s, f i) = ∏ i ∈ hs.toFinset, f i :=
  finprod_mem_eq_finite_toFinset_prod f hs

/--
error: could not synthesize default value for parameter 'hf' using tactics
---
error: could not prove finite support for this family
⊢ Finite { i // 1 ≠ 0 }
-/
#guard_msgs in
example : ℕ := finsum (fun _ : ℕ ↦ (1 : ℕ))

/--
error: could not synthesize default value for parameter 'hf' using tactics
---
error: could not prove finite support for this family
⊢ Finite { i // 0 ≠ 1 }
-/
#guard_msgs in
example : ℕ := finprod (fun _ : ℕ ↦ (0 : ℕ))

/--
error: could not prove finite support for this family
⊢ Finite { i // 1 ≠ 0 }
-/
#guard_msgs in
example : ℕ := ∑ᶠ _ : ℕ, (1 : ℕ)

/--
error: could not prove finite support for this family
⊢ Finite { i // 0 ≠ 1 }
-/
#guard_msgs in
example : ℕ := ∏ᶠ _ : ℕ, (0 : ℕ)

-- Mapping the terms to zero makes the family summable. Mapping an undefined sum fails.
example : (∑ᶠ _ : ℕ, (0 : ℕ →+ ℕ) 1) = 0 := finsum_zero

/--
error: could not prove finite support for this family
⊢ Finite { i // 1 ≠ 0 }
-/
#guard_msgs in
example : ℕ := (0 : ℕ →+ ℕ) (∑ᶠ _ : ℕ, (1 : ℕ))

-- A dependent binder gives one copy of the term when the proposition holds.
example (s : Set ℕ) (f : ℕ → ℕ) (hs : s.Finite) :
    (∑ᶠ i ∈ s, f i) = ∑ᶠ (i) (_ : i ∈ s), f i := rfl

-- The two terms of each row cancel, so the outer support is empty.
private def sign (b : Bool) : ℤ := if b then 1 else -1

private theorem row_sum : (∑ᶠ b, sign b) = 0 := by
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
  simp [sign]

example :
    have h : HasFiniteSupport (fun _ : ℕ ↦ ∑ᶠ b, sign b) := by simp [row_sum, HasFiniteSupport]
    (∑ᶠ (_i : ℕ) (b), sign b) = 0 := by
  simp [row_sum]

example : ¬HasFiniteSupport (fun p : ℕ × Bool ↦ sign p.2) :=
  Set.infinite_of_injective_forall_mem (f := fun i : ℕ ↦ (i, true))
    (fun _ _ h ↦ congrArg Prod.fst h) (fun _ ↦ by simp [sign])

/--
error: could not prove finite support for this family
⊢ Finite { i // sign i.2 ≠ 0 }
-/
#guard_msgs in
example : ℤ := ∑ᶠ p : ℕ × Bool, sign p.2

private def factor (b : Bool) : ℚ := if b then 2 else 1 / 2

private theorem row_prod : (∏ᶠ b, factor b) = 1 := by
  rw [finprod_eq_prod_of_fintype, Fintype.prod_bool]
  change (2 : ℚ) * (1 / 2) = 1
  exact mul_one_div_cancel (a := (2 : ℚ)) (ha := isUnit_iff_ne_zero.mpr (by decide))

example :
    have h : HasFiniteMulSupport (fun _ : ℕ ↦ ∏ᶠ b, factor b) := by
      simp [row_prod, HasFiniteMulSupport]
    (∏ᶠ (_i : ℕ) (b), factor b) = 1 := by
  simp [row_prod]

example : ¬HasFiniteMulSupport (fun p : ℕ × Bool ↦ factor p.2) :=
  Set.infinite_of_injective_forall_mem (f := fun i : ℕ ↦ (i, true))
    (fun _ _ h ↦ congrArg Prod.fst h) (fun _ ↦ show factor true ≠ 1 from by decide)

/--
error: could not prove finite support for this family
⊢ Finite { i // factor i.2 ≠ 1 }
-/
#guard_msgs in
example : ℚ := ∏ᶠ p : ℕ × Bool, factor p.2

-- In characteristic two the sole nonidentity factor becomes one after casting.
example :
    let f := fun n : ℕ ↦ if n = 0 then (3 : ℕ) else 1
    have hf : HasFiniteMulSupport f := by
      exact (Set.finite_singleton 0).subset fun n hn ↦ by
        by_contra h
        exact hn (ite_eq_right h)
    (↑(∏ᶠ n, f n) : ZMod 2) = 1 := by
  intro f hf
  rw [Nat.cast_finprod' f hf]
  apply finprod_eq_one_of_forall_eq_one
  intro n
  unfold f
  split
  · decide
  · exact Nat.cast_one
