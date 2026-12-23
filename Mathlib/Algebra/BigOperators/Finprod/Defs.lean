/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.FiniteSupport.Defs

/-!
# Finite sums and products on arbitrary index types

`HasFinSum f a` specifies the sum by a finite set containing every nonzero term.
Any such set gives the same answer. The analogous multiplicative relation
`HasFinProd f a` uses the terms different from one. Neither requires a topology.

For an iterated sum each inner sum and the family of their values must satisfy
their own finite support conditions. Cancellation can make the latter family
finitely supported even when the original family on pairs has infinite support.
-/

@[expose] public section

open Function

variable {ι M N : Type*} [CommMonoid M] [CommMonoid N] {f : ι → M} {a b : M}

/-- A finite set contains every term different from one and its product is `a`. -/
@[to_additive /-- A finite set contains every nonzero term and its sum is `a`. -/]
def HasFinProd (f : ι → M) (a : M) : Prop :=
  ∃ s : Finset ι, mulSupport f ⊆ ↑s ∧ ∏ i ∈ s, f i = a

@[to_additive]
theorem HasFinProd.hasFiniteMulSupport (ha : HasFinProd f a) : HasFiniteMulSupport f := by
  obtain ⟨s, hs, _⟩ := ha
  exact s.finite_toSet.subset hs

@[to_additive]
theorem HasFinProd.prod_eq (ha : HasFinProd f a) {s : Finset ι} (hs : mulSupport f ⊆ ↑s) :
    ∏ i ∈ s, f i = a := by
  classical
  obtain ⟨t, ht, rfl⟩ := ha
  calc
    _ = ∏ i ∈ s ∪ t, f i :=
      Finset.prod_subset Finset.subset_union_left fun _ _ hi ↦
        notMem_mulSupport.mp (mt (@hs _) hi)
    _ = _ := (Finset.prod_subset Finset.subset_union_right fun _ _ hi ↦
      notMem_mulSupport.mp (mt (@ht _) hi)).symm

@[to_additive]
theorem HasFinProd.unique (ha : HasFinProd f a) (hb : HasFinProd f b) : a = b := by
  obtain ⟨s, hs, rfl⟩ := ha
  exact hb.prod_eq hs

@[to_additive]
theorem Function.HasFiniteMulSupport.hasFinProd (hf : HasFiniteMulSupport f) :
    HasFinProd f (∏ i ∈ hf.toFinset, f i) :=
  ⟨hf.toFinset, fun _ hi ↦ hf.mem_toFinset.mpr hi, rfl⟩

@[to_additive]
theorem existsUnique_hasFinProd_iff : (∃! a, HasFinProd f a) ↔ HasFiniteMulSupport f := by
  constructor
  · rintro ⟨a, ha, _⟩
    exact ha.hasFiniteMulSupport
  · intro hf
    exact ⟨_, hf.hasFinProd, fun _ hb ↦ hb.unique hf.hasFinProd⟩

@[to_additive]
theorem HasFinProd.map (ha : HasFinProd f a) {F : Type*} [FunLike F M N]
    [MonoidHomClass F M N] (g : F) : HasFinProd (fun i ↦ g (f i)) (g a) := by
  obtain ⟨s, hs, rfl⟩ := ha
  exact ⟨s, (mulSupport_comp_subset (map_one g) f).trans hs, (map_prod g f s).symm⟩
