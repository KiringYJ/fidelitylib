/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Topology.Algebra.InfiniteSum.Separation
import Mathlib.Topology.Instances.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Domains of sums and products along a filter

Existence and uniqueness are both properties of the given family and filter.
The support of a filter by itself cannot specify the value of the sum.
-/

open Filter Function SummationFilter

noncomputable section

variable {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M] {L : SummationFilter ι}
  {f : ι → M} {a : M}

example (h : HasUniqueSum f L) : HasSum f (∑'[L] i, f i) L := h.hasSum

example [T2Space M] [L.NeBot] (h : Summable f L) :
    (∑'[L] i, f i) = tsum f L h.hasUniqueSum := rfl

example [T2Space M] [L.NeBot] (h : HasSum f a L) : ∑'[L] i, f i = a := h.tsum_eq

example (h : ¬L.NeBot) : HasUniqueSum f L ↔ Subsingleton M :=
  hasUniqueSum_iff_of_not_neBot h

example [Subsingleton M] : (∑'[L] i, f i) = 0 := Subsingleton.elim ..

example (h : HasUniqueSum f L) {K : SummationFilter ι} (k : HasUniqueSum f K)
    (hle : K.filter ≤ L.filter) : ∑'[K] i, f i = ∑'[L] i, f i :=
  h.tsum_eq_of_filter_le k hle

example [ContinuousAdd M] :
    HasUniqueSum f L ↔ ∃ h : HasUniqueSum (SeparationQuotient.mk ∘ f) L,
      ∃! a, SeparationQuotient.mk a = tsum _ L h :=
  SeparationQuotient.hasUniqueSum_iff

-- Even an empty algebraic support can give more than one topological limit.
example {G : Type*} [AddCommGroup G] [Nontrivial G] (ι : Type*) :
    let _ : TopologicalSpace G := ⊤
    let z : ι → G := fun _ ↦ 0
    HasFinSum z 0 ∧ Summable z ∧ ¬HasUniqueSum z := by
  intro t z
  refine ⟨⟨∅, by simp [z], by simp⟩, summable_zero, fun h ↦ ?_⟩
  have hall (a : G) : HasSum z a := by
    unfold HasSum
    rw [show nhds a = ⊤ from nhds_top]
    exact tendsto_top
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab (h.unique (hall a) (hall b))

private def two : SummationFilter Bool :=
  ⟨Filter.principal ({{false}, {true}} : Set (Finset Bool))⟩

private instance : two.NeBot :=
  ⟨Filter.principal_neBot_iff.mpr ⟨{false}, by simp⟩⟩

private theorem two_support : two.support = ∅ := by
  ext i
  cases i <;> simp [SummationFilter.support, two, Filter.eventually_principal]

private theorem two_sum : HasSum (fun _ : Bool ↦ (1 : ℕ)) 1 two := by
  apply tendsto_nhds_of_eventually_eq
  simp [two, Filter.eventually_principal]

example :
    have := two_sum
    (∑'[two] _ : Bool, (1 : ℕ)) = 1 := by
  exact two_sum.tsum_eq

example : ¬two.HasSupport := by
  intro h
  have he := two.eventually_le_support
  rw [two_support] at he
  simp [two, Filter.eventually_principal] at he

-- Testing the restricted formula on natural-valued families already detects HasSupport.
example (K : SummationFilter ι) :
    K.HasSupport ↔ ∀ (g : ι → ℕ) (hg : (K.support ∩ support g).Finite),
      HasSum g (∑ i ∈ hg.toFinset, g i) K := by
  classical
  constructor
  · intro h g hg
    exact hasSum_sum_inter_support hg
  · intro h
    let g : ι → ℕ := fun i ↦ if i ∈ K.support then 0 else 1
    have hg : (K.support ∩ support g).Finite :=
      Set.finite_empty.subset fun i hi ↦ hi.2 (ite_eq_left hi.1)
    have he : ∑ i ∈ hg.toFinset, g i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_left (hg.mem_toFinset.mp hi).1
    have hs := h g hg
    rw [he] at hs
    have hz : ∀ᶠ s in K.filter, ∑ i ∈ s, g i = 0 := by
      simpa [HasSum, nhds_discrete, tendsto_pure] using hs
    constructor
    filter_upwards [hz] with s hzero i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Nat.zero_le (g j))).mp hzero i hi
    by_contra hn
    simp [g, hn] at this

end

noncomputable section

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: could not prove existence and uniqueness for this summation filter
⊢ HasUniqueSum fun x => 1
-/
#guard_msgs in
example : ℕ := tsum (fun _ : ℕ ↦ (1 : ℕ))

/--
error: could not prove existence and uniqueness for this summation filter
⊢ HasUniqueSum fun x => 1
-/
#guard_msgs in
example : ℕ := ∑' _ : ℕ, (1 : ℕ)

/--
error: could not prove existence and uniqueness for this summation filter
⊢ HasUniqueProd fun x => 2
-/
#guard_msgs in
example : ℕ := ∏' _ : ℕ, (2 : ℕ)

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: could not prove existence and uniqueness for this summation filter
⊢ HasUniqueProd fun x => 2
-/
#guard_msgs in
example : ℕ := tprod (fun _ : ℕ ↦ (2 : ℕ))

-- A witness of existence at the bottom filter gives no distinguished value.
/--
error: could not prove existence and uniqueness for this summation filter
L : SummationFilter ℕ
h : ¬L.NeBot
hf : Summable (fun x => 0) L
⊢ HasUniqueSum (fun x => 0) L
-/
#guard_msgs in
example {L : SummationFilter ℕ} (h : ¬L.NeBot) (hf : Summable (fun _ ↦ 0 : ℕ → ℕ) L) :
    ℕ := ∑'[L] _ : ℕ, (0 : ℕ)

section Sierpinski

-- In the Sierpiński space with disjunction, zero has a unique limit but one does not.
local instance : Zero Prop := ⟨False⟩
local instance : Add Prop := ⟨Or⟩

local instance : AddCommMonoid Prop where
  add_assoc _ _ _ := propext or_assoc
  add_comm _ _ := propext or_comm
  zero_add p := false_or p
  add_zero p := or_false p
  nsmul := nsmulRec

private theorem uniqueFalse : HasUniqueSum (fun _ : ℕ ↦ False) := by
  refine ⟨False, hasSum_zero, fun a ha ↦ propext ⟨fun h ↦ ?_, False.elim⟩⟩
  have he := (tendsto_nhds_Prop.mp ha) h
  obtain ⟨s, hs⟩ := he.exists
  change (∑ _i ∈ s, (0 : Prop)) at hs
  rw [Finset.sum_const_zero] at hs
  exact hs

example : tsum _ _ uniqueFalse = False := uniqueFalse.tsum_eq hasSum_zero

example : ¬HasUniqueSum (fun _ : Unit ↦ True) := by
  have ht : HasSum (fun _ : Unit ↦ True) True := by
    simp
  have hf : HasSum (fun _ : Unit ↦ True) False := by
    rw [HasSum, nhds_false]
    exact tendsto_top
  intro h
  exact (h.unique ht hf).mp trivial

end Sierpinski
