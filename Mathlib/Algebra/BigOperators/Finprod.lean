/-
Copyright (c) 2020 Kexing Ying and Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Kevin Buzzard, Yury Kudryashov
-/
module

public import Mathlib.Algebra.BigOperators.Finprod.Set
public import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite sums and products on arbitrary index types

The finite support of the family is the domain of `finsum` and `finprod`.
See `Mathlib.Algebra.BigOperators.Finprod.Basic` for the operations and their notation,
`Mathlib.Algebra.BigOperators.Finprod.Defs` for the specifying relations, and
`Mathlib.Algebra.BigOperators.Finprod.Set` for restrictions to a set.

The iterated product in `finprod_curry` agrees with the product on pairs under
a joint finite support hypothesis. Existence of the iterated products in both
orders alone does not imply their equality, since cancellation can hide infinite support.
-/

public section

open Function Set

section type

variable {α β ι M N : Type*} [CommMonoid M] [CommMonoid N]
variable {f : α → M} {s : Set α}

/-- Given a family of pairwise disjoint finite sets `t i` indexed by a finite type, the product of
`f a` over the union `⋃ i, t i` is equal to the product over all indexes `i` of the products of
`f a` over `a ∈ t i`. -/
@[to_additive
      /-- Given a family of pairwise disjoint finite sets `t i` indexed by a finite type, the
      sum of `f a` over the union `⋃ i, t i` is equal to the sum over all indexes `i` of the
      sums of `f a` over `a ∈ t i`. -/]
theorem finprod_mem_iUnion [Finite ι] {t : ι → Set α} (h : Pairwise (Disjoint on t))
    (ht : ∀ i, (t i).Finite) :
    finprod (fun a ↦ ∏ᶠ _ : a ∈ ⋃ i : ι, t i, f a)
      ((finite_mulSupport_finprod_mem _ f).mpr ((finite_iUnion ht).inter_of_left _)) =
    ∏ᶠ i, finprod (fun a ↦ ∏ᶠ _ : a ∈ t i, f a)
      ((finite_mulSupport_finprod_mem _ f).mpr ((ht i).inter_of_left _)) := by
  classical
  let := Fintype.ofFinite ι
  let u := fun i ↦ (ht i).toFinset
  have hd : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint u :=
    fun _ _ _ _ hxy ↦ Finset.disjoint_coe.mp (by simpa [u] using h hxy)
  have hu : ⋃ i, t i = ↑(Finset.univ.biUnion u) := by ext; simp [u]
  refine (finprod_mem_eq_prod_of_inter_mulSupport_eq f (congrArg (· ∩ mulSupport f) hu)).trans ?_
  rw [Finset.prod_biUnion hd, finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun i _ ↦ (finprod_mem_eq_finite_toFinset_prod f (ht i)).symm

/-- Given a family of sets `t : ι → Set α`, a finite set `I` in the index type such that all sets
`t i`, `i ∈ I`, are finite, if all `t i`, `i ∈ I`, are pairwise disjoint, then the product of `f a`
over `a ∈ ⋃ i ∈ I, t i` is equal to the product over `i ∈ I` of the products of `f a` over
`a ∈ t i`. -/
@[to_additive
      /-- Given a family of sets `t : ι → Set α`, a finite set `I` in the index type such that
      all sets `t i`, `i ∈ I`, are finite, if all `t i`, `i ∈ I`, are pairwise disjoint, then the
      sum of `f a` over `a ∈ ⋃ i ∈ I, t i` is equal to the sum over `i ∈ I` of the sums of `f a`
      over `a ∈ t i`. -/]
theorem finprod_mem_biUnion {I : Set ι} {t : ι → Set α} (h : I.PairwiseDisjoint t) (hI : I.Finite)
    (ht : ∀ i ∈ I, (t i).Finite) :
    finprod (fun a ↦ ∏ᶠ _ : a ∈ ⋃ x ∈ I, t x, f a)
      ((finite_mulSupport_finprod_mem _ f).mpr ((hI.biUnion ht).inter_of_left _)) =
    finprod (fun i : I ↦ finprod (fun j ↦ ∏ᶠ _ : j ∈ t i, f j)
      ((finite_mulSupport_finprod_mem _ f).mpr ((ht i i.2).inter_of_left _)))
      (by have := hI.fintype; finite_support) := by
  have := hI.fintype
  have hd : Pairwise (Disjoint on fun i : I ↦ t i) :=
    fun x y hxy ↦ h x.2 y.2 (Subtype.coe_injective.ne hxy)
  exact (finprod_mem_congr (biUnion_eq_iUnion _ _) (fun _ _ ↦ rfl)
    ((hI.biUnion ht).inter_of_left _)).trans (finprod_mem_iUnion hd fun i ↦ ht i i.2)

/-- If `t` is a finite set of pairwise disjoint finite sets, then the product of `f a`
over `a ∈ ⋃₀ t` is the product over `s ∈ t` of the products of `f a` over `a ∈ s`. -/
@[to_additive
      /-- If `t` is a finite set of pairwise disjoint finite sets, then the sum of `f a` over
      `a ∈ ⋃₀ t` is the sum over `s ∈ t` of the sums of `f a` over `a ∈ s`. -/]
theorem finprod_mem_sUnion {t : Set (Set α)} (h : t.PairwiseDisjoint id) (ht₀ : t.Finite)
    (ht₁ : ∀ x ∈ t, Set.Finite x) :
    finprod (fun a ↦ ∏ᶠ _ : a ∈ ⋃₀ t, f a)
      ((finite_mulSupport_finprod_mem _ f).mpr ((ht₀.sUnion ht₁).inter_of_left _)) =
    finprod (fun u : t ↦ finprod (fun a ↦ ∏ᶠ _ : a ∈ u.val, f a)
      ((finite_mulSupport_finprod_mem _ f).mpr ((ht₁ u u.2).inter_of_left _)))
      (by have := ht₀.fintype; finite_support) := by
  exact (finprod_mem_congr Set.sUnion_eq_biUnion (fun _ _ ↦ rfl)
    ((ht₀.sUnion ht₁).inter_of_left _)).trans (finprod_mem_biUnion h ht₀ ht₁)

@[to_additive]
lemma finprod_option {f : Option α → M} (hf : HasFiniteMulSupport (f ∘ some)) :
    finprod f (finite_option.mpr hf) = f none * finprod (f ∘ some) hf := by
  have hfull : (mulSupport f).Finite := finite_option.mpr hf
  convert!
    finprod_mem_insert' f (show none ∉ Set.range Option.some by simp)
      (hfull.subset inter_subset_right)
  · simp
  · exact (finprod_mem_range (Option.some_injective _) hf).symm

@[to_additive]
lemma finprod_mem_powerset_insert {f : Set α → M} {s : Set α} {a : α} (hs : s.Finite)
    (has : a ∉ s) :
    have h₁ := (hs.insert a).powerset
    have h₂ := hs.powerset
    ∏ᶠ t ∈ 𝒫 insert a s, f t = (∏ᶠ t ∈ 𝒫 s, f t) * ∏ᶠ t ∈ 𝒫 s, f (insert a t) := by
  refine (finprod_mem_congr (Set.powerset_insert s a) (fun _ _ ↦ rfl)
    ((hs.insert a).powerset.inter_of_left _)).trans ?_
  rw [finprod_mem_union (disjoint_powerset_insert has) hs.powerset (hs.powerset.image (insert a)),
    finprod_mem_image (powerset_insert_injOn has) (hs.powerset.inter_of_left _)]

@[to_additive]
lemma finprod_mem_powerset_sdiff_elem {f : Set α → M} {s : Set α} {a : α} (hs : s.Finite)
    (has : a ∈ s) :
    have h₁ := hs.powerset
    have h₂ := (show (s \ {a}).Finite from hs.sdiff).powerset
    ∏ᶠ t ∈ 𝒫 s, f t = (∏ᶠ t ∈ 𝒫 (s \ {a}), f t)
    * ∏ᶠ t ∈ 𝒫 (s \ {a}), f (insert a t) := by
  refine (finprod_mem_congr (congrArg Set.powerset (Set.insert_sdiff_self_of_mem has).symm)
    (fun _ _ ↦ rfl) (hs.powerset.inter_of_left _)).trans ?_
  exact finprod_mem_powerset_insert (hs.subset Set.sdiff_subset)
    (notMem_sdiff_of_mem (Set.mem_singleton a))

set_option backward.isDefEq.respectTransparency false in
@[to_additive]
theorem mul_finprod_cond_ne (a : α) (hf : HasFiniteMulSupport f) :
    (f a * ∏ᶠ (i) (_ : i ≠ a), f i) = ∏ᶠ i, f i := by
  classical
    rw [finprod_eq_prod _ hf]
    have h : ∀ x : α, f x ≠ 1 → (x ≠ a ↔ x ∈ hf.toFinset \ {a}) := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_singleton, Finite.mem_toFinset, mem_mulSupport]
      grind
    rw [finprod_cond_eq_prod_of_cond_iff f (fun hx => h _ hx), Finset.sdiff_singleton_eq_erase]
    by_cases ha : a ∈ mulSupport f
    · apply Finset.mul_prod_erase _ _ ((Finite.mem_toFinset _).mpr ha)
    · rw [mem_mulSupport, not_not] at ha
      rw [ha, one_mul]
      apply Finset.prod_erase _ ha

/-- If `s : Set α` and `t : Set β` are finite sets, then taking the product over `s` commutes with
taking the product over `t`. -/
@[to_additive
      /-- If `s : Set α` and `t : Set β` are finite sets, then summing over `s` commutes with
      summing over `t`. -/]
theorem finprod_mem_comm {s : Set α} {t : Set β} (f : α → β → M) (hs : s.Finite) (ht : t.Finite) :
    (∏ᶠ i ∈ s, ∏ᶠ j ∈ t, f i j) = ∏ᶠ j ∈ t, ∏ᶠ i ∈ s, f i j := by
  rw [finprod_mem_eq_finite_toFinset_prod _ hs, finprod_mem_eq_finite_toFinset_prod _ ht]
  simp_rw [finprod_mem_eq_finite_toFinset_prod _ hs, finprod_mem_eq_finite_toFinset_prod _ ht]
  exact Finset.prod_comm

/-- To prove a property of a finite product, it suffices to prove that the property is
multiplicative and holds on factors. -/
@[to_additive
      /-- To prove a property of a finite sum, it suffices to prove that the property is
      additive and holds on summands. -/]
theorem finprod_mem_induction (p : M → Prop) (hp₀ : p 1) (hp₁ : ∀ x y, p x → p y → p (x * y))
    (hp₂ : ∀ x ∈ s, p <| f x) (hs : (s ∩ mulSupport f).Finite := by finite_support) :
    p (∏ᶠ i ∈ s, f i) :=
  finprod_induction _ hp₀ hp₁ fun x => finprod_induction _ hp₀ hp₁ <| hp₂ x

theorem finprod_cond_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {p : α → Prop} {f : α → R}
    (hf : ∀ x, p x → 0 ≤ f x)
    (hs : ({x | p x} ∩ mulSupport f).Finite := by finite_support) : 0 ≤ ∏ᶠ (x) (_ : p x), f x :=
  finprod_nonneg fun x => finprod_nonneg <| hf x

@[to_additive]
theorem single_le_finprod {M : Type*} [CommMonoid M] [Preorder M] [IsOrderedMonoid M]
    (i : α) {f : α → M}
    (hf : HasFiniteMulSupport f) (h : ∀ j, 1 ≤ f j) : f i ≤ ∏ᶠ j, f j := by
  classical calc
      f i ≤ ∏ j ∈ insert i hf.toFinset, f j :=
        Finset.single_le_prod (fun j _ => h j) (Finset.mem_insert_self _ _)
      _ = ∏ᶠ j, f j :=
        (finprod_eq_prod_of_mulSupport_toFinset_subset _ hf (Finset.subset_insert _ _)).symm

theorem finprod_eq_zero {M₀ : Type*} [CommMonoidWithZero M₀] (f : α → M₀) (x : α) (hx : f x = 0)
    (hf : HasFiniteMulSupport f) : ∏ᶠ x, f x = 0 := by
  nontriviality
  rw [finprod_eq_prod f hf]
  refine Finset.prod_eq_zero (hf.mem_toFinset.2 ?_) hx
  simp [hx]

@[to_additive]
theorem Function.HasFiniteMulSupport.prod_of_mem (s : Finset β) {f : α → β → M}
    (h : ∀ b ∈ s, HasFiniteMulSupport fun a ↦ f a b) :
    HasFiniteMulSupport fun a ↦ ∏ b ∈ s, f a b :=
  (s.finite_toSet.biUnion fun b hb ↦ h b hb).subset (s.mulSupport_prod fun b a ↦ f a b)

/-- Index the right hand side by the elements of `s` so each inner product can use its
membership proof. No condition is imposed on the columns outside `s`. -/
@[to_additive /-- Index the right hand side by the elements of `s` so each inner sum can use
its membership proof. No condition is imposed on the columns outside `s`. -/]
theorem finprod_prod_attach (s : Finset β) (f : α → β → M)
    (h : ∀ b ∈ s, HasFiniteMulSupport fun a ↦ f a b) :
    finprod (fun a ↦ ∏ b ∈ s, f a b) (HasFiniteMulSupport.prod_of_mem s h) =
      ∏ b ∈ s.attach, finprod (fun a ↦ f a b) (h b b.2) := by
  let u := (s.finite_toSet.biUnion fun b hb ↦ h b hb).toFinset
  have hU : mulSupport (fun a ↦ ∏ b ∈ s, f a b) ⊆ ↑u := by
    unfold u
    rw [Set.Finite.coe_toFinset]
    exact s.mulSupport_prod (fun b a ↦ f a b)
  rw [finprod_eq_prod_of_mulSupport_subset _ hU, Finset.prod_comm, ← Finset.prod_attach]
  refine Finset.prod_congr rfl fun b _ ↦ (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  intro a ha
  simp only [u, Set.Finite.coe_toFinset, mem_iUnion]
  exact ⟨b, b.2, ha⟩

@[to_additive]
theorem finprod_prod_comm (s : Finset β) (f : α → β → M)
    (h : ∀ b, HasFiniteMulSupport fun a ↦ f a b) :
    finprod (fun a ↦ ∏ b ∈ s, f a b) (HasFiniteMulSupport.prod h s) =
      ∏ b ∈ s, finprod (fun a ↦ f a b) (h b) :=
  (finprod_prod_attach s f fun b _ ↦ h b).trans
    (Finset.prod_attach s fun b ↦ finprod (fun a ↦ f a b) (h b))

@[to_additive]
theorem prod_finprod_comm (s : Finset α) (f : α → β → M) (h : ∀ a, HasFiniteMulSupport (f a)) :
    (∏ a ∈ s, finprod (f a) (h a)) =
      finprod (fun b ↦ ∏ a ∈ s, f a b) (HasFiniteMulSupport.prod h s) :=
  (finprod_prod_comm s (fun b a ↦ f a b) h).symm

/-- Left multiplication distributes over sums of finitely supported families. -/
theorem mul_finsum {R : Type*} [NonUnitalNonAssocSemiring R] (f : α → R) (r : R)
    (h : HasFiniteSupport f) :
    (r * ∑ᶠ a, f a) = finsum (fun a ↦ r * f a) (h.fun_comp (g := (r * ·)) (mul_zero r)) :=
  (AddMonoidHom.mulLeft r).map_finsum h

/-- Right multiplication distributes over sums of finitely supported families. -/
theorem finsum_mul {R : Type*} [NonUnitalNonAssocSemiring R] (f : α → R) (r : R)
    (h : HasFiniteSupport f) :
    (∑ᶠ a, f a) * r = finsum (fun a ↦ f a * r) (h.fun_comp (g := (· * r)) (zero_mul r)) :=
  (AddMonoidHom.mulRight r).map_finsum h

theorem mul_finsum_mem {R : Type*} [NonUnitalNonAssocSemiring R] {s : Set α} (f : α → R) (r : R)
    (hs : (s ∩ support f).Finite) :
    (r * ∑ᶠ a ∈ s, f a) = finsum (fun a ↦ ∑ᶠ _ : a ∈ s, r * f a)
      ((finite_support_finsum_mem _ _).mpr (hs.subset fun _ ha ↦
        ⟨ha.1, fun h ↦ ha.2 (by simp [h])⟩)) :=
  (AddMonoidHom.mulLeft r).map_finsum_mem' hs

theorem finsum_mem_mul {R : Type*} [NonUnitalNonAssocSemiring R] {s : Set α} (f : α → R) (r : R)
    (hs : (s ∩ support f).Finite) :
    (∑ᶠ a ∈ s, f a) * r = finsum (fun a ↦ ∑ᶠ _ : a ∈ s, f a * r)
      ((finite_support_finsum_mem _ _).mpr (hs.subset fun _ ha ↦
        ⟨ha.1, fun h ↦ ha.2 (by simp [h])⟩)) :=
  (AddMonoidHom.mulRight r).map_finsum_mem' hs

@[to_additive (attr := simp)]
lemma finprod_apply {α ι : Type*} {f : ι → α → N} (hf : HasFiniteMulSupport f) (a : α) :
    (∏ᶠ i, f i) a =
      finprod (fun i ↦ f i a) (hf.fun_comp (g := fun v : α → N ↦ v a) rfl) :=
  (Pi.evalMonoidHom (fun _ ↦ N) a).map_finprod hf

@[to_additive]
theorem Finset.mulSupport_of_fiberwise_prod_subset_image [DecidableEq β] (s : Finset α) (f : α → M)
    (g : α → β) : (mulSupport fun b ↦ ∏ a ∈ s with g a = b, f a) ⊆ s.image g := by
  simp only [Finset.coe_image]
  intro b h
  suffices {a ∈ s | g a = b}.Nonempty by
    simpa only [fiber_nonempty_iff_mem_image, Finset.mem_image, exists_prop]
  exact Finset.nonempty_of_prod_ne_one h

@[to_additive]
theorem finprod_prod_filter [DecidableEq α] (f : β → α) (s : Finset β) (g : β → M) :
    finprod (fun x ↦ ∏ y ∈ s with f y = x, g y)
      ((s.image f).finite_toSet.subset (s.mulSupport_of_fiberwise_prod_subset_image g f)) =
    ∏ k ∈ s, g k := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (s.mulSupport_of_fiberwise_prod_subset_image g f)]
  exact Finset.prod_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem f) _

/-- A jointly finitely supported product can be grouped by the first coordinate.
The relation for each row records its value, even if the factors in that row cancel. -/
@[to_additive /-- A jointly finitely supported sum can be grouped by the first coordinate.
The relation for each row records its value, even if the terms in that row cancel. -/]
theorem HasFinProd.curry {f : α × β → M} {g : α → M} {z : M} (hf : HasFinProd f z)
    (hg : ∀ a, HasFinProd (fun b ↦ f (a, b)) (g a)) : HasFinProd g z := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf
  have row (a : α) : g a = (s.filter (Prod.fst · = a)).prod f := by
    let t := (s.filter (Prod.fst · = a)).image Prod.snd
    have ht : mulSupport (fun b ↦ f (a, b)) ⊆ ↑t :=
      fun b hb ↦ Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hs hb, rfl⟩, rfl⟩
    rw [← (hg a).prod_eq ht]
    unfold t
    refine Finset.prod_nbij' (fun b ↦ (a, b)) Prod.snd ?_ ?_ ?_ ?_ ?_ <;> aesop
  refine ⟨s.image Prod.fst, ?_, ?_⟩
  · rw [show g = fun a ↦ (s.filter (Prod.fst · = a)).prod f from funext row]
    exact s.mulSupport_of_fiberwise_prod_subset_image f Prod.fst
  · simp_rw [row]
    exact Finset.prod_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem Prod.fst) f

@[to_additive]
theorem Function.HasFiniteMulSupport.row {f : α × β → M} (hf : HasFiniteMulSupport f) (a : α) :
    HasFiniteMulSupport (fun b ↦ f (a, b)) :=
  hf.fun_comp_of_injective (g := Prod.mk a) fun _ _ h ↦ congrArg Prod.snd h

@[to_additive]
theorem HasFinProd.finprod_row {f : α × β → M} {z : M} (h : HasFinProd f z) :
    HasFinProd (fun a ↦ finprod (fun b ↦ f (a, b)) (h.hasFiniteMulSupport.row a)) z :=
  h.curry fun a ↦ (hasFinProd_iff (h.hasFiniteMulSupport.row a)).mpr rfl

@[to_additive]
theorem finprod_curry (f : α × β → M) (hf : HasFiniteMulSupport f) :
    ∏ᶠ ab, f ab = finprod (fun a ↦ finprod (fun b ↦ f (a, b)) (hf.row a))
      hf.hasFinProd.finprod_row.hasFiniteMulSupport :=
  ((hasFinProd_iff hf).mpr rfl).finprod_row.finprod_eq.symm

@[to_additive]
theorem HasFinProd.finprod_row₃ {γ : Type*} {f : α × β × γ → M} {z : M} (h : HasFinProd f z) :
    HasFinProd (fun a ↦ finprod (fun b ↦ finprod (fun c ↦ f (a, b, c))
      ((h.hasFiniteMulSupport.row a).row b))
      (h.hasFiniteMulSupport.row a).hasFinProd.finprod_row.hasFiniteMulSupport) z :=
  h.curry fun a ↦ (hasFinProd_iff (h.hasFiniteMulSupport.row a)).mpr
    (finprod_curry _ (h.hasFiniteMulSupport.row a))

@[to_additive]
theorem finprod_curry₃ {γ : Type*} (f : α × β × γ → M) (h : HasFiniteMulSupport f) :
    ∏ᶠ abc, f abc = finprod (fun a ↦ finprod (fun b ↦ finprod (fun c ↦ f (a, b, c))
      ((h.row a).row b)) (h.row a).hasFinProd.finprod_row.hasFiniteMulSupport)
      h.hasFinProd.finprod_row₃.hasFiniteMulSupport :=
  ((hasFinProd_iff h).mpr rfl).finprod_row₃.finprod_eq.symm

@[to_additive]
theorem finprod_mem_finset_product (s : Finset (α × β)) (f : α × β → M) :
    have h := (finite_mulSupport_finprod_mem (s : Set (α × β)) f).mpr
      (s.finite_toSet.inter_of_left _)
    (∏ᶠ (ab) (_ : ab ∈ s), f ab) = finprod (fun a ↦
      finprod (fun b ↦ ∏ᶠ _ : (a, b) ∈ s, f (a, b)) (h.row a))
        h.hasFinProd.finprod_row.hasFiniteMulSupport :=
  finprod_curry _ ((finite_mulSupport_finprod_mem (s : Set (α × β)) f).mpr
    (s.finite_toSet.inter_of_left _))

@[to_additive]
theorem finprod_mem_finset_product₃ {γ : Type*} (s : Finset (α × β × γ)) (f : α × β × γ → M) :
    have h := (finite_mulSupport_finprod_mem (s : Set (α × β × γ)) f).mpr
      (s.finite_toSet.inter_of_left _)
    (∏ᶠ (abc) (_ : abc ∈ s), f abc) = finprod (fun a ↦ finprod (fun b ↦
      finprod (fun c ↦ ∏ᶠ _ : (a, b, c) ∈ s, f (a, b, c)) ((h.row a).row b))
        (h.row a).hasFinProd.finprod_row.hasFiniteMulSupport)
        h.hasFinProd.finprod_row₃.hasFiniteMulSupport :=
  finprod_curry₃ _ ((finite_mulSupport_finprod_mem (s : Set (α × β × γ)) f).mpr
    (s.finite_toSet.inter_of_left _))

/-- Group a product over a finite set of pairs by the finite set of second coordinates in
each fibre. This presentation is convenient for iteration. -/
@[to_additive /-- Group a sum over a finite set of pairs by the finite set of second
coordinates in each fibre. This presentation is convenient for iteration. -/]
theorem finprod_mem_finset_product' [DecidableEq α] [DecidableEq β] (s : Finset (α × β))
    (f : α × β → M) :
    have h := (finite_mulSupport_finprod_mem (s : Set (α × β)) f).mpr
      (s.finite_toSet.inter_of_left _)
    (∏ᶠ (ab) (_ : ab ∈ s), f ab) =
      finprod (fun a ↦ ∏ᶠ (b) (_ : b ∈ (s.filter fun ab ↦ ab.1 = a).image Prod.snd), f (a, b))
        (by
          apply finite_mulSupport_of_finite
          simpa using h.hasFinProd.finprod_row.hasFiniteMulSupport) := by
  simpa using finprod_mem_finset_product s f

@[to_additive]
theorem finprod_dmem {s : Set α} [DecidablePred (· ∈ s)] (f : ∀ a : α, a ∈ s → M)
    (hf : HasFiniteMulSupport (fun a ↦ ∏ᶠ h : a ∈ s, f a h)) :
    (∏ᶠ (a : α) (h : a ∈ s), f a h) =
      finprod (fun a ↦ if h : a ∈ s then f a h else 1)
        (by apply finite_mulSupport_of_finite; simpa only [finprod_eq_dif] using hf) := by
  simp only [finprod_eq_dif]

@[to_additive]
theorem Function.HasFiniteMulSupport.extend_range {f : α → β} [DecidablePred (· ∈ Set.range f)]
    {g : α → M} (hg : HasFiniteMulSupport g) (r : ∀ b, b ∈ Set.range f → α)
    (hr : ∀ b h, f (r b h) = b) :
    HasFiniteMulSupport (fun b ↦ if h : b ∈ Set.range f then g (r b h) else 1) := by
  refine (hg.image f).subset ?_
  intro b hb
  rw [mem_mulSupport] at hb
  split at hb
  · exact ⟨_, hb, hr b ‹b ∈ Set.range f›⟩
  · exact (hb rfl).elim

@[to_additive]
theorem finprod_emb_domain' {f : α → β} (hf : Injective f) [DecidablePred (· ∈ Set.range f)]
    (g : α → M) (hg : HasFiniteMulSupport g) :
    finprod (fun b ↦ if h : b ∈ Set.range f then g (Classical.choose h) else 1)
      (hg.extend_range (f := f) (fun _ h ↦ Classical.choose h)
        (fun _ h ↦ Classical.choose_spec h)) = ∏ᶠ a, g a := by
  classical
  let u := fun b ↦ if h : b ∈ Set.range f then g (Classical.choose h) else 1
  have hu : mulSupport u ⊆ ↑(hg.toFinset.image f) := by
    intro b hb
    simp only [mem_mulSupport, u] at hb
    split at hb
    · exact Finset.mem_image.mpr ⟨_, hg.mem_toFinset.mpr hb, Classical.choose_spec ‹b ∈ range f›⟩
    · exact (hb rfl).elim
  rw [finprod_eq_prod_of_mulSupport_subset _ hu, Finset.prod_image hf.injOn, finprod_eq_prod g hg]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold u
  rw [dite_eq_left (Set.mem_range_self i), hf (Classical.choose_spec (Set.mem_range_self i))]

@[to_additive]
theorem finprod_emb_domain (f : α ↪ β) [DecidablePred (· ∈ Set.range f)] (g : α → M)
    (hg : HasFiniteMulSupport g) :
    finprod (fun b ↦ if h : b ∈ Set.range f then g (Classical.choose h) else 1)
      (hg.extend_range (f := f) (fun _ h ↦ Classical.choose h)
        (fun _ h ↦ Classical.choose_spec h)) = ∏ᶠ a, g a :=
  finprod_emb_domain' f.injective g hg

@[simp, norm_cast]
lemma Nat.cast_finprod [Finite ι] {R : Type*} [CommSemiring R] (f : ι → ℕ) :
    ↑(∏ᶠ x, f x : ℕ) = ∏ᶠ x, (f x : R) :=
  (Nat.castRingHom R).map_finprod f.mulSupport.toFinite

/-- Casting a finite product needs no characteristic restriction, since the target
support is contained in the source support. -/
@[simp, norm_cast]
lemma Nat.cast_finprod' {R : Type*} [CommSemiring R] (f : ι → ℕ) (hf : HasFiniteMulSupport f) :
    (∏ᶠ x, f x : ℕ) = finprod (fun x ↦ (f x : R)) (hf.fun_comp (g := Nat.cast) Nat.cast_one) :=
  map_finprod (Nat.castRingHom R) hf

@[simp, norm_cast]
lemma Nat.cast_finprod_mem {s : Set ι} (hs : s.Finite) {R : Type*} [CommSemiring R] (f : ι → ℕ) :
    ↑(∏ᶠ x ∈ s, f x : ℕ) = ∏ᶠ x ∈ s, (f x : R) :=
  (Nat.castRingHom R).map_finprod_mem _ hs

@[simp, norm_cast]
lemma Nat.cast_finsum [Finite ι] {M : Type*} [AddCommMonoidWithOne M]
    (f : ι → ℕ) : ↑(∑ᶠ x, f x : ℕ) = ∑ᶠ x, (f x : M) :=
  (Nat.castAddMonoidHom M).map_finsum f.support.toFinite

@[simp, norm_cast]
lemma Nat.cast_finsum_mem {s : Set ι} (hs : s.Finite) {M : Type*}
    [AddCommMonoidWithOne M] (f : ι → ℕ) : ↑(∑ᶠ x ∈ s, f x : ℕ) = ∑ᶠ x ∈ s, (f x : M) :=
  (Nat.castAddMonoidHom M).map_finsum_mem _ hs

end type

/-!
### Some API for `fun a ↦ f a ^ count a s` on multisets
-/

namespace Multiset

variable {α M : Type*} [DecidableEq α] [CommMonoid M]

@[to_additive]
lemma mulSupport_fun_pow_count_subset (s : Multiset α) (f : α → M) :
    (fun a ↦ f a ^ count a s).mulSupport ⊆ s.toFinset := by
  simp +contextual [not_imp_comm]

@[to_additive (attr := fun_prop)]
lemma hasFiniteMulSupport_fun_pow_count (s : Multiset α) (f : α → M) :
    (fun a ↦ (f a) ^ s.count a).HasFiniteMulSupport :=
  s.toFinset.finite_toSet.subset <| mulSupport_fun_pow_count_subset ..

@[to_additive]
lemma prod_map_eq_finprod (s : Multiset α) (f : α → M) :
    (s.map f).prod = ∏ᶠ a, f a ^ s.count a := by
  rw [Finset.prod_multiset_map_count, eq_comm]
  exact finprod_eq_prod_of_mulSupport_subset _ <| mulSupport_fun_pow_count_subset ..

end Multiset
