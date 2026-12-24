/-
Copyright (c) 2020 Kexing Ying and Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Kevin Buzzard, Yury Kudryashov
-/
module

public import Mathlib.Algebra.BigOperators.Finprod.Basic
public import Mathlib.Algebra.Group.Support

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite sums and products on sets

A restricted product needs only finitely many nonidentity factors in the set.
These lemmas compare finite covers, distribute products and transport them along
maps of index sets. The additive versions use the nonzero terms.
-/

@[expose] public section

open Function Set

variable {α β ι G M N : Type*} [CommMonoid M] [CommMonoid N]

@[to_additive]
theorem finprod_cond_eq_prod_of_cond_iff (f : α → M) {p : α → Prop} {t : Finset α}
    (h : ∀ {x}, f x ≠ 1 → (p x ↔ x ∈ t)) :
    have hf : ({i | p i} ∩ mulSupport f).Finite :=
      t.finite_toSet.subset fun _ hx ↦ (h hx.2).mp hx.1
    (∏ᶠ (i) (_ : p i), f i) = ∏ i ∈ t, f i := by
  intro hf
  set s := { x | p x }
  change ∏ᶠ (i : α) (_ : i ∈ s), f i = ∏ i ∈ t, f i
  have : mulSupport (s.mulIndicator f) ⊆ t := by
    rw [Set.mulSupport_mulIndicator]
    intro x hx
    exact (h hx.2).1 hx.1
  rw [finprod_mem_def s f hf, finprod_eq_prod_of_mulSupport_subset _ this]
  refine Finset.prod_congr rfl fun x hx => mulIndicator_apply_eq_self.2 fun hxs => ?_
  contrapose! hxs
  exact (h hxs).2 hx

set_option backward.isDefEq.respectTransparency false in
@[to_additive]
theorem finprod_cond_ne (f : α → M) (a : α) [DecidableEq α] (hf : HasFiniteMulSupport f) :
    (∏ᶠ (i) (_ : i ≠ a), f i) = ∏ i ∈ hf.toFinset.erase a, f i := by
  apply finprod_cond_eq_prod_of_cond_iff
  intro x hx
  rw [Finset.mem_erase, Finite.mem_toFinset, mem_mulSupport]
  grind

@[to_additive]
theorem finprod_mem_eq_prod_of_inter_mulSupport_eq (f : α → M) {s : Set α} {t : Finset α}
    (h : s ∩ mulSupport f = ↑t ∩ mulSupport f) :
    have hf : (s ∩ mulSupport f).Finite := h.symm ▸ t.finite_toSet.inter_of_left _
    ∏ᶠ i ∈ s, f i = ∏ i ∈ t, f i :=
  finprod_cond_eq_prod_of_cond_iff _ <| by
    intro x hxf
    rw [← mem_mulSupport] at hxf
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · refine ((mem_inter_iff x t (mulSupport f)).mp ?_).1
      rw [← Set.ext_iff.mp h x, mem_inter_iff]
      exact ⟨hx, hxf⟩
    · refine ((mem_inter_iff x s (mulSupport f)).mp ?_).1
      rw [Set.ext_iff.mp h x, mem_inter_iff]
      exact ⟨hx, hxf⟩

@[to_additive]
theorem finprod_mem_eq_prod_of_subset (f : α → M) {s : Set α} {t : Finset α}
    (h₁ : s ∩ mulSupport f ⊆ t) (h₂ : ↑t ⊆ s) :
    have hf : (s ∩ mulSupport f).Finite := t.finite_toSet.subset h₁
    ∏ᶠ i ∈ s, f i = ∏ i ∈ t, f i :=
  finprod_cond_eq_prod_of_cond_iff _ fun hx => ⟨fun h => h₁ ⟨h, hx⟩, fun h => h₂ h⟩

@[to_additive]
theorem finprod_mem_eq_prod (f : α → M) {s : Set α} (hf : (s ∩ mulSupport f).Finite) :
    ∏ᶠ i ∈ s, f i = ∏ i ∈ hf.toFinset, f i :=
  finprod_mem_eq_prod_of_inter_mulSupport_eq _ <| by simp [inter_assoc]

set_option backward.isDefEq.respectTransparency false in
@[to_additive]
theorem finprod_mem_eq_prod_filter (f : α → M) (s : Set α) [DecidablePred (· ∈ s)]
    (hf : HasFiniteMulSupport f) :
    ∏ᶠ i ∈ s, f i = ∏ i ∈ hf.toFinset with i ∈ s, f i :=
  finprod_mem_eq_prod_of_inter_mulSupport_eq _ <| by
    ext x
    simp [and_comm]

@[to_additive]
theorem finprod_mem_eq_toFinset_prod (f : α → M) (s : Set α) [Fintype s] :
    ∏ᶠ i ∈ s, f i = ∏ i ∈ s.toFinset, f i :=
  finprod_mem_eq_prod_of_inter_mulSupport_eq _ <| by simp_rw [coe_toFinset s]

@[to_additive]
theorem finprod_mem_eq_finite_toFinset_prod (f : α → M) {s : Set α} (hs : s.Finite) :
    ∏ᶠ i ∈ s, f i = ∏ i ∈ hs.toFinset, f i :=
  finprod_mem_eq_prod_of_inter_mulSupport_eq _ <| by rw [hs.coe_toFinset]

@[to_additive]
theorem finprod_mem_finset_eq_prod (f : α → M) (s : Finset α) : ∏ᶠ i ∈ s, f i = ∏ i ∈ s, f i :=
  finprod_mem_eq_prod_of_inter_mulSupport_eq _ rfl

@[to_additive]
theorem finprod_mem_coe_finset (f : α → M) (s : Finset α) :
    (∏ᶠ i ∈ (s : Set α), f i) = ∏ i ∈ s, f i :=
  finprod_mem_eq_prod_of_inter_mulSupport_eq _ rfl

@[to_additive]
theorem finprod_mem_eq_one_of_forall_eq_one {f : α → M} {s : Set α} (h : ∀ x ∈ s, f x = 1) :
    have hf : (s ∩ mulSupport f).Finite := finite_empty.subset fun i hi ↦ (hi.2 (h i hi.1)).elim
    ∏ᶠ i ∈ s, f i = 1 := by
  intro hf
  rw [finprod_mem_eq_prod f hf]
  exact Finset.prod_eq_one fun i hi ↦ h i (hf.mem_toFinset.mp hi).1

@[to_additive]
theorem finprod_mem_inter_mulSupport (f : α → M) (s : Set α)
    (hf : (s ∩ mulSupport f).Finite := by finite_support) :
    ∏ᶠ i ∈ s ∩ mulSupport f, f i = ∏ᶠ i ∈ s, f i := by
  rw [finprod_mem_eq_prod f hf]
  exact finprod_mem_eq_prod_of_inter_mulSupport_eq _ (by rw [hf.coe_toFinset])

@[to_additive]
theorem finprod_mem_inter_mulSupport_eq (f : α → M) (s t : Set α)
    (h : s ∩ mulSupport f = t ∩ mulSupport f)
    (hs : (s ∩ mulSupport f).Finite := by finite_support) :
    have ht : (t ∩ mulSupport f).Finite := h ▸ hs
    ∏ᶠ i ∈ s, f i = ∏ᶠ i ∈ t, f i := by
  rw [finprod_mem_eq_prod f hs]
  exact (finprod_mem_eq_prod_of_inter_mulSupport_eq _ (by
    rw [hs.coe_toFinset, h, inter_assoc, inter_self])).symm

@[to_additive]
theorem finprod_mem_inter_mulSupport_eq' (f : α → M) (s t : Set α)
    (h : ∀ x ∈ mulSupport f, x ∈ s ↔ x ∈ t)
    (hs : (s ∩ mulSupport f).Finite := by finite_support) :
    have ht : (t ∩ mulSupport f).Finite := hs.subset fun x hx ↦ ⟨(h x hx.2).mpr hx.1, hx.2⟩
    ∏ᶠ i ∈ s, f i = ∏ᶠ i ∈ t, f i :=
  finprod_mem_inter_mulSupport_eq f s t (Set.ext fun x ↦ and_congr_left (h x)) hs

@[to_additive]
theorem finprod_mem_univ (f : α → M) (hf : HasFiniteMulSupport f := by finite_support) :
    ∏ᶠ i ∈ @Set.univ α, f i = ∏ᶠ i : α, f i :=
  finprod_congr (fun _ ↦ finprod_true _) ((finite_mulSupport_finprod_mem _ _).mpr
    (hf.inter_of_right _))

variable {f g : α → M} {a b : α} {s t : Set α}

@[to_additive]
theorem finprod_mem_congr (h₀ : s = t) (h₁ : ∀ x ∈ t, f x = g x)
    (hf : (s ∩ mulSupport f).Finite := by finite_support) :
    have hg : (t ∩ mulSupport g).Finite := (h₀ ▸ hf : (t ∩ mulSupport f).Finite).subset
      fun i hi ↦ ⟨hi.1, fun he ↦ hi.2 ((h₁ i hi.1).symm.trans he)⟩
    ∏ᶠ i ∈ s, f i = ∏ᶠ i ∈ t, g i := by
  subst t
  exact finprod_congr (fun i ↦ finprod_congr_Prop rfl (h₁ i))
    ((finite_mulSupport_finprod_mem _ _).mpr hf)

@[to_additive]
theorem finprod_eq_one_of_forall_eq_one {f : α → M} (h : ∀ x, f x = 1) :
    have hf : HasFiniteMulSupport f := finite_empty.subset fun x hx ↦ (hx (h x)).elim
    ∏ᶠ i, f i = 1 := by
  intro hf
  rw [finprod_eq_prod f hf]
  exact Finset.prod_eq_one fun i _ ↦ h i

@[to_additive finsum_cond_pos]
theorem one_lt_finprod_cond {M : Type*} [CommMonoid M] [PartialOrder M] [IsOrderedCancelMonoid M]
    {f : ι → M} {p : ι → Prop} (h : ∀ i, p i → 1 ≤ f i) (h' : ∃ i, p i ∧ 1 < f i)
    (hf : (mulSupport f ∩ {i | p i}).Finite) :
    have hs : ({i | p i} ∩ mulSupport f).Finite := inter_comm _ _ ▸ hf
    1 < ∏ᶠ (i) (_ : p i), f i := by
  intro hs
  rw [finprod_cond_eq_prod_of_cond_iff (t := hf.toFinset)]
  · apply Finset.one_lt_prod'
    · simp +contextual [h]
    · aesop
  · simp +contextual

@[to_additive finsum_pos]
theorem one_lt_finprod {M : Type*} [CommMonoid M] [PartialOrder M] [IsOrderedCancelMonoid M]
    {f : ι → M}
    (h : ∀ i, 1 ≤ f i) (h' : ∃ i, 1 < f i) (hf : HasFiniteMulSupport f) : 1 < ∏ᶠ i, f i := by
  rw [← finprod_mem_univ f hf]
  apply one_lt_finprod_cond <;> simpa

/-- Monotonicity of `finprod`. See `finprod_le_finprod₀` for a variant where
`M` is a `CommMonoidWithZero`. -/
@[to_additive /-- Monotonicity of `finsum.` -/]
lemma finprod_le_finprod [PartialOrder M] [MulLeftMono M] (hf : HasFiniteMulSupport f)
    (hg : HasFiniteMulSupport g) (h : f ≤ g) :
    ∏ᶠ a, f a ≤ ∏ᶠ a, g a := by
  have : Fintype ↑(f.mulSupport ∪ g.mulSupport) := (hf.union hg).fintype
  let s := (f.mulSupport ∪ g.mulSupport).toFinset
  rw [finprod_eq_finsetProd_of_mulSupport_subset f (show f.mulSupport ⊆ s by grind),
    finprod_eq_finsetProd_of_mulSupport_subset g (show g.mulSupport ⊆ s by grind)]
  exact Finset.prod_le_prod fun i _ ↦ h i

/-- Monotonicity of `finprod`. See `finprod_le_finprod` for a variant where
`M` is an ordered `CommMonoid`. -/
lemma finprod_le_finprod₀ {M : Type*} [CommMonoidWithZero M] [PartialOrder M] [ZeroLEOneClass M]
    [PosMulMono M] {f g : α → M} (hf : HasFiniteMulSupport f) (hf₀ : ∀ a, 0 ≤ f a)
    (hg : HasFiniteMulSupport g) (h : f ≤ g) :
    ∏ᶠ a, f a ≤ ∏ᶠ a, g a := by
  have : Fintype ↑(f.mulSupport ∪ g.mulSupport) := (hf.union hg).fintype
  let s := (f.mulSupport ∪ g.mulSupport).toFinset
  rw [finprod_eq_finsetProd_of_mulSupport_subset f (show f.mulSupport ⊆ s by grind),
    finprod_eq_finsetProd_of_mulSupport_subset g (show g.mulSupport ⊆ s by grind)]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hf₀ i) fun i _ ↦ h i

lemma finprod_zero_le_one {M α : Type*} [CommMonoidWithZero M] [PartialOrder M]
    [ZeroLEOneClass M] [PosMulMono M] (hf : HasFiniteMulSupport (fun _ : α ↦ (0 : M))) :
    ∏ᶠ _ : α, (0 : M) ≤ 1 := by
  rw [← finprod_one (α := α)]
  exact finprod_le_finprod₀ hf (fun _ ↦ le_rfl) (by fun_prop) fun _ ↦ zero_le_one

/-!
### Distributivity w.r.t. addition, subtraction, and (scalar) multiplication
-/


set_option backward.isDefEq.respectTransparency false in
/-- If the multiplicative supports of `f` and `g` are finite, then the product of `f i * g i` equals
the product of `f i` multiplied by the product of `g i`. -/
@[to_additive
      /-- If the additive supports of `f` and `g` are finite, then the sum of `f i + g i`
      equals the sum of `f i` plus the sum of `g i`. -/]
theorem finprod_mul_distrib (hf : HasFiniteMulSupport f) (hg : HasFiniteMulSupport g) :
    ∏ᶠ i, f i * g i = (∏ᶠ i, f i) * ∏ᶠ i, g i := by
  classical
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset f hf Finset.subset_union_left,
      finprod_eq_prod_of_mulSupport_toFinset_subset g hg Finset.subset_union_right, ←
      Finset.prod_mul_distrib]
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    simp only [Finset.coe_union, Finite.coe_toFinset, mulSupport_subset_iff,
      mem_union, mem_mulSupport]
    intro x
    contrapose!
    rintro ⟨hf, hg⟩
    simp [hf, hg]

/-- The product of `f i * (g i)⁻¹` equals the product of `f i` times the inverse
of the product of `g i`, when both multiplicative supports are finite. -/
theorem finprod_div_distrib [DivisionCommMonoid G] {f g : α → G} (hf : HasFiniteMulSupport f)
    (hg : HasFiniteMulSupport g) :
    (∏ᶠ i, f i * (g i)⁻¹) = (∏ᶠ i, f i) * (∏ᶠ i, g i)⁻¹ := by
  simp only [finprod_mul_distrib hf hg.fun_inv, finprod_inv_distrib g hg]

/-- If the additive supports of `f` and `g` are finite, the sum of `f i - g i`
equals the sum of `f i` minus the sum of `g i`. -/
theorem finsum_sub_distrib [SubtractionCommMonoid G] {f g : α → G} (hf : HasFiniteSupport f)
    (hg : HasFiniteSupport g) :
    (∑ᶠ i, (f i - g i)) = (∑ᶠ i, f i) - (∑ᶠ i, g i) := by
  simp only [sub_eq_add_neg, finsum_add_distrib hf hg.fun_neg, finsum_neg_distrib g hg]

/-- A more general version of `finprod_mem_mul_distrib` that only requires `s ∩ mulSupport f` and
`s ∩ mulSupport g` rather than `s` to be finite. -/
@[to_additive
      /-- A more general version of `finsum_mem_add_distrib` that only requires `s ∩ support f`
      and `s ∩ support g` rather than `s` to be finite. -/]
theorem finprod_mem_mul_distrib' (hf : (s ∩ mulSupport f).Finite) (hg : (s ∩ mulSupport g).Finite) :
    have hfg : (s ∩ mulSupport (fun i ↦ f i * g i)).Finite := by
      apply (hf.union hg).subset
      rw [← inter_union_distrib_left]
      exact inter_subset_inter_right _ (mulSupport_mul _ _)
    ∏ᶠ i ∈ s, f i * g i = (∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ s, g i := by
  intro hfg
  have hf' : HasFiniteMulSupport (s.mulIndicator f) := by
    rwa [HasFiniteMulSupport, mulSupport_mulIndicator]
  have hg' : HasFiniteMulSupport (s.mulIndicator g) := by
    rwa [HasFiniteMulSupport, mulSupport_mulIndicator]
  rw [finprod_mem_def _ _ hfg, finprod_mem_def _ _ hf, finprod_mem_def _ _ hg,
    ← finprod_mul_distrib hf' hg']
  exact finprod_congr (congrFun (mulIndicator_mul s f g))
    ((finite_mulSupport_indicator _ _).mpr hfg)

/-- The product of the constant function `1` over any set equals `1`. -/
@[to_additive /-- The sum of the constant function `0` over any set equals `0`. -/]
theorem finprod_mem_one (s : Set α) :
    have hf := hasFiniteMulSupport_one (α := α) (M := M)
    (∏ᶠ i ∈ s, (1 : M)) = 1 :=
  finprod_mem_eq_one_of_forall_eq_one fun _ _ ↦ rfl

/-- If a function `f` equals `1` on a set `s`, then the product of `f i` over `i ∈ s` equals `1`. -/
@[to_additive
      /-- If a function `f` equals `0` on a set `s`, then the sum of `f i` over `i ∈ s`
      equals `0`. -/]
theorem finprod_mem_of_eqOn_one (hf : s.EqOn f 1) :
    have h : (s ∩ mulSupport f).Finite :=
      finite_empty.subset fun _ hi ↦ (hi.2 (hf hi.1)).elim
    ∏ᶠ i ∈ s, f i = 1 :=
  finprod_mem_eq_one_of_forall_eq_one fun _ hi ↦ hf hi

/-- If the product of `f i` over `i ∈ s` is not equal to `1`, then there is some `x ∈ s` such that
`f x ≠ 1`. -/
@[to_additive
      /-- If the sum of `f i` over `i ∈ s` is not equal to `0`, then there is some `x ∈ s`
      such that `f x ≠ 0`. -/]
theorem exists_ne_one_of_finprod_mem_ne_one (hf : (s ∩ mulSupport f).Finite)
    (h : ∏ᶠ i ∈ s, f i ≠ 1) : ∃ x ∈ s, f x ≠ 1 := by
  by_contra! h'
  exact h (finprod_mem_of_eqOn_one h')

/-- Given a finite set `s`, the product of `f i * g i` over `i ∈ s` equals the product of `f i`
over `i ∈ s` times the product of `g i` over `i ∈ s`. -/
@[to_additive
      /-- Given a finite set `s`, the sum of `f i + g i` over `i ∈ s` equals the sum of `f i`
      over `i ∈ s` plus the sum of `g i` over `i ∈ s`. -/]
theorem finprod_mem_mul_distrib (hs : s.Finite) :
    ∏ᶠ i ∈ s, f i * g i = (∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ s, g i :=
  finprod_mem_mul_distrib' (hs.inter_of_left _) (hs.inter_of_left _)

@[to_additive]
theorem MonoidHom.map_finprod {f : α → M} (g : M →* N) (hf : HasFiniteMulSupport f) :
    g (∏ᶠ i, f i) = finprod (fun i ↦ g (f i))
      (hf.subset (mulSupport_comp_subset (map_one g) f)) :=
  (((hasFinProd_iff hf).mpr rfl).map g).finprod_eq.symm

@[to_additive]
theorem map_finprod {G : Type*} [FunLike G M N] [MonoidHomClass G M N] (g : G)
    (hf : HasFiniteMulSupport f) :
    g (∏ᶠ i, f i) = finprod (fun i ↦ g (f i))
      (hf.subset (mulSupport_comp_subset (map_one g) f)) :=
  (g : M →* N).map_finprod hf

@[to_additive]
theorem finprod_pow (hf : HasFiniteMulSupport f) (n : ℕ) : (∏ᶠ i, f i) ^ n = ∏ᶠ i, f i ^ n :=
  (powMonoidHom n).map_finprod hf

theorem finsum_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {f : ι → R}
    (hf : HasFiniteSupport f) (x : M) : (∑ᶠ i, f i) • x = ∑ᶠ i, f i • x :=
  ((smulAddHom R M).flip x).map_finsum hf

theorem smul_finsum {R M : Type*} [AddCommMonoid M] [DistribSMul R M] (c : R)
    {f : ι → M} (hf : HasFiniteSupport f) : (c • ∑ᶠ i, f i) = ∑ᶠ i, c • f i :=
  (DistribSMul.toAddMonoidHom M c).map_finsum hf

/-- A more general version of `MonoidHom.map_finprod_mem` that requires `s ∩ mulSupport f` rather
than `s` to be finite. -/
@[to_additive
      /-- A more general version of `AddMonoidHom.map_finsum_mem` that requires
      `s ∩ support f` rather than `s` to be finite. -/]
theorem MonoidHom.map_finprod_mem' {f : α → M} (g : M →* N) (h₀ : (s ∩ mulSupport f).Finite) :
    have hg : (s ∩ mulSupport (fun i ↦ g (f i))).Finite :=
      h₀.subset (inter_subset_inter_right _ (mulSupport_comp_subset g.map_one f))
    g (∏ᶠ j ∈ s, f j) = ∏ᶠ i ∈ s, g (f i) := by
  have hf := (finite_mulSupport_finprod_mem s f).mpr h₀
  rw [g.map_finprod hf]
  exact finprod_congr (fun i ↦ g.map_finprod_Prop _) (hf.fun_comp g.map_one)

/-- Given a monoid homomorphism `g : M →* N` and a function `f : α → M`, the value of `g` at the
product of `f i` over `i ∈ s` equals the product of `g (f i)` over `s`. -/
@[to_additive
      /-- Given an additive monoid homomorphism `g : M →* N` and a function `f : α → M`, the
      value of `g` at the sum of `f i` over `i ∈ s` equals the sum of `g (f i)` over `s`. -/]
theorem MonoidHom.map_finprod_mem (f : α → M) (g : M →* N) (hs : s.Finite) :
    g (∏ᶠ j ∈ s, f j) = ∏ᶠ i ∈ s, g (f i) :=
  g.map_finprod_mem' (hs.inter_of_left _)

@[to_additive]
theorem MulEquiv.map_finprod_mem (g : M ≃* N) (f : α → M) {s : Set α} (hs : s.Finite) :
    g (∏ᶠ i ∈ s, f i) = ∏ᶠ i ∈ s, g (f i) :=
  g.toMonoidHom.map_finprod_mem f hs

@[to_additive]
theorem finprod_mem_inv_distrib [DivisionCommMonoid G] (f : α → G) (hs : s.Finite) :
    (∏ᶠ x ∈ s, (f x)⁻¹) = (∏ᶠ x ∈ s, f x)⁻¹ :=
  ((MulEquiv.inv G).map_finprod_mem f hs).symm

/-- Over a finite set `s`, the product of `f i * (g i)⁻¹` equals the product of `f i`
times the inverse of the product of `g i`. -/
theorem finprod_mem_div_distrib [DivisionCommMonoid G] (f g : α → G) (hs : s.Finite) :
    (∏ᶠ i ∈ s, f i * (g i)⁻¹) = (∏ᶠ i ∈ s, f i) * (∏ᶠ i ∈ s, g i)⁻¹ := by
  simp only [finprod_mem_mul_distrib hs, finprod_mem_inv_distrib g hs]

/-- Over a finite set `s`, the sum of `f i - g i` equals the sum of `f i`
minus the sum of `g i`. -/
theorem finsum_mem_sub_distrib [SubtractionCommMonoid G] (f g : α → G) (hs : s.Finite) :
    (∑ᶠ i ∈ s, (f i - g i)) = (∑ᶠ i ∈ s, f i) - (∑ᶠ i ∈ s, g i) := by
  simp only [sub_eq_add_neg, finsum_mem_add_distrib hs, finsum_mem_neg_distrib g hs]

/-!
### `∏ᶠ x ∈ s, f x` and set operations
-/


/-- The product of any function over an empty set is `1`. -/
@[to_additive /-- The sum of any function over an empty set is `0`. -/]
theorem finprod_mem_empty : (∏ᶠ i ∈ (∅ : Set α), f i) = 1 := by simp

/-- A set `s` is nonempty if the product of some function over `s` is not equal to `1`. -/
@[to_additive
/-- A set `s` is nonempty if the sum of some function over `s` is not equal to `0`. -/]
theorem nonempty_of_finprod_mem_ne_one (hf : (s ∩ mulSupport f).Finite)
    (h : ∏ᶠ i ∈ s, f i ≠ 1) : s.Nonempty :=
  nonempty_iff_ne_empty.2 fun h' => h <| h'.symm ▸ finprod_mem_empty

/-- Given finite sets `s` and `t`, the product of `f i` over `i ∈ s ∪ t` times the product of
`f i` over `i ∈ s ∩ t` equals the product of `f i` over `i ∈ s` times the product of `f i`
over `i ∈ t`. -/
@[to_additive
      /-- Given finite sets `s` and `t`, the sum of `f i` over `i ∈ s ∪ t` plus the sum of
      `f i` over `i ∈ s ∩ t` equals the sum of `f i` over `i ∈ s` plus the sum of `f i`
      over `i ∈ t`. -/]
theorem finprod_mem_union_inter (hs : s.Finite) (ht : t.Finite) :
    have hu := hs.union ht
    have hi := hs.inter_of_left t
    ((∏ᶠ i ∈ s ∪ t, f i) * ∏ᶠ i ∈ s ∩ t, f i) = (∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ t, f i := by
  intro hu hi
  classical
  rw [finprod_mem_eq_finite_toFinset_prod f (hs.union ht),
    finprod_mem_eq_finite_toFinset_prod f (hs.inter_of_left t),
    finprod_mem_eq_finite_toFinset_prod f hs, finprod_mem_eq_finite_toFinset_prod f ht,
    Finite.toFinset_union hs ht, Finite.toFinset_inter hs ht, Finset.prod_union_inter]

/-- A more general version of `finprod_mem_union_inter` that requires `s ∩ mulSupport f` and
`t ∩ mulSupport f` rather than `s` and `t` to be finite. -/
@[to_additive
      /-- A more general version of `finsum_mem_union_inter` that requires `s ∩ support f` and
      `t ∩ support f` rather than `s` and `t` to be finite. -/]
theorem finprod_mem_union_inter' (hs : (s ∩ mulSupport f).Finite) (ht : (t ∩ mulSupport f).Finite) :
    have hu : ((s ∪ t) ∩ mulSupport f).Finite := by
      rw [union_inter_distrib_right]
      exact hs.union ht
    have hi : ((s ∩ t) ∩ mulSupport f).Finite :=
      hs.subset (inter_subset_inter_left _ inter_subset_left)
    ((∏ᶠ i ∈ s ∪ t, f i) * ∏ᶠ i ∈ s ∩ t, f i) = (∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ t, f i := by
  intro hu hi
  rw [← finprod_mem_inter_mulSupport f s hs, ← finprod_mem_inter_mulSupport f t ht,
    ← finprod_mem_union_inter hs ht]
  exact congrArg₂ (· * ·)
    ((finprod_mem_inter_mulSupport f _ hu).symm.trans
      (finprod_mem_congr (union_inter_distrib_right s t _) (fun _ _ ↦ rfl) (hu.inter_of_left _)))
    ((finprod_mem_inter_mulSupport f _ hi).symm.trans
      (finprod_mem_congr (by ext; simp; tauto) (fun _ _ ↦ rfl) (hi.inter_of_left _)))

/-- A more general version of `finprod_mem_union` that requires `s ∩ mulSupport f` and
`t ∩ mulSupport f` rather than `s` and `t` to be finite. -/
@[to_additive
      /-- A more general version of `finsum_mem_union` that requires `s ∩ support f` and
      `t ∩ support f` rather than `s` and `t` to be finite. -/]
theorem finprod_mem_union' (hst : Disjoint s t) (hs : (s ∩ mulSupport f).Finite)
    (ht : (t ∩ mulSupport f).Finite) :
    have hu : ((s ∪ t) ∩ mulSupport f).Finite := by
      rw [union_inter_distrib_right]
      exact hs.union ht
    ∏ᶠ i ∈ s ∪ t, f i = (∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ t, f i := by
  intro hu
  rw [← finprod_mem_union_inter' hs ht, finprod_mem_eq_one_of_forall_eq_one (s := s ∩ t), mul_one]
  exact fun _ hx ↦ (Set.disjoint_left.mp hst hx.1 hx.2).elim

/-- Given two finite disjoint sets `s` and `t`, the product of `f i` over `i ∈ s ∪ t` equals the
product of `f i` over `i ∈ s` times the product of `f i` over `i ∈ t`. -/
@[to_additive
      /-- Given two finite disjoint sets `s` and `t`, the sum of `f i` over `i ∈ s ∪ t` equals
      the sum of `f i` over `i ∈ s` plus the sum of `f i` over `i ∈ t`. -/]
theorem finprod_mem_union (hst : Disjoint s t) (hs : s.Finite) (ht : t.Finite) :
    have hu := hs.union ht
    ∏ᶠ i ∈ s ∪ t, f i = (∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ t, f i :=
  finprod_mem_union' hst (hs.inter_of_left _) (ht.inter_of_left _)

/-- A more general version of `finprod_mem_union'` that requires `s ∩ mulSupport f` and
`t ∩ mulSupport f` rather than `s` and `t` to be disjoint -/
@[to_additive
      /-- A more general version of `finsum_mem_union'` that requires `s ∩ support f` and
      `t ∩ support f` rather than `s` and `t` to be disjoint -/]
theorem finprod_mem_union'' (hst : Disjoint (s ∩ mulSupport f) (t ∩ mulSupport f))
    (hs : (s ∩ mulSupport f).Finite) (ht : (t ∩ mulSupport f).Finite) :
    have hu : ((s ∪ t) ∩ mulSupport f).Finite := by
      rw [union_inter_distrib_right]
      exact hs.union ht
    ∏ᶠ i ∈ s ∪ t, f i = (∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ t, f i := by
  intro hu
  rw [← finprod_mem_union_inter' hs ht, finprod_mem_eq_one_of_forall_eq_one (s := s ∩ t), mul_one]
  exact fun _ hx ↦ notMem_mulSupport.mp fun hi ↦
    Set.disjoint_left.mp hst ⟨hx.1, hi⟩ ⟨hx.2, hi⟩

/-- The product of `f i` over `i ∈ {a}` equals `f a`. -/
@[to_additive /-- The sum of `f i` over `i ∈ {a}` equals `f a`. -/]
theorem finprod_mem_singleton :
    have hs := finite_singleton a
    (∏ᶠ i ∈ ({a} : Set α), f i) = f a := by
  intro hs
  rw [finprod_mem_eq_finite_toFinset_prod f (finite_singleton a)]
  simp

@[to_additive (attr := simp)]
theorem finprod_cond_eq_left :
    have hs := finite_singleton a
    (∏ᶠ (i) (_ : i = a), f i) = f a :=
  finprod_mem_singleton

@[to_additive (attr := simp)]
theorem finprod_cond_eq_right :
    have hs : {i | a = i}.Finite := by
      rw [show {i | a = i} = {a} by ext; exact eq_comm]
      exact finite_singleton a
    (∏ᶠ (i) (_ : a = i), f i) = f a := by
  intro hs
  exact (finprod_mem_congr (s := {i | a = i}) (t := {a}) (by ext; exact eq_comm)
    (fun _ _ ↦ rfl) (hs.inter_of_left _)).trans finprod_mem_singleton

/-- A more general version of `finprod_mem_insert` that requires `s ∩ mulSupport f` rather than `s`
to be finite. -/
@[to_additive
      /-- A more general version of `finsum_mem_insert` that requires `s ∩ support f` rather
      than `s` to be finite. -/]
theorem finprod_mem_insert' (f : α → M) (h : a ∉ s) (hs : (s ∩ mulSupport f).Finite) :
    have hi : (insert a s ∩ mulSupport f).Finite :=
      (hs.insert a).subset fun x hx ↦ hx.1.imp_right fun hxs ↦ ⟨hxs, hx.2⟩
    ∏ᶠ i ∈ insert a s, f i = f a * ∏ᶠ i ∈ s, f i := by
  intro hi
  exact (finprod_mem_congr (insert_eq a s) (fun _ _ ↦ rfl) hi).trans <|
    (finprod_mem_union' (disjoint_singleton_left.mpr h)
      ((finite_singleton a).inter_of_left _) hs).trans
      (congrArg (· * _) finprod_mem_singleton)

/-- Given a finite set `s` and an element `a ∉ s`, the product of `f i` over `i ∈ insert a s` equals
`f a` times the product of `f i` over `i ∈ s`. -/
@[to_additive
      /-- Given a finite set `s` and an element `a ∉ s`, the sum of `f i` over `i ∈ insert a s`
      equals `f a` plus the sum of `f i` over `i ∈ s`. -/]
theorem finprod_mem_insert (f : α → M) (h : a ∉ s) (hs : s.Finite) :
    have hi := hs.insert a
    ∏ᶠ i ∈ insert a s, f i = f a * ∏ᶠ i ∈ s, f i :=
  finprod_mem_insert' f h <| hs.inter_of_left _

/-- If `f a = 1` when `a ∉ s`, then the product of `f i` over `i ∈ insert a s` equals the product of
`f i` over `i ∈ s`. -/
@[to_additive
      /-- If `f a = 0` when `a ∉ s`, then the sum of `f i` over `i ∈ insert a s` equals the sum
      of `f i` over `i ∈ s`. -/]
theorem finprod_mem_insert_of_eq_one_if_notMem (h : a ∉ s → f a = 1)
    (hs : (s ∩ mulSupport f).Finite := by finite_support) :
    have hi : (insert a s ∩ mulSupport f).Finite :=
      (hs.insert a).subset fun x hx ↦ hx.1.imp_right fun hxs ↦ ⟨hxs, hx.2⟩
    ∏ᶠ i ∈ insert a s, f i = ∏ᶠ i ∈ s, f i := by
  intro hi
  refine finprod_mem_inter_mulSupport_eq' _ _ _ (fun x hx => ⟨?_, Or.inr⟩) hi
  rintro (rfl | hxs)
  exacts [not_imp_comm.1 h hx, hxs]

/-- If `f a = 1`, then the product of `f i` over `i ∈ insert a s` equals the product of `f i` over
`i ∈ s`. -/
@[to_additive
      /-- If `f a = 0`, then the sum of `f i` over `i ∈ insert a s` equals the sum of `f i`
      over `i ∈ s`. -/]
theorem finprod_mem_insert_one (h : f a = 1) (hs : (s ∩ mulSupport f).Finite := by finite_support) :
    have hi : (insert a s ∩ mulSupport f).Finite :=
      (hs.insert a).subset fun x hx ↦ hx.1.imp_right fun hxs ↦ ⟨hxs, hx.2⟩
    ∏ᶠ i ∈ insert a s, f i = ∏ᶠ i ∈ s, f i :=
  finprod_mem_insert_of_eq_one_if_notMem (fun _ => h) hs

/-- If the multiplicative support of `f` is finite, then for every `x` in the domain of `f`, `f x`
divides `finprod f`. -/
theorem finprod_mem_dvd {f : α → N} (a : α) (hf : HasFiniteMulSupport f) : f a ∣ finprod f := by
  by_cases ha : a ∈ mulSupport f
  · rw [finprod_eq_prod_of_mulSupport_toFinset_subset f hf (Set.Subset.refl _)]
    exact Finset.dvd_prod_of_mem f ((Finite.mem_toFinset hf).mpr ha)
  · rw [notMem_mulSupport.mp ha]
    exact one_dvd (finprod f)

/-- The product of `f i` over `i ∈ {a, b}`, `a ≠ b`, is equal to `f a * f b`. -/
@[to_additive /-- The sum of `f i` over `i ∈ {a, b}`, `a ≠ b`, is equal to `f a + f b`. -/]
theorem finprod_mem_pair (h : a ≠ b) :
    have hs := (finite_singleton b).insert a
    (∏ᶠ i ∈ ({a, b} : Set α), f i) = f a * f b := by
  intro hs
  rw [finprod_mem_insert, finprod_mem_singleton]
  exacts [h, finite_singleton b]

/-- The product of `f y` over `y ∈ g '' s` equals the product of `f (g i)` over `s`
provided that `g` is injective on `s ∩ mulSupport (f ∘ g)`. -/
@[to_additive
      /-- The sum of `f y` over `y ∈ g '' s` equals the sum of `f (g i)` over `s` provided that
      `g` is injective on `s ∩ support (f ∘ g)`. -/]
theorem finprod_mem_image' {s : Set β} {g : β → α} (hg : (s ∩ mulSupport (f ∘ g)).InjOn g)
    (hs : (s ∩ mulSupport (f ∘ g)).Finite := by finite_support) :
    have hi : (g '' s ∩ mulSupport f).Finite := by
      rw [image_inter_mulSupport_eq]
      exact hs.image g
    ∏ᶠ i ∈ g '' s, f i = ∏ᶠ j ∈ s, f (g j) := by
  classical
  have hg' : ∀ x ∈ hs.toFinset, ∀ y ∈ hs.toFinset, g x = g y → x = y := by
    simpa only [hs.mem_toFinset]
  have := finprod_mem_eq_prod (comp f g) hs
  unfold Function.comp at this
  rw [this, ← Finset.prod_image hg']
  refine finprod_mem_eq_prod_of_inter_mulSupport_eq f ?_
  rw [Finset.coe_image, hs.coe_toFinset, ← image_inter_mulSupport_eq, inter_assoc, inter_self]

/-- The product of `f y` over `y ∈ g '' s` equals the product of `f (g i)` over `s` provided that
`g` is injective on `s`. -/
@[to_additive
      /-- The sum of `f y` over `y ∈ g '' s` equals the sum of `f (g i)` over `s` provided that
      `g` is injective on `s`. -/]
theorem finprod_mem_image {s : Set β} {g : β → α} (hg : s.InjOn g)
    (hs : (s ∩ mulSupport (f ∘ g)).Finite := by finite_support) :
    have hi : (g '' s ∩ mulSupport f).Finite := by
      rw [image_inter_mulSupport_eq]
      exact hs.image g
    ∏ᶠ i ∈ g '' s, f i = ∏ᶠ j ∈ s, f (g j) :=
  finprod_mem_image' (hg.mono inter_subset_left) hs

/-- The product of `f y` over `y ∈ Set.range g` equals the product of `f (g i)` over all `i`
provided that `g` is injective on `mulSupport (f ∘ g)`. -/
@[to_additive
      /-- The sum of `f y` over `y ∈ Set.range g` equals the sum of `f (g i)` over all `i`
      provided that `g` is injective on `support (f ∘ g)`. -/]
theorem finprod_mem_range' {g : β → α} (hg : (mulSupport (f ∘ g)).InjOn g)
    (hf : HasFiniteMulSupport (f ∘ g) := by finite_support) :
    have hr : (range g ∩ mulSupport f).Finite := by
      rw [← image_univ, image_inter_mulSupport_eq, univ_inter]
      exact hf.image g
    ∏ᶠ i ∈ range g, f i = ∏ᶠ j, f (g j) := by
  have hi : (g '' univ ∩ mulSupport f).Finite := by
    rw [image_inter_mulSupport_eq, univ_inter]
    exact hf.image g
  exact (finprod_mem_congr (image_univ (f := g)) (fun _ _ ↦ rfl) hi).symm.trans <|
    (finprod_mem_image' (hg.mono inter_subset_right) (hf.inter_of_right univ)).trans
      (finprod_mem_univ _ hf)

/-- The product of `f y` over `y ∈ Set.range g` equals the product of `f (g i)` over all `i`
provided that `g` is injective. -/
@[to_additive
      /-- The sum of `f y` over `y ∈ Set.range g` equals the sum of `f (g i)` over all `i`
      provided that `g` is injective. -/]
theorem finprod_mem_range {g : β → α} (hg : Injective g)
    (hf : HasFiniteMulSupport (f ∘ g) := by finite_support) :
    have hr : (range g ∩ mulSupport f).Finite := by
      rw [← image_univ, image_inter_mulSupport_eq, univ_inter]
      exact hf.image g
    ∏ᶠ i ∈ range g, f i = ∏ᶠ j, f (g j) :=
  finprod_mem_range' hg.injOn hf

/-- See also `Finset.prod_bij`. -/
@[to_additive /-- See also `Finset.sum_bij`. -/]
theorem finprod_mem_eq_of_bijOn {s : Set α} {t : Set β} {f : α → M} {g : β → M} (e : α → β)
    (he₀ : s.BijOn e t) (he₁ : ∀ x ∈ s, f x = g (e x))
    (hf : (s ∩ mulSupport f).Finite := by finite_support) :
    have hg : (t ∩ mulSupport g).Finite := by
      rw [← he₀.image_eq, image_inter_mulSupport_eq]
      exact (hf.subset fun i hi ↦ ⟨hi.1, fun h ↦ hi.2 ((he₁ i hi.1).symm.trans h)⟩).image e
    ∏ᶠ i ∈ s, f i = ∏ᶠ j ∈ t, g j := by
  have hge : (s ∩ mulSupport (g ∘ e)).Finite :=
    hf.subset fun i hi ↦ ⟨hi.1, fun h ↦ hi.2 ((he₁ i hi.1).symm.trans h)⟩
  have hi : (e '' s ∩ mulSupport g).Finite := by
    rw [image_inter_mulSupport_eq]
    exact hge.image e
  exact (finprod_mem_congr rfl he₁ hf).trans <|
    (finprod_mem_image he₀.2.1 hge).symm.trans
      (finprod_mem_congr he₀.image_eq (fun _ _ ↦ rfl) hi)

/-- See `finprod_comp`, `Fintype.prod_bijective` and `Finset.prod_bij`. -/
@[to_additive /-- See `finsum_comp`, `Fintype.sum_bijective` and `Finset.sum_bij`. -/]
theorem finprod_eq_of_bijective {f : α → M} {g : β → M} (e : α → β) (he₀ : Bijective e)
    (he₁ : ∀ x, f x = g (e x)) (hf : HasFiniteMulSupport f := by finite_support) :
    have hg : HasFiniteMulSupport g := by
      apply Set.Finite.of_preimage (f := e) _ he₀.2
      exact hf.subset fun i hi h ↦ hi ((he₁ i).symm.trans h)
    ∏ᶠ i, f i = ∏ᶠ j, g j := by
  intro hg
  rw [← finprod_mem_univ f hf, ← finprod_mem_univ g hg]
  exact finprod_mem_eq_of_bijOn _ he₀.bijOn_univ (fun x _ ↦ he₁ x) (hf.inter_of_right _)

/-- See also `finprod_eq_of_bijective`, `Fintype.prod_bijective` and `Finset.prod_bij`. -/
@[to_additive
/-- See also `finsum_eq_of_bijective`, `Fintype.sum_bijective` and `Finset.sum_bij`. -/]
theorem finprod_comp {g : β → M} (e : α → β) (he₀ : Function.Bijective e)
    (hg : HasFiniteMulSupport g := by finite_support) :
    have hf : HasFiniteMulSupport (g ∘ e) := hg.preimage he₀.1.injOn
    (∏ᶠ i, g (e i)) = ∏ᶠ j, g j :=
  finprod_eq_of_bijective e he₀ (fun _ ↦ rfl) (hg.preimage he₀.1.injOn)

@[to_additive]
theorem finprod_comp_equiv (e : α ≃ β) {f : β → M}
    (hf : HasFiniteMulSupport f := by finite_support) :
    have hg : HasFiniteMulSupport (f ∘ e) := hf.preimage e.injective.injOn
    (∏ᶠ i, f (e i)) = ∏ᶠ i', f i' :=
  finprod_comp e e.bijective hf

@[to_additive]
theorem finprod_set_coe_eq_finprod_mem (s : Set α)
    (hf : (s ∩ mulSupport f).Finite := by finite_support) :
    have hs : HasFiniteMulSupport (fun j : s ↦ f j) :=
      Set.Finite.of_injOn (f := Subtype.val) (t := _ ∩ mulSupport f)
        (fun i hi ↦ ⟨i.property, hi⟩)
        Subtype.coe_injective.injOn hf
    ∏ᶠ j : s, f j = ∏ᶠ i ∈ s, f i := by
  intro hs
  exact (finprod_mem_range Subtype.coe_injective hs).symm.trans
    (finprod_mem_congr Subtype.range_coe (fun _ _ ↦ rfl) (by rwa [Subtype.range_coe]))

@[to_additive]
theorem finprod_subtype_eq_finprod_cond (p : α → Prop)
    (hf : ({i | p i} ∩ mulSupport f).Finite := by finite_support) :
    have hs : HasFiniteMulSupport (fun j : Subtype p ↦ f j) :=
      Set.Finite.of_injOn (f := Subtype.val) (t := _ ∩ mulSupport f)
        (fun i hi ↦ ⟨i.property, hi⟩)
        Subtype.coe_injective.injOn hf
    ∏ᶠ j : Subtype p, f j = ∏ᶠ (i) (_ : p i), f i :=
  finprod_set_coe_eq_finprod_mem { i | p i } hf

@[to_additive]
theorem finprod_mem_inter_mul_sdiff' (t : Set α) (h : (s ∩ mulSupport f).Finite) :
    have hi : (s ∩ t ∩ mulSupport f).Finite := h.subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
    have hd : (s \ t ∩ mulSupport f).Finite := h.subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
    ((∏ᶠ i ∈ s ∩ t, f i) * ∏ᶠ i ∈ s \ t, f i) = ∏ᶠ i ∈ s, f i := by
  intro hi hd
  have hdj : Disjoint (s ∩ t) (s \ t) := Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.2
  exact (finprod_mem_union' hdj hi hd).symm.trans
    (finprod_mem_congr (inter_union_sdiff s t) (fun _ _ ↦ rfl) (by rwa [inter_union_sdiff]))

@[to_additive]
theorem finprod_mem_inter_mul_sdiff (t : Set α) (h : s.Finite) :
    have hi := h.inter_of_left t
    have hd : (s \ t).Finite := h.sdiff
    ((∏ᶠ i ∈ s ∩ t, f i) * ∏ᶠ i ∈ s \ t, f i) = ∏ᶠ i ∈ s, f i :=
  finprod_mem_inter_mul_sdiff' _ <| h.inter_of_left _

/-- A more general version of `finprod_mem_mul_sdiff` that requires `t ∩ mulSupport f` rather than
`t` to be finite. -/
@[to_additive
      /-- A more general version of `finsum_mem_add_sdiff` that requires `t ∩ support f` rather
      than `t` to be finite. -/]
theorem finprod_mem_mul_sdiff' (hst : s ⊆ t) (ht : (t ∩ mulSupport f).Finite) :
    have hs : (s ∩ mulSupport f).Finite := ht.subset (inter_subset_inter_left _ hst)
    have hd : (t \ s ∩ mulSupport f).Finite := ht.subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
    ((∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ t \ s, f i) = ∏ᶠ i ∈ t, f i := by
  have hi : (t ∩ s ∩ mulSupport f).Finite := ht.subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  rw [← finprod_mem_inter_mul_sdiff' s ht,
    finprod_mem_congr (inter_eq_self_of_subset_right hst) (fun _ _ ↦ rfl) hi]

/-- Given a finite set `t` and a subset `s` of `t`, the product of `f i` over `i ∈ s`
times the product of `f i` over `t \ s` equals the product of `f i` over `i ∈ t`. -/
@[to_additive
      /-- Given a finite set `t` and a subset `s` of `t`, the sum of `f i` over `i ∈ s` plus
      the sum of `f i` over `t \ s` equals the sum of `f i` over `i ∈ t`. -/]
theorem finprod_mem_mul_sdiff (hst : s ⊆ t) (ht : t.Finite) :
    have hs := ht.subset hst
    have hd : (t \ s).Finite := ht.sdiff
    ((∏ᶠ i ∈ s, f i) * ∏ᶠ i ∈ t \ s, f i) = ∏ᶠ i ∈ t, f i :=
  finprod_mem_mul_sdiff' hst (ht.inter_of_left _)
