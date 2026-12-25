/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mitchell Lee
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.FiniteSupport.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Order.Filter.AtTopBot.BigOperators

import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Lemmas on infinite sums and products in topological monoids

This file contains many simple lemmas on `tsum`, `HasSum` etc, which are placed here in order to
keep the basic file of definitions as short as possible.

Results requiring a group (rather than monoid) structure on the target should go in `Group.lean`.

-/

public section

noncomputable section

open Filter Finset Function Topology SummationFilter

variable {α β γ : Type*}

section HasProd

variable [CommMonoid α] [TopologicalSpace α]
variable {f g : β → α} {a b : α} {L : SummationFilter β}

/-- Constant one function has product `1` -/
@[to_additive (attr := simp) /-- Constant zero function has sum `0` -/]
theorem hasProd_one : HasProd (fun _ ↦ 1 : β → α) 1 L := by simp [HasProd, tendsto_const_nhds]

@[to_additive (attr := simp)]
theorem hasProd_empty [IsEmpty β] : HasProd f 1 L := by
  convert! hasProd_one

@[to_additive (attr := nontriviality)]
theorem HasProd.of_subsingleton_cod [Subsingleton α] : HasProd f 1 L := by
  convert! hasProd_one

@[to_additive (attr := simp)]
theorem multipliable_one : Multipliable (fun _ ↦ 1 : β → α) L :=
  hasProd_one.multipliable

@[to_additive (attr := simp)]
theorem multipliable_empty [IsEmpty β] : Multipliable f L :=
  hasProd_empty.multipliable

@[to_additive (attr := nontriviality)]
theorem Multipliable.of_subsingleton_cod [Subsingleton α] : Multipliable f L :=
  HasProd.of_subsingleton_cod.multipliable

/-- See `multipliable_congr_cofinite` for a version allowing the functions to
disagree on a finite set. -/
@[to_additive /-- See `summable_congr_cofinite` for a version allowing the functions to
disagree on a finite set. -/]
theorem multipliable_congr (hfg : ∀ b, f b = g b) : Multipliable f L ↔ Multipliable g L :=
  iff_of_eq (congr_arg (Multipliable · L) <| funext hfg)

/-- See `Multipliable.congr_cofinite` for a version allowing the functions to
disagree on a finite set. -/
@[to_additive /-- See `Summable.congr_cofinite` for a version allowing the functions to
disagree on a finite set. -/]
theorem Multipliable.congr (hf : Multipliable f L) (hfg : ∀ b, f b = g b) : Multipliable g L :=
  (multipliable_congr hfg).mp hf

@[to_additive]
lemma HasProd.congr_fun (hf : HasProd f a L) (h : ∀ x : β, g x = f x) : HasProd g a L :=
  (funext h : g = f) ▸ hf

@[to_additive]
theorem HasProd.hasProd_of_prod_eq {g : γ → α}
    (h_eq : ∀ u : Finset γ, ∃ v : Finset β, ∀ v', v ⊆ v' →
      ∃ u', u ⊆ u' ∧ ∏ x ∈ u', g x = ∏ b ∈ v', f b)
    (hf : HasProd g a) : HasProd f a :=
  le_trans (map_atTop_finsetProd_le_of_prod_eq h_eq) hf

@[to_additive]
theorem hasProd_iff_hasProd {g : γ → α}
    (h₁ : ∀ u : Finset γ, ∃ v : Finset β, ∀ v', v ⊆ v' →
      ∃ u', u ⊆ u' ∧ ∏ x ∈ u', g x = ∏ b ∈ v', f b)
    (h₂ : ∀ v : Finset β, ∃ u : Finset γ, ∀ u', u ⊆ u' →
      ∃ v', v ⊆ v' ∧ ∏ b ∈ v', f b = ∏ x ∈ u', g x) :
    HasProd f a ↔ HasProd g a :=
  ⟨HasProd.hasProd_of_prod_eq h₂, HasProd.hasProd_of_prod_eq h₁⟩

@[to_additive]
theorem Function.Injective.multipliable_iff {g : γ → β} (hg : Injective g)
    (hf : ∀ x ∉ Set.range g, f x = 1) : Multipliable (f ∘ g) ↔ Multipliable f :=
  exists_congr fun _ ↦ hg.hasProd_iff hf

@[to_additive (attr := simp)] theorem hasProd_extend_one {g : β → γ} (hg : Injective g) :
    HasProd (extend g f 1) a ↔ HasProd f a := by
  rw [← hg.hasProd_iff, extend_comp hg]
  exact extend_apply' _ _

@[to_additive (attr := simp)] theorem multipliable_extend_one {g : β → γ} (hg : Injective g) :
    Multipliable (extend g f 1) ↔ Multipliable f :=
  exists_congr fun _ ↦ hasProd_extend_one hg

@[to_additive]
theorem hasProd_subtype_iff_mulIndicator {s : Set β} :
    HasProd (f ∘ (↑) : s → α) a ↔ HasProd (s.mulIndicator f) a := by
  rw [← Set.mulIndicator_range_comp, Subtype.range_coe,
    hasProd_subtype_iff_of_mulSupport_subset Set.mulSupport_mulIndicator_subset]

@[to_additive]
theorem multipliable_subtype_iff_mulIndicator {s : Set β} :
    Multipliable (f ∘ (↑) : s → α) ↔ Multipliable (s.mulIndicator f) :=
  exists_congr fun _ ↦ hasProd_subtype_iff_mulIndicator

@[to_additive (attr := simp)]
theorem hasProd_subtype_mulSupport : HasProd (f ∘ (↑) : mulSupport f → α) a ↔ HasProd f a :=
  hasProd_subtype_iff_of_mulSupport_subset <| Set.Subset.refl _

@[to_additive]
protected theorem Finset.multipliable (s : Finset β) (f : β → α) :
    Multipliable (f ∘ (↑) : (↑s : Set β) → α) :=
  (s.hasProd f).multipliable

/-- Every finite product is a limit along a filter eventually containing each index.
The limit need not be unique. -/
@[to_additive /-- Every finite sum is a limit along a filter eventually containing each index.
The limit need not be unique. -/]
theorem HasFinProd.hasProd [L.LeAtTop] (h : HasFinProd f a) : HasProd f a L := by
  obtain ⟨s, hs, rfl⟩ := h
  exact hasProd_prod_of_ne_finset_one (mulSupport_subset_iff'.mp hs)

@[to_additive]
protected theorem Set.Finite.multipliable {s : Set β} (hs : s.Finite) (f : β → α) :
    Multipliable (f ∘ (↑) : s → α) := by
  have := hs.toFinset.multipliable f
  rwa [hs.coe_toFinset] at this

set_option backward.isDefEq.respectTransparency false in
@[to_additive]
theorem multipliable_of_hasFiniteMulSupport [L.HasSupport] (h : HasFiniteMulSupport f) :
    Multipliable f L := by
  apply multipliable_of_ne_finset_one (s := h.toFinset); simp

@[deprecated (since := "2026-03-03")] alias
  multipliable_of_finite_mulSupport := multipliable_of_hasFiniteMulSupport

@[deprecated (since := "2026-03-03")] alias
  summable_of_finite_support := summable_of_hasFiniteSupport

@[to_additive]
lemma Multipliable.of_finite [Finite β] [L.HasSupport] {f : β → α} : Multipliable f L :=
  multipliable_of_hasFiniteMulSupport <| Set.finite_univ.subset (Set.subset_univ _)

@[to_additive]
theorem hasProd_single {f : β → α} (b : β) (hf : ∀ (b') (_ : b' ≠ b), f b' = 1)
    (L := unconditional β) [L.LeAtTop] : HasProd f (f b) L :=
  suffices HasProd f (∏ b' ∈ {b}, f b') L by simpa using this
  hasProd_prod_of_ne_finset_one <| by simpa [hf]

@[to_additive (attr := simp)]
lemma hasProd_unique [Unique β] (f : β → α) (L := unconditional β) [L.LeAtTop] :
    HasProd f (f default) L :=
  hasProd_single default (fun _ hb ↦ False.elim <| hb <| Unique.uniq ..) L

@[to_additive (attr := simp)]
lemma hasProd_singleton (m : β) (f : β → α) : HasProd (({m} : Set β).domRestrict f) (f m) :=
  hasProd_unique (Set.domRestrict {m} f)

@[to_additive]
theorem hasProd_ite_eq (b : β) [DecidablePred (· = b)] (a : α) (L := unconditional β) [L.LeAtTop] :
    HasProd (fun b' ↦ if b' = b then a else 1) a L :=
  suffices HasProd (fun b' ↦ if b' = b then a else 1) (if b = b then a else 1) L by simpa
  hasProd_single b (hf := fun b' hb' ↦ ite_eq_right hb') (L := L)

@[to_additive]
theorem hasProd_ite_eq' (b : β) [DecidablePred (b = ·)] (a : α) (L := unconditional β) [L.LeAtTop] :
    HasProd (fun b' ↦ if b = b' then a else 1) a L :=
  suffices HasProd (fun b' ↦ if b = b' then a else 1) (if b = b then a else 1) L by simpa
  hasProd_single b (hf := fun b' hb' ↦ ite_eq_right hb'.symm) (L := L)

@[to_additive]
theorem Equiv.hasProd_iff (e : γ ≃ β) : HasProd (f ∘ e) a ↔ HasProd f a :=
  e.injective.hasProd_iff <| by simp

@[to_additive]
theorem Function.Injective.hasProd_range_iff {g : γ → β} (hg : Injective g) :
    HasProd (fun x : Set.range g ↦ f x) a ↔ HasProd (f ∘ g) a :=
  (Equiv.ofInjective g hg).hasProd_iff.symm

@[to_additive]
theorem Equiv.multipliable_iff (e : γ ≃ β) : Multipliable (f ∘ e) ↔ Multipliable f :=
  exists_congr fun _ ↦ e.hasProd_iff

@[to_additive]
theorem Equiv.hasProd_iff_of_mulSupport {g : γ → α} (e : mulSupport f ≃ mulSupport g)
    (he : ∀ x : mulSupport f, g (e x) = f x) : HasProd f a ↔ HasProd g a := by
  have : (g ∘ (↑)) ∘ e = f ∘ (↑) := funext he
  rw [← hasProd_subtype_mulSupport, ← this, e.hasProd_iff, hasProd_subtype_mulSupport]

@[to_additive]
theorem hasProd_iff_hasProd_of_ne_one_bij {g : γ → α} (i : mulSupport g → β)
    (hi : Injective i) (hf : mulSupport f ⊆ Set.range i)
    (hfg : ∀ x, f (i x) = g x) : HasProd f a ↔ HasProd g a :=
  Iff.symm <|
    Equiv.hasProd_iff_of_mulSupport
      (Equiv.ofBijective (fun x ↦ ⟨i x, fun hx ↦ x.coe_prop <| hfg x ▸ hx⟩)
        ⟨fun _ _ h ↦ hi <| Subtype.ext_iff.1 h, fun y ↦
          (hf y.coe_prop).imp fun _ hx ↦ Subtype.ext hx⟩)
      hfg

@[to_additive]
theorem Equiv.multipliable_iff_of_mulSupport {g : γ → α} (e : mulSupport f ≃ mulSupport g)
    (he : ∀ x : mulSupport f, g (e x) = f x) : Multipliable f ↔ Multipliable g :=
  exists_congr fun _ ↦ e.hasProd_iff_of_mulSupport he

@[to_additive]
protected theorem HasProd.map [CommMonoid γ] [TopologicalSpace γ] (hf : HasProd f a L) {G}
    [FunLike G α γ] [MonoidHomClass G α γ] (g : G) (hg : Continuous g) :
    HasProd (g ∘ f) (g a) L := by
  have : (g ∘ fun s : Finset β ↦ ∏ b ∈ s, f b) = fun s : Finset β ↦ ∏ b ∈ s, (g ∘ f) b :=
    funext <| map_prod g _
  unfold HasProd
  rw [← this]
  exact (hg.tendsto a).comp hf

@[to_additive]
protected theorem Topology.IsInducing.hasProd_iff [CommMonoid γ] [TopologicalSpace γ] {G}
    [FunLike G α γ] [MonoidHomClass G α γ] {g : G} (hg : IsInducing g) (f : β → α) (a : α) :
    HasProd (g ∘ f) (g a) L ↔ HasProd f a L := by
  simp_rw [HasProd, comp_apply, ← _root_.map_prod]
  exact hg.tendsto_nhds_iff.symm

@[to_additive]
protected theorem Multipliable.map [CommMonoid γ] [TopologicalSpace γ]
    (hf : Multipliable f L) {G} [FunLike G α γ] [MonoidHomClass G α γ] (g : G) (hg : Continuous g) :
    Multipliable (g ∘ f) L :=
  hf.elim fun _ ha ↦ (ha.map g hg).multipliable

@[to_additive]
protected theorem Multipliable.map_iff_of_leftInverse [CommMonoid γ]
    [TopologicalSpace γ] {G G'}
    [FunLike G α γ] [MonoidHomClass G α γ] [FunLike G' γ α] [MonoidHomClass G' γ α]
    (g : G) (g' : G') (hg : Continuous g) (hg' : Continuous g') (hinv : Function.LeftInverse g' g) :
    Multipliable (g ∘ f) L ↔ Multipliable f L :=
  ⟨fun h ↦ by
    have := h.map _ hg'
    rwa [← Function.comp_assoc, hinv.id] at this, fun h ↦ h.map _ hg⟩

@[to_additive]
theorem HasUniqueProd.map_tprod [CommMonoid γ] [TopologicalSpace γ] (hf : HasUniqueProd f L)
    {G} [FunLike G α γ] [MonoidHomClass G α γ] (g : G) (hg : Continuous g)
    (hgf : HasUniqueProd (g ∘ f) L) :
    g (tprod f L hf) = tprod (g ∘ f) L hgf :=
  (hgf.tprod_eq (hf.hasProd.map g hg)).symm

/-- An equivalence continuous in both directions preserves uniqueness even when the
ambient topology is not separated or the summation filter is trivial. -/
@[to_additive /-- An equivalence continuous in both directions preserves uniqueness even
when the ambient topology is not separated or the summation filter is trivial. -/]
theorem HasUniqueProd.map_equiv [CommMonoid γ] [TopologicalSpace γ] (hf : HasUniqueProd f L)
    (e : α ≃* γ) (he : Continuous e) (he' : Continuous e.symm) :
    HasUniqueProd (fun i ↦ e (f i)) L := by
  refine ⟨_, hf.hasProd.map e he, fun b hb ↦ ?_⟩
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact (hf.tprod_eq (by simpa [Function.comp_def] using hb.map e.symm he')).symm

@[to_additive]
theorem Multipliable.map_tprod [T2Space α] [L.NeBot] [CommMonoid γ] [TopologicalSpace γ]
    [T2Space γ] (hf : Multipliable f L) {G} [FunLike G α γ] [MonoidHomClass G α γ] (g : G)
    (hg : Continuous g) :
    g (∏'[L] i, f i) = tprod (fun i ↦ g (f i)) L (hf.map g hg).hasUniqueProd :=
  (hf.hasProd.map g hg).tprod_eq.symm

@[to_additive]
lemma Topology.IsInducing.multipliable_iff_exists_hasProd_comp_mem_range [CommMonoid γ]
    [TopologicalSpace γ] {G} [FunLike G α γ] [MonoidHomClass G α γ] {g : G}
    (hg : IsInducing g) (f : β → α) :
    Multipliable f L ↔ ∃ b, HasProd (g ∘ f) b L ∧ b ∈ Set.range g := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨g a, ha.map g hg.continuous, a, rfl⟩
  · rintro ⟨_, hb, a, rfl⟩
    exact ⟨a, (hg.hasProd_iff f a).mp hb⟩

@[to_additive]
lemma Topology.IsClosedEmbedding.hasUniqueProd_comp {G : Type*} [CommMonoid γ]
    [TopologicalSpace γ] {g : G} [FunLike G α γ] [MonoidHomClass G α γ] [L.NeBot]
    (hge : IsClosedEmbedding g) (hf : HasUniqueProd f L) :
    HasUniqueProd (g ∘ f) L := by
  refine ⟨_, hf.hasProd.map g hge.continuous, fun b hb ↦ ?_⟩
  obtain ⟨a, rfl⟩ : b ∈ Set.range g :=
    hge.isClosed_range.mem_of_tendsto hb (.of_forall <| by simp [← _root_.map_prod])
  exact congrArg g (hf.tprod_eq ((hge.isInducing.hasProd_iff f a).mp hb)).symm

@[to_additive]
lemma Topology.IsClosedEmbedding.map_tprod {G : Type*} (f : β → α) [CommMonoid γ]
    [TopologicalSpace γ] {g : G} [FunLike G α γ] [MonoidHomClass G α γ] [L.NeBot]
    (hge : IsClosedEmbedding g) {hf : HasUniqueProd f L} :
    g (tprod f L hf) = tprod (fun i ↦ g (f i)) L (hge.hasUniqueProd_comp hf) :=
  hf.map_tprod g hge.continuous (hge.hasUniqueProd_comp hf)

@[to_additive]
lemma Function.LeftInverse.map_tprod {G : Type*} (f : β → α) [CommMonoid γ] [TopologicalSpace γ]
    [T2Space γ] [L.NeBot] {g : G} [FunLike G α γ] [MonoidHomClass G α γ] (hg : Continuous g)
    {g' : γ → α} (hg' : Continuous g') (hgg' : LeftInverse g' g) {hf : HasUniqueProd f L} :
    g (tprod f L hf) =
      tprod (fun i ↦ g (f i)) L (hf.hasProd.map g hg).hasUniqueProd :=
  (hgg'.isClosedEmbedding hg' hg).map_tprod _

/-- "A special case of `Multipliable.map_iff_of_leftInverse` for convenience" -/
@[to_additive /-- A special case of `Summable.map_iff_of_leftInverse` for convenience -/]
protected theorem Multipliable.map_iff_of_equiv [CommMonoid γ] [TopologicalSpace γ] {G}
    [EquivLike G α γ] [MulEquivClass G α γ] (g : G) (hg : Continuous g)
    (hg' : Continuous (EquivLike.inv g : γ → α)) :
    Multipliable (g ∘ f) L ↔ Multipliable f L :=
  Multipliable.map_iff_of_leftInverse g (g : α ≃* γ).symm hg hg' (EquivLike.left_inv g)

@[to_additive]
theorem Function.Surjective.multipliable_iff_of_hasProd_iff {α' : Type*} [CommMonoid α']
    [TopologicalSpace α'] {e : α' → α} (hes : Function.Surjective e) {f : β → α} {g : γ → α'}
    (he : ∀ {a}, HasProd f (e a) ↔ HasProd g a) : Multipliable f ↔ Multipliable g :=
  hes.exists.trans <| exists_congr <| @he

variable [ContinuousMul α]

@[to_additive]
theorem HasProd.mul (hf : HasProd f a L) (hg : HasProd g b L) :
    HasProd (fun b ↦ f b * g b) (a * b) L := by
  dsimp only [HasProd] at hf hg ⊢
  simp_rw [prod_mul_distrib]
  exact hf.mul hg

@[to_additive]
theorem Multipliable.mul (hf : Multipliable f L) (hg : Multipliable g L) :
    Multipliable (fun b ↦ f b * g b) L :=
  hf.elim fun _ ha ↦ hg.elim fun _ hb ↦ (ha.mul hb).multipliable

@[to_additive]
lemma HasProd.pow (hf : HasProd f a L) (n : ℕ) : HasProd (f · ^ n) (a ^ n) L := by
  induction n with
  | zero => simp
  | succ n hn => simpa [pow_succ] using hn.mul hf

@[to_additive]
lemma Multipliable.pow (hf : Multipliable f L) (n : ℕ) : Multipliable (f · ^ n) L :=
  hf.elim fun _ ha ↦ (ha.pow n).multipliable

@[to_additive]
theorem hasProd_prod {f : γ → β → α} {a : γ → α} {s : Finset γ} :
    (∀ i ∈ s, HasProd (f i) (a i) L) → HasProd (fun b ↦ ∏ i ∈ s, f i b) (∏ i ∈ s, a i) L := by
  classical
  exact Finset.induction_on s (by simp) <| by
    simp +contextual only [mem_insert, forall_eq_or_imp, not_false_iff,
      prod_insert, and_imp]
    exact fun x s _ IH hx h ↦ hx.mul (IH h)

@[to_additive]
theorem multipliable_prod {f : γ → β → α} {s : Finset γ}
    (hf : ∀ i ∈ s, Multipliable (f i) L) : Multipliable (fun b ↦ ∏ i ∈ s, f i b) L :=
  (hasProd_prod (γ := ↥s) (s := s.attach) (f := fun i ↦ f i.val)
    (a := fun i ↦ (hf i i.property).choose) (fun i _ ↦ (hf i i.property).choose_spec)).multipliable
    |>.congr fun b ↦ prod_attach s (fun i ↦ f i b)

@[to_additive]
theorem HasProd.mul_disjoint {s t : Set β} (hs : Disjoint s t) (ha : HasProd (f ∘ (↑) : s → α) a)
    (hb : HasProd (f ∘ (↑) : t → α) b) : HasProd (f ∘ (↑) : (s ∪ t : Set β) → α) (a * b) := by
  rw [hasProd_subtype_iff_mulIndicator] at *
  rw [Set.mulIndicator_union_of_disjoint hs]
  exact ha.mul hb

@[to_additive]
theorem hasProd_prod_disjoint {ι} (s : Finset ι) {t : ι → Set β} {a : ι → α}
    (hs : (s : Set ι).Pairwise (Disjoint on t)) (hf : ∀ i ∈ s, HasProd (f ∘ (↑) : t i → α) (a i)) :
    HasProd (f ∘ (↑) : (⋃ i ∈ s, t i) → α) (∏ i ∈ s, a i) := by
  simp_rw [hasProd_subtype_iff_mulIndicator] at *
  rw [Finset.mulIndicator_biUnion _ _ hs]
  exact hasProd_prod hf

@[to_additive]
theorem HasProd.mul_isCompl {s t : Set β} (hs : IsCompl s t) (ha : HasProd (f ∘ (↑) : s → α) a)
    (hb : HasProd (f ∘ (↑) : t → α) b) : HasProd f (a * b) := by
  simpa [← hs.compl_eq] using
    (hasProd_subtype_iff_mulIndicator.1 ha).mul (hasProd_subtype_iff_mulIndicator.1 hb)

@[to_additive]
theorem HasProd.mul_compl {s : Set β} (ha : HasProd (f ∘ (↑) : s → α) a)
    (hb : HasProd (f ∘ (↑) : (sᶜ : Set β) → α) b) : HasProd f (a * b) :=
  ha.mul_isCompl isCompl_compl hb

@[to_additive]
theorem Multipliable.mul_compl {s : Set β} (hs : Multipliable (f ∘ (↑) : s → α))
    (hsc : Multipliable (f ∘ (↑) : (sᶜ : Set β) → α)) : Multipliable f :=
  hs.elim fun _ ha ↦ hsc.elim fun _ hb ↦ (ha.mul_compl hb).multipliable

@[to_additive]
theorem HasProd.compl_mul {s : Set β} (ha : HasProd (f ∘ (↑) : (sᶜ : Set β) → α) a)
    (hb : HasProd (f ∘ (↑) : s → α) b) : HasProd f (a * b) :=
  ha.mul_isCompl isCompl_compl.symm hb

@[to_additive]
theorem Multipliable.compl_add {s : Set β} (hs : Multipliable (f ∘ (↑) : (sᶜ : Set β) → α))
    (hsc : Multipliable (f ∘ (↑) : s → α)) : Multipliable f :=
  hs.elim fun _ ha ↦ hsc.elim fun _ hb ↦ (ha.compl_mul hb).multipliable

/-- Version of `HasProd.update` for `CommMonoid` rather than `CommGroup`.
Rather than showing that `f.update` has a specific product in terms of `HasProd`,
it gives a relationship between the products of `f` and `f.update` given that both exist. -/
@[to_additive /-- Version of `HasSum.update` for `AddCommMonoid` rather than `AddCommGroup`.
Rather than showing that `f.update` has a specific sum in terms of `HasSum`,
it gives a relationship between the sums of `f` and `f.update` given that both exist. -/]
theorem HasProd.update' [L.LeAtTop] [L.NeBot] {α : Type*} [TopologicalSpace α] [CommMonoid α]
    [T2Space α] [ContinuousMul α] [DecidableEq β] {f : β → α} {a a' : α} (hf : HasProd f a L)
    (b : β) (x : α) (hf' : HasProd (update f b x) a' L) :
    a * x = a' * f b := by
  have : ∀ b', f b' * ite (b' = b) x 1 = update f b x b' * ite (b' = b) (f b) 1 := by
    intro b'
    split_ifs with hb'
    · simpa only [Function.update_apply, hb', eq_self_iff_true] using! mul_comm (f b) x
    · simp only [Function.update_apply, hb', ite_false]
  have h := hf.mul (hasProd_ite_eq b x L)
  simp_rw [this] at h
  exact HasProd.unique h (hf'.mul (hasProd_ite_eq b (f b) L))

/-- Version of `hasProd_ite_div_hasProd` for `CommMonoid` rather than `CommGroup`.
Rather than showing that the `ite` expression has a specific product in terms of `HasProd`, it gives
a relationship between the products of `f` and `ite (n = b) 0 (f n)` given that both exist. -/
@[to_additive /-- Version of `hasSum_ite_sub_hasSum` for `AddCommMonoid` rather than `AddCommGroup`.
Rather than showing that the `ite` expression has a specific sum in terms of `HasSum`,
it gives a relationship between the sums of `f` and `ite (n = b) 0 (f n)` given that both exist. -/]
theorem eq_mul_of_hasProd_ite [L.LeAtTop] [L.NeBot] {α : Type*} [TopologicalSpace α] [CommMonoid α]
    [T2Space α] [ContinuousMul α] [DecidableEq β] {f : β → α} {a : α} (hf : HasProd f a L) (b : β)
    (a' : α) (hf' : HasProd (fun n ↦ ite (n = b) 1 (f n)) a' L) : a = a' * f b := by
  refine (mul_one a).symm.trans (hf.update' b 1 ?_)
  convert! hf'
  apply update_apply

end HasProd

section tprod

variable [CommMonoid α] [TopologicalSpace α] {f g : β → α} {L : SummationFilter β}

@[to_additive]
theorem tprod_congr_set_coe (f : β → α) {s t : Set β} (h : s = t)
    {hf : HasUniqueProd (fun x : s ↦ f x)} :
    tprod (fun x : s ↦ f x) _ hf = tprod (fun x : t ↦ f x) _ (h ▸ hf) := by
  subst t
  rfl

@[to_additive]
theorem tprod_congr_subtype (f : β → α) {P Q : β → Prop} (h : ∀ x, P x ↔ Q x)
    {hf : HasUniqueProd (fun x : {x // P x} ↦ f x)} :
    tprod (fun x : {x // P x} ↦ f x) _ hf =
      tprod (fun x : {x // Q x} ↦ f x) (unconditional _)
        (by rwa [← funext fun x ↦ propext (h x)]) :=
  tprod_congr_set_coe f (Set.ext h)

@[to_additive]
theorem tprod_eq_finprod [L.LeAtTop] (hf : HasFiniteMulSupport f) {hu : HasUniqueProd f L} :
    tprod f L hu = ∏ᶠ b, f b :=
  hu.tprod_eq ((hasFinProd_iff hf).mpr rfl).hasProd

@[to_additive]
theorem tprod_eq_prod' [L.LeAtTop] {s : Finset β} (hf : mulSupport f ⊆ s)
    {hu : HasUniqueProd f L} : tprod f L hu = ∏ b ∈ s, f b :=
  hu.tprod_eq (hasProd_prod_of_ne_finset_one (mulSupport_subset_iff'.1 hf))

@[to_additive]
theorem tprod_eq_prod [L.LeAtTop] {s : Finset β} (hf : ∀ b ∉ s, f b = 1)
    {hu : HasUniqueProd f L} : tprod f L hu = ∏ b ∈ s, f b :=
  hu.tprod_eq (hasProd_prod_of_ne_finset_one hf)

@[to_additive (attr := simp)]
theorem tprod_one {hu : HasUniqueProd (fun _ : β ↦ (1 : α)) L} :
    tprod (fun _ : β ↦ (1 : α)) L hu = 1 :=
  hu.tprod_eq hasProd_one

@[to_additive (attr := simp)]
theorem tprod_empty [IsEmpty β] {hu : HasUniqueProd f L} : tprod f L hu = 1 :=
  hu.tprod_eq hasProd_empty

@[to_additive]
theorem tprod_congr {f g : β → α} {hf : HasUniqueProd f L} {hg : HasUniqueProd g L}
    (hfg : ∀ b, f b = g b) : tprod f L hf = tprod g L hg :=
  hf.tprod_eq (hg.hasProd.congr_fun hfg)

@[to_additive]
theorem tprod_congr₂ {f g : β → γ → α} {M : SummationFilter γ}
    {hf : ∀ b, HasUniqueProd (f b) M} {hg : ∀ b, HasUniqueProd (g b) M}
    {hf' : HasUniqueProd (fun b ↦ tprod (f b) M (hf b)) L}
    {hg' : HasUniqueProd (fun b ↦ tprod (g b) M (hg b)) L}
    (hfg : ∀ b c, f b c = g b c) :
    tprod (fun b ↦ tprod (f b) M (hf b)) L hf' = tprod (fun b ↦ tprod (g b) M (hg b)) L hg' :=
  tprod_congr fun b ↦ tprod_congr fun c ↦ hfg b c

@[to_additive (attr := simp)]
theorem tprod_fintype [L.LeAtTop] [Fintype β] (f : β → α) {hf : HasUniqueProd f L} :
    tprod f L hf = ∏ b, f b :=
  hf.tprod_eq (hasProd_fintype f L)

@[to_additive]
theorem prod_eq_tprod_mulIndicator (f : β → α) (s : Finset β) (K := unconditional β) [K.LeAtTop]
    {hf : HasUniqueProd (fun x ↦ (s : Set β).mulIndicator f x) K} :
    ∏ x ∈ s, f x = tprod (fun x ↦ (s : Set β).mulIndicator f x) K hf :=
  (hf.tprod_eq (((hasProd_subtype_iff_mulIndicator (s := (s : Set β)) (f := f)).mp
    (s.hasProd f)).mono_left K.le_atTop)).symm

@[to_additive]
theorem tprod_bool (f : Bool → α) {hf : HasUniqueProd f} :
    tprod f _ hf = f false * f true := by
  rw [tprod_fintype, Fintype.prod_bool, mul_comm]

@[to_additive]
theorem tprod_eq_mulSingle [L.LeAtTop] {f : β → α} (b : β) {hu : HasUniqueProd f L}
    (hf : ∀ b' ≠ b, f b' = 1) : tprod f L hu = f b :=
  hu.tprod_eq (hasProd_single b hf L)

@[to_additive]
theorem tprod_tprod_eq_mulSingle (f : β → γ → α) (b : β) (c : γ)
    {hf : ∀ b', HasUniqueProd (f b')} {hu : HasUniqueProd (fun b' ↦ tprod (f b') _ (hf b'))}
    (hfb : ∀ b' ≠ b, f b' c = 1) (hfc : ∀ b', ∀ c' ≠ c, f b' c' = 1) :
    tprod (fun b' ↦ tprod (f b') _ (hf b')) _ hu = f b c :=
  hu.tprod_eq ((hasProd_single b hfb).congr_fun fun b' ↦ tprod_eq_mulSingle c (hfc b'))

@[to_additive (attr := simp)]
theorem tprod_ite_eq (b : β) [DecidablePred (· = b)] (a : β → α)
    (L := unconditional β) [L.LeAtTop]
    {hu : HasUniqueProd (fun b' ↦ if b' = b then a b' else 1) L} :
    tprod (fun b' ↦ if b' = b then a b' else 1) L hu = a b :=
  hu.tprod_eq ((hasProd_ite_eq b (a b) L).congr_fun fun b' ↦ by split <;> simp_all)

@[to_additive (attr := simp)]
theorem tprod_ite_eq' (b : β) [DecidablePred (b = ·)] (a : β → α)
    (L := unconditional β) [L.LeAtTop]
    {hu : HasUniqueProd (fun b' ↦ if b = b' then a b' else 1) L} :
    tprod (fun b' ↦ if b = b' then a b' else 1) L hu = a b :=
  hu.tprod_eq ((hasProd_ite_eq' b (a b) L).congr_fun fun b' ↦ by split <;> simp_all)

@[to_additive]
theorem Finset.tprod_subtype (s : Finset β) (f : β → α)
    {hf : HasUniqueProd (fun x : { x // x ∈ s } ↦ f x)} :
    tprod (fun x : { x // x ∈ s } ↦ f x) _ hf = ∏ x ∈ s, f x :=
  hf.tprod_eq (s.hasProd f)

@[to_additive]
theorem Finset.tprod_subtype' (s : Finset β) (f : β → α)
    {hf : HasUniqueProd (fun x : (s : Set β) ↦ f x)} :
    tprod (fun x : (s : Set β) ↦ f x) _ hf = ∏ x ∈ s, f x :=
  hf.tprod_eq (s.hasProd f)

@[to_additive]
theorem tprod_singleton (b : β) (f : β → α) {hf : HasUniqueProd (fun x : ({b} : Set β) ↦ f x)} :
    tprod (fun x : ({b} : Set β) ↦ f x) _ hf = f b :=
  hf.tprod_eq (hasProd_singleton b f)

@[to_additive]
theorem tprod_eq_tprod_of_hasProd_iff_hasProd {g : γ → α} {hf : HasUniqueProd f}
    (h : ∀ {a}, HasProd f a ↔ HasProd g a) :
    tprod f _ hf = tprod g _ (hf.congr @h) :=
  hf.tprod_eq (h.mpr (hf.congr @h).hasProd)

@[to_additive]
theorem Function.Injective.tprod_eq {g : γ → β} (hg : Injective g) {f : β → α}
    (hf : mulSupport f ⊆ Set.range g) {hu : HasUniqueProd f} :
    tprod (fun c ↦ f (g c)) _
      (hu.congr fun _ ↦ (hg.hasProd_iff (mulSupport_subset_iff'.1 hf)).symm) = tprod f _ hu :=
  hu.tprod_eq ((hg.hasProd_iff (mulSupport_subset_iff'.1 hf)).mp
    (hu.congr fun _ ↦ (hg.hasProd_iff (mulSupport_subset_iff'.1 hf)).symm).hasProd) |>.symm

@[to_additive]
theorem Equiv.tprod_eq (e : γ ≃ β) (f : β → α) {hf : HasUniqueProd f} :
    tprod (fun c ↦ f (e c)) _ (hf.congr fun _ ↦ e.hasProd_iff.symm) = tprod f _ hf :=
  e.injective.tprod_eq (by simp)

@[to_additive (attr := simp)]
theorem tprod_comp_neg {β : Type*} [InvolutiveNeg β] (f : β → α) {hf : HasUniqueProd f} :
    tprod (fun d ↦ f (-d)) _ (hf.congr fun _ ↦ (Equiv.neg β).hasProd_iff.symm) = tprod f _ hf :=
  (Equiv.neg β).tprod_eq f

@[to_additive]
theorem tprod_mem {ι S : Type*} {s : S} [SetLike S α] [SubmonoidClass S α]
    (h_closed : IsClosed (s : Set α)) {f : ι → α} {hf : HasUniqueProd f} (h : ∀ i, f i ∈ s) :
    tprod f _ hf ∈ s :=
  h_closed.mem_of_tendsto hf.hasProd <| .of_forall fun _ => prod_mem fun i _ => h i

/-! ### `tprod` on subsets - part 1 -/

@[to_additive]
theorem tprod_subtype_eq_of_mulSupport_subset {f : β → α} {s : Set β} (hs : mulSupport f ⊆ s)
    {hf : HasUniqueProd f} :
    tprod (fun x : s ↦ f x) _ (hf.congr fun _ ↦
      (hasProd_subtype_iff_of_mulSupport_subset hs).symm) = tprod f _ hf :=
  Subtype.val_injective.tprod_eq (by simpa)

@[to_additive]
theorem tprod_subtype_mulSupport (f : β → α) {hf : HasUniqueProd f} :
    tprod (fun x : mulSupport f ↦ f x) _ (hf.congr fun _ ↦ hasProd_subtype_mulSupport.symm) =
      tprod f _ hf :=
  tprod_subtype_eq_of_mulSupport_subset Set.Subset.rfl

@[to_additive]
theorem tprod_subtype (s : Set β) (f : β → α) {hf : HasUniqueProd (fun x : s ↦ f x)} :
    tprod (fun x : s ↦ f x) _ hf =
      tprod (s.mulIndicator f) _ (hf.congr fun _ ↦ hasProd_subtype_iff_mulIndicator) :=
  tprod_eq_tprod_of_hasProd_iff_hasProd hasProd_subtype_iff_mulIndicator

@[to_additive (attr := simp)]
theorem tprod_univ (f : β → α) {hf : HasUniqueProd f} :
    tprod (fun x : (Set.univ : Set β) ↦ f x) _ (hf.congr fun _ ↦
      (hasProd_subtype_iff_of_mulSupport_subset (Set.subset_univ _)).symm) = tprod f _ hf :=
  tprod_subtype_eq_of_mulSupport_subset (Set.subset_univ _)

@[to_additive]
theorem tprod_image {g : γ → β} (f : β → α) {s : Set γ} (hg : Set.InjOn g s)
    {hf : HasUniqueProd (fun x : s ↦ f (g x))} :
    tprod (fun x : g '' s ↦ f x) _ (hf.congr fun _ ↦
      (Equiv.Set.imageOfInjOn _ _ hg).hasProd_iff (f := fun x : g '' s ↦ f x)) =
      tprod (fun x : s ↦ f (g x)) _ hf :=
  hf.tprod_eq (((Equiv.Set.imageOfInjOn _ _ hg).hasProd_iff (f := fun x : g '' s ↦ f x)).mpr
    (hf.congr fun _ ↦ (Equiv.Set.imageOfInjOn _ _ hg).hasProd_iff
      (f := fun x : g '' s ↦ f x)).hasProd) |>.symm

@[to_additive]
theorem tprod_range {g : γ → β} (f : β → α) (hg : Injective g) {hf : HasUniqueProd (f ∘ g)} :
    tprod (fun x : Set.range g ↦ f x) _ (hf.congr fun _ ↦ hg.hasProd_range_iff.symm) =
      tprod (fun x ↦ f (g x)) _ hf :=
  (tprod_eq_tprod_of_hasProd_iff_hasProd (hf := hf) hg.hasProd_range_iff.symm).symm

@[to_additive]
lemma hasProd_subtype_sdiff_iff (s t : Set β) {a : α} (hf₀ : ∀ b ∈ t, f b = 1) :
    HasProd (fun x : (s \ t : Set β) ↦ f x) a ↔ HasProd (fun x : s ↦ f x) a :=
  (Set.inclusion_injective (s := s \ t) (t := s) Set.sdiff_subset).hasProd_iff
    (f := fun x : s ↦ f x)
    fun b hb ↦ hf₀ b <| by simpa using hb

/-- If `f b = 1` for all `b ∈ t`, then the product of `f a` with `a ∈ s` is the same as the
product of `f a` with `a ∈ s ∖ t`. -/
@[to_additive /-- If `f b = 0` for all `b ∈ t`, then the sum of `f a` with `a ∈ s` is the same as
the sum of `f a` with `a ∈ s ∖ t`. -/]
lemma tprod_setElem_eq_tprod_setElem_sdiff {f : β → α} (s t : Set β)
    {hf : HasUniqueProd (fun a : s ↦ f a)} (hf₀ : ∀ b ∈ t, f b = 1) :
    tprod (fun a : s ↦ f a) _ hf = tprod (fun a : (s \ t : Set β) ↦ f a) _
      (hf.congr fun _ ↦ (hasProd_subtype_sdiff_iff s t hf₀).symm) :=
  tprod_eq_tprod_of_hasProd_iff_hasProd (hasProd_subtype_sdiff_iff s t hf₀).symm

/-- If `f b = 1`, then the product of `f a` with `a ∈ s` is the same as the product of `f a` for
`a ∈ s ∖ {b}`. -/
@[to_additive /-- If `f b = 0`, then the sum of `f a` with `a ∈ s` is the same as the sum of `f a`
for `a ∈ s ∖ {b}`. -/]
lemma tprod_eq_tprod_sdiff_singleton {f : β → α} (s : Set β) {b : β}
    {hf : HasUniqueProd (fun a : s ↦ f a)} (hf₀ : f b = 1) :
    tprod (fun a : s ↦ f a) _ hf = tprod (fun a : (s \ {b} : Set β) ↦ f a) _
      (hf.congr fun _ ↦ (hasProd_subtype_sdiff_iff s {b} (fun _ ha ↦ ha ▸ hf₀)).symm) :=
  tprod_setElem_eq_tprod_setElem_sdiff s {b} fun _ ha ↦ ha ▸ hf₀

@[to_additive]
theorem tprod_eq_tprod_of_ne_one_bij {g : γ → α} (i : mulSupport g → β) (hi : Injective i)
    (hf : mulSupport f ⊆ Set.range i) {hu : HasUniqueProd f} (hfg : ∀ x, f (i x) = g x) :
    tprod f _ hu = tprod g _ (hu.congr fun _ ↦ hasProd_iff_hasProd_of_ne_one_bij i hi hf hfg) :=
  tprod_eq_tprod_of_hasProd_iff_hasProd (hasProd_iff_hasProd_of_ne_one_bij i hi hf hfg)

@[to_additive]
theorem Equiv.tprod_eq_tprod_of_mulSupport {f : β → α} {g : γ → α}
    (e : mulSupport f ≃ mulSupport g) {hf : HasUniqueProd f} (he : ∀ x, g (e x) = f x) :
    tprod f _ hf = tprod g _ (hf.congr fun _ ↦ e.hasProd_iff_of_mulSupport he) :=
  tprod_eq_tprod_of_hasProd_iff_hasProd (e.hasProd_iff_of_mulSupport he)

@[to_additive]
theorem tprod_dite_right (P : Prop) [Decidable P] (x : β → ¬P → α)
    {hf : HasUniqueProd (fun b ↦ if h : P then 1 else x b h) L} :
    tprod (fun b ↦ if h : P then 1 else x b h) L hf =
      if h : P then 1 else tprod (fun b ↦ x b h) L (by simpa only [dite_eq_right h] using hf) := by
  split
  · exact tprod_one
  · rfl

@[to_additive]
theorem tprod_dite_left (P : Prop) [Decidable P] (x : β → P → α)
    {hf : HasUniqueProd (fun b ↦ if h : P then x b h else 1) L} :
    tprod (fun b ↦ if h : P then x b h else 1) L hf =
      if h : P then tprod (fun b ↦ x b h) L (by simpa only [dite_eq_left h] using hf) else 1 := by
  split
  · rfl
  · exact tprod_one

@[to_additive (attr := simp)]
lemma tprod_extend_one {γ : Type*} {g : γ → β} (hg : Injective g) (f : γ → α)
    {hf : HasUniqueProd f} :
    tprod (extend g f 1) _ (hf.congr fun _ ↦ (hasProd_extend_one hg).symm) = tprod f _ hf :=
  (tprod_eq_tprod_of_hasProd_iff_hasProd (hf := hf) (hasProd_extend_one hg).symm).symm

@[to_additive]
lemma hasProd_mulIndicator_iUnion (s : γ → Set β) (f : β → α)
    (hs : Pairwise (Disjoint on (fun j ↦ s j ∩ f.mulSupport))) (i : β) :
    HasProd (fun d ↦ (s d).mulIndicator f i) ((⋃ d, s d).mulIndicator f i) := by
  by_cases hi : i ∈ ⋃ d, s d
  · rw [Set.mulIndicator_of_mem hi]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    have h := Set.mulSupport_subset_subsingleton_of_disjoint_on_mulSupport f hs i j hj
    simpa only [Set.mulIndicator_of_mem hj] using
      hasProd_single j (mulSupport_subset_iff'.mp h)
  · rw [Set.mulIndicator_of_notMem hi]
    exact hasProd_one.congr_fun fun d ↦ Set.mulIndicator_of_notMem
      (fun h ↦ hi (Set.mem_iUnion.mpr ⟨d, h⟩)) _

@[to_additive]
lemma tprod_mulIndicator_of_disjoint_on_mulSupport_of_mem (s : γ → Set β) (f : β → α)
    (i : β) (hi : i ∈ ⋃ d, s d) (hs : Pairwise (Disjoint on (fun j ↦ s j ∩ f.mulSupport)))
    {hf : HasUniqueProd (fun d ↦ (s d).mulIndicator f i)} :
    tprod (fun d ↦ (s d).mulIndicator f i) _ hf = f i :=
  hf.tprod_eq (by
    simpa only [Set.mulIndicator_of_mem hi] using hasProd_mulIndicator_iUnion s f hs i)

@[to_additive]
lemma tprod_mulIndicator_of_mem_union_disjoint (s : γ → Set β) (f : β → α)
    (hs : Pairwise (Disjoint on s)) (i : β) (hi : i ∈ ⋃ d, s d)
    {hf : HasUniqueProd (fun d ↦ (s d).mulIndicator f i)} :
    tprod (fun d ↦ (s d).mulIndicator f i) _ hf = f i :=
  tprod_mulIndicator_of_disjoint_on_mulSupport_of_mem s f i hi (pairwise_disjoint_mono hs
    <| fun _ _ hi ↦ hi.1)

@[to_additive]
lemma tprod_mulIndicator_of_notMem (s : γ → Set β) (f : β → α) (i : β)
    {hf : HasUniqueProd (fun d ↦ (s d).mulIndicator f i)} (hi : ∀ d, i ∉ s d) :
    tprod (fun d ↦ (s d).mulIndicator f i) _ hf = 1 :=
  hf.tprod_eq (hasProd_one.congr_fun fun d ↦ Set.mulIndicator_of_notMem (hi d) _)

variable [T2Space α]

@[to_additive]
lemma mulIndicator_iUnion_of_pairwise_disjoint_on_mulSupport (s : γ → Set β) (f : β → α)
    (hs : Pairwise (Disjoint on (fun j ↦ s j ∩ f.mulSupport))) (i : β) :
    (⋃ d, s d).mulIndicator f i =
      tprod (fun d ↦ (s d).mulIndicator f i) _
        (hasProd_mulIndicator_iUnion s f hs i).hasUniqueProd :=
  (hasProd_mulIndicator_iUnion s f hs i).tprod_eq.symm

@[to_additive]
lemma mulIndicator_iUnion_of_pairwise_disjoint (s : γ → Set β) (hs : Pairwise (Disjoint on s))
    (f : β → α) : (⋃ d, s d).mulIndicator f = fun i ↦ tprod (fun d ↦ (s d).mulIndicator f i) _
      (hasProd_mulIndicator_iUnion s f
        (pairwise_disjoint_mono hs fun _ _ hi ↦ hi.1) i).hasUniqueProd :=
  funext fun i ↦ mulIndicator_iUnion_of_pairwise_disjoint_on_mulSupport s f
    (pairwise_disjoint_mono hs fun _ _ hi ↦ hi.1) i

@[to_additive]
theorem Function.Surjective.tprod_eq_tprod_of_hasProd_iff_hasProd {α' : Type*} [CommMonoid α']
    [TopologicalSpace α'] {e : α' → α} (hes : Function.Surjective e) {f : β → α}
    {g : γ → α'} {hg : HasUniqueProd g} (h : ∀ {a}, HasProd f (e a) ↔ HasProd g a) :
    tprod f _ ((hes.multipliable_iff_of_hasProd_iff @h).mpr hg.multipliable).hasUniqueProd =
      e (tprod g _ hg) :=
  (h.mpr hg.hasProd).tprod_eq

section ContinuousMul

variable [ContinuousMul α]

@[to_additive]
protected theorem Multipliable.tprod_mul [L.NeBot]
    (hf : Multipliable f L) (hg : Multipliable g L) :
    tprod (fun b ↦ f b * g b) L (hf.mul hg).hasUniqueProd =
      (∏'[L] b, f b) * ∏'[L] b, g b :=
  (hf.hasProd.mul hg.hasProd).tprod_eq

@[to_additive]
lemma Multipliable.tprod_pow [L.NeBot] (hf : Multipliable f L) (n : ℕ) :
    tprod (fun b ↦ f b ^ n) L (hf.pow n).hasUniqueProd = (∏'[L] b, f b) ^ n :=
  (hf.hasProd.pow n).tprod_eq

@[to_additive]
protected theorem Multipliable.tprod_finsetProd [L.NeBot] {f : γ → β → α} {s : Finset γ}
    (hf : ∀ i ∈ s, Multipliable (f i) L) :
    tprod (fun b ↦ ∏ i ∈ s, f i b) L (multipliable_prod hf).hasUniqueProd =
      ∏ i ∈ s.attach, tprod (f i) L (hf i i.property).hasUniqueProd :=
  ((hasProd_prod (γ := ↥s) (s := s.attach) (f := fun i ↦ f i.val)
    (a := fun i ↦ tprod (f i) L (hf i i.property).hasUniqueProd)
    (fun i _ ↦ (hf i i.property).hasProd)).congr_fun
      fun b ↦ (prod_attach s (fun i ↦ f i b)).symm).tprod_eq

omit [T2Space α] in
@[to_additive]
lemma HasProd.mul_update_one [DecidableEq β] [L.LeAtTop] {a : α} (b : β)
    (hf : HasProd (update f b 1) a L) : HasProd f (f b * a) L := by
  refine ((hasProd_ite_eq b (f b) L).mul hf).congr_fun fun x ↦ ?_
  by_cases hx : x = b <;> simp [hx]

/-- Version of `tprod_eq_mul_tprod_ite` for `CommMonoid` rather than `CommGroup`.
Requires a different convergence assumption involving `Function.update`. -/
@[to_additive /-- Version of `tsum_eq_add_tsum_ite` for `AddCommMonoid` rather than `AddCommGroup`.
Requires a different convergence assumption involving `Function.update`. -/]
protected theorem Multipliable.tprod_eq_mul_tprod_ite' [DecidableEq β] [L.LeAtTop] [L.NeBot]
    {f : β → α} (b : β) (hf : Multipliable (update f b 1) L) :
    tprod f L (hf.hasProd.mul_update_one b).hasUniqueProd =
      f b * tprod (fun x ↦ ite (x = b) 1 (f x)) L
        (hf.congr fun x ↦ update_apply f b 1 x).hasUniqueProd :=
  ((hf.hasProd.mul_update_one b).tprod_eq).trans <|
    congrArg (f b * ·) <| tprod_congr fun x ↦ update_apply f b 1 x

@[to_additive]
protected theorem Multipliable.tprod_mul_tprod_compl {s : Set β}
    (hs : Multipliable (f ∘ (↑) : s → α)) (hsc : Multipliable (f ∘ (↑) : ↑sᶜ → α)) :
    (∏' x : s, f x) * (∏' x : ↑sᶜ, f x) = tprod f _ (hs.mul_compl hsc).hasUniqueProd :=
  (hs.hasProd.mul_compl hsc.hasProd).tprod_eq.symm

@[to_additive]
protected theorem Multipliable.tprod_union_disjoint {s t : Set β} (hd : Disjoint s t)
    (hs : Multipliable (f ∘ (↑) : s → α)) (ht : Multipliable (f ∘ (↑) : t → α)) :
    tprod (fun x : ↑(s ∪ t) ↦ f x) _ (hs.hasProd.mul_disjoint hd ht.hasProd).hasUniqueProd =
      (∏' x : s, f x) * ∏' x : t, f x :=
  (hs.hasProd.mul_disjoint hd ht.hasProd).tprod_eq

omit [T2Space α] in
@[to_additive]
lemma hasProd_prod_disjoint_attach {ι} {s : Finset ι} {t : ι → Set β} {a : s → α}
    (hd : (s : Set ι).Pairwise (Disjoint on t))
    (hf : ∀ i : s, HasProd (f ∘ (↑) : t i → α) (a i)) :
    HasProd (f ∘ (↑) : (⋃ i ∈ s, t i) → α) (∏ i ∈ s.attach, a i) := by
  have he : (⋃ i ∈ s, t i) = ⋃ i ∈ s.attach, t i := by ext; simp
  rw [he]
  exact hasProd_prod_disjoint s.attach (t := fun i ↦ t i)
    (fun i _ j _ h ↦ hd i.property j.property (fun hij ↦ h (Subtype.ext hij))) (fun i _ ↦ hf i)

@[to_additive]
protected theorem Multipliable.tprod_finset_bUnion_disjoint {ι} {s : Finset ι} {t : ι → Set β}
    (hd : (s : Set ι).Pairwise (Disjoint on t)) (hf : ∀ i ∈ s, Multipliable (f ∘ (↑) : t i → α)) :
    tprod (fun x : ⋃ i ∈ s, t i ↦ f x) _
      (hasProd_prod_disjoint_attach hd (fun i ↦ (hf i i.property).hasProd)).hasUniqueProd =
      ∏ i ∈ s.attach, tprod (fun x : t i ↦ f x) _ (hf i i.property).hasUniqueProd :=
  (hasProd_prod_disjoint_attach hd (fun i ↦ (hf i i.property).hasProd)).tprod_eq

end ContinuousMul

end tprod

section CommMonoidWithZero
variable [CommMonoidWithZero α] [TopologicalSpace α] {f : β → α} {L : SummationFilter β}

lemma hasProd_zero_of_exists_eq_zero (hf : ∃ b, f b = 0) [L.LeAtTop] : HasProd f 0 L := by
  obtain ⟨b, hb⟩ := hf
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_ge_atTop {b}).filter_mono L.le_atTop] with s hs
  exact (Finset.prod_eq_zero (Finset.singleton_subset_iff.mp hs) hb).symm

lemma hasProd_zero_zero [Nonempty β] [L.LeAtTop] : HasProd (fun _ ↦ 0 : β → α) 0 L := by
  obtain ⟨b⟩ := ‹Nonempty β›
  exact hasProd_zero_of_exists_eq_zero ⟨b, by simp⟩

lemma multipliable_of_exists_eq_zero (hf : ∃ b, f b = 0) [L.LeAtTop] : Multipliable f L :=
  ⟨0, hasProd_zero_of_exists_eq_zero hf⟩

lemma multipliable_zero [L.LeAtTop] : Multipliable (fun _ ↦ 0 : β → α) L := by
  obtain hβ | hβ := isEmpty_or_nonempty β
  · simp
  · exact ⟨0, hasProd_zero_zero⟩

lemma tprod_of_exists_eq_zero [T2Space α] [L.NeBot] [L.LeAtTop] (hf : ∃ b, f b = 0) :
    tprod f L (multipliable_of_exists_eq_zero hf).hasUniqueProd = 0 :=
  (hasProd_zero_of_exists_eq_zero hf).tprod_eq

@[simp] lemma tprod_zero [T2Space α] [Nonempty β] [L.NeBot] [L.LeAtTop] :
    tprod (fun _ : β ↦ (0 : α)) L multipliable_zero.hasUniqueProd = 0 :=
  hasProd_zero_zero.tprod_eq

end CommMonoidWithZero
