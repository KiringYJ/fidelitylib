/-
Copyright (c) 2020 Kexing Ying and Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Kevin Buzzard, Yury Kudryashov
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.BigOperators.Finprod.Defs
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Notation.FiniteSupport
public import Mathlib.Algebra.Order.Ring.Defs

public import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite-support products and sums

`∏ᶠ i, f i` and `∑ᶠ i, f i` take the product or sum over the support of a family.
The proof argument to `finprod` or `finsum` certifies that only finitely many factors
differ from one or summands differ from zero. It is inferred for routine cases.
The subtype formulation also covers propositional indices in restricted binders.
-/

@[expose] public section

open Function Set

section sort

variable {G M N : Type*} {α ι : Sort*} [CommMonoid M] [CommMonoid N]

@[to_additive]
theorem finite_mulSupport_of_finite {β : Type*} {f : β → M} (h : HasFiniteMulSupport f) :
    Finite {i // f i ≠ 1} := h

@[to_additive]
theorem finite_mulSupport_plift {f : α → M} (h : Finite {i // f i ≠ 1}) :
    HasFiniteMulSupport (f ∘ PLift.down) :=
  Finite.of_injective (fun x : mulSupport (f ∘ PLift.down) ↦
    (⟨x.val.down, x.property⟩ : {i // f i ≠ 1})) fun _ _ he ↦
      Subtype.ext (congrArg (fun z ↦ PLift.up z.val) he)

@[to_additive]
theorem finite_mulSupport_of_plift {f : α → M} (h : HasFiniteMulSupport (f ∘ PLift.down)) :
    Finite {i // f i ≠ 1} := by
  let : Finite (mulSupport (f ∘ PLift.down)) := h
  exact Finite.of_injective (fun x : {i // f i ≠ 1} ↦
    (⟨PLift.up x.val, x.property⟩ : mulSupport (f ∘ PLift.down))) fun x y he ↦
      Subtype.ext (congrArg (fun z ↦ z.val.down) he)

@[to_additive]
theorem finite_mulSupport_one : Finite {_i : α // (1 : M) ≠ 1} := by
  apply finite_mulSupport_of_plift (f := fun _ : α ↦ (1 : M))
  exact hasFiniteMulSupport_one

/-- Discharge a finite-support obligation using local evidence and support closure laws. -/
macro (name := basicFiniteSupportTac) "basic_finite_support" : tactic =>
  `(tactic| first
    | assumption
    | infer_instance
    | exact Set.toFinite _
    | exact finite_mulSupport_one
    | exact finite_support_zero
    | apply finite_mulSupport_of_plift; assumption
    | apply finite_support_of_plift; assumption
    | apply finite_mulSupport_of_finite
      fun_prop (disch := first | assumption | exact map_one _ | exact map_zero _)
    | apply finite_support_of_finite
      fun_prop (disch := first | assumption | exact map_one _ | exact map_zero _)
    | fun_prop (disch := first | assumption | exact map_one _ | exact map_zero _)
    | fail "could not prove finite support for this family")

/-- Prove finite support without changing the indexed expression. -/
macro (name := finiteSupportTac) "finite_support" : tactic => `(tactic| basic_finite_support)

/-- The finite product over the indices where the factor differs from one. -/
@[to_additive /-- The finite sum over the indices where the summand differs from zero. -/]
noncomputable def finprod (f : α → M) (hf : Finite {i // f i ≠ 1} := by finite_support) : M :=
  ∏ i ∈ (finite_mulSupport_plift hf).toFinset, f i.down

open Batteries.ExtendedBinder

open Lean Elab Term in
/-- Supply the finite-support proof for a sum or product binder. The notation matcher
uses a wildcard for this proof when elaborating a pattern with an unknown family. -/
elab (name := finiteSupportProof) "finiteSupportProof%" : term <= expectedType => do
  if (← read).ignoreTCFailures then elabTerm (← `(_)) expectedType
  else elabTerm (← `(by finite_support)) expectedType

/-- Finite-support sum. Multiple binders denote iterated sums. -/
notation3 "∑ᶠ " (...) ", " r:67:(scoped f => finsum f finiteSupportProof%) => r

/-- Finite-support product. Multiple binders denote iterated products. -/
notation3 "∏ᶠ " (...) ", " r:67:(scoped f => finprod f finiteSupportProof%) => r

@[to_additive]
theorem finprod_eq_prod_plift_of_mulSupport_toFinset_subset {f : α → M}
    (hf : HasFiniteMulSupport (f ∘ PLift.down)) {s : Finset (PLift α)} (hs : hf.toFinset ⊆ s) :
    ∏ᶠ i, f i = ∏ i ∈ s, f i.down := by
  unfold finprod
  refine Finset.prod_subset hs fun x _ hxf => ?_
  rwa [hf.mem_toFinset, notMem_mulSupport] at hxf

@[to_additive]
theorem finprod_eq_prod_plift_of_mulSupport_subset {f : α → M} {s : Finset (PLift α)}
    (hs : mulSupport (f ∘ PLift.down) ⊆ s) :
    finprod f (finite_mulSupport_of_plift (s.finite_toSet.subset hs)) = ∏ i ∈ s, f i.down :=
  finprod_eq_prod_plift_of_mulSupport_toFinset_subset (s.finite_toSet.subset hs) fun x hx => by
    rw [Finite.mem_toFinset] at hx
    exact hs hx

@[to_additive]
theorem finite_mulSupport_single (f : α → M) (a : α) (ha : ∀ x, x ≠ a → f x = 1) :
    Finite {i // f i ≠ 1} := by
  have : Subsingleton {i // f i ≠ 1} := by
    constructor
    intro x y
    have H (z : {i // f i ≠ 1}) : z.val = a := by
      by_contra h
      exact z.property (ha _ h)
    exact Subtype.ext ((H x).trans (H y).symm)
  infer_instance

@[to_additive (attr := simp)]
theorem finprod_one : (∏ᶠ _ : α, (1 : M)) = 1 := by
  have : (mulSupport fun x : PLift α => (fun _ => 1 : α → M) x.down) ⊆ (∅ : Finset (PLift α)) :=
    fun x h => by simp at h
  rw [finprod_eq_prod_plift_of_mulSupport_subset this, Finset.prod_empty]

@[to_additive]
theorem finprod_of_isEmpty [IsEmpty α] (f : α → M) : ∏ᶠ i, f i = 1 := by
  rw [← finprod_one]
  congr
  simp [eq_iff_true_of_subsingleton]

@[to_additive (attr := simp)]
theorem finprod_false (f : False → M) : ∏ᶠ i, f i = 1 :=
  finprod_of_isEmpty _

@[to_additive]
theorem finprod_eq_single (f : α → M) (a : α) (ha : ∀ x, x ≠ a → f x = 1) :
    finprod f (finite_mulSupport_single f a ha) = f a := by
  have : mulSupport (f ∘ PLift.down) ⊆ ({PLift.up a} : Finset (PLift α)) := by
    intro x
    contrapose
    simpa [PLift.eq_up_iff_down_eq] using ha x.down
  rw [finprod_eq_prod_plift_of_mulSupport_subset this, Finset.prod_singleton]

@[to_additive]
theorem finprod_unique [Unique α] (f : α → M) : ∏ᶠ i, f i = f default :=
  finprod_eq_single f default fun _x hx => (hx <| Unique.eq_default _).elim

@[to_additive (attr := simp)]
theorem finprod_true (f : True → M) : ∏ᶠ i, f i = f trivial :=
  @finprod_unique M True _ ⟨⟨trivial⟩, fun _ => rfl⟩ f

@[to_additive]
theorem finprod_eq_dif {p : Prop} [Decidable p] (f : p → M) :
    ∏ᶠ i, f i = if h : p then f h else 1 := by
  split_ifs with h
  · have : Unique p := ⟨⟨h⟩, fun _ => rfl⟩
    exact finprod_unique f
  · have : IsEmpty p := ⟨h⟩
    exact finprod_of_isEmpty f

@[to_additive]
theorem finprod_eq_if {p : Prop} [Decidable p] {x : M} : ∏ᶠ _ : p, x = if p then x else 1 :=
  finprod_eq_dif fun _ => x

@[to_additive]
theorem finprod_congr {f g : α → M} (h : ∀ x, f x = g x)
    (hf : Finite {i // f i ≠ 1} := by finite_support) :
    finprod f hf = finprod g (funext h ▸ hf) := by
  cases funext h
  rfl

@[to_additive (attr := congr)]
theorem finprod_congr_Prop {p q : Prop} {f : p → M} {g : q → M} (hpq : p = q)
    (hfg : ∀ h : q, f (hpq.mpr h) = g h) : finprod f = finprod g := by
  subst q
  exact finprod_congr hfg

@[to_additive]
theorem finprod_induction {f : α → M} (p : M → Prop) (hp₀ : p 1)
    (hp₁ : ∀ x y, p x → p y → p (x * y)) (hp₂ : ∀ i, p (f i))
    (hf : Finite {i // f i ≠ 1} := by finite_support) : p (∏ᶠ i, f i) :=
  Finset.prod_induction _ _ hp₁ hp₀ fun _ _ => hp₂ _

theorem finprod_nonneg {R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R]
    [PosMulMono R] {f : α → R} (hf : ∀ x, 0 ≤ f x)
    (h : Finite {i // f i ≠ 1} := by finite_support) :
    0 ≤ ∏ᶠ x, f x :=
  finprod_induction (fun x => 0 ≤ x) zero_le_one (fun _ _ => mul_nonneg) hf

@[to_additive finsum_nonneg]
theorem one_le_finprod' {M : Type*} [CommMonoid M] [Preorder M] [IsOrderedMonoid M]
    {f : α → M} (hf : ∀ i, 1 ≤ f i)
    (h : Finite {i // f i ≠ 1} := by finite_support) :
    1 ≤ ∏ᶠ i, f i :=
  finprod_induction _ le_rfl (fun _ _ => one_le_mul) hf

/-- A version of `one_le_finprod'` for `PosMulMono` in place of `MulLeftMono`. -/
lemma one_le_finprod {M : Type*} [CommMonoidWithZero M] [Preorder M] [ZeroLEOneClass M]
    [PosMulMono M] {f : α → M} (hf : ∀ i, 1 ≤ f i)
    (h : Finite {i // f i ≠ 1} := by finite_support) :
    1 ≤ ∏ᶠ i, f i :=
  finprod_induction _ le_rfl (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) hf

@[to_additive]
theorem finite_mulSupport_map (g : M →* N) {f : α → M} (hf : Finite {i // f i ≠ 1}) :
    Finite {i // g (f i) ≠ 1} :=
  finite_mulSupport_of_plift <| (finite_mulSupport_plift hf).subset
    (mulSupport_comp_subset g.map_one (f ∘ PLift.down))

@[to_additive]
theorem MonoidHom.map_finprod_plift (f : M →* N) (g : α → M)
    (h : HasFiniteMulSupport <| g ∘ PLift.down) :
    f (∏ᶠ x, g x) = finprod (fun x ↦ f (g x))
      (finite_mulSupport_map f (finite_mulSupport_of_plift h)) := by
  rw [finprod_eq_prod_plift_of_mulSupport_subset h.coe_toFinset.ge, _root_.map_prod]
  symm
  exact finprod_eq_prod_plift_of_mulSupport_subset
    ((mulSupport_comp_subset f.map_one (g ∘ PLift.down)).trans h.coe_toFinset.ge)

@[to_additive]
theorem MonoidHom.map_finprod_Prop {p : Prop} (f : M →* N) (g : p → M) :
    f (∏ᶠ x, g x) = ∏ᶠ x, f (g x) :=
  f.map_finprod_plift g (Set.toFinite _)

@[to_additive]
theorem MulEquiv.map_finprod (g : M ≃* N) (f : α → M)
    (hf : Finite {i // f i ≠ 1} := by finite_support) :
    g (∏ᶠ i, f i) = finprod (fun i ↦ g (f i)) (finite_mulSupport_map g.toMonoidHom hf) :=
  g.toMonoidHom.map_finprod_plift f (finite_mulSupport_plift hf)

@[to_additive]
theorem MulEquivClass.map_finprod {F : Type*} [EquivLike F M N] [MulEquivClass F M N] (g : F)
    (f : α → M) (hf : Finite {i // f i ≠ 1} := by finite_support) :
    g (∏ᶠ i, f i) = finprod (fun i ↦ g (f i))
      (finite_mulSupport_map (MulEquivClass.toMulEquiv g).toMonoidHom hf) :=
  MulEquiv.map_finprod (MulEquivClass.toMulEquiv g) f hf

@[to_additive]
theorem finprod_inv_distrib [DivisionCommMonoid G] (f : α → G)
    (hf : Finite {i // f i ≠ 1} := by finite_support) :
    finprod (fun x ↦ (f x)⁻¹) (finite_mulSupport_map (MulEquiv.inv G).toMonoidHom hf) =
      (∏ᶠ x, f x)⁻¹ :=
  ((MulEquiv.inv G).map_finprod f hf).symm

end sort

section type

variable {α β ι G M N : Type*} [CommMonoid M] [CommMonoid N]

@[to_additive]
theorem finprod_eq_mulIndicator_apply (s : Set α) (f : α → M) (a : α) :
    ∏ᶠ _ : a ∈ s, f a = mulIndicator s f a := by
  convert! finprod_eq_if (M := M) (p := a ∈ s) (x := f a)

@[to_additive (attr := simp)]
theorem finprod_apply_ne_one (f : α → M) (a : α) : ∏ᶠ _ : f a ≠ 1, f a = f a := by
  exact (finprod_eq_mulIndicator_apply (mulSupport f) f a).trans
    (congrFun mulIndicator_mulSupport a)

@[to_additive]
theorem finite_mulSupport_finprod_mem (s : Set α) (f : α → M) :
    HasFiniteMulSupport (fun i ↦ ∏ᶠ _ : i ∈ s, f i) ↔ (s ∩ mulSupport f).Finite := by
  simp only [HasFiniteMulSupport, finprod_eq_mulIndicator_apply, mulSupport_mulIndicator]

@[to_additive]
theorem finite_mulSupport_indicator (s : Set α) (f : α → M) :
    HasFiniteMulSupport (s.mulIndicator f) ↔ (s ∩ mulSupport f).Finite := by
  rw [HasFiniteMulSupport, mulSupport_mulIndicator]

macro_rules
  | `(tactic| finite_support) => `(tactic| first
    | basic_finite_support
    | (first
        | apply (finite_mulSupport_finprod_mem _ _).mpr
        | apply (finite_support_finsum_mem _ _).mpr
        | apply (finite_mulSupport_indicator _ _).mpr
        | apply (finite_support_indicator _ _).mpr
        | skip)
      first
      | assumption
      | exact Set.Finite.inter_of_left (by assumption) _
      | exact Set.Finite.inter_of_right (by assumption) _
      | exact Set.Finite.inter_of_left (Set.toFinite _) _
      | exact Set.Finite.inter_of_right (Set.toFinite _) _)

@[to_additive]
theorem finprod_mem_def (s : Set α) (f : α → M)
    (hf : (s ∩ mulSupport f).Finite := by finite_support) :
    ∏ᶠ a ∈ s, f a = ∏ᶠ a, mulIndicator s f a :=
  finprod_congr (finprod_eq_mulIndicator_apply s f) ((finite_mulSupport_finprod_mem s f).mpr hf)

@[to_additive]
lemma finprod_mem_mulSupport (f : α → M) (hf : HasFiniteMulSupport f := by finite_support) :
    ∏ᶠ a ∈ mulSupport f, f a = ∏ᶠ a, f a := by
  exact finprod_congr (finprod_apply_ne_one f) ((finite_mulSupport_finprod_mem _ _).mpr
    (hf.inter_of_left _))

@[to_additive]
theorem finprod_eq_prod_of_mulSupport_subset (f : α → M) {s : Finset α} (h : mulSupport f ⊆ s) :
    finprod f (s.finite_toSet.subset h) = ∏ i ∈ s, f i := by
  have A : mulSupport (f ∘ PLift.down) = Equiv.plift.symm '' mulSupport f := by
    rw [mulSupport_comp_eq_preimage]
    exact (Equiv.plift.symm.image_eq_preimage_symm _).symm
  have : mulSupport (f ∘ PLift.down) ⊆ s.map Equiv.plift.symm.toEmbedding := by
    rw [A, Finset.coe_map]
    exact image_mono h
  rw [finprod_eq_prod_plift_of_mulSupport_subset this]
  simp only [Finset.prod_map, Equiv.coe_toEmbedding]
  congr

@[to_additive]
theorem finprod_eq_prod_of_mulSupport_toFinset_subset (f : α → M) (hf : HasFiniteMulSupport f)
    {s : Finset α} (h : hf.toFinset ⊆ s) : ∏ᶠ i, f i = ∏ i ∈ s, f i :=
  finprod_eq_prod_of_mulSupport_subset _ fun _ hx => h <| hf.mem_toFinset.2 hx

@[to_additive]
theorem finprod_eq_prod_of_mulSupport_subset_of_finite (f : α → M) {s : Set α}
    (h : mulSupport f ⊆ s) (hs : s.Finite) : finprod f (hs.subset h) = ∏ i ∈ hs.toFinset, f i :=
  finprod_eq_prod_of_mulSupport_subset f <| by rwa [Set.Finite.coe_toFinset]

@[to_additive]
theorem finprod_eq_finsetProd_of_mulSupport_subset (f : α → M) {s : Finset α}
    (h : mulSupport f ⊆ (s : Set α)) : finprod f (s.finite_toSet.subset h) = ∏ i ∈ s, f i :=
  haveI h' : (s.finite_toSet.subset h).toFinset ⊆ s := by
    simpa [← Finset.coe_subset, Set.coe_toFinset]
  finprod_eq_prod_of_mulSupport_toFinset_subset _ _ h'

@[to_additive]
theorem HasFinProd.finprod_eq {f : α → M} {a : M} (ha : HasFinProd f a) :
    finprod f ha.hasFiniteMulSupport = a := by
  obtain ⟨s, hs, rfl⟩ := ha
  exact finprod_eq_prod_of_mulSupport_subset f hs

@[to_additive]
theorem finprod_eq_prod (f : α → M) (hf : HasFiniteMulSupport f) :
    ∏ᶠ i : α, f i = ∏ i ∈ hf.toFinset, f i :=
  hf.hasFinProd.finprod_eq

@[to_additive]
theorem hasFinProd_iff {f : α → M} {a : M} (hf : HasFiniteMulSupport f) :
    HasFinProd f a ↔ finprod f = a := by
  refine ⟨HasFinProd.finprod_eq, ?_⟩
  rintro rfl
  rw [finprod_eq_prod f hf]
  exact hf.hasFinProd

@[to_additive]
theorem finprod_eq_prod_of_fintype [Fintype α] (f : α → M) : ∏ᶠ i : α, f i = ∏ i, f i :=
  finprod_eq_prod_of_mulSupport_toFinset_subset _ (Set.toFinite _) <| Finset.subset_univ _

theorem finprod_ne_zero {M₀ : Type*} [CommMonoidWithZero M₀] [Nontrivial M₀] [NoZeroDivisors M₀]
    {f : α → M₀} (h : ∀ i, f i ≠ 0) (hf : HasFiniteMulSupport f := by finite_support) :
    ∏ᶠ i, f i ≠ 0 := by
  rw [finprod_eq_prod f hf]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h i

theorem finprod_apply_ne_zero {ι : Type*} {N₀ M₀ : Type*} [CommMonoidWithZero M₀] [Nontrivial M₀]
    [NoZeroDivisors M₀] {n : N₀} {f : ι → N₀ → M₀} (h : ∀ i, f i n ≠ 0)
    (hf : HasFiniteMulSupport f := by finite_support) :
    (∏ᶠ i, f i) n ≠ 0 := by
  rw [finprod_eq_prod f hf, Finset.prod_apply]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h i

@[to_additive]
theorem map_finsetProd {α F : Type*} [Fintype α] [EquivLike F M N] [MulEquivClass F M N] (f : F)
    (g : α → M) : f (∏ i : α, g i) = ∏ i : α, f (g i) := by
  exact map_prod f g _

end type
