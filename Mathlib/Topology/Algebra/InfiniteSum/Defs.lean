/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

/-!
# Infinite sum and product in a topological monoid

This file defines infinite products and sums for (possibly infinite) indexed families of elements
in a commutative topological monoid (resp. add monoid).

To handle convergence questions we use the formalism of *summation filters* (defined in the
file `Mathlib/Topology/Algebra/InfiniteSum/SummationFilter.lean`). These are filters on the finite
subsets of a given type, and we define a function to be *summable* for a summation filter `L` if
its partial sums over finite subsets tend to a limit along `L` (and similarly for products).

This simultaneously generalizes several different kinds of summation: for instance,
*unconditional summation* (which makes sense for any index type) where we take the limit with
respect to the `atTop` filter; but also *conditional summation* for functions on `ℕ`, where the
limit is over the partial sums `∑ i ∈ range n, f i` as `n → ∞` (so there exist
conditionally-summable sequences which are not unconditionally summable).

## Convergence and evaluation

Use `HasSum f a L` to specify a limit and `Summable f L` when only its existence matters.
The value `tsum f L h` requires `h : HasUniqueSum f L`. The notation `∑'[L] i, f i`
uses `unique_sum` to infer this proof. A local `hf : Summable f L` supplies
`hf.hasUniqueSum` when the target is Hausdorff and `L.NeBot`. An explicit uniqueness
proof also works in a non-Hausdorff space. The same rules apply to products.

For example, the ordered value of a series on `ℕ` uses `SummationFilter.conditional ℕ`.
Omitting the filter specifies unconditional summation, so an ordered convergence
witness alone does not authorize the unqualified binder.

For the relation with finite folds see `Mathlib.Topology.Algebra.InfiniteSum.Basic`.
The module `Mathlib.Topology.Algebra.InfiniteSum.Separation` compares limits on the
same filter before and after taking the separation quotient.

## Implementation notes

We say that a function `f : β → α` has a product of `a` w.r.t. the summation filter `L` if the
function `fun s : Finset β ↦ ∏ b ∈ s, f b` converges to `a` w.r.t. the filter `L.filter` on
`Finset β`.

In the most important case of unconditional summation, this translates to the following condition:
for every neighborhood `U` of `a`, there exists a finite set `s : Finset β` of indices such
that `∏ b ∈ s', f b ∈ U` for any finite set `s'` which is a superset of `s`.

This may yield some unexpected results. For example, according to this definition, the product
`∏' n : ℕ, (1 : ℝ) / 2` unconditionally exists and is equal to `0`. More strikingly,
the product `∏' n : ℕ, (n : ℝ)` unconditionally exists and is equal to `0`, because one
of its terms is `0` (even though the product of the remaining terms diverges). Users who would
prefer that these products be considered not to exist can carry them out in the unit group `ℝˣ`
rather than in `ℝ`.

## References

* Bourbaki: General Topology (1995), Chapter 3 §5 (Infinite sums in commutative groups)

-/

@[expose] public section

noncomputable section

open Filter Function SummationFilter

open scoped Topology

variable {α β γ : Type*}

section HasProd

variable [CommMonoid α] [TopologicalSpace α]

/-- `HasProd f a L` means that the (potentially infinite) product of the `f b` for `b : β` converges
to `a` along the SummationFilter `L`.

By default `L` is the `unconditional` one, corresponding to the limit of all finite sets towards
the entire type. So we take the product over bigger and bigger finite sets. This product operation
is invariant under permuting the terms (while products for more general summation filters usually
are not).

For the definition and many statements, `α` does not need to be a topological monoid, only a monoid
with a topology (i.e. the multiplication is not assumed to be continuous). We only add this
assumption later, for the lemmas where it is relevant.

These are defined in an identical way to infinite sums (`HasSum`). For example, we say that
the function `ℕ → ℝ` sending `n` to `1 / 2` has a product of `0`, rather than saying that it does
not converge as some authors would. -/
@[to_additive /-- `HasSum f a L` means that the (potentially infinite) sum of the `f b` for `b : β`
converges to `a` along the SummationFilter `L`.

By default `L` is the `unconditional` one, corresponding to the limit of all finite sets towards
the entire type. So we take the sum over bigger and bigger finite sets. This sum operation is
invariant under permuting the terms (while sums for more general summation filters usually are not).
This is based on Mario Carneiro's
[infinite sum `df-tsms` in Metamath](http://us.metamath.org/mpeuni/df-tsms.html).

In particular, the function `ℕ → ℝ` sending `n` to `(-1) ^ n / (n + 1)` does not have a
sum for this definition, although it is summable for the `conditional` summation filter that
takes limits of sums over `n ∈ {0, ..., X}` as `X → ∞`. However, a series which is *absolutely*
convergent with respect to the conditional summation filter is in fact unconditionally summable.

For the definition and many statements, `α` does not need to be a topological additive monoid,
only an additive monoid with a topology (i.e. the addition is not assumed to be continuous). We
only add this assumption later, for the lemmas where it is relevant. -/]
def HasProd (f : β → α) (a : α) (L := unconditional β) : Prop :=
  Tendsto (fun s : Finset β ↦ ∏ b ∈ s, f b) L.filter (𝓝 a)

/-- The partial products of `f` have a limit along `L`. This does not assert uniqueness. -/
@[to_additive
/-- The partial sums of `f` have a limit along `L`. This does not assert uniqueness. -/]
def Multipliable (f : β → α) (L := unconditional β) : Prop :=
  ∃ a, HasProd f a L

/-- The partial products have exactly one limit along the specified filter. -/
@[to_additive
  /-- The partial sums have exactly one limit along the specified filter. -/]
def HasUniqueProd (f : β → α) (L := unconditional β) : Prop :=
  ∃! a, HasProd f a L

@[to_additive]
lemma Multipliable.mono_filter {f : β → α} {L₁ L₂ : SummationFilter β}
    (hf : Multipliable f L₂) (h : L₁.filter ≤ L₂.filter) : Multipliable f L₁ :=
  match hf with | ⟨a, ha⟩ => ⟨a, ha.mono_left h⟩

variable {L : SummationFilter β}

@[to_additive]
lemma hasProd_bot (hL : ¬L.NeBot) (f : β → α) (a : α) :
    HasProd f a L := by
  have : L.filter = ⊥ := by contrapose! hL; exact ⟨hL⟩
  rw [HasProd, this]
  exact tendsto_bot

@[to_additive]
lemma multipliable_bot (hL : ¬L.NeBot) (f : β → α) :
    Multipliable f L :=
  ⟨1, hasProd_bot hL ..⟩

variable {f : β → α} {a : α} {s : Finset β}

@[to_additive]
theorem HasProd.multipliable (h : HasProd f a L) : Multipliable f L :=
  ⟨a, h⟩

@[to_additive]
theorem HasUniqueProd.multipliable (h : HasUniqueProd f L) : Multipliable f L :=
  ExistsUnique.exists h

@[to_additive]
theorem HasUniqueProd.unique {b : α} (h : HasUniqueProd f L) (ha : HasProd f a L)
    (hb : HasProd f b L) : a = b :=
  ExistsUnique.unique h ha hb

@[to_additive]
theorem HasUniqueProd.congr {g : γ → α} {K : SummationFilter γ} (h : HasUniqueProd f L)
    (he : ∀ a, HasProd f a L ↔ HasProd g a K) : HasUniqueProd g K := by
  obtain ⟨a, ha, hu⟩ := h
  exact ⟨a, (he a).mp ha, fun b hb ↦ hu b ((he b).mpr hb)⟩

@[to_additive]
theorem HasUniqueProd.of_subsingleton_cod [Subsingleton α] : HasUniqueProd f L := by
  refine ⟨1, tendsto_nhds_of_eventually_eq ?_, fun _ _ ↦ Subsingleton.elim ..⟩
  exact .of_forall fun _ ↦ Subsingleton.elim ..

@[to_additive]
theorem hasUniqueProd_iff_of_not_neBot (hL : ¬L.NeBot) :
    HasUniqueProd f L ↔ Subsingleton α := by
  refine ⟨fun h ↦ ⟨fun a b ↦ h.unique (hasProd_bot hL f a) (hasProd_bot hL f b)⟩, ?_⟩
  intro h
  exact HasUniqueProd.of_subsingleton_cod

@[to_additive]
theorem Function.Injective.hasProd_map_iff {L : SummationFilter γ} {g : γ → β} (hg : Injective g) :
    HasProd f a (L.map ⟨g, hg⟩) ↔ HasProd (f ∘ g) a L := by
  simp [HasProd, Function.comp_def]

@[to_additive]
theorem Function.Injective.hasProd_comap_iff_of_hasSupport [L.HasSupport] {g : γ → β}
    (hg : Injective g) (hf : ∀ x ∈ L.support, x ∉ Set.range g → f x = 1) :
    HasProd (f ∘ g) a (L.comap ⟨g, hg⟩) ↔ HasProd f a L := by
  simp only [HasProd, SummationFilter.comap_filter, tendsto_map'_iff, comp_apply,
    Embedding.coeFn_mk, Function.comp_def]
  refine tendsto_congr' ?_
  filter_upwards [L.eventually_le_support] with s hs
  rw [s.prod_preimage]
  exact fun x h h' ↦ hf x (hs h) h'

@[to_additive]
theorem Function.Injective.hasProd_comap_iff {g : γ → β} (hg : Injective g)
    (hf : ∀ x, x ∉ Set.range g → f x = 1) :
    HasProd (f ∘ g) a (L.comap ⟨g, hg⟩) ↔ HasProd f a L := by
  simp only [HasProd, SummationFilter.comap_filter, tendsto_map'_iff, comp_apply,
    Embedding.coeFn_mk, Function.comp_def]
  refine tendsto_congr fun s ↦ ?_
  rw [s.prod_preimage]
  exact fun x _ h ↦ hf x h

@[to_additive]
theorem Function.Injective.hasProd_iff {g : γ → β} (hg : Injective g)
    (hf : ∀ x, x ∉ Set.range g → f x = 1) :
    HasProd (f ∘ g) a ↔ HasProd f a := by
  rw [← hg.hasProd_comap_iff hf, SummationFilter.comap_unconditional]

@[to_additive]
theorem hasProd_subtype_comap_iff_of_mulSupport_subset {s : Set β} (hf : mulSupport f ⊆ s) :
    HasProd (f ∘ (↑) : s → α) a (L.comap <| Embedding.subtype _) ↔ HasProd f a L :=
  Subtype.coe_injective.hasProd_comap_iff <| by simpa using mulSupport_subset_iff'.1 hf

@[to_additive]
theorem hasProd_subtype_iff_of_mulSupport_subset {s : Set β} (hf : mulSupport f ⊆ s) :
    HasProd (f ∘ (↑) : s → α) a ↔ HasProd f a := by
  simpa using hasProd_subtype_comap_iff_of_mulSupport_subset hf (L := unconditional _)

@[to_additive]
theorem hasProd_fintype_support [Fintype β] (f : β → α) (L : SummationFilter β) [L.HasSupport]
    [DecidablePred (· ∈ L.support)] : HasProd f (∏ b ∈ L.support, f b) L := by
  apply tendsto_nhds_of_eventually_eq
  have h1 : ⋂ b ∈ L.support, {s | b ∈ s} ∈ L.filter :=
    (L.filter.biInter_mem L.support.toFinite).mpr (by tauto)
  have h2 : ⋂ b ∈ L.supportᶜ, {s | b ∉ s} ∈ L.filter :=
    (L.filter.biInter_mem L.supportᶜ.toFinite).mpr
      (fun b hb ↦ (L.eventually_mem_or_not_mem b).resolve_left hb)
  filter_upwards [h1, h2] with s hs hs'
  congr 1
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff] at hs hs'
  grind

@[to_additive]
theorem hasProd_fintype [Fintype β] (f : β → α) (L := unconditional β) [L.LeAtTop] :
    HasProd f (∏ b, f b) L := by
  simpa using hasProd_fintype_support f L

@[to_additive]
theorem Finset.hasProd_support (s : Finset β) (f : β → α) (L := unconditional (s : Set β))
    [L.HasSupport] [DecidablePred (· ∈ L.support)] :
    HasProd (f ∘ (↑) : (↑s : Set β) → α)
      (∏ b ∈ (L.support.toFinset.map <| Embedding.subtype _), f b) L := by
  simpa [prod_attach] using hasProd_fintype_support (f ∘ Subtype.val) L

set_option backward.isDefEq.respectTransparency false in
-- note this is not deduced from `Finset.hasProd_support` to avoid needing `[DecidableEq β]`
@[to_additive]
protected theorem Finset.hasProd (s : Finset β) (f : β → α)
    (L := unconditional (s : Set β)) [L.LeAtTop] :
    HasProd (f ∘ (↑) : (↑s : Set β) → α) (∏ b ∈ s, f b) L := by
  simpa [prod_attach, Embedding.subtype] using Finset.hasProd_support s f L

/-- If a function `f` is `1` outside of a finite set `s`, then it `HasProd` `∏ b ∈ s, f b`. -/
@[to_additive /-- If a function `f` vanishes outside of a finite set `s`, then it `HasSum`
`∑ b ∈ s, f b`. -/]
theorem hasProd_prod_support_of_ne_finset_one (hf : ∀ b ∈ L.support, b ∉ s → f b = 1)
    [L.HasSupport] [DecidablePred (· ∈ L.support)] :
    HasProd f (∏ b ∈ (↑s ∩ L.support).toFinset, f b) L := by
  apply tendsto_nhds_of_eventually_eq
  have h1 : ⋂ b ∈ (↑s ∩ L.support), {s | b ∈ s} ∈ L.filter :=
    (L.filter.biInter_mem (Set.toFinite _)).mpr (fun b hb ↦ hb.2)
  filter_upwards [h1, L.eventually_le_support] with t ht ht'
  simp only [Set.mem_iInter] at ht
  apply Finset.prod_congr_of_eq_on_inter <;> grind

/-- If a function `f` is `1` outside of a finite set `s`, then it `HasProd` `∏ b ∈ s, f b`. -/
@[to_additive /-- If a function `f` vanishes outside of a finite set `s`, then it `HasSum`
`∑ b ∈ s, f b`. -/]
theorem hasProd_prod_of_ne_finset_one (hf : ∀ b ∉ s, f b = 1) [L.LeAtTop] :
    HasProd f (∏ b ∈ s, f b) L :=
  ((hasProd_subtype_iff_of_mulSupport_subset <| mulSupport_subset_iff'.2 hf).1 <| s.hasProd f)
    |>.mono_left L.le_atTop

@[to_additive]
theorem multipliable_of_ne_finset_one (hf : ∀ b ∉ s, f b = 1) [L.HasSupport] :
    Multipliable f L := by
  classical
  exact (hasProd_prod_support_of_ne_finset_one (fun b _ hb ↦ hf b hb)).multipliable

@[to_additive]
theorem hasProd_prod_inter_mulSupport [L.HasSupport]
    (hf : (L.support ∩ mulSupport f).Finite) :
    HasProd f (∏ i ∈ hf.toFinset, f i) L := by
  classical
  have h : ∀ i ∈ L.support, i ∉ hf.toFinset → f i = 1 := by
    intro i hi hn
    by_contra hne
    exact hn (hf.mem_toFinset.mpr ⟨hi, hne⟩)
  have he : (↑hf.toFinset ∩ L.support : Set β).toFinset = hf.toFinset := by
    ext i
    simp [and_comm, and_left_comm]
  have hs := hasProd_prod_support_of_ne_finset_one (L := L) (f := f) (s := hf.toFinset) h
  rwa [he] at hs

variable [T2Space α] [L.NeBot]

@[to_additive]
theorem HasProd.unique {a₁ a₂ : α} :
    HasProd f a₁ L → HasProd f a₂ L → a₁ = a₂ := by
  exact tendsto_nhds_unique

@[to_additive]
theorem HasProd.hasUniqueProd (ha : HasProd f a L) : HasUniqueProd f L :=
  ⟨a, ha, fun _ hb ↦ hb.unique ha⟩

@[to_additive]
theorem Multipliable.hasUniqueProd (h : Multipliable f L) : HasUniqueProd f L := by
  obtain ⟨a, ha⟩ := h
  exact ha.hasUniqueProd

@[to_additive]
theorem hasUniqueProd_iff_multipliable : HasUniqueProd f L ↔ Multipliable f L :=
  ⟨HasUniqueProd.multipliable, Multipliable.hasUniqueProd⟩

end HasProd

section Values

variable [CommMonoid α] [TopologicalSpace α] {L : SummationFilter β} {f : β → α} {a : α}

/-- Prove convergence of a family from an existing limit or finite active support.
Further summability theorems can extend this tactic in the modules that establish them. -/
macro (name := summabilityTac) "summability" : tactic =>
  `(tactic| first
    | assumption
    | apply HasProd.multipliable; assumption
    | apply HasSum.summable; assumption
    | apply HasUniqueSum.summable; assumption
    | apply HasUniqueProd.multipliable; assumption
    | exact (hasProd_prod_inter_mulSupport (by finite_support)).multipliable
    | exact (hasSum_sum_inter_support (by finite_support)).summable
    | exact (hasProd_prod_inter_mulSupport
        (Set.Finite.inter_of_right (by finite_support) _)).multipliable
    | exact (hasSum_sum_inter_support
        (Set.Finite.inter_of_right (by finite_support) _)).summable)

/-- Prove existence and uniqueness for the specified summation filter. -/
macro (name := uniqueSumTac) "unique_sum" : tactic =>
  `(tactic| first
    | assumption
    | (with_reducible apply Multipliable.hasUniqueProd); summability
    | (with_reducible apply Summable.hasUniqueSum); summability
    | exact HasUniqueProd.of_subsingleton_cod
    | exact HasUniqueSum.of_subsingleton_cod
    | fail "could not prove existence and uniqueness for this summation filter")

/-- The unique limit of finite partial products along `L`, by default the unconditional
filter. Give the proof explicitly as `tprod f L h` when it cannot be inferred. -/
@[to_additive /-- The unique limit of finite partial sums along `L`, by default the unconditional
filter. Give the proof explicitly as `tsum f L h` when it cannot be inferred. -/]
noncomputable def tprod (f : β → α) (L := unconditional β)
    (h : HasUniqueProd f L := by unique_sum) : α :=
  h.multipliable.choose

open Lean Elab Term in
/-- Infer the proof at a sum or product binder. When creating a pretty-printing pattern,
match any proof for the given family and filter. -/
elab (name := uniqueSumProof) "uniqueSumProof%" : term <= expectedType => do
  if (← read).ignoreTCFailures then elabTerm (← `(_)) expectedType
  else elabTerm (← `(by unique_sum)) expectedType

@[inherit_doc tprod]
notation3 "∏'[" L "]" (...)", "r:67:(scoped f => tprod f L uniqueSumProof%) => r
@[inherit_doc tsum]
notation3 "∑'[" L "]" (...)", "r:67:(scoped f => tsum f L uniqueSumProof%) => r

-- see note [operator precedence of big operators]
@[inherit_doc tprod]
notation3 "∏' "(...)", "r:67:(scoped f => tprod f (unconditional _) uniqueSumProof%) => r
@[inherit_doc tsum]
notation3 "∑' "(...)", "r:67:(scoped f => tsum f (unconditional _) uniqueSumProof%) => r

@[to_additive]
theorem HasUniqueProd.hasProd (h : HasUniqueProd f L) : HasProd f (tprod f L h) L :=
  h.multipliable.choose_spec

@[to_additive]
theorem HasUniqueProd.tprod_eq (h : HasUniqueProd f L) (ha : HasProd f a L) :
    tprod f L h = a :=
  h.unique h.hasProd ha

@[to_additive]
theorem HasUniqueProd.hasProd_iff (h : HasUniqueProd f L) :
    HasProd f a L ↔ tprod f L h = a :=
  ⟨h.tprod_eq, fun he ↦ he ▸ h.hasProd⟩

@[to_additive]
theorem HasUniqueProd.tprod_eq_of_filter_le {K : SummationFilter β} (h : HasUniqueProd f L)
    (hk : HasUniqueProd f K) (hle : K.filter ≤ L.filter) :
    tprod f K hk = tprod f L h :=
  hk.tprod_eq (h.hasProd.mono_left hle)

variable [T2Space α] [L.NeBot]

@[to_additive]
theorem Multipliable.hasProd (h : Multipliable f L) : HasProd f (tprod f L h.hasUniqueProd) L :=
  h.hasUniqueProd.hasProd

@[to_additive]
theorem HasProd.tprod_eq (ha : HasProd f a L) : tprod f L ha.hasUniqueProd = a :=
  ha.hasUniqueProd.tprod_eq ha

@[to_additive]
theorem Multipliable.hasProd_iff (h : Multipliable f L) :
    HasProd f a L ↔ tprod f L h.hasUniqueProd = a :=
  h.hasUniqueProd.hasProd_iff

@[to_additive]
theorem tprod_eq_of_filter_le {L₁ L₂ : SummationFilter β} [L₁.NeBot]
    (h : L₁.filter ≤ L₂.filter) (hf : Multipliable f L₂) :
    have : L₂.NeBot := ⟨Filter.NeBot.mono inferInstance h⟩
    tprod f L₁ (hf.mono_filter h).hasUniqueProd = tprod f L₂ hf.hasUniqueProd := by
  intro h₂
  exact hf.hasUniqueProd.tprod_eq_of_filter_le (hf.mono_filter h).hasUniqueProd h

@[to_additive]
theorem tprod_eq_of_multipliable_unconditional [L.LeAtTop] (hf : Multipliable f) :
    tprod f L (hf.mono_filter L.le_atTop).hasUniqueProd =
      tprod f (unconditional _) hf.hasUniqueProd :=
  tprod_eq_of_filter_le L.le_atTop hf

end Values
