/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.SigmaAlgebra.Pi
public import Mathlib.Probability.Independence.ConditionalEventCongr
public import Mathlib.Probability.Notation

/-!
# Conditional Independence

We define conditional independence of sets/σ-algebras/functions with respect to a σ-algebra.

The event class `condEventProb` is defined when there is a unique almost everywhere
bounded conditional probability density. It integrates to the mass of the event on every
conditioning set. See `Mathlib.Probability.Independence.ConditionalEventLocalizable` for
the finite-cut criterion on a localizable trim.

Each test requires the classes of all its events and their intersection. For an indexed
family this includes the empty intersection. The identity holds almost everywhere for
each test separately. A σ-finite trim supplies all domains for null-measurable events.
For finite measures the class agrees with the conditional expectation of the indicator,
so the version and germ characterizations below apply on every measurable space.


## Main definitions

We provide four definitions of conditional independence:
* `iCondIndepSets`: conditional independence of a family of sets of sets `pi : ι → Set (Set Ω)`.
  This is meant to be used with π-systems.
* `iCondIndep`: conditional independence of a family of σ-algebras `m : ι → SigmaAlgebra Ω`,
* `iCondIndepSet`: conditional independence of a family of sets `s : ι → Set Ω`,
* `iCondIndepFun`: conditional independence of a family of functions. For measurable spaces
  `m : Π (i : ι), SigmaAlgebra (β i)`, we consider functions `f : Π (i : ι), Ω → β i`.

Additionally, we provide four corresponding statements for two σ-algebras (resp. sets of sets,
sets, functions) instead of a family. These properties are denoted by the same names as for a
family, but without the starting `i`, for example `CondIndepFun` is the version of `iCondIndepFun`
for two functions.

## Main statements

* `ProbabilityTheory.iCondIndepSets.iCondIndep`: if π-systems are conditionally independent as sets
  of sets, then the σ-algebras they generate are conditionally independent.
* `ProbabilityTheory.CondIndepSets.condIndep`: variant with two π-systems.
* `ProbabilityTheory.condIndep_iff_condExp`, `ProbabilityTheory.iCondIndep_iff_condExp`: the
  characterizations through conditional probabilities as germs,
  `μ⟦t₁ ∩ t₂ | m'⟧ = μ⟦t₁ | m'⟧ * μ⟦t₂ | m'⟧` and `μ⟦⋂ i ∈ s, f i | m'⟧ = ∏ i : s, μ⟦f i | m'⟧`.
  The corresponding statements without the suffix `_condExp`, such as
  `ProbabilityTheory.condIndep_iff`, state them with versions.

## Notation

* `X ⟂ᵢ[Z, hZ; μ] Y` for `CondIndepFun (SigmaAlgebra.comap Z inferInstance) hZ.comap_le X Y μ`,
  independence of `X` and `Y` given `Z`.
* `X ⟂ᵢ[Z, hZ] Y` for the cases of `μ = volume`.

These notations are scoped in the `ProbabilityTheory` namespace.

## Implementation notes

The definitions use event classes independently of the kernel
`ProbabilityTheory.condExpKernel μ hm'`, which is defined only when the joint law of `(ω, ω)` has a
unique conditional kernel. Uniqueness can fail for a probability measure: on an uncountable type
with the countable-cocountable σ-algebra and the measure that is one on cocountable sets, given the
whole σ-algebra, both the Dirac kernel and the constant kernel of that measure disintegrate the
joint law, since both give a rectangle `A ×ˢ B` the mass `μ (A ∩ B) = μ A * μ B`, and they differ at
every point (`Counterexamples/CondExpKernelCocountable.lean`). The π-system lemmas are therefore
proved with conditional probabilities of disjoint sets. These sum almost everywhere to any version
for their union (`MeasureTheory.IsCondExp.indicator_iUnion`). The
characterizations through the kernel, which hold under the class of the joint law, and those
through the conditional distributions given a random variable, which need only the classes of the
joint laws they involve, are in `Mathlib.Probability.Independence.ConditionalKernel`.

-/

set_option linter.style.longFile 1900

@[expose] public section

open MeasureTheory SigmaAlgebra Filter

open scoped MeasureTheory ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*}

/-! ### Versions of conditional probabilities

For a finite measure, the indicator `t.indicator fun _ ↦ (1 : ℝ)` of a null-measurable set `t` is
integrable, so it has versions of its conditional expectation given a sub-σ-algebra `m'`, and any
two agree almost everywhere. A product of versions for some sets is therefore a version for another
set exactly when the corresponding identity of conditional probabilities holds as germs.

Versions are additive on differences, complements, and countable disjoint unions of null-measurable
sets (`MeasureTheory.IsCondExp.indicator_sdiff`, `MeasureTheory.IsCondExp.indicator_compl_one`,
`MeasureTheory.IsCondExp.indicator_iUnion`), and `0` is a version for `∅`
(`MeasureTheory.isCondExp_indicator_empty`). For a fixed null-measurable set `t` with a version
`gt`, the sets `u` such that `gt * gu` is a version for `t ∩ u` for every version `gu` for `u`
therefore contain `∅` and are closed under complements and countable disjoint unions, so this
property extends from a π-system to the σ-algebra it generates. -/

section CondProb

variable {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private lemma nullMeasurableSet_of_mem_generateFrom {C : Set (Set Ω)}
    (hC : ∀ s ∈ C, NullMeasurableSet s μ) {s : Set Ω} (hs : s ∈ generateFrom C) :
    NullMeasurableSet s μ := by
  induction hs using generateFrom_induction with
  | basic t ht => exact hC t ht
  | empty => exact .empty
  | compl t _ ht => exact ht.compl
  | iUnion f _ hf => exact .iUnion hf

/-- The indicator of a null-measurable set is integrable for a finite measure. -/
private lemma integrable_indicator_one {t : Set Ω} (ht : NullMeasurableSet t μ) :
    Integrable (t.indicator fun _ ↦ (1 : ℝ)) μ :=
  (integrable_const 1).indicator₀ ht

/-- A null-measurable set has a version of its conditional probability given a sub-σ-algebra. -/
lemma exists_isCondExp_indicator (hm' : m' ≤ mΩ) {t : Set Ω}
    (ht : NullMeasurableSet t μ) : ∃ g : Ω → ℝ, IsCondExp m' μ (t.indicator fun _ ↦ (1 : ℝ)) g :=
  (HasUniqueCondExp.of_integrable hm' (integrable_indicator_one ht)).exists_isCondExp

/-- For null-measurable sets `t`, `t₁` and `t₂`, the product of any versions of the conditional
probabilities of `t₁` and `t₂` is a version of that of `t` if and only if
`μ⟦t | m'⟧ = μ⟦t₁ | m'⟧ * μ⟦t₂ | m'⟧`. -/
lemma forall_isCondExp_mul_iff (hm' : m' ≤ mΩ) {t t₁ t₂ : Set Ω}
    (ht : NullMeasurableSet t μ) (ht₁ : NullMeasurableSet t₁ μ) (ht₂ : NullMeasurableSet t₂ μ) :
    (∀ ⦃g₁ g₂ : Ω → ℝ⦄, IsCondExp m' μ (t₁.indicator fun _ ↦ (1 : ℝ)) g₁ →
      IsCondExp m' μ (t₂.indicator fun _ ↦ (1 : ℝ)) g₂ →
        IsCondExp m' μ (t.indicator fun _ ↦ (1 : ℝ)) (g₁ * g₂)) ↔
      μ⟦t | m'⟧ = μ⟦t₁ | m'⟧ * μ⟦t₂ | m'⟧ := by
  obtain ⟨g₁, hg₁⟩ := exists_isCondExp_indicator hm' ht₁
  obtain ⟨g₂, hg₂⟩ := exists_isCondExp_indicator hm' ht₂
  rw [hg₁.condExp_eq _, hg₂.condExp_eq _, ← Germ.coe_mul]
  refine ⟨fun h ↦ (h hg₁ hg₂).condExp_eq _, fun h g₁' g₂' hg₁' hg₂' ↦ ?_⟩
  exact ((condExp_eq_coe_iff _).mp h).congr_right
    ((hg₁.ae_eq hm' (integrable_indicator_one ht₁) hg₁').mul
      (hg₂.ae_eq hm' (integrable_indicator_one ht₂) hg₂'))

/-- For a null-measurable set `t` and null-measurable sets `f i`, `i ∈ s`, the product of any
versions of the conditional probabilities of the sets `f i` is a version of that of `t` if and only
if `μ⟦t | m'⟧ = ∏ i : s, μ⟦f i | m'⟧`. -/
lemma forall_isCondExp_prod_iff (hm' : m' ≤ mΩ) {s : Finset ι} {f : ι → Set Ω}
    {t : Set Ω} (ht : NullMeasurableSet t μ) (hf : ∀ i ∈ s, NullMeasurableSet (f i) μ) :
    (∀ ⦃g : ι → Ω → ℝ⦄, (∀ i ∈ s, IsCondExp m' μ ((f i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
      IsCondExp m' μ (t.indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ s, g i)) ↔
      μ⟦t | m'⟧ = ∏ i : s, haveI := hf i i.2; μ⟦f i | m'⟧ := by
  choose! g hg using fun i (hi : i ∈ s) ↦ exists_isCondExp_indicator hm' (hf i hi)
  have h_prod : (∏ i : s, haveI := hf i i.2; μ⟦f i | m'⟧) =
      ((∏ i ∈ s, g i : Ω → ℝ) : (ae μ).Germ ℝ) := by
    rw [← Finset.prod_coe_sort s g]
    calc (∏ i : s, haveI := hf i i.2; μ⟦f i | m'⟧)
      _ = ∏ i : s, ((g i : Ω → ℝ) : (ae μ).Germ ℝ) :=
        Finset.prod_congr rfl fun i _ ↦ (hg i i.2).condExp_eq _
      _ = ((∏ i : s, g i : Ω → ℝ) : (ae μ).Germ ℝ) :=
        (map_prod (Germ.coeMulHom (ae μ)) (fun i : s ↦ g i) Finset.univ).symm
  rw [h_prod]
  refine ⟨fun h ↦ (h hg).condExp_eq _, fun h g' hg' ↦ ?_⟩
  exact ((condExp_eq_coe_iff _).mp h).congr_right (eventuallyEq_prod fun i hi ↦
    (hg i hi).ae_eq hm' (integrable_indicator_one (hf i hi)) (hg' i hi))

/-- The variant of `forall_isCondExp_prod_iff` for a family of null-measurable sets. -/
private lemma forall_isCondExp_prod_iff' (hm' : m' ≤ mΩ) {s : Finset ι} {f : ι → Set Ω}
    {t : Set Ω} (ht : NullMeasurableSet t μ) (hf : ∀ i, NullMeasurableSet (f i) μ) :
    (∀ ⦃g : ι → Ω → ℝ⦄, (∀ i ∈ s, IsCondExp m' μ ((f i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
      IsCondExp m' μ (t.indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ s, g i)) ↔
      μ⟦t | m'⟧ = ∏ i ∈ s, haveI := hf i; μ⟦f i | m'⟧ := by
  rw [forall_isCondExp_prod_iff hm' ht fun i _ ↦ hf i,
    Finset.prod_coe_sort s fun i ↦ haveI := hf i; μ⟦f i | m'⟧]

/-- For a null-measurable set `t` with a version `gt` of its conditional probability, if the product
of `gt` with every version of the conditional probability of a set of a π-system `p` of
null-measurable sets is a version of that of the intersection, then the same holds for the sets of
the σ-algebra generated by `p`: those sets contain `∅` and are closed under complements and
countable disjoint unions. -/
private lemma isCondExp_inter_of_mem_generateFrom (hm' : m' ≤ mΩ) {p : Set (Set Ω)}
    (hp : IsPiSystem p) (hpμ : ∀ u ∈ p, NullMeasurableSet u μ) {t : Set Ω}
    (ht : NullMeasurableSet t μ) {gt : Ω → ℝ}
    (hgt : IsCondExp m' μ (t.indicator fun _ ↦ (1 : ℝ)) gt)
    (h : ∀ u ∈ p, ∀ ⦃gu : Ω → ℝ⦄, IsCondExp m' μ (u.indicator fun _ ↦ (1 : ℝ)) gu →
      IsCondExp m' μ ((t ∩ u).indicator fun _ ↦ (1 : ℝ)) (gt * gu))
    {u : Set Ω} (hu : u ∈ generateFrom p) {gu : Ω → ℝ}
    (hgu : IsCondExp m' μ (u.indicator fun _ ↦ (1 : ℝ)) gu) :
    IsCondExp m' μ ((t ∩ u).indicator fun _ ↦ (1 : ℝ)) (gt * gu) := by
  have hgen : ∀ v ∈ generateFrom p, NullMeasurableSet v μ := fun v hv ↦
    nullMeasurableSet_of_mem_generateFrom hpμ hv
  induction u, hu using induction_on_inter rfl hp generalizing gu with
  | empty =>
    have h0 : gu =ᵐ[μ] 0 := hgu.ae_eq hm' (integrable_indicator_one .empty)
      isCondExp_indicator_empty
    rw [Set.inter_empty]
    refine isCondExp_indicator_empty.congr_right ?_
    filter_upwards [h0] with ω hω
    simp [hω]
  | basic v hv => exact h v hv hgu
  | compl v hv ihv =>
    have hv' := hgen v hv
    obtain ⟨gv, hgv⟩ := exists_isCondExp_indicator hm' hv'
    have h_compl : gu =ᵐ[μ] 1 - gv :=
      hgu.ae_eq hm' (integrable_indicator_one hv'.compl)
        (hgv.indicator_compl_one hv' (measure_ne_top μ _))
    rw [show t ∩ vᶜ = t \ (t ∩ v) by rw [Set.sdiff_self_inter, Set.sdiff_eq]]
    refine (hgt.indicator_sdiff (ihv hgv) Set.inter_subset_left
      (.inl (integrable_indicator_one ht))).congr_right ?_
    filter_upwards [h_compl] with ω hω
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply] at hω ⊢
    rw [hω]
    ring
  | iUnion f hfd hfm ihf =>
    have hf' : ∀ i, NullMeasurableSet (f i) μ := fun i ↦ hgen _ (hfm i)
    choose gf hgf using fun i ↦ exists_isCondExp_indicator hm' (hf' i)
    have hsum := IsCondExp.indicator_iUnion hm' hgf hf' hfd (integrable_const 1).integrableOn hgu
    rw [Set.inter_iUnion]
    obtain ⟨v, hv⟩ := exists_isCondExp_indicator hm' (.iUnion fun i ↦ ht.inter (hf' i))
    refine hv.congr_right ?_
    have hvsum := IsCondExp.indicator_iUnion hm' (fun i ↦ ihf i (hgf i)) (fun i ↦ ht.inter (hf' i))
      (hfd.mono fun i j h ↦ (h.inter_left' t).inter_right' t)
      (integrable_const 1).integrableOn hv
    filter_upwards [hsum, hvsum] with ω hω hvω
    exact hvω.unique (hω.mul_left _)

end CondProb

section Definitions

/-- Conditional independence tests the unique event probability classes of every factor
and every finite intersection, including the empty one. Each equality has its own null set. -/
structure iCondIndepSets (m' : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)
    (π : ι → Set (Set Ω)) (μ : Measure Ω := by volume_tac) : Prop where
  /-- Every event in every family has a conditional probability. -/
  domain : ∀ i, ∀ s ∈ π i, HasCondEventProb m' μ s
  /-- The conditional probability of the intersection exists and factors. -/
  factorization : ∀ (S : Finset ι) {f : ι → Set Ω} (hf : ∀ i ∈ S, f i ∈ π i),
    ∃ h : HasCondEventProb m' μ (⋂ i ∈ S, f i),
      condEventProb h = ∏ i : S, condEventProb (domain i _ (hf i i.2))

/-- Two families are conditionally independent when each event has a unique conditional
probability class, and the class for each intersection exists and is the product. -/
structure CondIndepSets (m' : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)
    (s1 s2 : Set (Set Ω)) (μ : Measure Ω := by volume_tac) : Prop where
  /-- Every event in the first family has a conditional probability. -/
  domain_left : ∀ s ∈ s1, HasCondEventProb m' μ s
  /-- Every event in the second family has a conditional probability. -/
  domain_right : ∀ s ∈ s2, HasCondEventProb m' μ s
  /-- The conditional probability of each intersection exists and factors. -/
  factorization : ∀ a b (ha : a ∈ s1) (hb : b ∈ s2),
    ∃ h : HasCondEventProb m' μ (a ∩ b),
      condEventProb h = condEventProb (domain_left a ha) * condEventProb (domain_right b hb)

section
variable {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}
  {π : ι → Set (Set Ω)} {s₁ s₂ : Set (Set Ω)}

lemma iCondIndepSets.nullMeasurableSet (h : iCondIndepSets m' hm' π μ)
    (i) (a) (ha : a ∈ π i) : NullMeasurableSet a μ :=
  (h.domain i a ha).nullMeasurableSet

lemma CondIndepSets.nullMeasurableSet_left (h : CondIndepSets m' hm' s₁ s₂ μ)
    (a) (ha : a ∈ s₁) : NullMeasurableSet a μ :=
  (h.domain_left a ha).nullMeasurableSet

lemma CondIndepSets.nullMeasurableSet_right (h : CondIndepSets m' hm' s₁ s₂ μ)
    (b) (hb : b ∈ s₂) : NullMeasurableSet b μ :=
  (h.domain_right b hb).nullMeasurableSet

/-- Given the exact event domains, the binary test is equality of germs. -/
lemma condIndepSets_iff_condEventProb
    (ha : ∀ a ∈ s₁, HasCondEventProb m' μ a) (hb : ∀ b ∈ s₂, HasCondEventProb m' μ b)
    (hi : ∀ a b, a ∈ s₁ → b ∈ s₂ → HasCondEventProb m' μ (a ∩ b)) :
    CondIndepSets m' hm' s₁ s₂ μ ↔ ∀ a b (u : a ∈ s₁) (v : b ∈ s₂),
      condEventProb (hi a b u v) = condEventProb (ha a u) * condEventProb (hb b v) :=
  ⟨fun h a b u v ↦ (h.factorization a b u v).choose_spec,
    fun h ↦ ⟨ha, hb, fun a b u v ↦ ⟨hi a b u v, h a b u v⟩⟩⟩

/-- Given the exact event domains, the indexed test is equality of germs. -/
lemma iCondIndepSets_iff_condEventProb (ha : ∀ i, ∀ a ∈ π i, HasCondEventProb m' μ a)
    (hi : ∀ (S : Finset ι) {f : ι → Set Ω}, (∀ i ∈ S, f i ∈ π i) →
      HasCondEventProb m' μ (⋂ i ∈ S, f i)) :
    iCondIndepSets m' hm' π μ ↔ ∀ (S : Finset ι) {f : ι → Set Ω} (hf : ∀ i ∈ S, f i ∈ π i),
      condEventProb (hi S hf) = ∏ i : S, condEventProb (ha i _ (hf i i.2)) :=
  ⟨fun h S _ hf ↦ (h.factorization S hf).choose_spec,
    fun h ↦ ⟨ha, fun S _ hf ↦ ⟨hi S hf, h S hf⟩⟩⟩

variable [IsFiniteMeasure μ]

/-- On finite measures the binary class test recovers the indicator version identity. -/
lemma CondIndepSets.isCondExp_inter (h : CondIndepSets m' hm' s₁ s₂ μ)
    (a b) (u : a ∈ s₁) (v : b ∈ s₂) :
    ∀ ⦃g₁ g₂ : Ω → ℝ⦄, IsCondExp m' μ (a.indicator fun _ ↦ (1 : ℝ)) g₁ →
      IsCondExp m' μ (b.indicator fun _ ↦ (1 : ℝ)) g₂ →
        IsCondExp m' μ ((a ∩ b).indicator fun _ ↦ (1 : ℝ)) (g₁ * g₂) := by
  obtain ⟨hi, he⟩ := h.factorization a b u v
  apply (forall_isCondExp_mul_iff hm' hi.nullMeasurableSet
    (h.nullMeasurableSet_left a u) (h.nullMeasurableSet_right b v)).2
  simpa only [condEventProb_eq_condExp] using he

/-- On finite measures the finite product test recovers the indicator version identity. -/
lemma iCondIndepSets.isCondExp_biInter (h : iCondIndepSets m' hm' π μ)
    (S : Finset ι) {f : ι → Set Ω} (hf : ∀ i ∈ S, f i ∈ π i) :
    ∀ ⦃g : ι → Ω → ℝ⦄, (∀ i ∈ S, IsCondExp m' μ ((f i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
      IsCondExp m' μ ((⋂ i ∈ S, f i).indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ S, g i) := by
  obtain ⟨hi, he⟩ := h.factorization S hf
  apply (forall_isCondExp_prod_iff hm' hi.nullMeasurableSet
    fun i u ↦ h.nullMeasurableSet i _ (hf i u)).2
  simpa only [condEventProb_eq_condExp] using he

/-- A finite measure supplies the domains for the binary indicator test. -/
theorem CondIndepSets.of_forall_isCondExp
    (ha : ∀ a ∈ s₁, NullMeasurableSet a μ) (hb : ∀ b ∈ s₂, NullMeasurableSet b μ)
    (h : ∀ a b, a ∈ s₁ → b ∈ s₂ → ∀ ⦃g₁ g₂ : Ω → ℝ⦄,
      IsCondExp m' μ (a.indicator fun _ ↦ (1 : ℝ)) g₁ →
      IsCondExp m' μ (b.indicator fun _ ↦ (1 : ℝ)) g₂ →
        IsCondExp m' μ ((a ∩ b).indicator fun _ ↦ (1 : ℝ)) (g₁ * g₂)) :
    CondIndepSets m' hm' s₁ s₂ μ := by
  refine ⟨fun a u ↦ .of_sigmaFinite hm' (ha a u), fun b v ↦ .of_sigmaFinite hm' (hb b v),
    fun a b u v ↦ ⟨.of_sigmaFinite hm' ((ha a u).inter (hb b v)), ?_⟩⟩
  simp only [condEventProb_eq_condExp]
  exact (forall_isCondExp_mul_iff hm' ((ha a u).inter (hb b v)) (ha a u) (hb b v)).1
    (h a b u v)

/-- A finite measure supplies the domains for the indexed indicator test. -/
theorem iCondIndepSets.of_forall_isCondExp (ha : ∀ i, ∀ a ∈ π i, NullMeasurableSet a μ)
    (h : ∀ (S : Finset ι) {f : ι → Set Ω}, (∀ i ∈ S, f i ∈ π i) →
      ∀ ⦃g : ι → Ω → ℝ⦄, (∀ i ∈ S, IsCondExp m' μ ((f i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
        IsCondExp m' μ ((⋂ i ∈ S, f i).indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ S, g i)) :
    iCondIndepSets m' hm' π μ := by
  refine ⟨fun i a u ↦ .of_sigmaFinite hm' (ha i a u), fun S f hf ↦ ?_⟩
  have hi : NullMeasurableSet (⋂ i ∈ S, f i) μ :=
    .biInter S.countable_toSet fun i u ↦ ha i _ (hf i u)
  refine ⟨.of_sigmaFinite hm' hi, ?_⟩
  simp only [condEventProb_eq_condExp]
  exact (forall_isCondExp_prod_iff hm' hi (fun i u ↦ ha i _ (hf i u))).1 (h S hf)

end

section

variable (m' : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)

/-- Conditional independence of σ-algebras tests the events of each σ-algebra and
their finite intersections using `iCondIndepSets`. -/
def iCondIndep (m : ι → SigmaAlgebra Ω)
    (μ : @Measure Ω mΩ := by volume_tac) : Prop :=
  iCondIndepSets m' hm' (fun x ↦ (m x : Set (Set Ω))) μ

end

/-- Conditional independence of two σ-algebras tests their events using `CondIndepSets`. -/
def CondIndep (m' m₁ m₂ : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)
    (μ : Measure Ω := by volume_tac) : Prop :=
  CondIndepSets m' hm' (m₁ : Set (Set Ω)) (m₂ : Set (Set Ω)) μ

section

variable (m' : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)

/-- A family of sets is conditionally independent if the family of σ-algebras they generate is
conditionally independent. For a set `s`, the generated σ-algebra has measurable sets
`∅, s, sᶜ, univ`.
See `ProbabilityTheory.iCondIndepSet_iff_condExp`. -/
def iCondIndepSet (s : ι → Set Ω) (μ : Measure Ω := by volume_tac) : Prop :=
  iCondIndep m' hm' (fun i ↦ generateFrom {s i}) μ

/-- Two sets are conditionally independent if the two σ-algebras they generate are conditionally
independent. For a set `s`, the generated σ-algebra has measurable sets `∅, s, sᶜ, univ`.
See `ProbabilityTheory.condIndepSet_iff_condExp`. -/
def CondIndepSet (s t : Set Ω) (μ : Measure Ω := by volume_tac) : Prop :=
  CondIndep m' (generateFrom {s}) (generateFrom {t}) hm' μ

/-- A family of functions defined on the same space `Ω` and taking values in possibly different
spaces, each with a σ-algebra, is conditionally independent if the family of σ-algebras they
generate on `Ω` is conditionally independent. For a function `g` with codomain having σ-algebra
`m`, the generated σ-algebra is `m.comap g`.
See `ProbabilityTheory.iCondIndepFun_iff_condExp_inter_preimage_eq_mul`. -/
def iCondIndepFun {β : ι → Type*} [m : ∀ x : ι, SigmaAlgebra (β x)]
    (f : ∀ x : ι, Ω → β x) (μ : Measure Ω := by volume_tac) : Prop :=
  iCondIndep m' hm' (fun x ↦ SigmaAlgebra.comap (f x) (m x)) μ

/-- Two functions are conditionally independent if the two σ-algebras they generate are
conditionally independent. For a function `f` with codomain having σ-algebra `m`, the generated
σ-algebra is `m.comap f`.
See `ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul`.
We use the notation `X ⟂ᵢ[Z, hZ; μ] Y` to write that `X` and `Y` are conditionally independent
given (the σ-algebra generated by) `Z` (scoped in `ProbabilityTheory`). -/
def CondIndepFun {β γ : Type*} [SigmaAlgebra β] [SigmaAlgebra γ]
    (f : Ω → β) (g : Ω → γ) (μ : Measure Ω := by volume_tac) : Prop :=
  CondIndep m' (SigmaAlgebra.comap f inferInstance) (SigmaAlgebra.comap g inferInstance) hm' μ

end

end Definitions

@[inherit_doc ProbabilityTheory.CondIndepFun]
scoped[ProbabilityTheory] notation3 X:50 " ⟂ᵢ[" Z ", " hZ "; " μ "] " Y:50 =>
  ProbabilityTheory.CondIndepFun (SigmaAlgebra.comap Z inferInstance) (Measurable.comap_le hZ)
  X Y μ

@[inherit_doc ProbabilityTheory.CondIndepFun]
scoped[ProbabilityTheory] notation3 X:50 " ⟂ᵢ[" Z ", " hZ "] " Y:50 =>
  ProbabilityTheory.CondIndepFun (SigmaAlgebra.comap Z inferInstance) (Measurable.comap_le hZ)
  X Y volume

/-! ### The sets are null-measurable

Conditional independence carries the null-measurability of the sets whose conditional probabilities
it compares. -/

section Domain

variable {m' m₁ m₂ : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}

lemma iCondIndep.nullMeasurableSet {m : ι → SigmaAlgebra Ω} (h : iCondIndep m' hm' m μ) :
    ∀ i, ∀ s ∈ m i, NullMeasurableSet s μ :=
  iCondIndepSets.nullMeasurableSet h

/-- The sets of the σ-algebra generated by the σ-algebras of a conditionally independent family
are null-measurable. -/
lemma iCondIndep.nullMeasurableSet_iSup {m : ι → SigmaAlgebra Ω} (h : iCondIndep m' hm' m μ)
    {s : Set Ω} (hs : s ∈ ⨆ i, m i) : NullMeasurableSet s μ :=
  nullMeasurableSet_of_mem_generateFrom (fun t ht ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact h.nullMeasurableSet i t hi) (SigmaAlgebra.mem_iSup_iff.1 hs)

lemma CondIndep.nullMeasurableSet_left (h : CondIndep m' m₁ m₂ hm' μ) :
    ∀ s ∈ m₁, NullMeasurableSet s μ :=
  CondIndepSets.nullMeasurableSet_left h

lemma CondIndep.nullMeasurableSet_right (h : CondIndep m' m₁ m₂ hm' μ) :
    ∀ s ∈ m₂, NullMeasurableSet s μ :=
  CondIndepSets.nullMeasurableSet_right h

lemma iCondIndepSet.nullMeasurableSet {s : ι → Set Ω} (h : iCondIndepSet m' hm' s μ) (i : ι) :
    NullMeasurableSet (s i) μ :=
  iCondIndepSets.nullMeasurableSet h i (s i) (mem_generateFrom (Set.mem_singleton _))

lemma CondIndepSet.nullMeasurableSet_left {s t : Set Ω} (h : CondIndepSet m' hm' s t μ) :
    NullMeasurableSet s μ :=
  CondIndepSets.nullMeasurableSet_left h s (mem_generateFrom (Set.mem_singleton _))

lemma CondIndepSet.nullMeasurableSet_right {s t : Set Ω} (h : CondIndepSet m' hm' s t μ) :
    NullMeasurableSet t μ :=
  CondIndepSets.nullMeasurableSet_right h t (mem_generateFrom (Set.mem_singleton _))

lemma iCondIndepFun.nullMeasurable {β : ι → Type*} {m : ∀ i, SigmaAlgebra (β i)}
    {f : ∀ i, Ω → β i} (h : iCondIndepFun m' hm' f μ) (i : ι) : NullMeasurable (f i) μ :=
  fun _ ht ↦ iCondIndepSets.nullMeasurableSet h i _ ⟨_, ht, rfl⟩

lemma CondIndepFun.nullMeasurable_left {β γ : Type*} {mβ : SigmaAlgebra β} {mγ : SigmaAlgebra γ}
    {f : Ω → β} {g : Ω → γ} (h : CondIndepFun m' hm' f g μ) : NullMeasurable f μ :=
  fun _ ht ↦ CondIndepSets.nullMeasurableSet_left h _ ⟨_, ht, rfl⟩

lemma CondIndepFun.nullMeasurable_right {β γ : Type*} {mβ : SigmaAlgebra β}
    {mγ : SigmaAlgebra γ} {f : Ω → β} {g : Ω → γ} (h : CondIndepFun m' hm' f g μ) :
    NullMeasurable g μ :=
  fun _ ht ↦ CondIndepSets.nullMeasurableSet_right h _ ⟨_, ht, rfl⟩

/-- Binary independence tested on measurable preimages. Every event on either side
has a conditional probability, including when its partner is empty. -/
theorem condIndepFun_iff_condEventProb {β γ : Type*} [SigmaAlgebra β] [SigmaAlgebra γ]
    {f : Ω → β} {g : Ω → γ} :
    CondIndepFun m' hm' f g μ ↔
      ∃ (hf : ∀ s, MeasurableSet s → HasCondEventProb m' μ (f ⁻¹' s))
        (hg : ∀ t, MeasurableSet t → HasCondEventProb m' μ (g ⁻¹' t)),
      ∀ s t (hs : MeasurableSet s) (ht : MeasurableSet t),
        ∃ hi : HasCondEventProb m' μ (f ⁻¹' s ∩ g ⁻¹' t),
          condEventProb hi = condEventProb (hf s hs) * condEventProb (hg t ht) := by
  constructor
  · exact fun h ↦ ⟨fun s hs ↦ h.domain_left _ ⟨s, hs, rfl⟩,
      fun t ht ↦ h.domain_right _ ⟨t, ht, rfl⟩,
      fun s t hs ht ↦ h.factorization _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩⟩
  rintro ⟨hf, hg, h⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hf s hs
  · rintro _ ⟨t, ht, rfl⟩
    exact hg t ht
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact h s t hs ht

/-- Indexed independence tested on measurable preimages, including the empty product. -/
theorem iCondIndepFun_iff_condEventProb {β : ι → Type*} [m : ∀ i, SigmaAlgebra (β i)]
    {f : ∀ i, Ω → β i} :
    iCondIndepFun m' hm' f μ ↔
      ∃ hf : ∀ i, ∀ s ∈ m i, HasCondEventProb m' μ (f i ⁻¹' s),
      ∀ (S : Finset ι) {s : ∀ i, Set (β i)} (hs : ∀ i ∈ S, s i ∈ m i),
        ∃ hi : HasCondEventProb m' μ (⋂ i ∈ S, f i ⁻¹' s i),
          condEventProb hi = ∏ i : S, condEventProb (hf i _ (hs i i.2)) := by
  constructor
  · exact fun h ↦ ⟨fun i s hs ↦ h.domain i _ ⟨s, hs, rfl⟩,
      fun S s hs ↦ h.factorization S fun i u ↦ ⟨s i, hs i u, rfl⟩⟩
  rintro ⟨hf, h⟩
  refine ⟨?_, fun S t ht ↦ ?_⟩
  · rintro i _ ⟨s, hs, rfl⟩
    exact hf i s hs
  have ht' : ∀ i ∈ S, ∃ s ∈ m i, f i ⁻¹' s = t i := ht
  choose! s hs he using ht'
  obtain ⟨hi, eq⟩ := h S hs
  have e := Set.iInter₂_congr he
  refine ⟨e ▸ hi, (condEventProb_congr (Filter.EventuallyEq.of_eq e.symm)).trans
    (eq.trans ?_)⟩
  apply Finset.prod_congr rfl
  intro i _
  exact condEventProb_congr (Filter.EventuallyEq.of_eq (he i i.2))

end Domain

/-! ### One choice of versions suffices

Versions of the conditional probabilities of null-measurable sets are unique almost everywhere, so
the defining property holds for all versions as soon as it holds for some. -/

section OfIsCondExp

variable {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-- A family of sets of null-measurable sets is conditionally independent as soon as, for every
finite set of indices and sets of the family, the product of some versions of the conditional
probabilities of the sets is a version of the conditional probability of their intersection. -/
theorem iCondIndepSets.of_isCondExp {π : ι → Set (Set Ω)}
    (hπ : ∀ i, ∀ s ∈ π i, NullMeasurableSet s μ)
    (h : ∀ (s : Finset ι) {f : ι → Set Ω}, (∀ i ∈ s, f i ∈ π i) → ∃ g : ι → Ω → ℝ,
      (∀ i ∈ s, IsCondExp m' μ ((f i).indicator fun _ ↦ (1 : ℝ)) (g i)) ∧
        IsCondExp m' μ ((⋂ i ∈ s, f i).indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ s, g i)) :
    iCondIndepSets m' hm' π μ := by
  refine iCondIndepSets.of_forall_isCondExp hπ
    (fun s f hf g' hg' ↦ ?_)
  obtain ⟨g, hg, hprod⟩ := h s hf
  exact hprod.congr_right (eventuallyEq_prod fun i hi ↦
    (hg i hi).ae_eq hm' (integrable_indicator_one (hπ i _ (hf i hi))) (hg' i hi))

/-- Two sets of null-measurable sets are conditionally independent as soon as, for all sets
`t₁ ∈ s₁` and `t₂ ∈ s₂`, the product of some versions of the conditional probabilities of `t₁` and
`t₂` is a version of the conditional probability of `t₁ ∩ t₂`. -/
theorem CondIndepSets.of_isCondExp {s1 s2 : Set (Set Ω)}
    (hs1 : ∀ s ∈ s1, NullMeasurableSet s μ) (hs2 : ∀ s ∈ s2, NullMeasurableSet s μ)
    (h : ∀ t1 t2, t1 ∈ s1 → t2 ∈ s2 → ∃ g1 g2 : Ω → ℝ,
      IsCondExp m' μ (t1.indicator fun _ ↦ (1 : ℝ)) g1 ∧
        IsCondExp m' μ (t2.indicator fun _ ↦ (1 : ℝ)) g2 ∧
          IsCondExp m' μ ((t1 ∩ t2).indicator fun _ ↦ (1 : ℝ)) (g1 * g2)) :
    CondIndepSets m' hm' s1 s2 μ := by
  refine CondIndepSets.of_forall_isCondExp hs1 hs2
    (fun t1 t2 ht1 ht2 g1' g2' hg1' hg2' ↦ ?_)
  obtain ⟨g1, g2, hg1, hg2, hprod⟩ := h t1 t2 ht1 ht2
  exact hprod.congr_right ((hg1.ae_eq hm' (integrable_indicator_one (hs1 t1 ht1)) hg1').mul
    (hg2.ae_eq hm' (integrable_indicator_one (hs2 t2 ht2)) hg2'))

end OfIsCondExp

/-! ### Characterizations

Each notion is characterized with versions of the conditional probabilities, which is the
definition, and through the conditional probabilities as germs along `ae μ`, which is the textbook
statement (the lemmas with the suffix `_condExp`). The germ `μ⟦t | m'⟧` takes a proof of its
domain `HasUniqueCondExp`, which the statements derive from the null-measurability of `t`. -/

section DefinitionLemmas

section
variable (m' : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)

lemma iCondIndepSets_iff (π : ι → Set (Set Ω)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hπ : ∀ i, ∀ s ∈ π i, NullMeasurableSet s μ) :
    iCondIndepSets m' hm' π μ ↔ ∀ (s : Finset ι) {f : ι → Set Ω}, (∀ i ∈ s, f i ∈ π i) →
      ∀ ⦃g : ι → Ω → ℝ⦄, (∀ i ∈ s, IsCondExp m' μ ((f i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
        IsCondExp m' μ ((⋂ i ∈ s, f i).indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ s, g i) :=
  ⟨fun h ↦ h.isCondExp_biInter, iCondIndepSets.of_forall_isCondExp hπ⟩

/-- A family of sets of null-measurable sets is conditionally independent exactly when
`μ⟦⋂ i ∈ s, f i | m'⟧ = ∏ i : s, μ⟦f i | m'⟧` for every finite set of indices `s` and sets
`f i ∈ π i`, as germs along `ae μ`. -/
lemma iCondIndepSets_iff_condExp (π : ι → Set (Set Ω)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hπ : ∀ i, ∀ s ∈ π i, NullMeasurableSet s μ) :
    iCondIndepSets m' hm' π μ ↔ ∀ (s : Finset ι) {f : ι → Set Ω} (hf : ∀ i ∈ s, f i ∈ π i),
      haveI : NullMeasurableSet (⋂ i ∈ s, f i) μ :=
        .biInter s.countable_toSet fun i hi ↦ hπ i _ (hf i hi)
      μ⟦⋂ i ∈ s, f i | m'⟧ = ∏ i : s, haveI := hπ i _ (hf i i.2); μ⟦f i | m'⟧ := by
  rw [iCondIndepSets_iff m' hm' π μ hπ]
  exact forall_congr' fun s ↦ forall_congr' fun f ↦ forall_congr' fun hf ↦
    forall_isCondExp_prod_iff hm' (.biInter s.countable_toSet fun i hi ↦ hπ i _ (hf i hi))
      fun i hi ↦ hπ i _ (hf i hi)

lemma condIndepSets_iff (s1 s2 : Set (Set Ω)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hs1 : ∀ s ∈ s1, NullMeasurableSet s μ) (hs2 : ∀ s ∈ s2, NullMeasurableSet s μ) :
    CondIndepSets m' hm' s1 s2 μ ↔ ∀ t1 t2, t1 ∈ s1 → t2 ∈ s2 → ∀ ⦃g1 g2 : Ω → ℝ⦄,
      IsCondExp m' μ (t1.indicator fun _ ↦ (1 : ℝ)) g1 →
      IsCondExp m' μ (t2.indicator fun _ ↦ (1 : ℝ)) g2 →
        IsCondExp m' μ ((t1 ∩ t2).indicator fun _ ↦ (1 : ℝ)) (g1 * g2) :=
  ⟨fun h ↦ h.isCondExp_inter, CondIndepSets.of_forall_isCondExp hs1 hs2⟩

/-- Two sets of null-measurable sets are conditionally independent exactly when
`μ⟦t₁ ∩ t₂ | m'⟧ = μ⟦t₁ | m'⟧ * μ⟦t₂ | m'⟧` for all `t₁ ∈ s₁` and `t₂ ∈ s₂`, as germs along
`ae μ`. -/
lemma condIndepSets_iff_condExp (s1 s2 : Set (Set Ω)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hs1 : ∀ s ∈ s1, NullMeasurableSet s μ) (hs2 : ∀ s ∈ s2, NullMeasurableSet s μ) :
    CondIndepSets m' hm' s1 s2 μ ↔ ∀ t1 t2 (ht1 : t1 ∈ s1) (ht2 : t2 ∈ s2),
      haveI := hs1 t1 ht1; haveI := hs2 t2 ht2; haveI := (hs1 t1 ht1).inter (hs2 t2 ht2)
      μ⟦t1 ∩ t2 | m'⟧ = μ⟦t1 | m'⟧ * μ⟦t2 | m'⟧ := by
  rw [condIndepSets_iff m' hm' s1 s2 μ hs1 hs2]
  exact forall₄_congr fun t1 t2 ht1 ht2 ↦ forall_isCondExp_mul_iff hm'
    ((hs1 t1 ht1).inter (hs2 t2 ht2)) (hs1 t1 ht1) (hs2 t2 ht2)

lemma iCondIndepSets_singleton_iff (s : ι → Set Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hπ : ∀ i, NullMeasurableSet (s i) μ) :
    iCondIndepSets m' hm' (fun i ↦ {s i}) μ ↔ ∀ (S : Finset ι) ⦃g : ι → Ω → ℝ⦄,
      (∀ i ∈ S, IsCondExp m' μ ((s i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
        IsCondExp m' μ ((⋂ i ∈ S, s i).indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ S, g i) := by
  rw [iCondIndepSets_iff _ _ _ _ fun i t ht ↦ (Set.mem_singleton_iff.1 ht).symm ▸ hπ i]
  refine ⟨fun h S ↦ h S (f := s) fun i _ ↦ Set.mem_singleton _, fun h S f hf g hg ↦ ?_⟩
  have hfs : ∀ i ∈ S, f i = s i := fun i hi ↦ Set.mem_singleton_iff.1 (hf i hi)
  rw [Set.iInter₂_congr hfs]
  exact h S fun i hi ↦ hfs i hi ▸ hg i hi

lemma iCondIndepSets_singleton_iff_condExp (s : ι → Set Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hπ : ∀ i, NullMeasurableSet (s i) μ) :
    iCondIndepSets m' hm' (fun i ↦ {s i}) μ ↔ ∀ S : Finset ι,
      haveI : NullMeasurableSet (⋂ i ∈ S, s i) μ := .biInter S.countable_toSet fun i _ ↦ hπ i
      μ⟦⋂ i ∈ S, s i | m'⟧ = ∏ i ∈ S, haveI := hπ i; μ⟦s i | m'⟧ := by
  rw [iCondIndepSets_singleton_iff m' hm' s μ hπ]
  exact forall_congr' fun S ↦
    forall_isCondExp_prod_iff' hm' (.biInter S.countable_toSet fun i _ ↦ hπ i) hπ

theorem condIndepSets_singleton_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ) :
    CondIndepSets m' hm' {s} {t} μ ↔ ∀ ⦃g1 g2 : Ω → ℝ⦄,
      IsCondExp m' μ (s.indicator fun _ ↦ (1 : ℝ)) g1 →
      IsCondExp m' μ (t.indicator fun _ ↦ (1 : ℝ)) g2 →
        IsCondExp m' μ ((s ∩ t).indicator fun _ ↦ (1 : ℝ)) (g1 * g2) := by
  rw [condIndepSets_iff _ _ _ _ _ (fun _ h ↦ Set.mem_singleton_iff.1 h ▸ hs)
    (fun _ h ↦ Set.mem_singleton_iff.1 h ▸ ht)]
  refine ⟨fun h ↦ h s t (Set.mem_singleton s) (Set.mem_singleton t), fun h t1 t2 ht1 ht2 ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 ht1, Set.mem_singleton_iff.1 ht2]
  exact h

theorem condIndepSets_singleton_iff_condExp {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ) :
    CondIndepSets m' hm' {s} {t} μ ↔
      haveI := hs.inter ht; μ⟦s ∩ t | m'⟧ = μ⟦s | m'⟧ * μ⟦t | m'⟧ :=
  (condIndepSets_singleton_iff m' hm' hs ht).trans
    (forall_isCondExp_mul_iff hm' (hs.inter ht) hs ht)

lemma iCondIndep_iff_iCondIndepSets (m : ι → SigmaAlgebra Ω)
    (μ : @Measure Ω mΩ) :
    iCondIndep m' hm' m μ ↔ iCondIndepSets m' hm' (fun x ↦ (m x : Set (Set Ω))) μ :=
  Iff.rfl

lemma iCondIndep_iff (m : ι → SigmaAlgebra Ω) (μ : @Measure Ω mΩ) [IsFiniteMeasure μ]
    (hm : ∀ i, ∀ s ∈ m i, NullMeasurableSet s μ) :
    iCondIndep m' hm' m μ ↔ ∀ (s : Finset ι) {f : ι → Set Ω}, (∀ i ∈ s, f i ∈ m i) →
      ∀ ⦃g : ι → Ω → ℝ⦄, (∀ i ∈ s, IsCondExp m' μ ((f i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
        IsCondExp m' μ ((⋂ i ∈ s, f i).indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ s, g i) :=
  iCondIndepSets_iff m' hm' _ μ hm

/-- A family of σ-algebras of null-measurable sets is conditionally independent exactly when
`μ⟦⋂ i ∈ s, f i | m'⟧ = ∏ i : s, μ⟦f i | m'⟧` for every finite set of indices `s` and sets
`f i ∈ m i`, as germs along `ae μ`. -/
lemma iCondIndep_iff_condExp (m : ι → SigmaAlgebra Ω) (μ : @Measure Ω mΩ) [IsFiniteMeasure μ]
    (hm : ∀ i, ∀ s ∈ m i, NullMeasurableSet s μ) :
    iCondIndep m' hm' m μ ↔ ∀ (s : Finset ι) {f : ι → Set Ω} (hf : ∀ i ∈ s, f i ∈ m i),
      haveI : NullMeasurableSet (⋂ i ∈ s, f i) μ :=
        .biInter s.countable_toSet fun i hi ↦ hm i _ (hf i hi)
      μ⟦⋂ i ∈ s, f i | m'⟧ = ∏ i : s, haveI := hm i _ (hf i i.2); μ⟦f i | m'⟧ :=
  iCondIndepSets_iff_condExp m' hm' _ μ hm

end

section CondIndep

lemma condIndep_iff_condIndepSets (m' m₁ m₂ : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω}
    (hm' : m' ≤ mΩ) (μ : Measure Ω) :
    CondIndep m' m₁ m₂ hm' μ
      ↔ CondIndepSets m' hm' (m₁ : Set (Set Ω)) (m₂ : Set (Set Ω)) μ :=
  Iff.rfl

lemma condIndep_iff (m' m₁ m₂ : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ)
    (hm₂ : ∀ s ∈ m₂, NullMeasurableSet s μ) :
    CondIndep m' m₁ m₂ hm' μ ↔ ∀ t1 t2, t1 ∈ m₁ → t2 ∈ m₂ → ∀ ⦃g1 g2 : Ω → ℝ⦄,
      IsCondExp m' μ (t1.indicator fun _ ↦ (1 : ℝ)) g1 →
      IsCondExp m' μ (t2.indicator fun _ ↦ (1 : ℝ)) g2 →
        IsCondExp m' μ ((t1 ∩ t2).indicator fun _ ↦ (1 : ℝ)) (g1 * g2) :=
  condIndepSets_iff m' hm' _ _ μ hm₁ hm₂

/-- Two σ-algebras of null-measurable sets are conditionally independent exactly when
`μ⟦t₁ ∩ t₂ | m'⟧ = μ⟦t₁ | m'⟧ * μ⟦t₂ | m'⟧` for all `t₁ ∈ m₁` and `t₂ ∈ m₂`, as germs along
`ae μ`. -/
lemma condIndep_iff_condExp (m' m₁ m₂ : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ)
    (hm₂ : ∀ s ∈ m₂, NullMeasurableSet s μ) :
    CondIndep m' m₁ m₂ hm' μ ↔ ∀ t1 t2 (ht1 : t1 ∈ m₁) (ht2 : t2 ∈ m₂),
      haveI := hm₁ t1 ht1; haveI := hm₂ t2 ht2; haveI := (hm₁ t1 ht1).inter (hm₂ t2 ht2)
      μ⟦t1 ∩ t2 | m'⟧ = μ⟦t1 | m'⟧ * μ⟦t2 | m'⟧ :=
  condIndepSets_iff_condExp m' hm' _ _ μ hm₁ hm₂

end CondIndep

variable (m' : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)

lemma iCondIndepSet_iff_iCondIndep (s : ι → Set Ω) (μ : Measure Ω) :
    iCondIndepSet m' hm' s μ ↔ iCondIndep m' hm' (fun i ↦ generateFrom {s i}) μ :=
  Iff.rfl

lemma condIndepSet_iff_condIndep (s t : Set Ω) (μ : Measure Ω) :
    CondIndepSet m' hm' s t μ ↔ CondIndep m' (generateFrom {s}) (generateFrom {t}) hm' μ :=
  Iff.rfl

lemma iCondIndepFun_iff_iCondIndep {β : ι → Type*}
    (m : ∀ x : ι, SigmaAlgebra (β x)) (f : ∀ x : ι, Ω → β x)
    (μ : Measure Ω) :
    iCondIndepFun m' hm' f μ
      ↔ iCondIndep m' hm' (fun x ↦ SigmaAlgebra.comap (f x) (m x)) μ :=
  Iff.rfl

lemma iCondIndepFun_iff {β : ι → Type*}
    (m : ∀ x : ι, SigmaAlgebra (β x)) (f : ∀ x : ι, Ω → β x)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hf : ∀ i, NullMeasurable (f i) μ) :
    iCondIndepFun m' hm' f μ ↔ ∀ (s : Finset ι) {t : ι → Set Ω},
      (∀ i ∈ s, t i ∈ (m i).comap (f i)) → ∀ ⦃g : ι → Ω → ℝ⦄,
        (∀ i ∈ s, IsCondExp m' μ ((t i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
          IsCondExp m' μ ((⋂ i ∈ s, t i).indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ s, g i) :=
  iCondIndep_iff m' hm' _ μ fun i _ hs ↦ (hf i).measurable'.comap_le hs

/-- A family of null-measurable functions is conditionally independent exactly when
`μ⟦⋂ i ∈ s, t i | m'⟧ = ∏ i : s, μ⟦t i | m'⟧` for every finite set of indices `s` and sets `t i`
of the σ-algebras generated by the functions, as germs along `ae μ`. -/
lemma iCondIndepFun_iff_condExp {β : ι → Type*}
    (m : ∀ x : ι, SigmaAlgebra (β x)) (f : ∀ x : ι, Ω → β x)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hf : ∀ i, NullMeasurable (f i) μ) :
    iCondIndepFun m' hm' f μ ↔ ∀ (s : Finset ι) {t : ι → Set Ω}
      (ht : ∀ i ∈ s, t i ∈ (m i).comap (f i)),
      haveI : NullMeasurableSet (⋂ i ∈ s, t i) μ :=
        .biInter s.countable_toSet fun i hi ↦ (hf i).measurable'.comap_le (ht i hi)
      μ⟦⋂ i ∈ s, t i | m'⟧ = ∏ i : s,
        haveI : NullMeasurableSet (t i) μ := (hf i).measurable'.comap_le (ht i i.2)
        μ⟦t i | m'⟧ :=
  iCondIndep_iff_condExp m' hm' _ μ fun i _ hs ↦ (hf i).measurable'.comap_le hs

lemma condIndepFun_iff_condIndep {β γ : Type*} [mβ : SigmaAlgebra β]
    [mγ : SigmaAlgebra γ] (f : Ω → β) (g : Ω → γ) (μ : Measure Ω) :
    CondIndepFun m' hm' f g μ
      ↔ CondIndep m' (SigmaAlgebra.comap f mβ) (SigmaAlgebra.comap g mγ) hm' μ :=
  Iff.rfl

lemma condIndepFun_iff {β γ : Type*} [mβ : SigmaAlgebra β] [mγ : SigmaAlgebra γ]
    (f : Ω → β) (g : Ω → γ) (μ : Measure Ω) [IsFiniteMeasure μ] (hf : NullMeasurable f μ)
    (hg : NullMeasurable g μ) :
    CondIndepFun m' hm' f g μ ↔ ∀ t1 t2, t1 ∈ mβ.comap f → t2 ∈ mγ.comap g →
      ∀ ⦃g1 g2 : Ω → ℝ⦄, IsCondExp m' μ (t1.indicator fun _ ↦ (1 : ℝ)) g1 →
        IsCondExp m' μ (t2.indicator fun _ ↦ (1 : ℝ)) g2 →
          IsCondExp m' μ ((t1 ∩ t2).indicator fun _ ↦ (1 : ℝ)) (g1 * g2) :=
  condIndep_iff _ _ _ hm' μ (fun _ hs ↦ hf.measurable'.comap_le hs)
    (fun _ hs ↦ hg.measurable'.comap_le hs)

/-- Two null-measurable functions are conditionally independent exactly when
`μ⟦t₁ ∩ t₂ | m'⟧ = μ⟦t₁ | m'⟧ * μ⟦t₂ | m'⟧` for all sets `t₁` and `t₂` of the σ-algebras they
generate, as germs along `ae μ`. -/
lemma condIndepFun_iff_condExp {β γ : Type*} [mβ : SigmaAlgebra β] [mγ : SigmaAlgebra γ]
    (f : Ω → β) (g : Ω → γ) (μ : Measure Ω) [IsFiniteMeasure μ] (hf : NullMeasurable f μ)
    (hg : NullMeasurable g μ) :
    CondIndepFun m' hm' f g μ ↔ ∀ t1 t2 (ht1 : t1 ∈ mβ.comap f) (ht2 : t2 ∈ mγ.comap g),
      haveI : NullMeasurableSet t1 μ := hf.measurable'.comap_le ht1
      haveI : NullMeasurableSet t2 μ := hg.measurable'.comap_le ht2
      haveI : NullMeasurableSet (t1 ∩ t2) μ :=
        NullMeasurableSet.inter (hf.measurable'.comap_le ht1) (hg.measurable'.comap_le ht2)
      μ⟦t1 ∩ t2 | m'⟧ = μ⟦t1 | m'⟧ * μ⟦t2 | m'⟧ :=
  condIndep_iff_condExp _ _ _ hm' μ (fun _ hs ↦ hf.measurable'.comap_le hs)
    (fun _ hs ↦ hg.measurable'.comap_le hs)

end DefinitionLemmas

section CondIndepSets

variable {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}

@[symm]
theorem CondIndepSets.symm {s₁ s₂ : Set (Set Ω)}
    (h : CondIndepSets m' hm' s₁ s₂ μ) : CondIndepSets m' hm' s₂ s₁ μ :=
  ⟨h.domain_right, h.domain_left, fun a b ha hb ↦ by
    rw [Set.inter_comm, mul_comm]
    exact h.factorization b a hb ha⟩

theorem condIndepSets_of_condIndepSets_of_le_left {s₁ s₂ s₃ : Set (Set Ω)}
    (h_indep : CondIndepSets m' hm' s₁ s₂ μ) (h31 : s₃ ⊆ s₁) :
    CondIndepSets m' hm' s₃ s₂ μ :=
  ⟨fun s hs ↦ h_indep.domain_left s (h31 hs), h_indep.domain_right,
    fun t₁ t₂ ht₁ ht₂ ↦ h_indep.factorization t₁ t₂ (h31 ht₁) ht₂⟩

theorem condIndepSets_of_condIndepSets_of_le_right {s₁ s₂ s₃ : Set (Set Ω)}
    (h_indep : CondIndepSets m' hm' s₁ s₂ μ) (h32 : s₃ ⊆ s₂) :
    CondIndepSets m' hm' s₁ s₃ μ :=
  ⟨h_indep.domain_left, fun s hs ↦ h_indep.domain_right s (h32 hs),
    fun t₁ t₂ ht₁ ht₂ ↦ h_indep.factorization t₁ t₂ ht₁ (h32 ht₂)⟩

theorem CondIndepSets.union {s₁ s₂ s' : Set (Set Ω)}
    (h₁ : CondIndepSets m' hm' s₁ s' μ) (h₂ : CondIndepSets m' hm' s₂ s' μ) :
    CondIndepSets m' hm' (s₁ ∪ s₂) s' μ :=
  ⟨fun s hs ↦ hs.elim (h₁.domain_left s) (h₂.domain_left s),
    h₁.domain_right, fun t₁ t₂ ht₁ ht₂ ↦
      ht₁.elim (h₁.factorization t₁ t₂ · ht₂) (h₂.factorization t₁ t₂ · ht₂)⟩

@[simp]
theorem CondIndepSets.union_iff {s₁ s₂ s' : Set (Set Ω)} :
    CondIndepSets m' hm' (s₁ ∪ s₂) s' μ
      ↔ CondIndepSets m' hm' s₁ s' μ ∧ CondIndepSets m' hm' s₂ s' μ :=
  ⟨fun h ↦ ⟨condIndepSets_of_condIndepSets_of_le_left h Set.subset_union_left,
    condIndepSets_of_condIndepSets_of_le_left h Set.subset_union_right⟩, fun h ↦ h.1.union h.2⟩

/-- The conditional probability domain of the sets of `s'` is needed for an empty family. -/
theorem CondIndepSets.iUnion {s : ι → Set (Set Ω)} {s' : Set (Set Ω)}
    (hs' : ∀ t ∈ s', HasCondEventProb m' μ t) (hyp : ∀ n, CondIndepSets m' hm' (s n) s' μ) :
    CondIndepSets m' hm' (⋃ n, s n) s' μ := by
  refine ⟨fun t ht ↦ ?_, hs', fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ht
    exact (hyp n).domain_left t hn
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ht₁
    exact (hyp n).factorization t₁ t₂ hn ht₂

/-- The conditional probability domain of the sets of `s'` is needed for an empty set of indices. -/
theorem CondIndepSets.biUnion {s : ι → Set (Set Ω)} {s' : Set (Set Ω)}
    {u : Set ι} (hs' : ∀ t ∈ s', HasCondEventProb m' μ t)
    (hyp : ∀ n ∈ u, CondIndepSets m' hm' (s n) s' μ) :
    CondIndepSets m' hm' (⋃ n ∈ u, s n) s' μ := by
  refine ⟨fun t ht ↦ ?_, hs', fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  · simp_rw [Set.mem_iUnion] at ht
    obtain ⟨n, hn, ht⟩ := ht
    exact (hyp n hn).domain_left t ht
  · simp_rw [Set.mem_iUnion] at ht₁
    obtain ⟨n, hn, ht₁⟩ := ht₁
    exact (hyp n hn).factorization t₁ t₂ ht₁ ht₂

theorem CondIndepSets.inter {s₁ s' : Set (Set Ω)} (s₂ : Set (Set Ω))
    (h₁ : CondIndepSets m' hm' s₁ s' μ) :
    CondIndepSets m' hm' (s₁ ∩ s₂) s' μ :=
  condIndepSets_of_condIndepSets_of_le_left h₁ Set.inter_subset_left

theorem CondIndepSets.iInter {s : ι → Set (Set Ω)} {s' : Set (Set Ω)}
    (h : ∃ n, CondIndepSets m' hm' (s n) s' μ) :
    CondIndepSets m' hm' (⋂ n, s n) s' μ :=
  let ⟨n, hn⟩ := h
  condIndepSets_of_condIndepSets_of_le_left hn (Set.iInter_subset s n)

theorem CondIndepSets.bInter {s : ι → Set (Set Ω)} {s' : Set (Set Ω)}
    {u : Set ι} (h : ∃ n ∈ u, CondIndepSets m' hm' (s n) s' μ) :
    CondIndepSets m' hm' (⋂ n ∈ u, s n) s' μ :=
  let ⟨_, hn, h⟩ := h
  condIndepSets_of_condIndepSets_of_le_left h (Set.biInter_subset_of_mem hn)

end CondIndepSets

section CondIndep

variable {m' m₁ m₂ m₃ : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}

@[symm]
theorem CondIndep.symm (h : CondIndep m' m₁ m₂ hm' μ) : CondIndep m' m₂ m₁ hm' μ :=
  CondIndepSets.symm h

end CondIndep

/-- For finite measures, null-measurability of the sets of `m₁` suffices for this result. -/
theorem condIndep_bot_right (m₁ : SigmaAlgebra Ω) {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω}
    {hm' : m' ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ) :
    CondIndep m' m₁ ⊥ hm' μ := by
  have h_bot : ∀ t ∈ (⊥ : SigmaAlgebra Ω), t = ∅ ∨ t = Set.univ := fun t ht ↦
    SigmaAlgebra.mem_bot_iff.1 ht
  refine CondIndepSets.of_forall_isCondExp hm₁ (fun t ht ↦ ?_)
    (fun t₁ t₂ _ ht₂ g₁ g₂ hg₁ hg₂ ↦ ?_)
  · rcases h_bot t ht with rfl | rfl
    exacts [nullMeasurableSet_empty, nullMeasurableSet_univ]
  · rcases h_bot t₂ ht₂ with rfl | rfl
    · have h0 : g₂ =ᵐ[μ] 0 := hg₂.ae_eq hm' (integrable_indicator_one .empty)
        isCondExp_indicator_empty
      rw [Set.inter_empty]
      refine isCondExp_indicator_empty.congr_right ?_
      filter_upwards [h0] with ω hω
      simp [hω]
    · have h1 : g₂ =ᵐ[μ] 1 := hg₂.ae_eq hm' (integrable_indicator_one .univ)
        (isCondExp_indicator_univ 1)
      rw [Set.inter_univ]
      refine hg₁.congr_right ?_
      filter_upwards [h1] with ω hω
      simp [hω]

theorem condIndep_bot_left (m₁ : SigmaAlgebra Ω) {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω}
    {hm' : m' ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ) :
    CondIndep m' ⊥ m₁ hm' μ :=
  (condIndep_bot_right m₁ hm₁).symm

section CondIndep

variable {m' m₁ m₂ m₃ m₄ : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}
  [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem condIndep_of_condIndep_of_le_left (h_indep : CondIndep m' m₁ m₂ hm' μ) (h31 : m₃ ≤ m₁) :
    CondIndep m' m₃ m₂ hm' μ :=
  condIndepSets_of_condIndepSets_of_le_left h_indep fun _ hs ↦ h31 hs

omit [IsFiniteMeasure μ] in
theorem condIndep_of_condIndep_of_le_right (h_indep : CondIndep m' m₁ m₂ hm' μ) (h32 : m₃ ≤ m₂) :
    CondIndep m' m₁ m₃ hm' μ :=
  condIndepSets_of_condIndepSets_of_le_right h_indep fun _ hs ↦ h32 hs

omit [IsFiniteMeasure μ] in
/-- Conditional independence passes to σ-algebras whose sets are almost everywhere equal to sets of
the original ones: if `m₁` and `m₂` are conditionally independent given `m'`, so are sub-σ-algebras
`m₃` of `eventuallySigmaAlgebra m₁ (ae μ)` and `m₄` of `eventuallySigmaAlgebra m₂ (ae μ)`, since
almost everywhere equal sets have the same versions of their conditional probabilities. -/
theorem CondIndep.of_le_eventuallySigmaAlgebra (h : CondIndep m' m₁ m₂ hm' μ)
    (h₃ : m₃ ≤ eventuallySigmaAlgebra m₁ (ae μ)) (h₄ : m₄ ≤ eventuallySigmaAlgebra m₂ (ae μ)) :
    CondIndep m' m₃ m₄ hm' μ := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  · obtain ⟨s, hs, hts⟩ := h₃ ht
    exact (h.domain_left s hs).congr hts.symm
  · obtain ⟨s, hs, hts⟩ := h₄ ht
    exact (h.domain_right s hs).congr hts.symm
  obtain ⟨s₁, hs₁, h₁⟩ := h₃ ht₁
  obtain ⟨s₂, hs₂, h₂⟩ := h₄ ht₂
  obtain ⟨hi, he⟩ := h.factorization s₁ s₂ hs₁ hs₂
  refine ⟨hi.congr (h₁.inter h₂).symm, ?_⟩
  exact (condEventProb_congr (h₁.inter h₂)).trans
    (he.trans (congrArg₂ (· * ·) (condEventProb_congr h₁.symm) (condEventProb_congr h₂.symm)))

/-- A σ-algebra contained in `m'` is conditionally independent given `m'` of every σ-algebra of
null-measurable sets: the indicator of a set of `m'` is a version of its conditional probability,
and it pulls out of the conditional expectation. More generally, a σ-algebra has this property
exactly when its sets are almost everywhere equal to sets of `m'`
(`condIndep_of_le_eventuallySigmaAlgebra_left`, `condIndep_self_iff`). -/
theorem condIndep_of_le_left (hm₁ : m₁ ≤ m') (hm₂ : ∀ s ∈ m₂, NullMeasurableSet s μ) :
    CondIndep m' m₁ m₂ hm' μ := by
  have hm₁' : ∀ s ∈ m₁, NullMeasurableSet s μ := fun s hs ↦
    (measurableSet_iff_mem.2 (hm' (hm₁ hs))).nullMeasurableSet
  refine CondIndepSets.of_forall_isCondExp hm₁' hm₂
    (fun t₁ t₂ ht₁ ht₂ g₁ g₂ hg₁ hg₂ ↦ ?_)
  have h_meas : AEStronglyMeasurable[m'] (t₁.indicator fun _ ↦ (1 : ℝ)) μ :=
    (stronglyMeasurable_const.indicator (hm₁ ht₁)).aestronglyMeasurable
  have h_eq : t₁.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] g₁ :=
    (isCondExp_self h_meas).ae_eq hm' (integrable_indicator_one (hm₁' t₁ ht₁)) hg₁
  have h_int : Integrable ((t₁.indicator fun _ ↦ (1 : ℝ)) * t₂.indicator fun _ ↦ (1 : ℝ)) μ := by
    rw [show (fun _ : Ω ↦ (1 : ℝ)) = 1 from rfl, ← Set.inter_indicator_one]
    exact integrable_indicator_one ((hm₁' t₁ ht₁).inter (hm₂ t₂ ht₂))
  rw [show (fun _ : Ω ↦ (1 : ℝ)) = 1 from rfl, Set.inter_indicator_one]
  exact (hg₂.mul_left hm' h_meas h_int (integrable_indicator_one (hm₂ t₂ ht₂))).congr_right
    (h_eq.mul (EventuallyEq.refl _ _))

theorem condIndep_of_le_right (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ) (hm₂ : m₂ ≤ m') :
    CondIndep m' m₁ m₂ hm' μ :=
  (condIndep_of_le_left hm₂ hm₁).symm

/-- A σ-algebra whose sets are almost everywhere equal to sets of `m'`, that is, a sub-σ-algebra of
`eventuallySigmaAlgebra m' (ae μ)`, is conditionally independent given `m'` of every σ-algebra of
null-measurable sets. This condition is exact: a σ-algebra that is conditionally independent of
itself given `m'` satisfies it (`condIndep_self_iff`). -/
theorem condIndep_of_le_eventuallySigmaAlgebra_left
    (hm₁ : m₁ ≤ eventuallySigmaAlgebra m' (ae μ)) (hm₂ : ∀ s ∈ m₂, NullMeasurableSet s μ) :
    CondIndep m' m₁ m₂ hm' μ :=
  (condIndep_of_le_left (m₁ := m') le_rfl hm₂).of_le_eventuallySigmaAlgebra hm₁
    le_eventuallySigmaAlgebra

theorem condIndep_of_le_eventuallySigmaAlgebra_right (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ)
    (hm₂ : m₂ ≤ eventuallySigmaAlgebra m' (ae μ)) : CondIndep m' m₁ m₂ hm' μ :=
  (condIndep_of_le_eventuallySigmaAlgebra_left hm₂ hm₁).symm

omit [IsFiniteMeasure μ] in
theorem iCondIndep_of_iCondIndep_of_le {m₁ m₂ : ι → SigmaAlgebra Ω}
    (h_indep : iCondIndep m' hm' m₂ μ) (h_le : ∀ i, m₁ i ≤ m₂ i) :
    iCondIndep m' hm' m₁ μ :=
  ⟨fun i s hs ↦ h_indep.domain i s (h_le i hs), fun s _f hf ↦
    iCondIndepSets.factorization h_indep s fun i hi ↦ h_le i (hf i hi)⟩

omit [IsFiniteMeasure μ] in
/-- Conditional independence of a family passes to σ-algebras whose sets are almost everywhere
equal to sets of the original ones: if the family `m₁` is conditionally independent given `m'`, so
is every family `m₂` with `m₂ i ≤ eventuallySigmaAlgebra (m₁ i) (ae μ)` for all `i`, since almost
everywhere equal sets have the same versions of their conditional probabilities. -/
theorem iCondIndep.of_le_eventuallySigmaAlgebra {m₁ m₂ : ι → SigmaAlgebra Ω}
    (h : iCondIndep m' hm' m₁ μ) (h_le : ∀ i, m₂ i ≤ eventuallySigmaAlgebra (m₁ i) (ae μ)) :
    iCondIndep m' hm' m₂ μ := by
  refine ⟨fun i t ht ↦ ?_, fun S f hf ↦ ?_⟩
  · obtain ⟨s, hs, hts⟩ := h_le i ht
    exact (h.domain i s hs).congr hts.symm
  have hex : ∀ i ∈ S, ∃ s ∈ m₁ i, f i =ᵐ[μ] s := fun i hi ↦ h_le i (hf i hi)
  choose! k hk hfk using hex
  obtain ⟨hi, he⟩ := h.factorization S hk
  have e := S.eventuallyEqSet_iInter hfk
  refine ⟨hi.congr e.symm, (condEventProb_congr e).trans (he.trans ?_)⟩
  exact Finset.prod_congr rfl fun i _ ↦ condEventProb_congr (hfk i i.2).symm

end CondIndep

section CondIndepSet

variable {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}
  [IsFiniteMeasure μ]

theorem condIndepSet_empty_right {s : Set Ω} (hs : NullMeasurableSet s μ) :
    CondIndepSet m' hm' s ∅ μ := by
  simp only [CondIndepSet, generateFrom_singleton_empty]
  exact condIndep_bot_right _ fun t ht ↦ nullMeasurableSet_of_mem_generateFrom
    (fun _ hu ↦ (Set.mem_singleton_iff.1 hu).symm ▸ hs) ht

theorem condIndepSet_empty_left {s : Set Ω} (hs : NullMeasurableSet s μ) :
    CondIndepSet m' hm' ∅ s μ :=
  CondIndep.symm (condIndepSet_empty_right hs)

end CondIndepSet

/-! ### Deducing `CondIndep` from `iCondIndep` -/


section FromiCondIndepToCondIndep

variable {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}

theorem iCondIndepSets.condIndepSets {s : ι → Set (Set Ω)}
    (h_indep : iCondIndepSets m' hm' s μ) {i j : ι} (hij : i ≠ j) :
    CondIndepSets m' hm' (s i) (s j) μ := by
  classical
  refine ⟨h_indep.domain i, h_indep.domain j, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  have hf_m : ∀ x ∈ ({i, j} : Finset ι), (if x = i then t₁ else t₂) ∈ s x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [ite_eq_left hx, hx]
      exact ht₁
    · rw [Finset.mem_singleton.mp hx, ite_eq_right hij.symm]
      exact ht₂
  let p (x : ι) := if hx : x ∈ ({i, j} : Finset ι) then
    condEventProb (h_indep.domain x _ (hf_m x hx)) else 1
  have he : ∃ hd : HasCondEventProb m' μ
      (⋂ x ∈ ({i, j} : Finset ι), if x = i then t₁ else t₂),
      condEventProb hd = ∏ x ∈ ({i, j} : Finset ι), p x := by
    obtain ⟨hd, e⟩ := h_indep.factorization {i, j} hf_m
    refine ⟨hd, ?_⟩
    rw [e, ← Finset.prod_coe_sort {i, j} p]
    apply Finset.prod_congr rfl
    intro x _
    simp only [p, dite_eq_left x.2]
  rw [Finset.prod_pair hij] at he
  simpa [p, hij.symm] using he

theorem iCondIndep.condIndep {m : ι → SigmaAlgebra Ω}
    (h_indep : iCondIndep m' hm' m μ) {i j : ι} (hij : i ≠ j) :
    CondIndep m' (m i) (m j) hm' μ :=
  iCondIndepSets.condIndepSets h_indep hij

theorem iCondIndepFun.condIndepFun {β : ι → Type*}
    {m : ∀ x, SigmaAlgebra (β x)} {f : ∀ i, Ω → β i}
    (hf_Indep : iCondIndepFun m' hm' f μ) {i j : ι} (hij : i ≠ j) :
    CondIndepFun m' hm' (f i) (f j) μ :=
  iCondIndep.condIndep hf_Indep hij

end FromiCondIndepToCondIndep

/-!
## π-system lemma

Conditional independence of σ-algebras is equivalent to conditional independence of generating
π-systems.
-/


section FromSigmaAlgebrasToSetsOfSets

/-! ### Conditional independence of σ-algebras implies conditional independence of
  generating π-systems -/

variable {m' : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}

theorem iCondIndep.iCondIndepSets {m : ι → SigmaAlgebra Ω}
    {s : ι → Set (Set Ω)} (hms : ∀ n, m n = generateFrom (s n))
    (h_indep : iCondIndep m' hm' m μ) :
    iCondIndepSets m' hm' s μ :=
  ⟨fun i t ht ↦ h_indep.domain i t ((hms i).symm ▸ mem_generateFrom ht),
    fun S _f hfs ↦ iCondIndepSets.factorization h_indep S fun x hxS ↦
      ((hms x).symm ▸ mem_generateFrom (hfs x hxS) : _ ∈ m x)⟩

theorem CondIndep.condIndepSets {s1 s2 : Set (Set Ω)}
    (h_indep : CondIndep m' (generateFrom s1) (generateFrom s2) hm' μ) :
    CondIndepSets m' hm' s1 s2 μ :=
  ⟨fun t ht ↦ h_indep.domain_left t (mem_generateFrom ht),
    fun t ht ↦ h_indep.domain_right t (mem_generateFrom ht),
    fun t1 t2 ht1 ht2 ↦ CondIndepSets.factorization h_indep t1 t2 (mem_generateFrom ht1)
      (mem_generateFrom ht2)⟩

end FromSigmaAlgebrasToSetsOfSets

section FromPiSystemsToSigmaAlgebras

/-! ### Conditional independence of generating π-systems implies conditional independence of
  σ-algebras -/

variable {m' m₁ m₂ : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-- The σ-algebras generated by conditionally independent π-systems are conditionally independent.
The sets of the generated σ-algebras are null-measurable since those of the π-systems are. -/
theorem CondIndepSets.condIndep
    {p1 p2 : Set (Set Ω)} (hp1 : IsPiSystem p1) (hp2 : IsPiSystem p2)
    (hpm1 : m₁ = generateFrom p1) (hpm2 : m₂ = generateFrom p2)
    (hyp : CondIndepSets m' hm' p1 p2 μ) :
    CondIndep m' m₁ m₂ hm' μ := by
  subst hpm1 hpm2
  have h1 : ∀ s ∈ generateFrom p1, NullMeasurableSet s μ := fun s hs ↦
    nullMeasurableSet_of_mem_generateFrom hyp.nullMeasurableSet_left hs
  have h2 : ∀ s ∈ generateFrom p2, NullMeasurableSet s μ := fun s hs ↦
    nullMeasurableSet_of_mem_generateFrom hyp.nullMeasurableSet_right hs
  refine CondIndepSets.of_forall_isCondExp h1 h2
    (fun t1 t2 ht1 ht2 g1 g2 hg1 hg2 ↦ ?_)
  have step : ∀ u ∈ p1, ∀ ⦃gu : Ω → ℝ⦄, IsCondExp m' μ (u.indicator fun _ ↦ (1 : ℝ)) gu →
      IsCondExp m' μ ((t2 ∩ u).indicator fun _ ↦ (1 : ℝ)) (g2 * gu) := fun u hu gu hgu ↦ by
    have h := isCondExp_inter_of_mem_generateFrom hm' hp2 hyp.nullMeasurableSet_right
      (hyp.nullMeasurableSet_left u hu) hgu
      (fun v hv _ hgv ↦ hyp.isCondExp_inter u v hu hv hgu hgv) ht2 hg2
    rw [Set.inter_comm, mul_comm]
    exact h
  have h := isCondExp_inter_of_mem_generateFrom hm' hp1 hyp.nullMeasurableSet_left (h2 t2 ht2)
    hg2 step ht1 hg1
  rw [Set.inter_comm, mul_comm]
  exact h

theorem CondIndepSets.condIndep'
    {p1 p2 : Set (Set Ω)} (hp1 : IsPiSystem p1) (hp2 : IsPiSystem p2)
    (hyp : CondIndepSets m' hm' p1 p2 μ) :
    CondIndep m' (generateFrom p1) (generateFrom p2) hm' μ :=
  hyp.condIndep hp1 hp2 rfl rfl

omit [IsFiniteMeasure μ] in
theorem condIndepSets_piiUnionInter_of_disjoint {s : ι → Set (Set Ω)}
    {S T : Set ι} (h_indep : iCondIndepSets m' hm' s μ) (hST : Disjoint S T) :
    CondIndepSets m' hm' (piiUnionInter s S) (piiUnionInter s T) μ := by
  classical
  have hd (U : Set ι) : ∀ t ∈ piiUnionInter s U, HasCondEventProb m' μ t := by
    rintro _ ⟨p, -, f, hf, rfl⟩
    exact (h_indep.factorization p hf).choose
  refine ⟨hd S, hd T, ?_⟩
  rintro t₁ t₂ ⟨p, hp, f, hf, ht₁⟩ ⟨q, hq, g, hg, ht₂⟩
  have hpq : Disjoint p q := Finset.disjoint_left.mpr fun _ hi hj ↦
    Set.disjoint_left.mp hST (hp hi) (hq hj)
  let k i := if i ∈ p then f i else g i
  have hk : ∀ i ∈ p ∪ q, k i ∈ s i := by
    intro i hi
    by_cases h : i ∈ p
    · simpa only [k, ite_eq_left h] using hf i h
    · simpa only [k, ite_eq_right h] using hg i ((Finset.mem_union.mp hi).resolve_left h)
  have h₁ : t₁ = ⋂ i ∈ p, k i := ht₁.trans (Set.iInter₂_congr fun i hi ↦
    (ite_eq_left hi : k i = f i).symm)
  have h₂ : t₂ = ⋂ i ∈ q, k i := ht₂.trans (Set.iInter₂_congr fun i hi ↦
    (ite_eq_right (Finset.disjoint_right.mp hpq hi) : k i = g i).symm)
  have hu : t₁ ∩ t₂ = ⋂ i ∈ p ∪ q, k i := by
    rw [h₁, h₂]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
    exact ⟨fun h i hi ↦ hi.elim (h.1 i) (h.2 i),
      fun h ↦ ⟨fun i hi ↦ h i (.inl hi), fun i hi ↦ h i (.inr hi)⟩⟩
  let v (i : ι) := if hi : i ∈ p ∪ q then condEventProb (h_indep.domain i _ (hk i hi)) else 1
  have hprod (r : Finset ι) (hr : r ⊆ p ∪ q) (t : Set Ω) (ht : t = ⋂ i ∈ r, k i)
      (h : HasCondEventProb m' μ t) : condEventProb h = ∏ i ∈ r, v i := by
    subst t
    obtain ⟨_, he⟩ := h_indep.factorization r (fun i hi ↦ hk i (hr hi))
    rw [he, ← Finset.prod_coe_sort r v]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [v, dite_eq_left (hr i.2)]
  have hdom : HasCondEventProb m' μ (t₁ ∩ t₂) := by
    rw [hu]
    exact (h_indep.factorization _ hk).choose
  refine ⟨hdom, ?_⟩
  rw [hprod _ (Finset.subset_union_left (s₂ := q)) _ h₁,
    hprod _ (Finset.subset_union_right (s₁ := p)) _ h₂,
    hprod _ (Finset.Subset.refl _) _ hu, Finset.prod_union hpq]

theorem iCondIndepSet.condIndep_generateFrom_of_disjoint {s : ι → Set Ω}
    (hs : iCondIndepSet m' hm' s μ) (S T : Set ι) (hST : Disjoint S T) :
    CondIndep m' (generateFrom { t | ∃ n ∈ S, s n = t })
      (generateFrom { t | ∃ k ∈ T, s k = t }) hm' μ := by
  rw [← generateFrom_piiUnionInter_singleton_left, ← generateFrom_piiUnionInter_singleton_left]
  exact CondIndepSets.condIndep' (isPiSystem_piiUnionInter _ (fun k ↦ IsPiSystem.singleton _) _)
    (isPiSystem_piiUnionInter _ (fun k ↦ IsPiSystem.singleton _) _)
    (condIndepSets_piiUnionInter_of_disjoint (iCondIndep.iCondIndepSets (fun n ↦ rfl) hs) hST)

theorem condIndep_iSup_of_disjoint {m : ι → SigmaAlgebra Ω}
    (h_indep : iCondIndep m' hm' m μ) {S T : Set ι} (hST : Disjoint S T) :
    CondIndep m' (⨆ i ∈ S, m i) (⨆ i ∈ T, m i) hm' μ :=
  CondIndepSets.condIndep
    (isPiSystem_piiUnionInter _ (fun n ↦ SigmaAlgebra.isPiSystem (m n)) _)
    (isPiSystem_piiUnionInter _ (fun n ↦ SigmaAlgebra.isPiSystem (m n)) _)
    (generateFrom_piiUnionInter m S).symm (generateFrom_piiUnionInter m T).symm
    (condIndepSets_piiUnionInter_of_disjoint h_indep hST)

/-- For finite measures, null-measurability of the sets of `m₁` is needed for an empty family. -/
theorem condIndep_iSup_of_directed_le {m : ι → SigmaAlgebra Ω}
    (h_indep : ∀ i, CondIndep m' (m i) m₁ hm' μ) (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ)
    (hm : Directed (· ≤ ·) m) :
    CondIndep m' (⨆ i, m i) m₁ hm' μ := by
  let p : ι → Set (Set Ω) := fun n ↦ m n
  have hp : ∀ n, IsPiSystem (p n) := fun n ↦ SigmaAlgebra.isPiSystem (m n)
  have hp_supr_pi : IsPiSystem (⋃ n, p n) := isPiSystem_iUnion_of_directed_le p hp hm
  have h_gen' : m₁ = generateFrom (m₁ : Set (Set Ω)) := (SigmaAlgebra.generateFrom_self m₁).symm
  have h_pi_system_indep : CondIndepSets m' hm' (⋃ n, p n) m₁ μ :=
    CondIndepSets.iUnion (fun t ht ↦ .of_sigmaFinite hm' (hm₁ t ht)) h_indep
  exact CondIndepSets.condIndep hp_supr_pi (SigmaAlgebra.isPiSystem m₁)
    (SigmaAlgebra.iSup_eq_generateFrom _) h_gen' h_pi_system_indep

theorem iCondIndepSet.condIndep_generateFrom_lt [Preorder ι] {s : ι → Set Ω}
    (hs : iCondIndepSet m' hm' s μ) (i : ι) :
    CondIndep m' (generateFrom {s i}) (generateFrom { t | ∃ j < i, s j = t }) hm' μ := by
  convert!
    iCondIndepSet.condIndep_generateFrom_of_disjoint hs { i } {j | j < i}
      (Set.disjoint_singleton_left.mpr (lt_irrefl _)) using 1
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.ofPred_eq_eq_singleton']

theorem iCondIndepSet.condIndep_generateFrom_le [Preorder ι] {s : ι → Set Ω}
    (hs : iCondIndepSet m' hm' s μ) (i : ι) {k : ι} (hk : i < k) :
    CondIndep m' (generateFrom {s k}) (generateFrom { t | ∃ j ≤ i, s j = t }) hm' μ := by
  convert!
    iCondIndepSet.condIndep_generateFrom_of_disjoint hs { k } {j | j ≤ i}
      (Set.disjoint_singleton_left.mpr hk.not_ge) using 1
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.ofPred_eq_eq_singleton']

theorem iCondIndepSet.condIndep_generateFrom_le_nat {s : ℕ → Set Ω}
    (hs : iCondIndepSet m' hm' s μ) (n : ℕ) :
    CondIndep m' (generateFrom {s (n + 1)}) (generateFrom { t | ∃ k ≤ n, s k = t }) hm' μ :=
  iCondIndepSet.condIndep_generateFrom_le hs _ n.lt_succ_self

theorem condIndep_iSup_of_monotone [SemilatticeSup ι] {m : ι → SigmaAlgebra Ω}
    (h_indep : ∀ i, CondIndep m' (m i) m₁ hm' μ) (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ)
    (hm : Monotone m) :
    CondIndep m' (⨆ i, m i) m₁ hm' μ :=
  condIndep_iSup_of_directed_le h_indep hm₁ (Monotone.directed_le hm)

theorem condIndep_iSup_of_antitone [SemilatticeInf ι] {m : ι → SigmaAlgebra Ω}
    (h_indep : ∀ i, CondIndep m' (m i) m₁ hm' μ) (hm₁ : ∀ s ∈ m₁, NullMeasurableSet s μ)
    (hm : Antitone m) :
    CondIndep m' (⨆ i, m i) m₁ hm' μ :=
  condIndep_iSup_of_directed_le h_indep hm₁ hm.directed_le

omit [IsFiniteMeasure μ] in
theorem iCondIndepSets.piiUnionInter_of_notMem {π : ι → Set (Set Ω)} {a : ι} {S : Finset ι}
    (hp_ind : iCondIndepSets m' hm' π μ) (haS : a ∉ S) :
    CondIndepSets m' hm' (piiUnionInter π S) (π a) μ :=
  condIndepSets_of_condIndepSets_of_le_right
    (condIndepSets_piiUnionInter_of_disjoint hp_ind
      (show Disjoint (S : Set ι) {a} from Set.disjoint_singleton_right.mpr haS))
    (subset_piiUnionInter (Set.mem_singleton a))

/-- The σ-algebras generated by conditionally independent π-systems are conditionally independent.
-/
theorem iCondIndepSets.iCondIndep (m : ι → SigmaAlgebra Ω) (π : ι → Set (Set Ω))
    (h_pi : ∀ n, IsPiSystem (π n)) (h_generate : ∀ i, m i = generateFrom (π i))
    (h_ind : iCondIndepSets m' hm' π μ) :
    iCondIndep m' hm' m μ := by
  classical
  refine iCondIndepSets.of_forall_isCondExp
    (fun i s hs ↦ nullMeasurableSet_of_mem_generateFrom (h_ind.nullMeasurableSet i)
      ((h_generate i) ▸ hs))
    ?_
  intro s f
  induction s using Finset.induction_on with
  | empty =>
    intro _ g _
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty]
    exact isCondExp_indicator_univ 1
  | insert a S ha_notin_S h_rec =>
    intro hf_m g hg
    have hf_m_S : ∀ x ∈ S, f x ∈ m x := fun x hx ↦ hf_m x (by simp [hx])
    let p := piiUnionInter π S
    set m_p := generateFrom p with hS_eq_generate
    have h_indep : CondIndep m' m_p (m a) hm' μ :=
      CondIndepSets.condIndep (isPiSystem_piiUnionInter π h_pi S) (h_pi a) hS_eq_generate
        (h_generate a) (iCondIndepSets.piiUnionInter_of_notMem h_ind ha_notin_S)
    have h_le_p : ∀ i ∈ S, m i ≤ m_p := by
      intro n hn
      rw [hS_eq_generate, h_generate n]
      exact le_generateFrom_piiUnionInter (S : Set ι) hn
    have h_S_f : ⋂ n ∈ S, f n ∈ m_p :=
      S.measurableSet_biInter fun i hi ↦ h_le_p i hi (hf_m_S i hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha_notin_S]
    exact h_indep.symm.isCondExp_inter (f a) (⋂ n ∈ S, f n)
      (hf_m a (Finset.mem_insert_self a S)) h_S_f (hg a (Finset.mem_insert_self a S))
      (h_rec hf_m_S fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

end FromPiSystemsToSigmaAlgebras

section CondIndepSet

/-! ### Conditional independence of sets

We prove the following equivalences on `CondIndepSet`, for null-measurable sets `s, t`.
* `CondIndepSet m' hm' s t μ ↔ μ⟦s ∩ t | m'⟧ = μ⟦s | m'⟧ * μ⟦t | m'⟧`
  (`ProbabilityTheory.condIndepSet_iff_condExp`), and its form with versions
  (`ProbabilityTheory.condIndepSet_iff`),
* `CondIndepSet m' hm' s t μ ↔ CondIndepSets m' hm' {s} {t} μ`.
-/

section
variable (m' : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (hm' : m' ≤ mΩ)

theorem iCondIndepSet_iff_iCondIndepSets_singleton (s : ι → Set Ω)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    iCondIndepSet m' hm' s μ ↔ iCondIndepSets m' hm' (fun i ↦ {s i}) μ :=
  ⟨iCondIndep.iCondIndepSets fun _ ↦ rfl,
    iCondIndepSets.iCondIndep _ _ (fun _ ↦ IsPiSystem.singleton _) fun _ ↦ rfl⟩

lemma iCondIndepSet_iff (s : ι → Set Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    iCondIndepSet m' hm' s μ ↔ ∀ (S : Finset ι) ⦃g : ι → Ω → ℝ⦄,
      (∀ i ∈ S, IsCondExp m' μ ((s i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
        IsCondExp m' μ ((⋂ i ∈ S, s i).indicator fun _ ↦ (1 : ℝ)) (∏ i ∈ S, g i) := by
  rw [iCondIndepSet_iff_iCondIndepSets_singleton, iCondIndepSets_singleton_iff _ _ _ _ hs]

/-- A family of null-measurable sets is conditionally independent exactly when
`μ⟦⋂ i ∈ S, s i | m'⟧ = ∏ i ∈ S, μ⟦s i | m'⟧` for every finite set of indices `S`, as germs along
`ae μ`. -/
lemma iCondIndepSet_iff_condExp (s : ι → Set Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    iCondIndepSet m' hm' s μ ↔ ∀ S : Finset ι,
      haveI : NullMeasurableSet (⋂ i ∈ S, s i) μ := .biInter S.countable_toSet fun i _ ↦ hs i
      μ⟦⋂ i ∈ S, s i | m'⟧ = ∏ i ∈ S, haveI := hs i; μ⟦s i | m'⟧ := by
  rw [iCondIndepSet_iff_iCondIndepSets_singleton, iCondIndepSets_singleton_iff_condExp _ _ _ _ hs]

theorem condIndepSet_iff_condIndepSets_singleton {s t : Set Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    CondIndepSet m' hm' s t μ ↔ CondIndepSets m' hm' {s} {t} μ :=
  ⟨CondIndep.condIndepSets,
    fun h ↦ CondIndepSets.condIndep' (IsPiSystem.singleton s) (IsPiSystem.singleton t) h⟩

lemma condIndepSet_iff (s t : Set Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ) :
    CondIndepSet m' hm' s t μ ↔ ∀ ⦃g1 g2 : Ω → ℝ⦄,
      IsCondExp m' μ (s.indicator fun _ ↦ (1 : ℝ)) g1 →
      IsCondExp m' μ (t.indicator fun _ ↦ (1 : ℝ)) g2 →
        IsCondExp m' μ ((s ∩ t).indicator fun _ ↦ (1 : ℝ)) (g1 * g2) := by
  rw [condIndepSet_iff_condIndepSets_singleton _ _ μ, condIndepSets_singleton_iff _ _ hs ht]

/-- Two null-measurable sets `s` and `t` are conditionally independent exactly when
`μ⟦s ∩ t | m'⟧ = μ⟦s | m'⟧ * μ⟦t | m'⟧` as germs along `ae μ`. -/
lemma condIndepSet_iff_condExp (s t : Set Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ) :
    CondIndepSet m' hm' s t μ ↔
      haveI := hs.inter ht; μ⟦s ∩ t | m'⟧ = μ⟦s | m'⟧ * μ⟦t | m'⟧ := by
  rw [condIndepSet_iff_condIndepSets_singleton _ _ μ,
    condIndepSets_singleton_iff_condExp _ _ hs ht]

end

variable {m' m₁ m₂ : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ}
  {s t : Set Ω} (S T : Set (Set Ω))

theorem CondIndepSets.condIndepSet_of_mem (hs : s ∈ S) (ht : t ∈ T)
    (μ : Measure Ω) [IsFiniteMeasure μ] (h_indep : CondIndepSets m' hm' S T μ) :
    CondIndepSet m' hm' s t μ :=
  (condIndepSet_iff_condIndepSets_singleton m' hm' μ).2
    (condIndepSets_of_condIndepSets_of_le_right
      (condIndepSets_of_condIndepSets_of_le_left h_indep (Set.singleton_subset_iff.2 hs))
      (Set.singleton_subset_iff.2 ht))

theorem CondIndep.condIndepSet_of_measurableSet {μ : Measure Ω}
    (h_indep : CondIndep m' m₁ m₂ hm' μ) {s t : Set Ω} (hs : s ∈ m₁)
    (ht : t ∈ m₂) :
    CondIndepSet m' hm' s t μ :=
  condIndep_of_condIndep_of_le_right
    (condIndep_of_condIndep_of_le_left h_indep (generateFrom_le (Set.singleton_subset_iff.2 hs)))
    (generateFrom_le (Set.singleton_subset_iff.2 ht))

theorem condIndep_iff_forall_condIndepSet (μ : Measure Ω) :
    CondIndep m' m₁ m₂ hm' μ ↔ ∀ s t, s ∈ m₁ → t ∈ m₂
      → CondIndepSet m' hm' s t μ :=
  ⟨fun h _ _ hs ht ↦ h.condIndepSet_of_measurableSet hs ht, fun h ↦
    ⟨fun s hs ↦ CondIndepSets.domain_left (h s ∅ hs m₂.empty_mem) s
        (mem_generateFrom (Set.mem_singleton s)),
      fun t ht ↦ CondIndepSets.domain_right (h ∅ t m₁.empty_mem ht) t
        (mem_generateFrom (Set.mem_singleton t)),
      fun s t hs ht ↦ CondIndepSets.factorization (h s t hs ht) s t
        (mem_generateFrom (Set.mem_singleton s)) (mem_generateFrom (Set.mem_singleton t))⟩⟩

end CondIndepSet

section CondIndepFun

/-! ### Conditional independence of random variables

-/

variable {β β' : Type*} {m' : SigmaAlgebra Ω}
  {mΩ : SigmaAlgebra Ω} {hm' : m' ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
  {f : Ω → β} {g : Ω → β'}

/-- Two null-measurable random variables `f` and `g` are conditionally independent exactly when,
for all measurable sets `s` and `t`, the product of versions of the conditional probabilities of
`f ⁻¹' s` and `g ⁻¹' t` is a version of the conditional probability of `f ⁻¹' s ∩ g ⁻¹' t`. -/
theorem condIndepFun_iff_isCondExp_inter_preimage {mβ : SigmaAlgebra β}
    {mβ' : SigmaAlgebra β'} (hf : NullMeasurable f μ) (hg : NullMeasurable g μ) :
    CondIndepFun m' hm' f g μ ↔ ∀ s t, MeasurableSet s → MeasurableSet t →
      ∀ ⦃g1 g2 : Ω → ℝ⦄, IsCondExp m' μ ((f ⁻¹' s).indicator fun _ ↦ (1 : ℝ)) g1 →
        IsCondExp m' μ ((g ⁻¹' t).indicator fun _ ↦ (1 : ℝ)) g2 →
          IsCondExp m' μ ((f ⁻¹' s ∩ g ⁻¹' t).indicator fun _ ↦ (1 : ℝ)) (g1 * g2) := by
  rw [condIndepFun_iff _ _ _ _ _ hf hg]
  refine ⟨fun h s t hs ht ↦ ?_, fun h s t ↦ ?_⟩
  · exact h (f ⁻¹' s) (g ⁻¹' t) ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact h s t hs ht

/-- Two null-measurable random variables `f` and `g` are conditionally independent exactly when
`μ⟦f ⁻¹' s ∩ g ⁻¹' t | m'⟧ = μ⟦f ⁻¹' s | m'⟧ * μ⟦g ⁻¹' t | m'⟧` for all measurable sets `s` and
`t`, as germs along `ae μ`. -/
theorem condIndepFun_iff_condExp_inter_preimage_eq_mul {mβ : SigmaAlgebra β}
    {mβ' : SigmaAlgebra β'} (hf : NullMeasurable f μ) (hg : NullMeasurable g μ) :
    CondIndepFun m' hm' f g μ ↔ ∀ s t (hs : MeasurableSet s) (ht : MeasurableSet t),
      haveI := hf hs; haveI := hg ht; haveI := (hf hs).inter (hg ht)
      μ⟦f ⁻¹' s ∩ g ⁻¹' t | m'⟧ = μ⟦f ⁻¹' s | m'⟧ * μ⟦g ⁻¹' t | m'⟧ := by
  rw [condIndepFun_iff_isCondExp_inter_preimage hf hg]
  exact forall₄_congr fun s t hs ht ↦
    forall_isCondExp_mul_iff hm' ((hf hs).inter (hg ht)) (hf hs) (hg ht)

/-- A family of null-measurable random variables is conditionally independent exactly when, for
every finite set of indices `S` and measurable sets `sets i`, the product of versions of the
conditional probabilities of the preimages `f i ⁻¹' sets i` is a version of the conditional
probability of their intersection. -/
theorem iCondIndepFun_iff_isCondExp_inter_preimage {β : ι → Type*}
    (m : ∀ x, SigmaAlgebra (β x)) (f : ∀ i, Ω → β i) (hf : ∀ i, NullMeasurable (f i) μ) :
    iCondIndepFun m' hm' f μ ↔ ∀ (S : Finset ι) {sets : ∀ i : ι, Set (β i)},
      (∀ i ∈ S, sets i ∈ m i) → ∀ ⦃g : ι → Ω → ℝ⦄,
        (∀ i ∈ S, IsCondExp m' μ ((f i ⁻¹' sets i).indicator fun _ ↦ (1 : ℝ)) (g i)) →
          IsCondExp m' μ ((⋂ i ∈ S, f i ⁻¹' sets i).indicator fun _ ↦ (1 : ℝ))
            (∏ i ∈ S, g i) := by
  rw [iCondIndepFun_iff _ _ _ _ _ hf]
  refine ⟨fun h S sets h_sets ↦ h S fun i hi ↦ ⟨sets i, h_sets i hi, rfl⟩,
    fun h S t ht g hg ↦ ?_⟩
  have ht' : ∀ i ∈ S, ∃ sets : Set (β i), sets ∈ m i ∧ f i ⁻¹' sets = t i := ht
  choose! sets h_sets h_eq using ht'
  have ht_eq : ∀ i ∈ S, t i = f i ⁻¹' sets i := fun i hi ↦ (h_eq i hi).symm
  rw [Set.iInter₂_congr ht_eq]
  exact h S h_sets fun i hi ↦ ht_eq i hi ▸ hg i hi

/-- A family of null-measurable random variables is conditionally independent exactly when
`μ⟦⋂ i ∈ S, f i ⁻¹' sets i | m'⟧ = ∏ i : S, μ⟦f i ⁻¹' sets i | m'⟧` for every finite set of
indices `S` and measurable sets `sets i`, as germs along `ae μ`. -/
theorem iCondIndepFun_iff_condExp_inter_preimage_eq_mul {β : ι → Type*}
    (m : ∀ x, SigmaAlgebra (β x)) (f : ∀ i, Ω → β i) (hf : ∀ i, NullMeasurable (f i) μ) :
    iCondIndepFun m' hm' f μ ↔ ∀ (S : Finset ι) {sets : ∀ i : ι, Set (β i)}
      (h_sets : ∀ i ∈ S, sets i ∈ m i),
      haveI : NullMeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) μ :=
        .biInter S.countable_toSet fun i hi ↦ hf i (h_sets i hi)
      μ⟦⋂ i ∈ S, f i ⁻¹' sets i | m'⟧ =
        ∏ i : S, haveI := hf i (h_sets i i.2); μ⟦f i ⁻¹' sets i | m'⟧ := by
  rw [iCondIndepFun_iff_isCondExp_inter_preimage m f hf]
  exact forall_congr' fun S ↦ forall_congr' fun sets ↦ forall_congr' fun h_sets ↦
    forall_isCondExp_prod_iff hm' (.biInter S.countable_toSet fun i hi ↦ hf i (h_sets i hi))
      fun i hi ↦ hf i (h_sets i hi)

omit [IsFiniteMeasure μ] in
/-- The null-measurability of `f` and `g` comes from either side: on the right, from the
preimages of `Set.univ` under the other function. -/
theorem condIndepFun_iff_condIndepSet_preimage {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'} :
    CondIndepFun m' hm' f g μ ↔
      ∀ s t, MeasurableSet s → MeasurableSet t → CondIndepSet m' hm' (f ⁻¹' s) (g ⁻¹' t) μ := by
  refine ⟨fun h s t hs ht ↦ CondIndep.condIndepSet_of_measurableSet h ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩,
    fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact CondIndepSets.domain_left (h s Set.univ hs .univ) _ (mem_generateFrom rfl)
  · rintro _ ⟨t, ht, rfl⟩
    exact CondIndepSets.domain_right (h Set.univ t .univ ht) _ (mem_generateFrom rfl)
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact CondIndepSets.factorization (h s t hs ht) _ _
      (mem_generateFrom (Set.mem_singleton _)) (mem_generateFrom (Set.mem_singleton _))

omit [IsFiniteMeasure μ] in
@[symm]
theorem CondIndepFun.symm {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    {f : Ω → β} {g : Ω → β'} (hfg : CondIndepFun m' hm' f g μ) :
    CondIndepFun m' hm' g f μ :=
  CondIndep.symm hfg

omit [IsFiniteMeasure μ] in
/-- Conditional independence of random variables is invariant under almost everywhere equality. -/
theorem CondIndepFun.congr {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'} {f' : Ω → β}
    {g' : Ω → β'} (hfg : CondIndepFun m' hm' f g μ) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    CondIndepFun m' hm' f' g' μ :=
  hfg.of_le_eventuallySigmaAlgebra
    ((comap_measurable f).eventuallyMeasurable_of_eventuallyEq hf.symm).comap_le
    ((comap_measurable g).eventuallyMeasurable_of_eventuallyEq hg.symm).comap_le

/-- The σ-algebra generated by `φ ∘ f` is contained in the σ-algebra generated by `f` for a
measurable `φ`. -/
private lemma comap_comp_le {γ : Type*} {mβ : SigmaAlgebra β} {mγ : SigmaAlgebra γ} {φ : β → γ}
    (hφ : Measurable φ) (f : Ω → β) : mγ.comap (φ ∘ f) ≤ mβ.comap f := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨φ ⁻¹' A, hφ hA, Set.preimage_comp.symm⟩

omit [IsFiniteMeasure μ] in
theorem CondIndepFun.comp {γ γ' : Type*} {_mβ : SigmaAlgebra β} {_mβ' : SigmaAlgebra β'}
    {_mγ : SigmaAlgebra γ} {_mγ' : SigmaAlgebra γ'} {φ : β → γ} {ψ : β' → γ'}
    (hfg : CondIndepFun m' hm' f g μ) (hφ : Measurable φ) (hψ : Measurable ψ) :
    CondIndepFun m' hm' (φ ∘ f) (ψ ∘ g) μ :=
  condIndep_of_condIndep_of_le_right (condIndep_of_condIndep_of_le_left hfg (comap_comp_le hφ f))
    (comap_comp_le hψ g)

/-- For finite measures, null-measurability of `X` suffices for this result. -/
lemma condIndepFun_const_left {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    (c : β) {X : Ω → β'} (hX : NullMeasurable X μ) :
    CondIndepFun m' hm' (fun _ ↦ c) X μ := by
  rw [CondIndepFun, SigmaAlgebra.comap_const]
  exact condIndep_bot_left _ fun _ hs ↦ hX.measurable'.comap_le hs

/-- For finite measures, null-measurability of `X` suffices for this result. -/
lemma condIndepFun_const_right {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    {X : Ω → β} (hX : NullMeasurable X μ) (c : β') :
    CondIndepFun m' hm' X (fun _ ↦ c) μ :=
  (condIndepFun_const_left c hX).symm

omit [IsFiniteMeasure μ] in
theorem CondIndepFun.neg_right {_mβ : SigmaAlgebra β} {_mβ' : SigmaAlgebra β'} [Neg β']
    [MeasurableNeg β'] (hfg : CondIndepFun m' hm' f g μ) :
    CondIndepFun m' hm' f (-g) μ := hfg.comp measurable_id measurable_neg

omit [IsFiniteMeasure μ] in
theorem CondIndepFun.neg_left {_mβ : SigmaAlgebra β} {_mβ' : SigmaAlgebra β'} [Neg β]
    [MeasurableNeg β] (hfg : CondIndepFun m' hm' f g μ) :
    CondIndepFun m' hm' (-f) g μ := hfg.comp measurable_neg measurable_id

/-- An `m'`-measurable random variable is conditionally independent given `m'` of every
null-measurable one, and so is one almost everywhere equal to it (`CondIndepFun.congr`). Exactly
the random variables that are `EventuallyMeasurable m' (ae μ)` have this property
(`condIndepFun_of_eventuallyMeasurable_left`, `condIndep_self_iff`). -/
lemma condIndepFun_of_measurable_left {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    {X : Ω → β} {Y : Ω → β'} (hX : Measurable[m'] X) (hY : NullMeasurable Y μ) :
    CondIndepFun m' hm' X Y μ :=
  condIndep_of_le_left hX.comap_le fun _ hs ↦ hY.measurable'.comap_le hs

lemma condIndepFun_of_measurable_right {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    {X : Ω → β} {Y : Ω → β'} (hX : NullMeasurable X μ) (hY : Measurable[m'] Y) :
    CondIndepFun m' hm' X Y μ :=
  (condIndepFun_of_measurable_left hY hX).symm

/-- A random variable whose σ-algebra has its sets almost everywhere equal to sets of `m'` is
conditionally independent given `m'` of every null-measurable random variable, and this condition
is exact (`condIndep_self_iff`). It holds in particular for a random variable almost everywhere
equal to an `m'`-measurable one (`Measurable.eventuallyMeasurable_of_eventuallyEq`), which is a
stronger condition in general. -/
lemma condIndepFun_of_eventuallyMeasurable_left {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    {X : Ω → β} {Y : Ω → β'} (hX : EventuallyMeasurable m' (ae μ) X) (hY : NullMeasurable Y μ) :
    CondIndepFun m' hm' X Y μ :=
  condIndep_of_le_eventuallySigmaAlgebra_left hX.comap_le hY.measurable'.comap_le

lemma condIndepFun_of_eventuallyMeasurable_right {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    {X : Ω → β} {Y : Ω → β'} (hX : NullMeasurable X μ) (hY : EventuallyMeasurable m' (ae μ) Y) :
    CondIndepFun m' hm' X Y μ :=
  (condIndepFun_of_eventuallyMeasurable_left hY hX).symm

lemma condIndepFun_self_left {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    {X : Ω → β} {Z : Ω → β'} (hX : NullMeasurable X μ) (hZ : Measurable Z) :
    Z ⟂ᵢ[Z, hZ; μ] X :=
  condIndepFun_of_measurable_left (comap_measurable Z) hX

lemma condIndepFun_self_right {mβ : SigmaAlgebra β} {mβ' : SigmaAlgebra β'}
    {X : Ω → β} {Z : Ω → β'} (hX : NullMeasurable X μ) (hZ : Measurable Z) :
    X ⟂ᵢ[Z, hZ; μ] Z :=
  condIndepFun_of_measurable_right hX (comap_measurable Z)

section iCondIndepFun
variable {β : ι → Type*} {m : ∀ i, SigmaAlgebra (β i)} {f : ∀ i, Ω → β i}

omit [IsFiniteMeasure μ] in
/-- Conditional independence of a family of random variables is invariant under almost everywhere
equality. -/
theorem iCondIndepFun_congr {g : ∀ i, Ω → β i} (h : ∀ i, f i =ᵐ[μ] g i) :
    iCondIndepFun m' hm' f μ ↔ iCondIndepFun m' hm' g μ :=
  ⟨fun hf ↦ iCondIndep.of_le_eventuallySigmaAlgebra hf fun i ↦
      ((comap_measurable (f i)).eventuallyMeasurable_of_eventuallyEq (h i).symm).comap_le,
    fun hg ↦ iCondIndep.of_le_eventuallySigmaAlgebra hg fun i ↦
      ((comap_measurable (g i)).eventuallyMeasurable_of_eventuallyEq (h i)).comap_le⟩

alias ⟨iCondIndepFun.congr, _⟩ := iCondIndepFun_congr

/-- For finite measures, null-measurability of the functions suffices for this result. -/
lemma iCondIndepFun.of_subsingleton [Subsingleton ι] (hf : ∀ i, NullMeasurable (f i) μ) :
    iCondIndepFun m' hm' f μ := by
  refine iCondIndepSets.of_forall_isCondExp (fun i _ hs ↦ (hf i).measurable'.comap_le hs)
    (fun s t _ g hg ↦ ?_)
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty]
    exact isCondExp_indicator_univ 1
  · obtain rfl : s = {i} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩
    simp only [Finset.set_biInter_singleton, Finset.prod_singleton]
    exact hg i (Finset.mem_singleton_self i)

/-- If `f` is a family of mutually conditionally independent random variables
(`iCondIndepFun m' hm' m f μ`) and `S, T` are two disjoint finite index sets, then the tuple formed
by `f i` for `i ∈ S` is conditionally independent of the tuple `(f i)_i` for `i ∈ T`. -/
theorem iCondIndepFun.condIndepFun_finset (S T : Finset ι) (hST : Disjoint S T)
    (hf_Indep : iCondIndepFun m' hm' f μ) :
    CondIndepFun m' hm' (fun a (i : S) ↦ f i a) (fun a (i : T) ↦ f i a) μ := by
  have hf_meas : ∀ i, NullMeasurable (f i) μ := hf_Indep.nullMeasurable
  -- We introduce π-systems, built from the π-system of boxes which generates `SigmaAlgebra.pi`.
  let πSβ := Set.pi (Set.univ : Set S) ''
    Set.pi (Set.univ : Set S) fun i ↦ (m i : Set (Set (β i)))
  let πS := { s : Set Ω | ∃ t ∈ πSβ, (fun a (i : S) ↦ f i a) ⁻¹' t = s }
  have hπS_pi : IsPiSystem πS := by exact IsPiSystem.comap (@isPiSystem_pi _ _ ?_) _
  have hπS_gen : (SigmaAlgebra.pi.comap fun a (i : S) ↦ f i a) = generateFrom πS := by
    rw [generateFrom_pi.symm, comap_generateFrom]
    congr
  let πTβ := Set.pi (Set.univ : Set T) ''
      Set.pi (Set.univ : Set T) fun i ↦ (m i : Set (Set (β i)))
  let πT := { s : Set Ω | ∃ t ∈ πTβ, (fun a (i : T) ↦ f i a) ⁻¹' t = s }
  have hπT_pi : IsPiSystem πT := by exact IsPiSystem.comap (@isPiSystem_pi _ _ ?_) _
  have hπT_gen : (SigmaAlgebra.pi.comap fun a (i : T) ↦ f i a) = generateFrom πT := by
    rw [generateFrom_pi.symm, comap_generateFrom]
    congr
  -- The preimages of boxes are finite intersections of preimages of measurable sets.
  have h_box (U : Finset ι) (sets : ∀ i : U, Set (β i)) :
      (fun (ω : Ω) (i : U) ↦ f i ω) ⁻¹' Set.pi Set.univ sets = ⋂ i : U, f i ⁻¹' sets i := by
    ext x
    simp [Set.mem_pi]
  have h_box_meas (U : Finset ι) (sets : ∀ i : U, Set (β i))
      (hsets : sets ∈ Set.pi Set.univ fun i : U ↦ (m i : Set (Set (β i)))) :
      NullMeasurableSet ((fun (ω : Ω) (i : U) ↦ f i ω) ⁻¹' Set.pi Set.univ sets) μ := by
    rw [h_box]
    exact .iInter fun i ↦ hf_meas i (measurableSet_iff_mem.mpr (hsets i (Set.mem_univ i)))
  -- To prove conditional independence, we prove it for the generating π-systems, with products
  -- of versions of the conditional probabilities of preimages of measurable sets.
  refine CondIndepSets.condIndep hπS_pi hπT_pi hπS_gen hπT_gen
    (CondIndepSets.of_isCondExp ?_ ?_ ?_)
  · rintro _ ⟨_, ⟨sets, hsets, rfl⟩, rfl⟩
    exact h_box_meas S sets hsets
  · rintro _ ⟨_, ⟨sets, hsets, rfl⟩, rfl⟩
    exact h_box_meas T sets hsets
  rintro _ _ ⟨s, ⟨sets_s, hs1, hs2⟩, rfl⟩ ⟨t, ⟨sets_t, ht1, ht2⟩, rfl⟩
  simp only [Set.mem_univ_pi] at hs1 ht1
  rw [← hs2, ← ht2]
  classical
  let sets_s' : ∀ i : ι, Set (β i) := fun i ↦
    dite (i ∈ S) (fun hi ↦ sets_s ⟨i, hi⟩) fun _ ↦ Set.univ
  have h_sets_s'_eq : ∀ {i} (hi : i ∈ S), sets_s' i = sets_s ⟨i, hi⟩ := by
    intro i hi; simp_rw [sets_s', dite_eq_left hi]
  have h_sets_s'_univ : ∀ {i} (_hi : i ∈ T), sets_s' i = Set.univ := by
    intro i hi; simp_rw [sets_s', dite_eq_right (Finset.disjoint_right.mp hST hi)]
  let sets_t' : ∀ i : ι, Set (β i) := fun i ↦
    dite (i ∈ T) (fun hi ↦ sets_t ⟨i, hi⟩) fun _ ↦ Set.univ
  have h_sets_t'_univ : ∀ {i} (_hi : i ∈ S), sets_t' i = Set.univ := by
    intro i hi; simp_rw [sets_t', dite_eq_right (Finset.disjoint_left.mp hST hi)]
  have h_meas_s' : ∀ i ∈ S, sets_s' i ∈ m i := by
    intro i hi
    rw [h_sets_s'_eq hi]
    simpa using hs1 ⟨i, hi⟩
  have h_meas_t' : ∀ i ∈ T, sets_t' i ∈ m i := by
    intro i hi
    simp_rw [sets_t', dite_eq_left hi]
    simpa using ht1 ⟨i, hi⟩
  have h_eq_inter_S : (fun (ω : Ω) (i : ↥S) ↦
    f (↑i) ω) ⁻¹' Set.pi Set.univ sets_s = ⋂ i ∈ S, f i ⁻¹' sets_s' i := by
    ext1 x
    simp_rw [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter]
    grind
  have h_eq_inter_T : (fun (ω : Ω) (i : ↥T) ↦ f (↑i) ω) ⁻¹' Set.pi Set.univ sets_t
    = ⋂ i ∈ T, f i ⁻¹' sets_t' i := by
    ext1 x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter]
    constructor <;> intro h
    · intro i hi; simp_rw [sets_t', dite_eq_left hi]; exact h ⟨i, hi⟩
    · rintro ⟨i, hi⟩; specialize h i hi; simp_rw [sets_t', dite_eq_left hi] at h; exact h
  rw [iCondIndepFun_iff_isCondExp_inter_preimage _ _ hf_meas] at hf_Indep
  have h_Inter_inter :
    ((⋂ i ∈ S, f i ⁻¹' sets_s' i) ∩ ⋂ i ∈ T, f i ⁻¹' sets_t' i) =
      ⋂ i ∈ S ∪ T, f i ⁻¹' (sets_s' i ∩ sets_t' i) := by
    ext1 x
    simp_rw [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_union]
    constructor <;> intro h
    · grind
    · exact ⟨fun i hi ↦ (h i (Or.inl hi)).1, fun i hi ↦ (h i (Or.inr hi)).2⟩
  have h_meas_inter : ∀ i ∈ S ∪ T, sets_s' i ∩ sets_t' i ∈ m i := by
    intro i hi_mem
    rw [Finset.mem_union] at hi_mem
    rcases hi_mem with hi_mem | hi_mem
    · rw [h_sets_t'_univ hi_mem, Set.inter_univ]
      exact h_meas_s' i hi_mem
    · rw [h_sets_s'_univ hi_mem, Set.univ_inter]
      exact h_meas_t' i hi_mem
  -- versions of the conditional probabilities of the preimages `f i ⁻¹' (sets_s' i ∩ sets_t' i)`
  choose! k hk using fun i (hi : i ∈ S ∪ T) ↦ exists_isCondExp_indicator hm'
    (hf_meas i (measurableSet_iff_mem.mpr (h_meas_inter i hi)))
  have hkS : ∀ i ∈ S,
      IsCondExp m' μ ((f i ⁻¹' sets_s' i).indicator fun _ ↦ (1 : ℝ)) (k i) := fun i hi ↦ by
    simpa only [h_sets_t'_univ hi, Set.inter_univ] using hk i (Finset.mem_union_left T hi)
  have hkT : ∀ i ∈ T,
      IsCondExp m' μ ((f i ⁻¹' sets_t' i).indicator fun _ ↦ (1 : ℝ)) (k i) := fun i hi ↦ by
    simpa only [h_sets_s'_univ hi, Set.univ_inter] using hk i (Finset.mem_union_right S hi)
  refine ⟨∏ i ∈ S, k i, ∏ i ∈ T, k i, ?_, ?_, ?_⟩
  · rw [h_eq_inter_S]
    exact hf_Indep S h_meas_s' hkS
  · rw [h_eq_inter_T]
    exact hf_Indep T h_meas_t' hkT
  · rw [h_eq_inter_S, h_eq_inter_T, h_Inter_inter, ← Finset.prod_union hST]
    exact hf_Indep (S ∪ T) h_meas_inter hk

theorem iCondIndepFun.condIndepFun_prodMk (hf_Indep : iCondIndepFun m' hm' f μ)
    (i j k : ι) (hik : i ≠ k) (hjk : j ≠ k) :
    CondIndepFun m' hm' (fun a ↦ (f i a, f j a)) (f k) μ := by
  classical
  have h_right :
      f k = (fun p : ∀ j : ({k} : Finset ι), β j ↦ p ⟨k, Finset.mem_singleton_self k⟩) ∘
        fun a (j : ({k} : Finset ι)) ↦ f j a :=
    rfl
  have h_meas_right : Measurable fun p : ∀ j : ({k} : Finset ι),
      β j ↦ p ⟨k, Finset.mem_singleton_self k⟩ :=
    measurable_pi_apply _
  let s : Finset ι := {i, j}
  have h_left : (fun ω ↦ (f i ω, f j ω)) = (fun p : ∀ l : s, β l ↦
      (p ⟨i, Finset.mem_insert_self i _⟩,
        p ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)) ∘
        fun a (j : s) ↦ f j a := by
    ext1 a
    simp only
    constructor
  have h_meas_left : Measurable fun p : ∀ l : s, β l ↦
      (p ⟨i, Finset.mem_insert_self i _⟩,
        p ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) :=
    Measurable.prod (measurable_pi_apply _) (measurable_pi_apply _)
  rw [h_left, h_right]
  refine (hf_Indep.condIndepFun_finset s {k} ?_).comp h_meas_left h_meas_right
  rw [Finset.disjoint_singleton_right]
  simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hik.symm, hjk.symm⟩

open Finset in
lemma iCondIndepFun.condIndepFun_prodMk_prodMk (h_indep : iCondIndepFun m' hm' f μ)
    (i j k l : ι) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    CondIndepFun m' hm' (fun a ↦ (f i a, f j a)) (fun a ↦ (f k a, f l a)) μ := by
  classical
  let g (i j : ι) (v : Π x : ({i, j} : Finset ι), β x) : β i × β j :=
    ⟨v ⟨i, mem_insert_self _ _⟩, v ⟨j, mem_insert_of_mem <| mem_singleton_self _⟩⟩
  have hg (i j : ι) : Measurable (g i j) := by fun_prop
  exact (h_indep.condIndepFun_finset {i, j} {k, l} (by aesop)).comp (hg i j) (hg k l)

end iCondIndepFun

section Mul
variable {m : SigmaAlgebra β} [Mul β] [MeasurableMul₂ β] {f : ι → Ω → β}

@[to_additive]
lemma iCondIndepFun.indepFun_mul_left (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k : ι) (hik : i ≠ k) (hjk : j ≠ k) :
    CondIndepFun m' hm' (f i * f j) (f k) μ := by
  have : CondIndepFun m' hm' (fun ω ↦ (f i ω, f j ω)) (f k) μ :=
    hf_indep.condIndepFun_prodMk i j k hik hjk
  simpa using! this.comp (measurable_fst.mul measurable_snd) measurable_id

@[to_additive]
lemma iCondIndepFun.indepFun_mul_right (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) :
    CondIndepFun m' hm' (f i) (f j * f k) μ :=
  (hf_indep.indepFun_mul_left _ _ _ hij.symm hik.symm).symm

@[to_additive]
lemma iCondIndepFun.indepFun_mul_mul (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k l : ι) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    CondIndepFun m' hm' (f i * f j) (f k * f l) μ :=
  (hf_indep.condIndepFun_prodMk_prodMk i j k l hik hil hjk hjl).comp measurable_mul measurable_mul

end Mul

section Sub
variable {m : SigmaAlgebra β} [Sub β] [MeasurableSub₂ β] {f : ι → Ω → β}

lemma iCondIndepFun.indepFun_sub_left (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k : ι) (hik : i ≠ k) (hjk : j ≠ k) :
    CondIndepFun m' hm' (f i - f j) (f k) μ := by
  have : CondIndepFun m' hm' (fun ω ↦ (f i ω, f j ω)) (f k) μ :=
    hf_indep.condIndepFun_prodMk i j k hik hjk
  simpa using! this.comp measurable_sub measurable_id

lemma iCondIndepFun.indepFun_sub_right (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) :
    CondIndepFun m' hm' (f i) (f j - f k) μ :=
  (hf_indep.indepFun_sub_left _ _ _ hij.symm hik.symm).symm

lemma iCondIndepFun.indepFun_sub_sub (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k l : ι) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    CondIndepFun m' hm' (f i - f j) (f k - f l) μ :=
  (hf_indep.condIndepFun_prodMk_prodMk i j k l hik hil hjk hjl).comp measurable_sub measurable_sub

end Sub

section Div
variable {m : SigmaAlgebra β} [Group β] [MeasurableDiv₂ β] {f : ι → Ω → β}

lemma iCondIndepFun.indepFun_div_left (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k : ι) (hik : i ≠ k) (hjk : j ≠ k) :
    CondIndepFun m' hm' (f i / f j) (f k) μ := by
  have : CondIndepFun m' hm' (fun ω ↦ (f i ω, f j ω)) (f k) μ :=
    hf_indep.condIndepFun_prodMk i j k hik hjk
  simpa [Pi.div_def] using! this.comp measurable_div measurable_id

lemma iCondIndepFun.indepFun_div_right (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) :
    CondIndepFun m' hm' (f i) (f j / f k) μ :=
  (hf_indep.indepFun_div_left _ _ _ hij.symm hik.symm).symm

lemma iCondIndepFun.indepFun_div_div (hf_indep : iCondIndepFun m' hm' f μ)
    (i j k l : ι) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    CondIndepFun m' hm' (f i / f j) (f k / f l) μ := by
  simpa [Pi.div_def] using!
    (hf_indep.condIndepFun_prodMk_prodMk i j k l hik hil hjk hjl).comp measurable_div measurable_div

end Div

section CommMonoid
variable {m : SigmaAlgebra β} [CommMonoid β] [MeasurableMul₂ β] {f : ι → Ω → β}

@[to_additive]
theorem iCondIndepFun.condIndepFun_finsetProd_of_notMem
    (hf_Indep : iCondIndepFun m' hm' f μ) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    CondIndepFun m' hm' (∏ j ∈ s, f j) (f i) μ := by
  have h_right : f i =
    (fun p : ({i} : Finset ι) → β ↦ p ⟨i, Finset.mem_singleton_self i⟩) ∘
    fun a (j : ({i} : Finset ι)) ↦ f j a := rfl
  have h_meas_right : Measurable fun p : ({i} : Finset ι) → β ↦
      p ⟨i, Finset.mem_singleton_self i⟩ := measurable_pi_apply _
  have h_left : ∏ j ∈ s, f j = (fun p : s → β ↦ ∏ j, p j) ∘ fun a (j : s) ↦ f j a := by
    ext1 a
    simp only [Function.comp_apply]
    have : (∏ j : ↥s, f (↑j) a) = (∏ j : ↥s, f ↑j) a := by rw [Finset.prod_apply]
    rw [this, Finset.prod_coe_sort]
  have h_meas_left : Measurable fun p : s → β ↦ ∏ j, p j :=
    Finset.univ.measurable_fun_prod fun (j : ↥s) (_H : j ∈ Finset.univ) ↦ measurable_pi_apply j
  rw [h_left, h_right]
  exact (hf_Indep.condIndepFun_finset s {i} (Finset.disjoint_singleton_left.mpr hi).symm).comp
    h_meas_left h_meas_right

@[deprecated (since := "2026-04-08")]
alias iCondIndepFun.condIndepFun_finset_sum_of_notMem :=
  iCondIndepFun.condIndepFun_finsetSum_of_notMem

@[to_additive existing, deprecated (since := "2026-04-08")]
alias iCondIndepFun.condIndepFun_finset_prod_of_notMem :=
  iCondIndepFun.condIndepFun_finsetProd_of_notMem

@[to_additive]
theorem iCondIndepFun.condIndepFun_prod_range_succ {f : ℕ → Ω → β}
    (hf_Indep : iCondIndepFun m' hm' f μ) (n : ℕ) :
    CondIndepFun m' hm' (∏ j ∈ Finset.range n, f j) (f n) μ :=
  hf_Indep.condIndepFun_finsetProd_of_notMem Finset.notMem_range_self

end CommMonoid

omit [IsFiniteMeasure μ] in
theorem iCondIndepSet.iCondIndepFun_indicator [Zero β] [One β] {m : SigmaAlgebra β}
    {s : ι → Set Ω} (hs : iCondIndepSet m' hm' s μ) :
    iCondIndepFun m' hm' (fun n ↦ (s n).indicator fun _ω ↦ (1 : β)) μ :=
  iCondIndep_of_iCondIndep_of_le hs fun i ↦ Measurable.comap_le
    ((@measurable_const β Ω _ (generateFrom {s i}) (1 : β)).indicator
      (mem_generateFrom (Set.mem_singleton (s i))))

end CondIndepFun

end ProbabilityTheory
