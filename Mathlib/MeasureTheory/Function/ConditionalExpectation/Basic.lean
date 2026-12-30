/-
Copyright (c) 2021 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral
public import Mathlib.Order.Filter.Germ.Representative
public import Mathlib.Tactic.CrossRefAttribute

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Conditional expectation

Given a measure `μ` on a σ-algebra `m₀` and a σ-algebra `m`, a function `g` is a conditional
expectation of `f : α → E` given `m`, written `IsCondExp m μ f g`, when `g` is almost everywhere
`m`-strongly measurable and, on each set of `m` on which `f` is integrable, `g` is integrable with
the same integral in the completion. For an integrable `f` in a complete target this recovers
Kolmogorov's definition, with `g` integrable and `∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ` for all
`s ∈ m`. Stating the identity only on the sets where
`f` is integrable also covers functions that are integrable on each set of a sequence in `m`
exhausting the space, and makes the relation local: on a set of `m`, a conditional expectation of
`f` restricts to one of the restriction of `f`. For a function that is integrable on no set of `m`
of positive measure, every almost everywhere `m`-strongly measurable function satisfies the
relation, so the conditional expectations are unique only for the functions of the domain
`HasUniqueCondExp`.

A conditional expectation is determined only up to almost everywhere equality. The conditional
expectation `μ[f | m] = condExp m μ f` is therefore the almost everywhere class of the conditional
expectations of `f`, a germ along `ae μ`. A function `g` represents it, written `g ∈ μ[f | m]`,
exactly when `IsCondExp m μ f g` (`MeasureTheory.mem_condExp_iff`). Statements about conditional
expectations are mostly stated for the representatives, through `IsCondExp`, and `μ[f | m]` names
their common class.

## Domain

`condExp m μ f` takes a proof of `HasUniqueCondExp m μ f`: the sets of `m` are null-measurable for
`μ`, a conditional expectation of `f` exists, and any two agree almost everywhere. The sets of `m`
must be null-measurable because on a set that is not, the restricted measure in the defining
identity follows the outer-measure convention of `Measure.restrict`, on which the specification
would then depend. On the null-measurable σ-algebras, this is the exact domain of the conditional
expectation, and it depends on `f`. The tactic `has_unique_cond_exp`
finds it from a hypothesis or from `HasUniqueCondExp.of_integrable`, given an integrable `f` in
a complete target and a sub-σ-algebra `hm : m ≤ m₀` on which `μ` is σ-finite. Instance search
finds σ-finiteness for a finite measure. The tactics `sub_sigma_algebra` and `integrability` prove
the other hypotheses. A conditional expectation of an integrable function given a sub-σ-algebra
is unique without σ-finiteness (`MeasureTheory.IsCondExp.ae_eq`), so a known conditional expectation
also supplies the domain (`HasUniqueCondExp.of_isCondExp`).

The codomain `E` is a real normed space. Compare the two integrals after embedding into its
completion. For example, a strongly measurable function is its own conditional expectation
given the full σ-algebra, even if its completed integral lies outside the image of `E`. Given
the trivial σ-algebra on a probability space, an integrable function with such an integral
cannot have an `E`-valued conditional expectation.

## Main definitions

* `MeasureTheory.IsCondExp m μ f g`: `g` is a conditional expectation of `f` given `m`.
* `MeasureTheory.HasUniqueCondExp m μ f`: `f` has a conditional expectation given `m`, unique almost
  everywhere. This is the exact domain of `condExp`.
* `MeasureTheory.condExp m μ f`, with notation `μ[f | m]`: the almost everywhere class of the
  conditional expectations of `f`.

## Main results

* `MeasureTheory.exists_stronglyMeasurable_isCondExp`: an integrable function in a complete target
  has a strongly measurable conditional expectation when `μ` is σ-finite on the sub-σ-algebra.
* `MeasureTheory.IsCondExp.ae_eq`: conditional expectations of an integrable function given a
  sub-σ-algebra agree almost everywhere.
* `MeasureTheory.IsCondExp.trans`: the tower property.
* `MeasureTheory.IsCondExp.add`, `MeasureTheory.IsCondExp.smul`, `MeasureTheory.IsCondExp.hasSum`,
  `MeasureTheory.IsCondExp.of_tendsto` and `MeasureTheory.IsCondExp.mono`: linearity, countable
  additivity, dominated convergence and monotonicity.
* `MeasureTheory.IsCondExp.of_tendsto_of_aestronglyMeasurable` works in any real normed
  space if the limit of the versions has an almost everywhere equal `m`-strongly measurable
  representative. `MeasureTheory.IsCondExp.of_tendsto_of_borel_range` obtains this automatically
  for a Borel image by the descent criterion in
  `Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable`.
* `MeasureTheory.IsCondExp.exists_isCondExp_of_nonneg_of_le`: an integrable function between `0`
  and an integrable function with a conditional expectation has a nonnegative one, without
  σ-finiteness.

## Implementation notes

The construction is done in four steps:
* Define the conditional expectation of an `L²` function, as an element of `L²`. This is the
  orthogonal projection on the subspace of almost everywhere `m`-measurable functions.
* Show that the conditional expectation of the indicator of a measurable set with finite measure
  is integrable, and define for each such set a continuous linear map `condExpInd` from `E` to
  `α →₁[μ] E`, which sends `x` to the conditional expectation of the indicator of the set with value
  `x`.
* Extend these maps to `condExpL1CLM : (α →₁[μ] E) →L[ℝ] (α →₁[μ] E)` by the dominated
  extension from finite events in `Mathlib.MeasureTheory.Integral.FiniteEventL1`.
* For an integrable `f`, the representatives of `condExpL1CLM` applied to the class of `f` in `L¹`
  are conditional expectations of `f` (`MeasureTheory.isCondExp_condExpL1CLM`), which proves their
  existence.

The first step is done in `MeasureTheory.Function.ConditionalExpectation.CondexpL2`, the two
next steps in `MeasureTheory.Function.ConditionalExpectation.CondexpL1` and the final step is
performed in this file.

## Tags

conditional expectation, conditional expected value

-/

@[expose] public section

open TopologicalSpace MeasureTheory.Lp Filter
open scoped ENNReal Topology MeasureTheory

namespace MeasureTheory

/-- `integrability` proves `Integrable f μ`: it tries a hypothesis, then `fun_prop`, whose side
conditions of measurability it proves from hypotheses, then the integrability of the indicator of
a set of finite measure, null-measurable by a hypothesis about it or about its complement. Later
files extend it with `macro_rules`. -/
syntax (name := integrability) "integrability" : tactic

macro_rules
  | `(tactic| integrability) => `(tactic| first
    | done
    | assumption
    | fun_prop (disch := first
        | assumption
        | exact MeasurableSet.univ
        | exact MeasurableSet.empty
        | exact MeasureTheory.nullMeasurableSet_univ
        | exact MeasureTheory.nullMeasurableSet_empty
        | (apply MeasurableSet.nullMeasurableSet; assumption))
    | (refine MeasureTheory.IntegrableOn.integrable_indicator₀
          (MeasureTheory.integrableOn_const ?_) ?_
       · finiteness
       · first
         | assumption
         | (apply MeasurableSet.nullMeasurableSet; assumption)
         | (apply MeasureTheory.NullMeasurableSet.compl; assumption)
         | (apply MeasurableSet.nullMeasurableSet; apply MeasurableSet.compl; assumption))
    | fail "this function needs a proof that it is integrable")

variable {α β E F 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Definitions

/-- A function `g` is a conditional expectation of `f` given the σ-algebra `m` with respect to the
measure `μ`: `g` is almost everywhere `m`-strongly measurable and, on each set of `m` on which `f`
is integrable, `g` is integrable with the same integral.

For an integrable `f` this is Kolmogorov's definition. For other functions the relation constrains
`g` only on the sets of `m` on which `f` is integrable, and `MeasureTheory.HasUniqueCondExp` states
when it determines `g` almost everywhere. Comparison in the completion includes all these sets,
even when the integrals have no preimage in `E`. -/
structure IsCondExp (m : SigmaAlgebra α) {m₀ : SigmaAlgebra α} (μ : Measure[m₀] α)
    (f g : α → E) : Prop where
  /-- A conditional expectation given `m` is almost everywhere `m`-strongly measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable[m] g μ
  /-- A conditional expectation is integrable on each set of `m` on which `f` is. -/
  integrableOn : ∀ s ∈ m, IntegrableOn f s μ → IntegrableOn g s μ
  /-- Local equality of the two Bochner integrals in the completion. -/
  completedIntegral_eq : ∀ s (hs : s ∈ m) (hf : IntegrableOn f s μ),
    L1.completedIntegral (Integrable.toL1 g (integrableOn s hs hf)) =
      L1.completedIntegral (Integrable.toL1 f hf)

/-- The function `f` has a conditional expectation given `m` with respect to `μ` that is unique
almost everywhere: the sets of `m` are null-measurable, a conditional expectation of `f` exists,
and any two agree almost everywhere.

The null-measurability excludes the sets on which the restricted measure in the defining identity
follows the outer-measure convention of `Measure.restrict`. With it, this is the exact domain of
`MeasureTheory.condExp`. The tactic `has_unique_cond_exp` derives it from the sufficient condition
`MeasureTheory.HasUniqueCondExp.of_integrable`. It is strictly larger:
for counting measure on a type with the discrete σ-algebra, every integrable function is its own
unique conditional expectation given the discrete σ-algebra, on which counting measure need not be
σ-finite. -/
structure HasUniqueCondExp (m : SigmaAlgebra α) {m₀ : SigmaAlgebra α} (μ : Measure[m₀] α)
    (f : α → E) : Prop where
  /-- The sets of `m` are null-measurable. -/
  le_eventuallySigmaAlgebra : m ≤ eventuallySigmaAlgebra m₀ (ae μ)
  /-- A conditional expectation exists. -/
  exists_isCondExp : ∃ g, IsCondExp m μ f g
  /-- Two conditional expectations agree almost everywhere. -/
  ae_eq_of_isCondExp ⦃g₁ g₂ : α → E⦄ : IsCondExp m μ f g₁ → IsCondExp m μ f g₂ → g₁ =ᵐ[μ] g₂

end Definitions

variable {m m₀ : SigmaAlgebra α} {μ : Measure α} {f f' g g' : α → E} {s : Set α}

/-! ### Conditional expectations as a relation -/

/-- On integrable functions with values in a complete space the completion detects equality
of Bochner integrals. -/
theorem L1.completedIntegral_eq_iff_integral_eq [CompleteSpace E] (hf : Integrable f μ)
    (hg : Integrable g μ) :
    L1.completedIntegral (hf.toL1 f) = L1.completedIntegral (hg.toL1 g) ↔
      MeasureTheory.integral μ f hf.bochnerIntegralExists =
        MeasureTheory.integral μ g hg.bochnerIntegralExists := by
  rw [L1.completedIntegral_eq, L1.completedIntegral_eq, MeasureTheory.integral_eq f hf,
    MeasureTheory.integral_eq g hg, (UniformSpace.Completion.coe_injective E).eq_iff]

namespace IsCondExp

/-- Equality of the integrals in a complete target. -/
theorem setIntegral_eq [CompleteSpace E] (h : IsCondExp m μ f g) (s : Set α) (hs : s ∈ m)
    (hf : IntegrableOn f s μ) :
    integral _ g (h.integrableOn s hs hf).bochnerIntegralExists =
      integral _ f hf.bochnerIntegralExists :=
  (L1.completedIntegral_eq_iff_integral_eq (h.integrableOn s hs hf) hf).mp
    (h.completedIntegral_eq s hs hf)

/-- A given vector is the integral on a conditioning event for one function exactly when
it is the integral for the other. Neither side is required to have such a vector. -/
theorem hasBochnerIntegral_iff (h : IsCondExp m μ f g) (hs : s ∈ m) (hf : IntegrableOn f s μ)
    {v : E} : HasBochnerIntegral g v (μ.restrict s) ↔ HasBochnerIntegral f v (μ.restrict s) :=
  ⟨fun hg ↦ ⟨hf, (h.completedIntegral_eq s hs hf).symm.trans hg.completedIntegral_eq⟩,
    fun h' ↦ ⟨h.integrableOn s hs hf, (h.completedIntegral_eq s hs hf).trans
      h'.completedIntegral_eq⟩⟩

theorem congr_right (h : IsCondExp m μ f g) (hg : g =ᵐ[μ] g') : IsCondExp m μ f g' where
  aestronglyMeasurable := h.aestronglyMeasurable.congr hg
  integrableOn s hs hf := (h.integrableOn s hs hf).congr_fun_ae (ae_restrict_of_ae hg)
  completedIntegral_eq s hs hf := by
    refine Eq.trans ?_ (h.completedIntegral_eq s hs hf)
    exact congrArg L1.completedIntegral ((Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
      (ae_restrict_of_ae hg.symm))

theorem congr_left (h : IsCondExp m μ f g) (hf : f =ᵐ[μ] f') : IsCondExp m μ f' g where
  aestronglyMeasurable := h.aestronglyMeasurable
  integrableOn s hs hf' := h.integrableOn s hs (hf'.congr_fun_ae (ae_restrict_of_ae hf.symm))
  completedIntegral_eq s hs hf' := by
    refine (h.completedIntegral_eq s hs (hf'.congr_fun_ae (ae_restrict_of_ae hf.symm))).trans ?_
    exact congrArg L1.completedIntegral ((Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
      (ae_restrict_of_ae hf))

theorem congr (h : IsCondExp m μ f g) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    IsCondExp m μ f' g' :=
  (h.congr_left hf).congr_right hg

theorem integrable (h : IsCondExp m μ f g) (hf : Integrable f μ) : Integrable g μ := by
  simpa only [integrableOn_univ] using h.integrableOn _ m.univ_mem hf.integrableOn

theorem integral_eq [CompleteSpace E] (h : IsCondExp m μ f g) (hf : Integrable f μ) :
    integral μ g (h.integrable hf).bochnerIntegralExists =
      integral μ f hf.bochnerIntegralExists := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  exact HasBochnerIntegral.univ_iff.mp ((h.hasBochnerIntegral_iff m.univ_mem hf.integrableOn).mpr
    (HasBochnerIntegral.univ_iff.mpr (hasBochnerIntegral_integral hf.bochnerIntegralExists)))

/-- A conditional expectation given a sub-σ-algebra is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable' (hm : m ≤ m₀) (h : IsCondExp m μ f g) :
    AEStronglyMeasurable g μ :=
  (h.aestronglyMeasurable.stronglyMeasurable_mk.mono hm).aestronglyMeasurable.congr
    h.aestronglyMeasurable.ae_eq_mk.symm

private theorem completedIntegral_comp_eq (h : IsCondExp m μ f g) (hs : s ∈ m)
    (hf : IntegrableOn f s μ) (T : E →L[ℝ] F) :
    L1.completedIntegral (Integrable.toL1 (T ∘ g) (T.integrable_comp (h.integrableOn s hs hf))) =
      L1.completedIntegral (Integrable.toL1 (T ∘ f) (T.integrable_comp hf)) := by
  rw [Integrable.completedIntegral_comp (h.integrableOn s hs hf) T,
    Integrable.completedIntegral_comp hf T, h.completedIntegral_eq s hs hf]

/-- Conditional expectation commutes with continuous linear maps. -/
theorem comp_continuousLinearMap (h : IsCondExp m μ f g) (hf : Integrable f μ) (T : E →L[ℝ] F) :
    IsCondExp m μ (T ∘ f) (T ∘ g) where
  aestronglyMeasurable := T.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable
  integrableOn s hs _ := T.integrable_comp (h.integrableOn s hs hf.integrableOn)
  completedIntegral_eq _ hs _ := h.completedIntegral_comp_eq hs hf.integrableOn T

open UniformSpace in
/-- Reflect a conditional expectation through the completion when the candidate already has
an almost everywhere strongly measurable representative for the conditioning σ-algebra. -/
theorem of_comp_toComplL (hm : m ≤ m₀) (hf : Integrable f μ)
    (hgm : AEStronglyMeasurable[m] g μ)
    (hj : IsCondExp m μ ((Completion.toComplL : E →L[ℝ] Completion E) ∘ f)
      ((Completion.toComplL : E →L[ℝ] Completion E) ∘ g)) : IsCondExp m μ f g := by
  let j : E →L[ℝ] Completion E := Completion.toComplL
  have hg : Integrable g μ := by
    have hgm' : AEStronglyMeasurable g μ :=
      (hgm.stronglyMeasurable_mk.mono hm).aestronglyMeasurable.congr hgm.ae_eq_mk.symm
    apply (integrable_norm_iff hgm').mp
    simpa only [Function.comp_apply, j, Completion.coe_toComplL, Completion.norm_coe]
      using (hj.integrable (j.integrable_comp hf)).norm
  refine ⟨hgm, fun _ _ _ ↦ hg.integrableOn, fun s hs _ ↦ ?_⟩
  have h₁ := (j.integrable_comp (hf.restrict (s := s))).hasBochnerIntegral
  have h₂ := (j.integrable_comp (hg.restrict (s := s))).hasBochnerIntegral
  rw [L1.completedIntegral_apply, L1.completedIntegral_apply]
  exact h₂.unique ((hj.hasBochnerIntegral_iff hs (j.integrable_comp hf.restrict)).mpr h₁)

/-- Two conditional expectations agree a.e. The difference of their completed integrals
vanishes on every conditioning event, so the difference has target-valued integral zero. -/
theorem ae_eq (hm : m ≤ m₀) (hf : Integrable f μ) (h₁ : IsCondExp m μ f g)
    (h₂ : IsCondExp m μ f g') : g =ᵐ[μ] g' := by
  have hg := h₁.integrable hf
  have hg' := h₂.integrable hf
  obtain ⟨u, hu_meas, hu⟩ : AEStronglyMeasurable[m] (g - g') μ :=
    h₁.aestronglyMeasurable.sub h₂.aestronglyMeasurable
  have hu_trim : Integrable u (μ.trim hm) := ((hg.sub hg').congr hu).trim hm hu_meas
  have h0 : u =ᵐ[μ.trim hm] 0 := by
    refine hu_trim.ae_eq_zero_of_forall_setIntegral_eq_zero fun t ht _ ↦ ?_
    have ht' : t ∈ m := measurableSet_iff_mem.mp ht
    rw [restrict_trim hm μ ht']
    apply (hasBochnerIntegral_trim_iff hm hu_meas).mpr
    have hdiff : HasBochnerIntegral (g - g') 0 (μ.restrict t) := by
      refine ⟨(hg.sub hg').restrict, ?_⟩
      rw [Integrable.toL1_sub _ _ hg.restrict hg'.restrict, map_sub,
        h₁.completedIntegral_eq t ht' hf.integrableOn,
        h₂.completedIntegral_eq t ht' hf.integrableOn,
        sub_self, UniformSpace.Completion.coe_zero]
    exact hdiff.congr (ae_restrict_of_ae hu)
  filter_upwards [hu.trans (ae_eq_of_ae_eq_trim h0)] with x hx
  simpa [sub_eq_zero] using hx

theorem zero : IsCondExp m μ (0 : α → E) 0 :=
  ⟨aestronglyMeasurable_zero, fun _ _ _ ↦ integrableOn_zero, fun _ _ _ ↦ rfl⟩

theorem smul [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (h : IsCondExp m μ f g) (c : 𝕜) :
    IsCondExp m μ (c • f) (c • g) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa only [zero_smul] using zero
  refine ⟨h.aestronglyMeasurable.const_smul c, fun s hs hf ↦ ?_, fun s hs hf ↦ ?_⟩
  · exact (h.integrableOn s hs ((integrable_smul_iff hc f).1 hf)).smul c
  · exact h.completedIntegral_comp_eq hs ((integrable_smul_iff hc f).1 hf)
      (c • ContinuousLinearMap.id ℝ E)

theorem neg (h : IsCondExp m μ f g) : IsCondExp m μ (-f) (-g) := by
  simpa only [neg_one_smul] using h.smul (-1 : ℝ)

/-- Addition of versions is valid when every test event for the sum tests the summands.
It suffices to check the first summand, since the other is recovered by subtraction. -/
theorem add_of_integrableOn (h : IsCondExp m μ f g) (h' : IsCondExp m μ f' g')
    (hf : ∀ s ∈ m, IntegrableOn (f + f') s μ → IntegrableOn f s μ) :
    IsCondExp m μ (f + f') (g + g') := by
  have hf' (s) (hs : s ∈ m) (hff' : IntegrableOn (f + f') s μ) : IntegrableOn f' s μ := by
    simpa only [add_sub_cancel_left] using hff'.sub (hf s hs hff')
  refine ⟨h.aestronglyMeasurable.add h'.aestronglyMeasurable, fun s hs hff' ↦
    (h.integrableOn s hs (hf s hs hff')).add (h'.integrableOn s hs (hf' s hs hff')), ?_⟩
  intro s hs hff'
  have hi := hf s hs hff'
  have hi' := hf' s hs hff'
  rw [Integrable.toL1_add _ _ (h.integrableOn s hs hi) (h'.integrableOn s hs hi'),
    Integrable.toL1_add _ _ hi hi', map_add, map_add, h.completedIntegral_eq s hs hi,
    h'.completedIntegral_eq s hs hi']

/-- One integrable summand rules out cancellation of two nonintegrable inputs. -/
theorem add (h : IsCondExp m μ f g) (h' : IsCondExp m μ f' g')
    (hf : Integrable f μ ∨ Integrable f' μ) : IsCondExp m μ (f + f') (g + g') := by
  refine h.add_of_integrableOn h' fun s _ hsum ↦ ?_
  rcases hf with hf | hf'
  · exact hf.integrableOn
  · simpa only [add_sub_cancel_right] using hsum.sub hf'.integrableOn

/-- Subtraction of versions when each test for the difference tests both inputs. -/
theorem sub_of_integrableOn (h : IsCondExp m μ f g) (h' : IsCondExp m μ f' g')
    (hf : ∀ s ∈ m, IntegrableOn (f - f') s μ → IntegrableOn f s μ) :
    IsCondExp m μ (f - f') (g - g') := by
  simp only [sub_eq_add_neg] at hf ⊢
  exact h.add_of_integrableOn h'.neg hf

/-- Versions can be subtracted when either input is integrable. -/
theorem sub (h : IsCondExp m μ f g) (h' : IsCondExp m μ f' g')
    (hf : Integrable f μ ∨ Integrable f' μ) : IsCondExp m μ (f - f') (g - g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg (hf.imp_right Integrable.neg)

/-- A finite sum of versions is a version if every test event for the sum tests each input. -/
theorem finsetSum_of_integrableOn {ι : Type*} {t : Finset ι} {f g : ι → α → E}
    (h : ∀ i ∈ t, IsCondExp m μ (f i) (g i))
    (hf : ∀ s ∈ m, IntegrableOn (∑ i ∈ t, f i) s μ → ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IsCondExp m μ (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  refine ⟨?_, fun s hs hint ↦ integrable_finsetSum' t fun i hi ↦
    (h i hi).integrableOn s hs (hf s hs hint i hi), ?_⟩
  · exact Finset.sum_induction g (fun u ↦ AEStronglyMeasurable[m] u μ)
      (fun _ _ ↦ AEStronglyMeasurable.add) aestronglyMeasurable_zero
      (fun i hi ↦ (h i hi).aestronglyMeasurable)
  intro s hs hint
  have hi := hf s hs hint
  have hg (i) (hit : i ∈ t) := (h i hit).integrableOn s hs (hi i hit)
  have aux (u : Finset ι) (hu : u ⊆ t) :
      ∀ (hgu : IntegrableOn (∑ i ∈ u, g i) s μ) (hfu : IntegrableOn (∑ i ∈ u, f i) s μ),
        L1.completedIntegral (Integrable.toL1 _ hgu) =
          L1.completedIntegral (Integrable.toL1 _ hfu) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hiu ih =>
      rw [Finset.sum_insert hiu, Finset.sum_insert hiu]
      intro hgu hfu
      obtain ⟨hit, hut⟩ := Finset.insert_subset_iff.mp hu
      have gu := integrable_finsetSum' u fun j hj ↦ hg j (hut hj)
      have fu := integrable_finsetSum' u fun j hj ↦ hi j (hut hj)
      rw [Integrable.toL1_add _ _ (hg i hit) gu, Integrable.toL1_add _ _ (hi i hit) fu,
        map_add, map_add, (h i hit).completedIntegral_eq s hs (hi i hit), ih hut gu fu]
  exact aux t (Finset.Subset.refl _) _ _

/-- Versions can be summed over a finite set if at most one input is nonintegrable.
This includes the empty sum. -/
theorem finsetSum {ι : Type*} {t : Finset ι} {f g : ι → α → E}
    (h : ∀ i ∈ t, IsCondExp m μ (f i) (g i))
    (hf : Set.Subsingleton {i | i ∈ t ∧ ¬ Integrable (f i) μ}) :
    IsCondExp m μ (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  refine finsetSum_of_integrableOn h fun s _ hint i hi ↦ ?_
  by_cases hfi : Integrable (f i) μ
  · exact hfi.integrableOn
  have hrest : Integrable (∑ j ∈ t.erase i, f j) μ := by
    refine integrable_finsetSum' _ fun j hj ↦ ?_
    obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
    exact by_contra fun hfj ↦ hne (hf ⟨hjt, hfj⟩ ⟨hi, hfi⟩)
  rw [← Finset.sum_erase_add _ _ hi] at hint
  simpa only [add_sub_cancel_left] using hint.sub hrest.integrableOn

/-- A specified exceptional index need not be integrable. -/
theorem finsetSum_of_integrable_except {ι : Type*} {t : Finset ι} {f g : ι → α → E}
    (h : ∀ i ∈ t, IsCondExp m μ (f i) (g i)) (k : ι)
    (hf : ∀ i ∈ t, i ≠ k → Integrable (f i) μ) :
    IsCondExp m μ (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  refine finsetSum h ?_
  rintro i ⟨hi, hfi⟩ j ⟨hj, hfj⟩
  exact (not_not.mp (mt (hf i hi) hfi)).trans (not_not.mp (mt (hf j hj) hfj)).symm

/-- **Tower property**: a conditional expectation given `m₁ ≤ m₂` of a conditional expectation
given `m₂` is a conditional expectation given `m₁`. -/
theorem trans {m₁ m₂ : SigmaAlgebra α} {k : α → E} (h₂ : IsCondExp m₂ μ f g)
    (h₁ : IsCondExp m₁ μ g k) (h₁₂ : m₁ ≤ m₂) : IsCondExp m₁ μ f k where
  aestronglyMeasurable := h₁.aestronglyMeasurable
  integrableOn s hs hf := h₁.integrableOn s hs (h₂.integrableOn s (h₁₂ hs) hf)
  completedIntegral_eq s hs hf :=
    (h₁.completedIntegral_eq s hs (h₂.integrableOn s (h₁₂ hs) hf)).trans
      (h₂.completedIntegral_eq s (h₁₂ hs) hf)

/-- The converse of the tower property: conditional expectations `g` given `m₂` and `k` given
`m₁ ≤ m₂` of an integrable function make `k` a conditional expectation of `g` given `m₁`. -/
theorem of_trans {m₁ m₂ : SigmaAlgebra α} {k : α → E} (h₁₂ : m₁ ≤ m₂) (hf : Integrable f μ)
    (h₂ : IsCondExp m₂ μ f g) (h₁ : IsCondExp m₁ μ f k) : IsCondExp m₁ μ g k where
  aestronglyMeasurable := h₁.aestronglyMeasurable
  integrableOn _ _ _ := (h₁.integrable hf).integrableOn
  completedIntegral_eq s hs _ :=
    (h₁.completedIntegral_eq s hs hf.integrableOn).trans
      (h₂.completedIntegral_eq s (h₁₂ hs) hf.integrableOn).symm

end IsCondExp

/-- An almost everywhere `m`-strongly measurable function is a conditional expectation of itself
given `m`. -/
theorem isCondExp_self (hf : AEStronglyMeasurable[m] f μ) : IsCondExp m μ f f :=
  ⟨hf, fun _ _ h ↦ h, fun _ _ _ ↦ rfl⟩

/-- A constant function is a conditional expectation of itself. -/
theorem isCondExp_const (c : E) : IsCondExp m μ (fun _ ↦ c) fun _ ↦ c :=
  isCondExp_self aestronglyMeasurable_const

/-- For the trivial σ-algebra on a probability space, the possible constant representatives
of the conditional expectation are exactly the target-valued integrals. -/
theorem isCondExp_bot_const_iff [IsProbabilityMeasure μ] (hf : Integrable f μ) (v : E) :
    IsCondExp ⊥ μ f (fun _ ↦ v) ↔ HasBochnerIntegral f v μ := by
  have hv : HasBochnerIntegral (fun _ : α ↦ v) v μ := by
    have h := (SimpleFunc.const α v).hasBochnerIntegral (μ := μ) (integrable_const v)
    rw [SimpleFunc.integral_const, probReal_univ, one_smul] at h
    exact h
  have hv' : HasBochnerIntegral (fun _ : α ↦ v) v (μ.restrict Set.univ) := by
    rwa [Measure.restrict_univ]
  constructor
  · intro h
    simpa only [Measure.restrict_univ] using
      (h.hasBochnerIntegral_iff (⊥ : SigmaAlgebra α).univ_mem hf.integrableOn).mp hv'
  · intro h
    refine ⟨aestronglyMeasurable_const, fun _ _ _ ↦ integrableOn_const, fun s hs _ ↦ ?_⟩
    rcases SigmaAlgebra.mem_bot_iff.mp hs with rfl | rfl
    · exact congrArg L1.completedIntegral
        ((Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (by simp [EventuallyEq]))
    · have h' : HasBochnerIntegral f v (μ.restrict Set.univ) := by rwa [Measure.restrict_univ]
      exact hv'.completedIntegral_eq.trans h'.completedIntegral_eq.symm


/-- For the zero measure every pair satisfies the conditional-expectation relation. -/
theorem isCondExp_zero_measure : IsCondExp m (0 : Measure[m₀] α) f g :=
  IsCondExp.zero.congr (by simp [EventuallyEq]) (by simp [EventuallyEq])

/-- If the average exists, the constant with that value is the conditional expectation
given the trivial σ-algebra. -/
theorem isCondExp_bot (hf : AverageExists f μ) :
    IsCondExp ⊥ μ f (fun _ ↦ average μ f hf) := by
  have : IsFiniteMeasure μ := ⟨hf.mass_ne_top.lt_top⟩
  refine ⟨aestronglyMeasurable_const, fun _ _ _ ↦ integrableOn_const, fun s hs _ ↦ ?_⟩
  rcases SigmaAlgebra.mem_bot_iff.mp hs with rfl | rfl
  · exact HasBochnerIntegral.empty.completedIntegral_eq.trans
      HasBochnerIntegral.empty.completedIntegral_eq.symm
  · have h := hasBochnerIntegral_const (μ := μ) (average μ f hf)
    rw [measure_smul_average hf] at h
    exact (HasBochnerIntegral.univ_iff.mpr h).completedIntegral_eq.trans
      (HasBochnerIntegral.univ_iff.mpr
        (hasBochnerIntegral_integral hf.integralExists)).completedIntegral_eq.symm

section Complete

variable [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- An integrable, almost everywhere `m`-strongly measurable function vanishes almost everywhere
outside a set of `m` on which the restriction of `μ` to `m` is σ-finite. This reduces statements
about conditional expectations of integrable functions to σ-finite sub-σ-algebras. -/
theorem exists_mem_sigmaFinite_trim_restrict (hm : m ≤ m₀) {g : α → E} (hg : Integrable g μ)
    (hgm : AEStronglyMeasurable[m] g μ) :
    ∃ t ∈ m, SigmaFinite ((μ.restrict t).trim hm) ∧ g =ᵐ[μ.restrict tᶜ] 0 := by
  obtain ⟨u, hu, hgu⟩ := hgm
  have hu_int : Integrable u (μ.trim hm) := (hg.congr hgu).trim hm hu
  obtain ⟨t, ht, hut, hσ⟩ := hu_int.aefinStronglyMeasurable.exists_set_sigmaFinite
  have ht' : t ∈ m := measurableSet_iff_mem.mp ht
  refine ⟨t, ht', by rwa [← restrict_trim hm μ ht'], ?_⟩
  rw [restrict_trim hm μ (m.compl_mem ht')] at hut
  exact EventuallyEq.trans (ae_restrict_of_ae hgu) (ae_eq_of_ae_eq_trim hut)

/-- The representatives of `condExpL1CLM` applied to the class of an integrable function in `L¹`
are conditional expectations of the function. -/
theorem isCondExp_condExpL1CLM (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (hf : Integrable f μ) :
    IsCondExp m μ f (condExpL1CLM E hm μ (hf.toL1 f)) where
  aestronglyMeasurable := aestronglyMeasurable_condExpL1CLM _
  integrableOn s _ _ := (L1.integrable_coeFn _).integrableOn
  completedIntegral_eq s hs _ := by
    apply (L1.completedIntegral_eq_iff_integral_eq _ _).mpr
    rw [setIntegral_condExpL1CLM (hf.toL1 f) hs]
    exact integral_congr_ae (ae_restrict_of_ae hf.coeFn_toL1)
      (L1.integrable_coeFn _).restrict.bochnerIntegralExists

/-- An integrable function has an `m`-strongly measurable conditional expectation given a
sub-σ-algebra `m` on which `μ` is σ-finite. -/
theorem exists_stronglyMeasurable_isCondExp (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hf : Integrable f μ) : ∃ g, StronglyMeasurable[m] g ∧ IsCondExp m μ f g :=
  have h := isCondExp_condExpL1CLM hm hf
  ⟨h.aestronglyMeasurable.mk _, h.aestronglyMeasurable.stronglyMeasurable_mk,
    h.congr_right h.aestronglyMeasurable.ae_eq_mk⟩

/-- An integrable function whose integrals over the sets of `m` in the complement of a set `t ∈ m`
vanish has a conditional expectation given `m` when the restriction of `μ` to `t` is σ-finite on
`m`: the indicator of `t` of a conditional expectation for the measure restricted to `t`. -/
theorem exists_isCondExp_of_setIntegral_compl_eq_zero (hm : m ≤ m₀) {t : Set α} (ht : t ∈ m)
    [SigmaFinite ((μ.restrict t).trim hm)] (hf : Integrable f μ)
    (hft : ∀ s ∈ m, s ⊆ tᶜ → HasBochnerIntegral f 0 (μ.restrict s)) :
    ∃ g, IsCondExp m μ f g := by
  obtain ⟨g, hgm, hg⟩ := exists_stronglyMeasurable_isCondExp (μ := μ.restrict t) hm hf.restrict
  have hg_int : Integrable (t.indicator g) μ :=
    (integrable_indicator_iff (hm ht)).2 (hg.integrable hf.restrict)
  refine ⟨t.indicator g, (hgm.indicator ht).aestronglyMeasurable,
    fun _ _ _ ↦ hg_int.integrableOn, fun s hs _ ↦ ?_⟩
  have hi := hasBochnerIntegral_integral (hf.restrict (s := s)).bochnerIntegralExists
  have hz := hft (s \ t) (by rw [Set.sdiff_eq]; exact m.inter_mem hs (m.compl_mem ht))
    (fun _ hx ↦ hx.2)
  have hi' : HasBochnerIntegral f (integral _ f (hf.restrict (s := s)).bochnerIntegralExists)
      ((μ.restrict t).restrict s) := by
    rw [Measure.restrict_restrict (hm hs)]
    have hs' : HasBochnerIntegral f (integral _ f (hf.restrict (s := s)).bochnerIntegralExists)
        (μ.restrict (s ∩ t) + μ.restrict (s \ t)) := by
      rw [Measure.restrict_inter_add_sdiff s (hm ht)]
      exact hi
    simpa only [sub_zero] using hs'.left_of_add_measure hz
  have hg' := (hg.hasBochnerIntegral_iff hs hf.restrict.integrableOn).mpr hi'
  rw [Measure.restrict_restrict (hm hs)] at hg'
  exact ((hasBochnerIntegral_restrict_indicator_iff (hm ht)).mpr hg').completedIntegral_eq.trans
    hi.completedIntegral_eq.symm

private theorem isCondExp_of_forall_setIntegral_eq_of_complete
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hf : Integrable f μ) (hg_int_finite : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn g s μ)
    (hg_eq : ∀ s ∈ m, μ s < ∞ → HasBochnerIntegral (g - f) 0 (μ.restrict s))
    (hgm : AEStronglyMeasurable[m] g μ) : IsCondExp m μ f g := by
  have h := isCondExp_condExpL1CLM hm hf
  refine h.congr_right ?_
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
    (fun s _ _ ↦ (L1.integrable_coeFn _).integrableOn) hg_int_finite (fun s hs hμs ↦ ?_)
    h.aestronglyMeasurable hgm
  have hi := (hf.restrict (s := s)).hasBochnerIntegral
  have hc := (h.hasBochnerIntegral_iff hs hf.integrableOn).mpr hi
  have he := (hg_eq s hs hμs).add hi
  rw [sub_add_cancel, zero_add] at he
  simpa only [sub_self] using hc.sub he

omit [CompleteSpace E] in
/-- A measurable candidate for the conditional expectation can be verified on finite events
under σ-finiteness on the conditioning σ-algebra. Only the integral of the difference must
exist in the original target. -/
theorem isCondExp_of_forall_setIntegral_eq (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hf : Integrable f μ) (hg_int_finite : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn g s μ)
    (hg_eq : ∀ s ∈ m, μ s < ∞ → HasBochnerIntegral (g - f) 0 (μ.restrict s))
    (hgm : AEStronglyMeasurable[m] g μ) : IsCondExp m μ f g := by
  let j : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hj : IsCondExp m μ (j ∘ f) (j ∘ g) := by
    refine isCondExp_of_forall_setIntegral_eq_of_complete hm (j.integrable_comp hf)
      (fun s hs hμs ↦ j.integrable_comp (hg_int_finite s hs hμs)) ?_
      (j.continuous.comp_aestronglyMeasurable hgm)
    intro s hs hμs
    simpa only [Function.comp_def, Pi.sub_def, map_sub, map_zero] using
      (hg_eq s hs hμs).continuousLinearMap j
  exact IsCondExp.of_comp_toComplL hm hf hgm hj

/-- For an almost everywhere `m`-measurable function `G` that is finite almost everywhere and a
null-measurable set `t` of finite measure, `fun x ↦ (G x).toReal` is a conditional expectation of
the indicator of `t` given a sub-σ-algebra `m`, that is, a conditional probability of `t`, exactly
when `G` integrates over each set of `m` to the measure of its intersection with `t`. -/
theorem isCondExp_indicator_toReal_iff (hm : m ≤ m₀) {t : Set α} (ht : NullMeasurableSet t μ)
    (hμt : μ t ≠ ∞) {G : α → ℝ≥0∞} (hG : AEStronglyMeasurable[m] G μ)
    (hG_fin : ∀ᵐ x ∂μ, G x ≠ ∞) :
    IsCondExp m μ (t.indicator fun _ ↦ (1 : ℝ)) (fun x ↦ (G x).toReal) ↔
      ∀ s ∈ m, ∫⁻ x in s, G x ∂μ = μ (s ∩ t) := by
  -- it suffices to treat an `m`-measurable modification of `G`
  wlog hGm : Measurable[m] G generalizing G with h_meas
  · obtain ⟨G', hG'm, hGG'⟩ := hG
    have h_toReal : (fun x ↦ (G x).toReal) =ᵐ[μ] fun x ↦ (G' x).toReal :=
      hGG'.fun_comp ENNReal.toReal
    have h_lint (s : Set α) : ∫⁻ x in s, G x ∂μ = ∫⁻ x in s, G' x ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae hGG')
    have hG'_fin : ∀ᵐ x ∂μ, G' x ≠ ∞ := by
      filter_upwards [hG_fin, hGG'] with x hx hx' using hx' ▸ hx
    simp_rw [h_lint]
    exact ⟨fun h ↦ (h_meas hG'm.aestronglyMeasurable hG'_fin hG'm.measurable).1
        (h.congr_right h_toReal),
      fun h ↦ ((h_meas hG'm.aestronglyMeasurable hG'_fin hG'm.measurable).2 h).congr_right
        h_toReal.symm⟩
  have hG' : Measurable G := hGm.mono hm le_rfl
  have h_indic : Integrable (t.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrableOn_const hμt).integrable_indicator₀ ht
  have h_fin {s : Set α} : μ (s ∩ t) ≠ ∞ :=
    ne_top_of_le_ne_top hμt (measure_mono Set.inter_subset_right)
  have h_ind {s : Set α} (hs : s ∈ m) :
      HasBochnerIntegral (t.indicator fun _ ↦ (1 : ℝ)) (μ.real (s ∩ t)) (μ.restrict s) := by
    apply (hasBochnerIntegral_indicator_iff₀ (ht.mono Measure.restrict_le_self)).mpr
    rw [Measure.restrict_restrict' (hm hs), Set.inter_comm]
    exact hasBochnerIntegral_one_restrict (ne_top_of_le_ne_top hμt
      (measure_mono Set.inter_subset_left))
  constructor
  · intro h s hs
    have h_int : Integrable (fun x ↦ (G x).toReal) (μ.restrict s) := (h.integrable h_indic).restrict
    have he := (h.hasBochnerIntegral_iff hs h_indic.integrableOn).mpr (h_ind hs)
    rw [← ENNReal.ofReal_toReal h_fin, ← measureReal_def, ← he.integral_eq,
      ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun x ↦ ENNReal.toReal_nonneg)]
    exact setLIntegral_congr_fun_ae (measurableSet_iff_mem.mpr (hm hs))
      (hG_fin.mono fun x hx _ ↦ (ENNReal.ofReal_toReal hx).symm)
  · intro h
    have h_int (s : Set α) (hs : s ∈ m) : IntegrableOn (fun x ↦ (G x).toReal) s μ :=
      integrable_toReal_of_lintegral_ne_top hG'.aemeasurable (by rw [h s hs]; exact h_fin)
    refine ⟨hGm.ennreal_toReal.aestronglyMeasurable, fun s hs _ ↦ h_int s hs, fun s hs _ ↦ ?_⟩
    apply (L1.completedIntegral_eq_iff_integral_eq _ _).mpr
    rw [integral_toReal (μ := μ.restrict s) hG'.aemeasurable (by rw [h s hs]; exact h_fin),
      h s hs, (h_ind hs).integral_eq, measureReal_def]

/-- The conditional expectation of an `L²` function in the sense of `condExpL2`, the orthogonal
projection on the almost everywhere `m`-measurable functions, is a conditional expectation of an
integrable square-integrable function. -/
lemma MemLp.isCondExp_condExpL2 [InnerProductSpace 𝕜 E] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) :
    IsCondExp m μ f (condExpL2 E 𝕜 hm hf2.toLp) := by
  refine isCondExp_of_forall_setIntegral_eq hm hf1
    (fun s hs htop ↦ integrableOn_condExpL2_of_measure_ne_top hm htop.ne _) (fun s hs htop ↦ ?_)
    (aestronglyMeasurable_condExpL2 hm _)
  have hi := (hf1.restrict (s := s)).hasBochnerIntegral
  have hp := hasBochnerIntegral_condExpL2 (𝕜 := 𝕜) hm (hf2.toLp f) hs htop.ne
    (hi.congr (ae_restrict_of_ae hf2.coeFn_toLp.symm))
  simpa only [sub_self] using hp.sub hi

end Complete

namespace IsCondExp

private theorem hasSum_of_sigmaFinite [CompleteSpace E] {ι : Type*} [Countable ι] (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] {f g : ι → α → E}
    (h : ∀ i, IsCondExp m μ (f i) (g i)) (hf₀ : ∀ i, AEStronglyMeasurable (f i) μ)
    (hf' : ∑' i, ∫⁻ a, ‖f i a‖ₑ ∂μ ≠ ∞) {u v : α → E}
    (hu : ∀ᵐ a ∂μ, HasSum (fun i ↦ f i a) (u a)) (hv : IsCondExp m μ u v) :
    ∀ᵐ a ∂μ, HasSum (fun i ↦ g i a) (v a) := by
  have hf (i : ι) : Integrable (f i) μ := ⟨hf₀ i, (ENNReal.le_tsum i).trans_lt hf'.lt_top⟩
  let F (i : ι) := (hf i).toL1 (f i)
  have hF : ∑' i, ‖F i‖ₑ ≠ ∞ := by simpa only [F, Integrable.enorm_toL1] using hf'
  obtain ⟨w, hw⟩ := Summable.of_enorm hF
  have hwu : (w : α → E) =ᵐ[μ] u := by
    filter_upwards [Lp.hasSum_coeFn hF hw, ae_all_iff.2 fun i ↦ (hf i).coeFn_toL1, hu]
      with a ha ha' hua
    exact ha.unique (hua.congr_fun ha')
  let T := condExpL1CLM E hm μ
  have hTv : T w =ᵐ[μ] v := by
    have hw' := (isCondExp_condExpL1CLM hm (L1.integrable_coeFn w)).congr_left hwu
    rw [Integrable.toL1_coeFn] at hw'
    exact hw'.ae_eq hm ((L1.integrable_coeFn w).congr hwu) hv
  have hTF : ∀ᵐ a ∂μ, ∀ i, T (F i) a = g i a :=
    ae_all_iff.2 fun i ↦ (isCondExp_condExpL1CLM hm (hf i)).ae_eq hm (hf i) (h i)
  have hbound : ∑' i, ‖T (F i)‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top hF ?_
    gcongr with i
    exact enorm_le_iff_norm_le.mpr (by
      simpa using T.le_of_opNorm_le norm_condExpL1CLM_le (F i))
  filter_upwards [hTF, Lp.hasSum_coeFn hbound (hw.mapL T), hTv] with a h₁ h₂ h₃
  rw [← h₃]
  exact h₂.congr_fun fun i ↦ (h₁ i).symm

/-- **Locality**: a conditional expectation of `f` given a sub-σ-algebra `m` is one for the measure
restricted to a set `s ∈ m`. -/
theorem restrict (hm : m ≤ m₀) (h : IsCondExp m μ f g) (hs : s ∈ m) :
    IsCondExp m (μ.restrict s) f g where
  aestronglyMeasurable := h.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  integrableOn t ht hf := by
    rw [IntegrableOn, Measure.restrict_restrict (hm ht)] at hf ⊢
    exact h.integrableOn _ (m.inter_mem ht hs) hf
  completedIntegral_eq t ht hf := by
    have key : ∀ (hft : Integrable f ((μ.restrict s).restrict t))
        (hgt : Integrable g ((μ.restrict s).restrict t)),
        L1.completedIntegral (hgt.toL1 g) = L1.completedIntegral (hft.toL1 f) := by
      rw [Measure.restrict_restrict (hm ht)]
      exact fun hft _ ↦ h.completedIntegral_eq _ (m.inter_mem ht hs) hft
    apply key

private theorem norm_toL1_le_of_complete [CompleteSpace E] (hm : m ≤ m₀) (h : IsCondExp m μ f g)
    (hf : Integrable f μ) : ‖(h.integrable hf).toL1 g‖ ≤ ‖hf.toL1 f‖ := by
  obtain ⟨s, hs, hσ, hz⟩ :=
    exists_mem_sigmaFinite_trim_restrict hm (h.integrable hf) h.aestronglyMeasurable
  let T := condExpL1CLM E hm (μ.restrict s)
  have he : T (hf.restrict.toL1 f) = (h.integrable hf).restrict.toL1 g := by
    apply Lp.ext
    exact ((isCondExp_condExpL1CLM hm hf.restrict).ae_eq hm hf.restrict
      (h.restrict hm hs)).trans (h.integrable hf).restrict.coeFn_toL1.symm
  have hle : ‖((h.integrable hf).restrict (s := s)).toL1 g‖ ≤
      ‖(hf.restrict (s := s)).toL1 f‖ := by
    rw [← he]
    simpa using T.le_of_opNorm_le norm_condExpL1CLM_le (hf.restrict.toL1 f)
  have hz' : ∫⁻ a in sᶜ, ‖g a‖ₑ ∂μ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hz] with a ha
    simp [ha]
  rw [← enorm_le_iff_norm_le, Integrable.enorm_toL1, Integrable.enorm_toL1,
    ← lintegral_add_compl _ (hm hs), hz', add_zero]
  rw [← enorm_le_iff_norm_le, Integrable.enorm_toL1, Integrable.enorm_toL1] at hle
  exact hle.trans (lintegral_mono' Measure.restrict_le_self le_rfl)

open UniformSpace in
/-- The L¹ norm of a supplied version never exceeds the L¹ norm of the input, even if
the conditioning σ-algebra is not σ-finite. -/
theorem norm_toL1_le (hm : m ≤ m₀) (h : IsCondExp m μ f g)
    (hf : Integrable f μ) : ‖(h.integrable hf).toL1 g‖ ≤ ‖hf.toL1 f‖ := by
  let j : E →L[ℝ] Completion E := Completion.toComplL
  have hle := (h.comp_continuousLinearMap hf j).norm_toL1_le_of_complete hm
    (j.integrable_comp hf)
  simpa only [Integrable.norm_toL1_eq_lintegral_norm, Function.comp_apply, j,
    Completion.coe_toComplL, Completion.norm_coe] using hle

private theorem restrict_toL1 (s : Set α) (hf : Integrable f μ) :
    LpToLpRestrictCLM α E ℝ μ 1 s (hf.toL1 f) = hf.restrict.toL1 f := by
  apply Lp.ext
  exact (LpToLpRestrictCLM_coeFn ℝ s _).trans
    (EventuallyEq.trans (ae_restrict_of_ae hf.coeFn_toL1) hf.restrict.coeFn_toL1.symm)

/-- Given input convergence in L¹, the supplied conditional expectations converge in L¹
to a conditional expectation of the limit. -/
theorem exists_tendsto_toL1 [CompleteSpace E] (hm : m ≤ m₀) {F G : ℕ → α → E}
    (hFG : ∀ n, IsCondExp m μ (F n) (G n)) (hF : ∀ n, Integrable (F n) μ)
    (hf : Integrable f μ)
    (hlim : Tendsto (fun n ↦ (hF n).toL1 (F n)) atTop (𝓝 (hf.toL1 f))) :
    ∃ g : α →₁[μ] E, IsCondExp m μ f g ∧
      Tendsto (fun n ↦ ((hFG n).integrable (hF n)).toL1 (G n)) atTop (𝓝 g) := by
  have hG n := (hFG n).integrable (hF n)
  have hc : CauchySeq (fun n ↦ (hG n).toL1 (G n)) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq ε hε
    refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
    rw [_root_.dist_eq_norm, _root_.dist_eq_norm]
    exact ((hFG n).sub (hFG N) (.inl (hF n))).norm_toL1_le hm ((hF n).sub (hF N))
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, ⟨?_, fun _ _ _ ↦ (L1.integrable_coeFn g).integrableOn, ?_⟩, hg⟩
  · exact (isClosed_aestronglyMeasurable hm).mem_of_tendsto hg (.of_forall fun n ↦
      (hFG n).aestronglyMeasurable.congr (hG n).coeFn_toL1.symm)
  · intro s hs _
    let T := L1.completedIntegral.comp (LpToLpRestrictCLM α E ℝ μ 1 s)
    have h := tendsto_nhds_unique ((T.continuous.tendsto _).comp hg)
      (((T.continuous.tendsto _).comp hlim).congr' (Eventually.of_forall fun n ↦ by
        simp only [Function.comp_apply, T, ContinuousLinearMap.comp_apply, restrict_toL1]
        exact ((hFG n).completedIntegral_eq s hs (hF n).integrableOn).symm))
    rw [← restrict_toL1 s (L1.integrable_coeFn g), Integrable.toL1_coeFn, ← restrict_toL1 s hf]
    exact h

/-- Dominated convergence for supplied versions in a Banach space. Only the inputs need
a common integrable bound. The output limit need only be specified almost everywhere. -/
theorem of_tendsto [CompleteSpace E] (hm : m ≤ m₀) {F G : ℕ → α → E}
    (hFG : ∀ n, IsCondExp m μ (F n) (G n))
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ) (bF : α → ℝ) (hbF : Integrable bF μ)
    (hF_bound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bF x)
    (hF : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hG : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x))) :
    IsCondExp m μ f g := by
  have hF_int n : Integrable (F n) μ := hbF.mono' (hF_meas n) (hF_bound n)
  have hf : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ hF_meas hF,
      hasFiniteIntegral_of_dominated_convergence hbF.hasFiniteIntegral hF_bound hF⟩
  obtain ⟨v, hv, hlim⟩ := exists_tendsto_toL1 hm hFG hF_int hf
    (tendsto_toL1_of_dominated_convergence hF_int hf hbF hF_bound hF)
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  apply hv.congr_right
  filter_upwards [hsub, hG, ae_all_iff.2 fun n ↦ ((hFG n).integrable (hF_int n)).coeFn_toL1]
    with x hx hx' heq
  exact tendsto_nhds_unique (hx.congr fun n ↦ heq (ns n)) (hx'.comp hns.tendsto_atTop)

open UniformSpace in
/-- For incomplete targets, an almost everywhere `m`-strongly measurable limit of the
versions still suffices. No integrable bound on the versions is required. -/
theorem of_tendsto_of_aestronglyMeasurable (hm : m ≤ m₀) {F G : ℕ → α → E}
    (hFG : ∀ n, IsCondExp m μ (F n) (G n))
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ) (bF : α → ℝ) (hbF : Integrable bF μ)
    (hF_bound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bF x)
    (hF : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hG : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)))
    (hgm : AEStronglyMeasurable[m] g μ) : IsCondExp m μ f g := by
  let j : E →L[ℝ] Completion E := Completion.toComplL
  have hF_int n : Integrable (F n) μ := hbF.mono' (hF_meas n) (hF_bound n)
  have hf : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ hF_meas hF,
      hasFiniteIntegral_of_dominated_convergence hbF.hasFiniteIntegral hF_bound hF⟩
  have hj : IsCondExp m μ (j ∘ f) (j ∘ g) := by
    refine of_tendsto hm (fun n ↦ (hFG n).comp_continuousLinearMap (hF_int n) j)
      (fun n ↦ j.continuous.comp_aestronglyMeasurable (hF_meas n)) bF hbF ?_ ?_ ?_
    · simpa only [Function.comp_apply, j, Completion.coe_toComplL, Completion.norm_coe]
        using hF_bound
    · exact hF.mono fun _ hx ↦ (j.continuous.tendsto _).comp hx
    · exact hG.mono fun _ hx ↦ (j.continuous.tendsto _).comp hx
  exact of_comp_toComplL hm hf hgm hj

/-- Dominated convergence for versions taking values in a space that embeds as a Borel
subset of a completely metrizable space. In particular, one can use the canonical embedding
into the completion if its range is Borel. No measurability proof for `g` is needed. -/
theorem of_tendsto_of_borel_range {Y : Type*} [TopologicalSpace Y]
    [IsCompletelyMetrizableSpace Y] {j : E → Y}
    (hj : Topology.IsEmbedding j) (hr : Set.range j ∈ borel Y)
    (hm : m ≤ m₀) {F G : ℕ → α → E}
    (hFG : ∀ n, IsCondExp m μ (F n) (G n))
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ) (bF : α → ℝ) (hbF : Integrable bF μ)
    (hF_bound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bF x)
    (hF : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hG : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x))) :
    IsCondExp m μ f g :=
  of_tendsto_of_aestronglyMeasurable hm hFG hF_meas bF hbF hF_bound hF hG
    (hj.aestronglyMeasurable_of_tendsto_ae hr (fun n ↦ (hFG n).aestronglyMeasurable) hG)

private theorem hasSum_complete [CompleteSpace E] {ι : Type*} [Countable ι] (hm : m ≤ m₀)
    {f g : ι → α → E}
    (h : ∀ i, IsCondExp m μ (f i) (g i)) (hf₀ : ∀ i, AEStronglyMeasurable (f i) μ)
    (hf' : ∑' i, ∫⁻ a, ‖f i a‖ₑ ∂μ ≠ ∞) {u v : α → E}
    (hu : ∀ᵐ a ∂μ, HasSum (fun i ↦ f i a) (u a)) (hv : IsCondExp m μ u v) :
    ∀ᵐ a ∂μ, HasSum (fun i ↦ g i a) (v a) := by
  -- Localize once per version. Only their simultaneous zero set remains.
  have localize (w : α → E) (hw : Integrable w μ) (hw' : AEStronglyMeasurable[m] w μ) :
      ∀ᵐ a ∂μ, w a = 0 ∨ HasSum (fun i ↦ g i a) (v a) := by
    obtain ⟨t, ht, hσ, hzero⟩ := exists_mem_sigmaFinite_trim_restrict hm hw hw'
    apply ae_of_ae_restrict_of_ae_restrict_compl t
    · have hbound : ∑' i, ∫⁻ a, ‖f i a‖ₑ ∂μ.restrict t ≠ ∞ := by
        refine ne_top_of_le_ne_top hf' (ENNReal.tsum_le_tsum fun i ↦ ?_)
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      exact (hasSum_of_sigmaFinite hm (fun i ↦ (h i).restrict hm ht)
        (fun i ↦ (hf₀ i).mono_measure Measure.restrict_le_self) hbound
        (ae_restrict_of_ae hu) (hv.restrict hm ht)).mono fun _ ↦ Or.inr
    · exact hzero.mono fun _ ↦ Or.inl
  have hf (i : ι) : Integrable (f i) μ := ⟨hf₀ i, (ENNReal.le_tsum i).trans_lt hf'.lt_top⟩
  filter_upwards [localize v (hv.integrable (integrable_of_hasSum hf₀ hf' hu))
    hv.aestronglyMeasurable, ae_all_iff.2 fun i ↦
      localize (g i) ((h i).integrable (hf i)) (h i).aestronglyMeasurable] with a ha hai
  by_contra hn
  apply hn
  rw [ha.resolve_right hn, show (fun i ↦ g i a) = 0 from funext fun i ↦ (hai i).resolve_right hn]
  exact hasSum_zero

open UniformSpace in
/-- Countable additivity of conditional expectation for series with summable L¹ norms.
The versions of the terms and of the sum are given. Passing to the completion therefore
only needs to reflect convergence at a specified limit in the original space. -/
theorem hasSum {ι : Type*} [Countable ι] (hm : m ≤ m₀)
    {f g : ι → α → E}
    (h : ∀ i, IsCondExp m μ (f i) (g i)) (hf₀ : ∀ i, AEStronglyMeasurable (f i) μ)
    (hf' : ∑' i, ∫⁻ a, ‖f i a‖ₑ ∂μ ≠ ∞) {u v : α → E}
    (hu : ∀ᵐ a ∂μ, HasSum (fun i ↦ f i a) (u a)) (hv : IsCondExp m μ u v) :
    ∀ᵐ a ∂μ, HasSum (fun i ↦ g i a) (v a) := by
  let j : E →L[ℝ] Completion E := Completion.toComplL
  have hf (i : ι) : Integrable (f i) μ := ⟨hf₀ i, (ENNReal.le_tsum i).trans_lt hf'.lt_top⟩
  have hfj (i : ι) := (j.integrable_comp (hf i)).aestronglyMeasurable
  have hnorm : ∑' i, ∫⁻ a, ‖(j ∘ f i) a‖ₑ ∂μ ≠ ∞ := by
    simpa only [Function.comp_apply, j, Completion.coe_toComplL, Completion.enorm_coe] using hf'
  have huj : ∀ᵐ a ∂μ, HasSum (fun i ↦ (j ∘ f i) a) ((j ∘ u) a) :=
    hu.mono fun _ ha ↦ ha.mapL j
  have hui : Integrable u μ := by
    have hj := (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E).isometry
    apply (LipschitzWith.integrable_comp_iff_of_antilipschitz (g := j) hj.lipschitzWith
      hj.antilipschitzWith j.map_zero).mp
    exact integrable_of_hasSum hfj hnorm huj
  have hsum := hasSum_complete (E := Completion E) hm
    (fun i ↦ (h i).comp_continuousLinearMap (hf i) j)
    hfj hnorm huj (hv.comp_continuousLinearMap hui j)
  filter_upwards [hsum] with a ha
  rw [← (Completion.isDenseInducing_toCompl E).hasSum_iff]
  exact ha

variable [CompleteSpace E]
variable [PartialOrder E] [ClosedIciTopology E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

private theorem mono_of_sigmaFinite (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (h : IsCondExp m μ f g) (h' : IsCondExp m μ f' g') (hf : Integrable f μ)
    (hf' : Integrable f' μ) (hff' : f ≤ᵐ[μ] f') : g ≤ᵐ[μ] g' := by
  have h₁ := (isCondExp_condExpL1CLM hm hf).ae_eq hm hf h
  have h₂ := (isCondExp_condExpL1CLM hm hf').ae_eq hm hf' h'
  refine h₁.symm.trans_le (EventuallyLE.trans_eq ?_ h₂)
  exact (Lp.coeFn_le _ _).2 (condExpL1CLM_mono ((Lp.coeFn_le _ _).1 <|
    hf.coeFn_toL1.trans_le (hff'.trans_eq hf'.coeFn_toL1.symm)))

/-- Conditional expectations of integrable functions given a sub-σ-algebra are monotone. No
σ-finiteness is needed: conditional expectations of integrable functions vanish outside a set of
`m` on which the restriction of `μ` to `m` is σ-finite. -/
theorem mono (hm : m ≤ m₀) (h : IsCondExp m μ f g) (h' : IsCondExp m μ f' g')
    (hf : Integrable f μ) (hf' : Integrable f' μ) (hff' : f ≤ᵐ[μ] f') : g ≤ᵐ[μ] g' := by
  obtain ⟨t₁, ht₁, hσ₁, hg₁⟩ :=
    exists_mem_sigmaFinite_trim_restrict hm (h.integrable hf) h.aestronglyMeasurable
  obtain ⟨t₂, ht₂, hσ₂, hg₂⟩ :=
    exists_mem_sigmaFinite_trim_restrict hm (h'.integrable hf') h'.aestronglyMeasurable
  have ht : t₁ ∪ t₂ ∈ m := m.union_mem ht₁ ht₂
  have hσ : SigmaFinite ((μ.restrict (t₁ ∪ t₂)).trim hm) := by
    rw [← restrict_trim hm μ ht]
    rw [← restrict_trim hm μ ht₁] at hσ₁
    rw [← restrict_trim hm μ ht₂] at hσ₂
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_union_le (μ := μ.trim hm) t₁ t₂)
  have h_on : g ≤ᵐ[μ.restrict (t₁ ∪ t₂)] g' :=
    mono_of_sigmaFinite hm (h.restrict hm ht) (h'.restrict hm ht) hf.restrict hf'.restrict
      (ae_restrict_of_ae hff')
  have h_off : g ≤ᵐ[μ.restrict (t₁ ∪ t₂)ᶜ] g' := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.compl_subset_compl.2 Set.subset_union_left) hg₁,
      ae_restrict_of_ae_restrict_of_subset
        (Set.compl_subset_compl.2 Set.subset_union_right) hg₂] with x hx hx'
    simp [hx, hx']
  exact ae_of_ae_restrict_of_ae_restrict_compl _ h_on h_off

/-- A conditional expectation of a nonnegative integrable function given a sub-σ-algebra is
nonnegative. -/
theorem nonneg (hm : m ≤ m₀) (h : IsCondExp m μ f g) (hf : Integrable f μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] g :=
  zero.mono hm h (integrable_zero _ _ _) hf hf_nonneg

/-- A conditional expectation of a nonpositive integrable function given a sub-σ-algebra is
nonpositive. -/
theorem nonpos (hm : m ≤ m₀) (h : IsCondExp m μ f g) (hf : Integrable f μ)
    (hf_nonpos : f ≤ᵐ[μ] 0) : g ≤ᵐ[μ] 0 :=
  h.mono hm zero hf (integrable_zero _ _ _) hf_nonpos

/-- An integrable function between `0` and an integrable function with a conditional expectation
given a sub-σ-algebra has a nonnegative conditional expectation. No σ-finiteness is needed: the
conditional expectation of the larger function vanishes outside a set of `m` on which `μ` is
σ-finite, so the integrals of both functions over the sets of `m` outside it vanish. -/
theorem exists_isCondExp_of_nonneg_of_le (hm : m ≤ m₀) (h' : IsCondExp m μ f' g')
    (hf : Integrable f μ) (hf' : Integrable f' μ) (hf0 : 0 ≤ᵐ[μ] f) (hff' : f ≤ᵐ[μ] f') :
    ∃ g, IsCondExp m μ f g ∧ 0 ≤ᵐ[μ] g := by
  obtain ⟨t, ht, hσ, hgt⟩ :=
    exists_mem_sigmaFinite_trim_restrict hm (h'.integrable hf') h'.aestronglyMeasurable
  obtain ⟨g, hg⟩ := exists_isCondExp_of_setIntegral_compl_eq_zero hm ht hf fun s hs hst ↦ by
    apply (integral_eq_iff_hasBochnerIntegral hf.restrict.bochnerIntegralExists).mp
    have hf's : HasBochnerIntegral f' 0 (μ.restrict s) := by
      apply (h'.hasBochnerIntegral_iff hs hf'.integrableOn).mp
      exact HasBochnerIntegral.zero.congr
        (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hst hgt))
    exact le_antisymm
      ((hasBochnerIntegral_integral hf.restrict.bochnerIntegralExists).mono
        hf's (ae_restrict_of_ae hff'))
      (integral_nonneg_of_ae (ae_restrict_of_ae hf0) hf.restrict.bochnerIntegralExists)
  exact ⟨g, hg, hg.nonneg hm hf hf0⟩

end IsCondExp

/-! ### The domain -/

namespace HasUniqueCondExp

/-- A conditional expectation of an integrable function given a sub-σ-algebra makes it unique. -/
theorem of_isCondExp (hm : m ≤ m₀) (hf : Integrable f μ) (hg : IsCondExp m μ f g) :
    HasUniqueCondExp m μ f where
  le_eventuallySigmaAlgebra := hm.trans _root_.le_eventuallySigmaAlgebra
  exists_isCondExp := ⟨g, hg⟩
  ae_eq_of_isCondExp _ _ h₁ h₂ := h₁.ae_eq hm hf h₂

/-- Full conditioning preserves every integrable function, even in an incomplete target. -/
theorem self (hf : Integrable f μ) : HasUniqueCondExp m₀ μ f :=
  of_isCondExp le_rfl hf (isCondExp_self hf.aestronglyMeasurable)

/-- In a complete target, an integrable function has a unique conditional expectation given a
sub-σ-algebra on which the measure is σ-finite. -/
theorem of_integrable [CompleteSpace E] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hf : Integrable f μ) :
    HasUniqueCondExp m μ f :=
  of_isCondExp hm hf (isCondExp_condExpL1CLM hm hf)

/-- An integrable function between `0` and an integrable function with a unique conditional
expectation given a sub-σ-algebra has a unique conditional expectation. -/
theorem of_nonneg_of_le [CompleteSpace E] [PartialOrder E] [ClosedIciTopology E]
    [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] (hm : m ≤ m₀) (h' : HasUniqueCondExp m μ f') (hf : Integrable f μ)
    (hf' : Integrable f' μ) (hf0 : 0 ≤ᵐ[μ] f) (hff' : f ≤ᵐ[μ] f') : HasUniqueCondExp m μ f :=
  let ⟨_, hg'⟩ := h'.exists_isCondExp
  let ⟨_, hg, _⟩ := hg'.exists_isCondExp_of_nonneg_of_le hm hf hf' hf0 hff'
  of_isCondExp hm hf hg

theorem congr (h : HasUniqueCondExp m μ f) (hf : f =ᵐ[μ] f') : HasUniqueCondExp m μ f' where
  le_eventuallySigmaAlgebra := h.le_eventuallySigmaAlgebra
  exists_isCondExp := let ⟨g, hg⟩ := h.exists_isCondExp; ⟨g, hg.congr_left hf⟩
  ae_eq_of_isCondExp _ _ h₁ h₂ :=
    h.ae_eq_of_isCondExp (h₁.congr_left hf.symm) (h₂.congr_left hf.symm)

theorem neg (h : HasUniqueCondExp m μ f) : HasUniqueCondExp m μ (-f) where
  le_eventuallySigmaAlgebra := h.le_eventuallySigmaAlgebra
  exists_isCondExp := let ⟨g, hg⟩ := h.exists_isCondExp; ⟨-g, hg.neg⟩
  ae_eq_of_isCondExp g₁ g₂ h₁ h₂ := by
    filter_upwards [h.ae_eq_of_isCondExp (by simpa using h₁.neg) (by simpa using h₂.neg)]
      with x hx
    simpa using hx

/-- Translation by an integrable input with a given version preserves uniqueness. -/
theorem add_of_integrable_left (h : IsCondExp m μ f g) (h' : HasUniqueCondExp m μ f')
    (hf : Integrable f μ) : HasUniqueCondExp m μ (f + f') where
  le_eventuallySigmaAlgebra := h'.le_eventuallySigmaAlgebra
  exists_isCondExp := by
    obtain ⟨g', hg'⟩ := h'.exists_isCondExp
    exact ⟨g + g', h.add hg' (.inl hf)⟩
  ae_eq_of_isCondExp g₁ g₂ h₁ h₂ := by
    have aux {u} (hu : IsCondExp m μ (f + f') u) : IsCondExp m μ f' (u - g) := by
      simpa only [add_sub_cancel_left] using hu.sub h (.inr hf)
    filter_upwards [h'.ae_eq_of_isCondExp (aux h₁) (aux h₂)] with x hx
    exact sub_left_injective hx

theorem add (h : HasUniqueCondExp m μ f) (h' : HasUniqueCondExp m μ f')
    (hf : Integrable f μ ∨ Integrable f' μ) : HasUniqueCondExp m μ (f + f') := by
  rcases hf with hf | hf'
  · obtain ⟨_, hg⟩ := h.exists_isCondExp
    exact add_of_integrable_left hg h' hf
  · obtain ⟨_, hg'⟩ := h'.exists_isCondExp
    rw [add_comm]
    exact add_of_integrable_left hg' h hf'

theorem sub (h : HasUniqueCondExp m μ f) (h' : HasUniqueCondExp m μ f')
    (hf : Integrable f μ ∨ Integrable f' μ) : HasUniqueCondExp m μ (f - f') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg (hf.imp_right Integrable.neg)

theorem finsetSum {ι : Type*} {t : Finset ι} {f : ι → α → E} (hm : m ≤ m₀)
    (h : ∀ i ∈ t, HasUniqueCondExp m μ (f i))
    (hf : Set.Subsingleton {i | i ∈ t ∧ ¬ Integrable (f i) μ}) :
    HasUniqueCondExp m μ (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using of_isCondExp hm (integrable_zero α E μ) IsCondExp.zero
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]
    have hi := Finset.mem_insert_self i t
    refine (h i hi).add (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      (fun _ hj _ hk ↦ hf ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩
        ⟨Finset.mem_insert_of_mem hk.1, hk.2⟩)) ?_
    refine or_iff_not_imp_left.mpr fun hfi ↦ integrable_finsetSum' _ fun j hj ↦ ?_
    exact by_contra fun hfj ↦ hit ((hf ⟨Finset.mem_insert_of_mem hj, hfj⟩ ⟨hi, hfi⟩) ▸ hj)

theorem smul [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (h : HasUniqueCondExp m μ f) {c : 𝕜}
    (hc : c ≠ 0) : HasUniqueCondExp m μ (c • f) where
  le_eventuallySigmaAlgebra := h.le_eventuallySigmaAlgebra
  exists_isCondExp := let ⟨g, hg⟩ := h.exists_isCondExp; ⟨c • g, hg.smul c⟩
  ae_eq_of_isCondExp g₁ g₂ h₁ h₂ := by
    have h_inv {g : α → E} (hg : IsCondExp m μ (c • f) g) : IsCondExp m μ f (c⁻¹ • g) := by
      simpa only [smul_smul, inv_mul_cancel₀ (ha := hc.isUnit), one_smul] using hg.smul c⁻¹
    filter_upwards [h.ae_eq_of_isCondExp (h_inv h₁) (h_inv h₂)] with x hx
    exact smul_right_injective E (inv_ne_zero (ha := hc.isUnit)) hx

end HasUniqueCondExp

/-- An integrable function admits a conditional expectation given the trivial σ-algebra on
a probability space exactly when its integral belongs to the original space. -/
theorem hasUniqueCondExp_bot_iff [IsProbabilityMeasure μ] (hf : Integrable f μ) :
    HasUniqueCondExp ⊥ μ f ↔ BochnerIntegralExists f μ := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_isCondExp
    obtain ⟨u, hu, hgu⟩ := hg.aestronglyMeasurable
    obtain ⟨v, rfl⟩ := stronglyMeasurable_bot_iff.mp hu
    exact ⟨v, (isCondExp_bot_const_iff hf v).mp (hg.congr_right hgu)⟩
  · rintro ⟨v, hv⟩
    exact .of_isCondExp bot_le hf ((isCondExp_bot_const_iff hf v).mpr hv)

/-- `has_unique_cond_exp` proves `HasUniqueCondExp m μ f`, the domain of the conditional
expectation `μ[f | m]`. It tries a hypothesis, full conditioning and then, in a complete
target, `HasUniqueCondExp.of_integrable`, whose
sub-σ-algebra and integrability hypotheses it proves with `sub_sigma_algebra` and `integrability`
and whose σ-finiteness it finds by instance search, then `HasUniqueCondExp.of_isCondExp` with a
conditional expectation from a hypothesis. Later files extend it with `macro_rules`. -/
syntax (name := hasUniqueCondExp) "has_unique_cond_exp" : tactic

macro_rules
  | `(tactic| has_unique_cond_exp) => `(tactic| first
    | done
    | assumption
    | exact MeasureTheory.HasUniqueCondExp.self (by integrability)
    | exact MeasureTheory.HasUniqueCondExp.of_integrable (by sub_sigma_algebra) (by integrability)
    | exact MeasureTheory.HasUniqueCondExp.of_isCondExp (by sub_sigma_algebra) (by integrability)
        (by assumption)
    | fail "this function needs a proof `HasUniqueCondExp m μ f` that it has a conditional \
        expectation given `m`, unique almost everywhere, for example from its integrability and \
        the σ-finiteness of `μ` on `m` in a complete target")

/-! ### The conditional expectation as an almost everywhere class -/

/-- Some germ along `ae μ` is represented by a conditional expectation of `f`. By the uniqueness in
`HasUniqueCondExp m μ f`, such a germ is unique. -/
theorem exists_germ_isCondExp (h : HasUniqueCondExp m μ f) :
    ∃ φ : (ae μ).Germ E, ∃ g, IsCondExp m μ f g ∧ g ∈ φ :=
  let ⟨g, hg⟩ := h.exists_isCondExp
  ⟨g, g, hg, Germ.coe_mem g⟩

variable (m) in
/-- The conditional expectation of `f` given the σ-algebra `m` with respect to `μ`, with notation
`μ[f | m]`: the almost everywhere class of the conditional expectations of `f`, as a germ along
`ae μ`. A function `g` represents it, written `g ∈ μ[f | m]`, exactly when it is a conditional
expectation of `f` (`MeasureTheory.mem_condExp_iff`).

It takes a proof of `HasUniqueCondExp m μ f`, its exact domain, which the tactic
`has_unique_cond_exp` finds for an integrable `f` under full conditioning, or in a complete
target for a sub-σ-algebra on which `μ` is σ-finite. -/
@[wikidata Q772232]
noncomputable def condExp (μ : Measure[m₀] α) (f : α → E)
    (h : HasUniqueCondExp m μ f := by has_unique_cond_exp) : (ae μ).Germ E :=
  (exists_germ_isCondExp h).choose

@[inherit_doc MeasureTheory.condExp]
scoped macro:max μ:term noWs "[" f:term " | " m:term "]" : term =>
  `(MeasureTheory.condExp $m $μ $f)

/-- Unexpander for `μ[f | m]` notation. -/
@[app_unexpander MeasureTheory.condExp]
meta def condExpUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $m $μ $f $_) => `($μ[$f|$m])
  | _ => throw ()

/-- Every conditional expectation of `f` represents `μ[f | m]`. -/
theorem IsCondExp.mem_condExp (h : HasUniqueCondExp m μ f) (hg : IsCondExp m μ f g) :
    g ∈ condExp m μ f h := by
  obtain ⟨g', hg', hg'_mem⟩ := (exists_germ_isCondExp h).choose_spec
  exact Germ.mem_of_eventuallyEq hg'_mem (h.ae_eq_of_isCondExp hg' hg)

/-- Every representative of `μ[f | m]` is a conditional expectation of `f`. -/
theorem isCondExp_of_mem_condExp (h : HasUniqueCondExp m μ f) (hg : g ∈ condExp m μ f h) :
    IsCondExp m μ f g := by
  obtain ⟨g', hg', hg'_mem⟩ := (exists_germ_isCondExp h).choose_spec
  exact hg'.congr_right (Germ.eventuallyEq_of_mem hg'_mem hg)

/-- The representatives of `μ[f | m]` are the conditional expectations of `f`. -/
theorem mem_condExp_iff (h : HasUniqueCondExp m μ f) : g ∈ condExp m μ f h ↔ IsCondExp m μ f g :=
  ⟨isCondExp_of_mem_condExp h, fun hg ↦ hg.mem_condExp h⟩

/-- `μ[f | m]` is the class of any conditional expectation of `f`. -/
theorem IsCondExp.condExp_eq (h : HasUniqueCondExp m μ f) (hg : IsCondExp m μ f g) :
    condExp m μ f h = g :=
  Germ.eq_coe_of_mem (hg.mem_condExp h)

/-- `μ[f | m]` is the class of `g` exactly when `g` is a conditional expectation of `f`. -/
theorem condExp_eq_coe_iff (h : HasUniqueCondExp m μ f) :
    condExp m μ f h = g ↔ IsCondExp m μ f g := by
  refine ⟨fun hg ↦ isCondExp_of_mem_condExp h ?_, fun hg ↦ hg.condExp_eq h⟩
  rw [hg]
  exact Germ.coe_mem g

/-- `μ[f | m]` has an `m`-strongly measurable representative. -/
theorem exists_stronglyMeasurable_mem_condExp (h : HasUniqueCondExp m μ f) :
    ∃ g, StronglyMeasurable[m] g ∧ g ∈ condExp m μ f h := by
  obtain ⟨g, hg⟩ := h.exists_isCondExp
  exact ⟨hg.aestronglyMeasurable.mk g, hg.aestronglyMeasurable.stronglyMeasurable_mk,
    (hg.congr_right hg.aestronglyMeasurable.ae_eq_mk).mem_condExp h⟩

theorem condExp_congr_ae (h : HasUniqueCondExp m μ f) (hf : f =ᵐ[μ] f') :
    condExp m μ f h = condExp m μ f' (h.congr hf) := by
  obtain ⟨g, hg⟩ := h.exists_isCondExp
  rw [hg.condExp_eq h, (hg.congr_left hf).condExp_eq]

/-- The conditional expectation of an almost everywhere `m`-strongly measurable function is its
class. -/
theorem condExp_of_aestronglyMeasurable (h : HasUniqueCondExp m μ f)
    (hf : AEStronglyMeasurable[m] f μ) : condExp m μ f h = f :=
  (isCondExp_self hf).condExp_eq h

theorem condExp_add (hf : Integrable f μ ∨ Integrable f' μ) (h : HasUniqueCondExp m μ f)
    (h' : HasUniqueCondExp m μ f') (h'' : HasUniqueCondExp m μ (f + f')) :
    condExp m μ (f + f') h'' = condExp m μ f h + condExp m μ f' h' := by
  obtain ⟨g, hg⟩ := h.exists_isCondExp
  obtain ⟨g', hg'⟩ := h'.exists_isCondExp
  rw [hg.condExp_eq h, hg'.condExp_eq h', ← Germ.coe_add, (hg.add hg' hf).condExp_eq h'']

theorem condExp_smul [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (h : HasUniqueCondExp m μ f)
    (h' : HasUniqueCondExp m μ (c • f)) : condExp m μ (c • f) h' = c • condExp m μ f h := by
  obtain ⟨g, hg⟩ := h.exists_isCondExp
  rw [hg.condExp_eq h, ← Germ.coe_smul, (hg.smul c).condExp_eq h']

theorem condExp_neg (h : HasUniqueCondExp m μ f) (h' : HasUniqueCondExp m μ (-f)) :
    condExp m μ (-f) h' = -condExp m μ f h := by
  obtain ⟨g, hg⟩ := h.exists_isCondExp
  rw [hg.condExp_eq h, ← Germ.coe_neg, hg.neg.condExp_eq h']

theorem condExp_sub (hf : Integrable f μ ∨ Integrable f' μ) (h : HasUniqueCondExp m μ f)
    (h' : HasUniqueCondExp m μ f') (h'' : HasUniqueCondExp m μ (f - f')) :
    condExp m μ (f - f') h'' = condExp m μ f h - condExp m μ f' h' := by
  obtain ⟨g, hg⟩ := h.exists_isCondExp
  obtain ⟨g', hg'⟩ := h'.exists_isCondExp
  rw [hg.condExp_eq h, hg'.condExp_eq h', ← Germ.coe_sub, (hg.sub hg' hf).condExp_eq h'']

/-- The conditional expectation given a sub-σ-algebra is monotone on integrable functions. -/
theorem condExp_mono [CompleteSpace E] [PartialOrder E] [ClosedIciTopology E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] (hm : m ≤ m₀) (hf : Integrable f μ) (hf' : Integrable f' μ)
    (hff' : f ≤ᵐ[μ] f') (h : HasUniqueCondExp m μ f) (h' : HasUniqueCondExp m μ f') :
    condExp m μ f h ≤ condExp m μ f' h' := by
  obtain ⟨g, hg⟩ := h.exists_isCondExp
  obtain ⟨g', hg'⟩ := h'.exists_isCondExp
  rw [hg.condExp_eq h, hg'.condExp_eq h']
  exact Germ.coe_le.2 (hg.mono hm hg' hf hf' hff')

/-- The tower property for the classes: for a representative `g` of `μ[f | m₂]` and `m₁ ≤ m₂`, the
conditional expectation of `g` given `m₁` is that of `f`. -/
theorem condExp_of_mem_condExp {m₁ m₂ : SigmaAlgebra α} (h₁₂ : m₁ ≤ m₂)
    (h : HasUniqueCondExp m₂ μ f) (hg : g ∈ condExp m₂ μ f h) (h₁ : HasUniqueCondExp m₁ μ g)
    (h₁' : HasUniqueCondExp m₁ μ f) : condExp m₁ μ g h₁ = condExp m₁ μ f h₁' := by
  obtain ⟨k, hk⟩ := h₁.exists_isCondExp
  rw [hk.condExp_eq h₁, (((isCondExp_of_mem_condExp h hg).trans hk h₁₂)).condExp_eq h₁']

end MeasureTheory
