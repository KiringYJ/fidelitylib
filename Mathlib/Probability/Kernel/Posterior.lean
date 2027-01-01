/-
Copyright (c) 2024 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.JointDensity
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.Deterministic

import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetAlgebra

/-!

# Posterior kernel

For `μ : Measure Ω` (called prior measure), seen as a measure on a parameter, and a kernel
`κ : Kernel Ω 𝓧` that gives the conditional distribution of "data" in `𝓧` given the prior parameter,
we can get the distribution of the data with `κ ∘ₘ μ`, and the joint distribution of parameter and
data with `μ ⊗ₘ κ : Measure (Ω × 𝓧)`.

A posterior distribution of the parameter given the data is a Markov kernel `η : Kernel 𝓧 Ω` such
that `(κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap`. That is, the joint distribution of parameter and data
can be recovered from the distribution of the data and the posterior. Such a kernel is determined
only up to `κ ∘ₘ μ`-null sets, so the posterior `κ†μ` is the `κ ∘ₘ μ`-almost-everywhere class of
these kernels. The identities below hold for every representative `η ∈ κ†μ` on the domains
of the displayed products. Membership alone supplies the measure composition-product
`(κ ∘ₘ μ) ⊗ₘ η` (`hasCompProd_of_mem_posterior`). The posterior
exists when the joint law with swapped coordinates has a unique conditional kernel, which the
statements take as an instance argument; instance search supplies it when `Ω` is a nonempty
standard Borel space and `κ ∘ₘ μ` is σ-finite, which admits an infinite prior, and for the identity
kernel and every prior in a countably generated space.

## Main definitions

* `posterior κ μ`: posterior of a kernel `κ` for a prior measure `μ`, as a class of kernels.

## Main statements

* `mem_posterior_iff_of_isMarkovKernel`: a Markov kernel `η` represents `κ†μ` if and only if
  `(κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap`.
* `mem_posterior_iff`: if `κ ∘ₘ μ` is semifinite, a kernel `η` for which `(κ ∘ₘ μ) ⊗ₘ η` exists
  represents `κ†μ` if and only if `(κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap`.
* `posterior_comp_self`: `η ∘ₘ κ ∘ₘ μ = μ` for a Markov kernel `κ` and every representative `η` of
  `κ†μ`.
* `mem_posterior_posterior`: a Markov kernel `κ` represents the posterior of every
  representative of `κ†μ` for the prior `κ ∘ₘ μ` whenever that posterior is defined.
* `comp_mem_posterior_comp`: the composition of representatives of `κ†μ` and `η†(κ ∘ₘ μ)`
  represents `(η ∘ₖ κ)†μ`.

* `absolutelyContinuous_posterior_iff`: for finite forward kernels, the posterior rows are
  almost everywhere dominated by the prior exactly when the forward rows are almost everywhere
  dominated by the data law, under the countability assumptions in both directions.
  Neither measure needs to be s-finite. See
  `FidelityTest.Probability.Kernel.PosteriorDomination` for a diffuse example.

* `posterior_eq_withDensity`: If `κ ω ≪ κ ∘ₘ μ` for `μ`-almost every `ω`, then for every
  representative `η` of `κ†μ` and `κ ∘ₘ μ`-almost every `x`,
  `η x = μ.withDensity (fun ω ↦ f ω x)` for each jointly measurable likelihood version `f`.
  The condition is true for countable `Ω`, and whenever `κ ω ≪ ν` for an s-finite `ν` and
  `μ`-almost every `ω`: see `Measure.absolutelyContinuous_comp_of_countable` and
  `Measure.absolutelyContinuous_comp_of_absolutelyContinuous`.

* `absolutelyContinuous_joint_iff` and `posterior_eq_of_jointDensity` give the joint
  density formulation for σ-finite prior and data law. Reversed sections always reconstruct
  the swapped joint and normalize almost everywhere. Identifying the original forward rows
  is a separate question treated in `Mathlib.Probability.Kernel.Composition.JointDensity`.

## Notation

`κ†μ` denotes the posterior of `κ` with respect to `μ`, `posterior κ μ`.
`†` can be typed as `\dag` or `\dagger`.

This notation emphasizes that the posterior is a kind of inverse of `κ`, which we would want to
denote `κ†`, but we have to also specify the measure `μ`.

-/

@[expose] public section

open scoped ENNReal

open MeasureTheory

namespace ProbabilityTheory

variable {Ω 𝓧 𝓨 : Type*}
  {mΩ : SigmaAlgebra Ω} {m𝓧 : SigmaAlgebra 𝓧} {m𝓨 : SigmaAlgebra 𝓨}
  {κ : Kernel Ω 𝓧} {μ : Measure Ω}

/-- The first marginal of the joint law with swapped coordinates is the law `κ ∘ₘ μ` of the
data. -/
lemma fst_map_swap_compProd (κ : Kernel Ω 𝓧) (μ : Measure Ω) [μ.HasCompProd κ] :
    ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).fst = κ ∘ₘ μ := by
  rw [Measure.fst_map_swap, Measure.snd_compProd]

/-- The first marginal of the joint law with swapped coordinates is σ-finite if the law `κ ∘ₘ μ`
of the data is, since it is that law. For a nonempty standard Borel space `Ω`, the joint law then
has a unique conditional kernel, so that the posterior exists; this admits an infinite prior `μ`. -/
instance sigmaFinite_fst_map_swap_compProd [μ.HasCompProd κ] [SigmaFinite (κ ∘ₘ μ)] :
    SigmaFinite ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).fst := by
  rwa [fst_map_swap_compProd]

/-- Posterior of the kernel `κ` with respect to the measure `μ`: the `κ ∘ₘ μ`-almost-everywhere
class of the Markov kernels `η : Kernel 𝓧 Ω` with `(κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap`, which is
the conditional kernel of the joint law with swapped coordinates
(`MeasureTheory.Measure.condKernel`).

It exists when this joint law has a unique conditional kernel, in particular when `Ω` is a
nonempty standard Borel space and `κ ∘ₘ μ` is σ-finite
(`ProbabilityTheory.sigmaFinite_fst_map_swap_compProd`). A kernel for which
`(κ ∘ₘ μ) ⊗ₘ η` exists represents it iff it has this property, when `κ ∘ₘ μ` is semifinite
(`mem_posterior_iff`), and a Markov representative exists
(`exists_isMarkovKernel_mem_posterior`). -/
noncomputable
def posterior (κ : Kernel Ω 𝓧) (μ : Measure Ω) [μ.HasCompProd κ]
    [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel] :
    Kernel.AEClass (ae (κ ∘ₘ μ)) Ω :=
  (((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).condKernel).copy
    (congrArg ae (fst_map_swap_compProd κ μ)).symm

/-- Posterior of the kernel `κ` with respect to the measure `μ`. -/
scoped[ProbabilityTheory] infix:arg "†" => ProbabilityTheory.posterior

section HasUniqueCondKernel

variable [μ.HasCompProd κ]
  [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel] {η : Kernel 𝓧 Ω}

/-- The representatives of `κ†μ` are those of the conditional kernel of the joint law with swapped
coordinates. -/
lemma mem_posterior_iff_mem_condKernel :
    η ∈ κ†μ ↔ η ∈ ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).condKernel :=
  Kernel.AEClass.mem_copy _

/-- The posterior is represented by a Markov kernel. -/
lemma exists_isMarkovKernel_mem_posterior : ∃ η : Kernel 𝓧 Ω, IsMarkovKernel η ∧ η ∈ κ†μ :=
  let ⟨η, hη, _, hη_mem⟩ :=
    ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).exists_isMarkovKernel_mem_condKernel
  ⟨η, hη, mem_posterior_iff_mem_condKernel.2 hη_mem⟩

/-- The composition-product of `κ ∘ₘ μ` with a representative of `κ†μ` exists, since the
representative disintegrates the joint law with swapped coordinates, whose first marginal is
`κ ∘ₘ μ`. -/
lemma hasCompProd_of_mem_posterior (hη : η ∈ κ†μ) : (κ ∘ₘ μ).HasCompProd η := by
  have := Measure.isCondKernel_of_mem_condKernel (mem_posterior_iff_mem_condKernel.1 hη)
  rw [← fst_map_swap_compProd κ μ]
  infer_instance

/-- The main property of the posterior, for every representative; the composition-product exists
by `hasCompProd_of_mem_posterior`. -/
lemma compProd_posterior_eq_map_swap [(κ ∘ₘ μ).HasCompProd η] (hη : η ∈ κ†μ) :
    (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap := by
  have := Measure.isCondKernel_of_mem_condKernel (mem_posterior_iff_mem_condKernel.1 hη)
  rw [Measure.compProd_congr_measure (fst_map_swap_compProd κ μ).symm]
  exact Measure.disintegrate _ η

lemma compProd_posterior_eq_swap_comp [(κ ∘ₘ μ).HasCompProd η] (hη : η ∈ κ†μ) :
    (κ ∘ₘ μ) ⊗ₘ η = Kernel.swap Ω 𝓧 ∘ₘ μ ⊗ₘ κ := by
  rw [compProd_posterior_eq_map_swap hη, Measure.swap_comp]

lemma posterior_comp_self [IsMarkovKernel κ] (hη : η ∈ κ†μ) :
    η ∘ₘ κ ∘ₘ μ = μ := by
  have := hasCompProd_of_mem_posterior hη
  rw [← Measure.snd_compProd, compProd_posterior_eq_map_swap hη, Measure.snd_map_swap,
    Measure.fst_compProd]

/-- A Markov kernel with the main property of the posterior represents it. Unlike for a kernel that
is not Markov (`mem_posterior_of_compProd_eq`), the class of the joint law with swapped coordinates
suffices. -/
lemma mem_posterior_of_compProd_eq_of_isMarkovKernel [IsMarkovKernel η]
    (h : (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap) :
    η ∈ κ†μ :=
  mem_posterior_iff_mem_condKernel.2 <| Measure.mem_condKernel_iff_of_isMarkovKernel.2
    (.of_compProd_eq (fst_map_swap_compProd κ μ) h)

/-- A Markov kernel represents the posterior if and only if it has its main property. -/
lemma mem_posterior_iff_of_isMarkovKernel [IsMarkovKernel η] :
    η ∈ κ†μ ↔ (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap :=
  ⟨compProd_posterior_eq_map_swap, mem_posterior_of_compProd_eq_of_isMarkovKernel⟩

/-- A Markov kernel `η` with `(κ ∘ₘ μ) ⊗ₘ η = Kernel.swap Ω 𝓧 ∘ₘ μ ⊗ₘ κ` represents the
posterior. -/
lemma mem_posterior_of_compProd_eq_swap_comp_of_isMarkovKernel [IsMarkovKernel η]
    (h : ((κ ∘ₘ μ) ⊗ₘ η) = Kernel.swap Ω 𝓧 ∘ₘ μ ⊗ₘ κ) :
    η ∈ κ†μ :=
  mem_posterior_of_compProd_eq_of_isMarkovKernel <| by rw [h, Measure.swap_comp]

lemma swap_compProd_posterior [(κ ∘ₘ μ).HasCompProd η] (hη : η ∈ κ†μ) :
    Kernel.swap 𝓧 Ω ∘ₘ (κ ∘ₘ μ) ⊗ₘ η = μ ⊗ₘ κ := by
  simp only [compProd_posterior_eq_swap_comp hη, Measure.comp_assoc, Kernel.swap_swap,
    Measure.id_comp]

private lemma lintegral_id_section (ν : Measure Ω) (x : 𝓧)
    {s : Set (Ω × 𝓧)} (hs : MeasurableSet s) :
    (∫⁻ ω, (Kernel.id : Kernel 𝓧 𝓧) x (Prod.mk ω ⁻¹' s) ∂ν) =
      ν (Prod.mk x ⁻¹' (Prod.swap ⁻¹' s)) := by
  simp_rw [Kernel.id_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  exact lintegral_indicator_one (μ := ν) (measurable_prodMk_left (measurable_swap hs))

/-- Reconstruct the joint law with the supplied posterior on the domain of its product with
the identity. The measure-level reconstruction alone does not ensure this product exists. -/
lemma posterior_prod_id_comp [η.HasCompProd (Kernel.prodMkRight Ω (Kernel.id : Kernel 𝓧 𝓧))]
    (hη : η ∈ κ†μ) :
    (η ×ₖ Kernel.id) ∘ₘ κ ∘ₘ μ = μ ⊗ₘ κ := by
  have := hasCompProd_of_mem_posterior hη
  rw [← swap_compProd_posterior hη, Measure.swap_comp]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.map_apply hs measurable_swap.aemeasurable, Measure.compProd_apply (measurable_swap hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.prod_apply' _ _ _ hs, lintegral_id_section _ _ hs]

/-- The main property of the posterior, as equality of the following diagrams:
```
         -- id          -- κ
μ -- κ -|        =  μ -|
         -- η           -- id
```
Both parallel products must exist. No global finiteness of either kernel is required. -/
lemma parallelProd_posterior_comp_copy_comp
    [(Kernel.id : Kernel 𝓧 𝓧).HasParallelComp η]
    [κ.HasParallelComp (Kernel.id : Kernel Ω Ω)] (hη : η ∈ κ†μ) :
    (Kernel.id ∥ₖ η) ∘ₘ Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ
      = (κ ∥ₖ Kernel.id) ∘ₘ Kernel.copy Ω ∘ₘ μ := by
  obtain ⟨η₀, _, hη₀⟩ := exists_isMarkovKernel_mem_posterior (κ := κ) (μ := μ)
  calc (Kernel.id ∥ₖ η) ∘ₘ Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ
  _ = (Kernel.id ∥ₖ η₀) ∘ₘ Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ := by
    rw [Measure.comp_assoc, Measure.comp_assoc (η := Kernel.id ∥ₖ η₀)]
    apply Measure.comp_congr
    filter_upwards [Kernel.AEClass.eventuallyEq_of_mem hη hη₀] with x hx
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs, Kernel.copy_apply,
      lintegral_dirac' _ (Kernel.measurable_coe _ hs),
      lintegral_dirac' _ (Kernel.measurable_coe _ hs), Kernel.parallelComp_apply' hs,
      Kernel.parallelComp_apply' hs]
    simp only [hx]
  _ = (κ ∘ₘ μ) ⊗ₘ η₀ := by rw [← Measure.compProd_eq_parallelComp_comp_copy_comp]
  _ = (μ ⊗ₘ κ).map Prod.swap := compProd_posterior_eq_map_swap hη₀
  _ = (κ ∥ₖ Kernel.id) ∘ₘ Kernel.copy Ω ∘ₘ μ := by
    rw [Measure.comp_assoc]
    ext s hs
    rw [Measure.map_apply hs measurable_swap.aemeasurable,
      Measure.compProd_apply (measurable_swap hs), Measure.bind_apply hs (Kernel.aemeasurable _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.copy_apply,
      lintegral_dirac' _ (Kernel.measurable_coe _ hs), Kernel.parallelComp_apply' hs]
    exact (lintegral_id_section (κ ω) ω hs).symm

end HasUniqueCondKernel

/-- The joint law with swapped coordinates of a measure and the identity kernel, the law of
`(ω, ω)`, has a unique conditional kernel, for every measure, in a countably generated space
(`MeasureTheory.Measure.hasUniqueCondKernel_map_prodMk_comp`). -/
instance hasUniqueCondKernel_map_swap_compProd_id [SigmaAlgebra.CountablyGenerated Ω]
    (μ : Measure Ω) :
    ((μ ⊗ₘ (Kernel.id : Kernel Ω Ω)).map Prod.swap
      measurable_swap.aemeasurable).HasUniqueCondKernel := by
  have h : (μ ⊗ₘ (Kernel.id : Kernel Ω Ω)).map Prod.swap measurable_swap.aemeasurable =
      μ.map (fun ω ↦ (id ω, (id ∘ id) ω)) (aemeasurable_id.prodMk
        (measurable_id.comp_aemeasurable aemeasurable_id)) := by
    rw [Measure.compProd_id, Measure.map_map measurable_diag.aemeasurable
      measurable_swap.aemeasurable]
    rfl
  rw [h]
  exact Measure.hasUniqueCondKernel_map_prodMk_comp aemeasurable_id measurable_id

/-- The identity kernel represents the posterior of the identity kernel. -/
lemma id_mem_posterior_id (μ : Measure Ω)
    [((μ ⊗ₘ (Kernel.id : Kernel Ω Ω)).map Prod.swap
      measurable_swap.aemeasurable).HasUniqueCondKernel] :
    Kernel.id ∈ (Kernel.id : Kernel Ω Ω)†μ := by
  refine mem_posterior_of_compProd_eq_swap_comp_of_isMarkovKernel ?_
  simp only [Measure.id_comp, Measure.compProd_id_eq_copy_comp, Measure.comp_assoc,
    Kernel.swap_copy]

/-- For a deterministic kernel `κ` and any representative `η` of `κ†μ`, `κ ∘ₖ η` is
`μ.map f`-a.e. equal to the identity kernel. The class of the joint law suffices, with no
finiteness of `μ.map f`: by the main property of the posterior, `η x (f ⁻¹' s) = 0` for almost
every `x ∉ s` (`ProbabilityTheory.Kernel.ae_eq_deterministic_iff`). -/
lemma deterministic_comp_posterior [SigmaAlgebra.CountablyGenerated 𝓧]
    {f : Ω → 𝓧} (hf : Measurable f)
    [((μ ⊗ₘ Kernel.deterministic f hf).map Prod.swap
      measurable_swap.aemeasurable).HasUniqueCondKernel]
    {η : Kernel 𝓧 Ω} (hη : η ∈ (Kernel.deterministic f hf)†μ) :
    Kernel.deterministic f hf ∘ₖ η =ᵐ[μ.map f] Kernel.id := by
  obtain ⟨η₀, _, hη₀⟩ := exists_isMarkovKernel_mem_posterior
    (κ := Kernel.deterministic f hf) (μ := μ)
  have heq : ⇑η =ᵐ[μ.map f] ⇑η₀ := by
    rw [← Measure.deterministic_comp_eq_map hf]
    exact Kernel.AEClass.eventuallyEq_of_mem hη hη₀
  refine Filter.EventuallyEq.trans (g := ⇑(Kernel.deterministic f hf ∘ₖ η₀)) ?_ ?_
  · filter_upwards [heq] with x hx
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs, hx]
  clear heq hη η
  rename' η₀ => η, hη₀ => hη
  have := Kernel.IsMarkovKernel.map η hf
  rw [Kernel.deterministic_comp_eq_map]
  refine (Kernel.ae_eq_deterministic_iff (g := id) measurable_id).2 fun s hs ↦ ?_
  have hfs : MeasurableSet (f ⁻¹' s) := hf hs
  have h0 : ((Kernel.deterministic f hf ∘ₘ μ) ⊗ₘ η) (sᶜ ×ˢ (f ⁻¹' s)) = 0 := by
    rw [compProd_posterior_eq_map_swap hη,
      Measure.map_apply (hs.compl.prod hfs) measurable_swap.aemeasurable,
      Set.preimage_swap_prod, Measure.compProd_deterministic,
      Measure.map_apply (hfs.prod hs.compl) (measurable_id'.prodMk hf).aemeasurable]
    convert measure_empty (μ := μ)
    ext a
    simp
  rw [Measure.compProd_apply_prod hs.compl hfs, Measure.deterministic_comp_eq_map,
    setLIntegral_eq_zero_iff hs.compl (η.measurable_coe hfs)] at h0
  filter_upwards [h0] with x hx hxs
  rw [Kernel.map_apply' η x hs hf]
  exact hx hxs

/-- The posterior is involutive: `κ` represents the posterior, for the prior `κ ∘ₘ μ`, of every
representative of `κ†μ`. Membership supplies the domain needed to form the second joint law.
As for any posterior, that law must admit a unique Markov conditional class. -/
lemma mem_posterior_posterior [IsMarkovKernel κ]
    [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]
    {η : Kernel 𝓧 Ω} (hη : η ∈ κ†μ) :
    letI := hasCompProd_of_mem_posterior hη
    ∀ [((Measure.bind μ κ κ.aemeasurable ⊗ₘ η).map Prod.swap
      measurable_swap.aemeasurable).HasUniqueCondKernel],
    κ ∈ η†(Measure.bind μ κ κ.aemeasurable) := by
  intro _
  have := hasCompProd_of_mem_posterior hη
  refine mem_posterior_of_compProd_eq_swap_comp_of_isMarkovKernel ?_
  rw [posterior_comp_self hη]
  simp only [compProd_posterior_eq_swap_comp hη, Measure.comp_assoc, Kernel.swap_swap,
    Measure.id_comp]

/-- The posterior is contravariant: for representatives `ξ` of `κ†μ` and `ζ` of
`η†(κ ∘ₘ μ)`, the kernel `ξ ∘ₖ ζ` represents `(η ∘ₖ κ)†μ`. The intermediate law obtained
by applying `ζ` to the final data law is absolutely continuous with respect to `κ ∘ₘ μ`,
so exceptional rows of `ξ` do not affect the composite class. -/
lemma comp_mem_posterior_comp [IsSFiniteKernel κ]
    [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]
    {η : Kernel 𝓧 𝓨} [IsSFiniteKernel η]
    [((Measure.bind μ κ κ.aemeasurable ⊗ₘ η).map Prod.swap
      measurable_swap.aemeasurable).HasUniqueCondKernel]
    [((μ ⊗ₘ (η ∘ₖ κ)).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]
    {ξ : Kernel 𝓧 Ω} (hξ : ξ ∈ κ†μ) {ζ : Kernel 𝓨 𝓧}
    (hζ : ζ ∈ η†(Measure.bind μ κ κ.aemeasurable)) :
    ξ ∘ₖ ζ ∈ (η ∘ₖ κ)†μ := by
  obtain ⟨ξ₀, _, hξ₀⟩ := exists_isMarkovKernel_mem_posterior (κ := κ) (μ := μ)
  obtain ⟨ζ₀, _, hζ₀⟩ := exists_isMarkovKernel_mem_posterior (κ := η) (μ := κ ∘ₘ μ)
  have hac : ζ₀ ∘ₘ η ∘ₘ κ ∘ₘ μ ≪ κ ∘ₘ μ := by
    rw [← Measure.snd_compProd, compProd_posterior_eq_map_swap hζ₀, Measure.snd_map_swap]
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [Measure.fst_apply hs, ← Set.prod_univ, Measure.compProd_apply_prod hs .univ,
      Measure.restrict_eq_zero.mpr hs0, lintegral_zero_measure]
  refine Kernel.AEClass.mem_of_eventuallyEq (κ := ξ₀ ∘ₖ ζ₀) ?_ ?_
  swap
  · rw [← Measure.comp_assoc]
    filter_upwards [Kernel.AEClass.eventuallyEq_of_mem hζ₀ hζ,
      Measure.ae_ae_of_ae_comp (hac.ae_le (Kernel.AEClass.eventuallyEq_of_mem hξ₀ hξ))]
      with y hy hy'
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs, ← hy]
    exact lintegral_congr_ae (hy'.mono fun _ hx ↦ congrArg (fun ν : Measure Ω ↦ ν s) hx)
  clear hac hξ hζ ξ ζ
  rename' ξ₀ => ξ, ζ₀ => ζ, hξ₀ => hξ, hζ₀ => hζ
  refine mem_posterior_of_compProd_eq_swap_comp_of_isMarkovKernel ?_
  simp_rw [Measure.compProd_eq_comp_prod, ← Kernel.parallelComp_comp_copy,
    ← Kernel.parallelComp_id_left_comp_parallelComp, ← Measure.comp_assoc]
  calc (Kernel.id ∥ₖ ξ) ∘ₘ (Kernel.id ∥ₖ ζ) ∘ₘ (Kernel.copy 𝓨) ∘ₘ η ∘ₘ κ ∘ₘ μ
  _ = (Kernel.id ∥ₖ ξ) ∘ₘ (η ∥ₖ Kernel.id) ∘ₘ Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ := by
    rw [parallelProd_posterior_comp_copy_comp hζ]
  _ = (η ∥ₖ Kernel.id) ∘ₘ (Kernel.id ∥ₖ ξ) ∘ₘ Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ := by
    calc
      (Kernel.id ∥ₖ ξ) ∘ₘ (η ∥ₖ Kernel.id) ∘ₘ Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ =
          ((Kernel.id ∥ₖ ξ) ∘ₖ (η ∥ₖ Kernel.id)) ∘ₘ
            Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ := Measure.comp_assoc
      _ = ((η ∥ₖ Kernel.id) ∘ₖ (Kernel.id ∥ₖ ξ)) ∘ₘ
          Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ :=
        Measure.comp_congr <| ae_of_all _ fun a ↦ DFunLike.congr_fun
          Kernel.parallelComp_comm a
      _ = (η ∥ₖ Kernel.id) ∘ₘ (Kernel.id ∥ₖ ξ) ∘ₘ
          Kernel.copy 𝓧 ∘ₘ κ ∘ₘ μ := Measure.comp_assoc.symm
  _ = (η ∥ₖ Kernel.id) ∘ₘ (κ ∥ₖ Kernel.id) ∘ₘ Kernel.copy Ω ∘ₘ μ := by
    rw [parallelProd_posterior_comp_copy_comp hξ]
  _ = (Kernel.swap _ _) ∘ₘ (Kernel.id ∥ₖ η) ∘ₘ (Kernel.id ∥ₖ κ) ∘ₘ Kernel.copy Ω ∘ₘ μ := by
    have hleft :
        (η ∥ₖ (Kernel.id : Kernel Ω Ω)) ∘ₖ
            (κ ∥ₖ (Kernel.id : Kernel Ω Ω)) =
          (η ∘ₖ κ) ∥ₖ (Kernel.id : Kernel Ω Ω) := by
      rw [Kernel.parallelComp_comp_parallelComp]
      simp only [Kernel.id_comp]
    have hright :
        ((Kernel.id : Kernel Ω Ω) ∥ₖ η) ∘ₖ
            ((Kernel.id : Kernel Ω Ω) ∥ₖ κ) =
          (Kernel.id : Kernel Ω Ω) ∥ₖ (η ∘ₖ κ) := by
      rw [Kernel.parallelComp_comp_parallelComp]
      simp only [Kernel.id_comp]
    have hkernel :
        (η ∥ₖ Kernel.id) ∘ₖ ((κ ∥ₖ Kernel.id) ∘ₖ Kernel.copy Ω) =
          Kernel.swap Ω 𝓨 ∘ₖ ((Kernel.id ∥ₖ η) ∘ₖ
            ((Kernel.id ∥ₖ κ) ∘ₖ Kernel.copy Ω)) := by
      calc
        (η ∥ₖ Kernel.id) ∘ₖ ((κ ∥ₖ Kernel.id) ∘ₖ Kernel.copy Ω) =
            ((η ∥ₖ Kernel.id) ∘ₖ (κ ∥ₖ Kernel.id)) ∘ₖ Kernel.copy Ω :=
          (Kernel.comp_assoc _ _ _).symm
        _ = ((η ∘ₖ κ) ∥ₖ Kernel.id) ∘ₖ Kernel.copy Ω :=
          congrArg (fun q ↦ q ∘ₖ Kernel.copy Ω) hleft
        _ = ((η ∘ₖ κ) ∥ₖ Kernel.id) ∘ₖ
            (Kernel.swap Ω Ω ∘ₖ Kernel.copy Ω) :=
          congrArg (((η ∘ₖ κ) ∥ₖ Kernel.id) ∘ₖ ·) Kernel.swap_copy.symm
        _ = (((η ∘ₖ κ) ∥ₖ Kernel.id) ∘ₖ Kernel.swap Ω Ω) ∘ₖ
            Kernel.copy Ω := (Kernel.comp_assoc _ _ _).symm
        _ = (Kernel.swap Ω 𝓨 ∘ₖ (Kernel.id ∥ₖ (η ∘ₖ κ))) ∘ₖ
            Kernel.copy Ω :=
          congrArg (fun q ↦ q ∘ₖ Kernel.copy Ω) Kernel.swap_parallelComp.symm
        _ = Kernel.swap Ω 𝓨 ∘ₖ ((Kernel.id ∥ₖ (η ∘ₖ κ)) ∘ₖ
            Kernel.copy Ω) := Kernel.comp_assoc _ _ _
        _ = Kernel.swap Ω 𝓨 ∘ₖ (((Kernel.id ∥ₖ η) ∘ₖ
            (Kernel.id ∥ₖ κ)) ∘ₖ Kernel.copy Ω) :=
          congrArg (fun q ↦ Kernel.swap Ω 𝓨 ∘ₖ (q ∘ₖ Kernel.copy Ω)) hright.symm
        _ = Kernel.swap Ω 𝓨 ∘ₖ ((Kernel.id ∥ₖ η) ∘ₖ
            ((Kernel.id ∥ₖ κ) ∘ₖ Kernel.copy Ω)) :=
          congrArg (Kernel.swap Ω 𝓨 ∘ₖ ·) (Kernel.comp_assoc _ _ _)
    simp only [Measure.comp_assoc]
    exact Measure.comp_congr <| ae_of_all _ fun a ↦ DFunLike.congr_fun hkernel a

section AbsolutelyContinuous

variable [μ.HasCompProd κ]
  [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel] {η : Kernel 𝓧 Ω}

/-- The case of a finite representative of `absolutelyContinuous_posterior`. -/
private lemma absolutelyContinuous_posterior_of_isFiniteKernel
    [SigmaAlgebra.CountableOrCountablyGenerated 𝓧 Ω] {ν : Measure 𝓧} [SFinite ν]
    (h_ac : ∀ᵐ ω ∂μ, κ ω ≪ ν) [IsFiniteKernel η] (hη : η ∈ κ†μ) :
    ∀ᵐ b ∂(κ ∘ₘ μ), η b ≪ μ := by
  have : SFinite (κ ∘ₘ μ) := sFinite_of_absolutelyContinuous (ν := ν) <|
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
      rw [Measure.bind_apply hs κ.aemeasurable, lintegral_eq_zero_iff (κ.measurable_coe hs)]
      filter_upwards [h_ac] with ω hω using hω hs0
  have h_fst : η ∘ₘ (κ ∘ₘ μ) = μ.withDensity fun ω ↦ κ ω Set.univ := by
    rw [← Measure.snd_compProd, compProd_posterior_eq_map_swap hη, Measure.snd_map_swap]
    ext s hs
    rw [Measure.fst_apply hs, ← Set.prod_univ, Measure.compProd_apply_prod hs .univ,
      withDensity_apply _ hs]
  have h_marginal : η ∘ₘ (κ ∘ₘ μ) ≪ μ := by
    rw [h_fst]
    exact withDensity_absolutelyContinuous _ _
  have h_joint : μ ⊗ₘ κ ≪ (η ∘ₘ (κ ∘ₘ μ)) ⊗ₘ Kernel.const Ω ν := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_
    rw [Measure.compProd_apply hE, h_fst] at hE0
    simp only [Kernel.const_apply] at hE0
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hE), Filter.EventuallyEq,
      ae_withDensity_iff (κ.measurable_coe .univ)] at hE0
    rw [Measure.compProd_apply hE]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hE0, h_ac] with ω h₁ h₂
    by_cases hω : κ ω Set.univ = 0
    · exact measure_mono_null (Set.subset_univ _) hω
    · exact h₂ (h₁ hω)
  have h_swap : (κ ∘ₘ μ) ⊗ₘ η ≪ ν ⊗ₘ Kernel.const 𝓧
      (Measure.bind (Measure.bind μ κ κ.aemeasurable) η η.aemeasurable).toFinite := by
    have h := (h_joint.trans
      ((absolutelyContinuous_toFinite _).compProd_left (Kernel.const Ω ν))).map measurable_swap
    rwa [Measure.compProd_const, Measure.productBySections_swap, ← Measure.compProd_const,
      ← compProd_posterior_eq_map_swap hη] at h
  filter_upwards [h_swap.kernel_of_compProd] with b hb
  exact (hb.trans (toFinite_absolutelyContinuous _)).trans h_marginal

/-- If `κ ω ≪ ν` for `μ`-almost every `ω`, then `η x ≪ μ` for `κ ∘ₘ μ`-almost every `x` and every
representative `η` of `κ†μ`, for every prior `μ`. Then `κ ∘ₘ μ`, being `≪ ν`, is s-finite, and
so is the first marginal `η ∘ₘ κ ∘ₘ μ` of the joint law for a Markov representative `η`, which is
`μ` weighted by `κ · univ`. The joint law is absolutely continuous with respect to the product of
that marginal with `ν`, and the finite measure with the null sets of the marginal reduces the
statement to finite kernels. The statement does not depend on the representative. -/
lemma absolutelyContinuous_posterior [SigmaAlgebra.CountableOrCountablyGenerated 𝓧 Ω]
    {ν : Measure 𝓧} [SFinite ν] (h_ac : ∀ᵐ ω ∂μ, κ ω ≪ ν) (hη : η ∈ κ†μ) :
    ∀ᵐ b ∂(κ ∘ₘ μ), η b ≪ μ := by
  obtain ⟨η₀, _, hη₀⟩ := exists_isMarkovKernel_mem_posterior (κ := κ) (μ := μ)
  filter_upwards [absolutelyContinuous_posterior_of_isFiniteKernel h_ac hη₀,
    Kernel.AEClass.eventuallyEq_of_mem hη₀ hη] with b hb hb_eq
  rwa [← hb_eq]

end AbsolutelyContinuous

/-! ### Domination for arbitrary data laws

For a measurable joint event with null sections, first test the joint on every finite
data cut using the two finite marginals of that cut. The set of data points where the
posterior charges the reverse section then has only zero or infinite mass on measurable
subsets. On this set uniqueness of the original Markov reconstruction forces every fixed
posterior event to have probability zero or one almost everywhere.

Countable tests allow us to use this conclusion simultaneously. In the forward direction
we compare the rows at a prior draw and an additional posterior draw. In the reverse
direction we use only the countably many prior tests needed by the joint event itself.

Finally, compare the forward kernel with the kernel obtained by taking a forward step,
a reverse step and another forward step. This turns vanishing of the joint on events with
null sections into domination of entire rows on one conull set. The comparison applies
in both directions and does not require a second posterior.
-/

section JointDomination

open Set Filter SigmaAlgebra

section FiniteCuts

variable {Ω X : Type*} [SigmaAlgebra Ω] [SigmaAlgebra X] {μ : Measure Ω}
  {κ : Kernel Ω X} [IsFiniteKernel κ] {π : Kernel X Ω} [IsMarkovKernel π]
  [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]

/-- On finite cuts, domination in either direction annihilates events with null sections in
the opposite direction. The two finite measures used in Fubini are the marginals of the cut. -/
private lemma finite_cut_null (hp : π ∈ κ†μ) (F : Set (Ω × X)) (hF : MeasurableSet F)
    (h : ((∀ a, (κ ∘ₘ μ) (Prod.mk a ⁻¹' F) = 0) ∧ (∀ᵐ b ∂(κ ∘ₘ μ), π b ≪ μ)) ∨
      ((∀ b, μ ((fun a ↦ (a, b)) ⁻¹' F) = 0) ∧ (∀ᵐ a ∂μ, κ a ≪ κ ∘ₘ μ)))
    (C : Set X) (hC : MeasurableSet C) (hfin : (κ ∘ₘ μ) C < ∞) :
    (μ ⊗ₘ κ) (F ∩ (univ ×ˢ C)) = 0 := by
  let w := fun a ↦ κ a C
  have hw : Measurable w := κ.measurable_coe hC
  let ν := μ.withDensity w
  let L := (κ ∘ₘ μ).restrict C
  have : IsFiniteMeasure L := isFiniteMeasure_restrict.2 hfin.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [Measure.bind_apply hC κ.aemeasurable] at hfin
    exact hfin.ne)
  have hcomm : (∀ᵐ a ∂ν, ∀ᵐ b ∂L, (a, b) ∉ F) ↔ (∀ᵐ b ∂L, ∀ᵐ a ∂ν, (a, b) ∉ F) :=
    Measure.ae_ae_comm (p := fun a b ↦ (a, b) ∉ F) hF.compl
  have hE := hF.inter (MeasurableSet.univ.prod hC)
  rcases h with ⟨hn, ha⟩ | ⟨hn, ha⟩
  · have hzero : ∀ᵐ b ∂L, π b {a | w a = 0} = 0 := by
      have hz : MeasurableSet {a | w a = 0} := hw (measurableSet_singleton 0)
      apply (lintegral_eq_zero_iff (π.measurable_coe hz)).1
      unfold L
      rw [← Measure.compProd_apply_prod hC hz, compProd_posterior_eq_map_swap hp,
        Measure.map_apply (hC.prod hz) measurable_swap.aemeasurable,
        Set.preimage_swap_prod, Measure.compProd_apply_prod hz hC]
      exact lintegral_eq_zero_of_ae_eq_zero (ae_restrict_mem hz)
    have hrev : ∀ᵐ b ∂L, ∀ᵐ a ∂ν, (a, b) ∉ F :=
      hcomm.1 (ae_of_all _ fun a ↦ ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hn a)))
    suffices h' : ((κ ∘ₘ μ) ⊗ₘ π) (Prod.swap ⁻¹' (F ∩ (univ ×ˢ C))) = 0 by
      rw [compProd_posterior_eq_map_swap hp, Measure.map_apply (measurable_swap hE)
        measurable_swap.aemeasurable] at h'
      exact h'
    rw [measure_eq_zero_iff_ae_notMem, Measure.ae_compProd_iff (measurable_swap hE).compl]
    filter_upwards [(ae_restrict_iff' hC).1 hzero, (ae_restrict_iff' hC).1 hrev, ha]
      with b hb hν hbμ
    by_cases hbc : b ∈ C
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hb hbc),
        hbμ.ae_le ((ae_withDensity_iff hw).1 (hν hbc))] with a h1 h2
      exact fun h ↦ h2 h1 h.1
    · exact ae_of_all _ fun _ h ↦ hbc h.2.2
  · have hfor : ∀ᵐ a ∂ν, ∀ᵐ b ∂L, (a, b) ∉ F :=
      hcomm.2 (ae_of_all _ fun b ↦ (withDensity_absolutelyContinuous μ w).ae_le
        (measure_eq_zero_iff_ae_notMem.1 (hn b)))
    rw [measure_eq_zero_iff_ae_notMem, Measure.ae_compProd_iff hE.compl]
    filter_upwards [(ae_withDensity_iff hw).1 hfor, ha] with a hν ha
    by_cases hz : w a = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (show κ a C = 0 from hz)] with b hb
      exact fun h ↦ hb h.2.2
    filter_upwards [ha.ae_le ((ae_restrict_iff' hC).1 (hν hz))] with b hb
    exact fun h ↦ hb h.2.2 h.1

end FiniteCuts

section ForwardRows

variable {Ω X : Type*} [SigmaAlgebra Ω] [SigmaAlgebra X]
  {μ : Measure Ω} {κ : Kernel Ω X} [IsFiniteKernel κ] {π : Kernel X Ω}
  [IsMarkovKernel π] {T : Set X}

private lemma ae_same_event_of_zero_one
    (hjoint : (κ ∘ₘ μ) ⊗ₘ π = (μ ⊗ₘ κ).map Prod.swap)
    (hT : MeasurableSet T) {A : Set Ω} (hA : MeasurableSet A)
    (hzero : ∀ᵐ b ∂(κ ∘ₘ μ), b ∈ T → π b A = 0 ∨ π b A = 1) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, ∀ᵐ a' ∂π b, b ∈ T → (a ∈ A ↔ a' ∈ A) := by
  have h : ∀ᵐ b ∂(κ ∘ₘ μ), ∀ᵐ a ∂π b, b ∈ T → (a ∈ A ↔ π b A = 1) := by
    filter_upwards [hzero] with b hb
    by_cases hbT : b ∈ T
    · rcases hb hbT with h0 | h1
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with a ha
        simp [ha, h0]
      · have hmem : ∀ᵐ a ∂π b, a ∈ A := (mem_ae_iff_prob_eq_one hA).mpr h1
        filter_upwards [hmem] with a ha
        simp [ha, h1]
    · exact ae_of_all _ fun _ h' ↦ (hbT h').elim
  have hp : ∀ᵐ p ∂(κ ∘ₘ μ) ⊗ₘ π, p.1 ∈ T → (p.2 ∈ A ↔ π p.1 A = 1) := by
    refine Measure.ae_compProd_of_ae_ae ?_ h
    exact MeasurableSet.imp (measurable_fst hT) (MeasurableSet.iff (measurable_snd hA)
      (((π.measurable_coe hA).comp measurable_fst) (measurableSet_singleton 1)))
  rw [hjoint] at hp
  have hp' := Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_swap.aemeasurable hp)
  filter_upwards [hp', Measure.ae_ae_of_ae_comp h] with a ha ha'
  filter_upwards [ha, ha'] with b hb hb'
  filter_upwards [hb'] with a' ha' using fun ht ↦ (hb ht).trans (ha' ht).symm

private lemma ae_same_eval_of_zero_one
    (hjoint : (κ ∘ₘ μ) ⊗ₘ π = (μ ⊗ₘ κ).map Prod.swap)
    (hT : MeasurableSet T)
    (hzero : ∀ A : Set Ω, MeasurableSet A →
      ∀ᵐ b ∂(κ ∘ₘ μ), b ∈ T → π b A = 0 ∨ π b A = 1)
    (s : Set X) (hs : MeasurableSet s) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, ∀ᵐ a' ∂π b, b ∈ T → κ a s = κ a' s := by
  obtain ⟨C, hc, hm, hsep⟩ := exists_countable_separating ℝ≥0∞ MeasurableSet univ
  have h : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, ∀ᵐ a' ∂π b, ∀ U ∈ C, b ∈ T → (κ a s ∈ U ↔ κ a' s ∈ U) := by
    simp_rw [ae_ball_iff hc]
    intro U hU
    have hA := κ.measurable_coe hs (hm U hU)
    exact ae_same_event_of_zero_one hjoint hT hA (hzero _ hA)
  filter_upwards [h] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with a' ha' using fun ht ↦ hsep _ trivial _ trivial fun U hU ↦ ha' U hU ht

/-- When the posterior gives every measurable prior event probability zero or one almost
everywhere on `T`, almost every forward row charging `T` is dominated by the data law.
For each prior event the swapped joint first compares membership of the sampled point with
the posterior probability. Countably many such comparisons then identify the forward row
of the sampled point with that of almost every posterior draw. -/
private lemma absolutelyContinuous_on_zero_one [hc : CountableOrCountablyGenerated Ω X]
    (hjoint : (κ ∘ₘ μ) ⊗ₘ π = (μ ⊗ₘ κ).map Prod.swap)
    (hac : ∀ᵐ b ∂(κ ∘ₘ μ), π b ≪ μ) (hT : MeasurableSet T)
    (hzero : ∀ A : Set Ω, MeasurableSet A →
      ∀ᵐ b ∂(κ ∘ₘ μ), b ∈ T → π b A = 0 ∨ π b A = 1) :
    ∀ᵐ a ∂μ, κ a T ≠ 0 → κ a ≪ κ ∘ₘ μ := by
  have hnull {s : Set X} (hs : (κ ∘ₘ μ) s = 0) : ∀ᵐ a ∂μ, κ a s = 0 := by
    simp_rw [measure_eq_zero_iff_ae_notMem] at hs ⊢
    exact Measure.ae_ae_of_ae_comp hs
  rcases hc.countableOrCountablyGenerated with hcount | hgen
  · have h : ∀ᵐ a ∂μ, ∀ a' : Ω, a = a' → κ a' ≪ κ ∘ₘ μ := by
      refine ae_all_iff.mpr fun a' ↦ ?_
      by_cases ha' : κ a' ≪ κ ∘ₘ μ
      · exact ae_of_all _ fun _ _ ↦ ha'
      change ¬ ∀ ⦃s : Set X⦄, (κ ∘ₘ μ) s = 0 → κ a' s = 0 at ha'
      push Not at ha'
      obtain ⟨s, hs, hs'⟩ := ha'
      filter_upwards [hnull hs] with a ha
      rintro rfl
      exact (hs' ha).elim
    exact h.mono fun a ha _ ↦ ha a rfl
  let C := generateSetAlgebra (countableGeneratingSet X)
  have hC : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hX : ‹SigmaAlgebra X› = generateFrom C :=
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  have h : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, ∀ᵐ a' ∂π b, ∀ s ∈ C, b ∈ T → κ a s = κ a' s := by
    simp_rw [ae_ball_iff hC]
    intro s hs
    refine ae_same_eval_of_zero_one hjoint hT hzero s ?_
    rw [hX]
    exact mem_generateFrom hs
  filter_upwards [h, ae_same_eval_of_zero_one hjoint hT hzero univ .univ,
    Measure.ae_ae_of_ae_comp hac] with a ha hu ha_ac
  intro hpos s hs
  obtain ⟨b, hbT, hb, hbu, hb_ac⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (ha.and (hu.and ha_ac)))
  obtain ⟨a', ha', hu', hnull'⟩ := (hb.and (hbu.and (hb_ac.ae_le (hnull hs)))).exists
  have he : κ a = κ a' := ext_of_generate_finite C hX
    isSetAlgebra_generateSetAlgebra.isPiSystem (fun t ht ↦ ha' t ht hbT) (hu' hbT)
  exact he.symm ▸ hnull'

end ForwardRows

section ReverseRows

variable {Ω X : Type*} [SigmaAlgebra Ω] [SigmaAlgebra X]

private lemma countable_left_tests {F : Set (Ω × X)} (hF : MeasurableSet F) :
    ∃ C : Set (Set Ω), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      ∀ a c : Ω, (∀ s ∈ C, a ∈ s ↔ c ∈ s) → ∀ b : X, (a, b) ∈ F ↔ (c, b) ∈ F := by
  rw [← generateFrom_prod] at hF
  induction hF using generateFrom_induction with
  | basic u hu =>
    obtain ⟨s, hs, t, _, rfl⟩ := hu
    refine ⟨{s}, countable_singleton _, by simpa using (show MeasurableSet s from hs),
      fun a c hac b ↦ ?_⟩
    exact and_congr (hac s (mem_singleton _)) Iff.rfl
  | empty => exact ⟨∅, countable_empty, by simp, by simp⟩
  | compl u _ hu =>
    obtain ⟨C, hc, hm, he⟩ := hu
    exact ⟨C, hc, hm, fun a c hac b ↦ not_congr (he a c hac b)⟩
  | iUnion f _ hf =>
    choose C hc hm he using hf
    refine ⟨⋃ n, C n, countable_iUnion hc, ?_, ?_⟩
    · intro s hs
      obtain ⟨n, hn⟩ := mem_iUnion.1 hs
      exact hm n s hn
    · intro a c hac b
      simp only [mem_iUnion]
      exact exists_congr fun n ↦ he n a c (fun s hs ↦ hac s (mem_iUnion.2 ⟨n, hs⟩)) b

variable {μ : Measure Ω} {κ : Kernel Ω X} [IsFiniteKernel κ]
  [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]
  {π : Kernel X Ω} [IsMarkovKernel π]

private lemma null_on_zero_one_strip (hπ : π ∈ κ†μ) (h_ac : ∀ᵐ a ∂μ, κ a ≪ κ ∘ₘ μ)
    {F : Set (Ω × X)} (hF : MeasurableSet F) (hsec : ∀ b, μ {a | (a, b) ∈ F} = 0)
    {T : Set X} (hT : MeasurableSet T)
    (h01 : ∀ A : Set Ω, MeasurableSet A → ∀ᵐ b ∂(κ ∘ₘ μ), b ∈ T → π b A = 0 ∨ π b A = 1) :
    (μ ⊗ₘ κ) (F ∩ (univ ×ˢ T)) = 0 := by
  obtain ⟨C, hc, hm, he⟩ := countable_left_tests hF
  have hcode (s : Set Ω) (hs : MeasurableSet s) :
      ∀ᵐ b ∂(κ ∘ₘ μ), ∀ᵐ a ∂π b, b ∈ T → (a ∈ s ↔ π b s = 1) := by
    filter_upwards [h01 s hs] with b hb
    by_cases hbt : b ∈ T
    · rcases hb hbt with hz | ho
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with a ha
        simp [ha, hz]
      · have hh : ∀ᵐ a ∂π b, a ∈ s := (mem_ae_iff_prob_eq_one hs).2 ho
        filter_upwards [hh] with a ha using fun _ ↦ iff_of_true ha ho
    · simp [hbt]
  have hcode' (s : Set Ω) (hs : MeasurableSet s) :
      ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, b ∈ T → (a ∈ s ↔ π b s = 1) := by
    have h : ∀ᵐ p ∂((κ ∘ₘ μ) ⊗ₘ π), p.1 ∈ T → (p.2 ∈ s ↔ π p.1 s = 1) := by
      apply Measure.ae_compProd_of_ae_ae _ (hcode s hs)
      refine MeasurableSet.imp ?_ (MeasurableSet.iff ?_ ?_)
      · exact measurable_fst hT
      · exact measurable_snd hs
      · exact measurableSet_eq_fun ((π.measurable_coe hs).comp measurable_fst) measurable_const
    rw [compProd_posterior_eq_map_swap hπ] at h
    exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_swap.aemeasurable h)
  have hfst : π ∘ₘ (κ ∘ₘ μ) ≪ μ := by
    rw [← Measure.snd_compProd, compProd_posterior_eq_map_swap hπ, Measure.snd_map_swap]
    refine Measure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_
    rw [Measure.fst_apply hs, ← Set.prod_univ, Measure.compProd_apply_prod hs .univ,
      Measure.restrict_eq_zero.2 hz, lintegral_zero_measure]
  rw [measure_eq_zero_iff_ae_notMem]
  refine Measure.ae_compProd_of_ae_ae (hF.inter (.prod .univ hT)).compl ?_
  have hsim := (ae_ball_iff hc).2 fun s hs ↦ hcode' s (hm s hs)
  filter_upwards [h_ac, hsim] with a ha hac
  let D := {c | ∀ s ∈ C, a ∈ s ↔ c ∈ s}
  by_cases hz : μ D = 0
  · have hda : ∀ᵐ b ∂(κ ∘ₘ μ), ∀ᵐ c ∂π b, c ∉ D :=
      Measure.ae_ae_of_ae_comp (measure_eq_zero_iff_ae_notMem.1 (hfst hz))
    have hd : ∀ᵐ b ∂(κ ∘ₘ μ), ∀ᵐ c ∂π b, ∀ s ∈ C, b ∈ T → (c ∈ s ↔ π b s = 1) := by
      simp only [ae_ball_iff hc]
      exact fun s hs ↦ hcode s (hm s hs)
    filter_upwards [ha.ae_le hda, ha.ae_le hd, (ae_ball_iff hc).2 hac] with b hb hbc hab
    intro hmem
    obtain ⟨c, hcD, hc'⟩ := (hb.and hbc).exists
    exact hcD fun s hs ↦ (hab s hs hmem.2.2).trans (hc' s hs hmem.2.2).symm
  · exact ae_of_all _ fun b hmem ↦ hz (measure_mono_null
      (fun c hcD ↦ (he a c hcD b).1 hmem.1) (hsec b))

end ReverseRows

section Comparison

variable {Ω 𝓧 : Type*} [SigmaAlgebra Ω] [SigmaAlgebra 𝓧]
  {κ : Kernel Ω 𝓧} {μ : Measure Ω} {η : Kernel 𝓧 Ω}
  [IsFiniteKernel κ] [IsFiniteKernel η] {ν : Measure 𝓧}

/-- On the active rows, a draw almost surely has positive predictive mass
for each fixed measurable event containing it. -/
private lemma null_inter_zero_predictive
    (hη : ν ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable)
    {H : Set 𝓧} (hH : MeasurableSet H) :
    ν (H ∩ {b | (κ ∘ₖ η) b H = 0} ∩ {b | η b univ ≠ 0}) = 0 := by
  let D := H ∩ {b | (κ ∘ₖ η) b H = 0} ∩ {b | η b univ ≠ 0}
  let A := {a | κ a H = 0}
  have hD : MeasurableSet D :=
    (hH.inter ((κ ∘ₖ η).measurable_coe hH (measurableSet_singleton _))).inter
      (η.measurable_coe .univ (measurableSet_singleton 0).compl)
  have hA : MeasurableSet A := κ.measurable_coe hH (measurableSet_singleton _)
  have hπ : ∫⁻ b in D, η b A ∂ν = 0 := by
    rw [← Measure.compProd_apply_prod hD hA, hη,
      Measure.map_apply (hD.prod hA) measurable_swap.aemeasurable,
      Set.preimage_swap_prod, Measure.compProd_apply_prod hA hD,
      lintegral_eq_zero_iff (κ.measurable_coe hD)]
    filter_upwards [ae_restrict_mem hA] with a ha
    exact measure_mono_null (inter_subset_left.trans inter_subset_left) ha
  rw [setLIntegral_eq_zero_iff hD (η.measurable_coe hA)] at hπ
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hπ] with b hb hbD
  have ha : ∀ᵐ a ∂η b, a ∈ A := (Kernel.comp_null b hH).1 hbD.1.2
  have he : A =ᵐ[η b] univ := ha.mono fun a h ↦ propext (iff_of_true h (mem_univ a))
  exact hbD.2 ((measure_congr he).symm.trans (hb hbD))

private lemma measurable_predictive_section (L : Kernel 𝓧 𝓧) [IsFiniteKernel L]
    {E : Set (Ω × 𝓧)} (hE : MeasurableSet E) :
    Measurable fun p : Ω × 𝓧 ↦ L p.2 (Prod.mk p.1 ⁻¹' E) := by
  let T := {p : (Ω × 𝓧) × 𝓧 | (p.1.1, p.2) ∈ E}
  have hT : MeasurableSet T := measurable_fst.fst.prodMk measurable_snd hE
  exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.prodMkLeft Ω L) hT

/-- Domination of the forward kernel follows from the posterior's domination and
the vanishing of the joint law on events with null data sections. -/
private lemma absolutelyContinuous_of_posterior_of_null_sections
    [SigmaAlgebra.CountableOrCountablyGenerated Ω 𝓧]
    (hη : ν ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable)
    (h_ac : ∀ᵐ b ∂ν, η b ≪ μ)
    (hnull : ∀ F : Set (Ω × 𝓧), MeasurableSet F →
      (∀ a, ν (Prod.mk a ⁻¹' F) = 0) → (μ ⊗ₘ κ) F = 0) :
    ∀ᵐ a ∂μ, κ a ≪ ν := by
  have he : κ ∘ₘ μ = ν.withDensity fun b ↦ η b univ := by
    rw [← fst_map_swap_compProd, ← hη]
    ext s hs
    rw [Measure.fst_apply hs, ← Set.prod_univ, Measure.compProd_apply_prod hs .univ,
      withDensity_apply _ hs]
  have hdom : κ ∘ₘ μ ≪ ν := he.symm ▸ withDensity_absolutelyContinuous ν _
  let B := {b | η b univ ≠ 0}
  have hB : MeasurableSet B := η.measurable_coe .univ (measurableSet_singleton 0).compl
  have hact : ∀ᵐ b ∂(κ ∘ₘ μ), b ∈ B := by
    rw [he, ae_withDensity_iff (η.measurable_coe .univ)]
    exact Filter.Eventually.of_forall fun _ ↦ id
  have hactive : ∀ᵐ p ∂(μ ⊗ₘ κ), p.2 ∈ B :=
    Measure.ae_compProd_of_ae_ae (measurable_snd hB) (Measure.ae_ae_of_ae_comp hact)
  let L := κ ∘ₖ η
  have hJ : μ ⊗ₘ κ ≪ μ ⊗ₘ (L ∘ₖ κ) := by
    refine Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_
    let Z := {p : Ω × 𝓧 | L p.2 (Prod.mk p.1 ⁻¹' E) = 0}
    have hZ : MeasurableSet Z := measurable_predictive_section L hE (measurableSet_singleton 0)
    have hF : (μ ⊗ₘ κ) (E ∩ Z ∩ Prod.snd ⁻¹' B) = 0 :=
      hnull _ ((hE.inter hZ).inter (measurable_snd hB)) fun a ↦
        null_inter_zero_predictive hη (H := Prod.mk a ⁻¹' E) (measurable_prodMk_left hE)
    have hfull : ∀ᵐ p ∂(μ ⊗ₘ κ), p ∈ Z := by
      rw [Measure.compProd_apply hE, Measure.HasCompProd.lintegral_eq_zero_iff hE] at h0
      refine Measure.ae_compProd_of_ae_ae hZ ?_
      filter_upwards [h0] with a ha
      exact (Kernel.comp_null (κ := κ) (η := L) a (s := Prod.mk a ⁻¹' E)
        (measurable_prodMk_left hE)).1 ha
    exact (measure_congr (show E =ᵐ[μ ⊗ₘ κ] E ∩ Z ∩ Prod.snd ⁻¹' B from
      (hfull.and hactive).mono fun _ hp ↦
        propext ⟨fun h ↦ ⟨⟨h, hp.1⟩, hp.2⟩, fun h ↦ h.1.1⟩)).trans hF
  have hac : ∀ᵐ b ∂(κ ∘ₘ μ), η b ≪ μ := ae_iff.mpr (hdom (ae_iff.mp h_ac))
  filter_upwards [hJ.kernel_of_compProd, Measure.ae_ae_of_ae_comp hac] with a ha ha'
  refine ha.trans (Measure.AbsolutelyContinuous.mk fun H hH h0 ↦ ?_)
  rw [Kernel.comp_null a hH]
  filter_upwards [ha'] with b hb
  exact (hb.comp_right κ) (hdom h0)

end Comparison

section Domination

variable {Ω X : Type*} [SigmaAlgebra Ω] [SigmaAlgebra X] {μ : Measure Ω}
  {κ : Kernel Ω X} [IsFiniteKernel κ] {π η : Kernel X Ω} [IsMarkovKernel π]
  [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]

/-- A joint event invisible on all finite data cuts is supported on a set on which each
measurable prior test has posterior probability zero or one almost everywhere. -/
private lemma null_of_finite_cuts_and_zero_one (hp : π ∈ κ†μ)
    {F : Set (Ω × X)} (hF : MeasurableSet F)
    (hcut : ∀ C : Set X, MeasurableSet C → (κ ∘ₘ μ) C < ∞ →
      (μ ⊗ₘ κ) (F ∩ (univ ×ˢ C)) = 0)
    (hstrip : ∀ T : Set X, MeasurableSet T →
      (∀ A : Set Ω, MeasurableSet A → ∀ᵐ b ∂(κ ∘ₘ μ), b ∈ T → π b A = 0 ∨ π b A = 1) →
      (μ ⊗ₘ κ) (F ∩ (univ ×ˢ T)) = 0) :
    (μ ⊗ₘ κ) F = 0 := by
  let T := {b | π b ((fun a ↦ (a, b)) ⁻¹' F) ≠ 0}
  have hT : MeasurableSet T :=
    Kernel.measurable_kernel_prodMk_right hF (measurableSet_singleton 0).compl
  have htest (C : Set X) (hC : MeasurableSet C) :
      (μ ⊗ₘ κ) (F ∩ (univ ×ˢ C)) = 0 ↔ ∀ᵐ b ∂(κ ∘ₘ μ), b ∈ C → b ∉ T := by
    have hE := measurable_swap (hF.inter (.prod .univ hC))
    have he : ((κ ∘ₘ μ) ⊗ₘ π) (Prod.swap ⁻¹' (F ∩ (univ ×ˢ C))) =
        (μ ⊗ₘ κ) (F ∩ (univ ×ˢ C)) := by
      rw [compProd_posterior_eq_map_swap hp, Measure.map_apply hE measurable_swap.aemeasurable]
      rfl
    rw [← he, measure_eq_zero_iff_ae_notMem, Measure.ae_compProd_iff hE.compl]
    apply Filter.eventually_congr
    refine Filter.Eventually.of_forall fun b ↦ ?_
    have ht : b ∉ T ↔ ∀ᵐ a ∂π b, (a, b) ∉ F := by
      simp only [T, mem_ofPred_eq, not_not, measure_eq_zero_iff_ae_notMem, mem_preimage]
    by_cases hb : b ∈ C <;> simp [hb, ht]
  have hpure (C : Set X) (hc : C ⊆ T) (hC : MeasurableSet C) :
      (κ ∘ₘ μ) C = 0 ∨ (κ ∘ₘ μ) C = ∞ := by
    by_cases h : (κ ∘ₘ μ) C = ∞
    · exact Or.inr h
    left
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [(htest C hC).1 (hcut C hC (lt_top_iff_ne_top.2 h))] with b hb
    exact fun hbc ↦ hb hbc (hc hbc)
  have hz (A : Set Ω) (hA : MeasurableSet A) :
      ∀ᵐ b ∂(κ ∘ₘ μ), b ∈ T → π b A = 0 ∨ π b A = 1 := by
    have hfst := fst_map_swap_compProd κ μ
    rw [← hfst]
    apply Measure.ae_apply_eq_zero_or_one_of_mem_condKernel
      (mem_posterior_iff_mem_condKernel.1 hp) hT _ hA
    rw [hfst]
    exact hpure
  have hnull := (htest T hT).1 (hstrip T hT hz)
  have := (htest univ .univ).2 (hnull.mono fun _ hb _ ht ↦ hb ht ht)
  simpa using this

/-- Posterior domination implies forward domination for arbitrary data laws. -/
theorem absolutelyContinuous_of_posterior
    [SigmaAlgebra.CountableOrCountablyGenerated Ω X] (hη : η ∈ κ†μ)
    (hac : ∀ᵐ b ∂(κ ∘ₘ μ), η b ≪ μ) :
    ∀ᵐ a ∂μ, κ a ≪ κ ∘ₘ μ := by
  obtain ⟨π, _, hp⟩ := exists_isMarkovKernel_mem_posterior (κ := κ) (μ := μ)
  have ha : ∀ᵐ b ∂(κ ∘ₘ μ), π b ≪ μ := by
    filter_upwards [hac, Kernel.AEClass.eventuallyEq_of_mem hp hη] with b hb he
    rwa [he]
  have hj := compProd_posterior_eq_map_swap hp
  refine absolutelyContinuous_of_posterior_of_null_sections hj ha fun F hF hn ↦ ?_
  refine null_of_finite_cuts_and_zero_one hp hF (finite_cut_null hp F hF (.inl ⟨hn, ha⟩))
    fun T hT hzero ↦ ?_
  rw [measure_eq_zero_iff_ae_notMem, Measure.ae_compProd_iff (hF.inter (.prod .univ hT)).compl]
  filter_upwards [absolutelyContinuous_on_zero_one hj ha hT hzero] with a had
  by_cases h : κ a T = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with b hb using fun h ↦ hb h.2.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (had h (hn a))] with b hb using fun h ↦ hb h.1

/-- Forward domination implies posterior domination for arbitrary data laws. -/
theorem absolutelyContinuous_posterior_of_ac_comp
    [SigmaAlgebra.CountableOrCountablyGenerated X Ω] (hη : η ∈ κ†μ)
    (hac : ∀ᵐ a ∂μ, κ a ≪ κ ∘ₘ μ) :
    ∀ᵐ b ∂(κ ∘ₘ μ), η b ≪ μ := by
  obtain ⟨π, _, hp⟩ := exists_isMarkovKernel_mem_posterior (κ := κ) (μ := μ)
  suffices ha : ∀ᵐ b ∂(κ ∘ₘ μ), π b ≪ μ by
    filter_upwards [ha, Kernel.AEClass.eventuallyEq_of_mem hp hη] with b hb he
    rwa [← he]
  have hj : μ ⊗ₘ κ = ((κ ∘ₘ μ) ⊗ₘ π).map Prod.swap measurable_swap.aemeasurable := by
    rw [compProd_posterior_eq_map_swap hp,
      Measure.map_map measurable_swap.aemeasurable measurable_swap.aemeasurable]
    exact Measure.map_id'.symm
  refine absolutelyContinuous_of_posterior_of_null_sections hj hac fun F hF hn ↦ ?_
  rw [compProd_posterior_eq_map_swap hp, Measure.map_apply hF measurable_swap.aemeasurable]
  have hs := measurable_swap hF
  refine null_of_finite_cuts_and_zero_one hp hs (finite_cut_null hp _ hs (.inr ⟨hn, hac⟩))
    fun _ hT hzero ↦ ?_
  exact null_on_zero_one_strip hp hac hs hn hT hzero

/-- For finite forward kernels, posterior domination and forward domination are equivalent
under the respective countability assumptions. Both assertions concern entire rows. -/
theorem absolutelyContinuous_posterior_iff
    [SigmaAlgebra.CountableOrCountablyGenerated Ω X]
    [SigmaAlgebra.CountableOrCountablyGenerated X Ω] (hη : η ∈ κ†μ) :
    (∀ᵐ b ∂(κ ∘ₘ μ), η b ≪ μ) ↔ ∀ᵐ a ∂μ, κ a ≪ κ ∘ₘ μ :=
  ⟨absolutelyContinuous_of_posterior hη, absolutelyContinuous_posterior_of_ac_comp hη⟩

end Domination

end JointDomination

section Density

variable [μ.HasCompProd κ]
  [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel] {η : Kernel 𝓧 Ω}

section RadonNikodym

variable [SigmaAlgebra.CountableOrCountablyGenerated 𝓧 Ω] [IsFiniteMeasure μ] [IsFiniteKernel κ]

variable {f : Ω → 𝓧 → ℝ≥0∞} {g : 𝓧 → Ω → ℝ≥0∞}

/-- Jointly measurable forward and reverse densities agree on the product almost everywhere.
The reverse density need only represent the posterior rows almost everywhere. -/
lemma rnDeriv_posterior_ae_prod
    (hf : κ.IsRNDeriv (Kernel.const Ω (κ ∘ₘ μ)) f)
    (hg : Measurable (Function.uncurry g))
    (hr : ∀ᵐ x ∂(κ ∘ₘ μ), (η x).IsRNDeriv μ (g x)) (hη : η ∈ κ†μ)
    (h_ac : ∀ᵐ ω ∂μ, κ ω ≪ κ ∘ₘ μ) :
    ∀ᵐ p ∂(μ.prod (Measure.bind μ κ κ.aemeasurable)),
      g p.2 p.1 = f p.1 p.2 := by
  have := hasCompProd_of_mem_posterior hη
  have hgm : Measurable (fun p : Ω × 𝓧 ↦ g p.2 p.1) := hg.comp measurable_swap
  have hfm : Measurable (fun p : Ω × 𝓧 ↦ f p.1 p.2) := hf.measurable
  rw [Measure.prod_eq_productBySections μ (Measure.bind μ κ κ.aemeasurable)]
  -- We prove the a.e. equality by showing that integrals on the π-system of rectangles are equal.
  -- First, the integral of the left-hand side on `s ×ˢ t` is `(μ ⊗ₘ κ) (s ×ˢ t)`, which we prove
  -- by showing that it's equal to `((κ ∘ₘ μ) ⊗ η) (t ×ˢ s)` and using the main property of the
  -- posterior.
  have h1 {s : Set Ω} {t : Set 𝓧} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫⁻ x in s ×ˢ t, g x.2 x.1
        ∂μ.productBySections (Measure.bind μ κ κ.aemeasurable)
        = (μ ⊗ₘ κ) (s ×ˢ t) := by
    rw [setLIntegral_productBySections_symm _ hgm.aemeasurable, ← swap_compProd_posterior hη,
      Measure.swap_comp, Measure.map_apply (hs.prod ht) measurable_swap.aemeasurable,
      Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs]
    refine lintegral_congr_ae <| ae_restrict_of_ae ?_
    filter_upwards [absolutelyContinuous_posterior h_ac hη, hr] with x hx hd
    exact hd.setLIntegral_eq_of_measurable hx hs
  have h2 {s : Set Ω} {t : Set 𝓧} (hs : MeasurableSet s) (ht : MeasurableSet t) :
  -- Second, the integral of the right-hand side on `s ×ˢ t` is `(μ ⊗ₘ κ) (s ×ˢ t)`.
      ∫⁻ x in s ×ˢ t, f x.1 x.2
        ∂μ.productBySections (Measure.bind μ κ κ.aemeasurable)
        = (μ ⊗ₘ κ) (s ×ˢ t) := by
    rw [setLIntegral_productBySections _ hfm.aemeasurable, Measure.compProd_apply_prod hs ht]
    refine lintegral_congr_ae <| ae_restrict_of_ae ?_
    filter_upwards [h_ac] with ω h_ac
    change ∫⁻ x in t, f ω x ∂(Kernel.const Ω (κ ∘ₘ μ) ω) = _
    exact (hf.row ω).setLIntegral_eq_of_measurable h_ac ht
  -- We extend from the π-system to the σ-algebra.
  refine ae_eq_of_setLIntegral_prod_eq hgm.aemeasurable hfm.aemeasurable ?_ ?_
  · refine ne_of_lt ?_
    calc ∫⁻ x, g x.2 x.1
        ∂μ.productBySections (Measure.bind μ κ κ.aemeasurable)
    _ = (μ ⊗ₘ κ) Set.univ := by rw [← setLIntegral_univ, ← Set.univ_prod_univ, h1 .univ .univ]
    _ < ⊤ := measure_lt_top _ _
  · intro s hs t ht
    rw [h1 hs ht, h2 hs ht]

lemma rnDeriv_posterior
    (hf : κ.IsRNDeriv (Kernel.const Ω (κ ∘ₘ μ)) f)
    (hg : Measurable (Function.uncurry g))
    (hr : ∀ᵐ x ∂(κ ∘ₘ μ), (η x).IsRNDeriv μ (g x)) (hη : η ∈ κ†μ)
    (h_ac : ∀ᵐ ω ∂μ, κ ω ≪ κ ∘ₘ μ) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂(κ ∘ₘ μ),
      g x ω = f ω x := by
  have h := rnDeriv_posterior_ae_prod hf hg hr hη h_ac
  rw [Measure.prod_eq_productBySections μ (Measure.bind μ κ κ.aemeasurable)] at h
  convert! Measure.ae_ae_of_ae_prod h -- much faster than `exact`

lemma rnDeriv_posterior_symm
    (hf : κ.IsRNDeriv (Kernel.const Ω (κ ∘ₘ μ)) f)
    (hg : Measurable (Function.uncurry g))
    (hr : ∀ᵐ x ∂(κ ∘ₘ μ), (η x).IsRNDeriv μ (g x)) (hη : η ∈ κ†μ)
    (h_ac : ∀ᵐ ω ∂μ, κ ω ≪ κ ∘ₘ μ) :
    ∀ᵐ x ∂(κ ∘ₘ μ), ∀ᵐ ω ∂μ,
      g x ω = f ω x := by
  rw [Measure.ae_ae_comm]
  · exact rnDeriv_posterior hf hg hr hη h_ac
  · exact measurableSet_eq_fun hg (hf.measurable.comp measurable_swap)

/-- If `κ ω ≪ κ ∘ₘ μ` for `μ`-almost every `ω`, then for every representative `η` of `κ†μ`
and `κ ∘ₘ μ`-almost every `x`,
`η x = μ.withDensity (fun ω ↦ f ω x)`.
This is a form of **Bayes' theorem**.
The condition is true for example for countable `Ω`. -/
lemma posterior_eq_withDensity (hf : κ.IsRNDeriv (Kernel.const Ω (κ ∘ₘ μ)) f)
    (hη : η ∈ κ†μ)
    (h_ac : ∀ᵐ ω ∂μ, κ ω ≪ κ ∘ₘ μ) :
    ∀ᵐ x ∂(κ ∘ₘ μ), η x = μ.withDensity (fun ω ↦ f ω x) := by
  obtain ⟨η₀, _, hη₀⟩ := exists_isMarkovKernel_mem_posterior (κ := κ) (μ := μ)
  obtain ⟨g, hg⟩ := Kernel.exists_isRNDeriv η₀ (Kernel.const 𝓧 μ)
  have hr : ∀ᵐ x ∂(κ ∘ₘ μ), (η₀ x).IsRNDeriv μ (g x) := ae_of_all _ hg.row
  filter_upwards [rnDeriv_posterior_symm hf hg.measurable hr hη₀ h_ac,
    absolutelyContinuous_posterior h_ac hη₀, Kernel.AEClass.eventuallyEq_of_mem hη hη₀]
    with x h hac hx
  rw [hx, ← withDensity_congr_ae h]
  exact ((hg.row x).withDensity_eq_of_ac hac).symm

end RadonNikodym

end Density

section Semifinite

variable [μ.HasCompProd κ]
  [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]
  [Semifinite (κ ∘ₘ μ)] {η : Kernel 𝓧 Ω}

/-- A kernel with the main property of the posterior represents it, if `κ ∘ₘ μ` is semifinite. -/
lemma mem_posterior_of_compProd_eq [(κ ∘ₘ μ).HasCompProd η]
    (h : (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap) :
    η ∈ κ†μ := by
  have : ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).IsCondKernel η :=
    .of_compProd_eq (fst_map_swap_compProd κ μ) h
  have : Semifinite ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).fst := by
    rw [fst_map_swap_compProd κ μ]
    infer_instance
  exact mem_posterior_iff_mem_condKernel.2 Measure.IsCondKernel.mem_condKernel

/-- A kernel for which `(κ ∘ₘ μ) ⊗ₘ η` exists represents the posterior if and only if it has its
main property, if `κ ∘ₘ μ` is semifinite. -/
lemma mem_posterior_iff [(κ ∘ₘ μ).HasCompProd η] :
    η ∈ κ†μ ↔ (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap :=
  ⟨compProd_posterior_eq_map_swap, mem_posterior_of_compProd_eq⟩

/-- A kernel `η` with `(κ ∘ₘ μ) ⊗ₘ η = Kernel.swap Ω 𝓧 ∘ₘ μ ⊗ₘ κ` represents the posterior, if
`κ ∘ₘ μ` is semifinite. -/
lemma mem_posterior_of_compProd_eq_swap_comp [(κ ∘ₘ μ).HasCompProd η]
    (h : ((κ ∘ₘ μ) ⊗ₘ η) = Kernel.swap Ω 𝓧 ∘ₘ μ ⊗ₘ κ) :
    η ∈ κ†μ :=
  mem_posterior_of_compProd_eq <| by rw [h, Measure.swap_comp]

end Semifinite

section JointDensity

variable [μ.HasCompProd κ] [SFinite μ] [SFinite (κ ∘ₘ μ)] {r : Ω × 𝓧 → ℝ≥0∞}

/-- Reversing a joint density disintegrates the swapped law without any uniqueness assumption. -/
lemma isCondKernel_swap_of_jointDensity (hr : Measurable r)
    (h : μ ⊗ₘ κ = (μ.productBySections (κ ∘ₘ μ)).withDensity r) :
    let g := fun x ω ↦ r (ω, x)
    let hg : Measurable (Function.uncurry g) := hr.comp measurable_swap
    ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).IsCondKernel
      ((Kernel.const 𝓧 μ).withDensity g (Kernel.measurable_withDensity hg)) := by
  let g := fun x ω ↦ r (ω, x)
  have hg : Measurable (Function.uncurry g) := hr.comp measurable_swap
  have := Kernel.IsSFiniteKernel.withDensity (Kernel.const 𝓧 μ) hg
  refine Measure.IsCondKernel.of_compProd_eq (fst_map_swap_compProd κ μ) ?_
  rw [Measure.compProd_withDensity hg, Measure.compProd_const, h]
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hs, withDensity_apply _ (measurable_swap hs),
    ← Measure.productBySections_swap (μ := μ) (ν := κ ∘ₘ μ)]
  exact setLIntegral_map hs (hr.comp measurable_swap) measurable_swap

/-- The reversed sections have mass one almost everywhere, even without uniqueness. -/
lemma ae_isProbabilityMeasure_of_jointDensity [Semifinite (κ ∘ₘ μ)] (hr : Measurable r)
    (h : μ ⊗ₘ κ = (μ.productBySections (κ ∘ₘ μ)).withDensity r) :
    ∀ᵐ x ∂(κ ∘ₘ μ), IsProbabilityMeasure (μ.withDensity fun ω ↦ r (ω, x)) := by
  have : Semifinite ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).fst := by
    rw [fst_map_swap_compProd]
    infer_instance
  have := isCondKernel_swap_of_jointDensity hr h
  rw [← fst_map_swap_compProd]
  exact Measure.IsCondKernel.ae_isProbabilityMeasure _
    ((Kernel.const 𝓧 μ).withDensity (fun x ω ↦ r (ω, x))
      (Kernel.measurable_withDensity (hr.comp measurable_swap)))

/-- **Bayes' theorem from a joint density**. Uniqueness of the posterior class identifies
whole rows simultaneously. No forward row identification is assumed. -/
lemma posterior_eq_of_jointDensity [Semifinite (κ ∘ₘ μ)]
    [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]
    {η : Kernel 𝓧 Ω} (hη : η ∈ κ†μ) (hr : Measurable r)
    (h : μ ⊗ₘ κ = (μ.productBySections (κ ∘ₘ μ)).withDensity r) :
    ∀ᵐ x ∂(κ ∘ₘ μ), η x = μ.withDensity (fun ω ↦ r (ω, x)) := by
  have : Semifinite ((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).fst := by
    rw [fst_map_swap_compProd]
    infer_instance
  have := isCondKernel_swap_of_jointDensity hr h
  rw [← fst_map_swap_compProd]
  exact Kernel.AEClass.eventuallyEq_of_mem (mem_posterior_iff_mem_condKernel.mp hη)
    (Measure.IsCondKernel.mem_condKernel (η :=
      (Kernel.const 𝓧 μ).withDensity (fun x ω ↦ r (ω, x))
        (Kernel.measurable_withDensity (hr.comp measurable_swap))))

end JointDensity

/-- For σ-finite prior and data law, joint domination is exactly the condition for a
full joint density. Its class is the ordinary product-a.e. Radon–Nikodym derivative. -/
lemma absolutelyContinuous_joint_iff [μ.HasCompProd κ] [SigmaFinite μ]
    [SigmaFinite (κ ∘ₘ μ)] :
    μ ⊗ₘ κ ≪ μ.productBySections (κ ∘ₘ μ) ↔
      ∃ r, Measurable r ∧ μ ⊗ₘ κ = (μ.productBySections (κ ∘ₘ μ)).withDensity r := by
  constructor
  · intro h
    have hs : SigmaFinite (μ ⊗ₘ κ).snd := by rw [Measure.snd_compProd]; infer_instance
    have := SigmaFinite.of_map (μ ⊗ₘ κ) measurable_snd.aemeasurable hs
    obtain ⟨r, hr⟩ := Measure.exists_isRNDeriv (μ ⊗ₘ κ) (μ.productBySections (κ ∘ₘ μ))
    exact ⟨r, hr.measurable, (hr.withDensity_eq_of_ac h).symm⟩
  · rintro ⟨r, _, h⟩
    rw [h]
    exact withDensity_absolutelyContinuous _ _

/-- **Bayes' theorem** for a countable parameter space: for every representative `η` of
`κ†μ` and `κ ∘ₘ μ`-almost every `x`, `η x` is `μ` weighted by the densities of the measures `κ ω`
with respect to `κ ∘ₘ μ`, which dominates `κ ω` for `μ`-almost every `ω`
(`Measure.absolutelyContinuous_comp_of_countable`). -/
lemma posterior_eq_withDensity_of_countable {Ω : Type*} [Countable Ω] [SigmaAlgebra Ω]
    (κ : Kernel Ω 𝓧) [IsFiniteKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]
    {η : Kernel 𝓧 Ω} (hη : η ∈ κ†μ) {f : Ω → 𝓧 → ℝ≥0∞}
    (hf : ∀ ω, (κ ω).IsRNDeriv (κ ∘ₘ μ) (f ω)) :
    ∀ᵐ x ∂(κ ∘ₘ μ), η x = μ.withDensity (fun ω ↦ f ω x) := by
  obtain ⟨g, hg⟩ := Kernel.exists_isRNDeriv κ (Kernel.const Ω (κ ∘ₘ μ))
  have he : ∀ᵐ x ∂(κ ∘ₘ μ), ∀ ω, g ω x = f ω x := by
    refine ae_all_iff.2 fun ω ↦ ?_
    exact (hf ω).ae_eq (hg.row ω) |>.symm
  filter_upwards [posterior_eq_withDensity hg hη Measure.absolutelyContinuous_comp_of_countable,
    he] with x hx hall
  simp_rw [hx, hall]

section Bool

lemma posterior_boolKernel_apply_false (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure Bool) [IsFiniteMeasure π] {η : Kernel 𝓧 Bool}
    (hη : η ∈ (Kernel.boolKernel μ ν)†π) {d : 𝓧 → ℝ≥0∞}
    (hd : μ.IsRNDeriv (Kernel.boolKernel μ ν ∘ₘ π) d) :
    ∀ᵐ x ∂Kernel.boolKernel μ ν ∘ₘ π, η x {false} = π {false} * d x := by
  let κ := Kernel.boolKernel μ ν
  obtain ⟨g, hg⟩ := Kernel.exists_isRNDeriv κ (Kernel.const Bool (κ ∘ₘ π))
  have hr : μ.IsRNDeriv (κ ∘ₘ π) (g false) := by simpa [κ] using hg.row false
  filter_upwards [posterior_eq_withDensity hg hη Measure.absolutelyContinuous_comp_of_countable,
    hr.ae_eq hd] with x hx he
  rw [hx]
  simp [he]

lemma posterior_boolKernel_apply_true (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure Bool) [IsFiniteMeasure π] {η : Kernel 𝓧 Bool}
    (hη : η ∈ (Kernel.boolKernel μ ν)†π) {d : 𝓧 → ℝ≥0∞}
    (hd : ν.IsRNDeriv (Kernel.boolKernel μ ν ∘ₘ π) d) :
    ∀ᵐ x ∂Kernel.boolKernel μ ν ∘ₘ π, η x {true} = π {true} * d x := by
  let κ := Kernel.boolKernel μ ν
  obtain ⟨g, hg⟩ := Kernel.exists_isRNDeriv κ (Kernel.const Bool (κ ∘ₘ π))
  have hr : ν.IsRNDeriv (κ ∘ₘ π) (g true) := by simpa [κ] using hg.row true
  filter_upwards [posterior_eq_withDensity hg hη Measure.absolutelyContinuous_comp_of_countable,
    hr.ae_eq hd] with x hx he
  rw [hx]
  simp [he]

end Bool

end ProbabilityTheory
