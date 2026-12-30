/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Results about strongly measurable functions

In measure theory it is often assumed that some space is a `PolishSpace`, i.e. a separable and
completely metrizable topological space, because it ensures a nice interaction between the topology
and the measurable space structure. Moreover a strongly measurable function whose codomain is a
metric space is measurable and has a separable range
(see `stronglyMeasurable_iff_measurable_separable`). Therefore if the codomain is also complete,
by corestricting the function to the closure of its range, some results about measurable functions
can be extended to strongly measurable functions without assuming separability on the codomain.
The purpose of this file is to collect those results.

For relative almost everywhere strong measurability,
`Topology.IsEmbedding.aestronglyMeasurable_iff_exists_mapsTo` characterizes when a representative
descends through an embedding. For a Borel image in a completely metrizable space,
`Topology.IsEmbedding.aestronglyMeasurable_of_tendsto_ae` then applies to almost everywhere limits.
-/

public section

open Filter MeasureTheory Set TopologicalSpace

open scoped Topology

variable {ι X E : Type*} [SigmaAlgebra X] [TopologicalSpace E] [Countable ι] {l : Filter ι}
  [l.IsCountablyGenerated] {f : ι → X → E}

namespace MeasureTheory.StronglyMeasurable

theorem measurableSet_exists_tendsto [IsCompletelyPseudoMetrizableSpace E]
    (hf : ∀ i, StronglyMeasurable (f i)) :
    MeasurableSet {x | ∃ c, Tendsto (f · x) l (𝓝 c)} := by
  obtain rfl | hl := eq_or_neBot l
  · simp_all
  borelize E
  let := upgradeIsCompletelyPseudoMetrizable E
  let s := closure (⋃ i, range (f i))
  have : SecondCountableTopology s := @UniformSpace.secondCountable_of_separable s _ _
    (IsSeparable.iUnion (fun i ↦ (hf i).isSeparable_range)).closure.separableSpace
  have : IsCompletelyPseudoMetrizableSpace s := isClosed_closure.isCompletelyPseudoMetrizableSpace
  let g i x : s := ⟨f i x, subset_closure <| mem_iUnion.2 ⟨i, ⟨x, rfl⟩⟩⟩
  have mg i : Measurable (g i) := (hf i).measurable.subtype_mk
  convert! MeasureTheory.measurableSet_exists_tendsto (l := l) mg with x
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨⟨c, ?_⟩, tendsto_subtype_rng.2 hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, tendsto_subtype_rng.1 hc⟩⟩
  exact mem_closure_of_tendsto hc (Eventually.of_forall fun i ↦ mem_iUnion.2 ⟨i, ⟨x, rfl⟩⟩)

protected theorem limUnder [hE : Nonempty E] [IsCompletelyMetrizableSpace E]
    (hf : ∀ i, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun x ↦ limUnder l (f · x)) := by
  obtain rfl | hl := eq_or_neBot l
  · simpa [limUnder, Filter.map_bot] using stronglyMeasurable_const
  let e := Classical.choice hE
  let conv := {x | ∃ c, Tendsto (f · x) l (𝓝 c)}
  have mconv : MeasurableSet conv := StronglyMeasurable.measurableSet_exists_tendsto hf
  have hconv : StronglyMeasurable (fun x : conv ↦ limUnder l (f · x)) := by
    refine stronglyMeasurable_of_tendsto l
      (fun i ↦ (hf i).comp_measurable measurable_subtype_coe) ?_
    refine tendsto_pi_nhds.2 fun x ↦ ?_
    obtain ⟨c, hc⟩ := x.2
    rwa [hc.limUnder_eq]
  have : (fun x ↦ limUnder l (f · x)) = ((↑) : conv → X).extend
      (fun x ↦ limUnder l (f · x)) (fun _ ↦ e) := by
    ext x
    by_cases hx : x ∈ conv
    · rw [Function.extend_val_apply hx]
    · rw [Function.extend_val_apply' hx, limUnder_of_not_tendsto hx]
  rw [this]
  exact (MeasurableEmbedding.subtype_coe mconv).stronglyMeasurable_extend hconv
    stronglyMeasurable_const

end MeasureTheory.StronglyMeasurable

/-! ### Relative strong measurability under embeddings

Here `m` governs the representative and `μ` lives on `m₀`. An ambient null set need not
have a null cover in `m`. In particular the range condition below needs an event in `m`.
-/

namespace Topology.IsEmbedding

variable {α β γ : Type*} [TopologicalSpace β] [TopologicalSpace γ]
  {m₀ m : SigmaAlgebra α} {μ : Measure[m₀] α} {j : β → γ} {g : α → β}

/-- A strongly `m`-measurable representative `h` of `j ∘ g` descends to the original space
exactly when it takes values in the image on some `m`-measurable set of full measure. -/
theorem aestronglyMeasurable_iff_exists_mapsTo [MetrizableSpace γ] (hj : IsEmbedding j)
    {h : α → γ} (hh : StronglyMeasurable[m] h) (he : j ∘ g =ᵐ[μ] h) :
    AEStronglyMeasurable[m] g μ ↔
      ∃ s ∈ m, (∀ᵐ x ∂μ, x ∈ s) ∧ MapsTo h s (range j) := by
  constructor
  · rintro ⟨u, hu, hgu⟩
    refine ⟨{x | j (u x) = h x}, (hj.continuous.comp_stronglyMeasurable hu).measurableSet_eq_fun hh,
      ?_, fun x hx ↦ ⟨u x, hx⟩⟩
    filter_upwards [he, hgu] with x hx hxu
    exact (congrArg j hxu.symm).trans hx
  · rintro ⟨s, hs, hsμ, hmem⟩
    have := hj.metrizableSpace
    choose u hu using fun x : s ↦ hmem x.property
    have hum : StronglyMeasurable u := by
      apply (Embedding.comp_stronglyMeasurable_iff hj).mp
      simp_rw [hu]
      exact hh.comp_measurable measurable_subtype_coe
    obtain ⟨v, hv, hvu⟩ := (MeasurableEmbedding.subtype_coe hs).exists_stronglyMeasurable_extend
      hum (fun x ↦ ⟨g x⟩)
    refine ⟨v, hv, ?_⟩
    filter_upwards [he, hsμ] with x hx hxs
    have hvx : v x = u ⟨x, hxs⟩ := congrFun hvu ⟨x, hxs⟩
    rw [hvx]
    exact hj.injective (hx.trans (hu ⟨x, hxs⟩).symm)

/-- A Borel image suffices to reflect almost everywhere strong measurability even when
the σ-algebra of the representative differs from that of the measure. -/
theorem aestronglyMeasurable_comp_iff_of_borel_range [MetrizableSpace γ]
    (hj : IsEmbedding j) (hr : range j ∈ borel γ) :
    AEStronglyMeasurable[m] (j ∘ g) μ ↔ AEStronglyMeasurable[m] g μ := by
  refine ⟨?_, fun hg ↦ hj.continuous.comp_aestronglyMeasurable hg⟩
  rintro ⟨h, hh, he⟩
  borelize γ
  refine (hj.aestronglyMeasurable_iff_exists_mapsTo hh he).mpr
    ⟨h ⁻¹' range j, hh.measurable hr, ?_, fun _ hx ↦ hx⟩
  exact he.mono fun x hx ↦ ⟨g x, hx⟩

/-- Relative almost everywhere strong measurability passes to almost everywhere limits
if the target embeds as a Borel subset of a completely metrizable space. -/
theorem aestronglyMeasurable_of_tendsto_ae [IsCompletelyMetrizableSpace γ]
    (hj : IsEmbedding j) (hr : range j ∈ borel γ)
    {κ : Type*} {u : Filter κ} [NeBot u] [IsCountablyGenerated u] {F : κ → α → β}
    (hf : ∀ i, AEStronglyMeasurable[m] (F i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) u (𝓝 (g x))) :
    AEStronglyMeasurable[m] g μ := by
  obtain hα | hα := isEmpty_or_nonempty α
  · exact ⟨g, .of_subsingleton_dom, .rfl⟩
  have : Nonempty γ := hα.map (j ∘ g)
  -- Pass to a sequence so the chosen representatives agree simultaneously almost everywhere.
  obtain ⟨v, hv⟩ := u.exists_seq_tendsto
  have hseq (n : ℕ) := hj.continuous.comp_stronglyMeasurable (hf (v n)).stronglyMeasurable_mk
  refine (hj.aestronglyMeasurable_comp_iff_of_borel_range hr).mp
    ⟨_, StronglyMeasurable.limUnder (l := atTop) hseq, ?_⟩
  filter_upwards [hlim, ae_all_iff.2 fun n ↦ (hf (v n)).ae_eq_mk] with x hx hux
  exact ((hj.continuous.tendsto _).comp ((hx.comp hv).congr hux)).limUnder_eq.symm

end Topology.IsEmbedding

namespace MeasureTheory

variable {X E ι : Type*} [SigmaAlgebra X] [CommMonoid E] [TopologicalSpace E]

section

variable [ContinuousMul E] {L : SummationFilter ι} [L.NeBot] [L.filter.IsCountablyGenerated]

/-- The infinite product of strongly measurable functions is measurable, `HasProd` version. -/
@[to_additive (attr := fun_prop)
/-- The infinite sum of strongly measurable functions is measurable, `HasSum` version. -/]
theorem StronglyMeasurable.hasProd [PseudoMetrizableSpace E] {f : ι → X → E} {g : X → E}
    (h : ∀ i : ι, StronglyMeasurable (f i)) (h' : ∀ x, HasProd (fun i ↦ f i x) (g x) L) :
    StronglyMeasurable g := by
  refine stronglyMeasurable_of_tendsto L.filter ?_ (tendsto_pi_nhds.mpr h')
  fun_prop

variable [PseudoMetrizableSpace E]

/-- The infinite product of strongly measurable functions is measurable. -/
@[to_additive (attr := fun_prop)
/-- The infinite sum of strongly measurable functions is measurable. -/]
theorem StronglyMeasurable.tprod {f : ι → X → E}
    (h : ∀ i : ι, StronglyMeasurable (f i))
    (hp : ∀ x, HasUniqueProd (fun i ↦ f i x) L := by intro x; unique_sum) :
    StronglyMeasurable (fun x ↦ tprod (fun i ↦ f i x) L (hp x)) := by
  exact stronglyMeasurable_of_tendsto L.filter (by fun_prop)
    (tendsto_pi_nhds.mpr fun x ↦ (hp x).hasProd)

/-- The product of almost everywhere strongly measurable functions is measurable. -/
@[to_additive (attr := fun_prop)
/-- The sum of almost everywhere strongly measurable functions is measurable. -/]
theorem AEStronglyMeasurable.tprod {μ : MeasureTheory.Measure X} {f : ι → X → E}
    (h : ∀ i : ι, AEStronglyMeasurable (f i) μ)
    (hp : ∀ x, HasUniqueProd (fun i ↦ f i x) L := by intro x; unique_sum) :
    AEStronglyMeasurable (fun x ↦ tprod (fun i ↦ f i x) L (hp x)) μ := by
  refine aestronglyMeasurable_of_tendsto_ae L.filter
    (f := fun s x => ∏ i ∈ s, f i x) (by fun_prop) ?_
  exact .of_forall fun x ↦ (hp x).hasProd

/-- The product of strongly measurable functions is measurable. -/
@[to_additive (attr := fun_prop)
/-- The sum of strongly measurable functions is measurable. -/]
theorem StronglyMeasurable.tprod' {f : ι → X → E}
    (h : ∀ i : ι, StronglyMeasurable (f i))
    (hp : HasUniqueProd f L := by unique_sum) :
    StronglyMeasurable (_root_.tprod f L hp) := by
  exact stronglyMeasurable_of_tendsto L.filter (by fun_prop)
    hp.hasProd

/-- The product of almost everywhere strongly measurable functions is measurable. -/
@[to_additive (attr := fun_prop)
/-- The sum of almost everywhere strongly measurable functions is measurable. -/]
theorem AEStronglyMeasurable.tprod' {μ : MeasureTheory.Measure X} {f : ι → X → E}
    (h : ∀ i : ι, AEStronglyMeasurable (f i) μ)
    (hp : HasUniqueProd f L := by unique_sum) :
    AEStronglyMeasurable (_root_.tprod f L hp) μ := by
  refine aestronglyMeasurable_of_tendsto_ae L.filter
    (f := fun s => ∏ i ∈ s, f i) (by fun_prop) ?_
  exact .of_forall fun x ↦ hp.hasProd.apply_nhds x

end

end MeasureTheory
