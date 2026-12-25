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
