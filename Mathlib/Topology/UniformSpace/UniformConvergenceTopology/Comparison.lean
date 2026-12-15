/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.OnNeighborhoods

/-!
# Comparing families of uniform convergence

The comparison maps retain the topology and uniformity of each family. The direction
of the maps also determines where point evaluation is uniformly continuous.
-/

@[expose] public section

open Filter Set Topology
open scoped Uniformity

open UniformConvergence

namespace UniformOnFun

variable {α β : Type*} {γ ι : Type*}
variable {s : Set α} {p : Filter ι}

local notation "𝒰(" α ", " β ", " u ")" => @UniformFun.uniformSpace α β u

variable (α β) [UniformSpace β] (𝔖 : Set (Set α))

local notation "𝒱(" α ", " β ", " 𝔖 ", " u ")" => @UniformOnFun.uniformSpace α β u 𝔖

variable {α}

/-- The uniformity on `α →ᵤ[𝔖] β` is the same as the uniformity on `α →ᵤ β`,
provided that `Set.univ ∈ 𝔖`.

Here we formulate it as a `UniformEquiv`. -/
def uniformEquivUniformFun (h : univ ∈ 𝔖) : (α →ᵤ[𝔖] β) ≃ᵤ (α →ᵤ β) where
  toFun f := UniformFun.ofFun <| toFun _ f
  invFun f := ofFun _ <| UniformFun.toFun f
  uniformContinuous_toFun := by
    simp only [UniformContinuous, (UniformFun.hasBasis_uniformity _ _).tendsto_right_iff]
    intro U hU
    filter_upwards [UniformOnFun.gen_mem_uniformity _ _ h hU] with f hf x using hf x (mem_univ _)
  uniformContinuous_invFun := uniformContinuous_ofUniformFun _ _

/-- If `𝔖` and `𝔗` are families of sets in `α`, then the comparison map
`(α →ᵤ[𝔗] β) → (α →ᵤ[𝔖] β)` is uniformly continuous if every `s ∈ 𝔖` is contained in a finite
union of elements of `𝔗`.

With more API around `Order.Ideal`, this could be phrased in that language instead. -/
lemma uniformContinuous_ofFun_toFun (𝔗 : Set (Set α)) (h : ∀ s ∈ 𝔖, ∃ T ⊆ 𝔗, T.Finite ∧ s ⊆ ⋃₀ T) :
    UniformContinuous (ofFun 𝔖 ∘ toFun 𝔗 : (α →ᵤ[𝔗] β) → α →ᵤ[𝔖] β) := by
  simp only [UniformContinuous, UniformOnFun.uniformity_eq, iInf₂_comm (ι₂ := Set (β × β))]
  refine tendsto_iInf_iInf fun V ↦ tendsto_iInf_iInf fun hV ↦ ?_
  simp only [tendsto_iInf, tendsto_principal, Filter.Eventually, mem_biInf_principal]
  intro s hs
  obtain ⟨T, hT𝔗, hT, hsT⟩ := h s hs
  refine ⟨T, hT, hT𝔗, fun f hf ↦ ?_⟩
  simp only [UniformOnFun.gen, Set.mem_iInter, Set.mem_ofPred_eq] at hf ⊢
  intro x hx
  obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp <| hsT hx
  exact hf t ht x hxt

/-- For all functions into a nontrivial separated uniform space, the comparison map is
continuous precisely when each target set is covered by finitely many source sets.
Indeed, continuity at a constant function already forces this covering condition. -/
theorem continuous_ofFun_toFun_iff [Nontrivial β] [T0Space β] (𝔗 : Set (Set α)) :
    Continuous (ofFun 𝔖 ∘ toFun 𝔗 : (α →ᵤ[𝔗] β) → α →ᵤ[𝔖] β) ↔
      ∀ s ∈ 𝔖, ∃ T ⊆ 𝔗, T.Finite ∧ s ⊆ ⋃₀ T := by
  classical
  refine ⟨fun h s hs ↦ ?_, fun h ↦ (uniformContinuous_ofFun_toFun β 𝔖 𝔗 h).continuous⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne β
  obtain ⟨V, hV, habV⟩ := t0Space_iff_uniformity'.mp ‹T0Space β› hab
  let f : α →ᵤ[𝔗] β := ofFun 𝔗 (fun _ ↦ a)
  have hmem : {g : α →ᵤ[𝔗] β | ∀ x ∈ s, (a, toFun 𝔗 g x) ∈ V} ∈ 𝓝 f :=
    (h.continuousAt (x := f)).preimage_mem_nhds
      (UniformOnFun.gen_mem_nhds β 𝔖 (ofFun 𝔖 (fun _ ↦ a)) hs hV)
  -- Exact agreement on a source set implies closeness for every entourage.
  have hle : (⨅ t ∈ 𝔗, 𝓟 {g : α →ᵤ[𝔗] β | ∀ x ∈ t, toFun 𝔗 g x = a}) ≤ 𝓝 f := by
    rw [UniformOnFun.nhds_eq]
    refine iInf₂_mono fun t _ ↦ le_iInf₂ fun U hU ↦ principal_mono.mpr ?_
    exact fun g hg x hx ↦ mem_uniformity_of_eq hU (hg x hx).symm
  obtain ⟨T, hT, hT𝔗, hsub⟩ := mem_biInf_principal.mp (hle hmem)
  refine ⟨T, fun t ht ↦ hT𝔗 t ht, hT, fun x hx ↦ ?_⟩
  by_contra hmiss
  let g : α →ᵤ[𝔗] β := ofFun 𝔗 (fun y ↦ if y ∈ ⋃₀ T then a else b)
  have hg : ∀ t ∈ T, ∀ y ∈ t, toFun 𝔗 g y = a :=
    fun t ht y hy ↦ ite_eq_left (mem_sUnion.mpr ⟨t, ht, hy⟩)
  apply habV
  simpa only [g, toFun_ofFun, ite_eq_right hmiss] using hsub (mem_iInter₂.mpr hg) x hx

/-- For all functions into a nontrivial separated uniform space, finite unions of source
sets give the exact criterion for uniform continuity of the comparison map. -/
theorem uniformContinuous_ofFun_toFun_iff [Nontrivial β] [T0Space β] (𝔗 : Set (Set α)) :
    UniformContinuous (ofFun 𝔖 ∘ toFun 𝔗 : (α →ᵤ[𝔗] β) → α →ᵤ[𝔖] β) ↔
      ∀ s ∈ 𝔖, ∃ T ⊆ 𝔗, T.Finite ∧ s ⊆ ⋃₀ T :=
  ⟨fun h ↦ (continuous_ofFun_toFun_iff β 𝔖 𝔗).mp h.continuous,
    uniformContinuous_ofFun_toFun β 𝔖 𝔗⟩

/-- A specialized version of `UniformOnFun.uniformContinuous_ofFun_toFun` for convenience. -/
theorem uniformContinuous_ofFun_toFun_of_subset (𝔗 : Set (Set α)) (h : 𝔖 ⊆ 𝔗) :
    UniformContinuous (ofFun 𝔖 ∘ toFun 𝔗 : (α →ᵤ[𝔗] β) → α →ᵤ[𝔖] β) :=
  uniformContinuous_ofFun_toFun _ _ _ fun s _ ↦ ⟨{s}, by grind, by simp⟩

/-- A specialized version of `UniformOnFun.uniformContinuous_ofFun_toFun` for convenience. -/
theorem uniformContinuous_ofFun_toFun_of_mem (s : Set α) (h : s ∈ 𝔖) :
    UniformContinuous (ofFun {s} ∘ toFun 𝔖 : (α →ᵤ[𝔖] β) → α →ᵤ[{s}] β) :=
  uniformContinuous_ofFun_toFun_of_subset _ _ _ (by simpa)

set_option backward.isDefEq.respectTransparency false in
/-- If `u₁ ≤ u₂` and `𝔖₂ ⊆ 𝔖₁`, the uniform structure of `𝔖₁`-convergence for `u₁` is finer
than the pullback of the uniform structure of `𝔖₂`-convergence for `u₂` along the comparison map. -/
protected theorem mono ⦃u₁ u₂ : UniformSpace γ⦄ (hu : u₁ ≤ u₂) ⦃𝔖₁ 𝔖₂ : Set (Set α)⦄
    (h𝔖 : 𝔖₂ ⊆ 𝔖₁) :
    𝒱(α, γ, 𝔖₁, u₁) ≤ 𝒱(α, γ, 𝔖₂, u₂).comap (ofFun 𝔖₂ ∘ toFun 𝔖₁) := by
  simp only [UniformOnFun.uniformSpace, UniformSpace.comap_iInf, ← UniformSpace.comap_comap]
  exact le_iInf₂ fun s hs => iInf₂_le_of_le s (h𝔖 hs) (UniformSpace.comap_mono (UniformFun.mono hu))

/-- If `x : α` is in some `S ∈ 𝔖`, then evaluation at `x` is uniformly continuous on
`α →ᵤ[𝔖] β`. -/
theorem uniformContinuous_eval_of_mem {x : α} (hxs : x ∈ s) (hs : s ∈ 𝔖) :
    UniformContinuous ((Function.eval x : (α → β) → β) ∘ toFun 𝔖) :=
  (UniformFun.uniformContinuous_eval β (⟨x, hxs⟩ : s)).comp
    (UniformOnFun.uniformContinuous_restrict α β 𝔖 hs)

theorem uniformContinuous_eval_of_mem_sUnion {x : α} (hx : x ∈ ⋃₀ 𝔖) :
    UniformContinuous ((Function.eval x : (α → β) → β) ∘ toFun 𝔖) :=
  let ⟨_s, hs, hxs⟩ := hx
  uniformContinuous_eval_of_mem _ _ hxs hs

variable {β} {𝔖}

theorem uniformContinuous_eval (h : ⋃₀ 𝔖 = univ) (x : α) :
    UniformContinuous ((Function.eval x : (α → β) → β) ∘ toFun 𝔖) :=
  uniformContinuous_eval_of_mem_sUnion _ _ <| h.symm ▸ mem_univ _

end UniformOnFun
