/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import Mathlib.Topology.Instances.Nat

/-! # The indexing family determines the domain and topology -/

open scoped UniformConvergence UniformConvergenceCLM

noncomputable section

section Functions

private abbrev Point := PUnit.{1}
private abbrev emptyFamily : Set (Set Point) := ∅
private abbrev wholeFamily : Set (Set Point) := {Set.univ}
private abbrev EmptyFunctions := Point →ᵤ[emptyFamily] ℕ
private abbrev WholeFunctions := Point →ᵤ[wholeFamily] ℕ

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (f : EmptyFunctions) : WholeFunctions := f

private def shrink : WholeFunctions → EmptyFunctions :=
  UniformOnFun.ofFun emptyFamily ∘ UniformOnFun.toFun wholeFamily

private def enlarge : EmptyFunctions → WholeFunctions :=
  UniformOnFun.ofFun wholeFamily ∘ UniformOnFun.toFun emptyFamily

example :
    @UniformContinuous WholeFunctions EmptyFunctions
      (UniformOnFun.uniformSpace Point ℕ wholeFamily)
      (UniformOnFun.uniformSpace Point ℕ emptyFamily) shrink :=
  UniformOnFun.uniformContinuous_ofFun_toFun_of_subset (α := Point) (β := ℕ)
    (𝔖 := emptyFamily) wholeFamily (Set.empty_subset _)

example :
    @Continuous WholeFunctions EmptyFunctions
      (UniformOnFun.topologicalSpace Point ℕ wholeFamily)
      (UniformOnFun.topologicalSpace Point ℕ emptyFamily) shrink :=
  (UniformOnFun.uniformContinuous_ofFun_toFun_of_subset (α := Point) (β := ℕ)
    (𝔖 := emptyFamily) wholeFamily (Set.empty_subset _)).continuous

/--
The map from the empty family to the full family is discontinuous. Evaluation on the full
family would pull the open singleton containing zero back to a proper nonempty open set in the
indiscrete space.
-/
private theorem notContinuous_enlarge : ¬
    @Continuous EmptyFunctions WholeFunctions
      (UniformOnFun.topologicalSpace Point ℕ emptyFamily)
      (UniformOnFun.topologicalSpace Point ℕ wholeFamily) enlarge := by
  intro h
  let eval : WholeFunctions → ℕ := fun f ↦ UniformOnFun.toFun wholeFamily f PUnit.unit
  have heval : Continuous eval :=
    (UniformOnFun.uniformContinuous_eval (β := ℕ) (𝔖 := wholeFamily)
      (by simp [wholeFamily]) PUnit.unit).continuous
  have hopen := (heval.comp h).isOpen_preimage ({0} : Set ℕ) (isOpen_discrete _)
  have htop : UniformOnFun.topologicalSpace Point ℕ emptyFamily = ⊤ := by
    simp [UniformOnFun.topologicalSpace_eq, emptyFamily]
  change @IsOpen EmptyFunctions (UniformOnFun.topologicalSpace Point ℕ emptyFamily) _ at hopen
  rw [htop] at hopen
  let f₀ : EmptyFunctions := UniformOnFun.ofFun emptyFamily (fun _ ↦ 0)
  let f₁ : EmptyFunctions := UniformOnFun.ofFun emptyFamily (fun _ ↦ 1)
  have h₀ : f₀ ∈ (eval ∘ enlarge) ⁻¹' ({0} : Set ℕ) := by rfl
  have h₁ : f₁ ∉ (eval ∘ enlarge) ⁻¹' ({0} : Set ℕ) := by
    simp [eval, enlarge, f₁, Function.comp_def]
  rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with he | he
  · rw [he] at h₀
    exact h₀
  · apply h₁
    rw [he]
    exact Set.mem_univ _

example : ¬ @UniformContinuous EmptyFunctions WholeFunctions
    (UniformOnFun.uniformSpace Point ℕ emptyFamily)
    (UniformOnFun.uniformSpace Point ℕ wholeFamily) enlarge :=
  fun h => notContinuous_enlarge h.continuous

end Functions

section FiniteCover

private abbrev singletons : Set (Set Bool) := {{false}, {true}}
private abbrev bothPoints : Set (Set Bool) := {Set.univ}

-- The singletons together cover the whole domain, although neither does so alone.
example : ¬ bothPoints ⊆ singletons := by
  rw [bothPoints, Set.singleton_subset_iff, singletons, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  exact ⟨(Set.singleton_ne_univ false).symm, (Set.singleton_ne_univ true).symm⟩

example :
    @UniformContinuous (Bool →ᵤ[singletons] Bool) (Bool →ᵤ[bothPoints] Bool)
      (UniformOnFun.uniformSpace Bool Bool singletons)
      (UniformOnFun.uniformSpace Bool Bool bothPoints)
      (UniformOnFun.ofFun bothPoints ∘ UniformOnFun.toFun singletons) := by
  apply (UniformOnFun.uniformContinuous_ofFun_toFun_iff Bool bothPoints singletons).mpr
  intro s _
  refine ⟨singletons, Set.Subset.rfl, by simp [singletons], ?_⟩
  intro x _
  refine Set.mem_sUnion.mpr ⟨{x}, ?_, by simp⟩
  cases x <;> simp [singletons]

-- Without the second singleton, no finite subfamily can control the value at true.
example : ¬ @Continuous (Bool →ᵤ[{{false}}] Bool) (Bool →ᵤ[bothPoints] Bool)
    (UniformOnFun.topologicalSpace Bool Bool {{false}})
    (UniformOnFun.topologicalSpace Bool Bool bothPoints)
    (UniformOnFun.ofFun bothPoints ∘ UniformOnFun.toFun {{false}}) := by
  intro h
  obtain ⟨T, hT, _, hcover⟩ :=
    (UniformOnFun.continuous_ofFun_toFun_iff Bool bothPoints {{false}}).mp h
      Set.univ (Set.mem_singleton _)
  obtain ⟨t, ht, htrue⟩ := Set.mem_sUnion.mp (hcover (Set.mem_univ true))
  obtain rfl := Set.mem_singleton_iff.mp (hT ht)
  simp at htrue

/-- error: Application type mismatch: The argument
  UniformOnFun.toFun bothPoints -/
#guard_msgs (substring := true) in
example : (Bool →ᵤ[singletons] Bool) → (Bool →ᵤ[bothPoints] Bool) :=
  UniformOnFun.ofFun singletons ∘ UniformOnFun.toFun bothPoints

example {α β : Type*} [UniformSpace β] (T : Set (Set α)) (u : Set α) (h : u ∈ T) :
    @UniformContinuous (α →ᵤ[T] β) (α →ᵤ[{u}] β)
      (UniformOnFun.uniformSpace α β T) (UniformOnFun.uniformSpace α β {u})
      (UniformOnFun.ofFun {u} ∘ UniformOnFun.toFun T) :=
  UniformOnFun.uniformContinuous_ofFun_toFun_of_mem (β := β) (𝔖 := T) u h

end FiniteCover

section ContinuousSemilinearMaps

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] (σ : 𝕜₁ →+* 𝕜₂)
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F]

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (f : E →SLᵤ[σ, ∅] F) : E →SLᵤ[σ, {Set.univ}] F := f

private def shrinkCLM : (E →SLᵤ[σ, {Set.univ}] F) → (E →SLᵤ[σ, ∅] F) :=
  UniformConvergenceCLM.ofFun σ F ∅ ∘ (UniformConvergenceCLM.ofFun σ F {Set.univ}).symm

example : @UniformContinuous (E →SLᵤ[σ, {Set.univ}] F) (E →SLᵤ[σ, ∅] F)
    (UniformConvergenceCLM.instUniformSpace σ F {Set.univ})
    (UniformConvergenceCLM.instUniformSpace σ F ∅) (shrinkCLM σ) :=
  UniformConvergenceCLM.uniformContinuous_mono σ F (Set.empty_subset {Set.univ})

example : @Continuous (E →SLᵤ[σ, {Set.univ}] F) (E →SLᵤ[σ, ∅] F)
    (UniformConvergenceCLM.instTopologicalSpace σ F {Set.univ})
    (UniformConvergenceCLM.instTopologicalSpace σ F ∅) (shrinkCLM σ) :=
  UniformConvergenceCLM.continuous_mono σ F (Set.empty_subset {Set.univ})

example (f : E →SLᵤ[σ, {Set.univ}] F) (x : E) : shrinkCLM σ f x = f x := rfl

end ContinuousSemilinearMaps

section RealLinearMaps

open UniformConvergenceCLM

private abbrev trivialFamily : Set (Set ℝ) := {∅}
private abbrev pointFamily : Set (Set ℝ) := {{1}}
private abbrev TrivialMaps := ℝ →Lᵤ[ℝ, trivialFamily] ℝ
private abbrev PointMaps := ℝ →Lᵤ[ℝ, pointFamily] ℝ
private abbrev wrap (S : Set (Set ℝ)) := ofFun (RingHom.id ℝ) ℝ S

private def changeToPoint : TrivialMaps → PointMaps :=
  wrap pointFamily ∘ (wrap trivialFamily).symm

private def changeToTrivial : PointMaps → TrivialMaps :=
  wrap trivialFamily ∘ (wrap pointFamily).symm

-- The empty subfamily covers the empty set for any source family.
private theorem uniformContinuous_toTrivial (S : Set (Set ℝ)) :
    UniformContinuous (wrap trivialFamily ∘ (wrap S).symm) := by
  apply (isUniformInducing_coeFn (RingHom.id ℝ) ℝ trivialFamily).uniformContinuous_iff.mpr
  have h : ∀ s ∈ trivialFamily, ∃ T ⊆ S, T.Finite ∧ s ⊆ ⋃₀ T := by
    intro s hs
    obtain rfl := Set.mem_singleton_iff.mp hs
    exact ⟨∅, Set.empty_subset _, Set.finite_empty, Set.empty_subset _⟩
  exact (UniformOnFun.uniformContinuous_ofFun_toFun ℝ trivialFamily S h).comp
    (isUniformInducing_coeFn (RingHom.id ℝ) ℝ S).uniformContinuous

example : @UniformContinuous PointMaps TrivialMaps
    (instUniformSpace (RingHom.id ℝ) ℝ pointFamily)
    (instUniformSpace (RingHom.id ℝ) ℝ trivialFamily) changeToTrivial :=
  uniformContinuous_toTrivial pointFamily

/-- error: Application type mismatch: The argument
  (wrap pointFamily).symm -/
#guard_msgs (substring := true) in
example : TrivialMaps → PointMaps := wrap trivialFamily ∘ (wrap pointFamily).symm

-- Zero and the identity are inseparable for {∅}, but evaluation at 1 distinguishes them.
private theorem notContinuous_changeToPoint : ¬ @Continuous TrivialMaps PointMaps
    (instTopologicalSpace (RingHom.id ℝ) ℝ trivialFamily)
    (instTopologicalSpace (RingHom.id ℝ) ℝ pointFamily) changeToPoint := by
  intro h
  let ev : PointMaps → ℝ := fun f => f 1
  have heval : Continuous ev :=
    (UniformOnFun.uniformContinuous_eval_of_mem ℝ pointFamily (Set.mem_singleton (1 : ℝ))
      (Set.mem_singleton ({1} : Set ℝ))).continuous.comp
      (isUniformInducing_coeFn (RingHom.id ℝ) ℝ pointFamily).uniformContinuous.continuous
  have : IndiscreteTopology (ℝ →Lᵤ[ℝ, ∅] ℝ) :=
    ⟨by simp [topologicalSpace_eq, UniformOnFun.topologicalSpace_eq]⟩
  have h₀ := Inseparable.all (wrap ∅ 0) (wrap ∅ (ContinuousLinearMap.id ℝ ℝ))
  have h₁ := h₀.map (uniformContinuous_toTrivial ∅).continuous
  exact zero_ne_one ((h₁.map h).map heval).eq

example : ¬ @UniformContinuous TrivialMaps PointMaps
    (instUniformSpace (RingHom.id ℝ) ℝ trivialFamily)
    (instUniformSpace (RingHom.id ℝ) ℝ pointFamily) changeToPoint :=
  fun h => notContinuous_changeToPoint h.continuous

end RealLinearMaps

section NamedTopologies

open scoped PointwiseConvergenceCLM CompactConvergenceCLM

private abbrev PointwiseMaps := ℝ →Lₚₜ[ℝ] ℝ
private abbrev CompactMaps := ℝ →L_c[ℝ] ℝ

example : PointwiseMaps = (ℝ →Lᵤ[ℝ, {s : Set ℝ | Finite s}] ℝ) := rfl
example : CompactMaps = (ℝ →Lᵤ[ℝ, {s : Set ℝ | IsCompact s}] ℝ) := rfl

example : Continuous (fun f : PointwiseMaps => f 1) := continuous_eval_const _
example : Continuous (fun f : CompactMaps => f 1) := continuous_eval_const _

example (f : PointwiseMaps) (x : ℝ) : PointwiseConvergenceCLM.equivWeakDual ℝ ℝ f x = f x := rfl
example (f : WeakDual ℝ ℝ) (x : ℝ) :
    (PointwiseConvergenceCLM.equivWeakDual ℝ ℝ).symm f x = f x := rfl
example (f : StrongDual ℝ ℝ) (x : ℝ) : f.toWeakDual x = f x := rfl

variable (L : ℝ →L[ℝ] ℝ) (x : ℝ)

example (f : PointwiseMaps) :
    (PointwiseConvergenceCLM.precomp ℝ L : PointwiseMaps →L[ℝ] PointwiseMaps) f x = f (L x) := rfl
example (f : PointwiseMaps) :
    (PointwiseConvergenceCLM.postcomp ℝ L : PointwiseMaps →L[ℝ] PointwiseMaps) f x = L (f x) := rfl
example (f : CompactMaps) :
    (L.precompCompactConvergenceCLM ℝ : CompactMaps →L[ℝ] CompactMaps) f x = f (L x) := rfl
example (f : CompactMaps) :
    (L.postcompCompactConvergenceCLM ℝ : CompactMaps →L[ℝ] CompactMaps) f x = L (f x) := rfl

end NamedTopologies
