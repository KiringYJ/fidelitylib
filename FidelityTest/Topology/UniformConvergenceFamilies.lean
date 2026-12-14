/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Topology.Algebra.Module.Spaces.UniformConvergenceCLM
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

section ContinuousSemilinearMaps

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] (σ : 𝕜₁ →+* 𝕜₂)
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F]

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (f : E →SLᵤ[σ, ∅] F) : E →SLᵤ[σ, {Set.univ}] F := f

private def shrinkCLM : (E →SLᵤ[σ, {Set.univ}] F) → (E →SLᵤ[σ, ∅] F) :=
  UniformConvergenceCLM.ofFun σ F ∅ ∘ (UniformConvergenceCLM.ofFun σ F {Set.univ}).symm

example : UniformContinuous (shrinkCLM (E := E) (F := F) σ) :=
  UniformConvergenceCLM.uniformContinuous_mono σ F (Set.empty_subset {Set.univ})

example : Continuous (shrinkCLM (E := E) (F := F) σ) :=
  (UniformConvergenceCLM.uniformContinuous_mono σ F (Set.empty_subset {Set.univ})).continuous

example (f : E →SLᵤ[σ, {Set.univ}] F) (x : E) : shrinkCLM σ f x = f x := rfl

end ContinuousSemilinearMaps
