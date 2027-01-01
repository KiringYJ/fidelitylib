/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Counterexamples.CondKernel
import Mathlib.Probability.Kernel.Disintegration.Semifinite

/-!
# Disintegration over semifinite first marginals

Counting measure on the reals tests uniqueness outside the σ-finite case.
An added segment obstructs existence, while an infinite atom distinguishes
Markov uniqueness from uniqueness among unrestricted disintegrations.
-/

open MeasureTheory ProbabilityTheory Counterexample.CondKernel Counterexample.CondCDF

noncomputable section

namespace SemifiniteDisintegration

section Counting

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

private def joint := (Measure.count : Measure ℝ) ⊗ₘ Kernel.const ℝ ν

private lemma fst_joint : (joint ν).fst = Measure.count :=
  Measure.fst_compProd _ _

example : ¬ SigmaFinite (joint ν).fst := by
  rw [fst_joint]
  exact not_sigmaFinite_count

local instance : Semifinite (joint ν).fst := by
  rw [fst_joint]
  infer_instance

local instance : (joint ν).IsCondKernel (Kernel.const ℝ ν) :=
  .of_compProd_eq (fst_joint ν) rfl

local instance : (joint ν).HasUniqueCondKernel where
  exists_isMarkovKernel_isCondKernel := ⟨Kernel.const ℝ ν, inferInstance, inferInstance⟩
  ae_eq_of_isCondKernel η ξ _ _ _ _ := Measure.IsCondKernel.ae_eq η ξ

example (η : Kernel ℝ ℝ) [(joint ν).IsCondKernel η] :
    (∀ᵐ a ∂(joint ν).fst, IsProbabilityMeasure (η a)) ∧
    (∀ᵐ a ∂(joint ν).fst, η a = ν) ∧ η ∈ (joint ν).condKernel :=
  ⟨Measure.IsCondKernel.ae_isProbabilityMeasure _ _,
    Measure.IsCondKernel.ae_eq (ρ := joint ν) η (Kernel.const ℝ ν),
    Measure.IsCondKernel.mem_condKernel⟩

end Counting

-- Comparing a single event needs no countability hypothesis on the target.
example {Ω : Type*} [SigmaAlgebra Ω] (ρ : Measure (ℝ × Ω)) [Semifinite ρ.fst]
    (η ξ : Kernel ℝ Ω) [ρ.IsCondKernel η] [ρ.IsCondKernel ξ] {s : Set Ω}
    (hs : MeasurableSet s) : ∀ᵐ a ∂ρ.fst, η a s = ξ a s :=
  Measure.IsCondKernel.ae_eq_apply η ξ hs

example : Semifinite countGaussianAddSegment.fst ∧
    ¬ countGaussianAddSegment.HasUniqueCondKernel :=
  ⟨semifinite_fst_countGaussianAddSegment, not_hasUniqueCondKernel_countGaussianAddSegment⟩

/--
error: failed to synthesize instance of type class
  ρ.HasUniqueCondKernel

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (ρ : Measure (ℝ × ℝ)) [Semifinite ρ.fst] : Kernel.AEClass (ae ρ.fst) ℝ :=
  ρ.condKernel

example : infDirac.HasUniqueCondKernel ∧
    ∃ ξ : Kernel Unit ℝ, IsFiniteKernel ξ ∧ infDirac.IsCondKernel ξ ∧
      ¬ (∀ᵐ a ∂infDirac.fst, IsProbabilityMeasure (ξ a)) ∧
      ¬ (∀ᵐ a ∂infDirac.fst, ξ a = Measure.dirac 0) := by
  have := isCondKernel_infDirac
  exact ⟨inferInstance, Measure.IsCondKernel.exists_not_ae_isProbabilityMeasure
    (Kernel.const Unit (Measure.dirac (0 : ℝ))) not_semifinite_fst_infDirac⟩

example (κ : Kernel Unit (ℝ × ℝ)) (η ξ : Kernel (Unit × ℝ) ℝ)
    [κ.IsCondKernel η] [κ.IsCondKernel ξ] [Semifinite (κ.fst ())]
    [(κ ()).HasUniqueCondKernel] :
    (∀ᵐ a ∂κ.fst (), IsProbabilityMeasure (η ((), a))) ∧
    (∀ᵐ a ∂κ.fst (), η ((), a) = ξ ((), a)) ∧
    Kernel.sectR η () ∈ (κ ()).condKernel :=
  ⟨Kernel.IsCondKernel.ae_isProbabilityMeasure κ η (),
    Kernel.IsCondKernel.ae_eq (κ := κ) η ξ (),
    Kernel.IsCondKernel.sectR_mem_condKernel (κ := κ) ()⟩

end SemifiniteDisintegration
