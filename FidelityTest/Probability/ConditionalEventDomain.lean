/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Counterexamples.CondCDF
import Mathlib.Probability.Independence.ZeroOne

/-!
# Conditional probability beyond finite measures

Full conditioning for counting measure on the reals has the expected indicator classes.
Trivial conditioning of an infinite atom fails uniqueness even for the whole space, which
also prevents the empty product test for indexed conditional independence.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace ConditionalEventDomain

section Constructors

variable {Ω : Type*} {m : SigmaAlgebra Ω} [mΩ : SigmaAlgebra Ω] {μ : Measure Ω} {s : Set Ω}

example (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] (hs : NullMeasurableSet s μ) :
    HasCondEventProb m μ s :=
  .of_sigmaFinite hm hs

example (hm : m ≤ mΩ) [IsFiniteMeasure μ] (hs : NullMeasurableSet s μ) :
    condEventProb (.of_sigmaFinite hm hs) = μ⟦s | m⟧ :=
  condEventProb_eq_condExp _

end Constructors

section Full

local instance : Semifinite ((Measure.count : Measure ℝ).trim le_rfl) := by
  rw [trim_eq_self]
  infer_instance

private theorem count_domain {s : Set ℝ} (hs : MeasurableSet s) :
    HasCondEventProb Real.sigmaAlgebra Measure.count s :=
  .of_measurable le_rfl hs

example {s : Set ℝ} (hs : MeasurableSet s) :
    ¬ SigmaFinite (Measure.count : Measure ℝ) ∧
      (s.indicator fun _ ↦ (1 : ℝ)) ∈ condEventProb (count_domain hs) :=
  ⟨Counterexample.CondCDF.not_sigmaFinite_count,
    (mem_condEventProb_iff _).mpr (isCondEventProb_indicator le_rfl hs)⟩

-- Even two copies of the entire Borel σ-algebra are independent given that σ-algebra.
private theorem count_indep :
    CondIndep Real.sigmaAlgebra Real.sigmaAlgebra Real.sigmaAlgebra le_rfl Measure.count :=
  condIndep_self_iff.mpr le_eventuallySigmaAlgebra

example {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ} (hg : g ∈ condEventProb (count_domain hs)) :
    ∀ᵐ x ∂(Measure.count : Measure ℝ), g x = 0 ∨ g x = 1 :=
  IsCondEventProb.ae_eq_zero_or_one_of_condIndepSet_self le_rfl
    (count_indep.condIndepSet_of_measurableSet hs hs) ((mem_condEventProb_iff _).mp hg)

example : (id : ℝ → ℝ) ⟂ᵢ[id, measurable_id; Measure.count] (id : ℝ → ℝ) := by
  simpa only [CondIndepFun, SigmaAlgebra.comap_id] using count_indep

end Full

private noncomputable def atom : Measure Unit := ∞ • Measure.dirac ()

private theorem atom_version (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    IsCondEventProb ⊥ atom univ (fun _ ↦ r) := by
  refine ⟨.univ, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ ⟨hr.le, hr'⟩, fun t _ ↦ ?_⟩
  rw [setLIntegral_const, inter_univ, atom, Measure.smul_apply, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']

private theorem atom_no_class : ¬ HasCondEventProb ⊥ atom univ := by
  intro h
  have he := h.unique (atom_version 1 zero_lt_one le_rfl)
    (atom_version (1 / 2) (by norm_num) (by norm_num))
  have hδ : Measure.dirac () ≪ atom := Measure.absolutelyContinuous_smul ENNReal.top_ne_zero
  have he' : ∀ᵐ _ ∂Measure.dirac (), (1 : ℝ) = 1 / 2 := hδ.ae_le he
  rw [ae_dirac_eq, eventually_pure] at he'
  norm_num at he'

/--
error: Type mismatch
  condEventProb
has type
  HasCondEventProb ⊥ atom univ → (ae atom).Germ ℝ
but is expected to have type
  (ae atom).Germ ℝ
-/
#guard_msgs in
example : Germ (ae atom) ℝ := condEventProb (m := ⊥) (μ := atom) (s := univ)

-- An empty second family cannot hide an undefined first factor.
example : ¬ CondIndepSets ⊥ bot_le {univ} ∅ atom :=
  fun h ↦ atom_no_class (h.domain_left _ (mem_singleton _))

-- There are no factors at all. The empty intersection still has to have a class.
example : ¬ iCondIndepSets ⊥ bot_le (fun _ : Empty ↦ ∅) atom := by
  intro h
  obtain ⟨hu, _⟩ := h.factorization ∅ (f := fun _ ↦ univ) (by simp)
  exact atom_no_class (by simpa using hu)

end ConditionalEventDomain
