/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Densities on an infinite atom

Absolute continuity need not give a full density. When the numerator is also the infinite
atom, the weighted-measure class exists even though the ordinary derivative germ does not.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace RowDensity

private noncomputable def atom : Kernel Unit Unit :=
  Kernel.const Unit (∞ • Measure.dirac ())

example : (∀ a, Kernel.const Unit (Measure.dirac ()) a ≪ atom a) ∧
    ¬ ∃ f, (Kernel.const Unit (Measure.dirac ())).IsDensity atom f := by
  refine ⟨fun _ ↦ Measure.absolutelyContinuous_smul ENNReal.top_ne_zero, ?_⟩
  rintro ⟨f, hf⟩
  have h := congrArg (fun μ : Measure Unit ↦ μ Set.univ) (hf.row ())
  simp only [atom, Kernel.const_apply, withDensity_smul_measure, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _)] at h
  by_cases hz : (Measure.dirac ()).withDensity (f ()) Set.univ = 0
  · simp [hz] at h
  · rw [ENNReal.top_mul hz] at h
    exact ENNReal.one_ne_top h.symm

private theorem density (r : ℝ≥0∞) (hr : r ≠ 0) :
    atom.IsDensity atom (fun _ _ ↦ r) := by
  refine ⟨measurable_const, fun a ↦ ?_⟩
  rw [atom, Kernel.const_apply, withDensity_const, smul_smul, ENNReal.mul_top hr]

example : Kernel.DensityClass.mk atom (fun _ _ ↦ 1) measurable_const =
    Kernel.DensityClass.mk atom (fun _ _ ↦ ∞) measurable_const := by
  apply Kernel.DensityClass.mk_eq_mk_iff.mpr
  exact fun a ↦ ((density 1 one_ne_zero).row a).trans
    ((density ∞ ENNReal.top_ne_zero).row a).symm

example : ¬ atom.HasUniqueRNDeriv atom := by
  intro h
  have he := (density 1 one_ne_zero).isRNDeriv.ae_eq
    (density ∞ ENNReal.top_ne_zero).isRNDeriv ()
  have hd : Measure.dirac () ≪ atom () := Measure.absolutelyContinuous_smul ENNReal.top_ne_zero
  have he' : ∀ᵐ _ ∂Measure.dirac (), (1 : ℝ≥0∞) = ∞ := hd.ae_le he
  rw [ae_dirac_eq] at he'
  exact ENNReal.one_ne_top (eventually_pure.mp he')

end RowDensity
