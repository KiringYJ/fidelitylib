/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Normalized shifts in the Hurwitz series

A class in the unit circle has a unique representative in `(0, 1]`. The alternative
representative zero gives the same sum as one by omitting the zero denominator. Outside
`[0, 1]` the ordinary shifted series need not agree even for congruent parameters.
-/

@[expose] public noncomputable section

open Set Complex

/-- A term of the defining Dirichlet series of ζ. The positive index makes the denominator
nonzero for every complex exponent, independently of convergence of the series. -/
abbrev riemannZetaTerm (s : ℂ) (n : ℕ+) : ℂ := 1 / ((n : ℕ) : ℂ) ^ s

namespace HurwitzZeta

/-- A term of the Hurwitz series, indexed by exactly the nonzero bases. -/
abbrev hurwitzZetaTerm (b : ℝ) (s : ℂ) (n : {n : ℕ // (n : ℝ) + b ≠ 0}) : ℂ :=
  let h : IsUnit ((((n : ℕ) : ℂ) + b) ^ s) :=
    (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast n.2))).isUnit
  Checked.div 1 ((((n : ℕ) : ℂ) + b) ^ s) h

/-- Every shift has a representative in the classical range `(0, 1]`. -/
theorem exists_representative_Ioc (a : UnitAddCircle) :
    ∃ b : ℝ, b ∈ Ioc 0 1 ∧ (b : UnitAddCircle) = a := by
  let b := AddCircle.equivIoc (1 : ℝ) 0 a
  exact ⟨b, by simpa using b.property, AddCircle.coe_equivIoc⟩

variable {s w : ℂ}

/-- At zero the omitted denominator leaves exactly the positive indices. -/
theorem hasSum_hurwitzZetaTerm_zero_iff :
    HasSum (hurwitzZetaTerm 0 s) w ↔ HasSum (riemannZetaTerm s) w := by
  let e : {n : ℕ // (n : ℝ) + 0 ≠ 0} ≃ ℕ+ :=
    Equiv.subtypeEquivRight fun n ↦ by simp [Nat.pos_iff_ne_zero]
  rw [← e.hasSum_iff]
  apply iff_of_eq
  congr 1
  funext n
  simp only [hurwitzZetaTerm, ofReal_zero, add_zero]
  rfl

private def positiveShiftEquiv (b : ℝ) (hb : 0 < b) : ℕ ≃ {n : ℕ // (n : ℝ) + b ≠ 0} :=
  (Equiv.subtypeUnivEquiv fun n : ℕ ↦ (add_pos_of_nonneg_of_pos n.cast_nonneg hb).ne').symm

/-- At one the succession of indices `0, 1, …` gives the positive-integer series. -/
theorem hasSum_hurwitzZetaTerm_one_iff :
    HasSum (hurwitzZetaTerm 1 s) w ↔ HasSum (riemannZetaTerm s) w := by
  rw [← (positiveShiftEquiv 1 zero_lt_one).hasSum_iff, ← Equiv.pnatEquivNat.symm.hasSum_iff]
  apply iff_of_eq
  congr 1
  funext n
  simp only [Function.comp_apply, hurwitzZetaTerm, ofReal_one, riemannZetaTerm,
    Equiv.pnatEquivNat, Equiv.coe_fn_symm_mk, Nat.succPNat_coe, Nat.cast_succ]
  rfl

private theorem hasSum_of_mem_Ioc {b c : ℝ} (hb : b ∈ Icc 0 1) (hc : c ∈ Ioc 0 1)
    (he : (b : UnitAddCircle) = (c : UnitAddCircle)) :
    HasSum (hurwitzZetaTerm b s) w ↔ HasSum (hurwitzZetaTerm c s) w := by
  have hinj {y : ℝ} (hy : y ∈ Ioc 0 1) : (c : UnitAddCircle) = (y : UnitAddCircle) ↔ c = y :=
    AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (by simpa using hc) (by simpa using hy)
  rcases hb.1.eq_or_lt with h | h
  · subst b
    have hc1 : c = 1 := (hinj (y := 1) (by simp)).mp
      (he.symm.trans (AddCircle.coe_period (1 : ℝ)).symm)
    rw [hc1, hasSum_hurwitzZetaTerm_zero_iff, hasSum_hurwitzZetaTerm_one_iff]
  · have hcb : c = b := (hinj ⟨h, hb.2⟩).mp he.symm
    rw [hcb]

/-- The series with the zero denominator omitted is independent of the representative
in the closed unit interval, including the two presentations of the zero class. -/
theorem hasSum_hurwitzZetaTerm_congr {b c : ℝ} (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1)
    (he : (b : UnitAddCircle) = (c : UnitAddCircle)) :
    HasSum (hurwitzZetaTerm b s) w ↔ HasSum (hurwitzZetaTerm c s) w := by
  obtain ⟨d, hd, hde⟩ := exists_representative_Ioc (b : UnitAddCircle)
  exact (hasSum_of_mem_Ioc hb hd hde.symm).trans
    (hasSum_of_mem_Ioc hc hd (hde.trans he).symm).symm

/-- Moving the ordinary shift from one half to three halves removes the first term. -/
theorem hasSum_hurwitzZetaTerm_three_halves (h : HasSum (hurwitzZetaTerm (1 / 2) s) w) :
    HasSum (hurwitzZetaTerm (3 / 2) s) (w - (2 : ℂ) ^ s) := by
  rw [← (positiveShiftEquiv (1 / 2) (by norm_num)).hasSum_iff, ← hasSum_nat_add_iff' 1] at h
  rw [← (positiveShiftEquiv (3 / 2) (by norm_num)).hasSum_iff]
  have h0 : hurwitzZetaTerm (1 / 2) s (positiveShiftEquiv _ (by norm_num) 0) = (2 : ℂ) ^ s := by
    apply div_eq_iff.mpr
    change 1 = (2 : ℂ) ^ s * (((0 : ℕ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s
    rw [Nat.cast_zero, zero_add, ← show ((2 : ℝ) : ℂ) = 2 by norm_num,
      ← mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  simp only [Finset.sum_range_one, Function.comp_apply, h0] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, hurwitzZetaTerm, positiveShiftEquiv, Equiv.subtypeUnivEquiv,
    Equiv.coe_fn_symm_mk, Nat.cast_add, Nat.cast_one]
  congr 2
  push_cast
  ring

end HurwitzZeta
