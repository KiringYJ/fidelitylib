/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.PolarCoord
import Mathlib.NumberTheory.ZetaValues

/-! Regression tests for integrals in number theory. -/

open MeasureTheory Set
open scoped Manifold

-- Periodization of the first Bernoulli polynomial has a jump at the seam.
-- Its Fourier coefficients still exist.
example (n : ℤ) :
    HasFourierCoeff ((↑) ∘ periodizedBernoulli 1 : UnitAddCircle → ℂ) n
      (fourierCoeff _ n (fourierCoeffExists_periodizedBernoulli 1 n)) :=
  hasFourierCoeff_fourierCoeff _

example (n : ℕ) (s : ℝ) :
    HasBochnerIntegral (ZetaAsymptotics.termIntegrand n s) (ZetaAsymptotics.term n s)
      (volume.comap Subtype.val) :=
  hasBochnerIntegral_integral (ZetaAsymptotics.term_welldef n s).bochnerIntegralExists

open UpperHalfPlane in
example {h y : ℝ} {f : ℍ → ℂ} (hh : 0 < h) (hy : 0 < y)
    (hp : Function.Periodic (f ∘ ofComplex) h) (hf : MDiff f)
    (hb : IsBoundedAtImInfty f) :
    HasIntervalIntegral (fun u ↦ f ⟨u + y * UpperHalfPlane.I, by simpa using hy⟩)
      ((h : ℂ) * (qExpansion h f hh.ne').coeff 0) volume 0 h := by
  simpa only [pow_zero, div_one₀, one_mul] using!
    hasIntervalIntegral_qExpansion hh hp hf hb 0 hy

open NumberField NumberField.mixedEmbedding

variable {K E : Type*} [Field K] [NumberField K] [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
example (f : mixedSpace K → E) (v : E) (h : HasBochnerIntegral f v volume) :
    HasBochnerIntegral
      (fun x ↦ (∏ w : {w : InfinitePlace K // w.IsComplex}, x.1 w.1) •
        f ((polarSpaceCoord K).symm x)) v (volume.restrict (polarSpaceCoord K).target) :=
  (hasBochnerIntegral_comp_polarSpaceCoord_symm_iff K f).mpr h

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
example (f : mixedSpace K → E) (hi : Integrable f volume) : True := by
  have := integral_comp_polarSpaceCoord_symm K f
  trivial
