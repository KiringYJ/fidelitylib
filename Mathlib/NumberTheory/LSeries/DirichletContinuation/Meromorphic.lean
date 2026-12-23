/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.NumberTheory.LSeries.ZMod.Meromorphic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Meromorphic continuation of Dirichlet L-functions

A Dirichlet character gives a periodic coefficient function, hence a section on the whole
complex plane. Its regular domain is the plane for nonprincipal characters and the complement
of one for the principal character. The change-of-level formula holds for sections, including
the germs at one. Scalar evaluation uses the common regular domain.
-/

@[expose] public noncomputable section

open TopologicalSpace MeromorphicSection Set Filter Topology

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- The whole-plane L-section of a character is the section of its periodic coefficients. -/
def meromorphicLFunction (χ : DirichletCharacter ℂ N) : MeromorphicSection (⊤ : Opens ℂ) :=
  ZMod.meromorphicLFunction χ

/-- Clearing the pole recovers the entire numerator, including its germ at one. -/
theorem meromorphicLFunction_mul_sub_one (χ : DirichletCharacter ℂ N) :
    meromorphicLFunction χ *
        ofAnalyticOn (fun z : ℂ ↦ z - 1) (fun _ _ ↦ analyticAt_id.sub analyticAt_const) =
      ofAnalyticOn χ.LFunction₁ (fun s _ ↦ χ.differentiable_LFunction₁.analyticAt s) :=
  ZMod.meromorphicLFunction_mul_sub_one χ

/-- A character's L-section has scalar values precisely on the regular domain. -/
theorem mem_regularLocus_meromorphicLFunction_iff (χ : DirichletCharacter ℂ N) (s : ℂ) :
    (⟨s, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈ χ.meromorphicLFunction.regularLocus ↔
      s ∈ χ.LFunctionDomain := by
  rw [χ.LFunctionDomain_eq]
  exact ZMod.mem_regularLocus_meromorphicLFunction_iff χ s

/-- The section and the checked L-function have the same open domain of evaluation. -/
theorem regularDomain_meromorphicLFunction (χ : DirichletCharacter ℂ N) :
    χ.meromorphicLFunction.regularDomain = χ.LFunctionOpen := by
  ext s
  exact (χ.meromorphicLFunction.mem_regularDomain_iff ⟨s, mem_univ _⟩).trans
    (χ.mem_regularLocus_meromorphicLFunction_iff s)

/-- Evaluation agrees with the checked L-function at every regular point. -/
@[simp] theorem eval_meromorphicLFunction (χ : DirichletCharacter ℂ N) (s : ℂ)
    (hs : s ∈ χ.LFunctionDomain) :
    χ.meromorphicLFunction.eval ⟨⟨s, mem_univ _⟩,
      (χ.mem_regularLocus_meromorphicLFunction_iff s).mpr hs⟩ = χ.LFunctionOn ⟨s, hs⟩ :=
  ZMod.eval_meromorphicLFunction χ s (χ.LFunctionDomain_eq.subset hs)

private theorem ofAnalyticDomain_congr {U : Opens ℂ} {f g : U → ℂ}
    {hf : ∀ x : U, AnalyticAt ℂ f x Subtype.val} {hg : ∀ x : U, AnalyticAt ℂ g x Subtype.val}
    (h : ∀ x, f x = g x) : ofAnalyticDomain f hf = ofAnalyticDomain g hg := by
  obtain rfl := funext h
  rfl

/-- Restriction to the regular domain recovers the analytic section of the L-function. -/
theorem restrict_meromorphicLFunction (χ : DirichletCharacter ℂ N) :
    restrict (le_top : χ.LFunctionOpen ≤ ⊤) χ.meromorphicLFunction =
      ofAnalyticDomain (U := χ.LFunctionOpen) χ.LFunctionOn
        (fun z ↦ χ.analyticOnNhd_LFunctionOn z trivial) := by
  have hr (x : χ.LFunctionOpen) :
      (⟨x.val, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈ χ.meromorphicLFunction.regularLocus :=
    (χ.mem_regularLocus_meromorphicLFunction_iff x.val).mpr x.property
  rw [χ.meromorphicLFunction.restrict_eq_ofAnalyticDomain_eval le_top hr]
  exact ofAnalyticDomain_congr fun x ↦ χ.eval_meromorphicLFunction x.val x.property

/-- A nonprincipal character gives the section of an entire function, even at imprimitive
levels. -/
theorem meromorphicLFunction_eq_regularPart (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    χ.meromorphicLFunction = ofAnalyticOn (ZMod.LFunctionRegularPart χ)
      (fun s _ ↦ (ZMod.differentiable_LFunctionRegularPart χ).analyticAt s) :=
  ZMod.meromorphicLFunction_eq_regularPart χ (χ.sum_eq_zero_of_ne_one hχ)

/-- The principal character has a simple pole at one, including at level one. -/
theorem order_meromorphicLFunction_one (N : ℕ) [NeZero N] :
    (germ (⟨1, mem_univ _⟩ : (⊤ : Opens ℂ))
      (meromorphicLFunction (1 : DirichletCharacter ℂ N))).order = ↑(-1 : ℤ) :=
  ZMod.order_meromorphicLFunction_one (1 : DirichletCharacter ℂ N)
    (fun h ↦ ((sum_eq_zero_iff_ne_one _).mp h) rfl)

/-- The residue of the principal L-section is the proportion of units modulo its level. -/
theorem meromorphicLFunctionTrivChar_residue_one (N : ℕ) [NeZero N] :
    Tendsto (fun s : {s : ℂ // s ≠ 1} ↦ (s.val - 1) *
      (meromorphicLFunction (1 : DirichletCharacter ℂ N)).eval
        ⟨⟨s.val, mem_univ _⟩, (mem_regularLocus_meromorphicLFunction_iff _ s.val).mpr
          (Or.inr s.property)⟩) (comap Subtype.val (𝓝 1)) (𝓝 ((N.totient : ℂ) / (N : ℂ))) := by
  rw [← sum_trivChar_eq_totient]
  exact ZMod.meromorphicLFunction_residue_one (1 : DirichletCharacter ℂ N)

/-- At level one the section is the whole Riemann zeta section, including its germ at one. -/
theorem meromorphicLFunction_modOne_eq (χ : DirichletCharacter ℂ 1) :
    χ.meromorphicLFunction = meromorphicRiemannZeta := by
  apply eq_of_restrict_of_preconnected (le_top : riemannZetaDomain ≤ ⊤) isPreconnected_univ
    ⟨0, zero_ne_one⟩
  have hr (x : riemannZetaDomain) :
      (⟨x.val, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈ χ.meromorphicLFunction.regularLocus :=
    (χ.mem_regularLocus_meromorphicLFunction_iff x.val).mpr (Or.inr x.property)
  rw [χ.meromorphicLFunction.restrict_eq_ofAnalyticDomain_eval le_top hr,
    restrict_meromorphicRiemannZeta]
  apply ofAnalyticDomain_congr
  intro x
  exact (χ.eval_meromorphicLFunction x.val (Or.inr x.property)).trans
    (LFunction_modOne_eq (χ := χ) x.property)

variable {M : ℕ} [NeZero M]

/-- Change of level multiplies the whole section by the finite Euler factor. In particular,
the germ identity remains valid at a pole of a principal character. -/
theorem meromorphicLFunction_changeLevel (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) :
    meromorphicLFunction (changeLevel hMN χ) = χ.meromorphicLFunction *
      ofAnalyticOn (fun s : ℂ ↦ ∏ p ∈ N.primeFactors, (1 - χ p * p ^ (-s)))
        (fun s _ ↦ (differentiable_changeLevel_factor N χ).analyticAt s) := by
  apply zetaDenominatorUnit.isUnit.mul_right_cancel
  let q := ofAnalyticOn (U := ⊤) (fun z : ℂ ↦ z - 1)
    (fun _ _ ↦ analyticAt_id.sub analyticAt_const)
  change _ * q = _ * q
  dsimp only [q]
  rw [meromorphicLFunction_mul_sub_one, mul_right_comm, meromorphicLFunction_mul_sub_one]
  apply Subtype.ext
  funext z
  change MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _
      ((differentiable_LFunction₁ (changeLevel hMN χ)).analyticAt z.val)) =
    MeromorphicGerm.ofAnalytic
        (AnalyticGerm.ofFun _ (χ.differentiable_LFunction₁.analyticAt z.val)) *
      MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _
        ((differentiable_changeLevel_factor N χ).analyticAt z.val))
  rw [← map_mul, ← AnalyticGerm.ofFun_mul]
  exact congrArg MeromorphicGerm.ofAnalytic
    (AnalyticGerm.ofFun_eq_iff.mpr (Filter.EventuallyEq.of_eq (LFunction₁_changeLevel hMN χ)))

/-- At a regular point the Euler factor multiplies the scalar evaluation of the L-section.
In the nonprincipal case this includes one. -/
theorem eval_meromorphicLFunction_changeLevel (hMN : M ∣ N) (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : s ∈ χ.LFunctionDomain) :
    (meromorphicLFunction (changeLevel hMN χ)).eval ⟨⟨s, mem_univ _⟩,
      (mem_regularLocus_meromorphicLFunction_iff _ s).mpr
        (Or.imp_left (fun hχ ↦ hχ ∘ (changeLevel_eq_one_iff hMN).mp) hs)⟩ =
      χ.LFunctionOn ⟨s, hs⟩ * ∏ p ∈ N.primeFactors, (1 - χ p * p ^ (-s)) := by
  let x : (⊤ : Opens ℂ) := ⟨s, mem_univ _⟩
  let q := AnalyticGerm.ofFun _ ((differentiable_changeLevel_factor N χ).analyticAt s)
  have h := congrArg (germ x) (meromorphicLFunction_changeLevel hMN χ)
  rw [map_mul] at h
  have hr := (χ.mem_regularLocus_meromorphicLFunction_iff s).mpr hs
  have he : (⟨germ x (meromorphicLFunction (changeLevel hMN χ)),
      (mem_regularLocus_meromorphicLFunction_iff _ s).mpr
        (Or.imp_left (fun hχ ↦ hχ ∘ (changeLevel_eq_one_iff hMN).mp) hs)⟩ :
          MeromorphicGerm.regularSubring s) =
      ⟨germ x χ.meromorphicLFunction, hr⟩ * MeromorphicGerm.analyticEquivRegular s q :=
    Subtype.ext h
  have ha := congrArg MeromorphicGerm.eval he
  rw [map_mul, MeromorphicGerm.eval_ofAnalytic] at ha
  exact ha.trans (congrArg (· * AnalyticGerm.eval q) (χ.eval_meromorphicLFunction s hs))

section

variable (χ : DirichletCharacter ℂ N) {f : riemannZetaSeriesDomain → ℂ}
  (hf : ∀ z : riemannZetaSeriesDomain, LSeriesHasSum (fun n : ℕ ↦ χ n) z.val (f z))

/-- The character section extends every source with the prescribed sums. -/
theorem isMeromorphicContinuation_LFunction :
    IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun z ↦ (isLSeriesContinuationFromOne_LFunctionOn χ).analyticOnNhd_source
        hf z trivial)) (meromorphicLFunction χ) :=
  ZMod.isMeromorphicContinuation_LFunction χ hf

/-- The prescribed sums determine every germ of the character section. -/
theorem eq_meromorphicLFunction {S : MeromorphicSection (⊤ : Opens ℂ)}
    (h : IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
      (ofAnalyticDomain f (fun z ↦ (isLSeriesContinuationFromOne_LFunctionOn χ).analyticOnNhd_source
        hf z trivial)) S) : S = meromorphicLFunction χ :=
  ZMod.eq_meromorphicLFunction χ hf h

/-- The character series has a unique meromorphic continuation to the whole plane. -/
theorem existsUnique_meromorphicLFunction :
    ∃! S : MeromorphicSection (⊤ : Opens ℂ),
      IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ ⊤)
        (ofAnalyticDomain f (fun z ↦
          (isLSeriesContinuationFromOne_LFunctionOn χ).analyticOnNhd_source hf z trivial)) S :=
  ZMod.existsUnique_meromorphicLFunction χ hf

end

end DirichletCharacter
