/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.FiniteEvent

/-!
# Evaluating a Bochner integral

The result lies in the original space. The existence proof records both integrability and
membership of the completed integral in the image of that space.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {v : E}

theorem hasBochnerIntegral_zero_measure (f : α → E) :
    HasBochnerIntegral f 0 (0 : Measure α) :=
  HasBochnerIntegral.zero.congr (by simp [Filter.EventuallyEq])

theorem hasBochnerIntegral_const [IsFiniteMeasure μ] (x : E) :
    HasBochnerIntegral (fun _ : α ↦ x) (μ.real Set.univ • x) μ := by
  have h := (SimpleFunc.const α x).hasBochnerIntegral (μ := μ) (integrable_const x)
  rw [SimpleFunc.integral_const] at h
  exact h

theorem bochnerIntegralExists_const_iff (x : E) :
    BochnerIntegralExists (fun _ : α ↦ x) μ ↔ x = 0 ∨ IsFiniteMeasure μ := by
  by_cases hx : x = 0
  · subst x
    exact iff_of_true HasBochnerIntegral.zero.bochnerIntegralExists (.inl rfl)
  rw [or_iff_right hx]
  exact ⟨fun h ↦ (integrable_const_iff_isFiniteMeasure hx).mp h.integrable,
    fun _ ↦ (hasBochnerIntegral_const x).bochnerIntegralExists⟩

theorem BochnerIntegralExists.sum {ι : Type*} {s : Finset ι} {u : ι → α → E}
    (h : ∀ i ∈ s, BochnerIntegralExists (u i) μ) :
    BochnerIntegralExists (∑ i ∈ s, u i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact HasBochnerIntegral.zero.bochnerIntegralExists
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Solve common Bochner integral obligations without guessing a measure or a value. -/
syntax (name := bochnerIntegralExistsTac) "bochner_integral_exists" : tactic

macro_rules
  | `(tactic| bochner_integral_exists) => `(tactic| first
    | assumption
    | exact MeasureTheory.HasBochnerIntegral.bochnerIntegralExists (by assumption)
    | exact MeasureTheory.HasBochnerIntegral.zero.bochnerIntegralExists
    | exact (MeasureTheory.hasBochnerIntegral_zero_measure _).bochnerIntegralExists
    | exact (MeasureTheory.hasBochnerIntegral_const _).bochnerIntegralExists
    | exact MeasureTheory.Integrable.bochnerIntegralExists (by assumption)
    | exact MeasureTheory.SimpleFunc.bochnerIntegralExists _ (by assumption)
    | exact MeasureTheory.Integrable.bochnerIntegralExists (by fun_prop (disch := assumption))
    | fail "expected a proof of BochnerIntegralExists for this function and measure")

variable (μ) in
/-- The unique vector whose image in the completion is the integral of the given function.
Use `HasBochnerIntegral` to specify a value independently of this projection. -/
noncomputable def integral (f : α → E)
    (h : BochnerIntegralExists f μ := by bochner_integral_exists) : E :=
  h.choose

@[inherit_doc MeasureTheory.integral]
notation3 (prettyPrint := false) "∫ "(...)", "r:60:(scoped f => f)" ∂"μ:70 =>
  integral μ r

@[inherit_doc MeasureTheory.integral]
notation3 (prettyPrint := false) "∫ "(...)", "r:60:(scoped f => integral volume f) => r

@[inherit_doc MeasureTheory.integral]
notation3 (prettyPrint := false) "∫ "(...)" in "s", "r:60:(scoped f => f)" ∂"μ:70 =>
  integral (Measure.restrict μ s) r

@[inherit_doc MeasureTheory.integral]
notation3 (prettyPrint := false) "∫ "(...)" in "s", "
  r:60:(scoped f => integral (Measure.restrict volume s) f) => r

/-- Reconstruct the integral binder while keeping the measure of integration visible. -/
@[app_unexpander MeasureTheory.integral]
meta def integralUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $μ (fun $x:ident ↦ $body) $_) => `(∫ $x:ident, $body ∂$μ)
  | `($_ $μ (fun ($x:ident : $α) ↦ $body) $_) => `(∫ $x:ident : $α, $body ∂$μ)
  | _ => throw ()

theorem hasBochnerIntegral_integral (h : BochnerIntegralExists f μ) :
    HasBochnerIntegral f (integral μ f h) μ :=
  h.choose_spec

theorem integral_eq_integralOnDomain (h : BochnerIntegralExists f μ) :
    integral μ f h =
      L1.integralOnDomain ⟨h.integrable.toL1 f, h.integrable.bochnerIntegralExists_iff.mp h⟩ := by
  apply (hasBochnerIntegral_integral h).unique
  refine ⟨h.integrable, ?_⟩
  rw [L1.coe_integralOnDomain]

theorem integral_eq_iff_hasBochnerIntegral (h : BochnerIntegralExists f μ) :
    integral μ f h = v ↔ HasBochnerIntegral f v μ :=
  ⟨fun e ↦ e ▸ hasBochnerIntegral_integral h, fun h' ↦ (hasBochnerIntegral_integral h).unique h'⟩

theorem HasBochnerIntegral.integral_eq (h : HasBochnerIntegral f v μ) : integral μ f = v :=
  (integral_eq_iff_hasBochnerIntegral _).mpr h

theorem integral_eq [CompleteSpace E] (f : α → E) (hf : Integrable f μ) :
    integral μ f = L1.integral (hf.toL1 f) :=
  hf.hasBochnerIntegral.integral_eq

theorem integral_congr_ae {g : α → E} (h : f =ᵐ[μ] g)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ f hf = integral μ g (hf.congr h) :=
  ((hasBochnerIntegral_integral hf).congr h).integral_eq.symm

theorem integral_add {g : α → E} (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g μ) :
    integral μ (f + g) (hf.add hg) = integral μ f + integral μ g :=
  ((hasBochnerIntegral_integral hf).add (hasBochnerIntegral_integral hg)).integral_eq

theorem integral_neg (hf : BochnerIntegralExists f μ) :
    integral μ (-f) hf.neg = -integral μ f :=
  (hasBochnerIntegral_integral hf).neg.integral_eq

theorem integral_sub {g : α → E} (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g μ) :
    integral μ (f - g) (hf.sub hg) = integral μ f - integral μ g :=
  ((hasBochnerIntegral_integral hf).sub (hasBochnerIntegral_integral hg)).integral_eq

@[simp]
theorem integral_zero (α E : Type*) [SigmaAlgebra α] (μ : Measure α) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (∫ _ : α, (0 : E) ∂μ) = 0 :=
  HasBochnerIntegral.zero.integral_eq

@[simp]
theorem integral_zero_measure (f : α → E) : (∫ x, f x ∂(0 : Measure α)) = 0 :=
  (hasBochnerIntegral_zero_measure f).integral_eq

@[simp]
theorem integral_const [IsFiniteMeasure μ] (x : E) : (∫ _ : α, x ∂μ) = μ.real Set.univ • x :=
  (hasBochnerIntegral_const x).integral_eq

theorem integral_eq_zero_of_ae (hf : f =ᵐ[μ] 0) :
    integral μ f (HasBochnerIntegral.zero.congr hf.symm).bochnerIntegralExists = 0 :=
  (HasBochnerIntegral.zero.congr hf.symm).integral_eq

theorem frequently_ae_ne_zero_of_integral_ne_zero {hf : BochnerIntegralExists f μ}
    (h : integral μ f hf ≠ 0) : ∃ᶠ a in ae μ, f a ≠ 0 :=
  fun h' ↦ h (integral_eq_zero_of_ae (h'.mono fun _ ↦ not_not.mp))

theorem exists_ne_zero_of_integral_ne_zero {hf : BochnerIntegralExists f μ}
    (h : integral μ f hf ≠ 0) : ∃ a, f a ≠ 0 :=
  (frequently_ae_ne_zero_of_integral_ne_zero h).exists

theorem L1.integral_eq_integral [CompleteSpace E] (u : α →₁[μ] E) :
    L1.integral u = MeasureTheory.integral μ u (integrable_coeFn u).bochnerIntegralExists := by
  rw [MeasureTheory.integral_eq _ (integrable_coeFn u), Integrable.toL1_coeFn]

theorem SimpleFunc.integral_eq_integral (s : SimpleFunc α E) (hs : Integrable s μ) :
    s.integral μ hs = ∫ x, s x ∂μ :=
  (s.hasBochnerIntegral hs).integral_eq.symm

theorem integral_eq_const [IsProbabilityMeasure μ] (hf : f =ᵐ[μ] fun _ ↦ v) :
    integral μ f ((hasBochnerIntegral_const v).congr hf.symm).bochnerIntegralExists = v := by
  simpa using ((hasBochnerIntegral_const v).congr hf.symm).integral_eq

theorem integral_finsetSum {ι : Type*} (s : Finset ι) {u : ι → α → E}
    (hu : ∀ i ∈ s, BochnerIntegralExists (u i) μ) :
    integral μ (∑ i ∈ s, u i) (BochnerIntegralExists.sum hu) =
      ∑ i ∈ s.attach, integral μ (u i.val) (hu i.val i.property) := by
  have h : HasBochnerIntegral (∑ i ∈ s.attach, u i.val)
      (∑ i ∈ s.attach, integral μ (u i.val) (hu i.val i.property)) μ :=
    HasBochnerIntegral.sum (u := fun i : s ↦ u i.val)
      (fun i _ ↦ hasBochnerIntegral_integral (hu i.val i.property))
  rw [Finset.sum_attach] at h
  exact h.integral_eq

theorem integral_continuousLinearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hf : BochnerIntegralExists f μ) :
    integral μ (T ∘ f) (hf.continuousLinearMap T) = T (integral μ f) :=
  ((hasBochnerIntegral_integral hf).continuousLinearMap T).integral_eq

theorem HasBochnerIntegral.smul_of_comm {R : Type*} [NormedRing R] [Module R E]
    [IsBoundedSMul R E] [SMulCommClass ℝ R E] (h : HasBochnerIntegral f v μ) (c : R) :
    HasBochnerIntegral (fun x ↦ c • f x) (c • v) μ :=
  h.continuousLinearMap (c • ContinuousLinearMap.id ℝ E)

theorem integral_smul {R : Type*} [NormedRing R] [Module R E]
    [IsBoundedSMul R E] [SMulCommClass ℝ R E] (c : R) (f : α → E)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ c • f x) (hf.choose_spec.smul_of_comm c).bochnerIntegralExists =
      c • integral μ f :=
  ((hasBochnerIntegral_integral hf).smul_of_comm c).integral_eq

theorem norm_integral_le_lintegral_norm (f : α → E)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    ‖∫ x, f x ∂μ‖ ≤ ENNReal.toReal (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ) := by
  simpa only [Integrable.norm_toL1_eq_lintegral_norm] using
    (hasBochnerIntegral_integral hf).norm_le

theorem enorm_integral_le_lintegral_enorm (f : α → E)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    ‖∫ x, f x ∂μ‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [← hf.integrable.enorm_toL1]
  exact enorm_le_iff_norm_le.mpr (hasBochnerIntegral_integral hf).norm_le

theorem edist_integral_le_lintegral_edist {g : α → E}
    (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g μ) :
    edist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ∫⁻ x, edist (f x) (g x) ∂μ := by
  rw [edist_eq_enorm_sub, ← integral_sub hf hg]
  simpa only [edist_eq_enorm_sub, Pi.sub_apply] using!
    enorm_integral_le_lintegral_enorm _ (hf.sub hg)

theorem dist_integral_le_lintegral_edist {g : α → E}
    (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g μ) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ (∫⁻ x, edist (f x) (g x) ∂μ).toReal := by
  rw [← Integrable.edist_toL1_toL1 f g hf.integrable hg.integrable, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm, dist_eq_norm, ← integral_sub hf hg]
  exact (hasBochnerIntegral_integral (hf.sub hg)).norm_le

end MeasureTheory
