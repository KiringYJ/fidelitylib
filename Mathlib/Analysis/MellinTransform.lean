/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral

/-! # The Mellin transform

We define the Mellin transform of a locally integrable function on `Ioi 0`, and show it is
differentiable in a suitable vertical strip.
The source is the positive half-line with the comap of Lebesgue measure along its inclusion.
`mellin f s` requires a target-valued integral at the given exponent. The inverse transform
uses the same requirement on its weighted vertical line. Analytic statements work with a
function representing the transform in a neighborhood of the point of interest.
along its inclusion, so inverse kernels are evaluated only at positive arguments.

## Main statements

- `mellin` : the Mellin transform of a function `f` on the positive half-line, with
  kernel `t ^ (s - 1)` for a complex exponent `s`.
- `HasMellin`: the Mellin transform exists with a specified value in the given target.
  `MellinConvergent` records integrability of the weighted function, which supplies such a
  value in every complete target.
- `mellin_differentiableAt_of_isBigO_rpow` : if `f` is `O(x ^ (-a))` at infinity, and
  `O(x ^ (-b))` at 0, then `mellin f` is holomorphic on the domain `b < re s < a`.

-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics TopologicalSpace

open Real

open Complex hiding exp log

open scoped Topology

noncomputable section

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private theorem exists_positive_restriction (f : Ioi (0 : ℝ) → E) :
    ∃ F : ℝ → E, ∀ t : Ioi (0 : ℝ), F t.val = f t :=
  ⟨Function.extend Subtype.val f 0, Subtype.val_injective.extend_apply f 0⟩

/-- Norm integrability and a.e. strong measurability of the Mellin integrand at `s`. -/
def MellinConvergent (f : Ioi (0 : ℝ) → E) (s : ℂ) : Prop :=
  Integrable (fun t : Ioi (0 : ℝ) => (t.val : ℂ) ^ (s - 1) • f t)
    (volume.comap Subtype.val)

/-- Convergence for the restriction of an ambient function is convergence of its integral on
the positive half-line. -/
theorem mellinConvergent_iff_integrableOn {f : ℝ → E} {s : ℂ} :
    MellinConvergent (fun t : Ioi (0 : ℝ) ↦ f t.val) s ↔
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) (Ioi 0) :=
  (integrableOn_iff_comap_subtypeVal (μ := volume) (s := Ioi (0 : ℝ))
    (f := fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) measurableSet_Ioi).symm

theorem MellinConvergent.const_smul {f : Ioi (0 : ℝ) → E} {s : ℂ}
    (hf : MellinConvergent f s) {𝕜 : Type*}
    [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] [SMulCommClass ℂ 𝕜 E] (c : 𝕜) :
    MellinConvergent (fun t => c • f t) s := by
  simpa only [MellinConvergent, smul_comm] using! hf.smul c

theorem MellinConvergent.cpow_smul {f : Ioi (0 : ℝ) → E} {s a : ℂ} :
    MellinConvergent (fun t => (t.val : ℂ) ^ a • f t) s ↔ MellinConvergent f (s + a) := by
  apply integrable_congr
  filter_upwards [] with t
  simp_rw [← sub_add_eq_add_sub, cpow_add _ _ (ofReal_ne_zero.2 t.property.ne'), mul_smul]

theorem MellinConvergent.div_const {f : Ioi (0 : ℝ) → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) (a : ℂ) {ha : IsUnit a} :
    MellinConvergent (fun t => f t / a) s := by
  simpa only [MellinConvergent, smul_eq_mul, div_eq_mul_inv₀, mul_assoc] using!
    hf.mul_const (Checked.inv a ha)

theorem MellinConvergent.comp_mul_left {f : Ioi (0 : ℝ) → E} {s : ℂ} {a : ℝ} (ha : 0 < a) :
    MellinConvergent (fun t : Ioi (0 : ℝ) ↦ f ⟨a * t.val, mul_pos ha t.2⟩) s ↔
      MellinConvergent f s := by
  obtain ⟨F, hF⟩ := exists_positive_restriction f
  rw [← funext hF]
  change MellinConvergent (fun t : Ioi (0 : ℝ) ↦ F (a * t.val)) s ↔ _
  have := integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (t : ℂ) ^ (s - 1) • F t) 0 ha
  rw [mul_zero] at this
  have h1 : EqOn (fun t : ℝ => (↑(a * t) : ℂ) ^ (s - 1) • F (a * t))
      ((a : ℂ) ^ (s - 1) • fun t : ℝ => (t : ℂ) ^ (s - 1) • F (a * t)) (Ioi 0) := fun t ht ↦ by
    simp only [ofReal_mul, mul_cpow_ofReal_nonneg ha.le (le_of_lt ht), mul_smul, Pi.smul_apply]
  have h2 : (a : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or, ofReal_eq_zero]
    exact Or.inl ha.ne'
  rw [mellinConvergent_iff_integrableOn (f := fun t : ℝ ↦ F (a * t)),
    mellinConvergent_iff_integrableOn (f := F),
    ← this, integrableOn_congr_fun h1 measurableSet_Ioi,
    IntegrableOn, IntegrableOn, integrable_smul_iff h2]

theorem MellinConvergent.comp_rpow {f : Ioi (0 : ℝ) → E} {s : ℂ} {a : ℝ} (ha : a ≠ 0) :
    MellinConvergent (fun t : Ioi (0 : ℝ) ↦ f ⟨t.val ^ a, rpow_pos_of_pos t.2 _⟩) s ↔
      MellinConvergent f (Checked.div s (a : ℂ) (ofReal_ne_zero.mpr ha).isUnit) := by
  obtain ⟨F, hF⟩ := exists_positive_restriction f
  rw [← funext hF]
  change MellinConvergent (fun t : Ioi (0 : ℝ) ↦ F (t.val ^ a)) s ↔ _
  rw [mellinConvergent_iff_integrableOn (f := fun t : ℝ ↦ F (t ^ a)),
    mellinConvergent_iff_integrableOn (f := F)]
  refine Iff.trans ?_ (integrableOn_Ioi_comp_rpow_iff' _ ha)
  refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi
  rw [← Complex.coe_smul (t ^ (a - 1)), ← mul_smul, ← cpow_mul_ofReal_nonneg (le_of_lt ht),
    ofReal_cpow (le_of_lt ht), ← cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt ht)), ofReal_sub,
    ofReal_one, mul_sub, mul_div_cancel₀, mul_one, add_comm, ←
    add_sub_assoc, sub_add_cancel]

/-- A function `f` is `VerticalIntegrable` at `σ` if `y ↦ f(σ + yi)` is integrable. -/
def Complex.VerticalIntegrable (f : ℂ → E) (σ : ℝ) (μ : Measure ℝ := by volume_tac) : Prop :=
  Integrable (fun (y : ℝ) ↦ f (σ + y * I)) μ

/-- The weighted function is Bochner integrable with the specified value in `E`. Agreement in
the completion still detects the value when `E` is incomplete. -/
def HasMellin (f : Ioi (0 : ℝ) → E) (s : ℂ) (m : E) : Prop :=
  HasBochnerIntegral (fun t : Ioi (0 : ℝ) ↦ (t.val : ℂ) ^ (s - 1) • f t) m
    (volume.comap Subtype.val)

variable {f g : Ioi (0 : ℝ) → E} {s : ℂ} {v w : E}

theorem HasMellin.mellinConvergent (h : HasMellin f s v) : MellinConvergent f s :=
  HasBochnerIntegral.integrable h

theorem HasMellin.unique (h : HasMellin f s v) (h' : HasMellin f s w) : v = w :=
  HasBochnerIntegral.unique h h'

theorem HasMellin.congr (h : HasMellin f s v)
    (hfg : f =ᵐ[volume.comap Subtype.val] g) : HasMellin g s v :=
  HasBochnerIntegral.congr h (hfg.mono fun t ht ↦ congrArg ((t.val : ℂ) ^ (s - 1) • ·) ht)

/-- The exact pointwise domain of the Mellin transform in `E`. -/
def MellinExists (f : Ioi (0 : ℝ) → E) (s : ℂ) : Prop :=
  ∃ v, HasMellin f s v

theorem HasMellin.mellinExists (h : HasMellin f s v) : MellinExists f s :=
  ⟨v, h⟩

theorem MellinExists.mellinConvergent (h : MellinExists f s) : MellinConvergent f s :=
  h.choose_spec.mellinConvergent

theorem MellinConvergent.mellinExists [CompleteSpace E] (h : MellinConvergent f s) :
    MellinExists f s :=
  ⟨_, Integrable.hasBochnerIntegral h⟩

/-- Discharge an existing Mellin witness or use norm integrability in a complete space. -/
syntax (name := mellinExists) "mellin_exists" : tactic

macro_rules
  | `(tactic| mellin_exists) => `(tactic| first
    | assumption
    | exact HasMellin.mellinExists (by assumption)
    | exact MellinConvergent.mellinExists (by assumption)
    | fail "the Mellin transform needs a target-valued integral at this exponent")

/-- The Mellin transform on the positive half-line at a point of its target-valued domain. -/
def mellin (f : Ioi (0 : ℝ) → E) (s : ℂ) (h : MellinExists f s := by mellin_exists) : E :=
  h.choose

theorem MellinExists.hasMellin (h : MellinExists f s) : HasMellin f s (mellin f s h) :=
  h.choose_spec

theorem HasMellin.mellin_eq (h : HasMellin f s v) : mellin f s h.mellinExists = v :=
  h.mellinExists.hasMellin.unique h

theorem mellin_eq_iff (h : MellinExists f s) :
    mellin f s h = v ↔ HasMellin f s v :=
  ⟨fun h' ↦ h' ▸ h.hasMellin, fun hv ↦ h.hasMellin.unique hv⟩

theorem hasMellin_iff [CompleteSpace E] :
    HasMellin f s v ↔ MellinConvergent f s ∧
      (∫ t : Ioi (0 : ℝ), (t.val : ℂ) ^ (s - 1) • f t ∂(volume.comap Subtype.val)) = v := by
  constructor
  · intro h
    refine ⟨h.mellinConvergent, ?_⟩
    rw [MeasureTheory.integral_eq _ h.mellinConvergent]
    exact HasBochnerIntegral.unique (Integrable.hasBochnerIntegral h.mellinConvergent) h
  · rintro ⟨hf, rfl⟩
    rw [MeasureTheory.integral_eq _ hf]
    exact Integrable.hasBochnerIntegral hf

/-- For a kernel given by restriction, test the integral on the positive ray. -/
theorem hasMellin_iff_integrableOn [CompleteSpace E] {F : ℝ → E} :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ F t.val) s v ↔
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • F t) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • F t) = v := by
  rw [hasMellin_iff, mellinConvergent_iff_integrableOn,
    integral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • F t)]

theorem mellin_eq_integral [CompleteSpace E] (F : ℝ → E) (s : ℂ)
    (h : MellinExists (fun t : Ioi (0 : ℝ) ↦ F t.val) s := by mellin_exists) :
    mellin (fun t : Ioi (0 : ℝ) ↦ F t.val) s h =
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • F t :=
  (hasMellin_iff_integrableOn.mp h.hasMellin).2.symm

/-- At a norm-integrable exponent the completion detects the target value. -/
theorem MellinConvergent.hasMellin_iff_completion (hf : MellinConvergent f s) :
    HasMellin f s v ↔ HasMellin (fun t ↦ (f t : UniformSpace.Completion E)) s
      (v : UniformSpace.Completion E) := by
  let e : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  let k := fun t : Ioi (0 : ℝ) ↦ (t.val : ℂ) ^ (s - 1) • f t
  have hi : Integrable k (volume.comap Subtype.val) := hf
  rw [hasMellin_iff (E := UniformSpace.Completion E)]
  simp_rw [MellinConvergent, ← UniformSpace.Completion.coe_smul]
  change _ ↔ Integrable (e ∘ k) (volume.comap Subtype.val) ∧
    (∫ t, (e ∘ k) t ∂(volume.comap Subtype.val)) = _
  have he : Integrable (e ∘ k) (volume.comap Subtype.val) := e.integrable_comp hi
  rw [and_iff_right he, MeasureTheory.integral_eq (e ∘ k) he]
  rw [show L1.integral (he.toL1 (e ∘ k)) = L1.completedIntegral (hi.toL1 k) by
    rw [L1.completedIntegral_apply]
    rfl]
  exact ⟨fun h ↦ HasBochnerIntegral.completedIntegral_eq h, fun h ↦ ⟨hi, h⟩⟩

theorem HasMellin.add (hf : HasMellin f s v) (hg : HasMellin g s w) :
    HasMellin (fun t ↦ f t + g t) s (v + w) := by
  unfold HasMellin at *
  simpa only [smul_add, Pi.add_def] using hf.add hg

theorem HasMellin.sub (hf : HasMellin f s v) (hg : HasMellin g s w) :
    HasMellin (fun t ↦ f t - g t) s (v - w) := by
  unfold HasMellin at *
  simpa only [smul_sub, Pi.sub_def] using hf.sub hg

theorem HasMellin.const_smul (hf : HasMellin f s v)
    {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E] [SMulCommClass ℂ R E] (c : R) :
    HasMellin (fun t ↦ c • f t) s (c • v) := by
  unfold HasMellin at *
  simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply,
    smul_comm] using hf.continuousLinearMap (c • ContinuousLinearMap.id ℝ E)

/-- Scalar-valued kernels give genuine integrals along any line in the target space. -/
theorem HasMellin.smul_const {u : Ioi (0 : ℝ) → ℂ} {z : ℂ} (h : HasMellin u s z) (v : E) :
    HasMellin (fun t ↦ u t • v) s (z • v) := by
  unfold HasMellin at *
  have hm := h.continuousLinearMap ((ContinuousLinearMap.id ℂ ℂ).smulRight v |>.restrictScalars ℝ)
  change HasBochnerIntegral
    (fun t : Ioi (0 : ℝ) ↦ ((t.val : ℂ) ^ (s - 1) * u t) • v) (z • v)
    (volume.comap Subtype.val) at hm
  simpa only [mul_smul] using hm

theorem hasMellin_cpow_smul {a : ℂ} :
    HasMellin (fun t ↦ (t.val : ℂ) ^ a • f t) s v ↔ HasMellin f (s + a) v := by
  unfold HasMellin
  have he : (fun t : Ioi (0 : ℝ) ↦ (t.val : ℂ) ^ (s - 1) • ((t.val : ℂ) ^ a • f t)) =
      (fun t : Ioi (0 : ℝ) ↦ (t.val : ℂ) ^ (s + a - 1) • f t) := by
    funext t
    rw [← sub_add_eq_add_sub, cpow_add _ _ (ofReal_ne_zero.2 t.property.ne'), mul_smul]
  rw [he]

theorem HasMellin.neg (h : HasMellin f s v) : HasMellin (fun t ↦ -f t) s (-v) := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℂ)

theorem HasMellin.div_const {F : Ioi (0 : ℝ) → ℂ} {z : ℂ} (h : HasMellin F s z)
    (a : ℂ) {ha : IsUnit a} :
    HasMellin (fun t ↦ F t / a) s (z / a) := by
  simpa only [smul_eq_mul, div_eq_inv_mul₀] using h.const_smul (Checked.inv a ha)

private theorem hasMellin_comp_rpow_complete [CompleteSpace E] {a : ℝ} (ha : a ≠ 0)
    (h : HasMellin f (Checked.div s (a : ℂ) (ofReal_ne_zero.mpr ha).isUnit) v) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ f ⟨t.val ^ a, rpow_pos_of_pos t.2 _⟩) s
      (Checked.inv |a| (abs_ne_zero.mpr ha).isUnit • v) := by
  obtain ⟨F, hF⟩ := exists_positive_restriction f
  rw [← funext hF] at h ⊢
  refine hasMellin_iff.mpr ⟨(MellinConvergent.comp_rpow (s := s) ha).mpr h.mellinConvergent, ?_⟩
  rw [integral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • F (t ^ a)), ← (hasMellin_iff_integrableOn.mp h).2]
  conv_rhs => rw [← integral_comp_rpow_Ioi _ ha, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [← mul_smul, ← mul_assoc, inv_mul_cancel₀, one_mul, ← smul_assoc,
    real_smul]
  rw [ofReal_cpow (le_of_lt ht), ← cpow_mul_ofReal_nonneg (le_of_lt ht), ←
    cpow_add _ _ (ofReal_ne_zero.mpr <| ne_of_gt ht), ofReal_sub, ofReal_one, mul_sub,
    mul_div_cancel₀, add_comm, ← add_sub_assoc, mul_one, sub_add_cancel]

theorem HasMellin.comp_rpow {a : ℝ} (ha : a ≠ 0)
    (h : HasMellin f (Checked.div s (a : ℂ) (ofReal_ne_zero.mpr ha).isUnit) v) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ f ⟨t.val ^ a, rpow_pos_of_pos t.2 _⟩) s
      (Checked.inv |a| (abs_ne_zero.mpr ha).isUnit • v) := by
  have hc := (MellinConvergent.comp_rpow (s := s) ha).mpr h.mellinConvergent
  apply hc.hasMellin_iff_completion.mpr
  have h' := h.mellinConvergent.hasMellin_iff_completion.mp h
  rw [UniformSpace.Completion.coe_smul]
  exact hasMellin_comp_rpow_complete (s := s) ha h'

private theorem hasMellin_comp_mul_left_complete [CompleteSpace E] {a : ℝ} (ha : 0 < a)
    (h : HasMellin f s v) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ f ⟨a * t.val, mul_pos ha t.2⟩) s
      ((a : ℂ) ^ (-s) • v) := by
  obtain ⟨F, hF⟩ := exists_positive_restriction f
  rw [← funext hF] at h ⊢
  refine hasMellin_iff.mpr ⟨(MellinConvergent.comp_mul_left ha).mpr h.mellinConvergent, ?_⟩
  rw [integral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • F (a * t)), ← (hasMellin_iff_integrableOn.mp h).2]
  have hpow : (a : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or, ofReal_eq_zero]
    exact Or.inl ha.ne'
  have : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • F (a * t))
      (fun t : ℝ => (a : ℂ) ^ (1 - s) • (fun u : ℝ => (u : ℂ) ^ (s - 1) • F u) (a * t))
        (Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [ofReal_mul, mul_cpow_ofReal_nonneg ha.le (le_of_lt ht), ← mul_smul,
      (by ring : 1 - s = -(s - 1)), cpow_neg _ _ (hxy := hpow.isUnit), inv_mul_cancel_left₀]
  rw [setIntegral_congr_fun measurableSet_Ioi this, integral_smul,
    integral_comp_mul_left_Ioi (fun u ↦ (u : ℂ) ^ (s - 1) • F u) _ ha,
    mul_zero, ← Complex.coe_smul, ← mul_smul, sub_eq_add_neg,
    cpow_add _ _ (ofReal_ne_zero.mpr ha.ne'), cpow_one, ofReal_inv,
    mul_assoc, mul_comm, inv_mul_cancel_right₀]

theorem HasMellin.comp_mul_left {a : ℝ} (ha : 0 < a) (h : HasMellin f s v) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ f ⟨a * t.val, mul_pos ha t.2⟩) s
      ((a : ℂ) ^ (-s) • v) := by
  have hc := (MellinConvergent.comp_mul_left ha).mpr h.mellinConvergent
  apply hc.hasMellin_iff_completion.mpr
  have h' := h.mellinConvergent.hasMellin_iff_completion.mp h
  rw [UniformSpace.Completion.coe_smul]
  exact hasMellin_comp_mul_left_complete ha h'

theorem HasMellin.comp_mul_right {a : ℝ} (ha : 0 < a) (h : HasMellin f s v) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ f ⟨t.val * a, mul_pos t.2 ha⟩) s
      ((a : ℂ) ^ (-s) • v) := by
  have hfun : (fun t : Ioi (0 : ℝ) ↦ f ⟨t.val * a, mul_pos t.2 ha⟩) =
      fun t : Ioi (0 : ℝ) ↦ f ⟨a * t.val, mul_pos ha t.2⟩ :=
    funext fun t ↦ congrArg f (Subtype.ext (mul_comm t.val a))
  rw [hfun]
  exact h.comp_mul_left ha

theorem HasMellin.comp_inv (h : HasMellin f (-s) v) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦
      f ⟨Checked.inv t.val t.2.ne'.isUnit, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp t.2))⟩) s v := by
  have hfun : (fun t : Ioi (0 : ℝ) ↦ f ⟨t.val ^ (-1 : ℝ), rpow_pos_of_pos t.2 _⟩) =
      fun t : Ioi (0 : ℝ) ↦
        f ⟨Checked.inv t.val t.2.ne'.isUnit, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp t.2))⟩ :=
    funext fun t ↦ congrArg f (Subtype.ext (rpow_neg_one t.val (hx := t.2.ne'.isUnit)))
  rw [← hfun]
  have hh : HasMellin f (Checked.div s ((-1 : ℝ) : ℂ)
      (ofReal_ne_zero.mpr (by norm_num : (-1 : ℝ) ≠ 0)).isUnit) v := by
    simpa only [ofReal_neg, ofReal_one, div_neg₀, div_one₀] using h
  simpa only [abs_neg, abs_one, inv_one₀, one_smul] using
    HasMellin.comp_rpow (s := s) (a := -1) (by norm_num) hh

/-- The inverse Mellin transform has value `v` when the integral along its vertical line
is `2π • v`. The normalizing coefficient is positive. -/
def HasMellinInv (σ : ℝ) (F : ℂ → E) (x : Ioi (0 : ℝ)) (v : E) : Prop :=
  HasBochnerIntegral (fun y : ℝ ↦ (x.val : ℂ) ^ (-(σ + y * I)) • F (σ + y * I))
    ((2 * π) • v) volume

/-- The inverse integral uses the specified vertical line and the given positive argument. -/
def MellinInvExists (σ : ℝ) (F : ℂ → E) (x : Ioi (0 : ℝ)) : Prop :=
  BochnerIntegralExists (fun y : ℝ ↦
    (x.val : ℂ) ^ (-(σ + y * I)) • F (σ + y * I)) volume

theorem HasMellinInv.mellinInvExists {σ : ℝ} {F : ℂ → E} {x : Ioi (0 : ℝ)}
    (h : HasMellinInv σ F x v) : MellinInvExists σ F x :=
  ⟨_, h⟩

private lemma integrable_cpow_smul_vertical {G : ℝ → E} (hG : Integrable G)
    (x : Ioi (0 : ℝ)) {w : ℝ → ℂ} (hw : Continuous w) {σ : ℝ} (hre : ∀ y, (w y).re = σ) :
    Integrable (fun y ↦ (x.val : ℂ) ^ w y • G y) := by
  have hx : (x.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr x.property.ne'
  refine (Integrable.const_mul hG.norm (x.val ^ σ)).mono'
    (AEStronglyMeasurable.smul ?_ hG.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  · exact (show Continuous (fun y ↦ (x.val : ℂ) ^ w y) by
      simp_rw [cpow_def_of_ne_zero hx]
      fun_prop).aestronglyMeasurable
  · simp [norm_smul, norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp x.property), hre]

theorem Complex.VerticalIntegrable.mellinInvExists [CompleteSpace E] {σ : ℝ} {F : ℂ → E}
    (hF : VerticalIntegrable F σ) (x : Ioi (0 : ℝ)) : MellinInvExists σ F x :=
  (integrable_cpow_smul_vertical hF x (w := fun y ↦ -(σ + y * I))
    (by fun_prop) (σ := -σ) (by simp)).bochnerIntegralExists

/-- The inverse weight has a bounded inverse along the line. Hence existence of the
target-valued inverse transform implies integrability on that line. -/
theorem MellinInvExists.verticalIntegrable {σ : ℝ} {F : ℂ → E} {x : Ioi (0 : ℝ)}
    (h : MellinInvExists σ F x) : VerticalIntegrable F σ := by
  have hi := integrable_cpow_smul_vertical h.choose_spec.integrable x
    (w := fun y ↦ σ + y * I) (by fun_prop) (σ := σ) (by simp)
  refine hi.congr (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← mul_smul, ← cpow_add _ _ (ofReal_ne_zero.mpr x.property.ne'), add_neg_cancel,
    cpow_zero, one_smul]

/-- Use the pointwise inverse integral witness, or vertical integrability in a complete target. -/
syntax (name := mellinInvExists) "mellin_inv_exists" : tactic

macro_rules
  | `(tactic| mellin_inv_exists) => `(tactic| first
    | assumption
    | exact HasMellinInv.mellinInvExists (by assumption)
    | exact Complex.VerticalIntegrable.mellinInvExists (by assumption) _
    | fail "the inverse Mellin transform needs a target-valued integral on this vertical line")

/-- The inverse Mellin transform on its target-valued domain. -/
def mellinInv (σ : ℝ) (F : ℂ → E) (x : Ioi (0 : ℝ))
    (h : MellinInvExists σ F x := by mellin_inv_exists) : E :=
  (1 / (2 * π)) • h.choose

theorem mellinInv_eq_iff {σ : ℝ} {F : ℂ → E} {x : Ioi (0 : ℝ)}
    (h : MellinInvExists σ F x) : mellinInv σ F x h = v ↔ HasMellinInv σ F x v := by
  rw [mellinInv, one_div₀, inv_smul_eq_iff₀ (ha := Real.two_pi_pos.ne'.isUnit), HasMellinInv]
  exact ⟨fun hv ↦ hv ▸ h.choose_spec, fun hv ↦ h.choose_spec.unique hv⟩

theorem HasMellinInv.mellinInv_eq {σ : ℝ} {F : ℂ → E} {x : Ioi (0 : ℝ)}
    (h : HasMellinInv σ F x v) : mellinInv σ F x h.mellinInvExists = v :=
  (mellinInv_eq_iff _).mpr h

theorem mellinInv_eq_integral [CompleteSpace E] (σ : ℝ) (F : ℂ → E) (x : Ioi (0 : ℝ))
    (h : MellinInvExists σ F x := by mellin_inv_exists) :
    mellinInv σ F x h =
      (1 / (2 * π)) • ∫ y : ℝ, (x.val : ℂ) ^ (-(σ + y * I)) • F (σ + y * I) := by
  rw [mellinInv, MeasureTheory.integral_eq _ h.choose_spec.integrable]
  exact congrArg ((1 / (2 * π)) • ·)
    (h.choose_spec.unique h.choose_spec.integrable.hasBochnerIntegral)

end Defs

variable {E : Type*} [NormedAddCommGroup E]

section MellinConvergent

/-! ## Convergence of Mellin transform integrals -/

/-- Auxiliary lemma to reduce convergence statements from vector-valued functions to real
scalar-valued functions. -/
theorem mellin_convergent_iff_norm [NormedSpace ℂ E] {f : ℝ → E} {T : Set ℝ} (hT : T ⊆ Ioi 0)
    (hT' : MeasurableSet T) (hfc : AEStronglyMeasurable f <| volume.restrict <| Ioi 0) {s : ℂ} :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) T ↔
      IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * ‖f t‖) T := by
  have : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (volume.restrict T) := by
    refine ((continuousOn_of_forall_continuousAt ?_).aestronglyMeasurable hT').smul
      (hfc.mono_set hT)
    exact fun t ht => continuousAt_ofReal_cpow_const _ _ (Or.inr <| ne_of_gt (hT ht))
  rw [IntegrableOn, ← integrable_norm_iff this, ← IntegrableOn]
  refine integrableOn_congr_fun (fun t ht => ?_) hT'
  simp_rw [norm_smul, norm_cpow_eq_rpow_re_of_pos (hT ht), sub_re, one_re]

/-- If `f` is a locally integrable real-valued function which is `O(x ^ (-a))` at `∞`, then for any
`s < a`, its Mellin transform converges on some neighbourhood of `+∞`. -/
theorem mellin_convergent_top_of_isBigO {f : ℝ → ℝ}
    (hfc : AEStronglyMeasurable f <| volume.restrict (Ioi 0)) {a s : ℝ}
    (hf : f =O[atTop] (· ^ (-a))) (hs : s < a) :
    ∃ c : ℝ, 0 < c ∧ IntegrableOn (fun t : ℝ => t ^ (s - 1) * f t) (Ioi c) := by
  obtain ⟨d, hd'⟩ := hf.isBigOWith
  simp_rw [IsBigOWith, eventually_atTop] at hd'
  obtain ⟨e, he⟩ := hd'
  have he' : 0 < max e 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max e 1, he', ?_, ?_⟩
  · refine AEStronglyMeasurable.mul ?_ (hfc.mono_set (Ioi_subset_Ioi he'.le))
    refine (continuousOn_of_forall_continuousAt fun t ht => ?_).aestronglyMeasurable
      measurableSet_Ioi
    exact continuousAt_rpow_const _ _ (Or.inl <| (he'.trans ht).ne')
  · have : ∀ᵐ t : ℝ ∂volume.restrict (Ioi <| max e 1),
        ‖t ^ (s - 1) * f t‖ ≤ t ^ (s - 1 + -a) * d := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have ht' : 0 < t := he'.trans ht
      rw [norm_mul, rpow_add ht', ← norm_of_nonneg (rpow_nonneg ht'.le (-a)), mul_assoc,
        mul_comm _ d, norm_of_nonneg (rpow_nonneg ht'.le _)]
      gcongr
      exact he t ((le_max_left e 1).trans_lt ht).le
    refine (HasFiniteIntegral.mul_const ?_ _).mono' this
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) he').hasFiniteIntegral

/-- If `f` is a locally integrable real-valued function which is `O(x ^ (-b))` at `0`, then for any
`b < s`, its Mellin transform converges on some right neighbourhood of `0`. -/
theorem mellin_convergent_zero_of_isBigO {b : ℝ} {f : ℝ → ℝ}
    (hfc : AEStronglyMeasurable f <| volume.restrict (Ioi 0))
    (hf : f =O[𝓝[>] 0] (· ^ (-b))) {s : ℝ} (hs : b < s) :
    ∃ c : ℝ, 0 < c ∧ IntegrableOn (fun t : ℝ => t ^ (s - 1) * f t) (Ioc 0 c) := by
  obtain ⟨d, _, hd'⟩ := hf.exists_pos
  simp_rw [IsBigOWith, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff, gt_iff_lt] at hd'
  obtain ⟨ε, hε, hε'⟩ := hd'
  refine ⟨ε, hε, Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo ⟨?_, ?_⟩⟩
  · refine AEStronglyMeasurable.mul ?_ (hfc.mono_set Ioo_subset_Ioi_self)
    refine (continuousOn_of_forall_continuousAt fun t ht => ?_).aestronglyMeasurable
      measurableSet_Ioo
    exact continuousAt_rpow_const _ _ (Or.inl ht.1.ne')
  · apply HasFiniteIntegral.mono' (g := fun t => d * t ^ (s - b - 1))
    · refine (Integrable.hasFiniteIntegral ?_).const_mul _
      rw [← IntegrableOn, ← integrableOn_Ioc_iff_integrableOn_Ioo, ←
        intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
      rw [mul_comm, norm_mul]
      specialize hε' _ ht.1
      · rw [dist_eq_norm, sub_zero, norm_of_nonneg ht.1.le]
        exact ht.2
      · calc _ ≤ d * ‖t ^ (-b)‖ * ‖t ^ (s - 1)‖ := by gcongr
          _ = d * t ^ (s - b - 1) := ?_
        simp_rw [norm_of_nonneg (rpow_nonneg ht.1.le _), mul_assoc]
        rw [← rpow_add ht.1]
        congr 2
        abel

/-- If `f` is a locally integrable real-valued function on `Ioi 0` which is `O(x ^ (-a))` at `∞`
and `O(x ^ (-b))` at `0`, then its Mellin transform integral converges for `b < s < a`. -/
theorem mellin_convergent_of_isBigO_scalar {a b : ℝ} {f : ℝ → ℝ} {s : ℝ}
    (hfc : LocallyIntegrableOn f <| Ioi 0) (hf_top : f =O[atTop] (· ^ (-a)))
    (hs_top : s < a) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b))) (hs_bot : b < s) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * f t) (Ioi 0) := by
  obtain ⟨c1, hc1, hc1'⟩ := mellin_convergent_top_of_isBigO hfc.aestronglyMeasurable hf_top hs_top
  obtain ⟨c2, hc2, hc2'⟩ :=
    mellin_convergent_zero_of_isBigO hfc.aestronglyMeasurable hf_bot hs_bot
  have : Ioi 0 = Ioc 0 c2 ∪ Ioc c2 c1 ∪ Ioi c1 := by
    rw [union_assoc, Ioc_union_Ioi (le_max_right _ _),
      Ioc_union_Ioi ((min_le_left _ _).trans (le_max_right _ _)), min_eq_left (lt_min hc2 hc1).le]
  rw [this, integrableOn_union, integrableOn_union]
  refine ⟨⟨hc2', Iff.mp integrableOn_Icc_iff_integrableOn_Ioc ?_⟩, hc1'⟩
  refine
    (hfc.continuousOn_mul ?_ isOpen_Ioi.isLocallyClosed).integrableOn_compact_subset
      (fun t ht => (hc2.trans_le ht.1 : 0 < t)) isCompact_Icc
  exact continuousOn_of_forall_continuousAt
    fun t ht ↦ continuousAt_rpow_const _ _ <| Or.inl <| ne_of_gt ht

theorem mellinConvergent_of_isBigO_rpow [NormedSpace ℂ E] {a b : ℝ} {f : ℝ → E} {s : ℂ}
    (hfc : LocallyIntegrableOn f <| Ioi 0) (hf_top : f =O[atTop] (· ^ (-a)))
    (hs_top : s.re < a) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b))) (hs_bot : b < s.re) :
    MellinConvergent (fun t : Ioi (0 : ℝ) ↦ f t.val) s := by
  rw [mellinConvergent_iff_integrableOn,
    mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfc.aestronglyMeasurable]
  exact mellin_convergent_of_isBigO_scalar hfc.norm hf_top.norm_left hs_top hf_bot.norm_left hs_bot

end MellinConvergent

section MellinDiff

/-- If `f` is `O(x ^ (-a))` as `x → +∞`, then `log • f` is `O(x ^ (-b))` for every `b < a`. -/
theorem isBigO_rpow_top_log_smul [NormedSpace ℝ E] {a b : ℝ} {f : ℝ → E} (hab : b < a)
    (hf : f =O[atTop] (· ^ (-a))) :
    (fun t : ℝ => log t • f t) =O[atTop] (· ^ (-b)) := by
  refine
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hab)).isBigO.smul hf).congr'
      (Eventually.of_forall fun t => by rfl)
      ((eventually_gt_atTop 0).mp (Eventually.of_forall fun t ht => ?_))
  simp only
  rw [smul_eq_mul, ← rpow_add ht, ← sub_eq_add_neg, sub_eq_add_neg a, add_sub_cancel_left]

/-- If `f` is `O(x ^ (-a))` as `x → 0`, then `log • f` is `O(x ^ (-b))` for every `a < b`. -/
theorem isBigO_rpow_zero_log_smul [NormedSpace ℝ E] {a b : ℝ} {f : ℝ → E} (hab : a < b)
    (hf : f =O[𝓝[>] 0] (· ^ (-a))) :
    (fun t : ℝ => log t • f t) =O[𝓝[>] 0] (· ^ (-b)) := by
  have : log =o[𝓝[>] 0] fun t : ℝ => t ^ (a - b) :=
    isLittleO_log_rpow_nhdsGT_zero (sub_neg.mpr hab)
  refine (this.isBigO.smul hf).congr' (Eventually.of_forall fun t => by rfl)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => ?_))
  simp_rw [smul_eq_mul, ← rpow_add ht]
  congr 1
  abel

/-- Suppose `f` is locally integrable on `(0, ∞)`, is `O(x ^ (-a))` as `x → ∞`, and is
`O(x ^ (-b))` as `x → 0`. Then its Mellin transform is differentiable on the domain `b < re s < a`,
with derivative equal to the Mellin transform of `log • f`. -/
theorem mellin_hasDerivAt_of_isBigO_rpow [NormedSpace ℂ E] [CompleteSpace E] {a b : ℝ}
    {f : ℝ → E} {s : ℂ} (hfc : LocallyIntegrableOn f (Ioi 0)) (hf_top : f =O[atTop] (· ^ (-a)))
    (hs_top : s.re < a) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b))) (hs_bot : b < s.re)
    {M : ℂ → E} (hM : ∀ᶠ z in 𝓝 s, HasMellin (fun t : Ioi (0 : ℝ) ↦ f t.val) z (M z)) :
    ∃ v, HasMellin (fun t : Ioi (0 : ℝ) ↦ log t.val • f t.val) s v ∧ HasDerivAt M v s := by
  set F : ℂ → ℝ → E := fun (z : ℂ) (t : ℝ) => (t : ℂ) ^ (z - 1) • f t
  set F' : ℂ → ℝ → E := fun (z : ℂ) (t : ℝ) => ((t : ℂ) ^ (z - 1) * log t) • f t
  -- A convenient radius of ball within which we can uniformly bound the derivative.
  obtain ⟨v, hv0, hv1, hv2⟩ : ∃ v : ℝ, 0 < v ∧ v < s.re - b ∧ v < a - s.re := by
    obtain ⟨w, hw1, hw2⟩ := exists_between (sub_pos.mpr hs_top)
    obtain ⟨w', hw1', hw2'⟩ := exists_between (sub_pos.mpr hs_bot)
    exact
      ⟨min w w', lt_min hw1 hw1', (min_le_right _ _).trans_lt hw2', (min_le_left _ _).trans_lt hw2⟩
  let bound : ℝ → ℝ := fun t : ℝ => (t ^ (s.re + v - 1) + t ^ (s.re - v - 1)) * |log t| * ‖f t‖
  have h1 : ∀ᶠ z : ℂ in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict <| Ioi 0) := by
    refine Eventually.of_forall fun z => AEStronglyMeasurable.smul ?_ hfc.aestronglyMeasurable
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_of_forall_continuousAt fun t ht => ?_
    exact continuousAt_ofReal_cpow_const _ _ (Or.inr <| ne_of_gt ht)
  have h2 : IntegrableOn (F s) (Ioi (0 : ℝ)) := by
    exact mellinConvergent_iff_integrableOn.mp
      (mellinConvergent_of_isBigO_rpow hfc hf_top hs_top hf_bot hs_bot)
  have h3 : AEStronglyMeasurable (F' s) (volume.restrict <| Ioi 0) := by
    apply LocallyIntegrableOn.aestronglyMeasurable
    refine hfc.continuousOn_smul isOpen_Ioi.isLocallyClosed
      ((continuousOn_of_forall_continuousAt fun t ht => ?_).mul ?_)
    · exact continuousAt_ofReal_cpow_const _ _ (Or.inr <| ne_of_gt ht)
    · refine continuous_ofReal.comp_continuousOn ?_
      exact continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)
  have h4 : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ∀ z : ℂ, z ∈ Metric.ball s v → ‖F' z t‖ ≤ bound t := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz => ?_
    simp_rw [F', bound, norm_smul, norm_mul, norm_real, mul_assoc, norm_eq_abs]
    gcongr
    rw [norm_cpow_eq_rpow_re_of_pos ht]
    rcases le_or_gt 1 t with h | h
    · refine le_add_of_le_of_nonneg (rpow_le_rpow_of_exponent_le h ?_)
        (by positivity)
      rw [sub_re, one_re, sub_le_sub_iff_right]
      rw [mem_ball_iff_norm] at hz
      have hz' := (re_le_norm _).trans hz.le
      rwa [sub_re, sub_le_iff_le_add'] at hz'
    · refine
        le_add_of_nonneg_of_le (rpow_pos_of_pos ht _).le (rpow_le_rpow_of_exponent_ge ht h.le ?_)
      rw [sub_re, one_re, sub_le_iff_le_add, sub_add_cancel]
      rw [mem_ball_iff_norm'] at hz
      have hz' := (re_le_norm _).trans hz.le
      rwa [sub_re, sub_le_iff_le_add, ← sub_le_iff_le_add'] at hz'
  have h5 : IntegrableOn bound (Ioi 0) := by
    simp_rw [bound, add_mul, mul_assoc]
    suffices ∀ {j : ℝ}, b < j → j < a →
        IntegrableOn (fun t : ℝ => t ^ (j - 1) * (|log t| * ‖f t‖)) (Ioi 0) volume by
      refine Integrable.add (this ?_ ?_) (this ?_ ?_)
      all_goals linarith
    · intro j hj hj'
      obtain ⟨w, hw1, hw2⟩ := exists_between hj
      obtain ⟨w', hw1', hw2'⟩ := exists_between hj'
      refine mellin_convergent_of_isBigO_scalar ?_ ?_ hw1' ?_ hw2
      · simp_rw [mul_comm]
        refine hfc.norm.mul_continuousOn ?_ isOpen_Ioi.isLocallyClosed
        refine Continuous.comp_continuousOn _root_.continuous_abs (continuousOn_log.mono ?_)
        exact subset_compl_singleton_iff.mpr self_notMem_Ioi
      · refine (isBigO_rpow_top_log_smul hw2' hf_top).norm_left.congr_left fun t ↦ ?_
        simp only [norm_smul, Real.norm_eq_abs]
      · refine (isBigO_rpow_zero_log_smul hw1 hf_bot).norm_left.congr_left fun t ↦ ?_
        simp only [norm_smul, Real.norm_eq_abs]
  have h6 : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ∀ y : ℂ, y ∈ Metric.ball s v → HasDerivAt (fun z : ℂ => F z t) (F' y t) y := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ => ?_
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    have u1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (z - 1)) (t ^ (y - 1) * log t) y := by
      convert! ((hasDerivAt_id' y).sub_const 1).const_cpow (Or.inl ht') using 1
      rw [ofReal_log (le_of_lt ht)]
      ring
    exact u1.smul_const (f t)
  have main :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ hv0) h1 h2 h3 h4 h5 h6
  refine ⟨_, ?_, main.2.congr_of_eventuallyEq ?_⟩
  · rw [hasMellin_iff_integrableOn (F := fun t : ℝ ↦ log t • f t)]
    constructor
    · simpa only [F', mul_smul] using! main.1
    · simp only [F', mul_smul, Complex.coe_smul]
  · filter_upwards [hM] with z hz
    exact (hasMellin_iff_integrableOn.mp hz).2.symm

/-- Suppose `f` is locally integrable on `(0, ∞)`, is `O(x ^ (-a))` as `x → ∞`, and is
`O(x ^ (-b))` as `x → 0`. Then its Mellin transform is differentiable on the domain `b < re s < a`.
-/
theorem mellin_differentiableAt_of_isBigO_rpow [NormedSpace ℂ E] [CompleteSpace E] {a b : ℝ}
    {f : ℝ → E} {s : ℂ} (hfc : LocallyIntegrableOn f <| Ioi 0)
    (hf_top : f =O[atTop] (· ^ (-a))) (hs_top : s.re < a)
    (hf_bot : f =O[𝓝[>] 0] (· ^ (-b))) (hs_bot : b < s.re)
    {M : ℂ → E} (hM : ∀ᶠ z in 𝓝 s, HasMellin (fun t : Ioi (0 : ℝ) ↦ f t.val) z (M z)) :
    DifferentiableAt ℂ M s := by
  obtain ⟨_, _, hd⟩ := mellin_hasDerivAt_of_isBigO_rpow hfc hf_top hs_top hf_bot hs_bot hM
  exact hd.differentiableAt

end MellinDiff

section ExpDecay

/-- If `f` is locally integrable, decays exponentially at infinity, and is `O(x ^ (-b))` at 0, then
its Mellin transform converges for `b < s.re`. -/
theorem mellinConvergent_of_isBigO_rpow_exp [NormedSpace ℂ E] {a b : ℝ} (ha : 0 < a) {f : ℝ → E}
    {s : ℂ} (hfc : LocallyIntegrableOn f <| Ioi 0) (hf_top : f =O[atTop] fun t => exp (-a * t))
    (hf_bot : f =O[𝓝[>] 0] (· ^ (-b))) (hs_bot : b < s.re) :
    MellinConvergent (fun t : Ioi (0 : ℝ) ↦ f t.val) s :=
  mellinConvergent_of_isBigO_rpow hfc (hf_top.trans (isLittleO_exp_neg_mul_rpow_atTop ha _).isBigO)
    (lt_add_one _) hf_bot hs_bot

/-- If `f` is locally integrable, decays exponentially at infinity, and is `O(x ^ (-b))` at 0, then
its Mellin transform is holomorphic on `b < s.re`. -/
theorem mellin_differentiableAt_of_isBigO_rpow_exp [NormedSpace ℂ E] [CompleteSpace E] {a b : ℝ}
    (ha : 0 < a) {f : ℝ → E} {s : ℂ} (hfc : LocallyIntegrableOn f <| Ioi 0)
    (hf_top : f =O[atTop] fun t => exp (-a * t)) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b)))
    (hs_bot : b < s.re)
    {M : ℂ → E} (hM : ∀ᶠ z in 𝓝 s, HasMellin (fun t : Ioi (0 : ℝ) ↦ f t.val) z (M z)) :
    DifferentiableAt ℂ M s :=
  mellin_differentiableAt_of_isBigO_rpow hfc
    (hf_top.trans (isLittleO_exp_neg_mul_rpow_atTop ha _).isBigO) (lt_add_one _) hf_bot hs_bot hM

end ExpDecay

section MellinIoc

/-!
## Mellin transforms of functions on `Ioc 0 1`
-/

/-- The Mellin transform of the indicator function of `Ioc 0 1`. -/
theorem hasMellin_one_Ioc {s : ℂ} (hs : 0 < re s) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦
      indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t.val) s
      (Checked.div 1 s (ne_zero_of_re_pos hs).isUnit) := by
  have aux1 : -1 < (s - 1).re := by
    simpa only [sub_re, one_re, sub_eq_add_neg] using! lt_add_of_pos_left _ hs
  have aux2 : s ≠ 0 := by contrapose! hs; rw [hs, zero_re]
  have aux3 : MeasurableSet (Ioc (0 : ℝ) 1) := measurableSet_Ioc
  simp_rw [hasMellin_iff_integrableOn,
    ← indicator_smul, IntegrableOn,
    integrable_indicator_iff aux3, smul_eq_mul, integral_indicator aux3, mul_one, IntegrableOn,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ⟨intervalIntegral.intervalIntegrable_cpow' aux1, ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl aux1)]
  simp only [sub_add_cancel, ofReal_zero, ofReal_one, one_cpow, zero_cpow aux2, sub_zero]

/-- The Mellin transform of a power function restricted to `Ioc 0 1`. -/
theorem hasMellin_cpow_Ioc (a : ℂ) {s : ℂ} (hs : 0 < re s + re a) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦
      indicator (Ioc 0 1) (fun u => ↑u ^ a : ℝ → ℂ) t.val) s
      (Checked.div 1 (s + a) (ne_zero_of_re_pos (by rwa [add_re])).isUnit) := by
  have hfun :
      (fun t : Ioi (0 : ℝ) ↦ indicator (Ioc 0 1) (fun u : ℝ ↦ (u : ℂ) ^ a) t.val) =
        (fun t : Ioi (0 : ℝ) ↦ (t.val : ℂ) ^ a •
          indicator (Ioc 0 1) (fun _ : ℝ ↦ (1 : ℂ)) t.val) := by
    funext t
    by_cases ht : t.val ∈ Ioc (0 : ℝ) 1 <;> simp [ht, smul_eq_mul]
  rw [hfun, hasMellin_cpow_smul]
  exact hasMellin_one_Ioc (by rwa [add_re] : 0 < (s + a).re)

end MellinIoc
