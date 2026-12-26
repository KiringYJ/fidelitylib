/-
Copyright (c) 2022 Cuma Kökmen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cuma Kökmen, Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Fubini

/-!
# Integral over a torus in `ℂⁿ`

In this file we define the integral of a function `f : ℂⁿ → E` over a torus
`{z : ℂⁿ | ∀ i, z i ∈ Metric.sphere (c i) (R i)}`. In order to do this, we define
`torusMap (c : ℂⁿ) (R θ : ℝⁿ)` to be the point in `ℂⁿ` given by $z_k=c_k+R_ke^{θ_ki}$,
where $i$ is the imaginary unit, then define `torusIntegral f c R` as the integral over
the cube $[0, (fun _ ↦ 2π)] = \{θ\|∀ k, 0 ≤ θ_k ≤ 2π\}$ of the Jacobian of the
`torusMap` multiplied by `f (torusMap c R θ)`.

We also define a predicate saying that `f ∘ torusMap c R` is integrable on the cube
`[0, (fun _ ↦ 2π)]`. The value depends only on the weighted pullback. If any radius is zero,
its Jacobian vanishes identically and the integral is zero even for a nonmeasurable pullback.

## Main definitions

* `torusMap c R`: the generalized multidimensional exponential map from `ℝⁿ` to `ℂⁿ` that sends
  $θ=(θ_0,…,θ_{n-1})$ to $z=(z_0,…,z_{n-1})$, where $z_k= c_k + R_ke^{θ_k i}$;

* `TorusIntegrable f c R`: a function `f : ℂⁿ → E` is integrable over the generalized torus
  with center `c : ℂⁿ` and radius `R : ℝⁿ` if `f ∘ torusMap c R` is integrable on the
  closed cube `Icc (0 : ℝⁿ) (fun _ ↦ 2 * π)`;

* `torusIntegral f c R`: the integral of a function `f : ℂⁿ → E` over a torus with
  center `c ∈ ℂⁿ` and radius `R ∈ ℝⁿ` defined as
  $\iiint_{[0, 2 * π]} (∏_{k = 1}^{n} i R_k e^{θ_k * i}) • f (c + Re^{θ_k i})\,dθ_0…dθ_{k-1}$.

## Main statements

* `torusIntegral_dim0`, `torusIntegral_dim1`, `torusIntegral_succ`: formulas for `torusIntegral`
  in cases of dimension `0`, `1`, and `n + 1`.

## Notation

- `ℝ⁰`, `ℝ¹`, `ℝⁿ`, `ℝⁿ⁺¹`: local notation for `Fin 0 → ℝ`, `Fin 1 → ℝ`, `Fin n → ℝ`, and
  `Fin (n + 1) → ℝ`, respectively;
- `ℂ⁰`, `ℂ¹`, `ℂⁿ`, `ℂⁿ⁺¹`: local notation for `Fin 0 → ℂ`, `Fin 1 → ℂ`, `Fin n → ℂ`, and
  `Fin (n + 1) → ℂ`, respectively;
- `∯ z in T(c, R), f z`: notation for `torusIntegral f c R`;
- `∮ z in C(c, R), f z`: notation for `circleIntegral f c R`, defined elsewhere;
- `∏ k, f k`: notation for `Finset.prod`, defined elsewhere;
- `π`: notation for `Real.pi`, defined elsewhere.

## Tags

integral, torus
-/

@[expose] public section


variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E]

noncomputable section

open Complex Set MeasureTheory Function Filter TopologicalSpace
open Mathlib.Tactic (superscriptTerm)

open scoped Real

local syntax:arg term:max noWs superscriptTerm : term
local macro_rules | `($t:term$n:superscript) => `(Fin $n → $t)

/-!
### `torusMap`, a parametrization of a torus
-/

/-- The n-dimensional exponential map $θ_i ↦ c + R e^{θ_i*I}, θ ∈ ℝⁿ$ representing
a torus in `ℂⁿ` with center `c ∈ ℂⁿ` and generalized radius `R ∈ ℝⁿ`, so we can adjust
it to every n axis. -/
def torusMap (c : ℂⁿ) (R : ℝⁿ) : ℝⁿ → ℂⁿ := fun θ i => c i + R i * exp (θ i * I)

theorem torusMap_sub_center (c : ℂⁿ) (R : ℝⁿ) (θ : ℝⁿ) : torusMap c R θ - c = torusMap 0 R θ := by
  ext1 i; simp [torusMap]

theorem torusMap_eq_center_iff {c : ℂⁿ} {R : ℝⁿ} {θ : ℝⁿ} : torusMap c R θ = c ↔ R = 0 := by
  simp [funext_iff, torusMap, exp_ne_zero]

@[simp]
theorem torusMap_zero_radius (c : ℂⁿ) : torusMap c 0 = const ℝⁿ c :=
  funext fun _ ↦ torusMap_eq_center_iff.2 rfl

/-!
### Integrability of a function on a generalized torus
-/

/-- A function `f : ℂⁿ → E` is integrable on the generalized torus if the function
`f ∘ torusMap c R θ` is integrable on `Icc (0 : ℝⁿ) (fun _ ↦ 2 * π)`. -/
def TorusIntegrable (f : ℂⁿ → E) (c : ℂⁿ) (R : ℝⁿ) : Prop :=
  IntegrableOn (fun θ : ℝⁿ => f (torusMap c R θ)) (Icc (0 : ℝⁿ) fun _ => 2 * π) volume

namespace TorusIntegrable

variable {f g : ℂⁿ → E} {c : ℂⁿ} {R : ℝⁿ}

/-- Constant functions are torus integrable -/
theorem torusIntegrable_const (a : E) (c : ℂⁿ) (R : ℝⁿ) : TorusIntegrable (fun _ => a) c R := by
  simp [TorusIntegrable, measure_Icc_lt_top]

/-- If `f` is torus integrable then `-f` is torus integrable. -/
protected nonrec theorem neg (hf : TorusIntegrable f c R) : TorusIntegrable (-f) c R := hf.neg

/-- If `f` and `g` are two torus integrable functions, then so is `f + g`. -/
protected nonrec theorem add (hf : TorusIntegrable f c R) (hg : TorusIntegrable g c R) :
    TorusIntegrable (f + g) c R :=
  hf.add hg

/-- If `f` and `g` are two torus integrable functions, then so is `f - g`. -/
protected nonrec theorem sub (hf : TorusIntegrable f c R) (hg : TorusIntegrable g c R) :
    TorusIntegrable (f - g) c R :=
  hf.sub hg

theorem torusIntegrable_zero_radius {f : ℂⁿ → E} {c : ℂⁿ} : TorusIntegrable f c 0 := by
  rw [TorusIntegrable, torusMap_zero_radius]
  apply torusIntegrable_const (f c) c 0

/-- The function given in the definition of `torusIntegral` is integrable. -/
theorem function_integrable [NormedSpace ℂ E] (hf : TorusIntegrable f c R) :
    IntegrableOn (fun θ : ℝⁿ => (∏ i, R i * exp (θ i * I) * I : ℂ) • f (torusMap c R θ))
      (Icc (0 : ℝⁿ) fun _ => 2 * π) volume := by
  refine (hf.norm.const_mul (∏ i, |R i|)).mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_).smul hf.1; fun_prop
  simp [norm_smul]

end TorusIntegrable

variable [NormedSpace ℂ E] {f g : ℂⁿ → E} {c : ℂⁿ} {R : ℝⁿ}

/-- The oriented torus integral has value `v` in the original target space. -/
def HasTorusIntegral (f : ℂⁿ → E) (v : E) (c : ℂⁿ) (R : ℝⁿ) : Prop :=
  HasBochnerIntegral (fun θ : ℝⁿ ↦
    (∏ i, R i * exp (θ i * I) * I : ℂ) • f (torusMap c R θ)) v
    (volume.restrict (Icc (0 : ℝⁿ) fun _ ↦ 2 * π))

/-- Existence of the weighted torus integral in the original target. -/
def TorusIntegralExists (f : ℂⁿ → E) (c : ℂⁿ) (R : ℝⁿ) : Prop :=
  ∃ v, HasTorusIntegral f v c R

variable {u v : E}

theorem HasTorusIntegral.unique (hf : HasTorusIntegral f u c R) (hf' : HasTorusIntegral f v c R) :
    u = v := HasBochnerIntegral.unique hf hf'

theorem HasTorusIntegral.torusIntegralExists (hf : HasTorusIntegral f v c R) :
    TorusIntegralExists f c R := ⟨v, hf⟩

theorem TorusIntegrable.torusIntegralExists [CompleteSpace E] (hf : TorusIntegrable f c R) :
    TorusIntegralExists f c R := hf.function_integrable.bochnerIntegralExists

theorem HasTorusIntegral.of_radius_eq_zero {i : Fin n} (h : R i = 0) :
    HasTorusIntegral f 0 c R := by
  unfold HasTorusIntegral
  refine HasBochnerIntegral.zero.congr (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]), zero_smul]
  rfl

theorem HasTorusIntegral.dim0 (f : ℂ⁰ → E) (c : ℂ⁰) (R : ℝ⁰) :
    HasTorusIntegral f (f c) c R := by
  simp only [HasTorusIntegral, Fin.prod_univ_zero, one_smul,
    Subsingleton.elim (fun _ : Fin 0 ↦ 2 * π) 0, Icc_self, Measure.restrict_singleton, volume_pi,
    Measure.pi_of_empty (fun _ : Fin 0 ↦ volume) 0, Measure.dirac_apply_of_mem (mem_singleton _),
    one_smul]
  simpa only [Subsingleton.elim (torusMap c R 0) c] using
    HasBochnerIntegral.dirac (fun x ↦ f (torusMap c R x)) 0

theorem HasTorusIntegral.neg (hf : HasTorusIntegral f u c R) : HasTorusIntegral (-f) (-u) c R :=
  (HasBochnerIntegral.neg hf).congr (.of_forall fun _ ↦ by simp)

theorem HasTorusIntegral.add (hf : HasTorusIntegral f u c R) (hg : HasTorusIntegral g v c R) :
    HasTorusIntegral (f + g) (u + v) c R :=
  (HasBochnerIntegral.add hf hg).congr (.of_forall fun _ ↦ by simp [smul_add])

theorem HasTorusIntegral.sub (hf : HasTorusIntegral f u c R) (hg : HasTorusIntegral g v c R) :
    HasTorusIntegral (f - g) (u - v) c R :=
  (HasBochnerIntegral.sub hf hg).congr (.of_forall fun _ ↦ by simp [smul_sub])

theorem HasTorusIntegral.smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E]
    (hf : HasTorusIntegral f u c R) (a : 𝕜) : HasTorusIntegral (a • f) (a • u) c R :=
  (HasBochnerIntegral.smul_of_comm hf a).congr (.of_forall fun _ ↦ smul_comm a _ _)

theorem HasTorusIntegral.zero_radius (hn : n ≠ 0) : HasTorusIntegral f 0 c 0 :=
  of_radius_eq_zero (i := ⟨0, Nat.pos_of_ne_zero hn⟩) rfl

theorem torusIntegralExists_zero_radius (f : ℂⁿ → E) (c : ℂⁿ) : TorusIntegralExists f c 0 := by
  cases n with
  | zero => exact (HasTorusIntegral.dim0 f c 0).torusIntegralExists
  | succ n => exact (HasTorusIntegral.zero_radius (Nat.succ_ne_zero n)).torusIntegralExists

/-- Recognize the exact weighted domain, including dimension zero and collapsed tori. -/
syntax (name := torusIntegralExistsTac) "torus_integral_exists" : tactic

macro_rules
  | `(tactic| torus_integral_exists) => `(tactic| first
    | assumption
    | exact HasTorusIntegral.torusIntegralExists (by assumption)
    | exact (HasTorusIntegral.dim0 _ _ _).torusIntegralExists
    | exact torusIntegralExists_zero_radius _ _
    | exact (HasTorusIntegral.of_radius_eq_zero (by assumption)).torusIntegralExists
    | exact TorusIntegrable.torusIntegralExists (by assumption)
    | fail "expected a proof of TorusIntegralExists for this integrand, center and radii")

/-- The integral over a generalized torus with center `c ∈ ℂⁿ` and radius `R ∈ ℝⁿ`, defined
as the `•`-product of the derivative of `torusMap` and `f (torusMap c R θ)` -/
def torusIntegral (f : ℂⁿ → E) (c : ℂⁿ) (R : ℝⁿ)
    (h : TorusIntegralExists f c R := by torus_integral_exists) : E :=
  h.choose

@[inherit_doc torusIntegral]
notation3 (prettyPrint := false) "∯ " (...) " in " "T(" c ", " R ")" ", "
  r:(scoped f => torusIntegral f c R) => r

/-- Display a checked torus integral with the conventional binder. -/
@[app_unexpander torusIntegral]
meta def torusIntegralUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ (fun $x:ident ↦ $body) $c $R $_) => `(∯ $x:ident in T($c, $R), $body)
  | _ => throw ()

theorem TorusIntegralExists.hasTorusIntegral (h : TorusIntegralExists f c R) :
    HasTorusIntegral f (∯ x in T(c, R), f x) c R := h.choose_spec

theorem HasTorusIntegral.torusIntegral_eq (h : HasTorusIntegral f v c R) :
    (∯ x in T(c, R), f x) = v :=
  h.torusIntegralExists.hasTorusIntegral.unique h

theorem torusIntegral_radius_zero (hn : n ≠ 0) (f : ℂⁿ → E) (c : ℂⁿ) :
    (∯ x in T(c, 0), f x) = 0 :=
  (HasTorusIntegral.zero_radius hn).torusIntegral_eq

theorem torusIntegral_neg (f : ℂⁿ → E) (c : ℂⁿ) (R : ℝⁿ)
    (hf : TorusIntegralExists f c R := by torus_integral_exists) :
    torusIntegral (fun x ↦ -f x) c R hf.choose_spec.neg.torusIntegralExists =
      -∯ x in T(c, R), f x :=
  hf.hasTorusIntegral.neg.torusIntegral_eq

theorem torusIntegral_add (hf : TorusIntegralExists f c R) (hg : TorusIntegralExists g c R) :
    torusIntegral (fun x ↦ f x + g x) c R (hf.choose_spec.add hg.choose_spec).torusIntegralExists =
      (∯ x in T(c, R), f x) + ∯ x in T(c, R), g x :=
  (hf.hasTorusIntegral.add hg.hasTorusIntegral).torusIntegral_eq

theorem torusIntegral_sub (hf : TorusIntegralExists f c R) (hg : TorusIntegralExists g c R) :
    torusIntegral (fun x ↦ f x - g x) c R (hf.choose_spec.sub hg.choose_spec).torusIntegralExists =
      (∯ x in T(c, R), f x) - ∯ x in T(c, R), g x :=
  (hf.hasTorusIntegral.sub hg.hasTorusIntegral).torusIntegral_eq

theorem torusIntegral_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E] (a : 𝕜)
    (f : ℂⁿ → E) (c : ℂⁿ) (R : ℝⁿ) (hf : TorusIntegralExists f c R := by torus_integral_exists) :
    torusIntegral (fun x ↦ a • f x) c R (hf.choose_spec.smul a).torusIntegralExists =
      a • ∯ x in T(c, R), f x :=
  (hf.hasTorusIntegral.smul a).torusIntegral_eq

theorem torusIntegral_const_mul (a : ℂ) (f : ℂⁿ → ℂ) (c : ℂⁿ) (R : ℝⁿ)
    (hf : TorusIntegralExists f c R := by torus_integral_exists) :
    torusIntegral (fun x ↦ a * f x) c R (hf.choose_spec.smul a).torusIntegralExists =
      a * ∯ x in T(c, R), f x :=
  torusIntegral_smul a f c R hf

/-- If for all `θ : ℝⁿ`, `‖f (torusMap c R θ)‖` is less than or equal to a constant `C : ℝ`, then
`‖∯ x in T(c, R), f x‖` is less than or equal to `(2 * π)^n * (∏ i, |R i|) * C` -/
theorem norm_torusIntegral_le_of_norm_le_const {C : ℝ} (hf : ∀ θ, ‖f (torusMap c R θ)‖ ≤ C)
    (h : TorusIntegralExists f c R := by torus_integral_exists) :
    ‖∯ x in T(c, R), f x‖ ≤ ((2 * π) ^ (n : ℕ) * ∏ i, |R i|) * C :=
  calc
    ‖∯ x in T(c, R), f x‖ ≤ (∏ i, |R i|) * C * (volume (Icc (0 : ℝⁿ) fun _ => 2 * π)).toReal := by
      rw [← (HasBochnerIntegral.integral_eq h.hasTorusIntegral)]
      refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun θ _ ↦ ?_) _
      calc
        ‖(∏ i : Fin n, R i * exp (θ i * I) * I : ℂ) • f (torusMap c R θ)‖ =
            (∏ i : Fin n, |R i|) * ‖f (torusMap c R θ)‖ := by simp [norm_smul]
        _ ≤ (∏ i : Fin n, |R i|) * C := mul_le_mul_of_nonneg_left (hf _) <| by positivity
    _ = ((2 * π) ^ (n : ℕ) * ∏ i, |R i|) * C := by
      simp only [Pi.zero_def, Real.volume_Icc_pi_toReal fun _ => Real.two_pi_pos.le, sub_zero,
        Fin.prod_const, mul_assoc, mul_comm ((2 * π) ^ (n : ℕ))]

@[simp]
theorem torusIntegral_dim0 (f : ℂ⁰ → E) (c : ℂ⁰) (R : ℝ⁰) :
    (∯ x in T(c, R), f x) = f c :=
  (HasTorusIntegral.dim0 f c R).torusIntegral_eq

/-- In dimension one, `torusIntegral` is the same as `circleIntegral`
(up to the natural equivalence between `ℂ` and `Fin 1 → ℂ`). -/
theorem hasTorusIntegral_dim1 (f : ℂ¹ → E) (c : ℂ¹) (R : ℝ¹) :
    HasTorusIntegral f v c R ↔ HasCircleIntegral (fun z ↦ f fun _ ↦ z) v (c 0) (R 0) := by
  have H₁ : (((MeasurableEquiv.funUnique _ _).symm) ⁻¹' Icc 0 fun _ => 2 * π) = Icc 0 (2 * π) :=
    (OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc _ _
  have H₂ : torusMap c R = fun θ _ ↦ circleMap (c 0) (R 0) (θ 0) := by
    ext θ i : 2
    rw [Subsingleton.elim i 0]; rfl
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hpres : MeasurePreserving e := (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hm := hpres.restrict_preimage_emb
    e.measurableEmbedding (Icc 0 fun _ ↦ 2 * π)
  rw [HasTorusIntegral, hasCircleIntegral_iff_Icc, ← hm.map_eq,
    e.measurableEmbedding.hasBochnerIntegral_map_iff, H₁, H₂]
  simp [e, circleMap_zero, Function.comp_def]

theorem torusIntegral_dim1 (f : ℂ¹ → E) (c : ℂ¹) (R : ℝ¹)
    (h : TorusIntegralExists f c R := by torus_integral_exists) :
    (∯ x in T(c, R), f x) =
      circleIntegral (fun z ↦ f fun _ ↦ z) (c 0) (R 0)
        ((hasTorusIntegral_dim1 f c R).mp h.choose_spec).circleIntegralExists :=
  ((hasTorusIntegral_dim1 f c R).mp h.hasTorusIntegral).circleIntegral_eq.symm

/-- Split off a circle coordinate. Values on the remaining tori are required only for
almost every outer angle. This permits integrable functions with exceptional sections. -/
theorem torusIntegral_succAbove
    {f : ℂⁿ⁺¹ → E} {c : ℂⁿ⁺¹} {R : ℝⁿ⁺¹} (hf : TorusIntegrable f c R)
    (i : Fin (n + 1)) {g : ℂ → E}
    (hg : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)),
      HasTorusIntegral (fun y ↦ f (i.insertNth (circleMap (c i) (R i) θ) y))
        (g (circleMap (c i) (R i) θ)) (c ∘ i.succAbove) (R ∘ i.succAbove)) :
    HasTorusIntegral f v c R ↔ HasCircleIntegral g v (c i) (R i) := by
  set e : ℝ × ℝⁿ ≃ᵐ ℝⁿ⁺¹ := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have heπ : (e ⁻¹' Icc 0 fun _ => 2 * π) = Icc 0 (2 * π) ×ˢ Icc (0 : ℝⁿ) fun _ => 2 * π :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hp := hem.restrict_preimage_emb e.measurableEmbedding (Icc 0 fun _ ↦ 2 * π)
  have hi := hf.function_integrable
  rw [← hem.integrableOn_comp_preimage e.measurableEmbedding, heπ, IntegrableOn,
    Measure.volume_eq_productBySections, ← Measure.productBySections_restrict] at hi
  rw [HasTorusIntegral, hasCircleIntegral_iff_Icc, ← hp.map_eq,
    e.measurableEmbedding.hasBochnerIntegral_map_iff, heπ,
    Measure.volume_eq_productBySections, ← Measure.productBySections_restrict]
  refine HasBochnerSectionIntegrals.hasBochnerIntegral_iff ?_ hi
  filter_upwards [hg] with θ hθ
  refine (HasBochnerIntegral.smul_of_comm hθ (deriv (circleMap (c i) (R i)) θ)).congr
    (.of_forall fun Θ ↦ ?_)
  simp +unfoldPartialApp only [e, deriv_circleMap, i.prod_univ_succAbove _, smul_smul,
    torusMap, circleMap_zero, MeasurableEquiv.piFinSuccAbove_symm_apply, i.insertNth_apply_same,
    i.insertNth_apply_succAbove, (· ∘ ·), Fin.insertNthEquiv, Equiv.coe_fn_mk]
  congr 2
  simp only [funext_iff, i.forall_iff_succAbove, circleMap, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, imp_true_iff, and_self_iff]

/-- Split off the first circle coordinate. -/
theorem torusIntegral_succ
    {f : ℂⁿ⁺¹ → E} {c : ℂⁿ⁺¹} {R : ℝⁿ⁺¹} (hf : TorusIntegrable f c R) {g : ℂ → E}
    (hg : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)),
      HasTorusIntegral (fun y ↦ f (Fin.cons (circleMap (c 0) (R 0) θ) y))
        (g (circleMap (c 0) (R 0) θ)) (c ∘ Fin.succ) (R ∘ Fin.succ)) :
    HasTorusIntegral f v c R ↔ HasCircleIntegral g v (c 0) (R 0) :=
  torusIntegral_succAbove hf 0 (by simpa using hg)
