/-
Copyright (c) 2018 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Johannes Hölzl
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Analysis.Normed.Ring.Basic
public meta import Mathlib.Lean.Elab.PriorityIndependent.Nonzero
meta import Mathlib.Lean.Elab.PriorityIndependent.Attributes

/-!
# Normed division rings

The distance is induced by the norm and the norm is multiplicative. In a discrete normed
division ring every nonzero element has norm one, so its closed unit ball is the whole ring.
See `Mathlib.Analysis.Normed.Field.Basic` for commutative fields and induced norms.
-/

@[expose] public section

-- Guard against import creep.
assert_not_exists AddChar comap_norm_atTop DilationEquiv Finset.sup_mul_le_mul_sup_of_nonneg
  IsOfFinOrder Isometry.norm_map_of_map_one NNReal.isOpen_Ico_zero Rat.norm_cast_real
  RestrictScalars

variable {α β : Type*}

open Filter
open scoped Topology NNReal ENNReal

/-- A normed division ring is a division ring endowed with a seminorm which satisfies the equality
`‖x y‖ = ‖x‖ ‖y‖`. -/
class NormedDivisionRing (α : Type*) extends Norm α, DivisionRing α, MetricSpace α where
  /-- The distance is induced by the norm. -/
  dist_eq : ∀ x y, dist x y = norm (-x + y)
  /-- The norm is multiplicative. -/
  protected norm_mul : ∀ a b, norm (a * b) = norm a * norm b

-- see Note [lower instance priority]
attribute [instance 10] NormedDivisionRing.toDivisionRing

-- see Note [lower instance priority]
/-- A normed division ring is a normed ring. -/
instance (priority := 100) NormedDivisionRing.toNormedRing [β : NormedDivisionRing α] :
    NormedRing α :=
  { β with norm_mul_le a b := (NormedDivisionRing.norm_mul a b).le }

-- see Note [lower instance priority]
/-- The norm on a normed division ring is strictly multiplicative. -/
instance (priority := 100) NormedDivisionRing.toNormMulClass
    [normedDivision : NormedDivisionRing α] : NormMulClass α where
  norm_mul := NormedDivisionRing.norm_mul

section NormedDivisionRing

instance (priority := 900) NormedDivisionRing.to_normOneClass
    [normedDivision : NormedDivisionRing α] : NormOneClass α :=
  ⟨mul_left_cancel₀ (mt norm_eq_zero.1 (one_ne_zero' α)) <| by rw [← norm_mul, mul_one, mul_one]⟩

variable [NormedDivisionRing α] {a b : α}

/-! The evidence search `checked_nonzero` also uses that the norm of a nonzero element is nonzero,
so that the norm of an invertible element can be inverted. -/

explicit_nonzero_iff_rules norm_ne_zero_iff, nnnorm_ne_zero_iff

-- Keep the type of each mapped unit witness at the public norm and codomain monoid.
-- This lets rewrite match a caller's proof without unfolding the norm homomorphism.
@[simp]
theorem norm_div (a b : α) {hb : IsUnit b} : ‖a / b‖ = ‖a‖ / ‖b‖ :=
  map_div₀ (normHom : α →*₀ ℝ) a b

@[simp]
theorem nnnorm_div (a b : α) {hb : IsUnit b} : ‖a / b‖₊ = ‖a‖₊ / ‖b‖₊ :=
  map_div₀ (nnnormHom : α →*₀ ℝ≥0) a b

@[simp]
theorem norm_inv (a : α) {ha : IsUnit a} : ‖a⁻¹‖ = ‖a‖⁻¹ :=
  map_inv₀ (normHom : α →*₀ ℝ) a

@[simp]
theorem nnnorm_inv (a : α) {ha : IsUnit a} : ‖a⁻¹‖₊ = ‖a‖₊⁻¹ :=
  map_inv₀ (nnnormHom : α →*₀ ℝ≥0) a

@[simp]
lemma enorm_inv {a : α} {ha : IsUnit a} : ‖a⁻¹‖ₑ = ‖a‖ₑ⁻¹ :=
  ENNReal.eq_inv_of_mul_eq_one_left <| by rw [← enorm_mul, inv_mul_cancel₀, enorm_one]

@[simp]
theorem norm_zpow (a : α) (n : ℤ) {h : n < 0 → IsUnit a} : ‖a ^ n‖ = ‖a‖ ^ n :=
  map_zpow₀ (normHom : α →*₀ ℝ) a n

@[simp]
theorem nnnorm_zpow (a : α) (n : ℤ) {h : n < 0 → IsUnit a} : ‖a ^ n‖₊ = ‖a‖₊ ^ n :=
  map_zpow₀ (nnnormHom : α →*₀ ℝ≥0) a n

theorem dist_inv_inv₀ {z w : α} {hz : IsUnit z} {hw : IsUnit w} :
    dist z⁻¹ w⁻¹ = dist z w / (‖z‖ * ‖w‖) := by
  rw [dist_eq_norm, inv_sub_inv', norm_mul, norm_mul, norm_inv, norm_inv, mul_comm ‖z‖⁻¹,
    mul_assoc, dist_eq_norm', div_eq_mul_inv₀, mul_inv₀]

theorem nndist_inv_inv₀ {z w : α} {hz : IsUnit z} {hw : IsUnit w} :
    nndist z⁻¹ w⁻¹ = nndist z w / (‖z‖₊ * ‖w‖₊) :=
  NNReal.eq <| by
    simp only [NNReal.coe_div, NNReal.coe_mul, coe_nnnorm, coe_nndist, dist_inv_inv₀]

lemma norm_commutator_sub_one_le {ha : IsUnit a} {hb : IsUnit b} :
    ‖a * b * a⁻¹ * b⁻¹ - 1‖ ≤ 2 * ‖a‖⁻¹ * ‖b‖⁻¹ * ‖a - 1‖ * ‖b - 1‖ := by
  rw [← norm_inv a (ha := ha), ← norm_inv b (ha := hb)]
  exact norm_commutator_units_sub_one_le ha.unit hb.unit

lemma nnnorm_commutator_sub_one_le {ha : IsUnit a} {hb : IsUnit b} :
    ‖a * b * a⁻¹ * b⁻¹ - 1‖₊ ≤ 2 * ‖a‖₊⁻¹ * ‖b‖₊⁻¹ * ‖a - 1‖₊ * ‖b - 1‖₊ := by
  rw [← nnnorm_inv a (ha := ha), ← nnnorm_inv b (ha := hb)]
  exact nnnorm_commutator_units_sub_one_le ha.unit hb.unit

namespace NormedDivisionRing

section Discrete

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [DiscreteTopology 𝕜]

lemma norm_eq_one_iff_ne_zero_of_discrete {x : 𝕜} : ‖x‖ = 1 ↔ x ≠ 0 := by
  constructor <;> intro hx
  · contrapose! hx
    simp [hx]
  · have : IsOpen {(0 : 𝕜)} := isOpen_discrete {0}
    simp_rw [Metric.isOpen_singleton_iff, dist_eq_norm, sub_zero] at this
    obtain ⟨ε, εpos, h'⟩ := this
    wlog! h : ‖x‖ < 1 generalizing 𝕜 with H
    · rcases h.eq_or_lt with h | h
      · rw [h]
      have hi : ‖x⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      have hi1 : ‖x⁻¹‖ = 1 := H inv_ne_zero h' hi
      rwa [norm_inv, inv_eq_one₀] at hi1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖x‖ ^ k < ε := exists_pow_lt_of_lt_one εpos h
    rw [← norm_pow] at hk
    specialize h' _ hk
    simp [hx] at h'

@[simp]
lemma norm_le_one_of_discrete
    (x : 𝕜) : ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp [norm_eq_one_iff_ne_zero_of_discrete.mpr hx]

lemma unitClosedBall_eq_univ_of_discrete : (Metric.closedBall 0 1 : Set 𝕜) = Set.univ := by
  ext
  simp

end Discrete

end NormedDivisionRing

end NormedDivisionRing
