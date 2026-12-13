/-
Copyright (c) 2018 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Johannes Hölzl
-/
module

public import Mathlib.Analysis.Normed.Field.DivisionRing
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Normed fields

A normed field is a field with a multiplicative norm inducing its metric.
The division ring lemmas, including the discrete case, are in
`Mathlib.Analysis.Normed.Field.DivisionRing`.

The classes `NontriviallyNormedField` and `DenselyNormedField` describe how the norm
takes values above and below one. `AbsoluteValue.toNormedField` equips a field
with the norm coming from a real absolute value.
-/

@[expose] public section

variable {α β : Type*}

open Filter
open scoped Topology NNReal ENNReal

/-- A normed field is a field with a norm satisfying ‖x y‖ = ‖x‖ ‖y‖. -/
class NormedField (α : Type*) extends Norm α, Field α, MetricSpace α where
  /-- The distance is induced by the norm. -/
  dist_eq : ∀ x y, dist x y = norm (-x + y)
  /-- The norm is multiplicative. -/
  protected norm_mul : ∀ a b, norm (a * b) = norm a * norm b

-- see Note [lower instance priority]
attribute [instance 10] NormedField.toField

/-- A nontrivially normed field is a normed field in which there is an element of norm different
from `0` and `1`. This makes it possible to bring any element arbitrarily close to `0` by
multiplication by the powers of any element, and thus to relate algebra and topology. -/
class NontriviallyNormedField (α : Type*) extends NormedField α where
  /-- The norm attains a value exceeding 1. -/
  non_trivial : ∃ x : α, 1 < ‖x‖

/-- A densely normed field is a normed field for which the image of the norm is dense in `ℝ≥0`,
which means it is also nontrivially normed. However, not all nontrivially normed fields are densely
normed; in particular, the `Padic`s exhibit this fact. -/
class DenselyNormedField (α : Type*) extends NormedField α where
  /-- The range of the norm is dense in the collection of nonnegative real numbers. -/
  lt_norm_lt : ∀ x y : ℝ, 0 ≤ x → x < y → ∃ a : α, x < ‖a‖ ∧ ‖a‖ < y

section NormedField

/-- A densely normed field is always a nontrivially normed field.
See note [lower instance priority]. -/
instance (priority := 100) DenselyNormedField.toNontriviallyNormedField [DenselyNormedField α] :
    NontriviallyNormedField α where
  non_trivial :=
    let ⟨a, h, _⟩ := DenselyNormedField.lt_norm_lt 1 2 zero_le_one one_lt_two
    ⟨a, h⟩

variable [NormedField α]

-- see Note [lower instance priority]
instance (priority := 100) NormedField.toNormedDivisionRing : NormedDivisionRing α :=
  { ‹NormedField α› with }

-- see Note [lower instance priority]
instance (priority := 100) NormedField.toNormedCommRing : NormedCommRing α :=
  { ‹NormedField α› with norm_mul_le a b := (norm_mul a b).le }

end NormedField

namespace NormedField

section Nontrivially

variable (α) [NontriviallyNormedField α]

explicit_theorem
exists_one_lt_norm.{u_1} (α : Type u_1)
    [_ as field : NontriviallyNormedField.{u_1} α] :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        LT.lt.{0} Real Real.instLT (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne))
          (Norm.norm.{u_1} α
            (NormedField.toNorm.{u_1} α
              (NontriviallyNormedField.toNormedField.{u_1} α field)) x)) :=
  NontriviallyNormedField.non_trivial.{u_1} α field
end_theorem

explicit_theorem
exists_one_lt_nnnorm.{u_1} (α : Type u_1)
    [_ as field : NontriviallyNormedField.{u_1} α]
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α
              (NormedField.toNormedCommRing.{u_1} α
                (NontriviallyNormedField.toNormedField.{u_1} α field)))));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        lt (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)) (nnnorm x)) :=
  NormedField.exists_one_lt_norm.{u_1} α field
end_theorem

explicit_theorem
exists_one_lt_enorm.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let ring := NormedField.toNormedCommRing.{u_1} α field;
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let lt' :=
      LT.lt.{0} ENNReal
        (Preorder.toLT.{0} ENNReal (PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α ring)));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup));
    let enorm :=
      ENorm.enorm.{u_1} α
        (NNNorm.toENorm.{u_1} α
          (SeminormedAddGroup.toNNNorm.{u_1} α
            (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup))); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        lt' (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)) (enorm x)) :=
  Exists.imp.{(u_1 + 1)} α
    (fun x : α => lt (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)) (nnnorm x))
    (fun x : α =>
      lt' (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)) (enorm x))
    (fun x : α =>
      Iff.mpr
        (lt' (ENNReal.ofNNReal (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)))
          (ENNReal.ofNNReal (nnnorm x)))
        (lt (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)) (nnnorm x))
        (ENNReal.coe_lt_coe (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne))
          (nnnorm x))) (NormedField.exists_one_lt_nnnorm.{u_1} α inst)
end_theorem

theorem exists_lt_norm (r : ℝ) : ∃ x : α, r < ‖x‖ :=
  let ⟨w, hw⟩ := exists_one_lt_norm α
  let ⟨n, hn⟩ := pow_unbounded_of_one_lt r hw
  ⟨w ^ n, by rwa [norm_pow]⟩

explicit_theorem
exists_lt_nnnorm.{u_1} (α : Type u_1)
    [_ as field : NontriviallyNormedField.{u_1} α]
    (r : NNReal)
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α
              (NormedField.toNormedCommRing.{u_1} α
                (NontriviallyNormedField.toNormedField.{u_1} α field)))));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)); :
    Exists.{(u_1 + 1)} α (fun x : α => lt r (nnnorm x)) :=
  NormedField.exists_lt_norm.{u_1} α field (NNReal.toReal r)
end_theorem

theorem exists_lt_enorm {r : ℝ≥0∞} (hr : r ≠ ∞) : ∃ x : α, r < ‖x‖ₑ := by
  lift r to ℝ≥0 using hr
  exact mod_cast exists_lt_nnnorm α r

theorem exists_norm_lt {r : ℝ} (hr : 0 < r) : ∃ x : α, 0 < ‖x‖ ∧ ‖x‖ < r := by
  obtain ⟨w, hw⟩ := exists_lt_norm α r⁻¹
  have hw₀ : 0 < ‖w‖ := (inv_pos_of_pos hr).trans hw
  have hw' : w ≠ 0 := norm_pos_iff.mp hw₀
  refine ⟨w⁻¹, ?_, ?_⟩ <;> rw [norm_inv]
  exacts [inv_pos_of_pos hw₀, (inv_lt_comm₀ hr hw₀).mp hw]

explicit_theorem
exists_nnnorm_lt.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    {r : NNReal}
    let zero := OfNat.ofNat.{0} NNReal 0 (Zero.toOfNat0.{0} NNReal NNReal.instZero);
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    (hr : lt zero r)
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let ring := NormedField.toNormedCommRing.{u_1} α field;
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α ring)));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)); :
    Exists.{(u_1 + 1)} α (fun x : α => And (lt zero (nnnorm x)) (lt (nnnorm x) r)) :=
  NormedField.exists_norm_lt.{u_1} α inst
    (Subtype.val.{1} Real
      (fun r' : Real =>
        LE.le.{0} Real Real.instLE (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero))
          r') r) hr
end_theorem

/-- TODO: merge with `_root_.exists_enorm_lt`. -/
theorem exists_enorm_lt {r : ℝ≥0∞} (hr : 0 < r) : ∃ x : α, 0 < ‖x‖ₑ ∧ ‖x‖ₑ < r :=
  match r with
  | ∞ => exists_one_lt_enorm α |>.imp fun _ hx => ⟨zero_le_one.trans_lt hx, ENNReal.coe_lt_top⟩
  | (r : ℝ≥0) => exists_nnnorm_lt α (ENNReal.coe_pos.mp hr) |>.imp fun _ =>
    And.imp ENNReal.coe_pos.mpr ENNReal.coe_lt_coe.mpr

explicit_theorem
exists_norm_lt_one.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let lt := LT.lt.{0} Real Real.instLT;
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let norm := Norm.norm.{u_1} α (NormedField.toNorm.{u_1} α field); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        And (lt (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero)) (norm x))
          (lt (norm x) (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne)))) :=
  NormedField.exists_norm_lt.{u_1} α inst
    (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne))
    (one_pos.{0} Real Real.instZero Real.instOne Real.partialOrder Real.instZeroLEOneClass
      (NeZero.one.{0} Real (instMulZeroOneClassOfSemiring.{0} Real Real.semiring)
        Real.instNontrivial))
end_theorem

explicit_theorem
exists_nnnorm_lt_one.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let ring := NormedField.toNormedCommRing.{u_1} α field;
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α ring)));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        And (lt (OfNat.ofNat.{0} NNReal 0 (Zero.toOfNat0.{0} NNReal NNReal.instZero)) (nnnorm x))
          (lt (nnnorm x) (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)))) :=
  NormedField.exists_norm_lt_one.{u_1} α inst
end_theorem

explicit_theorem
exists_enorm_lt_one.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let ring := NormedField.toNormedCommRing.{u_1} α field;
    let targetOps :=
      instMulZeroOneClassOfSemiring.{0} ENNReal
        (CommSemiring.toSemiring.{0} ENNReal ENNReal.instCommSemiring);
    let lt :=
      LT.lt.{0} ENNReal
        (Preorder.toLT.{0} ENNReal (PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α ring)));
    let enorm :=
      ENorm.enorm.{u_1} α
        (NNNorm.toENorm.{u_1} α
          (SeminormedAddGroup.toNNNorm.{u_1} α
            (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup))); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        And (lt (OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero)) (enorm x))
          (lt (enorm x) (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)))) :=
  NormedField.exists_enorm_lt.{u_1} α inst
    (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne))
    (one_pos.{0} ENNReal ENNReal.instZero ENNReal.instOne ENNReal.instPartialOrder
      (IsOrderedRing.toZeroLEOneClass.{0} ENNReal
        (CommSemiring.toSemiring.{0} ENNReal ENNReal.instCommSemiring) ENNReal.instPartialOrder
        ENNReal.instIsOrderedRing) (NeZero.one.{0} ENNReal targetOps ENNReal.instNontrivial))
end_theorem

variable {α}

@[instance]
theorem nhdsNE_neBot (x : α) : NeBot (𝓝[≠] x) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  rintro ε ε0
  rcases exists_norm_lt α ε0 with ⟨b, hb0, hbε⟩
  refine ⟨x + b, mt (Set.mem_singleton_iff.trans add_eq_left).1 <| norm_pos_iff.1 hb0, ?_⟩
  rwa [dist_comm, dist_eq_norm, add_sub_cancel_left]

@[instance]
theorem nhdsWithin_isUnit_neBot : NeBot (𝓝[{ x : α | IsUnit x }] 0) := by
  simpa only [isUnit_iff_ne_zero] using! nhdsNE_neBot (0 : α)

end Nontrivially

section Densely

variable (α) [DenselyNormedField α]

explicit_theorem
exists_lt_norm_lt.{u_1} (α : Type u_1)
    [_ as field : DenselyNormedField.{u_1} α]
    {r₁ : Real} {r₂ : Real}
    (h₀ :
      LE.le.{0} Real Real.instLE (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero)) r₁)
    let lt := LT.lt.{0} Real Real.instLT;
    (h : lt r₁ r₂)
    let norm :=
      Norm.norm.{u_1} α
        (NormedField.toNorm.{u_1} α (DenselyNormedField.toNormedField.{u_1} α field)); :
    Exists.{(u_1 + 1)} α (fun x : α => And (lt r₁ (norm x)) (lt (norm x) r₂)) :=
  DenselyNormedField.lt_norm_lt.{u_1} α field r₁ r₂ h₀ h
end_theorem

theorem exists_lt_nnnorm_lt {r₁ r₂ : ℝ≥0} (h : r₁ < r₂) : ∃ x : α, r₁ < ‖x‖₊ ∧ ‖x‖₊ < r₂ :=
  mod_cast exists_lt_norm_lt α r₁.prop h

instance denselyOrdered_range_norm : DenselyOrdered (Set.range (norm : α → ℝ)) where
  dense := by
    rintro ⟨-, x, rfl⟩ ⟨-, y, rfl⟩ hxy
    let ⟨z, h⟩ := exists_lt_norm_lt α (norm_nonneg _) hxy
    exact ⟨⟨‖z‖, z, rfl⟩, h⟩

instance denselyOrdered_range_nnnorm : DenselyOrdered (Set.range (nnnorm : α → ℝ≥0)) where
  dense := by
    rintro ⟨-, x, rfl⟩ ⟨-, y, rfl⟩ hxy
    let ⟨z, h⟩ := exists_lt_nnnorm_lt α hxy
    exact ⟨⟨‖z‖₊, z, rfl⟩, h⟩

end Densely

end NormedField

/-- A normed field is nontrivially normed
provided that the norm of some nonzero element is not one. -/
@[instance_reducible]
def NontriviallyNormedField.ofNormNeOne {𝕜 : Type*} [h' : NormedField 𝕜]
    (h : ∃ x : 𝕜, x ≠ 0 ∧ ‖x‖ ≠ 1) : NontriviallyNormedField 𝕜 where
  toNormedField := h'
  non_trivial := by
    rcases h with ⟨x, hx, hx1⟩
    rcases hx1.lt_or_gt with hlt | hlt
    · use x⁻¹
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 hx)).2 hlt
    · exact ⟨x, hlt⟩

instance Real.normedField : NormedField ℝ :=
  { Real.normedAddCommGroup, Real.instField with
    norm_mul := abs_mul }

instance Real.denselyNormedField : DenselyNormedField ℝ where
  lt_norm_lt _ _ h₀ hr :=
    let ⟨x, h⟩ := exists_between hr
    ⟨x, by rwa [Real.norm_eq_abs, abs_of_nonneg (h₀.trans h.1.le)]⟩

namespace Real

theorem toNNReal_mul_nnnorm {x : ℝ} (y : ℝ) (hx : 0 ≤ x) : x.toNNReal * ‖y‖₊ = ‖x * y‖₊ := by
  ext
  simp only [NNReal.coe_mul, nnnorm_mul, coe_nnnorm, Real.toNNReal_of_nonneg, norm_of_nonneg, hx,
    NNReal.coe_mk]

theorem nnnorm_mul_toNNReal (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : ‖x‖₊ * y.toNNReal = ‖x * y‖₊ := by
  rw [mul_comm, mul_comm x, toNNReal_mul_nnnorm x hy]

end Real

/-! ### Induced normed structures -/

section Induced

variable {F : Type*} (R S : Type*) [FunLike F R S]

/-- An injective non-unital ring homomorphism from a `DivisionRing` to a `NormedRing` induces a
`NormedDivisionRing` structure on the domain.

See note [reducible non-instances] -/
abbrev NormedDivisionRing.induced [DivisionRing R] [NormedDivisionRing S]
    [NonUnitalRingHomClass F R S] (f : F) (hf : Function.Injective f) : NormedDivisionRing R :=
  fast_instance% { NormedAddCommGroup.induced R S f hf, ‹DivisionRing R› with
    norm_mul x y := show ‖f _‖ = _ from (map_mul f x y).symm ▸ norm_mul (f x) (f y) }

/-- An injective non-unital ring homomorphism from a `Field` to a `NormedRing` induces a
`NormedField` structure on the domain.

See note [reducible non-instances] -/
abbrev NormedField.induced [Field R] [NormedField S] [NonUnitalRingHomClass F R S] (f : F)
    (hf : Function.Injective f) : NormedField R :=
  fast_instance% { NormedDivisionRing.induced R S f hf with
    toField := ‹Field R› }

end Induced

namespace SubfieldClass

variable {S F : Type*} [SetLike S F]

/--
If `s` is a subfield of a normed field `F`, then `s` is equipped with an induced normed
field structure.
-/
instance toNormedField [NormedField F] [SubfieldClass S F] (s : S) : NormedField s :=
  fast_instance% NormedField.induced s F (SubringClass.subtype s) Subtype.val_injective

end SubfieldClass

namespace AbsoluteValue

/-- A real absolute value on a field determines a `NormedField` structure. -/
@[instance_reducible]
noncomputable def toNormedField {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : NormedField K where
  toField := inferInstanceAs (Field K)
  __ := v.toNormedRing
  norm_mul := v.map_mul

end AbsoluteValue
