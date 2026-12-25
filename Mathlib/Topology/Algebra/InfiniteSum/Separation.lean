/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic

/-!
# Summation and the separation quotient

Passing to the separation quotient preserves the limit relation on the same filter.
A unique sum in the quotient determines a unique sum in the source precisely when the
fibre of that limit is a singleton. This comparison does not require a Hausdorff quotient.
-/

public section

open Function Topology

variable {ι M N : Type*} [CommMonoid M] [TopologicalSpace M]
  {f : ι → M} {L : SummationFilter ι}

/-- For a surjective inducing homomorphism, uniqueness in the source is equivalent to
uniqueness in the target together with uniqueness of the lift of the limit. -/
@[to_additive /-- For a surjective inducing additive homomorphism, uniqueness in the source is
equivalent to uniqueness in the target together with uniqueness of the lift of the limit. -/]
theorem Topology.IsInducing.hasUniqueProd_iff [CommMonoid N] [TopologicalSpace N]
    {F : Type*} [FunLike F M N] [MonoidHomClass F M N] {q : F}
    (hq : IsInducing q) (hs : Surjective q) :
    HasUniqueProd f L ↔ ∃ h : HasUniqueProd (q ∘ f) L, ∃! a, q a = tprod _ L h := by
  constructor
  · intro h
    have ht : HasUniqueProd (q ∘ f) L := by
      refine ⟨_, h.hasProd.map q hq.continuous, fun y hy ↦ ?_⟩
      obtain ⟨b, rfl⟩ := hs y
      exact congrArg q (h.tprod_eq ((hq.hasProd_iff f b).mp hy)).symm
    have he := ht.tprod_eq (h.hasProd.map q hq.continuous)
    refine ⟨ht, _, he.symm, fun b hb ↦ ?_⟩
    apply Eq.symm
    apply h.tprod_eq
    exact (hq.hasProd_iff f b).mp (hb.symm ▸ ht.hasProd)
  · rintro ⟨h, a, ha, hu⟩
    exact ⟨a, (hq.hasProd_iff f a).mp (ha.symm ▸ h.hasProd),
      fun b hb ↦ hu b (h.tprod_eq ((hq.hasProd_iff f b).mpr hb)).symm⟩

namespace SeparationQuotient

variable [ContinuousMul M]

@[to_additive]
theorem hasProd_iff (a : M) : HasProd (mk ∘ f) (mk a) L ↔ HasProd f a L :=
  Topology.IsInducing.hasProd_iff (g := mkMonoidHom) isInducing_mk f a

@[to_additive]
theorem hasUniqueProd_iff :
    HasUniqueProd f L ↔ ∃ h : HasUniqueProd (mk ∘ f) L, ∃! a, mk a = tprod _ L h :=
  Topology.IsInducing.hasUniqueProd_iff (q := mkMonoidHom) isInducing_mk surjective_mk

end SeparationQuotient
