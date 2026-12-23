/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Tactic.Linarith

import all Mathlib.Geometry.Manifold.Immersion

/-!
# Composition of embeddings at regularity zero

Use the half-plane twice, first modelled on the quadrant by bending its boundary,
then with its usual coordinates. The composite follows the two rays of the quadrant.

Puncturing a small neighborhood at a boundary point permits a contraction to a point
above the boundary. At an interior point this would contract a circle around the puncture,
contradicting uniqueness of lifts through the complex exponential.
-/

open Manifold Set Topology Filter
open scoped ContDiff Manifold

noncomputable section

namespace Counterexample

/-- The closed upper half-plane. -/
public abbrev HalfPlane := {p : ℝ × ℝ // 0 ≤ p.2}

section Boundary

open Metric unitInterval

private theorem noContraction (F : I × Circle → ℂ) (hc : Continuous F)
    (hn : ∀ u, F u ≠ 0) (h0 : ∀ z, F (0, z) = F (0, 1)) (r : ℝ)
    (h1 : ∀ z, F (1, z) = r • (z : ℂ)) : False := by
  let H : C(I × Circle, {z : ℂ // z ≠ 0}) := ⟨fun u ↦ ⟨F u, hn u⟩, hc.subtype_mk _⟩
  let f := ContinuousMap.const Circle (Complex.log (F (0, 1)))
  have hf : ∀ z, H (0, z) = ⟨(f z).exp, Complex.exp_ne_zero _⟩ := fun z ↦
    Subtype.ext <| (h0 z).trans (Complex.exp_log (hn _)).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy H f hf
  have hL (z : Circle) : (L (1, z)).exp = r • (z : ℂ) :=
    (congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f hf) (1, z))).trans (h1 z)
  have heq : (fun t : ℝ ↦ L (1, Circle.exp t)) = fun t : ℝ ↦ L (1, 1) + t * Complex.I := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by simp)
    ext t : 1
    apply Subtype.ext
    change (L (1, Circle.exp t)).exp = (L (1, 1) + t * Complex.I).exp
    rw [Complex.exp_add, hL, hL, Circle.coe_one, smul_mul_assoc, one_mul, Circle.coe_exp]
  have h := congrFun heq (2 * Real.pi)
  simp [Real.pi_ne_zero] at h

private theorem contract (q : HalfPlane) (hq : q.val.2 = 0) {r : ℝ} (hr : 0 < r)
    (Z : Circle → HalfPlane) (hc : Continuous Z) (hb : ∀ z, Z z ∈ ball q r)
    (hn : ∀ z, Z z ≠ q) :
    ∃ Y : I × Circle → HalfPlane, Continuous Y ∧ (∀ u, Y u ∈ ball q r) ∧
      (∀ u, Y u ≠ q) ∧ (∀ z, Y (0, z) = Y (0, 1)) ∧ ∀ z, Y (1, z) = Z z := by
  obtain ⟨b, hb₀, hbr⟩ := exists_between hr
  let w : ℝ × ℝ := (q.val.1, b)
  have hw : w ∈ ball q.val r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    simp [w, hq, hr, abs_of_pos hb₀, hbr]
  let Y (u : I × Circle) : HalfPlane :=
    ⟨(1 - (u.1 : ℝ)) • w + (u.1 : ℝ) • (Z u.2).val,
      add_nonneg (mul_nonneg (sub_nonneg.mpr u.1.2.2) hb₀.le)
        (mul_nonneg u.1.2.1 (Z u.2).2)⟩
  have h1 (z : Circle) : Y (1, z) = Z z := by
    apply Subtype.ext
    simp [Y]
  refine ⟨Y, ?_, ?_, ?_, ?_, h1⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · intro u
    exact (convex_ball q.val r) hw (show (Z u.2).val ∈ ball q.val r from hb u.2)
      (sub_nonneg.mpr u.1.2.2) u.1.2.1 (sub_add_cancel _ _)
  · rintro ⟨t, z⟩
    rcases t.2.2.eq_or_lt with ht | ht
    · rw [show t = 1 from Subtype.ext ht, h1]
      exact hn z
    · have hpos : 0 < (Y (t, z)).val.2 :=
        add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hb₀) (mul_nonneg t.2.1 (Z z).2)
      intro h
      rw [h, hq] at hpos
      exact lt_irrefl _ hpos
  · intro z
    apply Subtype.ext
    simp [Y]

private theorem boundary_of_image (e : OpenPartialHomeomorph HalfPlane HalfPlane) (p : HalfPlane)
    (hp : p ∈ e.source) (hq : (e p).val.2 = 0) : p.val.2 = 0 := by
  by_contra h
  obtain ⟨r, hr, ht⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (e.open_source.mem_nhds hp)
    ((e.continuousAt hp).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨a, ha, had⟩ := exists_between (lt_min hd (lt_of_le_of_ne p.property (Ne.symm h)))
  let A := Complex.equivRealProdCLM
  have hnorm (z : Circle) : ‖A (a • (z : ℂ))‖ ≤ a := by
    refine (Complex.equivRealProd_apply_le _).trans ?_
    simp [abs_of_pos ha]
  let X (z : Circle) : HalfPlane := ⟨p.val + A (a • (z : ℂ)), by
    have hle := (norm_snd_le _).trans (hnorm z)
    rw [Real.norm_eq_abs, abs_le] at hle
    change 0 ≤ p.val.2 + (A (a • (z : ℂ))).2
    linarith [hle.1, (lt_min_iff.mp had).2]⟩
  have hX (z : Circle) : X z ∈ ball p d := by
    change dist (p.val + A (a • (z : ℂ))) p.val < d
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (hnorm z).trans_lt (lt_min_iff.mp had).1
  have hx (z : Circle) : X z ∈ e.source := (hs (hX z)).1
  have hx' (z : Circle) : e (X z) ∈ ball (e p) r := (hs (hX z)).2
  have hxp (z : Circle) : e (X z) ≠ e p := by
    intro he
    have h' := congrArg Subtype.val (e.injOn (hx z) hp he)
    change p.val + A (a • (z : ℂ)) = p.val at h'
    simp [ha.ne'] at h'
  have hxc : Continuous X := Continuous.subtype_mk (by fun_prop) _
  obtain ⟨Y, hY, hYb, hYn, hY₀, hY₁⟩ :=
    contract (e p) hq hr (e ∘ X) (e.continuousOn.comp_continuous hxc hx) hx' hxp
  have hyt (u) : Y u ∈ e.target := ht (hYb u)
  let F (u) := A.symm ((e.symm (Y u)).val - p.val)
  apply noContraction F _ _ _ a
  · intro z
    simp only [F, hY₁, Function.comp_apply, e.left_inv (hx z)]
    simp [X]
  · exact A.symm.continuous.comp
      ((e.continuousOn_symm.comp_continuous hY hyt).subtype_val.sub continuous_const)
  · intro u hu
    have he : e.symm (Y u) = p := Subtype.ext <| sub_eq_zero.mp <| A.symm.map_eq_zero_iff.mp hu
    exact hYn u ((e.right_inv (hyt u)).symm.trans (congrArg e he))
  · intro z
    simp only [F, hY₀ z]

/-- Every open partial homeomorphism of the upper half-plane preserves its boundary. -/
private theorem boundary_iff (e : OpenPartialHomeomorph HalfPlane HalfPlane) (p : HalfPlane)
    (hp : p ∈ e.source) : (e p).val.2 = 0 ↔ p.val.2 = 0 := by
  refine ⟨boundary_of_image e p hp, fun h ↦ boundary_of_image e.symm (e p) (e.map_source hp) ?_⟩
  rwa [e.left_inv hp]

end Boundary

private def upper : ModelWithCorners ℝ (ℝ × ℝ) HalfPlane :=
  .ofConvexRange
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨(p.1, max p.2 0), le_max_right _ _⟩
      source := univ
      target := {p | 0 ≤ p.2}
      map_source' := fun p _ ↦ p.2
      map_target' := fun _ _ ↦ trivial
      left_inv' := fun p _ ↦ Subtype.ext (Prod.ext rfl (max_eq_left p.2))
      right_inv' := fun p hp ↦ Prod.ext rfl (max_eq_left hp) }
    rfl (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    continuous_subtype_val (by
      change Continuous (fun p : ℝ × ℝ ↦ (⟨(p.1, max p.2 0), le_max_right _ _⟩ : HalfPlane))
      fun_prop)
    ⟨(0, 1), mem_interior_iff_mem_nhds.mpr (by
      filter_upwards [continuous_snd.continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with p hp
      exact le_of_lt hp)⟩

private def bend (p : HalfPlane) : ℝ × ℝ :=
  (max p.val.1 0 + p.val.2, max (-p.val.1) 0 + p.val.2)

private theorem bend_nonneg (p : HalfPlane) : 0 ≤ bend p :=
  ⟨add_nonneg (le_max_right ..) p.property, add_nonneg (le_max_right ..) p.property⟩

private def quadrant : ModelWithCorners ℝ (ℝ × ℝ) HalfPlane :=
  .ofConvexRange
    { toFun := bend
      invFun := fun p ↦ ⟨(p.1 - p.2, max (min p.1 p.2) 0), le_max_right _ _⟩
      source := univ
      target := Ici 0
      map_source' := fun p _ ↦ bend_nonneg p
      map_target' := fun _ _ ↦ trivial
      left_inv' := by
        rintro ⟨⟨x, y⟩, hy⟩ _
        change 0 ≤ y at hy
        apply Subtype.ext
        simp only [bend, Prod.mk.injEq]
        grind
      right_inv' := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        change 0 ≤ x at hx
        change 0 ≤ y at hy
        simp only [bend, Prod.mk.injEq]
        grind }
    rfl ((convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
      (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
    (by change Continuous bend; unfold bend; fun_prop) (by
      change Continuous (fun p : ℝ × ℝ ↦
        (⟨(p.1 - p.2, max (min p.1 p.2) 0), le_max_right _ _⟩ : HalfPlane))
      fun_prop)
    ⟨(1, 1), mem_interior_iff_mem_nhds.mpr (by
      change Ici (0 : ℝ × ℝ) ∈ 𝓝 (1, 1)
      filter_upwards [continuous_fst.continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        continuous_snd.continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hx hy
      exact ⟨le_of_lt hx, le_of_lt hy⟩)⟩

private def line (t : ℝ) : HalfPlane := ⟨(t, 0), le_rfl⟩

private def includeQuadrant (p : HalfPlane) : HalfPlane := ⟨bend p, (bend_nonneg p).2⟩

private def shift (a : ℝ) : HalfPlane ≃ₜ HalfPlane where
  toFun p := ⟨(p.val.1 + a, p.val.2), p.property⟩
  invFun p := ⟨(p.val.1 - a, p.val.2), p.property⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem line_embedding :
    IsSmoothEmbedding 𝓘(ℝ, ℝ) quadrant 0 line := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun t ↦ ?_⟩,
    IsEmbedding.of_leftInverse (f := fun p : HalfPlane ↦ p.val.1)
      (fun _ ↦ rfl) (by fun_prop) (by unfold line; fun_prop)⟩
  -- Translate the point to the flat part of the horizontal ray.
  let a := 1 - t
  let φ := (Homeomorph.addRight a).toOpenPartialHomeomorph.restr (Ioi (-a))
  let ψ := (shift a).toOpenPartialHomeomorph
  refine IsImmersionAtOfComplement.mk_of_charts (.refl ℝ _) φ ψ ?_ (mem_univ _) ?_ ?_
    (fun _ _ ↦ mem_univ _) ?_
  · simp only [φ, OpenPartialHomeomorph.restr_source, isOpen_Ioi.interior_eq]
    exact ⟨mem_univ _, show -a < t by dsimp [a]; linarith⟩
  · rw [IsManifold.mem_maximalAtlas_iff, contDiffGroupoid_zero_eq]
    exact fun _ _ ↦ ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · rw [IsManifold.mem_maximalAtlas_iff, contDiffGroupoid_zero_eq]
    exact fun _ _ ↦ ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · rw [OpenPartialHomeomorph.extend_target_eq_image_source]
    rintro _ ⟨u, hu, rfl⟩
    rw [Function.comp_apply, Function.comp_apply, φ.extend_left_inv hu]
    have h : 0 ≤ u + a := by
      have : -a < u := interior_subset hu.2
      linarith
    change (max (u + a) 0 + 0, max (-(u + a)) 0 + 0) = (u + a, 0)
    rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, add_zero]

private theorem inclusion_embedding :
    IsSmoothEmbedding quadrant upper 0 includeQuadrant := by
  have hc : Continuous includeQuadrant := by unfold includeQuadrant bend; fun_prop
  refine ⟨⟨PUnit, inferInstance, inferInstance, fun p ↦ ?_⟩,
    IsEmbedding.of_comp hc continuous_subtype_val quadrant.isClosedEmbedding.isEmbedding⟩
  apply IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt hc.continuousAt (.prodUnique ..)
  intro y hy
  change quadrant (quadrant.symm y) = y
  apply quadrant.right_inv
  exact extChartAt_target_subset_range p hy

private theorem composite_not_embedding :
    ¬ IsSmoothEmbedding 𝓘(ℝ, ℝ) upper 0 (includeQuadrant ∘ line) := by
  intro h
  obtain ⟨F, _, _, hf⟩ := h.isImmersion
  obtain ⟨p⟩ := (hf 0).property
  obtain ⟨e, he⟩ := p.property
  let φ := p.domChart
  let ψ := p.codChart
  -- A linear coordinate vanishing at two different points vanishes everywhere.
  have coord (t : ℝ) (ht : t ∈ φ.source) :
      φ t * (e (1, 0)).2 = 0 ↔ max (-t) 0 = 0 := by
    have eq := he ((φ.extend 𝓘(ℝ, ℝ)).map_source (by rw [φ.extend_source]; exact ht))
    rw [Function.comp_apply, Function.comp_apply, φ.extend_left_inv ht] at eq
    change (ψ (includeQuadrant (line t))).val = e (φ t, 0) at eq
    rw [show (φ t, (0 : F)) = φ t • ((1 : ℝ), (0 : F)) by simp, map_smul] at eq
    have hb := boundary_iff ψ (includeQuadrant (line t)) (p.source_subset_preimage_source ht)
    rw [eq] at hb
    simpa [includeQuadrant, bend, line] using hb
  have h0 : (0 : ℝ) ∈ φ.source := p.mem_domChart_source
  have hs : φ.source ∈ 𝓝 0 := φ.open_source.mem_nhds h0
  obtain ⟨u, hu, hu0⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hs) (self_mem_nhdsWithin (s := Iio 0)))
  have hn : (e (1, 0)).2 ≠ 0 := by
    intro hz
    have : max (-u) 0 = 0 := (coord u hu).mp (by rw [hz, mul_zero])
    exact (ne_of_gt (lt_of_lt_of_le (neg_pos.mpr hu0) (le_max_left _ _))) this
  obtain ⟨v, hv, hv0⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hs) (self_mem_nhdsWithin (s := Ioi 0)))
  have heq (t : ℝ) (ht : t ∈ φ.source) (hpos : 0 ≤ t) : φ t = 0 :=
    (mul_eq_zero.mp ((coord t ht).mpr (max_eq_right (neg_nonpos.mpr hpos)))).resolve_right hn
  exact (ne_of_gt hv0) (φ.injOn hv h0 ((heq v hv (le_of_lt hv0)).trans (heq 0 h0 le_rfl).symm))

/-- With corners, even two embeddings between finite-dimensional models can compose
to a map that is not an embedding in the manifold sense at regularity zero. -/
public theorem smoothEmbedding_comp_counterexample :
    ∃ (J K : ModelWithCorners ℝ (ℝ × ℝ) HalfPlane) (f : ℝ → HalfPlane)
      (g : HalfPlane → HalfPlane), IsSmoothEmbedding 𝓘(ℝ, ℝ) J 0 f ∧
        IsSmoothEmbedding J K 0 g ∧ ¬ IsSmoothEmbedding 𝓘(ℝ, ℝ) K 0 (g ∘ f) :=
  ⟨quadrant, upper, line, includeQuadrant, line_embedding, inclusion_embedding,
    composite_not_embedding⟩

end Counterexample
