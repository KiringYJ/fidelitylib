/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Convex.Cone.Open
import Mathlib.Analysis.Real.Pi.Chudnovsky
import Mathlib.CategoryTheory.Limits.Constructions.Countable
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Computability.TuringMachine.Composition
import Mathlib.Data.EReal.RecENNReal
import Mathlib.Geometry.Euclidean.Volume.Hausdorff
import Mathlib.Geometry.Manifold.PoincareConjecture
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Order.KrullDimension.LinearOrder
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.EdgeCount
import Mathlib.Probability.Distributions.BinomialVariance
import Mathlib.RingTheory.Congruence.Equiv
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.SimpleModule.Semilinear
import Mathlib.RingTheory.Jacobson.SemiprimaryOpposite
import Mathlib.Util.ProofStatus

/-! # Proof admission and unresolved dependencies across subject modules -/

open Lean Elab Command CategoryTheory.Limits.IsCofiltered

set_option maxHeartbeats 0 in
run_cmd do
  let proved := #[
    ``ConvexCone.isOpen_hull,
    ``preorder_of_cofiltered,
    ``preorder_of_cofiltered_countable,
    ``hasCofilteredCountableLimits_of_hasSequentialLimits,
    ``hasCountableLimits_of_hasFiniteLimits_and_hasSequentialLimits,
    ``hasCountableColimits_of_hasFiniteColimits_and_hasSequentialColimits,
    ``EReal.recENNReal_neg_coe_ennreal,
    ``Manifold.IsSmoothEmbedding.comp,
    ``Manifold.Diffeomorph.isSmoothEmbedding,
    ``MulAction.IsPreprimitive.is_two_pretransitive',
    ``is_two_preprimitive_strong_jordan,
    ``Order.height_of_linearOrder,
    ``Order.coheight_of_linearOrder,
    ``SimpleGraph.binomialRandom_map_ncard_edgeSet_singleton,
    ``ProbabilityTheory.variance_of_hasLaw_binomial,
    ``RingCon.comap_ringConGen_equiv,
    ``MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ``LinearMap.isSemisimpleModule_of_injective,
    ``LinearMap.isSemisimpleModule_of_surjective,
    ``IsSemiprimaryRing.mulOpposite,
    ``isSemiprimaryRing_mulOpposite_iff,
    ``IsArtinianRing.isNoetherianRing_iff_isArtinianRing_mulOpposite]
  let pending := #[
    ``chudnovskySum_eq_pi_inv,
    ``SimpleGraph.conway_99,
    ``Turing.TM2ComputableInPolyTime.comp,
    ``MeasureTheory.Measure.addHaarScalarFactor_hausdorffMeasure_eq,
    ``ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere,
    ``SimplyConnectedSpace.nonempty_homeomorph_sphere_three,
    ``SimplyConnectedSpace.nonempty_sdiffeomorph_sphere_three,
    ``exists_homeomorph_isEmpty_diffeomorph_sphere_seven,
    ``exists_open_nonempty_homeomorph_isEmpty_diffeomorph_euclideanSpace_four,
    ``Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem,
    ``Algebra.FormallySmooth.of_formallySmooth_tensorProduct_of_faithfullyFlat]
  let env ← getEnv
  let roots := openTheorems env
  liftCoreM do
    auditProofs (proved ++ pending)
    for name in proved do
      unless (env.find? name).any (·.isTheorem) && !(← collectAxioms name).contains ``sorryAx do
        throwError "{name} must have an independent proof"
    for name in pending do
      unless roots.contains name do throwError "expected an unproved theorem at {name}"
    for name in [``is_two_preprimitive_strong_jordan,
        ``Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat] do
      unless (← name.unresolvedDependencies roots).isEmpty do
        throwError "unexpected dependency on an open result in {name}"

open MulAction SubMulAction Subgroup

-- The weaker cardinal bound lets the complement be a singleton.
example :
    let G := Equiv.Perm (Fin 2)
    let s : Set (Fin 2) := {0}
    IsPreprimitive G (Fin 2) ∧ Nat.card s = 0 + 1 ∧ 0 + 1 < Nat.card (Fin 2) ∧
      IsPretransitive (fixingSubgroup G s) (ofFixingSubgroup G s) ∧
      ¬ IsMultiplyPretransitive (normalClosure (fixingSubgroup G s : Set G)) (Fin 2) 2 := by
  intro G s
  refine ⟨IsPreprimitive.of_prime_card (by simp [Nat.prime_two]), by simp [s], by simp, ?_, ?_⟩
  · constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨1, ?_⟩
    rw [one_smul, Subtype.ext_iff]
    change x ≠ 0 at hx
    change y ≠ 0 at hy
    change x = y
    omega
  · have h : fixingSubgroup G s ≤ ⊥ := by
      intro g hg
      have hg0 : g 0 = 0 := (mem_fixingSubgroup_iff G).mp hg 0 (by simp [s])
      change g = 1
      ext1 x
      change g x = x
      by_cases hx : x = 0
      · exact hx ▸ hg0
      have : g x ≠ 0 := fun he ↦ hx (g.injective (he.trans hg0.symm))
      omega
    have he : normalClosure (fixingSubgroup G s : Set G) = ⊥ :=
      le_bot_iff.mp (normalClosure_le_normal h)
    rw [he, is_two_pretransitive_iff]
    intro ht
    obtain ⟨g, hg, _⟩ := ht (a := 0) (b := 1) (c := 1) (d := 0) (by decide) (by decide)
    have : (g : G) = 1 := g.property
    simp [subgroup_smul_def, this] at hg
