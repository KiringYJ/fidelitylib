/-
Copyright (c) 2025 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Algebra.Group.Extension

/-!
# Haar measures on group extensions

In this file, if `1 → A → B → C → 1` is a short exact sequence of topological groups,
we construct a Haar measure on `B` from Haar measures on `A` and `C`.

## Main definitions

* `TopologicalGroup.IsSES.inducedMeasure`: The Haar measure on `B` induced by Haar measures
  on `A` and `C`.

## Main results

* `TopologicalGroup.IsSES.isHaarMeasure_inducedMeasure`: `inducedMeasure` is a Haar measure.
* `TopologicalGroup.IsSES.inducedMeasure_lt_of_injOn`: If `ψ` is injective on an open set `U`,
  then the induced measure on `U` is bounded by `μC Set.univ * μA {1}` (possibly infinite).

-/

@[expose] public section

open MeasureTheory Measure

open scoped Pointwise

namespace TopologicalGroup.IsSES

variable {A B C E : Type*} [Group A] [Group B] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ)
  [IsTopologicalGroup A] [IsTopologicalGroup B] [NormedAddCommGroup E]

/-- If `φ : A →* B` and `ψ : B →* C` define a short exact sequence of topological groups, then we
can pull back a continuous compactly supported function `f` on `B` along `φ` to the continuous
compactly supported function `a ↦ f (b * φ a)` on `A`. -/
@[to_additive /-- If `φ : A →+ B` and `ψ : B →+ C` define a short exact sequence of additive
topological groups, then we can pull back a continuous compactly supported function `f` on `B` along
`φ` to the continuous compactly supported function `a ↦ f (b + φ a)` on `A`. -/]
noncomputable abbrev pullback (f : CompactlySupportedContinuousMap B E) (b : B) :
    CompactlySupportedContinuousMap A E :=
  f.pullback_monoidHom H.isClosedEmbedding b

@[to_additive]
theorem pullback_def (f : CompactlySupportedContinuousMap B E) (b : B) (a : A) :
    pullback H f b a = f (b * φ a) :=
  f.pullback_monoidHom_def H.isClosedEmbedding b a

variable [SigmaAlgebra A] [BorelSpace A] (μA : Measure A) [hμA : IsHaarMeasure μA]
  [NormedSpace ℝ E]

/-- To push forward one compactly supported function it suffices to have a target
integral over every fiber. -/
@[to_additive /-- For every `b : B`, the function `a ↦ f (b + φ a)` has a Bochner integral
with respect to `μA` in the target space `E`. -/]
def HasFiberIntegrals (f : CompactlySupportedContinuousMap B E) : Prop :=
  ∀ b, BochnerIntegralExists (H.pullback f b) μA

@[to_additive]
theorem integral_pullback_invFun_apply (f : CompactlySupportedContinuousMap B E)
    (hI : H.HasFiberIntegrals μA f) (b : B) :
    integral μA (H.pullback f (Function.invFun ψ (ψ b))) (hI _) =
      integral μA (H.pullback f b) (hI b) := by
  have h : ψ ((Function.invFun ψ (ψ b))⁻¹ * b) = 1 := by simp [Function.apply_invFun_apply]
  rw [← ψ.mem_ker, H.mulExact.monoidHom_ker_eq] at h
  obtain ⟨a, ha⟩ := h
  have hi := HasBochnerIntegral.of_invariant (fun x ↦ a * x) (measurable_const_mul a)
    (map_mul_left_eq_self μA a (measurable_const_mul a)) (hasBochnerIntegral_integral
      (hI (Function.invFun ψ (ψ b))))
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  exact hi.congr (ae_of_all _ fun x ↦ by simp [pullback_def, ha, mul_assoc])

@[to_additive]
theorem hasFiberIntegrals_of_complete [CompleteSpace E] (f : CompactlySupportedContinuousMap B E) :
    H.HasFiberIntegrals μA f :=
  fun _ ↦ (H.pullback f _).integrable.bochnerIntegralExists

variable [IsTopologicalGroup C] [LocallyCompactSpace B]

/-- If `φ : A →* B` and `ψ : B →* C` define a short exact sequence of topological groups, then we
can push forward a continuous compactly supported function on `B` to a continuous compactly
supported function on `C` by integrating over `A`. -/
@[to_additive /-- If `φ : A →+ B` and `ψ : B →+ C` define a short exact sequence of additive
topological groups, then we can push forward a continuous compactly supported function on `B` to a
continuous compactly supported function on `C` by integrating over `A`. -/]
noncomputable def pushforwardOf (f : CompactlySupportedContinuousMap B E)
    (hI : H.HasFiberIntegrals μA f) : CompactlySupportedContinuousMap C E :=
  { toFun := fun c ↦ integral μA (H.pullback f (Function.invFun ψ c)) (hI _)
    hasCompactSupport' := by
      obtain ⟨K, hK, hf⟩ := exists_compact_iff_hasCompactSupport.mpr f.hasCompactSupport
      refine exists_compact_iff_hasCompactSupport.mp
        ⟨ψ '' K, hK.image H.isOpenQuotientMap.continuous, fun x hx ↦ ?_⟩
      suffices ∀ a : A, f (Function.invFun ψ x * φ a) = 0 by
        apply (integral_eq_iff_hasBochnerIntegral _).mpr
        exact HasBochnerIntegral.zero.congr (ae_of_all _ fun a ↦ (this a).symm)
      refine fun a ↦ hf _ (mt (Set.mem_image_of_mem ψ) ?_)
      rwa [map_mul, Function.rightInverse_invFun H.isOpenQuotientMap.surjective,
        H.mulExact.apply_apply_eq_one, mul_one]
    continuous_toFun := by
      let := IsTopologicalGroup.rightUniformSpace B
      simp_rw [← H.isOpenQuotientMap.continuous_comp_iff, Function.comp_def,
        integral_pullback_invFun_apply H μA f hI, Metric.continuous_iff']
      intro b ε hε
      obtain ⟨U₀, hU₀, hb⟩ := exists_compact_mem_nhds b
      obtain ⟨K, hK, hf₀⟩ := exists_compact_iff_hasCompactSupport.mpr f.hasCompactSupport
      let S : Set A := φ ⁻¹' (U₀⁻¹ * K)
      have hSc : IsCompact S := H.isClosedEmbedding.isCompact_preimage (hU₀.inv.mul hK)
      obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ENNReal.ofReal δ * μA S < ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_toReal hSc.measure_ne_top, ← measureReal_def]
        by_cases hS' : μA.real S = 0
        · simp [hS', hε, exists_gt]
        · refine ⟨ε / 2 / μA.real S, by positivity, ?_⟩
          rwa [← ENNReal.ofReal_mul' measureReal_nonneg, ENNReal.ofReal_lt_ofReal_iff hε,
            div_mul_cancel₀, half_lt_self_iff]
      have hS {x} (hx : x ∈ U₀) {y} (hy : y ∉ S) : H.pullback f x y = 0 := by
        contrapose! hy
        exact Set.mem_mul.mpr ⟨x⁻¹, Set.inv_mem_inv.mpr hx, x * φ y,
          not_imp_comm.mp (hf₀ (x * φ y)) hy, inv_mul_cancel_left x (φ y)⟩
      have ha := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
      rw [uniformContinuous_iff_eventually] at ha
      obtain ⟨U, hU, hf⟩ := ha _ (Metric.dist_mem_uniformity hδ0)
      refine Filter.mem_of_superset (Filter.inter_mem
        (mul_singleton_mem_nhds_of_nhds_one b (inv_mem_nhds_one B hU)) hb) ?_
      rintro - ⟨⟨t, ht, b, rfl, -, rfl⟩, htb⟩
      have h (a) (ha : a ∈ S) : edist (H.pullback f (t * b) a) (H.pullback f b a) ≤ .ofReal δ := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (@hf ⟨t * b * φ a, b * φ a⟩ (by simpa)).le
      grw [Set.mem_ofPred_eq, dist_integral_le_lintegral_edist (hI (t * b))
        (hI b), ← setLIntegral_eq_of_support_subset]
      · refine ENNReal.toReal_lt_of_lt_ofReal ((setLIntegral_mono measurable_const h).trans_lt ?_)
        rwa [lintegral_const, restrict_apply_univ]
      · intro y hy
        contrapose hy
        rw [Function.notMem_support, hS htb hy, hS (mem_of_mem_nhds hb) hy, edist_self] }

/-- The domain of the linear pushforward consists of the functions whose fiber
integrals all belong to the chosen target. -/
@[to_additive /-- The submodule of compactly supported continuous functions on `B` whose
integrals over all cosets of `φ(A)` belong to `E`. -/]
noncomputable def pushforwardDomain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (CompactlySupportedContinuousMap B E) where
  carrier := {f | H.HasFiberIntegrals μA f}
  zero_mem' _ := HasBochnerIntegral.zero.bochnerIntegralExists
  add_mem' hf hg b := (hf b).add (hg b)
  smul_mem' r _ hf b := (hf b).smul r

/-- The linear pushforward on the submodule of functions with target-valued fiber integrals. -/
@[to_additive /-- The linear pushforward to `C` obtained by integrating over each coset
of `φ(A)`, on the submodule where these integrals exist in `E`. -/]
noncomputable def pushforwardOn :
    H.pushforwardDomain μA E →ₗ[ℝ] CompactlySupportedContinuousMap C E where
  toFun f := H.pushforwardOf μA f.val f.property
  map_add' f g := by
    ext c
    exact integral_add (f.property (Function.invFun ψ c)) (g.property (Function.invFun ψ c))
  map_smul' r f := by
    ext c
    exact integral_smul r (H.pullback f.val (Function.invFun ψ c))
      (f.property (Function.invFun ψ c))

/-- The linear pushforward on the whole function space when the target is complete. -/
@[to_additive /-- When `E` is complete, integrating over the fibers of `ψ` gives a linear
pushforward on all compactly supported continuous functions from `B` to `E`. -/]
noncomputable def pushforward [CompleteSpace E] :
    CompactlySupportedContinuousMap B E →ₗ[ℝ] CompactlySupportedContinuousMap C E :=
  (H.pushforwardOn μA).comp (LinearMap.id.codRestrict _
    (fun f ↦ H.hasFiberIntegrals_of_complete μA f))

@[to_additive]
theorem pushforward_def [CompleteSpace E] (f : CompactlySupportedContinuousMap B E) (c : C) :
    pushforward H μA f c = integral μA (H.pullback f (Function.invFun ψ c))
      ((H.pullback f _).integrable.bochnerIntegralExists) :=
  rfl

@[to_additive]
theorem pushforward_apply_apply [CompleteSpace E]
    (f : CompactlySupportedContinuousMap B E) (b : B) :
    pushforward H μA f (ψ b) =
      integral μA (H.pullback f b) (H.pullback f b).integrable.bochnerIntegralExists :=
  integral_pullback_invFun_apply H μA f (H.hasFiberIntegrals_of_complete μA f) b

@[to_additive]
theorem pushforward_mono {f g : CompactlySupportedContinuousMap B ℝ} (h : f ≤ g) :
    pushforward H μA f ≤ pushforward H μA g :=
  fun c ↦ integral_mono (H.hasFiberIntegrals_of_complete μA f (Function.invFun ψ c))
    (H.hasFiberIntegrals_of_complete μA g (Function.invFun ψ c)) (fun _ ↦ h _)

variable [SigmaAlgebra C] [BorelSpace C] (μC : Measure C) [hμC : IsHaarMeasure μC]

/-- Integrating in stages requires a target value for the pushforward as well as the fibers. -/
@[to_additive /-- The submodule of functions with fiber integrals in `E` whose pushforward
also has a Bochner integral in `E` with respect to `μC`. -/]
noncomputable def integrateDomain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (H.pushforwardDomain μA E) where
  carrier := {f | BochnerIntegralExists (H.pushforwardOn μA f) μC}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, CompactlySupportedContinuousMap.coe_zero]
    exact HasBochnerIntegral.zero.bochnerIntegralExists
  add_mem' := by
    intro f g hf hg
    change BochnerIntegralExists (H.pushforwardOn μA (f + g)) μC
    rw [map_add]
    exact BochnerIntegralExists.add hf hg
  smul_mem' := by
    intro r f hf
    change BochnerIntegralExists (H.pushforwardOn μA (r • f)) μC
    rw [map_smul]
    exact BochnerIntegralExists.smul hf r

/-- The linear integral on the domain where both integrations have values in the target. -/
@[to_additive /-- The linear map obtained by integrating first over the fibers of `ψ` and
then over `C`, on the submodule where both integrals exist in `E`. -/]
noncomputable def integrateOn : H.integrateDomain μA μC E →ₗ[ℝ] E where
  toFun f := integral μC (H.pushforwardOn μA f.val) f.property
  map_add' f g := by
    apply (integral_eq_iff_hasBochnerIntegral _).mpr
    change HasBochnerIntegral (H.pushforwardOn μA (f.val + g.val)) _ μC
    rw [map_add]
    exact (hasBochnerIntegral_integral f.property).add (hasBochnerIntegral_integral g.property)
  map_smul' r f := by
    apply (integral_eq_iff_hasBochnerIntegral _).mpr
    change HasBochnerIntegral (H.pushforwardOn μA (r • f.val)) _ μC
    rw [map_smul]
    exact (hasBochnerIntegral_integral f.property).smul r

/-- If `φ : A →* B` and `ψ : B →* C` define a short exact sequence of topological groups, then we
can integrate a continuous compactly supported function on `B` by integrating over `A` and `C`. -/
@[to_additive /-- If `φ : A →+ B` and `ψ : B →+ C` define a short exact sequence of additive
topological groups, then we can integrate a continuous compactly supported function on `B` by
integrating over `A` and `C`. -/]
noncomputable def integrate [CompleteSpace E] : CompactlySupportedContinuousMap B E →ₗ[ℝ] E :=
  (H.integrateOn μA μC).comp
    ((LinearMap.id.codRestrict (H.pushforwardDomain μA E)
      (fun f ↦ H.hasFiberIntegrals_of_complete μA f)).codRestrict _
        fun f ↦ (H.pushforward μA f).integrable.bochnerIntegralExists)

@[to_additive]
theorem integrate_apply [CompleteSpace E] (f : CompactlySupportedContinuousMap B E) :
    H.integrate μA μC f =
      integral μC (H.pushforward μA f) (H.pushforward μA f).integrable.bochnerIntegralExists :=
  rfl

@[to_additive]
theorem integrate_mono {f g : CompactlySupportedContinuousMap B ℝ} (h : f ≤ g) :
    integrate H μA μC f ≤ integrate H μA μC g :=
  integral_mono (H.pushforward μA f).integrable.bochnerIntegralExists
    (H.pushforward μA g).integrable.bochnerIntegralExists (pushforward_mono H μA h)

variable [T2Space B] [SigmaAlgebra B] [BorelSpace B]

/-- If `φ : A →* B` and `ψ : B →* C` define a short exact sequence of topological groups, then we
can define a Haar measure on `B` induced by the Haar measures on `A` and `C`. -/
@[to_additive /-- If `φ : A →+ B` and `ψ : B →+ C` define a short exact sequence of additive
topological groups, then we can define a Haar measure on `B` induced by the Haar measures on `A`
and `C`. -/]
noncomputable def inducedMeasure : Measure B :=
  RealRMK.rieszMeasure ⟨integrate H μA μC, fun _ _ ↦ integrate_mono H μA μC⟩

@[to_additive]
instance inducedMeasure_regular : (inducedMeasure H μA μC).Regular :=
  RealRMK.regular_rieszMeasure _

@[to_additive]
theorem integral_inducedMeasure (f : CompactlySupportedContinuousMap B ℝ) :
    integral (inducedMeasure H μA μC) f f.integrable.bochnerIntegralExists =
      integrate H μA μC f := by
  apply RealRMK.integral_rieszMeasure

@[to_additive]
instance isHaarMeasure_inducedMeasure : IsHaarMeasure (inducedMeasure H μA μC) where
  lt_top_of_isCompact K hK := by
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ K.subset_univ
    exact lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one (f := ⟨f, hf2⟩) _
      (fun x ↦ (hf4 x).1) hK (fun x hx ↦ hf1 hx)) ENNReal.ofReal_lt_top
  map_mul_left_eq_self b _ := by
    have : ((inducedMeasure H μA μC).map (b * ·) (by fun_prop)).Regular :=
      Regular.map (Homeomorph.mulLeft b)
    refine ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let u := f.comp (Homeomorph.mulLeft b).toCocompactMap
    apply (integral_eq_iff_hasBochnerIntegral _).mpr
    apply (hasBochnerIntegral_map_iff (measurable_const_mul b).aemeasurable
      f.continuous.aestronglyMeasurable).mpr
    change HasBochnerIntegral u _ (H.inducedMeasure μA μC)
    apply (integral_eq_iff_hasBochnerIntegral u.integrable.bochnerIntegralExists).mp
    rw [integral_inducedMeasure, integral_inducedMeasure, integrate_apply, integrate_apply]
    rw [← integral_mul_left_eq_self (H.pushforward μA u) (ψ b)⁻¹
      (H.pushforward μA u).integrable.bochnerIntegralExists]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_) _
    obtain ⟨b', rfl⟩ := H.isOpenQuotientMap.surjective c
    rw [← map_inv, ← map_mul, pushforward_apply_apply, pushforward_apply_apply]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_) _
    simp [u, pullback_def, mul_assoc]
  open_pos U hU := by
    rintro ⟨b, hb⟩
    obtain ⟨K, hK, hb, hKU⟩ := exists_compact_subset hU hb
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    have hf0 : 0 ≤ H.pushforward μA ⟨f, hf2⟩ := by
      rw [← map_zero (H.pushforward μA)]
      apply pushforward_mono
      exact fun x ↦ (hf4 x).1
    grw [← pos_iff_ne_zero, inducedMeasure,
      ← RealRMK.le_rieszMeasure_tsupport_subset (f := ⟨f, hf2⟩) _ hf4 hf3, ENNReal.ofReal_pos]
    suffices (0 : ℝ) < pushforward H μA ⟨f, hf2⟩ (ψ b) from
      (pushforward H μA ⟨f, hf2⟩).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (pushforward H μA ⟨f, hf2⟩).hasCompactSupport hf0 this.ne'
    have : (Function.invFun ψ (ψ b))⁻¹ * b ∈ φ.range := by
      simp [← H.mulExact.monoidHom_ker_eq, Function.apply_invFun_apply]
    obtain ⟨a, ha⟩ := this
    replace ha : f (Function.invFun ψ (ψ b) * φ a) ≠ 0 := by simp [ha, hf1 (interior_subset hb)]
    exact (pullback H ⟨f, hf2⟩ _).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (pullback H ⟨f, hf2⟩ _).hasCompactSupport (fun x ↦ (hf4 _).1) ha

set_option backward.isDefEq.respectTransparency.types false in
/-- If `φ : A →* B` and `ψ : B →* C` define a short exact sequence of topological groups, and if
`ψ` is injective on an open set `U`, then the induced measure on `U` is bounded above by
`μC Set.univ * μA {1}` (possibly infinite). -/
@[to_additive /-- If `φ : A →+ B` and `ψ : B →+ C` define a short exact sequence of additive
topological groups, and if `ψ` is injective on an open set `U`, then the induced measure on `U` is
bounded above by `μC Set.univ * μA {1}` (possibly infinite). -/]
theorem inducedMeasure_lt_of_injOn {U : Set B} (hU : IsOpen U) [DiscreteTopology A]
    (h : U.InjOn ψ) :
    inducedMeasure H μA μC U ≤ μC Set.univ * μA {1} := by
  contrapose! h
  have ho : 0 < μA {1} := (isOpen_discrete {1}).measure_pos _ (Set.singleton_nonempty 1)
  have ht : μA {1} < ⊤ := isCompact_singleton.measure_lt_top
  obtain ⟨K, hKU, hK, h⟩ := Regular.innerRegular hU _ h
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  replace h : μC Set.univ * μA {1} < ENNReal.ofReal (H.integrate μA μC ⟨f, hf2⟩) :=
    lt_of_lt_of_le h ((RealRMK.rieszMeasure_le_of_eq_one (f := ⟨f, hf2⟩) _ (fun x ↦ (hf4 x).1)
      hK (fun x hx ↦ hf1 hx)))
  obtain ⟨c, hc⟩ : ∃ c : C, (μA {1}).toReal < pushforward H μA ⟨f, hf2⟩ c := by
    contrapose! h
    rcases eq_top_or_lt_top (μC Set.univ) with hC | hC
    · simp [hC, ENNReal.top_mul ho.ne']
    · have : IsFiniteMeasure μC := ⟨hC⟩
      rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_lt_top hC ht).ne, ENNReal.toReal_mul,
        ← Measure.real_def, ← smul_eq_mul, ← integral_const]
      exact integral_mono (H.pushforward μA ⟨f, hf2⟩).integrable.bochnerIntegralExists
        (integrable_const _).bochnerIntegralExists h
  contrapose! hc
  obtain ⟨b, rfl⟩ := H.isOpenQuotientMap.surjective c
  rw [pushforward_apply_apply]
  let p := H.pullback ⟨f, hf2⟩ b
  have hi : Integrable p μA := p.integrable
  have hr := (hasBochnerIntegral_integral hi.bochnerIntegralExists).restrict_of_ae_compl_eq_zero
    (s := Function.support p) (ae_of_all _ fun _ hx ↦ Function.notMem_support.mp hx)
  have key : (Function.support p).Subsingleton := by
    intro a ha b hb
    simpa [H.isClosedEmbedding.injective.eq_iff] using hc (hf3 (subset_tsupport _ ha))
      (hf3 (subset_tsupport _ hb)) (by simp [H.mulExact.apply_apply_eq_one])
  obtain h | ⟨a, ha⟩ := key.eq_empty_or_singleton
  · rw [h] at hr
    rw [show integral μA p hi.bochnerIntegralExists = 0 from hr.unique HasBochnerIntegral.empty]
    positivity
  · rw [ha] at hr
    have hval := hr.unique (HasBochnerIntegral.singleton p a isCompact_singleton.measure_ne_top)
    rw [hval, real_def, haar_singleton, smul_eq_mul, mul_le_iff_le_one_right]
    · exact (hf4 _).2
    · exact ENNReal.toReal_pos ho.ne' ht.ne

end TopologicalGroup.IsSES
