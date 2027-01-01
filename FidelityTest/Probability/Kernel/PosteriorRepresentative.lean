/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Counterexamples.CondCDF
import Counterexamples.CondExpKernelCocountable
import FidelityTest.Probability.Kernel.KernelCompProdDiagonal
import Mathlib.Probability.Kernel.Posterior

/-!
# Posterior representatives off the support of the data

With prior `δ₀` and datum `0`, changing the posterior away from zero preserves
reconstruction. The graph product can nevertheless fail to exist.

For the identity from the Borel reals to the countable-cocountable reals,
even the Markov posterior need not push forward to the identity kernel. The posterior
equals the diffuse prior almost everywhere, yet every forward row charges a data-null
singleton. The data measure algebra has two elements.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace PosteriorRepresentative

private abbrev prior := Measure.dirac (0 : ℝ)
private abbrev point := Kernel.const ℝ prior

private def offZero (ν : Measure ℝ) : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_singleton 0) point (Kernel.const ℝ ν)

private lemma at_zero (ν : Measure ℝ) : offZero ν 0 = prior := by
  simp [offZero, Kernel.piecewise_apply, point]

private lemma away (ν : Measure ℝ) {x : ℝ} (hx : x ≠ 0) : offZero ν x = ν := by
  simp [offZero, Kernel.piecewise_apply, hx]

private lemma point_mem {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] (h : κ 0 = prior) :
    point ∈ κ†prior := by
  apply mem_posterior_of_compProd_eq_of_isMarkovKernel
  ext s hs
  rw [show κ ∘ₘ prior = prior from (Measure.dirac_bind κ.measurable 0).trans h,
    Measure.dirac_compProd_apply hs,
    Kernel.const_apply, Measure.map_apply hs measurable_swap.aemeasurable,
    Measure.dirac_compProd_apply (measurable_swap hs), h]
  classical
  simp [prior, Measure.dirac_apply, Set.indicator_apply]

private lemma offZero_mem {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] (h : κ 0 = prior)
    (ν : Measure ℝ) : offZero ν ∈ κ†prior := by
  apply Kernel.AEClass.mem_of_eventuallyEq (point_mem h)
  rw [prior, Measure.dirac_bind κ.measurable, h, ae_dirac_eq]
  exact (at_zero ν).symm

-- The exceptional rows of both representatives may change at the same time.
example : offZero Measure.count ∘ₖ offZero 0 ∈ (point ∘ₖ point)†prior := by
  have h (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = prior) : offZero 0 ∈ point†μ := by
    subst μ
    exact offZero_mem (κ := point) rfl _
  exact comp_mem_posterior_comp (offZero_mem (κ := point) rfl _)
    (h (Measure.bind prior point point.aemeasurable) (Measure.dirac_bind point.measurable 0))

example {f : ℝ → ℝ → ℝ≥0∞} (hf : point.IsRNDeriv (Kernel.const ℝ (point ∘ₘ prior)) f) :
    ∀ᵐ x ∂(point ∘ₘ prior), offZero Measure.count x =
      prior.withDensity (fun ω ↦ f ω x) := by
  apply posterior_eq_withDensity hf (offZero_mem (κ := point) rfl _)
  rw [prior, Measure.dirac_bind point.measurable]
  exact Filter.Eventually.of_forall fun _ ↦ Measure.AbsolutelyContinuous.rfl

-- The ordinary representative has the kernel product as well.
example : (point ×ₖ Kernel.id) ∘ₘ point ∘ₘ prior = prior ⊗ₘ point :=
  posterior_prod_id_comp (point_mem (κ := point) rfl)

example : ∃ η : Kernel ℝ ℝ, η ∈ point†prior ∧
    (∀ x, (η x).HasCompProd
      (Kernel.sectR (Kernel.prodMkRight ℝ (Kernel.id : Kernel ℝ ℝ)) x)) ∧
    (∃ _ : (point ∘ₘ prior).HasCompProd η,
      Kernel.swap ℝ ℝ ∘ₘ (point ∘ₘ prior) ⊗ₘ η = prior ⊗ₘ point) ∧
    ¬ η.HasCompProd (Kernel.prodMkRight ℝ Kernel.id) := by
  obtain ⟨S, hS⟩ := KernelCompProdDiagonal.exists_nonBorel_real
  let T := S \ {0}
  have hT : ¬ MeasurableSet T := by
    intro hm
    apply hS
    by_cases h : (0 : ℝ) ∈ S
    · simpa only [T, insert_sdiff_singleton, insert_eq_of_mem h] using hm.insert 0
    · rwa [show T = S from sdiff_singleton_eq_self h] at hm
  let η := offZero (Measure.count.restrict T)
  have hη : η ∈ point†prior := offZero_mem rfl _
  have hd := hasCompProd_of_mem_posterior hη
  refine ⟨η, hη, fun x ↦ inferInstance, ⟨hd, swap_compProd_posterior hη⟩, ?_⟩
  intro h
  have : η.HasCompProd (Kernel.deterministic (Prod.fst : ℝ × ℝ → ℝ) measurable_fst) := h
  let P := η ×ₖ Kernel.id
  have heval (x : ℝ) : P x (diagonal ℝ) = 1 ↔ x ∈ insert 0 T := by
    have he : P x (diagonal ℝ) = η x {x} :=
      Kernel.compProd_deterministic_apply measurable_fst measurableSet_diagonal η x
    rw [he]
    by_cases hx : x = 0
    · subst x
      simp [η, at_zero, prior]
    rw [away _ hx, Measure.restrict_apply (measurableSet_singleton x)]
    by_cases ht : x ∈ T <;> simp [ht, hx]
  have hm : MeasurableSet (insert 0 T) := by
    rw [show insert 0 T = (fun x ↦ P x (diagonal ℝ)) ⁻¹' {1} from
      Set.ext fun x ↦ (heval x).symm]
    exact P.measurable_coe measurableSet_diagonal (measurableSet_singleton _)
  apply hT
  convert hm.diff (measurableSet_singleton 0) using 1
  ext x
  simp [T]

-- The identity pushforward remains valid a.e. even for an uncountable counting row.
example :
    let η := offZero Measure.count
    η ∈ (Kernel.id : Kernel ℝ ℝ)†prior ∧ ¬ IsSFiniteKernel η ∧
      Kernel.id ∘ₖ η =ᵐ[prior] Kernel.id ∧ Kernel.id ∘ₖ η ≠ Kernel.id := by
  intro η
  have hη : η ∈ (Kernel.id : Kernel ℝ ℝ)†prior := offZero_mem (Kernel.id_apply 0) _
  have hn : ¬ IsSFiniteKernel η := by
    intro h
    apply Counterexample.CondCDF.not_sFinite_count
    rw [← away Measure.count (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact IsSFiniteKernel.sFinite (κ := η) 1
  refine ⟨hη, hn, ?_, ?_⟩
  · simpa only [Measure.map_id, Kernel.id] using deterministic_comp_posterior measurable_id hη
  · rw [Kernel.id_comp]
    exact fun h ↦ hn (h.symm ▸ inferInstanceAs (IsSFiniteKernel (Kernel.id : Kernel ℝ ℝ)))

section Cocountable

open Counterexample.CondExpKernelCocountable

private abbrev uniform : Measure ℝ := volume.restrict (Icc 0 1)

local instance : IsProbabilityMeasure uniform :=
  ⟨by simp [uniform, Real.volume_Icc]⟩

private def observe : ℝ → CountableCocountable := fun x ↦ x

private lemma measurable_observe : Measurable observe := by
  intro s hs
  rcases Counterexample.CondExpKernelCocountable.measurableSet_iff.1 hs with h | h
  · exact (show (observe ⁻¹' s).Countable from h).measurableSet
  · exact (show (observe ⁻¹' s)ᶜ.Countable from h).measurableSet.of_compl

private abbrev forward := Kernel.deterministic observe measurable_observe

private abbrev independent := Kernel.const CountableCocountable uniform

private abbrev dataLaw := forward ∘ₘ uniform

local instance : MeasurableSingletonClass CountableCocountable where
  measurableSet_singleton a :=
    Counterexample.CondExpKernelCocountable.measurableSet_iff.mpr (.inl (countable_singleton a))

private lemma dataLaw_null {s : Set CountableCocountable} (hs : s.Countable) :
    dataLaw s = 0 := by
  change (Kernel.deterministic observe measurable_observe ∘ₘ uniform) s = 0
  rw [Measure.deterministic_comp_eq_map,
    Measure.map_apply hs.measurableSet measurable_observe.aemeasurable]
  exact (show (observe ⁻¹' s).Countable from hs).measure_zero uniform

private lemma null_or_conull {s : Set CountableCocountable} (hs : MeasurableSet s) :
    dataLaw s = 0 ∨ dataLaw sᶜ = 0 :=
  (Counterexample.CondExpKernelCocountable.measurableSet_iff.mp hs).imp dataLaw_null dataLaw_null

-- The measure algebra is generated modulo null sets by the empty family.
example {s : Set CountableCocountable} (hs : MeasurableSet s) :
    s =ᵐ[dataLaw] ∅ ∨ s =ᵐ[dataLaw] univ := by
  rcases null_or_conull hs with h | h
  · exact .inl (ae_eq_empty.mpr h)
  · exact .inr (ae_eq_univ.mpr h)

-- Countable generation together with measurable singletons would force a conull singleton.
example : ¬ SigmaAlgebra.CountableOrCountablyGenerated ℝ CountableCocountable := by
  intro h
  rcases h.countableOrCountablyGenerated with hc | hg
  · exact Cardinal.not_countable_real Set.countable_univ
  obtain ⟨s, hs, hm⟩ := Filter.exists_subsingleton_mem_of_forall_separating
    (l := ae dataLaw) MeasurableSet fun t ht ↦ by
      rcases null_or_conull ht with h0 | h1
      · exact .inr (compl_mem_ae_iff.mpr h0)
      · exact .inl (mem_ae_iff.mpr h1)
  exact zero_ne_one ((dataLaw_null hs.countable).symm.trans
    ((mem_ae_iff_prob_eq_one hs.countable.measurableSet).mp hm))

-- Every observable event has probability zero or one, so the posterior stays uniform.
private lemma independent_mem : independent ∈ forward†uniform := by
  apply mem_posterior_of_compProd_eq_of_isMarkovKernel
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (hA.prod hB)
    measurable_swap.aemeasurable, preimage_swap_prod, Measure.compProd_deterministic,
    Measure.map_apply (hB.prod hA) (measurable_id'.prodMk measurable_observe).aemeasurable]
  simp only [independent, Kernel.const_apply, setLIntegral_const, forward,
    Measure.deterministic_comp_eq_map, Measure.map_apply hA measurable_observe.aemeasurable]
  change uniform B * uniform (observe ⁻¹' A) = uniform (B ∩ observe ⁻¹' A)
  rcases Counterexample.CondExpKernelCocountable.measurableSet_iff.1 hA with h | h
  · have hz := (show (observe ⁻¹' A).Countable from h).measure_zero uniform
    rw [hz, mul_zero, measure_mono_null inter_subset_right hz]
  · have hz := (show (observe ⁻¹' A)ᶜ.Countable from h).measure_zero uniform
    rw [(prob_compl_eq_zero_iff (measurable_observe hA)).1 hz, mul_one, measure_inter_conull hz]

-- Every posterior representative agrees almost everywhere with the constant prior.
example (η : Kernel CountableCocountable ℝ) (hη : η ∈ forward†uniform) :
    ∀ᵐ b ∂dataLaw, η b = uniform :=
  Kernel.AEClass.eventuallyEq_of_mem hη independent_mem

private lemma row_not_ac (a : ℝ) : ¬ forward a ≪ dataLaw := by
  intro h
  have h0 := h (dataLaw_null (countable_singleton (observe a)))
  simp [forward, Kernel.deterministic_apply] at h0

-- Countable generation modulo data-null events cannot ensure posterior domination
-- transfers to the forward rows. The exceptional singleton depends on the prior point.
example : independent ∈ forward†uniform ∧
    (∀ᵐ b ∂dataLaw, independent b ≪ uniform) ∧
    (∀ a, ¬ forward a ≪ dataLaw) ∧ ¬ (∀ᵐ a ∂uniform, forward a ≪ dataLaw) := by
  refine ⟨independent_mem, ae_of_all _ fun _ ↦ Measure.AbsolutelyContinuous.rfl, row_not_ac, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := h.exists
  exact row_not_ac a ha

example : independent ∈ forward†uniform ∧
    ¬ (forward ∘ₖ independent =ᵐ[forward ∘ₘ uniform] Kernel.id) := by
  refine ⟨independent_mem, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.exists
  have hs := measurableSet_singleton x
  have hone : (forward ∘ₖ independent) x {x} = 1 := by
    rw [hx, Kernel.id_apply]
    exact Measure.dirac_apply_of_mem rfl
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply' _ _ hs measurable_observe,
    Kernel.const_apply] at hone
  exact zero_ne_one ((measure_singleton (μ := uniform) (show ℝ from x)).symm.trans hone)

-- A measurable graph would have mass one by the original model and zero by reconstruction.
example : ¬ MeasurableSet {p : CountableCocountable × ℝ | p.1 = observe p.2} := by
  intro h
  have he := congrArg (fun ρ : Measure (CountableCocountable × ℝ) ↦
    ρ {p | p.1 = observe p.2}) (compProd_posterior_eq_map_swap independent_mem)
  rw [Measure.compProd_apply h, Measure.map_apply h measurable_swap.aemeasurable,
    Measure.compProd_deterministic, Measure.map_apply (measurable_swap h)
      (measurable_id'.prodMk measurable_observe).aemeasurable] at he
  have hz (x : CountableCocountable) :
      independent x (Prod.mk x ⁻¹' {p | p.1 = observe p.2}) = 0 := by
    change uniform {y : ℝ | (show ℝ from x) = y} = 0
    rw [show {y : ℝ | (show ℝ from x) = y} = {(show ℝ from x)} from
      Set.ext fun _ ↦ eq_comm, measure_singleton]
  simp_rw [hz, lintegral_zero] at he
  have hone : uniform Set.univ = 0 := by
    convert he.symm using 2
    ext x
    simp
  exact one_ne_zero (measure_univ.symm.trans hone)

end Cocountable

end PosteriorRepresentative
