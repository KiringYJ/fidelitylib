/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import FidelityTest.Probability.Kernel.KernelCompProdDiagonal
import Mathlib.Probability.Independence.ConditionalKernel

/-!
# Conditional representatives with no measurable kernel product

A change on a null set can destroy parameter measurability even when every row product
exists. A separate example shows that the inner product can exist while adjoining the
conditioning variable fails.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace ConditionalProductDomain

private lemma exists_bad_set :
    ∃ T : Set ℝ, 0 ∉ T ∧ ¬ MeasurableSet T ∧ ¬ MeasurableSet (insert 0 T) := by
  obtain ⟨U, hU⟩ := KernelCompProdDiagonal.exists_nonBorel_real
  let T := U \ {0}
  have h0 : (0 : ℝ) ∉ T := by simp [T]
  have hT : ¬ MeasurableSet T := by
    intro h
    apply hU
    by_cases h' : (0 : ℝ) ∈ U
    · rw [show U = insert 0 T by unfold T; grind]
      exact h.insert _
    · rwa [show T = U by unfold T; grind] at h
  refine ⟨T, h0, hT, fun h ↦ hT ?_⟩
  convert h.diff (measurableSet_singleton 0) using 1
  grind

private lemma count_atom (T : Set ℝ) (x : ℝ) :
    Measure.count.restrict T {x} = 1 ↔ x ∈ T := by
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ T
  · rw [singleton_inter_of_mem hx, Measure.count_singleton]
    exact iff_of_true rfl hx
  · rw [singleton_inter_eq_empty.mpr hx, measure_empty]
    exact iff_of_false zero_ne_one hx

section SameRepresentative

private abbrev Ω := ℝ × Bool
private abbrev Y := ℝ ⊕ Unit
private abbrev star : Y := Sum.inr ()
private abbrev z : Ω := (0, true)
private abbrev base := Measure.dirac z
private def f (ω : Ω) : Y := if ω.2 then star else Sum.inl ω.1
private def g (ω : Ω) : Y := if ω.2 then Sum.inl ω.1 else star

@[fun_prop] private lemma hf : Measurable f :=
  Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const
    (measurable_inl.comp measurable_fst)

@[fun_prop] private lemma hg : Measurable g :=
  Measurable.ite (measurable_snd (measurableSet_singleton true))
    (measurable_inl.comp measurable_fst) measurable_const

private abbrev bottomRow (x : ℝ) : Ω := (x, false)
private lemma hrow : Measurable bottomRow := measurable_id.prodMk measurable_const

private def modified (T : Set ℝ) : Kernel Ω Ω :=
  Kernel.piecewise (measurableSet_singleton z) Kernel.id
    (Kernel.const Ω ((Measure.count.restrict T).map bottomRow hrow.aemeasurable) + Kernel.id)

private lemma modified_apply (T : Set ℝ) {ω : Ω} (hω : ω ≠ z) :
    modified T ω = (Measure.count.restrict T).map bottomRow hrow.aemeasurable +
      Measure.dirac ω := by
  simp [modified, Kernel.piecewise_apply, hω, Kernel.const_apply, Kernel.id_apply]

private lemma id_mem : Kernel.id ∈ condExpKernel base le_rfl := by
  rw [mem_condExpKernel_iff, trim_eq_self, Measure.compProd_id_eq_copy_comp]
  exact Measure.deterministic_comp_eq_map _

private lemma modified_mem (T : Set ℝ) : modified T ∈ condExpKernel base le_rfl := by
  apply Kernel.AEClass.mem_of_eventuallyEq id_mem
  rw [trim_eq_self, Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
  simp [modified, Kernel.piecewise_apply]

-- Every second marginal is supported on at most two points, with possibly infinite mass.
private lemma right_row (T : Set ℝ) {ω : Ω} (hω : ω ≠ z) :
    (modified T).map g hg ω =
      (Measure.count.restrict T univ) • Measure.dirac star + Measure.dirac (g ω) := by
  rw [Kernel.map_apply _ _ hg,
    Measure.map_congr_measure (modified_apply T hω) hg.aemeasurable hg.aemeasurable,
    Measure.map_add _ _ hg,
    Measure.map_dirac' hg, Measure.map_map hrow.aemeasurable hg.aemeasurable]
  exact congrArg (· + Measure.dirac (g ω)) (Measure.map_const _ star)

private lemma fiber_domain (T : Set ℝ) (ω : Ω) :
    ((modified T).map f hf ω).HasCompProd
      (Kernel.sectR (Kernel.prodMkRight Y ((modified T).map g)) ω) := by
  have : SFinite ((modified T).map g hg ω) := by
    by_cases hω : ω = z
    · subst ω
      rw [Kernel.map_apply _ _ hg]
      simp only [modified, Kernel.piecewise_apply, mem_singleton_iff, ↓reduceIte,
        Kernel.id_apply, Measure.map_dirac' hg]
      infer_instance
    · rw [right_row T hω]
      infer_instance
  change ((modified T).map f hf ω).HasCompProd (Kernel.const Y ((modified T).map g hg ω))
  infer_instance

private def test : Set (Y × Y) := Prod.map Sum.inl Sum.inl '' diagonal ℝ

private lemma test_measurable : MeasurableSet test := by
  have hi : MeasurableEmbedding (Sum.inl : ℝ → Y) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ h ↦ h.inl_image⟩
  exact (hi.prodMap hi).measurableSet_image.mpr measurableSet_diagonal

private lemma test_section (a : Y) (x : ℝ) :
    (a, Sum.inl x) ∈ test ↔ a = Sum.inl x := by
  simp [test, Set.mem_image, Set.mem_diagonal_iff, Prod.map]
  grind

private lemma no_star (a : Y) : (a, star) ∉ test := by
  simp [test, star, Set.mem_image, Prod.map]

private lemma on_slice (T : Set ℝ) (x : ℝ) (hx : x ≠ 0) :
    (fun a ↦ (modified T).map g hg (x, true) (Prod.mk a ⁻¹' test)) =
      ({Sum.inl x} : Set Y).indicator (1 : Y → ℝ≥0∞) := by
  funext a
  rw [right_row T (show (x, true) ≠ z by simp [z, hx]), Measure.add_apply,
    Measure.smul_apply, Measure.dirac_apply' _ (measurable_prodMk_left test_measurable),
    Measure.dirac_apply' _ (measurable_prodMk_left test_measurable)]
  have h₁ : star ∉ Prod.mk a ⁻¹' test := no_star _
  rw [indicator_of_notMem h₁, smul_zero, zero_add]
  by_cases ha : a = Sum.inl x
  · rw [indicator_of_mem (show g (x, true) ∈ Prod.mk a ⁻¹' test from (test_section a x).2 ha),
      indicator_of_mem (show a ∈ ({Sum.inl x} : Set Y) from ha)]
    rfl
  · rw [indicator_of_notMem (show g (x, true) ∉ Prod.mk a ⁻¹' test from
      mt (test_section a x).1 ha), indicator_of_notMem (show a ∉ ({Sum.inl x} : Set Y) from ha)]

private lemma no_product {T : Set ℝ} (h0 : 0 ∉ T) (hT : ¬ MeasurableSet T) :
    ¬ ((modified T).map f).HasCompProd (Kernel.prodMkRight Y ((modified T).map g)) := by
  intro h
  let R := (modified T).map f ×ₖ (modified T).map g
  have heval (x : ℝ) : R (x, true) test = 1 ↔ x ∈ T := by
    unfold R
    rw [Kernel.prod_apply' _ _ _ test_measurable]
    by_cases hx : x = 0
    · subst x
      have hzero : modified T (0, true) = Measure.dirac z := by
        simp [modified, Kernel.piecewise_apply, z, Kernel.id_apply]
      simp_rw [Kernel.map_apply _ _ hf, Kernel.map_apply _ _ hg, hzero,
        Measure.map_dirac' hf, Measure.map_dirac' hg]
      rw [lintegral_dirac' _ (measurable_measure_prodMk_left test_measurable),
        Measure.dirac_apply' _ (measurable_prodMk_left test_measurable)]
      simp [f, g, test_section, star, h0]
    · have hsingle : MeasurableSet ({Sum.inl x} : Set Y) := by
        simpa using (measurableSet_singleton x).inl_image (β := Unit)
      rw [on_slice T x hx, lintegral_indicator_one hsingle, Kernel.map_apply' _ _ hsingle hf,
        modified_apply T (show (x, true) ≠ z by simp [z, hx]), Measure.add_apply,
        Measure.map_apply (hf hsingle) hrow.aemeasurable,
        Measure.dirac_apply' _ (hf hsingle)]
      simpa [bottomRow, f, star, Set.preimage] using count_atom T x
  have hmeas := (R.measurable_coe test_measurable).comp
    (measurable_id.prodMk (measurable_const (a := true)))
  apply hT
  rw [show T = (fun x ↦ R (x, true) test) ⁻¹' {1} from Set.ext fun x ↦ (heval x).symm]
  exact hmeas (measurableSet_singleton _)

example : CondIndepFun _ le_rfl f g base :=
  condIndepFun_of_measurable_left hf hg.nullMeasurable

example : (Kernel.id : Kernel Ω Ω).map f |>.HasCompProd
    (Kernel.prodMkRight Y ((Kernel.id : Kernel Ω Ω).map g)) := by infer_instance

example : ∃ η : Kernel Ω Ω, η ∈ condExpKernel base le_rfl ∧
    (∀ ω, (η.map f hf ω).HasCompProd (Kernel.sectR (Kernel.prodMkRight Y (η.map g)) ω)) ∧
    ¬ (η.map f).HasCompProd (Kernel.prodMkRight Y (η.map g)) := by
  obtain ⟨T, h0, hT, _⟩ := exists_bad_set
  exact ⟨modified T, modified_mem T, fiber_domain T, no_product h0 hT⟩

end SameRepresentative

section OuterProduct

private abbrev first₀ : Kernel ℝ ℝ := Kernel.deterministic (fun _ : ℝ ↦ (0 : ℝ)) measurable_const
private abbrev second : Kernel ℝ Unit := Kernel.deterministic (fun _ : ℝ ↦ ()) measurable_const

private def first (T : Set ℝ) : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_singleton 0) first₀
    (Kernel.const ℝ (Measure.count.restrict T))

private lemma first_mem (T : Set ℝ) :
    first T ∈ condDistrib (fun _ : ℝ ↦ (0 : ℝ)) id (Measure.dirac 0) := by
  apply Kernel.AEClass.mem_of_eventuallyEq
    (deterministic_mem_condDistrib_const aemeasurable_id 0)
  rw [Measure.map_id, Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
  simp [first, Kernel.piecewise_apply, first₀]

private lemma section_eq (x y : ℝ) (s : Set (ℝ × Unit)) :
    second x (Prod.mk y ⁻¹' s) =
      ((fun z ↦ (z, ())) ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) y := by
  classical
  simp [second, Kernel.deterministic_apply, Measure.dirac_apply, Set.indicator_apply]

private instance innerDomain (T : Set ℝ) :
    (first T).HasCompProd (Kernel.prodMkRight ℝ second) where
  hasCompProd_apply _ := inferInstance
  measurable_lintegral s hs := by
    have h : MeasurableSet ((fun z ↦ (z, ())) ⁻¹' s) := (measurable_id.prodMk measurable_const) hs
    simp_rw [Kernel.prodMkRight_apply, section_eq, lintegral_indicator_one h]
    exact (first T).measurable_coe h

private lemma inner_apply (T : Set ℝ) (x : ℝ) {s : Set (ℝ × Unit)} (hs : MeasurableSet s) :
    (first T ×ₖ second) x s = first T x ((fun z ↦ (z, ())) ⁻¹' s) := by
  rw [Kernel.prod_apply' _ _ _ hs]
  simp_rw [section_eq]
  exact lintegral_indicator_one ((measurable_id.prodMk measurable_const) hs)

-- The joined measure still represents the correct joint distribution.
example (T : Set ℝ) : Measure.dirac (0 : ℝ) ⊗ₘ (first T ×ₖ second) =
    Measure.dirac (0, 0, ()) := by
  classical
  ext s hs
  rw [Measure.dirac_compProd_apply hs, inner_apply T _ (measurable_prodMk_left hs)]
  simp [first, Kernel.piecewise_apply, first₀, Kernel.deterministic_apply,
    Measure.dirac_apply, Set.indicator_apply]

example : second ∈ condDistrib (fun _ : ℝ ↦ ()) id (Measure.dirac 0) :=
  deterministic_mem_condDistrib_const aemeasurable_id ()

-- Pullback only precomposes the supplied representative. The failed graph product is irrelevant.
example (T : Set ℝ) : Kernel.prodMkRight Unit (first T) ∈
    condDistrib (fun _ : ℝ ↦ (0 : ℝ)) (fun x ↦ (x, ())) (Measure.dirac 0) := by
  apply Kernel.AEClass.mem_of_eventuallyEq
    (deterministic_mem_condDistrib_const
      (measurable_id.prodMk (measurable_const (a := ()))).aemeasurable 0)
  rw [Measure.map_dirac' (measurable_id.prodMk measurable_const), Filter.EventuallyEq,
    ae_dirac_eq, Filter.eventually_pure]
  simp [Kernel.prodMkRight_apply, first, Kernel.piecewise_apply, first₀,
    Kernel.deterministic_apply]

example (T : Set ℝ) (x : ℝ) :
    (Kernel.id x).HasCompProd (Kernel.sectR (Kernel.prodMkRight ℝ (first T ×ₖ second)) x) := by
  rw [Kernel.id_apply]
  infer_instance

example : Kernel.id.HasCompProd (Kernel.prodMkRight ℝ (first₀ ×ₖ second)) := by
  infer_instance

example : ∃ η : Kernel ℝ ℝ, η ∈ condDistrib (fun _ : ℝ ↦ (0 : ℝ)) id (Measure.dirac 0) ∧
    ∃ _ : η.HasCompProd (Kernel.prodMkRight ℝ second),
      ¬ Kernel.id.HasCompProd (Kernel.prodMkRight ℝ (η ×ₖ second)) := by
  obtain ⟨T, _, _, hT⟩ := exists_bad_set
  refine ⟨first T, first_mem T, innerDomain T, ?_⟩
  intro h
  let R := Kernel.id ×ₖ (first T ×ₖ second)
  let E : Set (ℝ × ℝ × Unit) := {p | p.2.1 = p.1}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd.fst measurable_fst
  have heval (x : ℝ) : R x E = 1 ↔ x ∈ insert 0 T := by
    unfold R
    rw [Kernel.prod_apply' _ _ _ hE, Kernel.id_apply, lintegral_dirac,
      inner_apply T _ (measurable_prodMk_left hE)]
    change first T x {x} = 1 ↔ x ∈ insert 0 T
    by_cases hx : x = 0
    · subst x
      simp [first, Kernel.piecewise_apply, first₀, Kernel.deterministic_apply]
    · simpa [first, Kernel.piecewise_apply, hx, Kernel.const_apply] using count_atom T x
  apply hT
  rw [show insert 0 T = (fun x ↦ R x E) ⁻¹' {1} from Set.ext fun x ↦ (heval x).symm]
  exact R.measurable_coe hE (measurableSet_singleton _)

end OuterProduct

end ConditionalProductDomain
