import Counterexamples.CondKernel
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Disintegration.SFinite

/-!
# Conditional kernel CDFs without a public default

These tests check that the construction with the former default, `stieltjesOfMeasurableRat`, is not
public; that a rational conditional kernel CDF of a finite kernel gives a conditional kernel CDF
that agrees with it almost everywhere at every rational; that a conditional kernel CDF forces the
measures `ν a` to be σ-finite and is determined exactly up to null sets. We also test the
full-joint criterion `IsMarkovCondKernelCDF` and its germ `Kernel.condKernelCDF` on the domain
of unique Markov disintegration. Both the finite and rational specifications reject the former
default on sets of positive measure.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

noncomputable section

/-! ### The construction with a default value is private -/

/-- error: Unknown identifier `stieltjesOfMeasurableRat` -/
#guard_msgs in
#check stieltjesOfMeasurableRat

/-- error: Unknown identifier `toRatCDF` -/
#guard_msgs in
#check toRatCDF

/-- error: Unknown identifier `defaultRatCDF` -/
#guard_msgs in
#check defaultRatCDF

/-- error: Unknown identifier `isCondKernelCDF_stieltjesOfMeasurableRat` -/
#guard_msgs in
#check isCondKernelCDF_stieltjesOfMeasurableRat

/-! ### No conditional kernel CDF is chosen -/

/-- error: Unknown constant `ProbabilityTheory.Kernel.isCondKernelCDF_condKernelCDF` -/
#guard_msgs in
#check Kernel.isCondKernelCDF_condKernelCDF

/-- error: Unknown constant `ProbabilityTheory.IsCondKernelCDF.ae_eq_condKernelCDF` -/
#guard_msgs in
#check IsCondKernelCDF.ae_eq_condKernelCDF

/-- error: Unknown constant `ProbabilityTheory.Kernel.condKernelReal` -/
#guard_msgs in
#check Kernel.condKernelReal

/-- error: Unknown constant `ProbabilityTheory.Kernel.compProd_fst_condKernelReal` -/
#guard_msgs in
#check Kernel.compProd_fst_condKernelReal

/-- error: Unknown constant `ProbabilityTheory.Kernel.instIsMarkovKernelCondKernelReal` -/
#guard_msgs in
#check Kernel.instIsMarkovKernelCondKernelReal

/-- error: Unknown constant `ProbabilityTheory.Kernel.condKernelUnitReal` -/
#guard_msgs in
#check Kernel.condKernelUnitReal

/-- error: Unknown constant `ProbabilityTheory.Kernel.instIsMarkovKernelCondKernelUnitReal` -/
#guard_msgs in
#check Kernel.instIsMarkovKernelCondKernelUnitReal

/-- error: Unknown constant `ProbabilityTheory.Kernel.condKernelUnitReal.instIsCondKernel` -/
#guard_msgs in
#check Kernel.condKernelUnitReal.instIsCondKernel

/-! ### Existence and uniqueness -/

section General

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {κ : Kernel α (β × ℝ)}
  {ν : Kernel α β}

-- A rational conditional kernel CDF of a finite kernel gives a conditional kernel CDF that agrees
-- with it at every rational, `(ν a)`-almost everywhere.
example [IsFiniteKernel κ] {f : α × β → ℚ → ℝ} (hf : IsRatCondKernelCDF f κ ν) :
    ∃ g : α × β → StieltjesFunction ℝ, IsCondKernelCDF g κ ν ∧
      ∀ a (q : ℚ), (fun b ↦ g (a, b) q) =ᵐ[ν a] fun b ↦ f (a, b) q :=
  hf.exists_isCondKernelCDF

-- A conditional kernel CDF can only exist when every `ν a` is σ-finite, and two conditional kernel
-- CDFs then agree `(ν a)`-almost everywhere, without a separate σ-finiteness hypothesis.
example {f : α × β → StieltjesFunction ℝ} (hf : IsCondKernelCDF f κ ν) (a : α) :
    SigmaFinite (ν a) :=
  hf.sigmaFinite a

example {f g : α × β → StieltjesFunction ℝ} (hf : IsCondKernelCDF f κ ν)
    (hg : IsCondKernelCDF g κ ν) (a : α) :
    ∀ᵐ b ∂(ν a), f (a, b) = g (a, b) :=
  hf.ae_eq hg a

end General

section Markov

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {κ : Kernel α (β × ℝ)}

example (η : Kernel (α × β) ℝ) [IsMarkovKernel η] :
    IsMarkovCondKernelCDF (fun p ↦ cdf (η p)) κ ↔ κ.IsCondKernel η :=
  Kernel.isMarkovCondKernelCDF_iff_isCondKernel η

example [κ.HasUniqueCondKernel] {f : α × β → StieltjesFunction ℝ}
    (hf_meas : ∀ x, Measurable fun p ↦ f p x) (hf_atBot : ∀ p, Tendsto (f p) atBot (𝓝 0))
    (hf_atTop : ∀ p, Tendsto (f p) atTop (𝓝 1)) :
    IsMarkovCondKernelCDF f κ ↔ f ∈ Kernel.condKernelCDF κ :=
  Kernel.isMarkovCondKernelCDF_iff_mem_condKernelCDF hf_meas hf_atBot hf_atTop

end Markov

section StandardBorel

variable {α γ : Type*} [SigmaAlgebra α] [SigmaAlgebra γ] [SigmaAlgebra.CountablyGenerated γ]
  (κ : Kernel α (γ × ℝ)) [IsFiniteKernel κ]

-- Every conditional kernel CDF represents `condKernelCDF κ`, some conditional kernel CDF does, and
-- two representatives agree `fst κ a`-almost everywhere for every `a`.
example {f : α × γ → StieltjesFunction ℝ} (hf : IsCondKernelCDF f κ (Kernel.fst κ)) :
    f ∈ Kernel.condKernelCDF κ :=
  hf.mem_condKernelCDF

example : ∃ f, IsCondKernelCDF f κ (Kernel.fst κ) ∧ f ∈ Kernel.condKernelCDF κ :=
  Kernel.exists_isCondKernelCDF_mem_condKernelCDF κ

example {f g : α × γ → StieltjesFunction ℝ} (hf : f ∈ Kernel.condKernelCDF κ)
    (hg : g ∈ Kernel.condKernelCDF κ) (a : α) :
    ∀ᵐ b ∂(Kernel.fst κ a), f (a, b) = g (a, b) :=
  Kernel.eventuallyEq_fiberwiseAE_iff.1 (Filter.Germ.eventuallyEq_of_mem hf hg) a

-- A representative that is measurable and consists of probability cdfs is a conditional kernel CDF.
example {g : α × γ → StieltjesFunction ℝ} (hg : g ∈ Kernel.condKernelCDF κ)
    (hg_meas : ∀ x, Measurable fun p ↦ g p x) (hg_atBot : ∀ p, Tendsto (g p) atBot (𝓝 0))
    (hg_atTop : ∀ p, Tendsto (g p) atTop (𝓝 1)) :
    IsCondKernelCDF g κ (Kernel.fst κ) :=
  Kernel.isCondKernelCDF_of_mem_condKernelCDF hg hg_meas hg_atBot hg_atTop

-- At each rational, every representative of `condKernelCDF κ` is `fst κ a`-almost everywhere the
-- kernel density of the ray.
example {f : α × γ → StieltjesFunction ℝ} (hf : f ∈ Kernel.condKernelCDF κ) (a : α) (q : ℚ) :
    (fun b ↦ f (a, b) q)
      =ᵐ[Kernel.fst κ a] fun b ↦ Kernel.density κ (Kernel.fst κ) a b (Iic (q : ℝ)) := by
  obtain ⟨g, hg, hg_ae⟩ := (Kernel.isRatCondKernelCDF_density_Iic κ).exists_isCondKernelCDF
  filter_upwards [hg.mem_condKernelCDF_iff.1 hf a, hg_ae a q] with b hb hb'
  rw [hb, hb']

end StandardBorel

/-! ### The domain of `condKernelCDF` -/

/--
error: failed to synthesize instance of type class
  (Kernel.const Unit Measure.count).HasUniqueCondKernel

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : (Kernel.fst (Kernel.const Unit (Measure.count : Measure (ℝ × ℝ)))).fiberwiseAE.Germ
    (StieltjesFunction ℝ) :=
  Kernel.condKernelCDF (Kernel.const Unit (Measure.count : Measure (ℝ × ℝ)))

/--
error: failed to synthesize instance of type class
  (Kernel.const Unit Measure.count).HasUniqueCondKernel

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (f : Unit × ℝ → StieltjesFunction ℝ) : Prop :=
  f ∈ Kernel.condKernelCDF (Kernel.const Unit (Measure.count : Measure (ℝ × ℝ)))

/-! ### Infinite mass on a single atom -/

namespace InfinitePointCDF

open Counterexample.CondKernel
open scoped ENNReal

private abbrev joint := Kernel.const Unit infDirac
private abbrev atZero := Kernel.const (Unit × Unit) (Measure.dirac (0 : ℝ))

private lemma disintegrates : joint.IsCondKernel atZero := by
  have : IsSFiniteKernel joint := by unfold joint infDirac; infer_instance
  refine ⟨inferInstance, Kernel.ext fun a ↦ ?_⟩
  rw [Kernel.compProd_apply_eq_compProd_sectR,
    Measure.compProd_congr_measure (Kernel.fst_apply_eq_fst joint a)]
  exact isCondKernel_infDirac.disintegrate

local instance : joint.HasUniqueCondKernel := by
  have : IsSFiniteKernel joint := by unfold joint infDirac; infer_instance
  have := disintegrates
  exact (Kernel.hasUniqueCondKernel_iff_ae_dirac joint atZero).2 fun _ ↦
    ae_of_all _ fun _ ↦ ⟨0, rfl⟩

example : joint.IsZeroOrTopOnInfiniteStrip := by
  have : IsSFiniteKernel joint := by unfold joint infDirac; infer_instance
  exact (Kernel.exists_isMarkovCondKernelCDF_iff_isZeroOrTopOnInfiniteStrip joint).1
    ⟨_, (Kernel.isMarkovCondKernelCDF_iff_isCondKernel atZero).2 disintegrates⟩

-- This law has a unique Markov conditional CDF despite its non-σ-finite marginal.
example : (fun _ ↦ cdf (Measure.dirac (0 : ℝ))) ∈ Kernel.condKernelCDF joint :=
  ((Kernel.isMarkovCondKernelCDF_iff_isCondKernel atZero).2 disintegrates).mem_condKernelCDF

-- The lower-ray integral identities alone accept the fair coin.
example : IsCondCDF infDirac (fun _ ↦ cdf halfDiracZeroOne) := by
  apply isCondCDF_infDirac
  intro x
  by_cases hx : x < 0
  · have hx1 : ¬ (1 : ℝ) ≤ x := fun h ↦ by linarith
    simp [halfDiracZeroOne, Measure.dirac_apply' _ measurableSet_Iic, hx, hx1, not_le.2 hx]
  · simp [halfDiracZeroOne, Measure.dirac_apply' _ measurableSet_Iic, hx, not_lt.1 hx]

private lemma fair_mass :
    (infDirac.fst ⊗ₘ Kernel.const Unit halfDiracZeroOne) {((), (1 : ℝ))} = ∞ := by
  rw [Measure.compProd_apply (measurableSet_singleton _), fst_infDirac,
    lintegral_smul_measure, lintegral_dirac, Kernel.const_apply]
  rw [show Prod.mk () ⁻¹' {((), (1 : ℝ))} = {1} by ext; simp, smul_eq_mul]
  simp [halfDiracZeroOne]

-- The full joint rejects the coin at the singleton that the rays cannot distinguish.
example : ¬ IsMarkovCondKernelCDF (fun _ ↦ cdf halfDiracZeroOne) joint := by
  intro h
  have hc := (Kernel.isMarkovCondKernelCDF_iff_isCondKernel
    (Kernel.const (Unit × Unit) halfDiracZeroOne)).1 h
  have h' : infDirac.IsCondKernel (Kernel.const Unit halfDiracZeroOne) :=
    Kernel.IsCondKernel.isCondKernel_sectR joint (Kernel.const (Unit × Unit) halfDiracZeroOne) ()
  have he := fair_mass
  rw [h'.disintegrate] at he
  simp [infDirac] at he

end InfinitePointCDF

/-! ### A positive control: a point mass -/

theorem cdf_dirac_apply (y x : ℝ) : cdf (Measure.dirac y) x = if y ≤ x then 1 else 0 := by
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : y ≤ x <;> simp [h]

/-- The kernel with value `dirac (0, 1)`: its first marginal is `dirac 0`, and its conditional
kernel CDF at `0` is the cdf of `dirac 1`. -/
abbrev κ₀₁ : Kernel Unit (ℝ × ℝ) := Kernel.const Unit (Measure.dirac ((0 : ℝ), (1 : ℝ)))

theorem fst_κ₀₁ : Kernel.fst κ₀₁ () = Measure.dirac 0 := by
  ext s hs
  rw [Kernel.fst_apply' _ _ hs, Kernel.const_apply]
  change Measure.dirac ((0 : ℝ), (1 : ℝ)) (Prod.fst ⁻¹' s) = Measure.dirac 0 s
  rw [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
  by_cases h : (0 : ℝ) ∈ s <;> simp [h]

theorem isCondKernelCDF_κ₀₁ :
    IsCondKernelCDF (fun _ : Unit × ℝ ↦ cdf (Measure.dirac (1 : ℝ))) κ₀₁ (Kernel.fst κ₀₁) where
  measurable _ := measurable_const
  integrable _ _ := integrable_const _
  tendsto_atTop_one _ := tendsto_cdf_atTop _
  tendsto_atBot_zero _ := tendsto_cdf_atBot _
  setIntegral _ s hs x := by
    rw [setIntegral_const, fst_κ₀₁, Kernel.const_apply, cdf_eq_real, measureReal_def,
      measureReal_def, measureReal_def, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ (hs.prod measurableSet_Iic)]
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ≤ x <;> simp [h0, h1]

-- At the atom `0` of the first marginal the conditional kernel CDF is determined: every
-- representative of `condKernelCDF` is the cdf of `dirac 1` there, whatever it does on null sets.
example {f : Unit × ℝ → StieltjesFunction ℝ} (hf : f ∈ Kernel.condKernelCDF κ₀₁) :
    f ((), 0) = cdf (Measure.dirac (1 : ℝ)) := by
  have h := isCondKernelCDF_κ₀₁.mem_condKernelCDF_iff.1 hf ()
  rw [fst_κ₀₁, ae_dirac_eq, Filter.eventually_pure] at h
  exact h

/-! ### A conditional kernel CDF is determined only almost everywhere -/

/-- A modification of the conditional kernel CDF of `κ₀₁` away from the atom `0`. -/
def modifiedCDF (p : Unit × ℝ) : StieltjesFunction ℝ :=
  if p.2 = 0 then cdf (Measure.dirac (1 : ℝ)) else cdf (Measure.dirac (5 : ℝ))

-- The modification is again a conditional kernel CDF of `κ₀₁`, although it differs from the cdf of
-- `dirac 1` at every `b ≠ 0`; these points form a null set of the first marginal `dirac 0`.
example : IsCondKernelCDF modifiedCDF κ₀₁ (Kernel.fst κ₀₁) := by
  refine isCondKernelCDF_κ₀₁.congr (fun x ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_) (fun a ↦ ?_)
  · have : (fun p : Unit × ℝ ↦ modifiedCDF p x) = fun p ↦
        if p.2 = 0 then cdf (Measure.dirac (1 : ℝ)) x else cdf (Measure.dirac (5 : ℝ)) x := by
      funext p
      simp only [modifiedCDF]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite ((measurableSet_singleton 0).preimage measurable_snd) measurable_const
      measurable_const
  · simp only [modifiedCDF]
    split_ifs <;> exact tendsto_cdf_atBot _
  · simp only [modifiedCDF]
    split_ifs <;> exact tendsto_cdf_atTop _
  · rw [fst_κ₀₁, ae_dirac_eq, Filter.eventually_pure]
    simp [modifiedCDF]

example : modifiedCDF ((), 5) ≠ cdf (Measure.dirac (1 : ℝ)) := by
  intro h
  have h2 : cdf (Measure.dirac (5 : ℝ)) 2 = cdf (Measure.dirac (1 : ℝ)) 2 := by
    simpa [modifiedCDF] using congrArg (fun F : StieltjesFunction ℝ ↦ F 2) h
  rw [cdf_dirac_apply, cdf_dirac_apply] at h2
  norm_num at h2

/-- Every measurable family of probability cdfs is a conditional kernel CDF of the zero kernel. -/
theorem isCondKernelCDF_zero (F : StieltjesFunction ℝ) (h_bot : Tendsto F atBot (𝓝 0))
    (h_top : Tendsto F atTop (𝓝 1)) :
    IsCondKernelCDF (fun _ : Unit × ℝ ↦ F) (0 : Kernel Unit (ℝ × ℝ))
      (Kernel.fst (0 : Kernel Unit (ℝ × ℝ))) where
  measurable _ := measurable_const
  integrable _ _ := by simp
  tendsto_atTop_one _ := h_top
  tendsto_atBot_zero _ := h_bot
  setIntegral _ _ _ _ := by simp

-- The cdfs of `dirac 0` and `dirac 1` are both conditional kernel CDFs of the zero kernel, and they
-- differ at `0`; uniqueness holds only up to the null sets of the zero marginal.
example : cdf (Measure.dirac (0 : ℝ)) 0 ≠ cdf (Measure.dirac (1 : ℝ)) 0 := by
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
  simp

example : ∀ᵐ b ∂(Kernel.fst (0 : Kernel Unit (ℝ × ℝ)) ()),
    (fun _ : Unit × ℝ ↦ cdf (Measure.dirac (0 : ℝ))) ((), b)
      = (fun _ : Unit × ℝ ↦ cdf (Measure.dirac (1 : ℝ))) ((), b) :=
  (isCondKernelCDF_zero _ (tendsto_cdf_atBot _) (tendsto_cdf_atTop _)).ae_eq
    (isCondKernelCDF_zero _ (tendsto_cdf_atBot _) (tendsto_cdf_atTop _)) ()

/-! ### The specification rejects the former default where it matters -/

theorem not_isRatStieltjesPoint_zero {α : Type*} (a : α) :
    ¬ IsRatStieltjesPoint (fun (_ : α) (_ : ℚ) ↦ (0 : ℝ)) a := fun h ↦
  zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_one)

-- For the zero kernel and `ν = const Unit (dirac 0)`, the zero rational family has every integral
-- property of a rational conditional kernel CDF, but it is a rational cdf nowhere. Only
-- `isRatStieltjesPoint_ae` rejects it, on a set of positive `ν`-measure, where the former public
-- construction substituted the cdf of `dirac 0`; and no conditional kernel CDF exists at all.
example : (∀ (a : Unit) (q : ℚ),
      Integrable (fun b ↦ (fun (_ : Unit × ℝ) (_ : ℚ) ↦ (0 : ℝ)) (a, b) q)
        (Kernel.const Unit (Measure.dirac (0 : ℝ)) a)) ∧
    ∀ (a : Unit) (s : Set ℝ), MeasurableSet s → ∀ q : ℚ,
      ∫ b in s, (fun (_ : Unit × ℝ) (_ : ℚ) ↦ (0 : ℝ)) (a, b) q
          ∂(Kernel.const Unit (Measure.dirac (0 : ℝ)) a)
        = ((0 : Kernel Unit (ℝ × ℝ)) a).real (s ×ˢ Iic (q : ℝ)) :=
  ⟨fun _ _ ↦ integrable_zero _ _ _, fun _ _ _ _ ↦ by simp⟩

example : ¬ IsRatCondKernelCDF (fun (_ : Unit × ℝ) (_ : ℚ) ↦ (0 : ℝ)) (0 : Kernel Unit (ℝ × ℝ))
    (Kernel.const Unit (Measure.dirac (0 : ℝ))) := by
  intro h
  have h0 := (h.isRatStieltjesPoint_ae ()).mono fun b hb ↦ not_isRatStieltjesPoint_zero _ hb
  rw [Kernel.const_apply, Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h0
  exact Measure.dirac_ne_zero h0

example (g : Unit × ℝ → StieltjesFunction ℝ) :
    ¬ IsCondKernelCDF g (0 : Kernel Unit (ℝ × ℝ)) (Kernel.const Unit (Measure.dirac (0 : ℝ))) := by
  intro h
  have h0 (x : ℝ) : g ((), 0) x = 0 := by
    simpa [Kernel.const_apply, integral_dirac] using h.setIntegral () MeasurableSet.univ x
  have h_top := h.tendsto_atTop_one ((), 0)
  rw [show (g ((), 0) : ℝ → ℝ) = fun _ ↦ 0 from funext h0] at h_top
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h_top)

-- For `const Unit (dirac (0, 1))`, the zero rational family, on which the former public
-- construction returned the cdf of `dirac 0`, is not a rational conditional kernel CDF.
example : ¬ IsRatCondKernelCDF (fun (_ : Unit × ℝ) (_ : ℚ) ↦ (0 : ℝ))
    (Kernel.const Unit (Measure.dirac ((0 : ℝ), (1 : ℝ))))
    (Kernel.fst (Kernel.const Unit (Measure.dirac ((0 : ℝ), (1 : ℝ))))) := by
  intro h
  have h1 := h.setIntegral () MeasurableSet.univ (1 : ℚ)
  rw [Kernel.const_apply, measureReal_def,
    Measure.dirac_apply' _ (MeasurableSet.univ.prod measurableSet_Iic)] at h1
  simp at h1

-- The cdf of `dirac 0` is not a conditional kernel CDF of `const Unit (dirac (0, 1))`: the
-- specification rejects it on a set of positive measure.
example : ¬ IsCondKernelCDF (fun _ : Unit × ℝ ↦ cdf (Measure.dirac (0 : ℝ)))
    (Kernel.const Unit (Measure.dirac ((0 : ℝ), (1 : ℝ))))
    (Kernel.fst (Kernel.const Unit (Measure.dirac ((0 : ℝ), (1 : ℝ))))) := by
  intro h
  have h1 := h.setIntegral () MeasurableSet.univ (0 : ℝ)
  have hcdf : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  rw [setIntegral_univ (h.integrable () 0).bochnerIntegralExists, integral_const,
    hcdf, Kernel.const_apply] at h1
  simp only [measureReal_def] at h1
  rw [Measure.dirac_apply' _ (MeasurableSet.univ.prod measurableSet_Iic)] at h1
  simp at h1

end
