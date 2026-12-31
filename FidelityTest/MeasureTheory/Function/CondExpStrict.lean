import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Strict conditional expectation

These tests ensure that the conditional expectation `μ[f | m]` is the almost everywhere class of the
versions of the conditional expectation, defined exactly on its domain `HasUniqueCondExp m μ f`,
that the default tactic finds the domain from the routine sufficient conditions and fails with a
clear message otherwise, that the domain is strictly larger than the sufficient condition, and that
the fallback API is gone.
-/

open MeasureTheory Filter Set

section CountableAdditivity

open scoped ENNReal

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m m₀ : SigmaAlgebra α} {μ : Measure α}

-- Neither completeness nor a σ-finite trim is needed when the versions are supplied.
example {ι : Type*} [Countable ι] (hm : m ≤ m₀)
    {f g : ι → α → E}
    (h : ∀ i, IsCondExp m μ (f i) (g i)) (hf₀ : ∀ i, AEStronglyMeasurable (f i) μ)
    (hf' : ∑' i, ∫⁻ a, ‖f i a‖ₑ ∂μ ≠ ∞) {u v : α → E}
    (hu : ∀ᵐ a ∂μ, HasSum (fun i ↦ f i a) (u a)) (hv : IsCondExp m μ u v) :
    ∀ᵐ a ∂μ, HasSum (fun i ↦ g i a) (v a) :=
  IsCondExp.hasSum hm h hf₀ hf' hu hv

example {ι : Type*} [Countable ι] (hm : m ≤ m₀) {s : ι → Set α} {f : α → E}
    {g : ι → α → E} (h : ∀ i, IsCondExp m μ ((s i).indicator f) (g i))
    (hs : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (Function.onFun Disjoint s))
    (hf : IntegrableOn f (⋃ i, s i) μ) {u : α → E}
    (hu : IsCondExp m μ ((⋃ i, s i).indicator f) u) :
    ∀ᵐ a ∂μ, HasSum (fun i ↦ g i a) (u a) :=
  IsCondExp.indicator_iUnion hm h hs hd hf hu

end CountableAdditivity

section ArithmeticTests

open scoped ENNReal Topology

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m m₀ : SigmaAlgebra α} {μ : Measure α}

example {ι : Type*} {t : Finset ι} {f g : ι → α → E}
    (h : ∀ i ∈ t, IsCondExp m μ (f i) (g i)) (hf : ∀ i ∈ t, Integrable (f i) μ) :
    IsCondExp m μ (∑ i ∈ t, f i) (∑ i ∈ t, g i) :=
  IsCondExp.finsetSum h fun _ hi _ _ ↦ (hi.2 (hf _ hi.1)).elim

example (f g : Empty → α → E) :
    IsCondExp m μ (∑ i ∈ (∅ : Finset Empty), f i) (∑ i ∈ (∅ : Finset Empty), g i) :=
  IsCondExp.finsetSum (fun i ↦ i.elim) fun i ↦ i.elim

example {ι : Type*} {t : Finset ι} {f g : ι → α → E}
    (h : ∀ i ∈ t, IsCondExp m μ (f i) (g i)) (k : ι)
    (hf : ∀ i ∈ t, i ≠ k → Integrable (f i) μ) :
    IsCondExp m μ (∑ i ∈ t, f i) (∑ i ∈ t, g i) :=
  IsCondExp.finsetSum_of_integrable_except h k hf

example {f f' : α → E} (hf : Integrable f μ)
    (h : HasUniqueCondExp m μ f) (h' : HasUniqueCondExp m μ f') :
    condExp m μ (f + f') (h.add h' (.inl hf)) = condExp m μ f h + condExp m μ f' h' :=
  condExp_add (.inl hf) h h' _

example [CompleteSpace E] {F G : ℕ → α → E} {f g : α → E} (hm : m ≤ m₀)
    (h : ∀ n, IsCondExp m μ (F n) (G n)) (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (b : α → ℝ) (hb : Integrable b μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x))) :
    IsCondExp m μ f g :=
  IsCondExp.of_tendsto hm h hF b hb hbound hf hg

example {f : α → E} (h : HasUniqueCondExp m μ f) :
    condExp m μ ((0 : ℝ) • f) (h.smul 0) = 0 := by
  rw [condExp_smul (0 : ℝ) h, zero_smul]

example {f : α → E} (h : HasUniqueCondExp m μ f) :
    condExp m μ (-f) h.neg = -condExp m μ f h :=
  condExp_neg h

example [CompleteSpace E] {f f' g : α → E} (h : IsCondExp m μ f g)
    (hf : Integrable f μ) (hf' : Integrable f' μ) :
    IsCondExp m μ f' g ↔ ∀ s ∈ m,
      integral (μ.restrict s) f' hf'.restrict.bochnerIntegralExists =
        integral (μ.restrict s) f hf.restrict.bochnerIntegralExists :=
  h.iff_setIntegral_eq hf hf'

end ArithmeticTests

namespace CondExpArithmeticBoundary

private noncomputable abbrev μ : Measure ℕ := Measure.count

private theorem const_eq_zero {c : ℝ} (h : Integrable (fun _ ↦ c) μ) : c = 0 := by
  rcases integrable_const_iff.mp h with hc | hμ
  · exact hc
  · exact False.elim ((measure_lt_top μ univ).ne (Measure.count_apply_infinite infinite_univ))

-- For a nonzero constant input, the only test event is the empty set.
private theorem constant_version {c : ℝ} (hc : c ≠ 0) (v : ℝ) :
    IsCondExp ⊥ μ (fun _ ↦ c) (fun _ ↦ v) := by
  have empty (s : Set ℕ) (hs : s ∈ (⊥ : SigmaAlgebra ℕ))
      (h : IntegrableOn (fun _ ↦ c) s μ) : s = ∅ := by
    rcases SigmaAlgebra.mem_bot_iff.mp hs with rfl | rfl
    · rfl
    · exact False.elim (hc (const_eq_zero (integrableOn_univ.mp h)))
  refine ⟨aestronglyMeasurable_const, fun s hs h ↦ ?_, fun s hs h ↦ ?_⟩
  · rw [empty s hs h]
    exact integrableOn_empty
  · obtain rfl := empty s hs h
    exact HasBochnerIntegral.empty.completedIntegral_eq.trans
      HasBochnerIntegral.empty.completedIntegral_eq.symm

-- Cancellation creates a new test event. The sum of these versions fails it.
example : IsCondExp ⊥ μ (1 : ℕ → ℝ) 1 ∧ IsCondExp ⊥ μ (-1 : ℕ → ℝ) 0 ∧
    ¬ IsCondExp ⊥ μ ((1 : ℕ → ℝ) + -1) (1 + 0) := by
  refine ⟨constant_version one_ne_zero 1, constant_version (neg_ne_zero.mpr one_ne_zero) 0, ?_⟩
  rw [add_neg_cancel, add_zero]
  exact fun h ↦ one_ne_zero (const_eq_zero (h.integrable (integrable_zero _ _ _)))

-- Even for the integrable input X = 0, the factor for 1 - X is not uniquely determined.
example : ¬ HasUniqueCondExp ⊥ μ (1 : ℕ → ℝ) := by
  intro h
  have he := h.ae_eq_of_isCondExp (constant_version one_ne_zero 1)
    (constant_version one_ne_zero 0)
  exact one_ne_zero (Measure.ae_count_iff.mp he 0)

-- The exact domain on real L¹ is the kernel of the integral.
example {f : ℕ → ℝ} (hf : Integrable f μ) :
    HasUniqueCondExp ⊥ μ f ↔ integral μ f hf.bochnerIntegralExists = 0 := by
  rw [integral_eq_iff_hasBochnerIntegral]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_isCondExp
    obtain ⟨u, hu, hgu⟩ := hg.aestronglyMeasurable
    obtain ⟨v, rfl⟩ := stronglyMeasurable_bot_iff.mp hu
    obtain rfl := const_eq_zero ((hg.congr_right hgu).integrable hf)
    exact HasBochnerIntegral.univ_iff.mp (((hg.congr_right hgu).hasBochnerIntegral_iff
      (⊥ : SigmaAlgebra ℕ).univ_mem hf.integrableOn).mp HasBochnerIntegral.zero)
  · intro h
    refine .of_isCondExp bot_le hf (g := 0) ⟨aestronglyMeasurable_const,
      fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn, fun s hs _ ↦ ?_⟩
    rcases SigmaAlgebra.mem_bot_iff.mp hs with rfl | rfl
    · exact HasBochnerIntegral.empty.completedIntegral_eq.trans
        HasBochnerIntegral.empty.completedIntegral_eq.symm
    · exact HasBochnerIntegral.zero.completedIntegral_eq.trans
        (HasBochnerIntegral.univ_iff.mpr h).completedIntegral_eq.symm

end CondExpArithmeticBoundary

/-! The fallback API is gone. -/

/-- info: Unknown identifier `MeasureTheory.condExp_of_not_le` -/
#guard_msgs in
#check_failure MeasureTheory.condExp_of_not_le

/-- info: Unknown identifier `MeasureTheory.condExp_of_not_integrable` -/
#guard_msgs in
#check_failure MeasureTheory.condExp_of_not_integrable

/-- info: Unknown identifier `MeasureTheory.condExp_of_not_sigmaFinite` -/
#guard_msgs in
#check_failure MeasureTheory.condExp_of_not_sigmaFinite

/-- info: Unknown identifier `MeasureTheory.integrable_condExp` -/
#guard_msgs in
#check_failure MeasureTheory.integrable_condExp

/-- info: Unknown identifier `MeasureTheory.stronglyMeasurable_condExp` -/
#guard_msgs in
#check_failure MeasureTheory.stronglyMeasurable_condExp

/-- info: Unknown identifier `MeasureTheory.condExpL1` -/
#guard_msgs in
#check_failure MeasureTheory.condExpL1

/-- info: Unknown identifier `MeasureTheory.condExpIndL1` -/
#guard_msgs in
#check_failure MeasureTheory.condExpIndL1

/-- info: Unknown identifier `MeasureTheory.martingale_condExp` -/
#guard_msgs in
#check_failure MeasureTheory.martingale_condExp

variable {α : Type*} {m m0 : SigmaAlgebra α} {μ : Measure[m0] α} {f g : α → ℝ}

/-! The class of the versions and its domain. -/

/-- info: fun h => μ[f | m] : HasUniqueCondExp m μ f → (ae μ).Germ ℝ -/
#guard_msgs in
#check fun h : HasUniqueCondExp m μ f ↦ μ[f | m]

/-- The default tactic finds the domain from a sub-σ-algebra on which the measure is σ-finite and
an integrable function. -/
noncomputable example (hm : m ≤ m0) [IsFiniteMeasure μ] (hf : Integrable f μ) : (ae μ).Germ ℝ :=
  μ[f | m]

example (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] (hf : Integrable f μ) :
    HasUniqueCondExp m μ f := by
  has_unique_cond_exp

/-- A version represents the class. -/
example (hm : m ≤ m0) [IsFiniteMeasure μ] (hf : Integrable f μ) (hg : IsCondExp m μ f g) :
    μ[f | m] = g :=
  hg.condExp_eq _

/-- A version from a hypothesis gives the domain without σ-finiteness. -/
noncomputable example (hm : m ≤ m0) (hf : Integrable f μ) (hg : IsCondExp m μ f g) :
    (ae μ).Germ ℝ :=
  μ[f | m]

-- Without integrability, the domain is not found.
/--
error: this function needs a proof `HasUniqueCondExp m μ f` that it has a conditional expectation given `m`, unique almost everywhere, for example from its integrability and the σ-finiteness of `μ` on `m`
-/
#guard_msgs (substring := true) in
noncomputable example (hm : m ≤ m0) [IsFiniteMeasure μ] : (ae μ).Germ ℝ := μ[f | m]

-- Without a proof that `m` is a sub-σ-algebra, the domain is not found.
/--
error: this function needs a proof `HasUniqueCondExp m μ f` that it has a conditional expectation given `m`, unique almost everywhere, for example from its integrability and the σ-finiteness of `μ` on `m`
-/
#guard_msgs (substring := true) in
noncomputable example [IsFiniteMeasure μ] (hf : Integrable f μ) : (ae μ).Germ ℝ := μ[f | m]

/-! The tactic `sub_sigma_algebra` proves the routine sub-σ-algebra facts. -/

example (hm : m ≤ m0) : m ≤ m0 := by sub_sigma_algebra

example : (⊥ : SigmaAlgebra α) ≤ m0 := by sub_sigma_algebra

example {ι : Type*} [Preorder ι] (ℱ : Filtration ι m0) (i : ι) : ℱ i ≤ m0 := by sub_sigma_algebra

example {ι : Type*} [Preorder ι] (ℱ : Filtration ι m0) : ⨆ i, ℱ i ≤ m0 := by sub_sigma_algebra

example {ι : Type*} [Preorder ι] {ℱ : Filtration ι m0} {τ : α → WithTop ι}
    (hτ : IsStoppingTime ℱ τ) : hτ.sigmaAlgebra ≤ m0 := by
  sub_sigma_algebra

-- The chain of two hypotheses is searched with backtracking.
example {m₁ m₂ : SigmaAlgebra α} (h₂ : m ≤ m₂) (h₃ : m₂ ≤ m0) (_h₁ : m ≤ m₁) : m ≤ m0 := by
  sub_sigma_algebra

/-- error: this σ-algebra needs a proof that it is a sub-σ-algebra of the ambient one -/
#guard_msgs (substring := true) in
example : m ≤ m0 := by sub_sigma_algebra

/-! Uniqueness of the versions of an integrable function needs no σ-finiteness, so a version gives
the domain. The domain is therefore strictly larger than the sufficient condition: counting measure
on `ℝ` is not σ-finite, but every integrable function is its own conditional expectation given the
whole σ-algebra. -/

example (hm : m ≤ m0) (hf : Integrable f μ) {g' : α → ℝ} (hg : IsCondExp m μ f g)
    (hg' : IsCondExp m μ f g') : g =ᵐ[μ] g' :=
  hg.ae_eq hm hf hg'

example {f : ℝ → ℝ} (hf : Integrable f Measure.count) :
    HasUniqueCondExp (inferInstance : SigmaAlgebra ℝ) Measure.count f :=
  .of_isCondExp le_rfl hf (isCondExp_self hf.aestronglyMeasurable)

/-! Given the trivial σ-algebra, Lebesgue measure on `ℝ` is not σ-finite, and the indicator of
`[0, 1]` has no conditional expectation: a version is almost everywhere constant, integrable, hence
zero, but its integral must be `1`. -/

example : ¬∃ g, IsCondExp ⊥ (volume : Measure ℝ) ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) g := by
  rintro ⟨g, hg⟩
  have hf : Integrable ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  obtain ⟨g', hg'm, hgg'⟩ := hg.aestronglyMeasurable
  obtain ⟨c, rfl⟩ := stronglyMeasurable_bot_iff.1 hg'm
  have hc : c = 0 := by
    have hint : Integrable (fun _ : ℝ ↦ c) volume := (hg.integrable hf).congr hgg'
    by_contra hc
    exact (integrable_const_iff.1 hint).resolve_left hc |>.measure_univ_lt_top.ne (by simp)
  have h₀ : HasBochnerIntegral g 0 volume := by
    apply HasBochnerIntegral.zero.congr
    filter_upwards [hgg'] with x hx
    simpa [hc] using hx.symm
  have h₁ : HasBochnerIntegral ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ))
      (volume.real (Icc (0 : ℝ) 1)) volume :=
    (hasBochnerIntegral_one_restrict (by simp)).indicator measurableSet_Icc
  have he := hg.integral_eq hf
  rw [h₀.integral_eq, h₁.integral_eq] at he
  simp at he

/-- Conditioning on the trivial σ-algebra has a constant version on a nonzero finite
measure space. -/
example [IsFiniteMeasure μ] [NeZero μ] (hf : Integrable f μ) :
    IsCondExp ⊥ μ f (fun _ ↦ average μ f
      (.of_finite (NeZero.ne _) hf.bochnerIntegralExists)) :=
  isCondExp_bot _

/-- Conditioning on a zero measure leaves every version valid, although there is no average. -/
example : IsCondExp ⊥ (0 : Measure[m0] α) f g ∧ ¬ AverageExists f (0 : Measure[m0] α) :=
  ⟨isCondExp_zero_measure, fun h ↦ h.mass_ne_zero (by simp)⟩

/-! Martingales. -/

variable {ι : Type*} [Preorder ι] {ℱ : Filtration ι m0} {F : ι → α → ℝ}

/-- A martingale is its own conditional expectation, without σ-finiteness. -/
example (hF : Martingale F ℱ μ) {i j : ι} (hij : i ≤ j) : IsCondExp (ℱ i) μ (F j) (F i) :=
  hF.isCondExp hij

example (hF : Martingale F ℱ μ) {i j : ι} (hij : i ≤ j) {s : Set α} (hs : s ∈ ℱ i) :
    integral (μ.restrict s) (F i) (hF.integrable i).restrict.bochnerIntegralExists =
      integral (μ.restrict s) (F j) (hF.integrable j).restrict.bochnerIntegralExists :=
  hF.setIntegral_eq hij hs

/-- Every version of the conditional expectation of a submartingale dominates it. -/
example (hF : Submartingale F ℱ μ) {i j : ι} (hij : i ≤ j) (hg : IsCondExp (ℱ i) μ (F j) g) :
    F i ≤ᵐ[μ] g :=
  hF.ae_le_isCondExp hij hg

/-- The martingale transforms and the stopped processes of submartingales need no σ-finiteness. -/
example {𝒢 : Filtration ℕ m0} {f ξ : ℕ → α → ℝ} (hf : Submartingale f 𝒢 μ)
    (hξ : StronglyAdapted 𝒢 ξ) (hbdd : ∀ n x, ξ n x ≤ 1) (hnonneg : ∀ n x, 0 ≤ ξ n x) :
    Submartingale (fun n ↦ ∑ k ∈ Finset.range n, ξ k * (f (k + 1) - f k)) 𝒢 μ :=
  hf.sum_mul_sub hξ hbdd hnonneg

example {𝒢 : Filtration ℕ m0} {f : ℕ → α → ℝ} {τ : α → WithTop ℕ} (hf : Submartingale f 𝒢 μ)
    (hτ : IsStoppingTime 𝒢 τ) : Submartingale (stoppedProcess f τ) 𝒢 μ :=
  hf.stoppedProcess hτ
