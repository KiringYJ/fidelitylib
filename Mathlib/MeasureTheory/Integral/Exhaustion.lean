/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Bhavik Mehta
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Restriction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Limits on almost everywhere covers

An exhaustion by sets detects the integral of an integrable function when the partial
integrals are eventually defined. Convergence to a vector in the original target
is equivalent to the existence of the global integral with this value. The tail lemmas
require a family of actual integral values on a filter, including in incomplete targets.
-/

public section

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section AECover

variable {α ι : Type*} [SigmaAlgebra α] (μ : Measure α) (l : Filter ι)

/-- A sequence `φ` of subsets of `α` is a `MeasureTheory.AECover` w.r.t. a measure `μ` and a filter
`l` if almost every point (w.r.t. `μ`) of `α` eventually belongs to `φ n` (w.r.t. `l`), and if
each `φ n` is measurable.  This definition is a technical way to avoid duplicating a lot of
proofs.  It should be thought of as a sufficient condition for being able to interpret
`∫ x, f x ∂μ` (if it exists) as the limit of `∫ x in φ n, f x ∂μ` as `n` tends to `l`.
See for example `MeasureTheory.AECover.lintegral_tendsto_of_countably_generated`,
`MeasureTheory.AECover.integrable_of_integral_norm_tendsto` and
`MeasureTheory.AECover.integral_tendsto_of_countably_generated`. -/
structure AECover (φ : ι → Set α) : Prop where
  ae_eventually_mem : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ φ i
  protected measurableSet : ∀ i, MeasurableSet <| φ i

variable {μ} {l}

namespace AECover

/-!
## Operations on `AECover`s
-/

/-- Elementwise intersection of two `AECover`s is an `AECover`. -/
theorem inter {φ ψ : ι → Set α} (hφ : AECover μ l φ) (hψ : AECover μ l ψ) :
    AECover μ l (fun i ↦ φ i ∩ ψ i) where
  ae_eventually_mem := hψ.1.mp <| hφ.1.mono fun _ ↦ Eventually.and
  measurableSet _ := (hφ.2 _).inter (hψ.2 _)

theorem superset {φ ψ : ι → Set α} (hφ : AECover μ l φ) (hsub : ∀ i, φ i ⊆ ψ i)
    (hmeas : ∀ i, MeasurableSet (ψ i)) : AECover μ l ψ :=
  ⟨hφ.1.mono fun _x hx ↦ hx.mono fun i hi ↦ hsub i hi, hmeas⟩

theorem mono_ac {ν : Measure α} {φ : ι → Set α} (hφ : AECover μ l φ) (hle : ν ≪ μ) :
    AECover ν l φ := ⟨hle hφ.1, hφ.2⟩

theorem mono {ν : Measure α} {φ : ι → Set α} (hφ : AECover μ l φ) (hle : ν ≤ μ) :
    AECover ν l φ := hφ.mono_ac hle.absolutelyContinuous

end AECover

section MetricSpace

variable [PseudoMetricSpace α] [OpensSigmaAlgebra α]

theorem aecover_ball {x : α} {r : ι → ℝ} (hr : Tendsto r l atTop) :
    AECover μ l (fun i ↦ Metric.ball x (r i)) where
  measurableSet _ := Metric.isOpen_ball.measurableSet
  ae_eventually_mem := by
    filter_upwards with y
    filter_upwards [hr (Ioi_mem_atTop (dist x y))] with a ha using by simpa [dist_comm] using ha

theorem aecover_closedBall {x : α} {r : ι → ℝ} (hr : Tendsto r l atTop) :
    AECover μ l (fun i ↦ Metric.closedBall x (r i)) where
  measurableSet _ := Metric.isClosed_closedBall.measurableSet
  ae_eventually_mem := by
    filter_upwards with y
    filter_upwards [hr (Ici_mem_atTop (dist x y))] with a ha using by simpa [dist_comm] using ha

end MetricSpace

section Preorderα

variable [Preorder α] [TopologicalSpace α] [OrderClosedTopology α] [OpensSigmaAlgebra α]
  {a b : ι → α}

theorem aecover_Ici (ha : Tendsto a l atBot) : AECover μ l fun i => Ici (a i) where
  ae_eventually_mem := ae_of_all μ ha.eventually_le_atBot
  measurableSet _ := measurableSet_Ici

theorem aecover_Iic (hb : Tendsto b l atTop) : AECover μ l fun i => Iic <| b i where
  ae_eventually_mem := ae_of_all μ hb.eventually_ge_atTop
  measurableSet _ := measurableSet_Iic

theorem aecover_Icc (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) :
    AECover μ l fun i => Icc (a i) (b i) :=
  (aecover_Ici ha).inter (aecover_Iic hb)

end Preorderα

section LinearOrderα

variable [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [OpensSigmaAlgebra α]
  {a b : ι → α} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop)

include ha in
theorem aecover_Ioi [NoMinOrder α] : AECover μ l fun i => Ioi (a i) where
  ae_eventually_mem := ae_of_all μ ha.eventually_lt_atBot
  measurableSet _ := measurableSet_Ioi

include hb in
theorem aecover_Iio [NoMaxOrder α] : AECover μ l fun i => Iio (b i) where
  ae_eventually_mem := ae_of_all μ hb.eventually_gt_atTop
  measurableSet _ := measurableSet_Iio

include ha hb

theorem aecover_Ioo [NoMinOrder α] [NoMaxOrder α] : AECover μ l fun i => Ioo (a i) (b i) :=
  (aecover_Ioi ha).inter (aecover_Iio hb)

theorem aecover_Ioc [NoMinOrder α] : AECover μ l fun i => Ioc (a i) (b i) :=
  (aecover_Ioi ha).inter (aecover_Iic hb)

theorem aecover_Ico [NoMaxOrder α] : AECover μ l fun i => Ico (a i) (b i) :=
  (aecover_Ici ha).inter (aecover_Iio hb)

end LinearOrderα

section FiniteIntervals

variable [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [OpensSigmaAlgebra α]
  {a b c d : ι → α} {A B : α} (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
  (hc : Tendsto c l atBot) (hd : Tendsto d l atTop)

include ha in
theorem aecover_Ioi_of_Ioi : AECover (μ.restrict (Ioi A)) l fun i ↦ Ioi (a i) where
  ae_eventually_mem := (ae_restrict_mem measurableSet_Ioi).mono fun _x hx ↦ ha.eventually <|
    eventually_lt_nhds hx
  measurableSet _ := measurableSet_Ioi

include hb in
theorem aecover_Iio_of_Iio : AECover (μ.restrict (Iio B)) l fun i ↦ Iio (b i) where
  ae_eventually_mem := (ae_restrict_mem measurableSet_Iio).mono fun _x hx ↦ hb.eventually <|
    eventually_gt_nhds hx
  measurableSet _ := measurableSet_Iio

include ha in
theorem aecover_Ioi_of_Ici : AECover (μ.restrict (Ioi A)) l fun i ↦ Ici (a i) :=
  (aecover_Ioi_of_Ioi ha).superset (fun _ ↦ Ioi_subset_Ici_self) fun _ ↦ measurableSet_Ici

include hb in
theorem aecover_Iio_of_Iic : AECover (μ.restrict (Iio B)) l fun i ↦ Iic (b i) :=
  (aecover_Iio_of_Iio hb).superset (fun _ ↦ Iio_subset_Iic_self) fun _ ↦ measurableSet_Iic

include hb hc in
theorem aecover_Iio_of_Ico : AECover (μ.restrict (Iio B)) l fun i ↦ Ico (c i) (b i) where
  ae_eventually_mem := by
    refine (ae_restrict_mem measurableSet_Iio).mono fun _x hx ↦ ?_
    simp only [mem_Ico, eventually_and]
    exact ⟨hc.eventually (eventually_le_atBot _x), hb.eventually (eventually_gt_nhds hx)⟩
  measurableSet _ := measurableSet_Ico

include hd in
theorem aecover_Ici_of_Ico [NoMaxOrder α] : AECover (μ.restrict (Ici B)) l fun i ↦ Ico B (d i) where
  ae_eventually_mem := by
    refine (ae_restrict_mem measurableSet_Ici).mono fun _x hx ↦ ?_
    simp only [mem_Ico, eventually_and]
    exact⟨.of_forall fun i => hx, hd.eventually (eventually_gt_atTop _x)⟩
  measurableSet _ := measurableSet_Ico

include ha hb in
theorem aecover_Ioo_of_Ioo : AECover (μ.restrict <| Ioo A B) l fun i => Ioo (a i) (b i) :=
  ((aecover_Ioi_of_Ioi ha).mono <| Measure.restrict_mono Ioo_subset_Ioi_self le_rfl).inter
    ((aecover_Iio_of_Iio hb).mono <| Measure.restrict_mono Ioo_subset_Iio_self le_rfl)

include ha hb in
theorem aecover_Ioo_of_Icc : AECover (μ.restrict <| Ioo A B) l fun i => Icc (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).superset (fun _ ↦ Ioo_subset_Icc_self) fun _ ↦ measurableSet_Icc

include ha hb in
theorem aecover_Ioo_of_Ico : AECover (μ.restrict <| Ioo A B) l fun i => Ico (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).superset (fun _ ↦ Ioo_subset_Ico_self) fun _ ↦ measurableSet_Ico

include ha hb in
theorem aecover_Ioo_of_Ioc : AECover (μ.restrict <| Ioo A B) l fun i => Ioc (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).superset (fun _ ↦ Ioo_subset_Ioc_self) fun _ ↦ measurableSet_Ioc

variable [NullSingletonClass μ]

theorem aecover_Ioc_of_Icc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ioc A B) l fun i => Icc (a i) (b i) :=
  (aecover_Ioo_of_Icc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge

theorem aecover_Ioc_of_Ico (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ioc A B) l fun i => Ico (a i) (b i) :=
  (aecover_Ioo_of_Ico ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge

theorem aecover_Ioc_of_Ioc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ioc A B) l fun i => Ioc (a i) (b i) :=
  (aecover_Ioo_of_Ioc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge

theorem aecover_Ioc_of_Ioo (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ioc A B) l fun i => Ioo (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge

theorem aecover_Ico_of_Icc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ico A B) l fun i => Icc (a i) (b i) :=
  (aecover_Ioo_of_Icc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge

theorem aecover_Ico_of_Ico (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ico A B) l fun i => Ico (a i) (b i) :=
  (aecover_Ioo_of_Ico ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge

theorem aecover_Ico_of_Ioc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ico A B) l fun i => Ioc (a i) (b i) :=
  (aecover_Ioo_of_Ioc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge

theorem aecover_Ico_of_Ioo (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ico A B) l fun i => Ioo (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge

theorem aecover_Icc_of_Icc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Icc A B) l fun i => Icc (a i) (b i) :=
  (aecover_Ioo_of_Icc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Icc).ge

theorem aecover_Icc_of_Ico (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Icc A B) l fun i => Ico (a i) (b i) :=
  (aecover_Ioo_of_Ico ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Icc).ge

theorem aecover_Icc_of_Ioc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Icc A B) l fun i => Ioc (a i) (b i) :=
  (aecover_Ioo_of_Ioc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Icc).ge

theorem aecover_Icc_of_Ioo (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Icc A B) l fun i => Ioo (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Icc).ge

end FiniteIntervals

protected theorem AECover.restrict {φ : ι → Set α} (hφ : AECover μ l φ) {s : Set α} :
    AECover (μ.restrict s) l φ :=
  hφ.mono Measure.restrict_le_self

theorem aecover_restrict_of_ae_imp {s : Set α} {φ : ι → Set α} (hs : MeasurableSet s)
    (ae_eventually_mem : ∀ᵐ x ∂μ, x ∈ s → ∀ᶠ n in l, x ∈ φ n)
    (measurable : ∀ n, MeasurableSet <| φ n) : AECover (μ.restrict s) l φ where
  ae_eventually_mem := by rwa [ae_restrict_iff' hs]
  measurableSet := measurable

theorem AECover.inter_restrict {φ : ι → Set α} (hφ : AECover μ l φ) {s : Set α}
    (hs : MeasurableSet s) : AECover (μ.restrict s) l fun i => φ i ∩ s :=
  aecover_restrict_of_ae_imp hs
    (hφ.ae_eventually_mem.mono fun _x hx hxs => hx.mono fun _i hi => ⟨hi, hxs⟩) fun i =>
    (hφ.measurableSet i).inter hs

theorem AECover.ae_tendsto_indicator {β : Type*} [Zero β] [TopologicalSpace β] (f : α → β)
    {φ : ι → Set α} (hφ : AECover μ l φ) :
    ∀ᵐ x ∂μ, Tendsto (fun i => (φ i).indicator f x) l (𝓝 <| f x) :=
  hφ.ae_eventually_mem.mono fun _x hx =>
    tendsto_const_nhds.congr' <| hx.mono fun _n hn => (indicator_of_mem hn _).symm

theorem AECover.aemeasurable {β : Type*} [SigmaAlgebra β] [l.IsCountablyGenerated] [l.NeBot]
    {f : α → β} {φ : ι → Set α} (hφ : AECover μ l φ)
    (hfm : ∀ i, AEMeasurable f (μ.restrict <| φ i)) : AEMeasurable f μ := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have := aemeasurable_iUnion_iff.mpr fun n : ℕ => hfm (u n)
  rwa [Measure.restrict_eq_self_of_ae_mem] at this
  filter_upwards [hφ.ae_eventually_mem] with x hx using
    mem_iUnion.mpr (hu.eventually hx).exists

theorem AECover.aestronglyMeasurable {β : Type*} [TopologicalSpace β] [PseudoMetrizableSpace β]
    [l.IsCountablyGenerated] [l.NeBot] {f : α → β} {φ : ι → Set α} (hφ : AECover μ l φ)
    (hfm : ∀ i, AEStronglyMeasurable f (μ.restrict <| φ i)) : AEStronglyMeasurable f μ := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have := aestronglyMeasurable_iUnion_iff.mpr fun n : ℕ => hfm (u n)
  rwa [Measure.restrict_eq_self_of_ae_mem] at this
  filter_upwards [hφ.ae_eventually_mem] with x hx using mem_iUnion.mpr (hu.eventually hx).exists

end AECover

theorem AECover.comp_tendsto {α ι ι' : Type*} [SigmaAlgebra α] {μ : Measure α} {l : Filter ι}
    {l' : Filter ι'} {φ : ι → Set α} (hφ : AECover μ l φ) {u : ι' → ι} (hu : Tendsto u l' l) :
    AECover μ l' (φ ∘ u) where
  ae_eventually_mem := hφ.ae_eventually_mem.mono fun _x hx => hu.eventually hx
  measurableSet i := hφ.measurableSet (u i)

section AECoverUnionInterCountable

variable {α ι : Type*} [Countable ι] [SigmaAlgebra α] {μ : Measure α}

theorem AECover.biUnion_Iic_aecover [Preorder ι] {φ : ι → Set α} (hφ : AECover μ atTop φ) :
    AECover μ atTop fun n : ι => ⋃ (k) (_h : k ∈ Iic n), φ k :=
  hφ.superset (fun _ ↦ subset_biUnion_of_mem self_mem_Iic) fun _ ↦ .biUnion (to_countable _)
    fun _ _ ↦ (hφ.2 _)

theorem AECover.biInter_Ici_aecover [Preorder ι] {φ : ι → Set α}
    (hφ : AECover μ atTop φ) : AECover μ atTop fun n : ι => ⋂ (k) (_h : k ∈ Ici n), φ k where
  ae_eventually_mem := hφ.ae_eventually_mem.mono fun x h ↦ by
    simpa only [mem_iInter, mem_Ici, eventually_forall_ge_atTop]
  measurableSet _ := .biInter (to_countable _) fun n _ => hφ.measurableSet n

end AECoverUnionInterCountable

section Lintegral

variable {α ι : Type*} [SigmaAlgebra α] {μ : Measure α} {l : Filter ι}

private theorem lintegral_tendsto_of_monotone_of_nat {φ : ℕ → Set α} (hφ : AECover μ atTop φ)
    (hmono : Monotone φ) {f : α → ℝ≥0∞} (hfm : AEMeasurable f μ) :
    Tendsto (fun i => ∫⁻ x in φ i, f x ∂μ) atTop (𝓝 <| ∫⁻ x, f x ∂μ) :=
  let F n := (φ n).indicator f
  have key₁ : ∀ n, AEMeasurable (F n) μ := fun n => hfm.indicator (hφ.measurableSet n)
  have key₂ : ∀ᵐ x : α ∂μ, Monotone fun n => F n x := ae_of_all _ fun x _i _j hij => by
    dsimp [F]; grw [hmono hij]
  have key₃ : ∀ᵐ x : α ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := hφ.ae_tendsto_indicator f
  (lintegral_tendsto_of_tendsto_of_monotone key₁ key₂ key₃).congr fun n =>
    lintegral_indicator (hφ.measurableSet n) _

theorem AECover.lintegral_tendsto_of_nat {φ : ℕ → Set α} (hφ : AECover μ atTop φ) {f : α → ℝ≥0∞}
    (hfm : AEMeasurable f μ) : Tendsto (∫⁻ x in φ ·, f x ∂μ) atTop (𝓝 <| ∫⁻ x, f x ∂μ) := by
  have lim₁ := lintegral_tendsto_of_monotone_of_nat hφ.biInter_Ici_aecover
    (fun i j hij => biInter_subset_biInter_left (Ici_subset_Ici.mpr hij)) hfm
  have lim₂ := lintegral_tendsto_of_monotone_of_nat hφ.biUnion_Iic_aecover
    (fun i j hij => biUnion_subset_biUnion_left (Iic_subset_Iic.mpr hij)) hfm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim₁ lim₂ (fun n ↦ ?_) fun n ↦ ?_
  exacts [lintegral_mono_set (biInter_subset_of_mem self_mem_Ici),
    lintegral_mono_set (subset_biUnion_of_mem self_mem_Iic)]

theorem AECover.lintegral_tendsto_of_countably_generated [l.IsCountablyGenerated] {φ : ι → Set α}
    (hφ : AECover μ l φ) {f : α → ℝ≥0∞} (hfm : AEMeasurable f μ) :
    Tendsto (fun i => ∫⁻ x in φ i, f x ∂μ) l (𝓝 <| ∫⁻ x, f x ∂μ) :=
  tendsto_of_seq_tendsto fun _u hu => (hφ.comp_tendsto hu).lintegral_tendsto_of_nat hfm

theorem AECover.lintegral_eq_of_tendsto [l.NeBot] [l.IsCountablyGenerated] {φ : ι → Set α}
    (hφ : AECover μ l φ) {f : α → ℝ≥0∞} (I : ℝ≥0∞) (hfm : AEMeasurable f μ)
    (htendsto : Tendsto (fun i => ∫⁻ x in φ i, f x ∂μ) l (𝓝 I)) : ∫⁻ x, f x ∂μ = I :=
  tendsto_nhds_unique (hφ.lintegral_tendsto_of_countably_generated hfm) htendsto

theorem AECover.iSup_lintegral_eq_of_countably_generated [Nonempty ι] [l.NeBot]
    [l.IsCountablyGenerated] {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → ℝ≥0∞}
    (hfm : AEMeasurable f μ) : ⨆ i : ι, ∫⁻ x in φ i, f x ∂μ = ∫⁻ x, f x ∂μ := by
  have := hφ.lintegral_tendsto_of_countably_generated hfm
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun i => lintegral_mono' Measure.restrict_le_self le_rfl) fun w hw => ?_
  exact (this.eventually_const_lt hw).exists

end Lintegral

section Integrable

variable {α ι E : Type*} [SigmaAlgebra α] {μ : Measure α} {l : Filter ι} [NormedAddCommGroup E]

theorem AECover.integrable_of_lintegral_enorm_bounded [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ) (hfm : AEStronglyMeasurable f μ)
    (hbounded : ∀ᶠ i in l, ∫⁻ x in φ i, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal I) : Integrable f μ := by
  refine ⟨hfm, (le_of_tendsto ?_ hbounded).trans_lt ENNReal.ofReal_lt_top⟩
  exact hφ.lintegral_tendsto_of_countably_generated hfm.enorm

theorem AECover.integrable_of_lintegral_enorm_tendsto [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ) (hfm : AEStronglyMeasurable f μ)
    (htendsto : Tendsto (fun i => ∫⁻ x in φ i, ‖f x‖ₑ ∂μ) l (𝓝 <| .ofReal I)) :
    Integrable f μ := by
  refine hφ.integrable_of_lintegral_enorm_bounded (max 1 (I + 1)) hfm ?_
  refine htendsto.eventually (ge_mem_nhds ?_)
  refine (ENNReal.ofReal_lt_ofReal_iff (lt_max_of_lt_left zero_lt_one)).2 ?_
  exact lt_max_of_lt_right (lt_add_one I)

theorem AECover.integrable_of_lintegral_enorm_bounded' [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ≥0) (hfm : AEStronglyMeasurable f μ)
    (hbounded : ∀ᶠ i in l, ∫⁻ x in φ i, ‖f x‖ₑ ∂μ ≤ I) : Integrable f μ :=
  hφ.integrable_of_lintegral_enorm_bounded I hfm
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hbounded)

theorem AECover.integrable_of_lintegral_enorm_tendsto' [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ≥0) (hfm : AEStronglyMeasurable f μ)
    (htendsto : Tendsto (fun i => ∫⁻ x in φ i, ‖f x‖ₑ ∂μ) l (𝓝 I)) : Integrable f μ :=
  hφ.integrable_of_lintegral_enorm_tendsto I hfm
    (by simpa only [ENNReal.ofReal_coe_nnreal] using htendsto)

theorem AECover.integrable_of_integral_norm_bounded [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (hbounded : ∀ᶠ i in l, integral (μ.restrict (φ i)) (fun x ↦ ‖f x‖)
      (hfi i).norm.bochnerIntegralExists ≤ I) : Integrable f μ := by
  have hfm := hφ.aestronglyMeasurable fun i ↦ (hfi i).aestronglyMeasurable
  refine hφ.integrable_of_lintegral_enorm_bounded I hfm (hbounded.mono fun i hi ↦ ?_)
  rw [← ofReal_integral_norm_eq_lintegral_enorm (hfi i)]
  exact ENNReal.ofReal_le_ofReal hi

theorem AECover.integrable_of_integral_norm_tendsto [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (htendsto : Tendsto (fun i ↦ integral (μ.restrict (φ i)) (fun x ↦ ‖f x‖)
      (hfi i).norm.bochnerIntegralExists) l (𝓝 I)) : Integrable f μ :=
  let ⟨I', hI'⟩ := htendsto.isBoundedUnder_le
  hφ.integrable_of_integral_norm_bounded I' hfi hI'

theorem AECover.integrable_of_integral_bounded_of_nonneg_ae [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → ℝ} (I : ℝ) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (hnng : ∀ᵐ x ∂μ, 0 ≤ f x) (hbounded : ∀ᶠ i in l,
      integral (μ.restrict (φ i)) f (Integrable.bochnerIntegralExists (hfi i)) ≤ I) :
    Integrable f μ :=
  hφ.integrable_of_integral_norm_bounded I hfi <| hbounded.mono fun i hi ↦
    (integral_congr_ae (ae_restrict_of_ae <| hnng.mono fun _ ↦ Real.norm_of_nonneg)
      (hfi i).norm.bochnerIntegralExists).le.trans hi

theorem AECover.integrable_of_integral_tendsto_of_nonneg_ae [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → ℝ} (I : ℝ) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (hnng : ∀ᵐ x ∂μ, 0 ≤ f x)
    (htendsto : Tendsto (fun i ↦ integral (μ.restrict (φ i)) f
      (Integrable.bochnerIntegralExists (hfi i))) l (𝓝 I)) : Integrable f μ :=
  let ⟨I', hI'⟩ := htendsto.isBoundedUnder_le
  hφ.integrable_of_integral_bounded_of_nonneg_ae I' hfi hnng hI'

end Integrable

section Integral

variable {α ι E : Type*} [SigmaAlgebra α] {μ : Measure α} {l : Filter ι} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {φ : ι → Set α} {f : α → E} {v : E} {F : ι → E} [l.IsCountablyGenerated]

/-- On a cover, only the eventual values of the restricted integrals enter the limit. -/
theorem AECover.integral_tendsto_of_countably_generated (hφ : AECover μ l φ)
    (hfi : HasBochnerIntegral f v μ)
    (hF : ∀ᶠ i in l, HasBochnerIntegral f (F i) (μ.restrict (φ i))) :
    Tendsto F l (𝓝 v) :=
  hfi.tendsto_of_dominated_convergence
    (hF.mono fun i hi ↦ hi.indicator (hφ.measurableSet i)) hfi.integrable.norm
    (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
    (hφ.ae_tendsto_indicator f)

/-- Convergence of the restricted values to a vector in the original space proves
descent, provided that the function is integrable in norm on the whole space. -/
theorem AECover.hasBochnerIntegral_of_tendsto [l.NeBot] (hφ : AECover μ l φ)
    (hfi : Integrable f μ) (hF : ∀ᶠ i in l, HasBochnerIntegral f (F i) (μ.restrict (φ i)))
    (h : Tendsto F l (𝓝 v)) : HasBochnerIntegral f v μ := by
  let T : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have ht := hφ.integral_tendsto_of_countably_generated
    (F := T ∘ F) (T.integrable_comp hfi).hasBochnerIntegral
    (hF.mono fun _ hi ↦ hi.continuousLinearMap T)
  refine ⟨hfi, ?_⟩
  rw [L1.completedIntegral_apply]
  exact tendsto_nhds_unique ht ((T.continuous.tendsto v).comp h)

theorem AECover.integral_eq_of_tendsto [l.NeBot] (hφ : AECover μ l φ)
    (hfi : Integrable f μ) (hF : ∀ᶠ i in l, HasBochnerIntegral f (F i) (μ.restrict (φ i)))
    (h : Tendsto F l (𝓝 v)) :
    integral μ f (hφ.hasBochnerIntegral_of_tendsto hfi hF h).bochnerIntegralExists = v :=
  (hφ.hasBochnerIntegral_of_tendsto hfi hF h).integral_eq

theorem AECover.integral_eq_of_tendsto_of_nonneg_ae [l.NeBot] (hφ : AECover μ l φ)
    {f : α → ℝ} (I : ℝ) (hnng : ∀ᵐ x ∂μ, 0 ≤ f x) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (htendsto : Tendsto (fun i ↦ integral (μ.restrict (φ i)) f
      (Integrable.bochnerIntegralExists (hfi i))) l (𝓝 I)) :
    integral μ f (hφ.integrable_of_integral_tendsto_of_nonneg_ae I hfi hnng
      htendsto).bochnerIntegralExists = I :=
  hφ.integral_eq_of_tendsto
    (hφ.integrable_of_integral_tendsto_of_nonneg_ae I hfi hnng htendsto)
    (.of_forall fun _ ↦ hasBochnerIntegral_integral _) htendsto

end Integral

section IntegrableOfIntervalIntegral

variable {ι E : Type*} {μ : Measure ℝ} {l : Filter ι} [Filter.NeBot l] [IsCountablyGenerated l]
  [NormedAddCommGroup E] {a b : ι → ℝ} {f : ℝ → E}

theorem integrable_of_intervalIntegral_norm_bounded (I : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc (a i) (b i)) μ) (ha : Tendsto a l atBot)
    (hb : Tendsto b l atTop) (h : ∀ᶠ i in l, ∃ v,
      HasIntervalIntegral (fun x ↦ ‖f x‖) v μ (a i) (b i) ∧ v ≤ I) : Integrable f μ := by
  refine (aecover_Ioc ha hb).integrable_of_integral_norm_bounded I hfi ?_
  filter_upwards [ha.eventually (eventually_le_atBot 0),
    hb.eventually (eventually_ge_atTop 0), h] with i hai hbi hi
  obtain ⟨v, hv, hvI⟩ := hi
  exact ((hasIntervalIntegral_iff_of_le (hai.trans hbi)).mp hv).integral_eq.trans_le hvI

theorem integrable_of_intervalIntegral_norm_tendsto (I : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc (a i) (b i)) μ) (ha : Tendsto a l atBot)
    (hb : Tendsto b l atTop) {V : ι → ℝ}
    (hV : ∀ᶠ i in l, HasIntervalIntegral (fun x ↦ ‖f x‖) (V i) μ (a i) (b i))
    (h : Tendsto V l (𝓝 I)) : Integrable f μ := by
  obtain ⟨I', hI'⟩ := h.isBoundedUnder_le
  exact integrable_of_intervalIntegral_norm_bounded I' hfi ha hb
    ((hV.and hI').mono fun i hi ↦ ⟨V i, hi⟩)

theorem integrableOn_Iic_of_intervalIntegral_norm_bounded (I b : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc (a i) b) μ) (ha : Tendsto a l atBot)
    (h : ∀ᶠ i in l, ∃ v, HasIntervalIntegral (fun x ↦ ‖f x‖) v μ (a i) b ∧ v ≤ I) :
    IntegrableOn f (Iic b) μ := by
  have hφ : AECover (μ.restrict (Iic b)) l _ := aecover_Ioi ha
  have hi : ∀ i, IntegrableOn f (Ioi (a i)) (μ.restrict (Iic b)) := by
    intro i
    rw [IntegrableOn, Measure.restrict_restrict (hφ.measurableSet i)]
    exact hfi i
  refine hφ.integrable_of_integral_norm_bounded I hi ?_
  filter_upwards [ha.eventually (eventually_le_atBot b), h] with i hi' h
  obtain ⟨v, hv, hvI⟩ := h
  have he : HasBochnerIntegral (fun x ↦ ‖f x‖) v
      ((μ.restrict (Iic b)).restrict (Ioi (a i))) := by
    rw [Measure.restrict_restrict (hφ.measurableSet i)]
    exact (hasIntervalIntegral_iff_of_le hi').mp hv
  exact he.integral_eq.trans_le hvI

theorem integrableOn_Iic_of_intervalIntegral_norm_tendsto (I b : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc (a i) b) μ) (ha : Tendsto a l atBot) {V : ι → ℝ}
    (hV : ∀ᶠ i in l, HasIntervalIntegral (fun x ↦ ‖f x‖) (V i) μ (a i) b)
    (h : Tendsto V l (𝓝 I)) : IntegrableOn f (Iic b) μ := by
  obtain ⟨I', hI'⟩ := h.isBoundedUnder_le
  exact integrableOn_Iic_of_intervalIntegral_norm_bounded I' b hfi ha
    ((hV.and hI').mono fun i hi ↦ ⟨V i, hi⟩)

theorem integrableOn_Ioi_of_intervalIntegral_norm_bounded (I a : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc a (b i)) μ) (hb : Tendsto b l atTop)
    (h : ∀ᶠ i in l, ∃ v, HasIntervalIntegral (fun x ↦ ‖f x‖) v μ a (b i) ∧ v ≤ I) :
    IntegrableOn f (Ioi a) μ := by
  have hφ : AECover (μ.restrict (Ioi a)) l _ := aecover_Iic hb
  have hi : ∀ i, IntegrableOn f (Iic (b i)) (μ.restrict (Ioi a)) := by
    intro i
    rw [IntegrableOn, Measure.restrict_restrict (hφ.measurableSet i), inter_comm]
    exact hfi i
  refine hφ.integrable_of_integral_norm_bounded I hi ?_
  filter_upwards [hb.eventually (eventually_ge_atTop a), h] with i hi' h
  obtain ⟨v, hv, hvI⟩ := h
  have he : HasBochnerIntegral (fun x ↦ ‖f x‖) v
      ((μ.restrict (Ioi a)).restrict (Iic (b i))) := by
    rw [Measure.restrict_restrict (hφ.measurableSet i), inter_comm]
    exact (hasIntervalIntegral_iff_of_le hi').mp hv
  exact he.integral_eq.trans_le hvI

theorem integrableOn_Ioi_of_intervalIntegral_norm_tendsto (I a : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc a (b i)) μ) (hb : Tendsto b l atTop) {V : ι → ℝ}
    (hV : ∀ᶠ i in l, HasIntervalIntegral (fun x ↦ ‖f x‖) (V i) μ a (b i))
    (h : Tendsto V l (𝓝 I)) : IntegrableOn f (Ioi a) μ := by
  obtain ⟨I', hI'⟩ := h.isBoundedUnder_le
  exact integrableOn_Ioi_of_intervalIntegral_norm_bounded I' a hfi hb
    ((hV.and hI').mono fun i hi ↦ ⟨V i, hi⟩)

theorem integrableOn_Ioc_of_intervalIntegral_norm_bounded {I a₀ b₀ : ℝ}
    (hfi : ∀ i, IntegrableOn f <| Ioc (a i) (b i)) (ha : Tendsto a l <| 𝓝 a₀)
    (hb : Tendsto b l <| 𝓝 b₀)
    (h : ∀ᶠ i in l, integral (volume.restrict (Ioc (a i) (b i))) (fun x ↦ ‖f x‖)
      (hfi i).norm.bochnerIntegralExists ≤ I) :
    IntegrableOn f (Ioc a₀ b₀) := by
  refine (aecover_Ioc_of_Ioc ha hb).integrable_of_integral_norm_bounded I
    (fun i => (hfi i).restrict) (h.mono fun i hi ↦ ?_)
  rw [integral_norm_eq_lintegral_enorm ((hfi i).restrict)]
  rw [integral_norm_eq_lintegral_enorm (hfi i)] at hi
  exact (ENNReal.toReal_mono ((hfi i).hasFiniteIntegral.ne)
    (lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl)).trans hi

theorem integrableOn_Ioc_of_intervalIntegral_norm_bounded_left {I a₀ b : ℝ}
    (hfi : ∀ i, IntegrableOn f <| Ioc (a i) b) (ha : Tendsto a l <| 𝓝 a₀)
    (h : ∀ᶠ i in l, integral (volume.restrict (Ioc (a i) b)) (fun x ↦ ‖f x‖)
      (hfi i).norm.bochnerIntegralExists ≤ I) : IntegrableOn f (Ioc a₀ b) :=
  integrableOn_Ioc_of_intervalIntegral_norm_bounded hfi ha tendsto_const_nhds h

theorem integrableOn_Ioc_of_intervalIntegral_norm_bounded_right {I a b₀ : ℝ}
    (hfi : ∀ i, IntegrableOn f <| Ioc a (b i)) (hb : Tendsto b l <| 𝓝 b₀)
    (h : ∀ᶠ i in l, integral (volume.restrict (Ioc a (b i))) (fun x ↦ ‖f x‖)
      (hfi i).norm.bochnerIntegralExists ≤ I) : IntegrableOn f (Ioc a b₀) :=
  integrableOn_Ioc_of_intervalIntegral_norm_bounded hfi tendsto_const_nhds hb h

end IntegrableOfIntervalIntegral

section IntegralOfIntervalIntegral

variable {ι E : Type*} {μ : Measure ℝ} {l : Filter ι} [IsCountablyGenerated l]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ι → ℝ} {f : ℝ → E} {V : ι → E} {v : E}

/-- Exhaustion by bounded intervals needs the restriction values only eventually. -/
theorem intervalIntegral_tendsto_integral (hfi : HasBochnerIntegral f v μ)
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop)
    (hV : ∀ᶠ i in l, HasIntervalIntegral f (V i) μ (a i) (b i)) : Tendsto V l (𝓝 v) := by
  refine (aecover_Ioc ha hb).integral_tendsto_of_countably_generated hfi ?_
  filter_upwards [ha.eventually (eventually_le_atBot 0),
    hb.eventually (eventually_ge_atTop 0), hV] with i hai hbi hi
  exact (hasIntervalIntegral_iff_of_le (hai.trans hbi)).mp hi

private theorem tendsto_tail_zero {s : ι → Set ℝ}
    (hs : ∀ i, MeasurableSet (s i)) (hsmall : ∀ i, ∀ᶠ j in l, s j ⊆ s i)
    (hexit : ∀ x, ∀ᶠ i in l, x ∉ s i)
    (hV : ∀ᶠ i in l, HasBochnerIntegral f (V i) (μ.restrict (s i))) :
    Tendsto V l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨i, hi⟩ := hV.exists
  refine HasBochnerIntegral.zero.tendsto_of_dominated_convergence
    (F := fun j ↦ (s j).indicator f) (μ := μ)
    (hV.mono fun j hj ↦ hj.indicator (hs j)) (hi.indicator (hs i)).integrable.norm ?_ ?_
  · refine (hsmall i).mono fun j hj ↦ ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ s j
    · simp [hx, hj hx]
    · simp [hx]
  · exact ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
      ((hexit x).mono fun _ hx ↦ (indicator_of_notMem hx f).symm)

theorem intervalIntegral_tendsto_integral_Iic (b : ℝ)
    (hf : HasBochnerIntegral f v (μ.restrict (Iic b))) (ha : Tendsto a l atBot)
    (hV : ∀ᶠ i in l, HasIntervalIntegral f (V i) μ (a i) b) : Tendsto V l (𝓝 v) := by
  refine (aecover_Ioi ha).integral_tendsto_of_countably_generated hf ?_
  filter_upwards [ha.eventually (eventually_le_atBot b), hV] with i hi hv
  rw [Measure.restrict_restrict measurableSet_Ioi]
  exact (hasIntervalIntegral_iff_of_le hi).mp hv

theorem tendsto_integral_Ico_integral_Iio (b : ℝ)
    (hf : HasBochnerIntegral f v (μ.restrict (Iio b))) (ha : Tendsto a l atBot)
    (hV : ∀ᶠ i in l, HasBochnerIntegral f (V i) (μ.restrict (Ico (a i) b))) :
    Tendsto V l (𝓝 v) := by
  refine (aecover_Iio_of_Ico tendsto_const_nhds ha).integral_tendsto_of_countably_generated hf ?_
  simpa using hV

theorem tendsto_integral_Iic_zero (ha : Tendsto a l atBot)
    (hV : ∀ᶠ i in l, HasBochnerIntegral f (V i) (μ.restrict (Iic (a i)))) :
    Tendsto V l (𝓝 0) := by
  refine tendsto_tail_zero (fun _ ↦ measurableSet_Iic) ?_ ?_ hV
  · exact fun i ↦ (ha.eventually (eventually_le_atBot (a i))).mono fun _ h ↦ Iic_subset_Iic.mpr h
  · exact fun x ↦ (ha.eventually (eventually_lt_atBot x)).mono fun _ h ↦
      not_le.mpr h

theorem tendsto_integral_Iio_zero (ha : Tendsto a l atBot)
    (hV : ∀ᶠ i in l, HasBochnerIntegral f (V i) (μ.restrict (Iio (a i)))) :
    Tendsto V l (𝓝 0) := by
  refine tendsto_tail_zero (fun _ ↦ measurableSet_Iio) ?_ ?_ hV
  · exact fun i ↦ (ha.eventually (eventually_le_atBot (a i))).mono fun _ h ↦ Iio_subset_Iio h
  · exact fun x ↦ (ha.eventually (eventually_lt_atBot x)).mono fun _ h ↦
      not_lt.mpr h.le

theorem intervalIntegral_tendsto_integral_Ioi (a : ℝ)
    (hf : HasBochnerIntegral f v (μ.restrict (Ioi a))) (hb : Tendsto b l atTop)
    (hV : ∀ᶠ i in l, HasIntervalIntegral f (V i) μ a (b i)) : Tendsto V l (𝓝 v) := by
  refine (aecover_Iic hb).integral_tendsto_of_countably_generated hf ?_
  filter_upwards [hb.eventually (eventually_ge_atTop a), hV] with i hi hv
  rw [Measure.restrict_restrict measurableSet_Iic, inter_comm]
  exact (hasIntervalIntegral_iff_of_le hi).mp hv

theorem tendsto_integral_Ico_integral_Ici (b : ℝ)
    (hf : HasBochnerIntegral f v (μ.restrict (Ici b))) (ha : Tendsto a l atTop)
    (hV : ∀ᶠ i in l, HasBochnerIntegral f (V i) (μ.restrict (Ico b (a i)))) :
    Tendsto V l (𝓝 v) := by
  refine (aecover_Ici_of_Ico ha).integral_tendsto_of_countably_generated hf ?_
  simpa using hV

theorem tendsto_integral_Ioi_zero (ha : Tendsto a l atTop)
    (hV : ∀ᶠ i in l, HasBochnerIntegral f (V i) (μ.restrict (Ioi (a i)))) :
    Tendsto V l (𝓝 0) := by
  refine tendsto_tail_zero (fun _ ↦ measurableSet_Ioi) ?_ ?_ hV
  · exact fun i ↦ (ha.eventually (eventually_ge_atTop (a i))).mono fun _ h ↦ Ioi_subset_Ioi h
  · exact fun x ↦ (ha.eventually (eventually_gt_atTop x)).mono fun _ h ↦
      not_lt.mpr h.le

theorem tendsto_integral_Ici_zero (ha : Tendsto a l atTop)
    (hV : ∀ᶠ i in l, HasBochnerIntegral f (V i) (μ.restrict (Ici (a i)))) :
    Tendsto V l (𝓝 0) := by
  refine tendsto_tail_zero (fun _ ↦ measurableSet_Ici) ?_ ?_ hV
  · exact fun i ↦ (ha.eventually (eventually_ge_atTop (a i))).mono fun _ h ↦ Ici_subset_Ici.mpr h
  · exact fun x ↦ (ha.eventually (eventually_gt_atTop x)).mono fun _ h ↦
      not_le.mpr h

end IntegralOfIntervalIntegral

end MeasureTheory
