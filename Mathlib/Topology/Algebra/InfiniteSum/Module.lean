/-
Copyright (c) 2020 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Yury Kudryashov, Frédéric Dupuis
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.Module.Equiv

/-! # Infinite sums in topological vector spaces -/

@[expose] public section

variable {α β γ : Type*}

open Function

section ConstSMul

variable [TopologicalSpace α] [AddCommMonoid α] [DistribSMul γ α]
  [ContinuousConstSMul γ α] {f : β → α} {L : SummationFilter β}

theorem HasSum.const_smul {a : α} (b : γ) (hf : HasSum f a L) :
    HasSum (fun i ↦ b • f i) (b • a) L :=
  hf.map (DistribSMul.toAddMonoidHom α _) <| continuous_const_smul _

theorem Summable.const_smul (b : γ) (hf : Summable f L) : Summable (fun i ↦ b • f i) L :=
  let ⟨_, ha⟩ := hf
  (ha.const_smul _).summable

/-- Infinite sums commute with scalar multiplication. Version for scalars living in a `Monoid`, but
  requiring a summability hypothesis. -/
protected theorem Summable.tsum_const_smul [T2Space α] [L.NeBot] (b : γ) (hf : Summable f L) :
    tsum _ L (hf.const_smul b).hasUniqueSum = b • tsum f L hf.hasUniqueSum :=
  (hf.hasSum.const_smul _).tsum_eq

/-- Multiplication by a group element carries uniquely summable families to uniquely
summable families. -/
lemma tsum_const_smul' {γ : Type*} [Group γ] [DistribMulAction γ α] [ContinuousConstSMul γ α]
    (g : γ) {hf : HasUniqueSum f L} :
    tsum (fun i ↦ g • f i) L
      (hf.map_equiv (DistribMulAction.toAddEquiv α g) (continuous_const_smul g)
        (continuous_const_smul g⁻¹)) = g • tsum f L hf :=
  (hf.map_equiv (DistribMulAction.toAddEquiv α g) (continuous_const_smul g)
    (continuous_const_smul g⁻¹)).tsum_eq (hf.hasSum.const_smul g)

/-- Scalar multiplication of a summable family over a division semiring. -/
lemma tsum_const_smul'' {γ : Type*} [DivisionSemiring γ] [Module γ α] [ContinuousConstSMul γ α]
    [T2Space α] [L.NeBot] (g : γ) {hf : Summable f L} :
    tsum _ L (hf.const_smul g).hasUniqueSum = g • tsum f L hf.hasUniqueSum :=
  hf.tsum_const_smul g

end ConstSMul



variable {ι κ R R₂ M M₂ : Type*}

section SMulConst

variable [Semiring R] [TopologicalSpace R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [ContinuousSMul R M] {f : ι → R} {L : SummationFilter ι}

theorem HasSum.smul_const {r : R} (hf : HasSum f r L) (a : M) :
    HasSum (fun z ↦ f z • a) (r • a) L :=
  hf.map ((smulAddHom R M).flip a) (continuous_id.smul continuous_const)

theorem Summable.smul_const (hf : Summable f L) (a : M) : Summable (fun z ↦ f z • a) L :=
  let ⟨_, ha⟩ := hf
  (ha.smul_const _).summable

protected theorem Summable.tsum_smul_const [T2Space R] [T2Space M] [L.NeBot]
    (hf : Summable f L) (a : M) :
    tsum _ L (hf.smul_const a).hasUniqueSum = (tsum f L hf.hasUniqueSum) • a :=
  (hf.hasSum.smul_const _).tsum_eq

end SMulConst

/-!
Note we cannot derive the `mul` lemmas from these `smul` lemmas, as the `mul` versions do not
require associativity, but `Module` does.
-/
section tsum_smul_tsum

variable [Semiring R] [AddCommMonoid M] [Module R M]
variable [TopologicalSpace R] [TopologicalSpace M] [T3Space M]
variable [ContinuousAdd M] [ContinuousSMul R M]
variable {f : ι → R} {g : κ → M} {s : R} {t u : M}

theorem HasSum.smul_eq (hf : HasSum f s) (hg : HasSum g t)
    (hfg : HasSum (fun x : ι × κ ↦ f x.1 • g x.2) u) : s • t = u :=
  have key₁ : HasSum (fun i ↦ f i • t) (s • t) := hf.smul_const t
  have : ∀ i : ι, HasSum (fun c : κ ↦ f i • g c) (f i • t) := fun i ↦ hg.const_smul (f i)
  have key₂ : HasSum (fun i ↦ f i • t) u := HasSum.prod_fiberwise hfg this
  key₁.unique key₂

theorem HasSum.smul (hf : HasSum f s) (hg : HasSum g t)
    (hfg : Summable fun x : ι × κ ↦ f x.1 • g x.2) :
    HasSum (fun x : ι × κ ↦ f x.1 • g x.2) (s • t) :=
  let ⟨_u, hu⟩ := hfg
  (hf.smul_eq hg hu).symm ▸ hu

/-- Scalar product of two infinite sums indexed by arbitrary types. -/
theorem tsum_smul_tsum [T2Space R] (hf : Summable f) (hg : Summable g)
    (hfg : Summable fun x : ι × κ ↦ f x.1 • g x.2) :
    tsum f _ hf.hasUniqueSum • tsum g _ hg.hasUniqueSum = tsum _ _ hfg.hasUniqueSum :=
  hf.hasSum.smul_eq hg.hasSum hfg.hasSum

end tsum_smul_tsum

section HasSum

-- Results in this section hold for continuous additive monoid homomorphisms or equivalences but we
-- don't have bundled continuous additive homomorphisms.
variable [Semiring R] [Semiring R₂] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂]
  [TopologicalSpace M] [TopologicalSpace M₂] {σ : R →+* R₂} {σ' : R₂ →+* R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ] {L : SummationFilter ι}

/-- Applying a continuous linear map commutes with taking an (infinite) sum. -/
protected theorem ContinuousLinearMap.hasSum {f : ι → M} (φ : M →SL[σ] M₂) {x : M}
    (hf : HasSum f x L) : HasSum (fun b : ι ↦ φ (f b)) (φ x) L := by
  simpa only using! hf.map φ.toLinearMap.toAddMonoidHom φ.continuous

alias HasSum.mapL := ContinuousLinearMap.hasSum

protected theorem ContinuousLinearMap.summable {f : ι → M} (φ : M →SL[σ] M₂) (hf : Summable f L) :
    Summable (fun b : ι ↦ φ (f b)) L :=
  let ⟨_, ha⟩ := hf
  (ha.mapL φ).summable

alias Summable.mapL := ContinuousLinearMap.summable

protected theorem ContinuousLinearMap.map_tsum [T2Space M] [T2Space M₂] [L.NeBot]
    {f : ι → M} (φ : M →SL[σ] M₂)
    (hf : Summable f L) : φ (tsum f L hf.hasUniqueSum) = tsum _ L (φ.summable hf).hasUniqueSum :=
  (hf.hasSum.mapL φ).tsum_eq.symm

/-- Applying a continuous linear map commutes with taking an (infinite) sum. -/
protected theorem ContinuousLinearEquiv.hasSum {f : ι → M} (e : M ≃SL[σ] M₂) {y : M₂} :
    HasSum (fun b : ι ↦ e (f b)) y L ↔ HasSum f (e.symm y) L :=
  ⟨fun h ↦ by simpa only [e.symm.coe_coe, e.symm_apply_apply] using h.mapL (e.symm : M₂ →SL[σ'] M),
    fun h ↦ by simpa only [e.coe_coe, e.apply_symm_apply] using (e : M →SL[σ] M₂).hasSum h⟩

/-- Applying a continuous linear map commutes with taking an (infinite) sum. -/
protected theorem ContinuousLinearEquiv.hasSum' {f : ι → M} (e : M ≃SL[σ] M₂) {x : M} :
    HasSum (fun b : ι ↦ e (f b)) (e x) L ↔ HasSum f x L := by
  rw [e.hasSum, ContinuousLinearEquiv.symm_apply_apply]

protected theorem ContinuousLinearEquiv.summable {f : ι → M} (e : M ≃SL[σ] M₂) :
    (Summable (fun b : ι ↦ e (f b)) L) ↔ Summable f L :=
  ⟨fun ⟨_, ha⟩ ↦ (e.hasSum.1 ha).summable, (e : M →SL[σ] M₂).summable⟩

theorem ContinuousLinearEquiv.hasUniqueSum {f : ι → M} (e : M ≃SL[σ] M₂)
    (hf : HasUniqueSum f L) : HasUniqueSum (fun b ↦ e (f b)) L := by
  refine ⟨_, e.hasSum'.mpr hf.hasSum, fun y hy ↦ ?_⟩
  exact (e.eq_symm_apply.mp (hf.tsum_eq (e.hasSum.mp hy))).symm

protected theorem ContinuousLinearEquiv.map_tsum {f : ι → M} (e : M ≃SL[σ] M₂)
    {hf : HasUniqueSum f L} :
    e (tsum f L hf) = tsum _ L (e.hasUniqueSum hf) :=
  ((e.hasUniqueSum hf).tsum_eq (e.hasSum'.mpr hf.hasSum)).symm

theorem ContinuousLinearEquiv.tsum_eq_iff {f : ι → M} (e : M ≃SL[σ] M₂) {y : M₂}
    {hf : HasUniqueSum f L} :
    tsum _ L (e.hasUniqueSum hf) = y ↔ tsum f L hf = e.symm y := by
  rw [← e.map_tsum, e.eq_symm_apply]

end HasSum



section automorphize

variable {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [T2Space M] {R : Type*}
  [DivisionRing R] [Module R M] [ContinuousConstSMul R M]

/-- Given a group `α` acting on a type `β`, and a function `f : β → M`, we "automorphize" `f` to a
  function `β ⧸ α → M` by summing over `α` orbits, `b ↦ ∑' (a : α), f(a • b)`. -/
@[to_additive /-- Given an additive group `α` acting on a type `β`, and a function `f : β → M`,
  we automorphize `f` to a function `β ⧸ α → M` by summing over `α` orbits,
  `b ↦ ∑' (a : α), f(a • b)`. -/]
noncomputable def MulAction.automorphize [Group α] [MulAction α β] (f : β → M)
    (hf : ∀ b, HasUniqueSum (fun a : α ↦ f (a • b))) :
    Quotient (MulAction.orbitRel α β) → M := by
  refine @Quotient.lift _ _ (_) (fun b ↦ tsum _ _ (hf b)) ?_
  intro b₁ b₂ ⟨a, (ha : a • b₂ = b₁)⟩
  subst b₁
  apply (hf _).tsum_eq
  simpa only [Function.comp_def, Equiv.coe_mulRight, mul_smul] using
    ((Equiv.mulRight a).hasSum_iff.mpr (hf b₂).hasSum)

omit [T2Space M] in
@[to_additive (dont_translate := R) hasSum_automorphize_smul]
lemma MulAction.hasSum_automorphize_smul [Group α] [MulAction α β] (f : β → M)
    (g : Quotient (MulAction.orbitRel α β) → R)
    (hf : ∀ b, HasUniqueSum (fun a : α ↦ f (a • b))) (b : β) :
    HasSum (fun a : α ↦ g (Quotient.mk (MulAction.orbitRel α β) (a • b)) • f (a • b))
      (g (Quotient.mk (MulAction.orbitRel α β) b) • tsum _ _ (hf b)) := by
  refine ((hf b).hasSum.const_smul _).congr_fun fun a ↦ ?_
  have h : Quotient.mk (MulAction.orbitRel α β) (a • b) =
      Quotient.mk (MulAction.orbitRel α β) b :=
    (@Quotient.eq _ (MulAction.orbitRel α β) (a • b) b).mpr ⟨a, rfl⟩
  rw [h]

/-- Automorphization of a function into an `R`-`Module` distributes, that is, commutes with the
`R`-scalar multiplication. -/
@[to_additive (dont_translate := R) automorphize_smul_left /--
Automorphization of a function into an `R`-`Module` distributes, that is, commutes with the
`R`-scalar multiplication. -/]
lemma MulAction.automorphize_smul_left [Group α] [MulAction α β] (f : β → M)
    (g : Quotient (MulAction.orbitRel α β) → R)
    (hf : ∀ b, HasUniqueSum (fun a : α ↦ f (a • b))) :
    MulAction.automorphize (α := α) ((g ∘ Quotient.mk (MulAction.orbitRel α β)) • f)
        (fun b ↦ (MulAction.hasSum_automorphize_smul f g hf b).hasUniqueSum)
      = g • MulAction.automorphize (α := α) f hf := by
  funext x
  induction x using Quotient.inductionOn with
  | _ b => exact (MulAction.hasSum_automorphize_smul f g hf b).tsum_eq

section

variable {G : Type*} [Group G] {Γ : Subgroup G}

/-- Given a subgroup `Γ` of a group `G`, and a function `f : G → M`, we "automorphize" `f` to a
  function `G ⧸ Γ → M` by summing over `Γ` orbits, `g ↦ ∑' (γ : Γ), f(γ • g)`. -/
@[to_additive /-- Given a subgroup `Γ` of an additive group `G`, and a function `f : G → M`, we
  automorphize `f` to a function `G ⧸ Γ → M` by summing over `Γ` orbits,
  `g ↦ ∑' (γ : Γ), f(γ • g)`. -/]
noncomputable def QuotientGroup.automorphize (f : G → M)
    (hf : ∀ x, HasUniqueSum (fun γ : Γ.op ↦ f (γ • x))) : G ⧸ Γ → M :=
  MulAction.automorphize (α := Γ.op) f hf

/-- Automorphization of a function into an `R`-`Module` distributes, that is, commutes with the
`R`-scalar multiplication. -/
lemma QuotientGroup.automorphize_smul_left (f : G → M) (g : G ⧸ Γ → R)
    (hf : ∀ x, HasUniqueSum (fun γ : Γ.op ↦ f (γ • x))) :
    QuotientGroup.automorphize (Γ := Γ) ((g ∘ QuotientGroup.mk : G → R) • f)
        (fun b ↦ (MulAction.hasSum_automorphize_smul (α := Γ.op) f g hf b).hasUniqueSum)
      = g • QuotientGroup.automorphize (Γ := Γ) f hf :=
  MulAction.automorphize_smul_left (α := Γ.op) f g hf

end

section

variable {G : Type*} [AddGroup G] {Γ : AddSubgroup G}

/-- Automorphization of a function into an `R`-`Module` distributes, that is, commutes with the
`R`-scalar multiplication. -/
lemma QuotientAddGroup.automorphize_smul_left (f : G → M) (g : G ⧸ Γ → R)
    (hf : ∀ x, HasUniqueSum (fun γ : Γ.op ↦ f (γ +ᵥ x))) :
    QuotientAddGroup.automorphize (Γ := Γ) ((g ∘ QuotientAddGroup.mk : G → R) • f)
        (fun b ↦ (AddAction.hasSum_automorphize_smul (α := Γ.op) f g hf b).hasUniqueSum)
      = g • QuotientAddGroup.automorphize (Γ := Γ) f hf :=
  AddAction.automorphize_smul_left (α := Γ.op) f g hf

end

end automorphize
