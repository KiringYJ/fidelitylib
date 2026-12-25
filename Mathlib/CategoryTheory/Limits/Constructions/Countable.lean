/-
Copyright (c) 2024 Dagur Asgeirsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dagur Asgeirsson, Yi-Jing Tseng
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Logic.Equiv.List

/-!
# Countable limits from sequential limits

Deligne's finite diagrams give a countable initial preorder for a countable cofiltered
category. For general countable shapes it suffices to construct countable products from
their finite subproducts and then take equalizers. The dual construction gives colimits.
-/

public section

namespace CategoryTheory.Limits.IsCofiltered

universe v u

/-- A cofiltered category admits an initial functor from a cofiltered preorder in the
joint universe of its objects and arrows. One cannot prescribe an arbitrarily small universe:
an initial family in the opposite of the finite subsets of a type must cover that type. -/
@[stacks 0032]
theorem preorder_of_cofiltered (J : Type u) [Category.{v} J] [IsCofiltered J] :
    ∃ (I : Type (max u v)) (_ : Preorder I) (_ : IsCofiltered I) (F : I ⥤ J), F.Initial := by
  let e : Jᵒᵖ ≌ AsSmall.{0} Jᵒᵖ := AsSmall.equiv
  have := IsFiltered.of_equivalence e
  obtain ⟨I, _, _, _, F, _⟩ := IsFiltered.exists_directed (AsSmall.{0} Jᵒᵖ)
  let d := orderDualEquivalence I
  exact ⟨Iᵒᵈ, inferInstance, IsCofiltered.of_equivalence d.symm,
    d.functor ⋙ (F ⋙ e.inverse).leftOp, inferInstance⟩

open IsCardinalFiltered.exists_cardinal_directed

private theorem countable_diagrams (J : Type) [SmallCategory J] [CountableCategory J] :
    Countable (DiagramWithUniqueTerminal J .aleph0) := by
  have : Countable (Arrow J) := (Arrow.equivSigma J).injective.countable
  let encode (D : DiagramWithUniqueTerminal J .aleph0) : Finset (Arrow J) × Finset J :=
    (Set.Finite.toFinset (Set.finite_coe_iff.mp ((hasCardinalLT_aleph0_iff _).mp D.hW)),
     Set.Finite.toFinset (s := {j | D.P j})
       (Set.finite_coe_iff.mp ((hasCardinalLT_aleph0_iff _).mp D.hP)))
  refine Function.Injective.countable (f := encode) ?_
  intro D E h
  simp only [encode, Prod.mk.injEq, Set.Finite.toFinset_inj] at h
  refine DiagramWithUniqueTerminal.ext _ _ ?_ h.2
  apply MorphismProperty.ext
  intro i j f
  rw [← D.W.arrow_mk_mem_toSet_iff, ← E.W.arrow_mk_mem_toSet_iff, h.1]

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- A countable cofiltered category admits a countable cofiltered initial preorder.
The extra natural number coordinate lets us enlarge every finite diagram strictly. -/
theorem preorder_of_cofiltered_countable
    (J : Type*) [SmallCategory J] [IsCofiltered J] [CountableCategory J] :
    ∃ (I : Type) (_ : Preorder I) (_ : Countable I) (_ : IsCofiltered I) (F : I ⥤ J),
      F.Initial := by
  let e := CountableCategory.homAsTypeEquiv Jᵒᵖ
  let K := CountableCategory.HomAsType Jᵒᵖ
  have : IsFiltered K := IsFiltered.of_equivalence e.symm
  have : CountableCategory (K × ℕ) := by
    constructor
    · infer_instance
    · intro i j
      change Countable ((i.1 ⟶ j.1) × (i.2 ⟶ j.2))
      infer_instance
  have := (isCardinalFiltered_aleph0_iff.{0} (K × ℕ)).2 inferInstance
  have h : ∀ x : K × ℕ, ∃ y, ∃ _ : x ⟶ y, IsEmpty (y ⟶ x) := fun x =>
    ⟨(x.1, x.2 + 1), (𝟙 _, homOfLE (Nat.le_succ _)),
      ⟨fun f => Nat.not_succ_le_self _ (leOfHom f.2)⟩⟩
  let I := DiagramWithUniqueTerminal (K × ℕ) .aleph0
  have : IsFiltered I := (isCardinalFiltered_aleph0_iff.{0} _).1 (isCardinalFiltered _ _ h)
  have := final_functor _ .aleph0 h
  let F := functor (K × ℕ) .aleph0 ⋙ Prod.fst _ _ ⋙ e.functor
  let d := orderDualEquivalence I
  have : Countable I := countable_diagrams (K × ℕ)
  exact ⟨Iᵒᵈ, inferInstance, Countable.of_equiv I OrderDual.toDual,
    IsCofiltered.of_equivalence d.symm, d.functor ⋙ F.leftOp, inferInstance⟩

variable {C : Type*} [Category* C]

/-- A sequential limit suffices for any countable cofiltered diagram. -/
theorem hasCofilteredCountableLimits_of_hasSequentialLimits [HasLimitsOfShape ℕᵒᵖ C] :
    ∀ (J : Type) [SmallCategory J] [IsCofiltered J] [CountableCategory J],
      HasLimitsOfShape J C := by
  intro J _ _ _
  obtain ⟨I, _, _, _, F, _⟩ := preorder_of_cofiltered_countable J
  exact Functor.Initial.hasLimitsOfShape_of_initial (sequentialFunctor I ⋙ F)

/-- Finite limits and sequential limits suffice for all countable limits. -/
theorem hasCountableLimits_of_hasFiniteLimits_and_hasSequentialLimits [HasFiniteLimits C]
    [HasLimitsOfShape ℕᵒᵖ C] : HasCountableLimits C where
  out J _ _ := by
    have : HasCountableProducts C := by
      constructor
      intro α _
      have : HasLimitsOfShape (Finset (Discrete α))ᵒᵖ C :=
        Functor.Initial.hasLimitsOfShape_of_initial
          (IsFiltered.sequentialFunctor (Finset (Discrete α))).op
      exact ⟨fun F => HasLimit.mk (ProductsFromFiniteCofiltered.liftToFinsetLimitCone F)⟩
    exact ⟨fun F => hasLimit_of_equalizer_and_product F⟩

/-- Finite colimits and sequential colimits suffice for all countable colimits.

The ordered category `ℕ` has finite colimits given by finite suprema. Every
diagram of shape `ℕ` has a limit given by its value at the initial object `0`,
in any target category. The identity diagram in `ℕ` has no colimit because it
has no upper bound. -/
theorem hasCountableColimits_of_hasFiniteColimits_and_hasSequentialColimits [HasFiniteColimits C]
    [HasColimitsOfShape ℕ C] : HasCountableColimits C where
  out J _ _ := by
    have : HasCountableCoproducts C := by
      constructor
      intro α _
      have : HasColimitsOfShape (Finset (Discrete α)) C :=
        Functor.Final.hasColimitsOfShape_of_final
          (IsFiltered.sequentialFunctor (Finset (Discrete α)))
      exact ⟨fun F => HasColimit.mk (CoproductsFromFiniteFiltered.liftToFinsetColimitCocone F)⟩
    exact ⟨fun F => hasColimit_of_coequalizer_and_coproduct F⟩

end CategoryTheory.Limits.IsCofiltered
