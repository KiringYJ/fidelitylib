/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.OnProducts
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Closedness and binary covers for convergence on a family

The continuity condition is closed under the covering hypothesis.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_theorem
/-- Suppose that the topology on `α` is defined by its restrictions to the sets of `𝔖`.

Then the set of continuous functions is closed
in the topology of uniform convergence on the sets of `𝔖`. -/
isClosed_setOfPred_continuous.{u_1, u_2}
    {α : Type u_1}
    {β : Type u_2}
    [_ as valueUniformity : UniformSpace.{u_2} β]
    {𝔖 : Set.{u_1} (Set.{u_1} α)}
    [_ as sourceTopology : TopologicalSpace.{u_1} α]
    (h : Topology.IsCoherentWith.{u_1} α sourceTopology 𝔖)
    -- Limits for the topology of convergence on the family.
    let sourceFamilyFunctions := UniformOnFun.{u_1, u_2} α β 𝔖;
    let evaluateSourceFamily := UniformOnFun.underlying.{u_1, u_2} α β 𝔖;
    let sourceFamilyFunctionsFilters := Filter.{(max u_1 u_2)} sourceFamilyFunctions;
    let valueTopology := UniformSpace.toTopologicalSpace.{u_2} β valueUniformity;
    let sourceFamilyFunctionsPredicateSet := Set.ofPred.{(max u_1 u_2)} sourceFamilyFunctions;
    let sourceFamilyTopology := UniformOnFun.topologicalSpace.{u_1, u_2} α β valueUniformity 𝔖;
    let sourceContinuity := Continuous.{u_1, u_2} α β sourceTopology valueTopology;
    let sourceFamiliesMembership :=
      Membership.mem.{u_1, u_1} (Set.{u_1} α) (Set.{u_1} (Set.{u_1} α))
        (Set.instMembership.{u_1} (Set.{u_1} α));
    let sourceFamilyFunctionsNeighborhoods :=
      nhds.{(max u_1 u_2)} sourceFamilyFunctions sourceFamilyTopology;
    let sourceFamilyFunctionsFiltersOrder :=
      LE.le.{(max u_1 u_2)} sourceFamilyFunctionsFilters
        (Preorder.toLE.{(max u_1 u_2)} sourceFamilyFunctionsFilters
          (PartialOrder.toPreorder.{(max u_1 u_2)} sourceFamilyFunctionsFilters
            (Filter.instPartialOrder.{(max u_1 u_2)} sourceFamilyFunctions)));
    let claim :=
      IsClosed.{(max u_1 u_2)} sourceFamilyFunctions sourceFamilyTopology
        (sourceFamilyFunctionsPredicateSet
          (fun f : sourceFamilyFunctions =>
            sourceContinuity
              (DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
                (max (u_1 + 1) (u_2 + 1))}
                (Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} sourceFamilyFunctions
                  (α → β)) sourceFamilyFunctions (fun _x : sourceFamilyFunctions => α → β)
                (EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
                  (max (u_1 + 1) (u_2 + 1))}
                  (Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
                    sourceFamilyFunctions (α → β)) sourceFamilyFunctions (α → β)
                  (Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
                    sourceFamilyFunctions (α → β))) (UniformOnFun.toFun.{u_1, u_2} α β 𝔖)
                f))); : claim :=
  Iff.mpr
    (IsClosed.{(max u_1 u_2)} sourceFamilyFunctions sourceFamilyTopology
      (sourceFamilyFunctionsPredicateSet
        (fun f : sourceFamilyFunctions => sourceContinuity (evaluateSourceFamily f))))
    (∀ x : sourceFamilyFunctions,
      ∀ F : sourceFamilyFunctionsFilters,
        (Filter.NeBot.{(max u_1 u_2)} sourceFamilyFunctions F) →
          (sourceFamilyFunctionsFiltersOrder F
            (Filter.principal.{(max u_1 u_2)} sourceFamilyFunctions
              (sourceFamilyFunctionsPredicateSet
                (fun f : sourceFamilyFunctions => sourceContinuity (evaluateSourceFamily f))))) →
            (sourceFamilyFunctionsFiltersOrder F (sourceFamilyFunctionsNeighborhoods x)) →
              Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
                (Set.{(max u_1 u_2)} sourceFamilyFunctions)
                (Set.instMembership.{(max u_1 u_2)} sourceFamilyFunctions)
                (sourceFamilyFunctionsPredicateSet
                  (fun f : sourceFamilyFunctions => sourceContinuity (evaluateSourceFamily f))) x)
    (isClosed_iff_forall_filter.{(max u_1 u_2)} sourceFamilyFunctions sourceFamilyTopology
      (sourceFamilyFunctionsPredicateSet
        (fun f : sourceFamilyFunctions => sourceContinuity (evaluateSourceFamily f))))
    (fun x : sourceFamilyFunctions =>
      fun x' : sourceFamilyFunctionsFilters =>
        fun x'' : Filter.NeBot.{(max u_1 u_2)} sourceFamilyFunctions x' =>
          fun hu :
            sourceFamilyFunctionsFiltersOrder x'
              (Filter.principal.{(max u_1 u_2)} sourceFamilyFunctions
                (sourceFamilyFunctionsPredicateSet
                  (fun f : sourceFamilyFunctions => sourceContinuity (evaluateSourceFamily f)))) =>
            fun huf : sourceFamilyFunctionsFiltersOrder x' (sourceFamilyFunctionsNeighborhoods x) =>
              Iff.mpr (sourceContinuity (evaluateSourceFamily x))
                (∀ s : Set.{u_1} α,
                  (sourceFamiliesMembership 𝔖 s) →
                    ContinuousOn.{u_1, u_2} α β sourceTopology valueTopology
                      (evaluateSourceFamily x) s)
                (Topology.IsCoherentWith.continuous_iff.{u_1, u_2} α sourceTopology 𝔖 β
                  valueTopology (evaluateSourceFamily x) h)
                (fun s : Set.{u_1} α =>
                  fun hs : sourceFamiliesMembership 𝔖 s =>
                    TendstoUniformlyOn.continuousOn.{u_1, u_2, (max u_1 u_2)} α β
                      sourceFamilyFunctions sourceTopology valueUniformity evaluateSourceFamily
                      (evaluateSourceFamily x) s x'
                      (Iff.mp
                      (Filter.Tendsto.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
                      sourceFamilyFunctions (id.{((max u_1 u_2) + 1)} sourceFamilyFunctions) x'
                      (sourceFamilyFunctionsNeighborhoods x))
                      (∀ s' : Set.{u_1} α,
                      (sourceFamiliesMembership 𝔖 s') →
                      TendstoUniformlyOn.{u_1, u_2, (max u_1 u_2)} α β sourceFamilyFunctions
                      valueUniformity evaluateSourceFamily (evaluateSourceFamily x) x' s')
                      (UniformOnFun.tendsto_iff_tendstoUniformlyOn.{u_1, u_2, (max u_1 u_2)} α β
                      sourceFamilyFunctions x' valueUniformity 𝔖
                      (id.{((max u_1 u_2) + 1)} sourceFamilyFunctions) x)
                      (Iff.mpr
                      (Filter.Tendsto.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
                      sourceFamilyFunctions (id.{((max u_1 u_2) + 1)} sourceFamilyFunctions) x'
                      (sourceFamilyFunctionsNeighborhoods x))
                      (sourceFamilyFunctionsFiltersOrder x' (sourceFamilyFunctionsNeighborhoods x))
                      (Filter.tendsto_id'.{(max u_1 u_2)} sourceFamilyFunctions x'
                      (sourceFamilyFunctionsNeighborhoods x)) huf) s hs)
                      (Filter.Eventually.frequently.{(max u_1 u_2)} sourceFamilyFunctions x' x''
                      (fun n : sourceFamilyFunctions =>
                      ContinuousOn.{u_1, u_2} α β sourceTopology valueTopology
                      (evaluateSourceFamily n) s)
                      (Filter.Eventually.mono.{(max u_1 u_2)} sourceFamilyFunctions
                      (fun x''' : sourceFamilyFunctions =>
                      sourceContinuity (evaluateSourceFamily x'''))
                      (fun x''' : sourceFamilyFunctions =>
                      ContinuousOn.{u_1, u_2} α β sourceTopology valueTopology
                      (evaluateSourceFamily x''') s) x'
                      (Iff.mp
                      (sourceFamilyFunctionsFiltersOrder x'
                      (Filter.principal.{(max u_1 u_2)} sourceFamilyFunctions
                      (sourceFamilyFunctionsPredicateSet
                      (fun x''' : sourceFamilyFunctions =>
                      sourceContinuity (evaluateSourceFamily x''')))))
                      (Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
                      (Set.{(max u_1 u_2)} sourceFamilyFunctions) sourceFamilyFunctionsFilters
                      (Filter.instMembership.{(max u_1 u_2)} sourceFamilyFunctions) x'
                      (sourceFamilyFunctionsPredicateSet
                      (fun x''' : sourceFamilyFunctions =>
                      sourceContinuity (evaluateSourceFamily x'''))))
                      (Filter.le_principal_iff.{(max u_1 u_2)} sourceFamilyFunctions
                      (sourceFamilyFunctionsPredicateSet
                      (fun x''' : sourceFamilyFunctions =>
                      sourceContinuity (evaluateSourceFamily x'''))) x') hu)
                      (fun x''' : sourceFamilyFunctions =>
                      fun hf : sourceContinuity (evaluateSourceFamily x''') =>
                      Continuous.continuousOn.{u_1, u_2} α β sourceTopology valueTopology
                      (evaluateSourceFamily x''') s hf)))))
end_theorem

@[deprecated (since := "2026-07-09")]
alias isClosed_setOf_continuous := isClosed_setOfPred_continuous

explicit_theorem
uniformSpace_eq_inf_precomp_of_cover.{u_1, u_2, u_5, u_6}
    {α : Type u_1}
    {β : Type u_2}
    [_ as valueUniformity : UniformSpace.{u_2} β]
    (𝔖 : Set.{u_1} (Set.{u_1} α))
    {δ₁ : Type u_5}
    {δ₂ : Type u_6}
    (φ₁ : δ₁ → α)
    (φ₂ : δ₂ → α)
    (𝔗₁ : Set.{u_5} (Set.{u_5} δ₁))
    (𝔗₂ : Set.{u_6} (Set.{u_6} δ₂))
    (h_image₁ :
      Set.MapsTo.{u_5, u_1} (Set.{u_5} δ₁) (Set.{u_1} α)
        (fun x : Set.{u_5} δ₁ => Set.image.{u_5, u_1} δ₁ α φ₁ x) 𝔗₁ 𝔖)
    (h_image₂ :
      Set.MapsTo.{u_6, u_1} (Set.{u_6} δ₂) (Set.{u_1} α)
        (fun x : Set.{u_6} δ₂ => Set.image.{u_6, u_1} δ₂ α φ₂ x) 𝔗₂ 𝔖)
    let leftPreimages := Set.preimage.{u_5, u_1} δ₁ α φ₁;
    (h_preimage₁ :
      Set.MapsTo.{u_1, u_5} (Set.{u_1} α) (Set.{u_5} δ₁) (fun x : Set.{u_1} α => leftPreimages x) 𝔖
        𝔗₁)
    let rightPreimages := Set.preimage.{u_6, u_1} δ₂ α φ₂;
    (h_preimage₂ :
      Set.MapsTo.{u_1, u_6} (Set.{u_1} α) (Set.{u_6} δ₂) (fun x : Set.{u_1} α => rightPreimages x) 𝔖
        𝔗₂)
    let leftRange := Set.range.{u_1, (u_5 + 1)} α δ₁ φ₁;
    let rightRange := Set.range.{u_1, (u_6 + 1)} α δ₂ φ₂;
    let sourceFamiliesMembership :=
      Membership.mem.{u_1, u_1} (Set.{u_1} α) (Set.{u_1} (Set.{u_1} α))
        (Set.instMembership.{u_1} (Set.{u_1} α));
    (h_cover :
      ∀ S : Set.{u_1} α,
        (sourceFamiliesMembership 𝔖 S) →
          LE.le.{u_1} (Set.{u_1} α) (Set.instLE.{u_1} α) S
            (Union.union.{u_1} (Set.{u_1} α) (Set.instUnion.{u_1} α) leftRange rightRange))
    -- Restrictions along the two cover maps.
    let sourceFamilyFunctions := UniformOnFun.{u_1, u_2} α β 𝔖;
    let evaluateSourceFamily := UniformOnFun.underlying.{u_1, u_2} α β 𝔖;
    let restrictSource :=
      fun S : Set.{u_1} α =>
        Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
          sourceFamilyFunctions (α → β) ((Set.Elem.{u_1} α S) → β)
          (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) evaluateSourceFamily;
    let leftFamilyFunctions := UniformOnFun.{u_5, u_2} δ₁ β 𝔗₁;
    let constructLeftFamily := UniformOnFun.mk.{u_5, u_2} δ₁ β 𝔗₁;
    let composeLeftDomainToValue := Function.comp.{(u_5 + 1), (u_1 + 1), (u_2 + 1)} δ₁ α β;
    let postcomposeWithConstructLeftFamily :=
      Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
        sourceFamilyFunctions (δ₁ → β) leftFamilyFunctions constructLeftFamily;
    let precomposeLeft :=
      postcomposeWithConstructLeftFamily
        (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_5) + 1)}
          sourceFamilyFunctions (α → β) (δ₁ → β) (fun x : α → β => composeLeftDomainToValue x φ₁)
          evaluateSourceFamily);
    let rightFamilyFunctions := UniformOnFun.{u_6, u_2} δ₂ β 𝔗₂;
    let constructRightFamily := UniformOnFun.mk.{u_6, u_2} δ₂ β 𝔗₂;
    let composeRightDomainToValue := Function.comp.{(u_6 + 1), (u_1 + 1), (u_2 + 1)} δ₂ α β;
    let postcomposeWithConstructRightFamily :=
      Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_6) + 1), ((max u_2 u_6) + 1)}
        sourceFamilyFunctions (δ₂ → β) rightFamilyFunctions constructRightFamily;
    let precomposeRight :=
      postcomposeWithConstructRightFamily
        (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_6) + 1)}
          sourceFamilyFunctions (α → β) (δ₂ → β) (fun x : α → β => composeRightDomainToValue x φ₂)
          evaluateSourceFamily);
    let restrictLeft :=
      fun S : Set.{u_1} α =>
        Function.comp.{((max u_2 u_5) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
          leftFamilyFunctions (δ₁ → β) ((Set.Elem.{u_5} δ₁ (leftPreimages S)) → β)
          (Set.domRestrict.{u_5, u_2} δ₁ (fun _x : δ₁ => β) (leftPreimages S))
          (UniformOnFun.underlying.{u_5, u_2} δ₁ β 𝔗₁);
    let restrictRight :=
      fun S : Set.{u_1} α =>
        Function.comp.{((max u_2 u_6) + 1), ((max u_2 u_6) + 1), ((max u_2 u_6) + 1)}
          rightFamilyFunctions (δ₂ → β) ((Set.Elem.{u_6} δ₂ (rightPreimages S)) → β)
          (Set.domRestrict.{u_6, u_2} δ₂ (fun _x : δ₂ => β) (rightPreimages S))
          (UniformOnFun.underlying.{u_6, u_2} δ₂ β 𝔗₂);
    let restrictedLeft := fun S : Set.{u_1} α => Set.restrictPreimage.{u_5, u_1} δ₁ α S φ₁;
    let restrictedRight := fun S : Set.{u_1} α => Set.restrictPreimage.{u_6, u_1} δ₂ α S φ₂;
    let restrictPrecomposeLeft :=
      fun S : Set.{u_1} α =>
        fun x : UniformFun.{u_1, u_2} (Set.Elem.{u_1} α S) β =>
          Function.comp.{(u_5 + 1), (u_1 + 1), (u_2 + 1)} (Set.Elem.{u_5} δ₁ (leftPreimages S))
            (Set.Elem.{u_1} α S) β x (restrictedLeft S);
    let restrictPrecomposeRight :=
      fun S : Set.{u_1} α =>
        fun x : UniformFun.{u_1, u_2} (Set.Elem.{u_1} α S) β =>
          Function.comp.{(u_6 + 1), (u_1 + 1), (u_2 + 1)} (Set.Elem.{u_6} δ₂ (rightPreimages S))
            (Set.Elem.{u_1} α S) β x (restrictedRight S);
    let sourceSubsetUniformFunctions :=
      fun S : Set.{u_1} α => UniformFun.{u_1, u_2} (Set.Elem.{u_1} α S) β;
    let leftPreimage := fun S : Set.{u_1} α => Set.Elem.{u_5} δ₁ (leftPreimages S);
    let rightPreimage := fun S : Set.{u_1} α => Set.Elem.{u_6} δ₂ (rightPreimages S);
    let leftPreimageUniformity :=
      fun S : Set.{u_1} α => UniformFun.uniformSpace.{u_5, u_2} (leftPreimage S) β valueUniformity;
    let rightPreimageUniformity :=
      fun S : Set.{u_1} α => UniformFun.uniformSpace.{u_6, u_2} (rightPreimage S) β valueUniformity;
    let sourceSubsetUniformFunctionsPullback :=
      fun S : Set.{u_1} α =>
        UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
          (sourceSubsetUniformFunctions S) (restrictSource S);
    let leftPreimageUniformFunctionsPullback :=
      fun S : Set.{u_1} α =>
        UniformSpace.comap.{(max u_2 u_5), (max u_2 u_5)} leftFamilyFunctions
          (UniformFun.{u_5, u_2} (leftPreimage S) β) (restrictLeft S);
    let rightPreimageUniformFunctionsPullback :=
      fun S : Set.{u_1} α =>
        UniformSpace.comap.{(max u_2 u_6), (max u_2 u_6)} rightFamilyFunctions
          (UniformFun.{u_6, u_2} (rightPreimage S) β) (restrictRight S);
    let pullbackFromLeftFamilyToSourceFamily :=
      UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions leftFamilyFunctions;
    let leftPrecompositionPullback := pullbackFromLeftFamilyToSourceFamily precomposeLeft;
    let leftPrecompositionPullbackUniformity :=
      fun S : Set.{u_1} α =>
        leftPrecompositionPullback
          (leftPreimageUniformFunctionsPullback S (leftPreimageUniformity S));
    let pullbackFromRightFamilyToSourceFamily :=
      UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} sourceFamilyFunctions rightFamilyFunctions;
    let rightPrecompositionPullback := pullbackFromRightFamilyToSourceFamily precomposeRight;
    let rightPrecompositionPullbackUniformity :=
      fun S : Set.{u_1} α =>
        rightPrecompositionPullback
          (rightPreimageUniformFunctionsPullback S (rightPreimageUniformity S));
    let sourceSetMembership := Set.instMembership.{u_1} α;
    let sourceFamilyUniformity := UniformOnFun.uniformSpace.{u_1, u_2} α β valueUniformity 𝔖;
    let leftFamilyUniformity := UniformOnFun.uniformSpace.{u_5, u_2} δ₁ β valueUniformity 𝔗₁;
    let rightFamilyUniformity := UniformOnFun.uniformSpace.{u_6, u_2} δ₂ β valueUniformity 𝔗₂;
    let sourceFamilyUniformities := UniformSpace.{(max u_1 u_2)} sourceFamilyFunctions;
    let leftFamilyUniformities := UniformSpace.{(max u_2 u_5)} leftFamilyFunctions;
    let rightFamilyUniformities := UniformSpace.{(max u_2 u_6)} rightFamilyFunctions;
    let sourceFamilyFunctionsMin := instMinUniformSpace.{(max u_1 u_2)} sourceFamilyFunctions;
    let sourceSubsetsMembership := Membership.mem.{u_1, u_1} α (Set.{u_1} α) sourceSetMembership;
    let sourceFamilyFunctionsPartialOrder :=
      instPartialOrderUniformSpace.{(max u_1 u_2)} sourceFamilyFunctions;
    let sourceFamilyFunctionsCompleteLattice :=
      instCompleteLatticeUniformSpace.{(max u_1 u_2)} sourceFamilyFunctions;
    let sourceFunctionsEquivalenceType :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} sourceFamilyFunctions (α → β);
    let leftDomainFamiliesMembership :=
      Membership.mem.{u_5, u_5} (Set.{u_5} δ₁) (Set.{u_5} (Set.{u_5} δ₁))
        (Set.instMembership.{u_5} (Set.{u_5} δ₁));
    let rightDomainFamiliesMembership :=
      Membership.mem.{u_6, u_6} (Set.{u_6} δ₂) (Set.{u_6} (Set.{u_6} δ₂))
        (Set.instMembership.{u_6} (Set.{u_6} δ₂));
    let sourceFamilyFunctionsEquivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        sourceFamilyFunctions (α → β);
    let sourceFamilyUniformitiesInfimum :=
      Min.min.{(max u_1 u_2)} sourceFamilyUniformities sourceFamilyFunctionsMin;
    let sourceFunctionsEquivalenceTypeAsFunction :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        sourceFunctionsEquivalenceType sourceFamilyFunctions;
    let sourceFunctionsEquivalenceTypeFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))} sourceFunctionsEquivalenceType sourceFamilyFunctions;
    let sourceFamilyUniformitiesOrder :=
      LE.le.{(max u_1 u_2)} sourceFamilyUniformities
        (Preorder.toLE.{(max u_1 u_2)} sourceFamilyUniformities
          (PartialOrder.toPreorder.{(max u_1 u_2)} sourceFamilyUniformities
            sourceFamilyFunctionsPartialOrder));
    let claim :=
      Eq.{(max (u_1 + 1) (u_2 + 1))} (UniformSpace.{(max u_2 u_1)} sourceFamilyFunctions)
        sourceFamilyUniformity
        (Min.min.{(max u_1 u_2)} (UniformSpace.{(max u_2 u_1)} sourceFamilyFunctions)
          sourceFamilyFunctionsMin
          (UniformSpace.comap.{(max u_1 u_2), (max u_5 u_2)} sourceFamilyFunctions
            leftFamilyFunctions
            (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_5 + 1) (u_2 + 1)),
              ((max u_5 u_2) + 1)} sourceFamilyFunctions (δ₁ → β) leftFamilyFunctions
              (DFunLike.coe.{(max (u_5 + 1) (u_2 + 1)), (max (u_5 + 1) (u_2 + 1)),
                (max (u_5 + 1) (u_2 + 1))}
                (Equiv.{(max (u_5 + 1) (u_2 + 1)), (max (u_2 + 1) (u_5 + 1))} (δ₁ → β)
                  leftFamilyFunctions) (δ₁ → β) (fun _x : δ₁ → β => leftFamilyFunctions)
                (EquivLike.toFunLike.{(max (u_5 + 1) (u_2 + 1)), (max (u_5 + 1) (u_2 + 1)),
                  (max (u_5 + 1) (u_2 + 1))}
                  (Equiv.{(max (u_5 + 1) (u_2 + 1)), (max (u_2 + 1) (u_5 + 1))} (δ₁ → β)
                    leftFamilyFunctions) (δ₁ → β) leftFamilyFunctions
                  (Equiv.instEquivLike.{(max (u_5 + 1) (u_2 + 1)), (max (u_5 + 1) (u_2 + 1))}
                    (δ₁ → β) leftFamilyFunctions)) (UniformOnFun.ofFun.{u_5, u_2} δ₁ β 𝔗₁))
              (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1)),
                (max (u_5 + 1) (u_2 + 1))} sourceFamilyFunctions (α → β) (δ₁ → β)
                (fun x : α → β => composeLeftDomainToValue x φ₁)
                (sourceFunctionsEquivalenceTypeAsFunction (fun _x : sourceFamilyFunctions => α → β)
                  (sourceFunctionsEquivalenceTypeFunLike (α → β) sourceFamilyFunctionsEquivLike)
                  (UniformOnFun.toFun.{u_1, u_2} α β 𝔖)))) leftFamilyUniformity)
          (UniformSpace.comap.{(max u_1 u_2), (max u_6 u_2)} sourceFamilyFunctions
            rightFamilyFunctions
            (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_6 + 1) (u_2 + 1)),
              ((max u_6 u_2) + 1)} sourceFamilyFunctions (δ₂ → β) rightFamilyFunctions
              (DFunLike.coe.{(max (u_6 + 1) (u_2 + 1)), (max (u_6 + 1) (u_2 + 1)),
                (max (u_6 + 1) (u_2 + 1))}
                (Equiv.{(max (u_6 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1))} (δ₂ → β)
                  rightFamilyFunctions) (δ₂ → β) (fun _x : δ₂ → β => rightFamilyFunctions)
                (EquivLike.toFunLike.{(max (u_6 + 1) (u_2 + 1)), (max (u_6 + 1) (u_2 + 1)),
                  (max (u_6 + 1) (u_2 + 1))}
                  (Equiv.{(max (u_6 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1))} (δ₂ → β)
                    rightFamilyFunctions) (δ₂ → β) rightFamilyFunctions
                  (Equiv.instEquivLike.{(max (u_6 + 1) (u_2 + 1)), (max (u_6 + 1) (u_2 + 1))}
                    (δ₂ → β) rightFamilyFunctions)) (UniformOnFun.ofFun.{u_6, u_2} δ₂ β 𝔗₂))
              (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1)),
                (max (u_6 + 1) (u_2 + 1))} sourceFamilyFunctions (α → β) (δ₂ → β)
                (fun x : α → β => composeRightDomainToValue x φ₂)
                (sourceFunctionsEquivalenceTypeAsFunction (fun _x : sourceFamilyFunctions => α → β)
                  (sourceFunctionsEquivalenceTypeFunLike (α → β) sourceFamilyFunctionsEquivLike)
                  (UniformOnFun.toFun.{u_1, u_2} α β 𝔖)))) rightFamilyUniformity)); : claim :=
  le_antisymm.{(max u_1 u_2)} sourceFamilyUniformities sourceFamilyFunctionsPartialOrder
    sourceFamilyUniformity
    (sourceFamilyUniformitiesInfimum
      (pullbackFromLeftFamilyToSourceFamily precomposeLeft leftFamilyUniformity)
      (pullbackFromRightFamilyToSourceFamily precomposeRight rightFamilyUniformity))
    (le_inf.{(max u_1 u_2)} sourceFamilyUniformities
      (Lattice.toSemilatticeInf.{(max u_1 u_2)} sourceFamilyUniformities
        (ConditionallyCompleteLattice.toLattice.{(max u_1 u_2)} sourceFamilyUniformities
          (CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)} sourceFamilyUniformities
            sourceFamilyFunctionsCompleteLattice))) sourceFamilyUniformity
      (pullbackFromLeftFamilyToSourceFamily precomposeLeft leftFamilyUniformity)
      (pullbackFromRightFamilyToSourceFamily precomposeRight rightFamilyUniformity)
      (Iff.mp
        (UniformContinuous.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions leftFamilyFunctions
          sourceFamilyUniformity leftFamilyUniformity precomposeLeft)
        (sourceFamilyUniformitiesOrder sourceFamilyUniformity
          (pullbackFromLeftFamilyToSourceFamily precomposeLeft leftFamilyUniformity))
        (uniformContinuous_iff_le_comap.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
          leftFamilyFunctions sourceFamilyUniformity leftFamilyUniformity precomposeLeft)
        (UniformOnFun.precomp_uniformContinuous.{u_1, u_2, u_5} α β δ₁ valueUniformity 𝔖 𝔗₁ φ₁
          h_image₁))
      (Iff.mp
        (UniformContinuous.{(max u_1 u_2), (max u_2 u_6)} sourceFamilyFunctions rightFamilyFunctions
          sourceFamilyUniformity rightFamilyUniformity precomposeRight)
        (sourceFamilyUniformitiesOrder sourceFamilyUniformity
          (pullbackFromRightFamilyToSourceFamily precomposeRight rightFamilyUniformity))
        (uniformContinuous_iff_le_comap.{(max u_1 u_2), (max u_2 u_6)} sourceFamilyFunctions
          rightFamilyFunctions sourceFamilyUniformity rightFamilyUniformity precomposeRight)
        (UniformOnFun.precomp_uniformContinuous.{u_1, u_2, u_6} α β δ₂ valueUniformity 𝔖 𝔗₂ φ₂
          h_image₂)))
    (le_iInf₂.{(max u_1 u_2), (u_1 + 1), 0} sourceFamilyUniformities (Set.{u_1} α)
      (sourceFamiliesMembership 𝔖) sourceFamilyFunctionsCompleteLattice
      (sourceFamilyUniformitiesInfimum
        (pullbackFromLeftFamilyToSourceFamily precomposeLeft leftFamilyUniformity)
        (pullbackFromRightFamilyToSourceFamily precomposeRight rightFamilyUniformity))
      (fun s : Set.{u_1} α =>
        fun _x : sourceFamiliesMembership 𝔖 s =>
          UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
            (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
            (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
              sourceFamilyFunctions (α → β) ((Set.Elem.{u_1} α s) → β)
              (Set.domRestrict.{u_1, u_2} α (fun _x' : α => β) s) evaluateSourceFamily)
            (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α s) β valueUniformity))
      (fun S : Set.{u_1} α =>
        fun hS : sourceFamiliesMembership 𝔖 S =>
          have restrictedCover :
            Eq.{(u_1 + 1)} (Set.{u_1} (Set.Elem.{u_1} α S))
              (Union.union.{u_1} (Set.{u_1} (Set.Elem.{u_1} α S))
                (Set.instUnion.{u_1} (Set.Elem.{u_1} α S))
                (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                  (restrictedLeft S))
                (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                  (restrictedRight S))) (Set.univ.{u_1} (Set.Elem.{u_1} α S)) :=
            Iff.mpr
              (Eq.{(u_1 + 1)} (Set.{u_1} (Set.Elem.{u_1} α S))
                (Union.union.{u_1} (Set.{u_1} (Set.Elem.{u_1} α S))
                  (Set.instUnion.{u_1} (Set.Elem.{u_1} α S))
                  (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                    (restrictedLeft S))
                  (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                    (restrictedRight S))) (Set.univ.{u_1} (Set.Elem.{u_1} α S)))
              (∀ x : Set.Elem.{u_1} α S,
                Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S) (Set.{u_1} (Set.Elem.{u_1} α S))
                  (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                  (Union.union.{u_1} (Set.{u_1} (Set.Elem.{u_1} α S))
                    (Set.instUnion.{u_1} (Set.Elem.{u_1} α S))
                    (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                      (restrictedLeft S))
                    (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                      (restrictedRight S))) x)
              (Set.eq_univ_iff_forall.{u_1} (Set.Elem.{u_1} α S)
                (Union.union.{u_1} (Set.{u_1} (Set.Elem.{u_1} α S))
                  (Set.instUnion.{u_1} (Set.Elem.{u_1} α S))
                  (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                    (restrictedLeft S))
                  (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                    (restrictedRight S))))
              (fun x : Set.Elem.{u_1} α S =>
                Or.casesOn
                  (sourceSubsetsMembership leftRange
                    (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))
                  (sourceSubsetsMembership rightRange
                    (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))
                  (fun _x :
                    sourceSubsetsMembership
                      (Union.union.{u_1} (Set.{u_1} α) (Set.instUnion.{u_1} α) leftRange rightRange)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                    Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S) (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Union.union.{u_1} (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instUnion.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                      (restrictedLeft S))
                      (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                      (restrictedRight S))) x)
                  (h_cover S hS
                    (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                    (Subtype.property.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))
                  (fun h :
                    sourceSubsetsMembership leftRange
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                    Exists.casesOn.{(u_5 + 1)} δ₁
                      (fun y : δ₁ =>
                      Eq.{(u_1 + 1)} α (φ₁ y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))
                      (fun _x :
                      sourceSubsetsMembership leftRange
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Union.union.{u_1} (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instUnion.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                      (restrictedLeft S))
                      (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                      (restrictedRight S))) x) h
                      (fun y : δ₁ =>
                      fun hy :
                      Eq.{(u_1 + 1)} α (φ₁ y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                      Or.inl
                      (Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                      (restrictedLeft S)) x)
                      (Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                      (restrictedRight S)) x)
                      (Exists.intro.{(u_5 + 1)} (leftPreimage S)
                      (fun y' : leftPreimage S =>
                      Eq.{(u_1 + 1)} (Set.Elem.{u_1} α S) ((restrictedLeft S) y') x)
                      (Subtype.mk.{(u_5 + 1)} δ₁
                      (fun x' : δ₁ =>
                      Membership.mem.{u_5, u_5} δ₁ (Set.{u_5} δ₁) (Set.instMembership.{u_5} δ₁)
                      (leftPreimages S) x') y
                      (have this : sourceSubsetsMembership S (φ₁ y) :=
                      Eq.rec.{0, (u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      (fun x' : α =>
                      fun _x :
                      Eq.{(u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x'' : α => sourceSubsetsMembership S x'') x)
                      x' =>
                      sourceSubsetsMembership S x')
                      (Subtype.property.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x')
                      x) (φ₁ y)
                      (Eq.symm.{(u_1 + 1)} α (φ₁ y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      hy);
                      this))
                      (Subtype.ext.{(u_1 + 1)} α (sourceSubsetsMembership S)
                      ((restrictedLeft S)
                      (Subtype.mk.{(u_5 + 1)} δ₁
                      (fun x' : δ₁ =>
                      Membership.mem.{u_5, u_5} δ₁ (Set.{u_5} δ₁) (Set.instMembership.{u_5} δ₁)
                      (leftPreimages S) x') y
                      (have this : sourceSubsetsMembership S (φ₁ y) :=
                      Eq.rec.{0, (u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      (fun x' : α =>
                      fun _x :
                      Eq.{(u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x'' : α => sourceSubsetsMembership S x'') x)
                      x' =>
                      sourceSubsetsMembership S x')
                      (Subtype.property.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x')
                      x) (φ₁ y)
                      (Eq.symm.{(u_1 + 1)} α (φ₁ y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      hy);
                      this))) x hy))))
                  (fun h :
                    sourceSubsetsMembership rightRange
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                    Exists.casesOn.{(u_6 + 1)} δ₂
                      (fun y : δ₂ =>
                      Eq.{(u_1 + 1)} α (φ₂ y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))
                      (fun _x :
                      sourceSubsetsMembership rightRange
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Union.union.{u_1} (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instUnion.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                      (restrictedLeft S))
                      (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                      (restrictedRight S))) x) h
                      (fun y : δ₂ =>
                      fun hy :
                      Eq.{(u_1 + 1)} α (φ₂ y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                      Or.inr
                      (Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (leftPreimage S)
                      (restrictedLeft S)) x)
                      (Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_6 + 1)} (Set.Elem.{u_1} α S) (rightPreimage S)
                      (restrictedRight S)) x)
                      (Exists.intro.{(u_6 + 1)} (rightPreimage S)
                      (fun y' : rightPreimage S =>
                      Eq.{(u_1 + 1)} (Set.Elem.{u_1} α S) ((restrictedRight S) y') x)
                      (Subtype.mk.{(u_6 + 1)} δ₂
                      (fun x' : δ₂ =>
                      Membership.mem.{u_6, u_6} δ₂ (Set.{u_6} δ₂) (Set.instMembership.{u_6} δ₂)
                      (rightPreimages S) x') y
                      (have this : sourceSubsetsMembership S (φ₂ y) :=
                      Eq.rec.{0, (u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      (fun x' : α =>
                      fun _x :
                      Eq.{(u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x'' : α => sourceSubsetsMembership S x'') x)
                      x' =>
                      sourceSubsetsMembership S x')
                      (Subtype.property.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x')
                      x) (φ₂ y)
                      (Eq.symm.{(u_1 + 1)} α (φ₂ y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      hy);
                      this))
                      (Subtype.ext.{(u_1 + 1)} α (sourceSubsetsMembership S)
                      ((restrictedRight S)
                      (Subtype.mk.{(u_6 + 1)} δ₂
                      (fun x' : δ₂ =>
                      Membership.mem.{u_6, u_6} δ₂ (Set.{u_6} δ₂) (Set.instMembership.{u_6} δ₂)
                      (rightPreimages S) x') y
                      (have this : sourceSubsetsMembership S (φ₂ y) :=
                      Eq.rec.{0, (u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      (fun x' : α =>
                      fun _x :
                      Eq.{(u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x'' : α => sourceSubsetsMembership S x'') x)
                      x' =>
                      sourceSubsetsMembership S x')
                      (Subtype.property.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x')
                      x) (φ₂ y)
                      (Eq.symm.{(u_1 + 1)} α (φ₂ y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      hy);
                      this))) x hy)))));
          have leftPullbackBound :
            sourceFamilyUniformitiesOrder (leftPrecompositionPullback leftFamilyUniformity)
              (sourceSubsetUniformFunctionsPullback S
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_5, u_2} (leftPreimage S) β) (restrictPrecomposeLeft S)
                  (leftPreimageUniformity S))) :=
            LE.le.trans_eq.{(max u_1 u_2)} sourceFamilyUniformities
              (leftPrecompositionPullback leftFamilyUniformity)
              (leftPrecompositionPullbackUniformity S)
              (sourceSubsetUniformFunctionsPullback S
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_5, u_2} (leftPreimage S) β) (restrictPrecomposeLeft S)
                  (leftPreimageUniformity S)))
              (Preorder.toLE.{(max u_1 u_2)} sourceFamilyUniformities
                (PartialOrder.toPreorder.{(max u_1 u_2)} sourceFamilyUniformities
                  sourceFamilyFunctionsPartialOrder))
              (UniformSpace.comap_mono.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
                leftFamilyFunctions precomposeLeft leftFamilyUniformity
                (leftPreimageUniformFunctionsPullback S (leftPreimageUniformity S))
                (have leftFamilyRestrictionBound :
                  LE.le.{(max u_2 u_5)} leftFamilyUniformities
                    (Preorder.toLE.{(max u_2 u_5)} leftFamilyUniformities
                      (PartialOrder.toPreorder.{(max u_2 u_5)} leftFamilyUniformities
                      (instPartialOrderUniformSpace.{(max u_2 u_5)} leftFamilyFunctions)))
                    leftFamilyUniformity
                    (leftPreimageUniformFunctionsPullback S (leftPreimageUniformity S)) :=
                  iInf₂_le.{(max u_2 u_5), (u_5 + 1), 0} leftFamilyUniformities (Set.{u_5} δ₁)
                    (leftDomainFamiliesMembership 𝔗₁)
                    (instCompleteLatticeUniformSpace.{(max u_2 u_5)} leftFamilyFunctions)
                    (fun s : Set.{u_5} δ₁ =>
                      fun _x : leftDomainFamiliesMembership 𝔗₁ s =>
                      UniformSpace.comap.{(max u_2 u_5), (max u_2 u_5)} leftFamilyFunctions
                      (UniformFun.{u_5, u_2} (Set.Elem.{u_5} δ₁ s) β)
                      (Function.comp.{((max u_2 u_5) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
                      leftFamilyFunctions (δ₁ → β) ((Set.Elem.{u_5} δ₁ s) → β)
                      (Set.domRestrict.{u_5, u_2} δ₁ (fun _x' : δ₁ => β) s)
                      (UniformOnFun.underlying.{u_5, u_2} δ₁ β 𝔗₁))
                      (UniformFun.uniformSpace.{u_5, u_2} (Set.Elem.{u_5} δ₁ s) β valueUniformity))
                    (leftPreimages S) (h_preimage₁ S hS);
                leftFamilyRestrictionBound))
              (Eq.trans.{((max u_1 u_2) + 1)} sourceFamilyUniformities
                (leftPrecompositionPullbackUniformity S)
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
                  (UniformFun.{u_5, u_2} (leftPreimage S) β)
                  (Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
                    sourceFamilyFunctions leftFamilyFunctions
                    (UniformFun.{u_5, u_2} (leftPreimage S) β) (restrictLeft S) precomposeLeft)
                  (leftPreimageUniformity S))
                (sourceSubsetUniformFunctionsPullback S
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_5, u_2} (leftPreimage S) β)
                    (restrictPrecomposeLeft S) (leftPreimageUniformity S)))
                (Eq.symm.{((max u_1 u_2) + 1)} sourceFamilyUniformities
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
                    (UniformFun.{u_5, u_2} (leftPreimage S) β)
                    (Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
                      sourceFamilyFunctions leftFamilyFunctions
                      (UniformFun.{u_5, u_2} (leftPreimage S) β) (restrictLeft S) precomposeLeft)
                    (leftPreimageUniformity S)) (leftPrecompositionPullbackUniformity S)
                  (UniformSpace.comap_comap.{(max u_1 u_2), (max u_2 u_5), (max u_2 u_5)}
                    sourceFamilyFunctions leftFamilyFunctions
                    (UniformFun.{u_5, u_2} (leftPreimage S) β) (leftPreimageUniformity S)
                    precomposeLeft (restrictLeft S)))
                (UniformSpace.comap_comap.{(max u_1 u_2), (max u_1 u_2), (max u_2 u_5)}
                  sourceFamilyFunctions (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_5, u_2} (leftPreimage S) β) (leftPreimageUniformity S)
                  (restrictSource S) (restrictPrecomposeLeft S)));
          have rightPullbackBound :
            sourceFamilyUniformitiesOrder (rightPrecompositionPullback rightFamilyUniformity)
              (sourceSubsetUniformFunctionsPullback S
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_6, u_2} (rightPreimage S) β) (restrictPrecomposeRight S)
                  (rightPreimageUniformity S))) :=
            LE.le.trans_eq.{(max u_1 u_2)} sourceFamilyUniformities
              (rightPrecompositionPullback rightFamilyUniformity)
              (rightPrecompositionPullbackUniformity S)
              (sourceSubsetUniformFunctionsPullback S
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_6, u_2} (rightPreimage S) β) (restrictPrecomposeRight S)
                  (rightPreimageUniformity S)))
              (Preorder.toLE.{(max u_1 u_2)} sourceFamilyUniformities
                (PartialOrder.toPreorder.{(max u_1 u_2)} sourceFamilyUniformities
                  sourceFamilyFunctionsPartialOrder))
              (UniformSpace.comap_mono.{(max u_1 u_2), (max u_2 u_6)} sourceFamilyFunctions
                rightFamilyFunctions precomposeRight rightFamilyUniformity
                (rightPreimageUniformFunctionsPullback S (rightPreimageUniformity S))
                (have rightFamilyRestrictionBound :
                  LE.le.{(max u_2 u_6)} rightFamilyUniformities
                    (Preorder.toLE.{(max u_2 u_6)} rightFamilyUniformities
                      (PartialOrder.toPreorder.{(max u_2 u_6)} rightFamilyUniformities
                      (instPartialOrderUniformSpace.{(max u_2 u_6)} rightFamilyFunctions)))
                    rightFamilyUniformity
                    (rightPreimageUniformFunctionsPullback S (rightPreimageUniformity S)) :=
                  iInf₂_le.{(max u_2 u_6), (u_6 + 1), 0} rightFamilyUniformities (Set.{u_6} δ₂)
                    (rightDomainFamiliesMembership 𝔗₂)
                    (instCompleteLatticeUniformSpace.{(max u_2 u_6)} rightFamilyFunctions)
                    (fun s : Set.{u_6} δ₂ =>
                      fun _x : rightDomainFamiliesMembership 𝔗₂ s =>
                      UniformSpace.comap.{(max u_2 u_6), (max u_2 u_6)} rightFamilyFunctions
                      (UniformFun.{u_6, u_2} (Set.Elem.{u_6} δ₂ s) β)
                      (Function.comp.{((max u_2 u_6) + 1), ((max u_2 u_6) + 1), ((max u_2 u_6) + 1)}
                      rightFamilyFunctions (δ₂ → β) ((Set.Elem.{u_6} δ₂ s) → β)
                      (Set.domRestrict.{u_6, u_2} δ₂ (fun _x' : δ₂ => β) s)
                      (UniformOnFun.underlying.{u_6, u_2} δ₂ β 𝔗₂))
                      (UniformFun.uniformSpace.{u_6, u_2} (Set.Elem.{u_6} δ₂ s) β valueUniformity))
                    (rightPreimages S) (h_preimage₂ S hS);
                rightFamilyRestrictionBound))
              (Eq.trans.{((max u_1 u_2) + 1)} sourceFamilyUniformities
                (rightPrecompositionPullbackUniformity S)
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} sourceFamilyFunctions
                  (UniformFun.{u_6, u_2} (rightPreimage S) β)
                  (Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_6) + 1), ((max u_2 u_6) + 1)}
                    sourceFamilyFunctions rightFamilyFunctions
                    (UniformFun.{u_6, u_2} (rightPreimage S) β) (restrictRight S) precomposeRight)
                  (rightPreimageUniformity S))
                (sourceSubsetUniformFunctionsPullback S
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_6, u_2} (rightPreimage S) β)
                    (restrictPrecomposeRight S) (rightPreimageUniformity S)))
                (Eq.symm.{((max u_1 u_2) + 1)} sourceFamilyUniformities
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} sourceFamilyFunctions
                    (UniformFun.{u_6, u_2} (rightPreimage S) β)
                    (Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_6) + 1), ((max u_2 u_6) + 1)}
                      sourceFamilyFunctions rightFamilyFunctions
                      (UniformFun.{u_6, u_2} (rightPreimage S) β) (restrictRight S) precomposeRight)
                    (rightPreimageUniformity S)) (rightPrecompositionPullbackUniformity S)
                  (UniformSpace.comap_comap.{(max u_1 u_2), (max u_2 u_6), (max u_2 u_6)}
                    sourceFamilyFunctions rightFamilyFunctions
                    (UniformFun.{u_6, u_2} (rightPreimage S) β) (rightPreimageUniformity S)
                    precomposeRight (restrictRight S)))
                (UniformSpace.comap_comap.{(max u_1 u_2), (max u_1 u_2), (max u_2 u_6)}
                  sourceFamilyFunctions (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_6, u_2} (rightPreimage S) β) (rightPreimageUniformity S)
                  (restrictSource S) (restrictPrecomposeRight S)));
          LE.le.trans_eq.{(max u_1 u_2)} sourceFamilyUniformities
            (Min.min.{(max u_1 u_2)} sourceFamilyUniformities
              (SemilatticeInf.toMin.{(max u_1 u_2)} sourceFamilyUniformities
                (Lattice.toSemilatticeInf.{(max u_1 u_2)} sourceFamilyUniformities
                  (ConditionallyCompleteLattice.toLattice.{(max u_1 u_2)} sourceFamilyUniformities
                    (CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)}
                      sourceFamilyUniformities sourceFamilyFunctionsCompleteLattice))))
              (leftPrecompositionPullback leftFamilyUniformity)
              (rightPrecompositionPullback rightFamilyUniformity))
            (Min.min.{(max u_1 u_2)} sourceFamilyUniformities
              (SemilatticeInf.toMin.{(max u_1 u_2)} sourceFamilyUniformities
                (Lattice.toSemilatticeInf.{(max u_1 u_2)} sourceFamilyUniformities
                  (ConditionallyCompleteLattice.toLattice.{(max u_1 u_2)} sourceFamilyUniformities
                    (CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)}
                      sourceFamilyUniformities sourceFamilyFunctionsCompleteLattice))))
              (sourceSubsetUniformFunctionsPullback S
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_5, u_2} (leftPreimage S) β) (restrictPrecomposeLeft S)
                  (leftPreimageUniformity S)))
              (sourceSubsetUniformFunctionsPullback S
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_6, u_2} (rightPreimage S) β) (restrictPrecomposeRight S)
                  (rightPreimageUniformity S))))
            (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
              (sourceSubsetUniformFunctions S)
              (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
                sourceFamilyFunctions (α → β) ((Set.Elem.{u_1} α S) → β)
                (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) evaluateSourceFamily)
              (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β valueUniformity))
            (Preorder.toLE.{(max u_1 u_2)} sourceFamilyUniformities
              (PartialOrder.toPreorder.{(max u_1 u_2)} sourceFamilyUniformities
                (SemilatticeInf.toPartialOrder.{(max u_1 u_2)} sourceFamilyUniformities
                  (Lattice.toSemilatticeInf.{(max u_1 u_2)} sourceFamilyUniformities
                    (ConditionallyCompleteLattice.toLattice.{(max u_1 u_2)} sourceFamilyUniformities
                      (CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)}
                      sourceFamilyUniformities sourceFamilyFunctionsCompleteLattice))))))
            (inf_le_inf.{(max u_1 u_2)} sourceFamilyUniformities
              (Lattice.toSemilatticeInf.{(max u_1 u_2)} sourceFamilyUniformities
                (ConditionallyCompleteLattice.toLattice.{(max u_1 u_2)} sourceFamilyUniformities
                  (CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)}
                    sourceFamilyUniformities sourceFamilyFunctionsCompleteLattice)))
              (sourceSubsetUniformFunctionsPullback S
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_5, u_2} (leftPreimage S) β) (restrictPrecomposeLeft S)
                  (leftPreimageUniformity S))) (leftPrecompositionPullback leftFamilyUniformity)
              (sourceSubsetUniformFunctionsPullback S
                (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} (sourceSubsetUniformFunctions S)
                  (UniformFun.{u_6, u_2} (rightPreimage S) β) (restrictPrecomposeRight S)
                  (rightPreimageUniformity S))) (rightPrecompositionPullback rightFamilyUniformity)
              leftPullbackBound rightPullbackBound)
            (Eq.trans.{((max u_1 u_2) + 1)} sourceFamilyUniformities
              (sourceFamilyUniformitiesInfimum
                (sourceSubsetUniformFunctionsPullback S
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_5, u_2} (leftPreimage S) β)
                    (restrictPrecomposeLeft S) (leftPreimageUniformity S)))
                (sourceSubsetUniformFunctionsPullback S
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_6, u_2} (rightPreimage S) β)
                    (restrictPrecomposeRight S) (rightPreimageUniformity S))))
              (sourceSubsetUniformFunctionsPullback S
                (Min.min.{(max u_1 u_2)}
                  (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                  (instMinUniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_5, u_2} (leftPreimage S) β)
                    (restrictPrecomposeLeft S) (leftPreimageUniformity S))
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_6, u_2} (rightPreimage S) β)
                    (restrictPrecomposeRight S) (rightPreimageUniformity S))))
              (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
                (sourceSubsetUniformFunctions S)
                (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
                  sourceFamilyFunctions (α → β) ((Set.Elem.{u_1} α S) → β)
                  (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) evaluateSourceFamily)
                (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β valueUniformity))
              (Eq.symm.{((max u_1 u_2) + 1)} sourceFamilyUniformities
                (sourceSubsetUniformFunctionsPullback S
                  (Min.min.{(max u_1 u_2)}
                    (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                    (instMinUniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S) (UniformFun.{u_5, u_2} (leftPreimage S) β)
                      (restrictPrecomposeLeft S) (leftPreimageUniformity S))
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)}
                      (sourceSubsetUniformFunctions S) (UniformFun.{u_6, u_2} (rightPreimage S) β)
                      (restrictPrecomposeRight S) (rightPreimageUniformity S))))
                (sourceFamilyUniformitiesInfimum
                  (sourceSubsetUniformFunctionsPullback S
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S) (UniformFun.{u_5, u_2} (leftPreimage S) β)
                      (restrictPrecomposeLeft S) (leftPreimageUniformity S)))
                  (sourceSubsetUniformFunctionsPullback S
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)}
                      (sourceSubsetUniformFunctions S) (UniformFun.{u_6, u_2} (rightPreimage S) β)
                      (restrictPrecomposeRight S) (rightPreimageUniformity S))))
                (UniformSpace.comap_inf.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
                  (sourceSubsetUniformFunctions S)
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_5, u_2} (leftPreimage S) β)
                    (restrictPrecomposeLeft S) (leftPreimageUniformity S))
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_6, u_2} (rightPreimage S) β)
                    (restrictPrecomposeRight S) (rightPreimageUniformity S)) (restrictSource S)))
              (congrArg.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
                (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                sourceFamilyUniformities
                (Min.min.{(max u_1 u_2)}
                  (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                  (instMinUniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_5, u_2} (leftPreimage S) β)
                    (restrictPrecomposeLeft S) (leftPreimageUniformity S))
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)}
                    (sourceSubsetUniformFunctions S) (UniformFun.{u_6, u_2} (rightPreimage S) β)
                    (restrictPrecomposeRight S) (rightPreimageUniformity S)))
                (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β valueUniformity)
                (sourceSubsetUniformFunctionsPullback S)
                (Eq.symm.{((max u_1 u_2) + 1)}
                  (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                  (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β valueUniformity)
                  (Min.min.{(max u_1 u_2)}
                    (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                    (instMinUniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S) (UniformFun.{u_5, u_2} (leftPreimage S) β)
                      (fun x : (Set.Elem.{u_1} α S) → β =>
                      Function.comp.{(u_5 + 1), (u_1 + 1), (u_2 + 1)} (leftPreimage S)
                      (Set.Elem.{u_1} α S) β x (restrictedLeft S)) (leftPreimageUniformity S))
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)}
                      (sourceSubsetUniformFunctions S) (UniformFun.{u_6, u_2} (rightPreimage S) β)
                      (fun x : (Set.Elem.{u_1} α S) → β =>
                      Function.comp.{(u_6 + 1), (u_1 + 1), (u_2 + 1)} (rightPreimage S)
                      (Set.Elem.{u_1} α S) β x (restrictedRight S)) (rightPreimageUniformity S)))
                  (UniformFun.uniformSpace_eq_inf_precomp_of_cover.{u_1, u_2, u_5, u_6}
                    (Set.Elem.{u_1} α S) β valueUniformity (leftPreimage S) (rightPreimage S)
                    (restrictedLeft S) (restrictedRight S) restrictedCover))))))
end_theorem

end UniformOnFun
