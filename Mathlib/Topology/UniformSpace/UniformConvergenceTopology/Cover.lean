/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.Composition
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Continuity and covers for uniform convergence

Continuous functions form a closed set. Covers of the domain give descriptions of
the uniform structure in terms of precomposition.
-/

@[expose] public section

noncomputable section

namespace UniformFun

explicit_theorem
/-- The set of continuous functions is closed in the uniform convergence topology.
This is a simple wrapper over `TendstoUniformly.continuous`. -/
isClosed_setOfPred_continuous.{u_1, u_2} (α : Type u_1)
    {β : Type u_2}
    [_ as inst : UniformSpace.{u_2} β]
    [_ as inst' : TopologicalSpace.{u_1} α]
    let uniformConvergenceTopology := UniformFun.topologicalSpace.{u_1, u_2} α β inst;
    let toFunCodomain := fun _x : UniformFun.{u_1, u_2} α β => α → β;
    let continuousFunction :=
      Continuous.{u_1, u_2} α β inst' (UniformSpace.toTopologicalSpace.{u_2} β inst);
    let toFunEquivType :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} (UniformFun.{u_1, u_2} α β)
        (α → β);
    let toFunEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        (UniformFun.{u_1, u_2} α β) (α → β);
    let coeToFunEquiv :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        toFunEquivType (UniformFun.{u_1, u_2} α β);
    let toFunLikeOfEquiv :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
        (u_1 + 1))}
        toFunEquivType (UniformFun.{u_1, u_2} α β);
    let toFunLikeBetweenFunctions := toFunLikeOfEquiv (α → β);
    let applyToFunEquiv := coeToFunEquiv toFunCodomain (toFunLikeBetweenFunctions toFunEquivLike);
    let unwrap := applyToFunEquiv (UniformFun.toFun.{u_1, u_2} α β);
    let continuousWrappedFunction := fun f : UniformFun.{u_1, u_2} α β => continuousFunction (unwrap
      f);
    let continuousFunctionSet := Set.ofPred.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
      continuousWrappedFunction;
    let continuousFunctionSetClosed := IsClosed.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
      uniformConvergenceTopology continuousFunctionSet;
    let functionFilters := Filter.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β);
    let functionFilterOrder := Filter.instPartialOrder.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β);
    let functionNhds := nhds.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) uniformConvergenceTopology;
    let functionFilterLE :=
      Preorder.toLE.{(max u_1 u_2)} functionFilters
        (PartialOrder.toPreorder.{(max u_1 u_2)} functionFilters functionFilterOrder);
    let filterLe := LE.le.{(max u_1 u_2)} functionFilters functionFilterLE;
    let filterBelow := fun F : functionFilters => filterLe F;
    let filterConvergesTo := fun x : UniformFun.{u_1, u_2} α β => fun F : functionFilters =>
      filterBelow F (functionNhds x);
    let unwrapLimit := fun f : UniformFun.{u_1, u_2} α β => unwrap f;
    let composeUnwrap :=
      Function.comp.{((max u_2 u_1) + 1), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        (UniformFun.{u_1, u_2} α β) (UniformFun.{u_1, u_2} α β) (α → β) unwrap;
    let unwrappedIdentity := composeUnwrap (id.{((max u_2 u_1) + 1)} (UniformFun.{u_1, u_2} α β));
    let unwrapViaId := fun n : UniformFun.{u_1, u_2} α β => unwrappedIdentity n;
    let continuousPrincipal := Filter.principal.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
      continuousFunctionSet;
    let continuousViaId := fun n : UniformFun.{u_1, u_2} α β => continuousFunction (unwrapViaId n);
    let continuousSetViaId := Set.ofPred.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
      continuousViaId;
    let belowContinuousPrincipal := fun F : functionFilters => filterBelow F continuousPrincipal;
    let uniformLimitContinuous :=
      fun _f : UniformFun.{u_1, u_2} α β =>
        fun _u : functionFilters =>
          fun x : Filter.NeBot.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) _u =>
            fun hu : belowContinuousPrincipal _u =>
              fun huf : filterConvergesTo _f _u =>
                TendstoUniformly.continuous.{u_1, u_2, (max u_1 u_2)} α β
                  (UniformFun.{u_1, u_2} α β) inst' inst unwrappedIdentity (unwrapLimit _f) _u
                  (Iff.mp
                    (Filter.Tendsto.{(max u_2 u_1), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
                      (UniformFun.{u_1, u_2} α β)
                      (id.{((max u_2 u_1) + 1)} (UniformFun.{u_1, u_2} α β)) _u (functionNhds _f))
                    (TendstoUniformly.{u_1, u_2, (max u_2 u_1)} α β (UniformFun.{u_1, u_2} α β) inst
                      unwrappedIdentity (unwrapLimit _f) _u)
                    (UniformFun.tendsto_iff_tendstoUniformly.{u_1, u_2, (max u_2 u_1)} α β
                      (UniformFun.{u_1, u_2} α β) _u inst
                      (id.{((max u_2 u_1) + 1)} (UniformFun.{u_1, u_2} α β)) _f)
                    (Iff.mpr
                      (Filter.Tendsto.{(max u_2 u_1), (max u_2 u_1)} (UniformFun.{u_1, u_2} α β)
                        (UniformFun.{u_1, u_2} α β)
                        (id.{((max u_2 u_1) + 1)} (UniformFun.{u_1, u_2} α β)) _u (functionNhds _f))
                      (LE.le.{(max u_2 u_1)} (Filter.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β))
                        (Preorder.toLE.{(max u_2 u_1)}
                          (Filter.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β))
                          (PartialOrder.toPreorder.{(max u_2 u_1)}
                            (Filter.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β))
                            (Filter.instPartialOrder.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β))))
                        _u (functionNhds _f))
                      (Filter.tendsto_id'.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β) _u
                (functionNhds _f))
                      huf))
                  (Filter.Eventually.frequently.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) _u x
                    continuousViaId
                    (Iff.mp
                      (filterBelow _u
                        (Filter.principal.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
                continuousSetViaId))
                      (Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
                        (Set.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)) functionFilters
                        (Filter.instMembership.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)) _u
                        continuousSetViaId)
                      (Filter.le_principal_iff.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
                continuousSetViaId
                        _u) hu)); :
    continuousFunctionSetClosed :=
  Iff.mpr continuousFunctionSetClosed
    (∀ x : UniformFun.{u_1, u_2} α β,
      ∀ F : functionFilters,
        (Filter.NeBot.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) F) →
          (belowContinuousPrincipal F) →
            (filterConvergesTo x F) →
              Membership.mem.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
                (Set.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β))
                (Set.instMembership.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β))
                continuousFunctionSet x)
    (isClosed_iff_forall_filter.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
      uniformConvergenceTopology continuousFunctionSet) uniformLimitContinuous
end_theorem

@[deprecated (since := "2026-07-09")]
alias isClosed_setOf_continuous := isClosed_setOfPred_continuous

explicit_theorem
uniformSpace_eq_inf_precomp_of_cover.{u_1, u_2, u_6, u_7} {α : Type u_1}
    (β : Type u_2)
    [_ as inst : UniformSpace.{u_2} β]
    {δ₁ : Type u_6}
    {δ₂ : Type u_7}
    (φ₁ : δ₁ → α)
    (φ₂ : δ₂ → α)
    let coverRanges :=
      Union.union.{u_1} (Set.{u_1} α) (Set.instUnion.{u_1} α) (Set.range.{u_1, (u_6 + 1)} α δ₁ φ₁)
        (Set.range.{u_1, (u_7 + 1)} α δ₂ φ₂);
    (h_cover : Eq.{(u_1 + 1)} (Set.{u_1} α) coverRanges (Set.univ.{u_1} α))
    let ambientSpace := UniformFun.uniformSpace.{u_1, u_2} α β inst;
    let leftSpace := UniformFun.uniformSpace.{u_6, u_2} δ₁ β inst;
    let rightSpace := UniformFun.uniformSpace.{u_7, u_2} δ₂ β inst;
    let toFunCodomain := fun _x : UniformFun.{u_1, u_2} α β => α → β;
    let toFunEquivType :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} (UniformFun.{u_1, u_2} α β)
        (α → β);
    let toFunEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        (UniformFun.{u_1, u_2} α β) (α → β);
    let coeToFunEquiv :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        toFunEquivType (UniformFun.{u_1, u_2} α β);
    let toFunLikeOfEquiv :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
        (u_1 + 1))}
        toFunEquivType (UniformFun.{u_1, u_2} α β);
    let toFunLikeBetweenFunctions := toFunLikeOfEquiv (α → β);
    let applyToFunEquiv := coeToFunEquiv toFunCodomain (toFunLikeBetweenFunctions toFunEquivLike);
    let unwrap := applyToFunEquiv (UniformFun.toFun.{u_1, u_2} α β);
    let ambientSpaceType := UniformSpace.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β);
    let codomainRelations := Set.{u_2} (Prod.{u_2, u_2} β β);
    let codomainFilters := Filter.{u_2} (Prod.{u_2, u_2} β β);
    let codomainFilterMem := Filter.instMembership.{u_2} (Prod.{u_2, u_2} β β);
    let codomainSetMem := Set.instMembership.{u_2} (Prod.{u_2, u_2} β β);
    let leftFunctionPairs := Prod.{(max u_2 u_6), (max u_2 u_6)} (∀ _x : δ₁, β) (∀ _x : δ₁, β);
    let makeLeftPair := Prod.mk.{(max u_2 u_6), (max u_2 u_6)} (∀ _x : δ₁, β) (∀ _x : δ₁, β);
    let rightFunctionPairs := Prod.{(max u_2 u_7), (max u_2 u_7)} (∀ _x : δ₂, β) (∀ _x : δ₂, β);
    let makeRightPair := Prod.mk.{(max u_2 u_7), (max u_2 u_7)} (∀ _x : δ₂, β) (∀ _x : δ₂, β);
    let pointMem := Membership.mem.{u_1, u_1} α (Set.{u_1} α) (Set.instMembership.{u_1} α);
    let ambientFunctionPairs :=
      Prod.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β) (UniformFun.{u_1, u_2} α β);
    let leftEntourages := uniformity.{(max u_2 u_6)} (∀ _x : δ₁, β) leftSpace;
    let rightEntourages := uniformity.{(max u_2 u_7)} (∀ _x : δ₂, β) rightSpace;
    let ambientUniformPairs :=
      Prod.{(max u_2 u_1), (max u_2 u_1)} (UniformFun.{u_1, u_2} α β) (UniformFun.{u_1, u_2} α β);
    let ambientEntourages := uniformity.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) ambientSpace;
    let restrictLeft := fun f : UniformFun.{u_1, u_2} α β => fun x : δ₁ => f (φ₁ x);
    let restrictRight := fun f : UniformFun.{u_1, u_2} α β => fun x : δ₂ => f (φ₂ x);
    let infOfSpaces :=
      Min.min.{(max u_1 u_2)} ambientSpaceType
        (instMinUniformSpace.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β));
    let codomainPairMem := Membership.mem.{u_2, u_2} (Prod.{u_2, u_2} β β) codomainRelations
      codomainSetMem;
    let codomainFilterContains := Membership.mem.{u_2, u_2} codomainRelations codomainFilters
      codomainFilterMem;
    let preimageFromLeftPairs := Set.preimage.{(max u_1 u_2), (max u_2 u_6)} ambientFunctionPairs
      leftFunctionPairs;
    let preimageFromRightPairs := Set.preimage.{(max u_1 u_2), (max u_2 u_7)} ambientFunctionPairs
      rightFunctionPairs;
    let pullbackLeftSpace :=
      UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} (UniformFun.{u_1, u_2} α β) (∀ _x : δ₁, β)
        restrictLeft;
    let pullbackRightSpace :=
      UniformSpace.comap.{(max u_1 u_2), (max u_2 u_7)} (UniformFun.{u_1, u_2} α β) (∀ _x : δ₂, β)
        restrictRight;
    let codomainEntourageMem := codomainFilterContains (uniformity.{u_2} β inst);
    let ambientPairMemWith := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} ambientFunctionPairs
      (Set.{(max u_1 u_2)} ambientFunctionPairs);
    let ambientFilterPreorder :=
      PartialOrder.toPreorder.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
        (Filter.instPartialOrder.{(max u_1 u_2)} ambientFunctionPairs);
    let relationContainsPair := fun _U : codomainRelations => codomainPairMem _U;
    let firstOnLeft :=
      fun p : ambientFunctionPairs =>
        fun x : δ₁ =>
          Prod.fst.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
            (UniformFun.{u_1, u_2} α β) p (φ₁ x);
    let secondOnLeft :=
      fun p : ambientFunctionPairs =>
        fun x : δ₁ =>
          Prod.snd.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
            (UniformFun.{u_1, u_2} α β) p (φ₁ x);
    let firstOnRight :=
      fun p : ambientFunctionPairs =>
        fun x : δ₂ =>
          Prod.fst.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
            (UniformFun.{u_1, u_2} α β) p (φ₂ x);
    let secondOnRight :=
      fun p : ambientFunctionPairs =>
        fun x : δ₂ =>
          Prod.snd.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
            (UniformFun.{u_1, u_2} α β) p (φ₂ x);
    let leftPulledEntourages := uniformity.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
      (pullbackLeftSpace leftSpace);
    let rightPulledEntourages := uniformity.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
      (pullbackRightSpace rightSpace);
    let isCodomainEntourage := fun i' : codomainRelations => codomainEntourageMem i';
    let leftPairWithFirst := fun p : ambientFunctionPairs => makeLeftPair (firstOnLeft p);
    let rightPairWithFirst := fun p : ambientFunctionPairs => makeRightPair (firstOnRight p);
    let ambientPairMem := ambientPairMemWith (Set.instMembership.{(max u_1 u_2)}
      ambientFunctionPairs);
    let infWithLeftSpace := infOfSpaces (pullbackLeftSpace leftSpace);
    let ambientFilterLE := Preorder.toLE.{(max u_1 u_2)} (Filter.{(max u_1 u_2)}
      ambientFunctionPairs) ambientFilterPreorder;
    let restrictPairLeft := fun p : ambientFunctionPairs => leftPairWithFirst p (secondOnLeft p);
    let restrictPairRight := fun p : ambientFunctionPairs => rightPairWithFirst p (secondOnRight p);
    let filterLe := LE.le.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
      ambientFilterLE;
    let infOfPulledSpaces := infWithLeftSpace (pullbackRightSpace rightSpace);
    let infEntourages := uniformity.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) infOfPulledSpaces;
    let unwrapFirst :=
      fun _q : ambientFunctionPairs =>
        unwrap
          (Prod.fst.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
            (UniformFun.{u_1, u_2} α β) _q);
    let unwrapSecond :=
      fun _q : ambientFunctionPairs =>
        unwrap
          (Prod.snd.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
            (UniformFun.{u_1, u_2} α β) _q);
    let evalFirst := fun _q : ambientFunctionPairs => fun x : α => unwrapFirst _q x;
    let evalSecond := fun _q : ambientFunctionPairs => fun x : α => unwrapSecond _q x;
    let pullbackLeftBasis := fun _U : codomainRelations => preimageFromLeftPairs restrictPairLeft
      (UniformFun.gen.{u_6, u_2} δ₁ β _U);
    let pullbackRightBasis := fun _U : codomainRelations => preimageFromRightPairs restrictPairRight
      (UniformFun.gen.{u_7, u_2} δ₂ β _U);
    let valuePairWithFirst := fun _q : ambientFunctionPairs => fun x : α => Prod.mk.{u_2, u_2} β β
      (evalFirst _q x);
    let leftBasisPredicate := fun _U : codomainRelations => ambientPairMem (pullbackLeftBasis _U);
    let rightBasisPredicate := fun _U : codomainRelations => ambientPairMem (pullbackRightBasis _U);
    let satisfiesLeftBasis := fun _U : codomainRelations => fun _q : ambientFunctionPairs =>
      leftBasisPredicate _U _q;
    let satisfiesRightBasis := fun _U : codomainRelations => fun _q : ambientFunctionPairs =>
      rightBasisPredicate _U _q;
    let evalPair := fun _q : ambientFunctionPairs => fun x : α => valuePairWithFirst _q x
      (evalSecond _q x);
    let pointwiseRelation := fun _U : codomainRelations => fun _q : ambientFunctionPairs => fun x :
      α => relationContainsPair _U (evalPair _q x);
    let leftTransportMotive :=
      fun _U : codomainRelations =>
        fun _q : ambientFunctionPairs =>
          fun y : δ₁ => fun x' : α => fun _x : Eq.{(u_1 + 1)} α (φ₁ y) x' => pointwiseRelation _U _q
            x';
    let rightTransportMotive :=
      fun _U : codomainRelations =>
        fun _q : ambientFunctionPairs =>
          fun y : δ₂ => fun x' : α => fun _x : Eq.{(u_1 + 1)} α (φ₂ y) x' => pointwiseRelation _U _q
            x';
    let relationFromCover :=
      fun _U : codomainRelations =>
        fun _q : ambientFunctionPairs =>
          fun hfg :
            ambientPairMem
              (Inter.inter.{(max u_1 u_2)} (Set.{(max u_1 u_2)} ambientFunctionPairs)
                (Set.instInter.{(max u_1 u_2)} ambientFunctionPairs) (pullbackLeftBasis _U)
                (pullbackRightBasis _U)) _q =>
            fun x : α =>
              Or.elim (pointMem (Set.range.{u_1, (u_6 + 1)} α δ₁ φ₁) x)
                (pointMem (Set.range.{u_1, (u_7 + 1)} α δ₂ φ₂) x) (pointwiseRelation _U _q x)
                (Eq.ge.{u_1} (Set.{u_1} α)
                  (PartialOrder.toPreorder.{u_1} (Set.{u_1} α)
                    (ConditionallyCompletePartialOrderSup.toPartialOrder.{u_1} (Set.{u_1} α)
                      (
  ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup.{u_1}
                        (Set.{u_1} α)
                        (ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{u_1}
                          (Set.{u_1} α)
                          (CompleteLattice.toConditionallyCompleteLattice.{u_1} (Set.{u_1} α)
                            (CompleteBooleanAlgebra.toCompleteLattice.{u_1} (Set.{u_1} α)
                              (CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1}
                                (Set.{u_1} α) (Set.instCompleteAtomicBooleanAlgebra.{u_1} α))))))))
                  coverRanges (Set.univ.{u_1} α) h_cover x (Set.mem_univ.{u_1} α x))
                (fun hx : pointMem (Set.range.{u_1, (u_6 + 1)} α δ₁ φ₁) x =>
                  Exists.elim.{(u_6 + 1)} δ₁ (fun x' : δ₁ => Eq.{(u_1 + 1)} α (φ₁ x') x)
                    (pointwiseRelation _U _q x) hx
                    (fun y : δ₁ =>
                      Eq.rec.{0, (u_1 + 1)} α (φ₁ y) (leftTransportMotive _U _q y)
                        (And.left (satisfiesLeftBasis _U _q) (satisfiesRightBasis _U _q) hfg y) x))
                (fun hx : pointMem (Set.range.{u_1, (u_7 + 1)} α δ₂ φ₂) x =>
                  Exists.elim.{(u_7 + 1)} δ₂ (fun x' : δ₂ => Eq.{(u_1 + 1)} α (φ₂ x') x)
                    (pointwiseRelation _U _q x) hx
                    (fun y : δ₂ =>
                      Eq.rec.{0, (u_1 + 1)} α (φ₂ y) (rightTransportMotive _U _q y)
                        (And.right (satisfiesLeftBasis _U _q) (satisfiesRightBasis _U _q) hfg y)
                x));
    let basisMemInInf :=
      fun _U : codomainRelations =>
        fun hU : isCodomainEntourage _U =>
          Filter.mem_inf_of_inter.{(max u_1 u_2)} ambientFunctionPairs leftPulledEntourages
            rightPulledEntourages (pullbackLeftBasis _U)
            (pullbackRightBasis _U) (UniformFun.gen.{u_1, u_2} α β _U)
            (Filter.preimage_mem_comap.{(max u_1 u_2), (max u_2 u_6)} ambientFunctionPairs
              leftFunctionPairs leftEntourages restrictPairLeft
              (UniformFun.gen.{u_6, u_2} δ₁ β _U)
              (Filter.HasBasis.mem_of_mem.{(max u_2 u_6), (u_2 + 1)}
                (Prod.{(max u_2 u_6), (max u_2 u_6)} (UniformFun.{u_6, u_2} δ₁ β)
                  (UniformFun.{u_6, u_2} δ₁ β)) codomainRelations
                (uniformity.{(max u_2 u_6)} (UniformFun.{u_6, u_2} δ₁ β) leftSpace)
                codomainEntourageMem
                (UniformFun.gen.{u_6, u_2} δ₁ β) _U
                (UniformFun.hasBasis_uniformity.{u_6, u_2} δ₁ β inst) hU))
            (Filter.preimage_mem_comap.{(max u_1 u_2), (max u_2 u_7)} ambientFunctionPairs
              rightFunctionPairs rightEntourages
              restrictPairRight (UniformFun.gen.{u_7, u_2} δ₂ β _U)
              (Filter.HasBasis.mem_of_mem.{(max u_2 u_7), (u_2 + 1)}
                (Prod.{(max u_2 u_7), (max u_2 u_7)} (UniformFun.{u_7, u_2} δ₂ β)
                  (UniformFun.{u_7, u_2} δ₂ β)) codomainRelations
                (uniformity.{(max u_2 u_7)} (UniformFun.{u_7, u_2} δ₂ β) rightSpace)
                codomainEntourageMem
                (UniformFun.gen.{u_7, u_2} δ₂ β) _U
                (UniformFun.hasBasis_uniformity.{u_7, u_2} δ₂ β inst) hU)) (relationFromCover _U); :
    Eq.{(max (u_1 + 1) (u_2 + 1))} (UniformSpace.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β))
      ambientSpace
      (Min.min.{(max u_1 u_2)} (UniformSpace.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β))
        (instMinUniformSpace.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β))
        (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} (UniformFun.{u_1, u_2} α β)
          (UniformFun.{u_6, u_2} δ₁ β)
          (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1)), ((max u_2 u_6) + 1)}
            (UniformFun.{u_1, u_2} α β) (δ₁ → β) (UniformFun.{u_6, u_2} δ₁ β)
            (
              DFunLike.coe.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1)
                (u_6 + 1))}
              (Equiv.{(max (u_6 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1))} (δ₁ → β)
                (UniformFun.{u_6, u_2} δ₁ β)) (δ₁ → β)
              (fun _x : δ₁ → β => UniformFun.{u_6, u_2} δ₁ β)
              (
                EquivLike.toFunLike.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1)), (max
                  (u_2 + 1) (u_6 + 1))}
                (Equiv.{(max (u_6 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1))} (δ₁ → β)
                  (UniformFun.{u_6, u_2} δ₁ β)) (δ₁ → β) (UniformFun.{u_6, u_2} δ₁ β)
                (Equiv.instEquivLike.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1))} (δ₁ → β)
                  (UniformFun.{u_6, u_2} δ₁ β))) (UniformFun.ofFun.{u_6, u_2} δ₁ β))
            (
              Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
                (u_6 + 1))}
              (UniformFun.{u_1, u_2} α β) (α → β) (δ₁ → β)
              (fun x : α → β => Function.comp.{(u_6 + 1), (u_1 + 1), (u_2 + 1)} δ₁ α β x φ₁)
                unwrap))
          leftSpace)
        (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_7)} (UniformFun.{u_1, u_2} α β)
          (UniformFun.{u_7, u_2} δ₂ β)
          (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_7 + 1)), ((max u_2 u_7) + 1)}
            (UniformFun.{u_1, u_2} α β) (δ₂ → β) (UniformFun.{u_7, u_2} δ₂ β)
            (
              DFunLike.coe.{(max (u_2 + 1) (u_7 + 1)), (max (u_2 + 1) (u_7 + 1)), (max (u_2 + 1)
                (u_7 + 1))}
              (Equiv.{(max (u_7 + 1) (u_2 + 1)), (max (u_2 + 1) (u_7 + 1))} (δ₂ → β)
                (UniformFun.{u_7, u_2} δ₂ β)) (δ₂ → β)
              (fun _x : δ₂ → β => UniformFun.{u_7, u_2} δ₂ β)
              (
                EquivLike.toFunLike.{(max (u_2 + 1) (u_7 + 1)), (max (u_2 + 1) (u_7 + 1)), (max
                  (u_2 + 1) (u_7 + 1))}
                (Equiv.{(max (u_7 + 1) (u_2 + 1)), (max (u_2 + 1) (u_7 + 1))} (δ₂ → β)
                  (UniformFun.{u_7, u_2} δ₂ β)) (δ₂ → β) (UniformFun.{u_7, u_2} δ₂ β)
                (Equiv.instEquivLike.{(max (u_2 + 1) (u_7 + 1)), (max (u_2 + 1) (u_7 + 1))} (δ₂ → β)
                  (UniformFun.{u_7, u_2} δ₂ β))) (UniformFun.ofFun.{u_7, u_2} δ₂ β))
            (
              Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
                (u_7 + 1))}
              (UniformFun.{u_1, u_2} α β) (α → β) (δ₂ → β)
              (fun x : α → β => Function.comp.{(u_7 + 1), (u_1 + 1), (u_2 + 1)} δ₂ α β x φ₂)
                unwrap))
          rightSpace)) :=
  UniformSpace.ext.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) ambientSpace infOfPulledSpaces
    (le_antisymm.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
      (Filter.instPartialOrder.{(max u_1 u_2)} ambientFunctionPairs) ambientEntourages infEntourages
      (le_inf.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
        (Lattice.toSemilatticeInf.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
          (ConditionallyCompleteLattice.toLattice.{(max u_1 u_2)} (Filter.{(max u_1 u_2)}
            ambientFunctionPairs)
            (CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)}
              (Filter.{(max u_1 u_2)} ambientFunctionPairs)
              (Filter.instCompleteLatticeFilter.{(max u_1 u_2)} ambientFunctionPairs))))
                ambientEntourages leftPulledEntourages
        rightPulledEntourages
        (Iff.mp
          (Filter.Tendsto.{(max u_1 u_2), (max u_2 u_6)} ambientFunctionPairs leftFunctionPairs
            restrictPairLeft ambientEntourages leftEntourages)
          (filterLe ambientEntourages
            (Filter.comap.{(max u_1 u_2), (max u_2 u_6)} ambientFunctionPairs leftFunctionPairs
              restrictPairLeft leftEntourages))
          (Filter.tendsto_iff_comap.{(max u_1 u_2), (max u_2 u_6)} ambientFunctionPairs
            leftFunctionPairs restrictPairLeft ambientEntourages
            leftEntourages) (UniformFun.precomp_uniformContinuous.{u_1, u_2, u_6} α β δ₁ inst φ₁))
        (Iff.mp
          (Filter.Tendsto.{(max u_1 u_2), (max u_2 u_7)} ambientFunctionPairs rightFunctionPairs
            restrictPairRight ambientEntourages
            rightEntourages)
          (filterLe ambientEntourages
            (Filter.comap.{(max u_1 u_2), (max u_2 u_7)} ambientFunctionPairs rightFunctionPairs
              restrictPairRight rightEntourages))
          (Filter.tendsto_iff_comap.{(max u_1 u_2), (max u_2 u_7)} ambientFunctionPairs
            rightFunctionPairs restrictPairRight ambientEntourages
            rightEntourages) (UniformFun.precomp_uniformContinuous.{u_1, u_2, u_7} α β δ₂ inst φ₂)))
      (Iff.mpr
        (LE.le.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientUniformPairs)
          (Preorder.toLE.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientUniformPairs)
            (PartialOrder.toPreorder.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientUniformPairs)
              (Filter.instPartialOrder.{(max u_1 u_2)} ambientUniformPairs))) infEntourages
          (uniformity.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β) ambientSpace))
        (∀ i' : codomainRelations,
          (isCodomainEntourage i') →
            Membership.mem.{(max u_1 u_2), (max u_1 u_2)} (Set.{(max u_1 u_2)} ambientUniformPairs)
              (Filter.{(max u_1 u_2)} ambientUniformPairs) (Filter.instMembership.{(max u_1 u_2)}
                ambientUniformPairs)
              infEntourages (UniformFun.gen.{u_1, u_2} α β i'))
        (Filter.HasBasis.ge_iff.{(max u_1 u_2), (u_2 + 1)} ambientUniformPairs codomainRelations
          infEntourages
          (uniformity.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β) ambientSpace) codomainEntourageMem
          (UniformFun.gen.{u_1, u_2} α β) (UniformFun.hasBasis_uniformity.{u_1, u_2} α β inst))
        basisMemInInf))
end_theorem

explicit_theorem
uniformSpace_eq_iInf_precomp_of_cover.{u_1, u_2, u_4, u_6} {α : Type u_1}
    (β : Type u_2)
    {ι : Type u_4}
    [_ as inst : UniformSpace.{u_2} β]
    {δ : ι → Type u_6}
    (φ : ∀ i : ι, (δ i) → α)
    let pointSetEq := Eq.{(u_1 + 1)} (Set.{u_1} α);
    let indexMem := Membership.mem.{u_4, u_4} ι (Set.{u_4} ι) (Set.instMembership.{u_4} ι);
    let finiteSubcover :=
      fun I : Set.{u_4} ι =>
        And (Set.Finite.{u_4} ι I)
          (pointSetEq
            (Set.iUnion.{u_1, (u_4 + 1)} α ι
              (fun i : ι =>
                Set.iUnion.{u_1, 0} α (indexMem I i)
                  (fun _x : indexMem I i => Set.range.{u_1, (u_6 + 1)} α (δ i) (φ i))))
            (Set.univ.{u_1} α));
    (h_cover : Exists.{(u_4 + 1)} (Set.{u_4} ι) finiteSubcover)
    let ambientSpace := UniformFun.uniformSpace.{u_1, u_2} α β inst;
    let toFunCodomain := fun _x : UniformFun.{u_1, u_2} α β => α → β;
    let toFunEquivType :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} (UniformFun.{u_1, u_2} α β)
        (α → β);
    let toFunEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        (UniformFun.{u_1, u_2} α β) (α → β);
    let coeToFunEquiv :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        toFunEquivType (UniformFun.{u_1, u_2} α β);
    let toFunLikeOfEquiv :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
        (u_1 + 1))}
        toFunEquivType (UniformFun.{u_1, u_2} α β);
    let toFunLikeBetweenFunctions := toFunLikeOfEquiv (α → β);
    let applyToFunEquiv := coeToFunEquiv toFunCodomain (toFunLikeBetweenFunctions toFunEquivLike);
    let unwrap := applyToFunEquiv (UniformFun.toFun.{u_1, u_2} α β);
    let pulledWrappedSpaces :=
      fun i : ι =>
        UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} (UniformFun.{u_1, u_2} α β)
          (UniformFun.{u_6, u_2} (δ i) β)
          (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1)), ((max u_2 u_6) + 1)}
            (UniformFun.{u_1, u_2} α β) ((δ i) → β) (UniformFun.{u_6, u_2} (δ i) β)
            (
              DFunLike.coe.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1)
                (u_6 + 1))}
              (Equiv.{(max (u_6 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1))} ((δ i) → β)
                (UniformFun.{u_6, u_2} (δ i) β)) ((δ i) → β)
              (fun _x : (δ i) → β => UniformFun.{u_6, u_2} (δ i) β)
              (
                EquivLike.toFunLike.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1)), (max
                  (u_2 + 1) (u_6 + 1))}
                (Equiv.{(max (u_6 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1))} ((δ i) → β)
                  (UniformFun.{u_6, u_2} (δ i) β)) ((δ i) → β) (UniformFun.{u_6, u_2} (δ i) β)
                (Equiv.instEquivLike.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1))}
                  ((δ i) → β) (UniformFun.{u_6, u_2} (δ i) β)))
              (UniformFun.ofFun.{u_6, u_2} (δ i) β))
            (
              Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
                (u_6 + 1))}
              (UniformFun.{u_1, u_2} α β) (α → β) ((δ i) → β)
              (fun x : α → β => Function.comp.{(u_6 + 1), (u_1 + 1), (u_2 + 1)} (δ i) α β x (φ i))
              unwrap)) (UniformFun.uniformSpace.{u_6, u_2} (δ i) β inst);
    let ambientSpaceType := UniformSpace.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β);
    let codomainRelations := Set.{u_2} (Prod.{u_2, u_2} β β);
    let codomainFilters := Filter.{u_2} (Prod.{u_2, u_2} β β);
    let codomainFilterMem := Filter.instMembership.{u_2} (Prod.{u_2, u_2} β β);
    let codomainSetMem := Set.instMembership.{u_2} (Prod.{u_2, u_2} β β);
    let plainFiber := fun i : ι => (δ i) → β;
    let restrictionFiber := fun i : ι => ∀ _x : δ i, β;
    let rangeFromFiber := fun i : ι => Set.range.{u_1, (u_6 + 1)} α (δ i);
    let wrappedFiber := fun i : ι => UniformFun.{u_6, u_2} (δ i) β;
    let fiberBasis := fun i : ι => UniformFun.gen.{u_6, u_2} (δ i) β;
    let fiberSpace := fun i : ι => UniformFun.uniformSpace.{u_6, u_2} (δ i) β inst;
    let pointMem := Membership.mem.{u_1, u_1} α (Set.{u_1} α) (Set.instMembership.{u_1} α);
    let ambientFunctionPairs :=
      Prod.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β) (UniformFun.{u_1, u_2} α β);
    let ambientUniformPairs :=
      Prod.{(max u_2 u_1), (max u_2 u_1)} (UniformFun.{u_1, u_2} α β) (UniformFun.{u_1, u_2} α β);
    let coveringRange := fun i : ι => rangeFromFiber i (φ i);
    let ambientEntourages := uniformity.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) ambientSpace;
    let intersectOverIndices := Set.iInter.{(max u_1 u_2), (u_4 + 1)} ambientFunctionPairs ι;
    let wrappingCodomain := fun i : ι => fun _x : plainFiber i => wrappedFiber i;
    let plainFiberPairs := fun i : ι => Prod.{(max u_2 u_6), (max u_2 u_6)} (restrictionFiber i)
      (restrictionFiber i);
    let wrappingEquivType :=
      fun i : ι =>
        Equiv.{(max (u_6 + 1) (u_2 + 1)), (max (u_2 + 1) (u_6 + 1))} (plainFiber i) (wrappedFiber
          i);
    let wrappingEquivLike :=
      fun i : ι =>
        Equiv.instEquivLike.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1))} (plainFiber i)
          (wrappedFiber i);
    let infOfSpaces :=
      iInf.{(max u_1 u_2), (u_4 + 1)} ambientSpaceType ι
        (instInfSetUniformSpace.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β));
    let infOfFiltersWith := iInf.{(max u_1 u_2), (u_4 + 1)} (Filter.{(max u_1 u_2)}
      ambientFunctionPairs) ι;
    let wrappedFiberPairs := fun _i : ι => Prod.{(max u_2 u_6), (max u_2 u_6)} (wrappedFiber _i)
      (wrappedFiber _i);
    let makeFiberPair := fun _i : ι => Prod.mk.{(max u_2 u_6), (max u_2 u_6)} (wrappedFiber _i)
      (wrappedFiber _i);
    let coeWrappingEquiv :=
      fun i : ι =>
          DFunLike.coe.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 +
            1))}
          (wrappingEquivType i);
    let wrappingFunLikeOfEquiv :=
      fun i : ι =>
          EquivLike.toFunLike.{(max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1) (u_6 + 1)), (max (u_2 + 1)
            (u_6 + 1))}
          (wrappingEquivType i);
    let restrictFunction := fun i : ι => fun f : UniformFun.{u_1, u_2} α β => fun x : δ i => f (φ i
      x);
    let fiberEntourages := fun _i : ι => uniformity.{(max u_2 u_6)} (wrappedFiber _i) (fiberSpace
      _i);
    let mapPairToFirstFiber :=
      fun i : ι =>
        Prod.map.{(max u_1 u_2), (max u_2 u_6), (max u_1 u_2), (max u_2 u_6)}
          (UniformFun.{u_1, u_2} α β) (restrictionFiber i) (UniformFun.{u_1, u_2} α β);
    let codomainPairMem := Membership.mem.{u_2, u_2} (Prod.{u_2, u_2} β β) codomainRelations
      codomainSetMem;
    let existsOverMember := fun _I : Set.{u_4} ι => fun x' : ι => Exists.{0} (indexMem _I x');
    let unionOverMember := fun I : Set.{u_4} ι => fun i : ι => Set.iUnion.{u_1, 0} α (indexMem I i);
    let codomainFilterContains := Membership.mem.{u_2, u_2} codomainRelations codomainFilters
      codomainFilterMem;
    let memCoveringRange := fun x' : ι => pointMem (coveringRange x');
    let coeWrappingFromFiber := fun i : ι => coeWrappingEquiv i (plainFiber i);
    let wrappingFunLikeFromFiber := fun i : ι => wrappingFunLikeOfEquiv i (plainFiber i);
    let mapPairToFiber := fun i : ι => mapPairToFirstFiber i (restrictionFiber i);
    let pointCoveredByIndex := fun x : α => fun x' : ι => memCoveringRange x' x;
    let codomainEntourageMem := codomainFilterContains (uniformity.{u_2} β inst);
    let ambientPairMemWith := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} ambientFunctionPairs
      (Set.{(max u_1 u_2)} ambientFunctionPairs);
    let ambientFilterSemilatticeInf :=
      CompleteLattice.toCompleteSemilatticeInf.{(max u_1 u_2)} (Filter.{(max u_1 u_2)}
        ambientFunctionPairs)
        (Filter.instCompleteLatticeFilter.{(max u_1 u_2)} ambientFunctionPairs);
    let ambientFilterPreorder :=
      PartialOrder.toPreorder.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
        (Filter.instPartialOrder.{(max u_1 u_2)} ambientFunctionPairs);
    let preimageFromPlainPairs := fun i : ι => Set.preimage.{(max u_1 u_2), (max u_2 u_6)}
      ambientFunctionPairs (plainFiberPairs i);
    let ambientFilterMemWith :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} (Set.{(max u_1 u_2)} ambientFunctionPairs)
        (Filter.{(max u_1 u_2)} ambientFunctionPairs);
    let relationContainsPair := fun U : codomainRelations => codomainPairMem U;
    let rangeAtMember := fun I : Set.{u_4} ι => fun i : ι => fun _x : indexMem I i => coveringRange
      i;
    let wrappingFunLikeBetweenFibers := fun i : ι => wrappingFunLikeFromFiber i (wrappedFiber i);
    let pullbackPlainSpace :=
      fun i : ι =>
        UniformSpace.comap.{(max u_1 u_2), (max u_2 u_6)} (UniformFun.{u_1, u_2} α β)
          (restrictionFiber i)
          (restrictFunction i);
    let comapWrappedFiberFilter := fun _i : ι => Filter.comap.{(max u_1 u_2), (max u_2 u_6)}
      ambientFunctionPairs (wrappedFiberPairs _i);
    let intersectOverMember :=
      fun _I : Set.{u_4} ι => fun i : ι => Set.iInter.{(max u_1 u_2), 0} ambientFunctionPairs
        (indexMem _I i);
    let isCodomainEntourage := fun i' : codomainRelations => codomainEntourageMem i';
    let coeWrappingToFiber := fun i : ι => coeWrappingFromFiber i (wrappingCodomain i);
    let pulledPlainSpaces := fun i : ι => pullbackPlainSpace i (fiberSpace i);
    let uniformityOfPullback :=
      fun i : ι =>
        uniformity_comap.{(max u_1 u_2), (max u_2 u_6)} (UniformFun.{u_1, u_2} α β)
          (restrictionFiber i)
          (fiberSpace i) (restrictFunction i);
    let ambientPairMem := ambientPairMemWith (Set.instMembership.{(max u_1 u_2)}
      ambientFunctionPairs);
    let mapPairWithFirstRestriction := fun i : ι => mapPairToFiber i (restrictFunction i);
    let ambientFilterContains := ambientFilterMemWith (Filter.instMembership.{(max u_1 u_2)}
      ambientFunctionPairs);
    let pointCoveredAtMember :=
      fun _I : Set.{u_4} ι => fun x : α => fun x' : ι => fun _x : indexMem _I x' =>
        pointCoveredByIndex x x';
    let ambientFilterInfSet :=
      CompleteSemilatticeInf.toInfSet.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
        ambientFilterSemilatticeInf;
    let ambientFilterLE := Preorder.toLE.{(max u_1 u_2)} (Filter.{(max u_1 u_2)}
      ambientFunctionPairs) ambientFilterPreorder;
    let rangesAtIndexMembers := fun I : Set.{u_4} ι => fun i : ι => unionOverMember I i
      (rangeAtMember I i);
    let wrappingFunLike := fun i : ι => wrappingFunLikeBetweenFibers i (wrappingEquivLike i);
    let uniformitiesOfPulledSpaces := fun i : ι => uniformity.{(max u_1 u_2)} (UniformFun.{u_1, u_2}
      α β) (pulledPlainSpaces i);
    let subcoverRanges := fun I : Set.{u_4} ι => Set.iUnion.{u_1, (u_4 + 1)} α ι
      (rangesAtIndexMembers I);
    let subcoverRangesEq := fun I : Set.{u_4} ι => pointSetEq (subcoverRanges I);
    let restrictPlainPair := fun i : ι => mapPairWithFirstRestriction i (restrictFunction i);
    let coveredAtSomeMember :=
      fun _I : Set.{u_4} ι => fun x : α => fun x' : ι => existsOverMember _I x'
        (pointCoveredAtMember _I x x');
    let subcoverCovers := fun I : Set.{u_4} ι => subcoverRangesEq I (Set.univ.{u_1} α);
    let filterLe := LE.le.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
      ambientFilterLE;
    let infOfSpacesEntourages := uniformity.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) (infOfSpaces
      pulledPlainSpaces);
    let applyWrappingEquiv := fun i : ι => coeWrappingToFiber i (wrappingFunLike i);
    let unwrapFirst :=
      fun x : ambientFunctionPairs =>
        unwrap
          (Prod.fst.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
            (UniformFun.{u_1, u_2} α β) x);
    let unwrapSecond :=
      fun x : ambientFunctionPairs =>
        unwrap
          (Prod.snd.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
            (UniformFun.{u_1, u_2} α β) x);
    let preimageUnderRestriction := fun i : ι => preimageFromPlainPairs i (restrictPlainPair i);
    let wrapFiberFunction := fun i : ι => applyWrappingEquiv i (UniformFun.ofFun.{u_6, u_2} (δ i)
      β);
    let evalFirst := fun _q : ambientFunctionPairs => fun x : α => unwrapFirst _q x;
    let evalSecond := fun _q : ambientFunctionPairs => fun x : α => unwrapSecond _q x;
    let valuePairWithFirst := fun _q : ambientFunctionPairs => fun x : α => Prod.mk.{u_2, u_2} β β
      (evalFirst _q x);
    let composeFirstOnFiber :=
      fun _i : ι =>
        fun x : ambientFunctionPairs => Function.comp.{(u_6 + 1), (u_1 + 1), (u_2 + 1)} (δ _i) α β
          (unwrapFirst x);
    let composeSecondOnFiber :=
      fun _i : ι =>
        fun x : ambientFunctionPairs => Function.comp.{(u_6 + 1), (u_1 + 1), (u_2 + 1)} (δ _i) α β
          (unwrapSecond x);
    let restrictFirst := fun _i : ι => fun x : ambientFunctionPairs => composeFirstOnFiber _i x (φ
      _i);
    let restrictSecond := fun _i : ι => fun x : ambientFunctionPairs => composeSecondOnFiber _i x (φ
      _i);
    let pullbackFiberBasis := fun U : codomainRelations => fun i : ι => preimageUnderRestriction i
      (fiberBasis i U);
    let basisAtMember :=
      fun _I : Set.{u_4} ι => fun U : codomainRelations => fun i : ι => fun _x : indexMem _I i =>
        pullbackFiberBasis U i;
    let basisIntersectionAtIndex :=
      fun _I : Set.{u_4} ι => fun U : codomainRelations => fun i : ι => intersectOverMember _I i
        (basisAtMember _I U i);
    let basisIntersectionOnSubcover := fun _I : Set.{u_4} ι => fun U : codomainRelations =>
      intersectOverIndices (basisIntersectionAtIndex _I U);
    let evalPair := fun _q : ambientFunctionPairs => fun x : α => valuePairWithFirst _q x
      (evalSecond _q x);
    let wrappedFirstRestriction := fun _i : ι => fun x : ambientFunctionPairs => wrapFiberFunction
      _i (restrictFirst _i x);
    let wrappedSecondRestriction := fun _i : ι => fun x : ambientFunctionPairs => wrapFiberFunction
      _i (restrictSecond _i x);
    let pointwiseRelation := fun U : codomainRelations => fun _q : ambientFunctionPairs => fun x : α
      => relationContainsPair U (evalPair _q x);
    let memSubcoverBasisIntersection := fun _I : Set.{u_4} ι => fun U : codomainRelations =>
      ambientPairMem (basisIntersectionOnSubcover _I U);
    let restrictedPairWithFirst := fun _i : ι => fun x : ambientFunctionPairs => makeFiberPair _i
      (wrappedFirstRestriction _i x);
    let satisfiesSubcoverBasis := fun _I : Set.{u_4} ι => fun U : codomainRelations => fun _q :
      ambientFunctionPairs => memSubcoverBasisIntersection _I U _q;
    let restrictWrappedPair := fun _i : ι => fun x : ambientFunctionPairs => restrictedPairWithFirst
      _i x (wrappedSecondRestriction _i x);
    let pullbackFiberFilter := fun _i : ι => comapWrappedFiberFilter _i (restrictWrappedPair _i);
    let pulledFiberEntourages := fun _i : ι => pullbackFiberFilter _i (fiberEntourages _i);
    let infOfPulledFilters := infOfFiltersWith ambientFilterInfSet pulledFiberEntourages;
    let fiberBasisMemInInf :=
      fun _I : Set.{u_4} ι =>
        fun U : codomainRelations =>
          fun hU : isCodomainEntourage U =>
            fun i : ι =>
              fun _x : indexMem _I i =>
                Filter.mem_iInf_of_mem.{(max u_1 u_2), (u_4 + 1)} ambientFunctionPairs ι
                pulledFiberEntourages i (pullbackFiberBasis U i)
                  (Filter.preimage_mem_comap.{(max u_1 u_2), (max u_2 u_6)} ambientFunctionPairs
                (wrappedFiberPairs i)
                    (fiberEntourages i) (restrictWrappedPair i) (fiberBasis i U)
                    (Filter.HasBasis.mem_of_mem.{(max u_2 u_6), (u_2 + 1)} (wrappedFiberPairs i)
                codomainRelations
                      (fiberEntourages i) codomainEntourageMem (fiberBasis i) U
                      (UniformFun.hasBasis_uniformity.{u_6, u_2} (δ i) β inst) hU));
    let ambientLeFiberPullback :=
      fun _i : ι =>
        Iff.mp
          (Filter.Tendsto.{(max u_1 u_2), (max u_2 u_6)} ambientFunctionPairs (wrappedFiberPairs _i)
            (restrictWrappedPair _i) ambientEntourages
            (fiberEntourages _i)) (filterLe ambientEntourages (pulledFiberEntourages _i))
          (Filter.tendsto_iff_comap.{(max u_1 u_2), (max u_2 u_6)} ambientFunctionPairs
            (wrappedFiberPairs _i) (restrictWrappedPair _i)
            ambientEntourages (fiberEntourages _i))
          (UniformFun.precomp_uniformContinuous.{u_1, u_2, u_6} α β (δ _i) inst (φ _i));
    let relationFromSubcover :=
      fun _I : Set.{u_4} ι =>
        fun hI : finiteSubcover _I =>
          fun U : codomainRelations =>
            fun _q : ambientFunctionPairs =>
              fun hfg : satisfiesSubcoverBasis _I U _q =>
                fun x : α =>
                  Exists.elim.{(u_4 + 1)} ι (coveredAtSomeMember _I x) (pointwiseRelation U _q x)
                    (Iff.mp (pointMem (subcoverRanges _I) x) (Exists.{(u_4 + 1)} ι
                (coveredAtSomeMember _I x))
                      (Set.mem_iUnion₂.{u_1, (u_4 + 1), 0} α ι (indexMem _I) x (rangeAtMember _I))
                      (Eq.ge.{u_1} (Set.{u_1} α)
                        (PartialOrder.toPreorder.{u_1} (Set.{u_1} α)
                          (ConditionallyCompletePartialOrderSup.toPartialOrder.{u_1} (Set.{u_1} α)
                            (
  ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup.{u_1}
                              (Set.{u_1} α)
                              (
  ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{u_1}
                                (Set.{u_1} α)
                                (CompleteLattice.toConditionallyCompleteLattice.{u_1} (Set.{u_1} α)
                                  (CompleteBooleanAlgebra.toCompleteLattice.{u_1} (Set.{u_1} α)
                                    (CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1}
                                      (Set.{u_1} α) (Set.instCompleteAtomicBooleanAlgebra.{u_1}
                                        α))))))))
                        (subcoverRanges _I) (Set.univ.{u_1} α)
                        (And.right (Set.Finite.{u_4} ι _I) (subcoverCovers _I) hI) x
                        (Set.mem_univ.{u_1} α x)))
                    (fun i : ι =>
                      fun hi : coveredAtSomeMember _I x i =>
                        Exists.elim.{0} (indexMem _I i) (pointCoveredAtMember _I x i)
                (pointwiseRelation U _q x) hi
                          (fun h : indexMem _I i =>
                            fun hi' : pointCoveredByIndex x i =>
                              Exists.elim.{(u_6 + 1)} (δ i)
                                (fun x' : δ i => Eq.{(u_1 + 1)} α (φ i x') x) (pointwiseRelation U
                _q x) hi'
                                (fun y : δ i =>
                                  Eq.rec.{0, (u_1 + 1)} α (φ i y)
                                    (fun x' : α =>
                                      fun _x : Eq.{(u_1 + 1)} α (φ i y) x' => pointwiseRelation U _q
                x')
                                    (Iff.mp (satisfiesSubcoverBasis _I U _q)
                                      (∀ i' : ι, ∀ _x : indexMem _I i', ambientPairMem
                (pullbackFiberBasis U i') _q)
                                      (Set.mem_iInter₂.{(max u_1 u_2), (u_4 + 1), 0}
                ambientFunctionPairs ι (indexMem _I)
                                        _q (basisAtMember _I U)) hfg i h y) x)));
    let ambientBasisMemInInf :=
      fun _I : Set.{u_4} ι =>
        fun hI : finiteSubcover _I =>
          fun U : codomainRelations =>
            fun hU : isCodomainEntourage U =>
              Filter.mem_of_superset.{(max u_1 u_2)} ambientFunctionPairs infOfPulledFilters
                (basisIntersectionOnSubcover _I U)
                (UniformFun.gen.{u_1, u_2} α β U)
                (Iff.mpr (ambientFilterContains infOfPulledFilters (basisIntersectionOnSubcover _I
                U))
                  (∀ i : ι, (indexMem _I i) → ambientFilterContains infOfPulledFilters
                (pullbackFiberBasis U i))
                  (Filter.biInter_mem.{(max u_1 u_2), u_4} ambientFunctionPairs infOfPulledFilters ι
                (pullbackFiberBasis U) _I
                    (And.left (Set.Finite.{u_4} ι _I) (subcoverCovers _I) hI)) (fiberBasisMemInInf
                _I U hU))
                (relationFromSubcover _I hI U);
    let pullbackInfLeAmbient :=
      fun _I : Set.{u_4} ι =>
        fun hI : finiteSubcover _I =>
          Iff.mpr
            (LE.le.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientUniformPairs)
              (Preorder.toLE.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientUniformPairs)
                (PartialOrder.toPreorder.{(max u_1 u_2)} (Filter.{(max u_1 u_2)}
                ambientUniformPairs)
                  (Filter.instPartialOrder.{(max u_1 u_2)} ambientUniformPairs))) infOfPulledFilters
              (uniformity.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β) ambientSpace))
            (∀ i' : codomainRelations,
              (isCodomainEntourage i') →
                Membership.mem.{(max u_1 u_2), (max u_1 u_2)} (Set.{(max u_1 u_2)}
                ambientUniformPairs)
                  (Filter.{(max u_1 u_2)} ambientUniformPairs) (Filter.instMembership.{(max u_1
                u_2)} ambientUniformPairs) infOfPulledFilters
                  (UniformFun.gen.{u_1, u_2} α β i'))
            (Filter.HasBasis.ge_iff.{(max u_1 u_2), (u_2 + 1)} ambientUniformPairs codomainRelations
              infOfPulledFilters
              (uniformity.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β) ambientSpace)
                codomainEntourageMem
              (UniformFun.gen.{u_1, u_2} α β) (UniformFun.hasBasis_uniformity.{u_1, u_2} α β inst))
            (ambientBasisMemInInf _I hI); :
    Eq.{(max (u_1 + 1) (u_2 + 1))} (UniformSpace.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β))
      ambientSpace
      (iInf.{(max u_1 u_2), (u_4 + 1)} (UniformSpace.{(max u_2 u_1)} (UniformFun.{u_1, u_2} α β)) ι
        (instInfSetUniformSpace.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)) pulledWrappedSpaces) :=
  UniformSpace.ext.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) ambientSpace (infOfSpaces
    pulledPlainSpaces)
    (Eq.trans.{(max (u_1 + 1) (u_2 + 1))} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
      ambientEntourages infOfPulledFilters infOfSpacesEntourages
      (le_antisymm.{(max u_1 u_2)} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
        (Filter.instPartialOrder.{(max u_1 u_2)} ambientFunctionPairs) ambientEntourages
          infOfPulledFilters
        (le_iInf.{(max u_1 u_2), (u_4 + 1)} (Filter.{(max u_1 u_2)} ambientFunctionPairs) ι
          (Filter.instCompleteLatticeFilter.{(max u_1 u_2)} ambientFunctionPairs)
            pulledFiberEntourages ambientEntourages ambientLeFiberPullback)
        (Exists.elim.{(u_4 + 1)} (Set.{u_4} ι) finiteSubcover (filterLe infOfPulledFilters
          ambientEntourages) h_cover pullbackInfLeAmbient))
      (Eq.symm.{(max (u_1 + 1) (u_2 + 1))} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
        infOfSpacesEntourages infOfPulledFilters
        (Eq.trans.{(max (u_1 + 1) (u_2 + 1))} (Filter.{(max u_1 u_2)} ambientFunctionPairs)
          infOfSpacesEntourages
          (infOfFiltersWith (Filter.instInfSet.{(max u_1 u_2)} ambientFunctionPairs)
            uniformitiesOfPulledSpaces) infOfPulledFilters
          (iInf_uniformity.{(max u_1 u_2), (u_4 + 1)} (UniformFun.{u_1, u_2} α β) ι
            pulledPlainSpaces)
          (iInf_congr.{(max u_1 u_2), (u_4 + 1)} (Filter.{(max u_1 u_2)} ambientFunctionPairs) ι
            (Filter.instInfSet.{(max u_1 u_2)} ambientFunctionPairs) uniformitiesOfPulledSpaces
              pulledFiberEntourages uniformityOfPullback))))
end_theorem

end UniformFun
