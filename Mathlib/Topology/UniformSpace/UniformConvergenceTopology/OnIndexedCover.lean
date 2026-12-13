/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.OnCover
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Indexed covers for convergence on a family

The uniform structure is the infimum of the pullbacks along precomposition.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_theorem
uniformSpace_eq_iInf_precomp_of_cover.{u_1, u_2, u_4, u_5}
    {α : Type u_1}
    {β : Type u_2}
    {ι : Type u_4}
    [_ as valueUniformity : UniformSpace.{u_2} β]
    (𝔖 : Set.{u_1} (Set.{u_1} α))
    {δ : ι → Type u_5}
    (φ : ∀ i : ι, (δ i) → α)
    (𝔗 : ∀ i : ι, Set.{u_5} (Set.{u_5} (δ i)))
    (h_image :
      ∀ i : ι,
        Set.MapsTo.{u_5, u_1} (Set.{u_5} (δ i)) (Set.{u_1} α)
          (fun x : Set.{u_5} (δ i) => Set.image.{u_5, u_1} (δ i) α (φ i) x) (𝔗 i) 𝔖)
    (h_preimage :
      ∀ i : ι,
        Set.MapsTo.{u_1, u_5} (Set.{u_1} α) (Set.{u_5} (δ i))
          (fun x : Set.{u_1} α => Set.preimage.{u_5, u_1} (δ i) α (φ i) x) 𝔖 (𝔗 i))
    let indexSetMembership := Set.instMembership.{u_4} ι;
    let sourceSubsetsOrder := LE.le.{u_1} (Set.{u_1} α) (Set.instLE.{u_1} α);
    let indexSubsetsMembership := Membership.mem.{u_4, u_4} ι (Set.{u_4} ι) indexSetMembership;
    let sourceFamiliesMembership :=
      Membership.mem.{u_1, u_1} (Set.{u_1} α) (Set.{u_1} (Set.{u_1} α))
        (Set.instMembership.{u_1} (Set.{u_1} α));
    (h_cover :
      ∀ S : Set.{u_1} α,
        (sourceFamiliesMembership 𝔖 S) →
          Exists.{(u_4 + 1)} (Set.{u_4} ι)
            (fun I : Set.{u_4} ι =>
              And (Set.Finite.{u_4} ι I)
                (sourceSubsetsOrder S
                  (Set.iUnion.{u_1, (u_4 + 1)} α ι
                    (fun i : ι =>
                      Set.iUnion.{u_1, 0} α (indexSubsetsMembership I i)
                      (fun _x' : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i)))))))
    -- Restrictions along the indexed cover maps.
    let sourceFamilyFunctions := UniformOnFun.{u_1, u_2} α β 𝔖;
    let evaluateSourceFamily := UniformOnFun.underlying.{u_1, u_2} α β 𝔖;
    let restrictSource :=
      fun S : Set.{u_1} α =>
        Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
          sourceFamilyFunctions (α → β) ((Set.Elem.{u_1} α S) → β)
          (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) evaluateSourceFamily;
    let precompose :=
      fun i : ι =>
        Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
          sourceFamilyFunctions ((δ i) → β) (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
          (UniformOnFun.mk.{u_5, u_2} (δ i) β (𝔗 i))
          (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_5) + 1)}
            sourceFamilyFunctions (α → β) ((δ i) → β)
            (fun x : α → β => Function.comp.{(u_5 + 1), (u_1 + 1), (u_2 + 1)} (δ i) α β x (φ i))
            evaluateSourceFamily);
    let restrictTarget :=
      fun S : Set.{u_1} α =>
        fun i : ι =>
          Function.comp.{((max u_2 u_5) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
            (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)) ((δ i) → β)
            ((Set.Elem.{u_5} (δ i) (Set.preimage.{u_5, u_1} (δ i) α (φ i) S)) → β)
            (Set.domRestrict.{u_5, u_2} (δ i) (fun _x : δ i => β)
              (Set.preimage.{u_5, u_1} (δ i) α (φ i) S))
            (UniformOnFun.underlying.{u_5, u_2} (δ i) β (𝔗 i));
    let restrictedMap :=
      fun S : Set.{u_1} α => fun i : ι => Set.restrictPreimage.{u_5, u_1} (δ i) α S (φ i);
    let restrictPrecompose :=
      fun S : Set.{u_1} α =>
        fun i : ι =>
          fun x : UniformFun.{u_1, u_2} (Set.Elem.{u_1} α S) β =>
            Function.comp.{(u_5 + 1), (u_1 + 1), (u_2 + 1)}
              (Set.Elem.{u_5} (δ i) (Set.preimage.{u_5, u_1} (δ i) α (φ i) S)) (Set.Elem.{u_1} α S)
              β x ((restrictedMap S) i);
    let sourceSubsetUniformFunctions :=
      fun S : Set.{u_1} α => UniformFun.{u_1, u_2} (Set.Elem.{u_1} α S) β;
    let composeFiberToValue :=
      fun i : ι => Function.comp.{(u_5 + 1), (u_1 + 1), (u_2 + 1)} (δ i) α β;
    let coordinatePreimage :=
      fun S : Set.{u_1} α =>
        fun i : ι => Set.Elem.{u_5} (δ i) (Set.preimage.{u_5, u_1} (δ i) α (φ i) S);
    let coordinatePreimageUniformity :=
      fun S : Set.{u_1} α =>
        fun i : ι => UniformFun.uniformSpace.{u_5, u_2} (coordinatePreimage S i) β valueUniformity;
    let pullbackFromFiberFamilyToSourceFamily :=
      fun i : ι =>
        UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
          (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i));
    let sourceSubsetUniformFunctionsPullback :=
      fun S : Set.{u_1} α =>
        UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
          (sourceSubsetUniformFunctions S) (restrictSource S);
    let coordinatePreimageUniformFunctionsPullback :=
      fun S : Set.{u_1} α =>
        fun i : ι =>
          UniformSpace.comap.{(max u_2 u_5), (max u_2 u_5)} (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
            (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictTarget S) i);
    let postcomposeWithConstructFiberFamily :=
      fun i : ι =>
        Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
          sourceFamilyFunctions ((δ i) → β) (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
          (UniformOnFun.mk.{u_5, u_2} (δ i) β (𝔗 i));
    let fiberFamilyFunctionsPullbackUniformity :=
      fun i : ι =>
        pullbackFromFiberFamilyToSourceFamily i (precompose i)
          (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i));
    let sourceSetMembership := Set.instMembership.{u_1} α;
    let sourceFamilyUniformity := UniformOnFun.uniformSpace.{u_1, u_2} α β valueUniformity 𝔖;
    let sourceFamilyUniformities := UniformSpace.{(max u_1 u_2)} sourceFamilyFunctions;
    let sourceFamilyFunctionsInfSet := instInfSetUniformSpace.{(max u_1 u_2)} sourceFamilyFunctions;
    let sourceSubsetsMembership := Membership.mem.{u_1, u_1} α (Set.{u_1} α) sourceSetMembership;
    let sourceFamilyFunctionsPartialOrder :=
      instPartialOrderUniformSpace.{(max u_1 u_2)} sourceFamilyFunctions;
    let sourceFamilyFunctionsCompleteLattice :=
      instCompleteLatticeUniformSpace.{(max u_1 u_2)} sourceFamilyFunctions;
    let sourceFamilyUniformitiesInfimum :=
      iInf.{(max u_1 u_2), (u_4 + 1)} sourceFamilyUniformities ι sourceFamilyFunctionsInfSet;
    let sourceFamilyUniformitiesOrder :=
      LE.le.{(max u_1 u_2)} sourceFamilyUniformities
        (Preorder.toLE.{(max u_1 u_2)} sourceFamilyUniformities
          (PartialOrder.toPreorder.{(max u_1 u_2)} sourceFamilyUniformities
            sourceFamilyFunctionsPartialOrder));
    let claim :=
      Eq.{(max (u_1 + 1) (u_2 + 1))} (UniformSpace.{(max u_2 u_1)} sourceFamilyFunctions)
        sourceFamilyUniformity
        (iInf.{(max u_1 u_2), (u_4 + 1)} (UniformSpace.{(max u_2 u_1)} sourceFamilyFunctions) ι
          sourceFamilyFunctionsInfSet
          (fun i : ι =>
            UniformSpace.comap.{(max u_1 u_2), (max u_5 u_2)} sourceFamilyFunctions
              (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
              (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_5 + 1) (u_2 + 1)),
                ((max u_5 u_2) + 1)} sourceFamilyFunctions ((δ i) → β)
                (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
                (DFunLike.coe.{(max (u_5 + 1) (u_2 + 1)), (max (u_5 + 1) (u_2 + 1)),
                  (max (u_5 + 1) (u_2 + 1))}
                  (Equiv.{(max (u_5 + 1) (u_2 + 1)), (max (u_2 + 1) (u_5 + 1))} ((δ i) → β)
                    (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))) ((δ i) → β)
                  (fun _x : (δ i) → β => UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
                  (EquivLike.toFunLike.{(max (u_5 + 1) (u_2 + 1)), (max (u_5 + 1) (u_2 + 1)),
                    (max (u_5 + 1) (u_2 + 1))}
                    (Equiv.{(max (u_5 + 1) (u_2 + 1)), (max (u_2 + 1) (u_5 + 1))} ((δ i) → β)
                      (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))) ((δ i) → β)
                    (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
                    (Equiv.instEquivLike.{(max (u_5 + 1) (u_2 + 1)), (max (u_5 + 1) (u_2 + 1))}
                      ((δ i) → β) (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))))
                  (UniformOnFun.ofFun.{u_5, u_2} (δ i) β (𝔗 i)))
                (Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1)),
                  (max (u_5 + 1) (u_2 + 1))} sourceFamilyFunctions (α → β) ((δ i) → β)
                  (fun x : α → β =>
                    Function.comp.{(u_5 + 1), (u_1 + 1), (u_2 + 1)} (δ i) α β x (φ i))
                  (DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
                    (max (u_1 + 1) (u_2 + 1))}
                    (Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
                      sourceFamilyFunctions (α → β)) sourceFamilyFunctions
                    (fun _x : sourceFamilyFunctions => α → β)
                    (EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
                    (max (u_1 + 1) (u_2 + 1))}
                      (Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
                      sourceFamilyFunctions (α → β)) sourceFamilyFunctions (α → β)
                      (Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
                      sourceFamilyFunctions (α → β))) (UniformOnFun.toFun.{u_1, u_2} α β 𝔖))))
              (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i)))); : claim :=
  le_antisymm.{(max u_1 u_2)} sourceFamilyUniformities sourceFamilyFunctionsPartialOrder
    sourceFamilyUniformity
    (sourceFamilyUniformitiesInfimum
      (fun i : ι =>
        pullbackFromFiberFamilyToSourceFamily i
          (postcomposeWithConstructFiberFamily i
            (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_5) + 1)}
              sourceFamilyFunctions (α → β) ((δ i) → β)
              (fun x : α → β => composeFiberToValue i x (φ i)) evaluateSourceFamily))
          (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i))))
    (le_iInf.{(max u_1 u_2), (u_4 + 1)} sourceFamilyUniformities ι
      sourceFamilyFunctionsCompleteLattice
      (fun i : ι =>
        pullbackFromFiberFamilyToSourceFamily i
          (postcomposeWithConstructFiberFamily i
            (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_5) + 1)}
              sourceFamilyFunctions (α → β) ((δ i) → β)
              (fun x : α → β => composeFiberToValue i x (φ i)) evaluateSourceFamily))
          (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i)))
      sourceFamilyUniformity
      (fun i : ι =>
        Iff.mp
          (UniformContinuous.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
            (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)) sourceFamilyUniformity
            (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i))
            (postcomposeWithConstructFiberFamily i
              (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_5) + 1)}
                sourceFamilyFunctions (α → β) ((δ i) → β)
                (fun x : α → β => composeFiberToValue i x (φ i)) evaluateSourceFamily)))
          (sourceFamilyUniformitiesOrder sourceFamilyUniformity
            (pullbackFromFiberFamilyToSourceFamily i
              (postcomposeWithConstructFiberFamily i
                (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_5) + 1)}
                  sourceFamilyFunctions (α → β) ((δ i) → β)
                  (fun x : α → β => composeFiberToValue i x (φ i)) evaluateSourceFamily))
              (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i))))
          (uniformContinuous_iff_le_comap.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
            (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)) sourceFamilyUniformity
            (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i))
            (postcomposeWithConstructFiberFamily i
              (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_5) + 1)}
                sourceFamilyFunctions (α → β) ((δ i) → β)
                (fun x : α → β => composeFiberToValue i x (φ i)) evaluateSourceFamily)))
          (UniformOnFun.precomp_uniformContinuous.{u_1, u_2, u_5} α β (δ i) valueUniformity 𝔖 (𝔗 i)
            (φ i) (h_image i))))
    (le_iInf₂.{(max u_1 u_2), (u_1 + 1), 0} sourceFamilyUniformities (Set.{u_1} α)
      (sourceFamiliesMembership 𝔖) sourceFamilyFunctionsCompleteLattice
      (sourceFamilyUniformitiesInfimum
        (fun i : ι =>
          pullbackFromFiberFamilyToSourceFamily i
            (postcomposeWithConstructFiberFamily i
              (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_2 u_5) + 1)}
                sourceFamilyFunctions (α → β) ((δ i) → β)
                (fun x : α → β => composeFiberToValue i x (φ i)) evaluateSourceFamily))
            (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i))))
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
            Exists.{(u_4 + 1)} (Set.{u_4} ι)
              (fun I : Set.{u_4} ι =>
                And (Set.Finite.{u_4} ι I)
                  (Eq.{(u_1 + 1)} (Set.{u_1} (Set.Elem.{u_1} α S))
                    (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))) (Set.univ.{u_1} (Set.Elem.{u_1} α S)))) :=
            Exists.casesOn.{(u_4 + 1)} (Set.{u_4} ι)
              (fun I : Set.{u_4} ι =>
                And (Set.Finite.{u_4} ι I)
                  (sourceSubsetsOrder S
                    (Set.iUnion.{u_1, (u_4 + 1)} α ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} α (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))))))
              (fun _x :
                Exists.{(u_4 + 1)} (Set.{u_4} ι)
                  (fun I : Set.{u_4} ι =>
                    And (Set.Finite.{u_4} ι I)
                      (sourceSubsetsOrder S
                      (Set.iUnion.{u_1, (u_4 + 1)} α ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} α (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i)))))) =>
                Exists.{(u_4 + 1)} (Set.{u_4} ι)
                  (fun I : Set.{u_4} ι =>
                    And (Set.Finite.{u_4} ι I)
                      (Eq.{(u_1 + 1)} (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i)
                      (fun _x' : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))) (Set.univ.{u_1} (Set.Elem.{u_1} α S)))))
              (h_cover S hS)
              (fun I : Set.{u_4} ι =>
                fun h :
                  And (Set.Finite.{u_4} ι I)
                    (sourceSubsetsOrder S
                      (Set.iUnion.{u_1, (u_4 + 1)} α ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} α (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))))) =>
                  And.casesOn.{0} (Set.Finite.{u_4} ι I)
                    (sourceSubsetsOrder S
                      (Set.iUnion.{u_1, (u_4 + 1)} α ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} α (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i)))))
                    (fun _x :
                      And (Set.Finite.{u_4} ι I)
                      (sourceSubsetsOrder S
                      (Set.iUnion.{u_1, (u_4 + 1)} α ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} α (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))))) =>
                      Exists.{(u_4 + 1)} (Set.{u_4} ι)
                      (fun I' : Set.{u_4} ι =>
                      And (Set.Finite.{u_4} ι I')
                      (Eq.{(u_1 + 1)} (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I' i)
                      (fun _x' : indexSubsetsMembership I' i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))) (Set.univ.{u_1} (Set.Elem.{u_1} α S))))) h
                    (fun hfinite : Set.Finite.{u_4} ι I =>
                      fun hcover :
                      sourceSubsetsOrder S
                      (Set.iUnion.{u_1, (u_4 + 1)} α ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} α (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i)))) =>
                      Exists.intro.{(u_4 + 1)} (Set.{u_4} ι)
                      (fun I' : Set.{u_4} ι =>
                      And (Set.Finite.{u_4} ι I')
                      (Eq.{(u_1 + 1)} (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I' i)
                      (fun _x : indexSubsetsMembership I' i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))) (Set.univ.{u_1} (Set.Elem.{u_1} α S)))) I
                      (And.intro (Set.Finite.{u_4} ι I)
                      (Eq.{(u_1 + 1)} (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))) (Set.univ.{u_1} (Set.Elem.{u_1} α S))) hfinite
                      (Iff.mpr
                      (Eq.{(u_1 + 1)} (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))) (Set.univ.{u_1} (Set.Elem.{u_1} α S)))
                      (∀ x : Set.Elem.{u_1} α S,
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))) x)
                      (Set.eq_univ_iff_forall.{u_1} (Set.Elem.{u_1} α S)
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))))
                      (fun x : Set.Elem.{u_1} α S =>
                      Exists.casesOn.{(u_4 + 1)} ι
                      (fun i : ι =>
                      Exists.{0} (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      sourceSubsetsMembership (Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)))
                      (fun _x :
                      Exists.{(u_4 + 1)} ι
                      (fun i : ι =>
                      Exists.{0} (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      sourceSubsetsMembership (Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x')
                      x))) =>
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i)
                      (fun _x' : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)))) x)
                      (Iff.mp
                      (sourceSubsetsMembership
                      (Set.iUnion.{u_1, (u_4 + 1)} α ι
                      (fun i : ι =>
                      Set.iUnion.{u_1, 0} α (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))
                      (Exists.{(u_4 + 1)} ι
                      (fun i : ι =>
                      Exists.{0} (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      sourceSubsetsMembership (Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))))
                      (Set.mem_iUnion₂.{u_1, (u_4 + 1), 0} α ι (indexSubsetsMembership I)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      (fun i : ι =>
                      fun _x : indexSubsetsMembership I i =>
                      Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i)))
                      (hcover
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      (Subtype.property.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x')
                      x)))
                      (fun i : ι =>
                      fun h' :
                      Exists.{0} (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      sourceSubsetsMembership (Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)) =>
                      Exists.casesOn.{0} (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      sourceSubsetsMembership (Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))
                      (fun _x :
                      Exists.{0} (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      sourceSubsetsMembership (Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)) =>
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i' : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i')
                      (fun _x' : indexSubsetsMembership I i' =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S)
                      (Set.Elem.{u_5} (δ i') (Set.preimage.{u_5, u_1} (δ i') α (φ i') S))
                      ((restrictedMap S) i')))) x) h'
                      (fun hi : indexSubsetsMembership I i =>
                      fun h'' :
                      sourceSubsetsMembership (Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                      Exists.casesOn.{(u_5 + 1)} (δ i)
                      (fun y : δ i =>
                      Eq.{(u_1 + 1)} α (φ i y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x))
                      (fun _x :
                      sourceSubsetsMembership (Set.range.{u_1, (u_5 + 1)} α (δ i) (φ i))
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i' : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i')
                      (fun _x' : indexSubsetsMembership I i' =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S)
                      (Set.Elem.{u_5} (δ i') (Set.preimage.{u_5, u_1} (δ i') α (φ i') S))
                      ((restrictedMap S) i')))) x) h''
                      (fun y : δ i =>
                      fun hy :
                      Eq.{(u_1 + 1)} α (φ i y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x) =>
                      Iff.mpr
                      (Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.iUnion.{u_1, (u_4 + 1)} (Set.Elem.{u_1} α S) ι
                      (fun i' : ι =>
                      Set.iUnion.{u_1, 0} (Set.Elem.{u_1} α S) (indexSubsetsMembership I i')
                      (fun _x : indexSubsetsMembership I i' =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S)
                      (Set.Elem.{u_5} (δ i') (Set.preimage.{u_5, u_1} (δ i') α (φ i') S))
                      ((restrictedMap S) i')))) x)
                      (Exists.{(u_4 + 1)} ι
                      (fun i' : ι =>
                      Exists.{0} (indexSubsetsMembership I i')
                      (fun _x : indexSubsetsMembership I i' =>
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S)
                      (Set.Elem.{u_5} (δ i') (Set.preimage.{u_5, u_1} (δ i') α (φ i') S))
                      ((restrictedMap S) i')) x)))
                      (Set.mem_iUnion₂.{u_1, (u_4 + 1), 0} (Set.Elem.{u_1} α S) ι
                      (indexSubsetsMembership I) x
                      (fun i' : ι =>
                      fun _x : indexSubsetsMembership I i' =>
                      Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S)
                      (Set.Elem.{u_5} (δ i') (Set.preimage.{u_5, u_1} (δ i') α (φ i') S))
                      ((restrictedMap S) i')))
                      (Exists.intro.{(u_4 + 1)} ι
                      (fun i' : ι =>
                      Exists.{0} (indexSubsetsMembership I i')
                      (fun _x : indexSubsetsMembership I i' =>
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S)
                      (Set.Elem.{u_5} (δ i') (Set.preimage.{u_5, u_1} (δ i') α (φ i') S))
                      ((restrictedMap S) i')) x)) i
                      (Exists.intro.{0} (indexSubsetsMembership I i)
                      (fun _x : indexSubsetsMembership I i =>
                      Membership.mem.{u_1, u_1} (Set.Elem.{u_1} α S)
                      (Set.{u_1} (Set.Elem.{u_1} α S))
                      (Set.instMembership.{u_1} (Set.Elem.{u_1} α S))
                      (Set.range.{u_1, (u_5 + 1)} (Set.Elem.{u_1} α S) (coordinatePreimage S i)
                      ((restrictedMap S) i)) x) hi
                      (Exists.intro.{(u_5 + 1)} (coordinatePreimage S i)
                      (fun y' : coordinatePreimage S i =>
                      Eq.{(u_1 + 1)} (Set.Elem.{u_1} α S) ((restrictedMap S) i y') x)
                      (Subtype.mk.{(u_5 + 1)} (δ i)
                      (fun x' : δ i =>
                      Membership.mem.{u_5, u_5} (δ i) (Set.{u_5} (δ i))
                      (Set.instMembership.{u_5} (δ i)) (Set.preimage.{u_5, u_1} (δ i) α (φ i) S) x')
                      y
                      (have this : sourceSubsetsMembership S (φ i y) :=
                      Eq.rec.{0, (u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      (fun x' : α =>
                      fun _x :
                      Eq.{(u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x'' : α => sourceSubsetsMembership S x'') x)
                      x' =>
                      sourceSubsetsMembership S x')
                      (Subtype.property.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x')
                      x) (φ i y)
                      (Eq.symm.{(u_1 + 1)} α (φ i y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      hy);
                      this))
                      (Subtype.ext.{(u_1 + 1)} α (sourceSubsetsMembership S)
                      ((restrictedMap S) i
                      (Subtype.mk.{(u_5 + 1)} (δ i)
                      (fun x' : δ i =>
                      Membership.mem.{u_5, u_5} (δ i) (Set.{u_5} (δ i))
                      (Set.instMembership.{u_5} (δ i)) (Set.preimage.{u_5, u_1} (δ i) α (φ i) S) x')
                      y
                      (have this : sourceSubsetsMembership S (φ i y) :=
                      Eq.rec.{0, (u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      (fun x' : α =>
                      fun _x :
                      Eq.{(u_1 + 1)} α
                      (Subtype.val.{(u_1 + 1)} α (fun x'' : α => sourceSubsetsMembership S x'') x)
                      x' =>
                      sourceSubsetsMembership S x')
                      (Subtype.property.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x')
                      x) (φ i y)
                      (Eq.symm.{(u_1 + 1)} α (φ i y)
                      (Subtype.val.{(u_1 + 1)} α (fun x' : α => sourceSubsetsMembership S x') x)
                      hy);
                      this))) x hy))))))))))));
          have coordinatePullbackBound :
            ∀ i : ι,
              sourceFamilyUniformitiesOrder (fiberFamilyFunctionsPullbackUniformity i)
                (sourceSubsetUniformFunctionsPullback S
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S)
                    (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                    (coordinatePreimageUniformity S i))) :=
            fun i : ι =>
              LE.le.trans_eq.{(max u_1 u_2)} sourceFamilyUniformities
                (fiberFamilyFunctionsPullbackUniformity i)
                (pullbackFromFiberFamilyToSourceFamily i (precompose i)
                  (coordinatePreimageUniformFunctionsPullback S i
                    (coordinatePreimageUniformity S i)))
                (sourceSubsetUniformFunctionsPullback S
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S)
                    (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                    (coordinatePreimageUniformity S i)))
                (Preorder.toLE.{(max u_1 u_2)} sourceFamilyUniformities
                  (PartialOrder.toPreorder.{(max u_1 u_2)} sourceFamilyUniformities
                    sourceFamilyFunctionsPartialOrder))
                (UniformSpace.comap_mono.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
                  (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)) (precompose i)
                  (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i))
                  (coordinatePreimageUniformFunctionsPullback S i
                    (coordinatePreimageUniformity S i))
                  (have coordinateFamilyRestrictionBound :
                    LE.le.{(max u_2 u_5)}
                      (UniformSpace.{(max u_2 u_5)} (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)))
                      (Preorder.toLE.{(max u_2 u_5)}
                      (UniformSpace.{(max u_2 u_5)} (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)))
                      (PartialOrder.toPreorder.{(max u_2 u_5)}
                      (UniformSpace.{(max u_2 u_5)} (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)))
                      (instPartialOrderUniformSpace.{(max u_2 u_5)}
                      (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)))))
                      (UniformOnFun.uniformSpace.{u_5, u_2} (δ i) β valueUniformity (𝔗 i))
                      (coordinatePreimageUniformFunctionsPullback S i
                      (coordinatePreimageUniformity S i)) :=
                    iInf₂_le.{(max u_2 u_5), (u_5 + 1), 0}
                      (UniformSpace.{(max u_2 u_5)} (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)))
                      (Set.{u_5} (δ i))
                      (Membership.mem.{u_5, u_5} (Set.{u_5} (δ i)) (Set.{u_5} (Set.{u_5} (δ i)))
                      (Set.instMembership.{u_5} (Set.{u_5} (δ i))) (𝔗 i))
                      (instCompleteLatticeUniformSpace.{(max u_2 u_5)}
                      (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)))
                      (fun s : Set.{u_5} (δ i) =>
                      fun _x :
                      Membership.mem.{u_5, u_5} (Set.{u_5} (δ i)) (Set.{u_5} (Set.{u_5} (δ i)))
                      (Set.instMembership.{u_5} (Set.{u_5} (δ i))) (𝔗 i) s =>
                      UniformSpace.comap.{(max u_2 u_5), (max u_2 u_5)}
                      (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
                      (UniformFun.{u_5, u_2} (Set.Elem.{u_5} (δ i) s) β)
                      (Function.comp.{((max u_2 u_5) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
                      (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i)) ((δ i) → β)
                      ((Set.Elem.{u_5} (δ i) s) → β)
                      (Set.domRestrict.{u_5, u_2} (δ i) (fun _x' : δ i => β) s)
                      (UniformOnFun.underlying.{u_5, u_2} (δ i) β (𝔗 i)))
                      (UniformFun.uniformSpace.{u_5, u_2} (Set.Elem.{u_5} (δ i) s) β
                      valueUniformity)) (Set.preimage.{u_5, u_1} (δ i) α (φ i) S)
                      (h_preimage i S hS);
                  coordinateFamilyRestrictionBound))
                (Eq.trans.{((max u_1 u_2) + 1)} sourceFamilyUniformities
                  (pullbackFromFiberFamilyToSourceFamily i (precompose i)
                    (coordinatePreimageUniformFunctionsPullback S i
                      (coordinatePreimageUniformity S i)))
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
                    (UniformFun.{u_5, u_2} (coordinatePreimage S i) β)
                    (Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
                      sourceFamilyFunctions (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictTarget S) i)
                      (precompose i)) (coordinatePreimageUniformity S i))
                  (sourceSubsetUniformFunctionsPullback S
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S)
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                      (coordinatePreimageUniformity S i)))
                  (Eq.symm.{((max u_1 u_2) + 1)} sourceFamilyUniformities
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)} sourceFamilyFunctions
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β)
                      (Function.comp.{((max u_1 u_2) + 1), ((max u_2 u_5) + 1), ((max u_2 u_5) + 1)}
                      sourceFamilyFunctions (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictTarget S) i)
                      (precompose i)) (coordinatePreimageUniformity S i))
                    (pullbackFromFiberFamilyToSourceFamily i (precompose i)
                      (coordinatePreimageUniformFunctionsPullback S i
                      (coordinatePreimageUniformity S i)))
                    (UniformSpace.comap_comap.{(max u_1 u_2), (max u_2 u_5), (max u_2 u_5)}
                      sourceFamilyFunctions (UniformOnFun.{u_5, u_2} (δ i) β (𝔗 i))
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β)
                      (coordinatePreimageUniformity S i) (precompose i) ((restrictTarget S) i)))
                  (UniformSpace.comap_comap.{(max u_1 u_2), (max u_1 u_2), (max u_2 u_5)}
                    sourceFamilyFunctions (sourceSubsetUniformFunctions S)
                    (UniformFun.{u_5, u_2} (coordinatePreimage S i) β)
                    (coordinatePreimageUniformity S i) (restrictSource S)
                    ((restrictPrecompose S) i)));
          LE.le.trans_eq.{(max u_1 u_2)} sourceFamilyUniformities
            (iInf.{(max u_1 u_2), (u_4 + 1)} sourceFamilyUniformities ι
              (CompleteSemilatticeInf.toInfSet.{(max u_1 u_2)} sourceFamilyUniformities
                (CompleteLattice.toCompleteSemilatticeInf.{(max u_1 u_2)} sourceFamilyUniformities
                  sourceFamilyFunctionsCompleteLattice))
              (fun i : ι => fiberFamilyFunctionsPullbackUniformity i))
            (iInf.{(max u_1 u_2), (u_4 + 1)} sourceFamilyUniformities ι
              (CompleteSemilatticeInf.toInfSet.{(max u_1 u_2)} sourceFamilyUniformities
                (CompleteLattice.toCompleteSemilatticeInf.{(max u_1 u_2)} sourceFamilyUniformities
                  sourceFamilyFunctionsCompleteLattice))
              (fun i : ι =>
                sourceSubsetUniformFunctionsPullback S
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S)
                    (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                    (coordinatePreimageUniformity S i))))
            (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
              (sourceSubsetUniformFunctions S)
              (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
                sourceFamilyFunctions (α → β) ((Set.Elem.{u_1} α S) → β)
                (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) evaluateSourceFamily)
              (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β valueUniformity))
            (Preorder.toLE.{(max u_1 u_2)} sourceFamilyUniformities
              (PartialOrder.toPreorder.{(max u_1 u_2)} sourceFamilyUniformities
                (CompleteSemilatticeSup.toPartialOrder.{(max u_1 u_2)} sourceFamilyUniformities
                  (CompleteLattice.toCompleteSemilatticeSup.{(max u_1 u_2)} sourceFamilyUniformities
                    sourceFamilyFunctionsCompleteLattice))))
            (iInf_mono.{(max u_1 u_2), (u_4 + 1)} sourceFamilyUniformities ι
              sourceFamilyFunctionsCompleteLattice
              (fun i : ι =>
                sourceSubsetUniformFunctionsPullback S
                  (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                    (sourceSubsetUniformFunctions S)
                    (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                    (coordinatePreimageUniformity S i)))
              (fun i : ι => fiberFamilyFunctionsPullbackUniformity i) coordinatePullbackBound)
            (Eq.trans.{((max u_1 u_2) + 1)} sourceFamilyUniformities
              (sourceFamilyUniformitiesInfimum
                (fun i : ι =>
                  sourceSubsetUniformFunctionsPullback S
                    (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S)
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                      (coordinatePreimageUniformity S i))))
              (sourceSubsetUniformFunctionsPullback S
                (iInf.{(max u_1 u_2), (u_4 + 1)}
                  (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S)) ι
                  (instInfSetUniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                  (fun i : ι =>
                    UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S)
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                      (coordinatePreimageUniformity S i))))
              (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} sourceFamilyFunctions
                (sourceSubsetUniformFunctions S)
                (Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
                  sourceFamilyFunctions (α → β) ((Set.Elem.{u_1} α S) → β)
                  (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) evaluateSourceFamily)
                (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β valueUniformity))
              (Eq.symm.{((max u_1 u_2) + 1)} sourceFamilyUniformities
                (sourceSubsetUniformFunctionsPullback S
                  (iInf.{(max u_1 u_2), (u_4 + 1)}
                    (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S)) ι
                    (instInfSetUniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                    (fun i : ι =>
                      UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S)
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                      (coordinatePreimageUniformity S i))))
                (sourceFamilyUniformitiesInfimum
                  (fun i : ι =>
                    sourceSubsetUniformFunctionsPullback S
                      (UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S)
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                      (coordinatePreimageUniformity S i))))
                (UniformSpace.comap_iInf.{(u_4 + 1), (max u_1 u_2), (max u_1 u_2)} ι
                  sourceFamilyFunctions (sourceSubsetUniformFunctions S)
                  (fun i : ι =>
                    UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S)
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                      (coordinatePreimageUniformity S i)) (restrictSource S)))
              (congrArg.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
                (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                sourceFamilyUniformities
                (iInf.{(max u_1 u_2), (u_4 + 1)}
                  (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S)) ι
                  (instInfSetUniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                  (fun i : ι =>
                    UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S)
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β) ((restrictPrecompose S) i)
                      (coordinatePreimageUniformity S i)))
                (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β valueUniformity)
                (sourceSubsetUniformFunctionsPullback S)
                (Eq.symm.{((max u_1 u_2) + 1)}
                  (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                  (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β valueUniformity)
                  (iInf.{(max u_1 u_2), (u_4 + 1)}
                    (UniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S)) ι
                    (instInfSetUniformSpace.{(max u_1 u_2)} (sourceSubsetUniformFunctions S))
                    (fun i : ι =>
                      UniformSpace.comap.{(max u_1 u_2), (max u_2 u_5)}
                      (sourceSubsetUniformFunctions S)
                      (UniformFun.{u_5, u_2} (coordinatePreimage S i) β)
                      (fun x : (Set.Elem.{u_1} α S) → β =>
                      Function.comp.{(u_5 + 1), (u_1 + 1), (u_2 + 1)} (coordinatePreimage S i)
                      (Set.Elem.{u_1} α S) β x ((restrictedMap S) i))
                      (coordinatePreimageUniformity S i)))
                  (UniformFun.uniformSpace_eq_iInf_precomp_of_cover.{u_1, u_2, u_4, u_5}
                    (Set.Elem.{u_1} α S) β ι valueUniformity (fun i : ι => coordinatePreimage S i)
                    (restrictedMap S) restrictedCover))))))
end_theorem

end UniformOnFun
