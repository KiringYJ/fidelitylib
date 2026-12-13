/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.Completeness
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Products and function codomains for convergence on a family

Both equivalences use the same family on the domain.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_def computable
/-- The natural bijection between `α → β × γ` and `(α → β) × (α → γ)`, upgraded to a uniform
isomorphism between `α →ᵤ[𝔖] β × γ` and `(α →ᵤ[𝔖] β) × (α →ᵤ[𝔖] γ)`. -/
@[expose] protected
uniformEquivProdArrow.{u_1, u_2, u_3}
    {α : Type u_1}
    {β : Type u_2}
    {γ : Type u_3}
    [_ as leftValueUniformity : UniformSpace.{u_2} β]
    {𝔖 : Set.{u_1} (Set.{u_1} α)}
    [_ as rightValueUniformity : UniformSpace.{u_3} γ]
    -- Product-valued functions and the coordinate maps.
    let valueProduct := Prod.{u_2, u_3} β γ;
    let leftFamilyFunctions := UniformOnFun.{u_1, u_2} α β 𝔖;
    let rightFamilyFunctions := UniformOnFun.{u_1, u_3} α γ 𝔖;
    let wrapLeftFamily := UniformOnFun.ofFun.{u_1, u_2} α β 𝔖;
    let wrapRightFamily := UniformOnFun.ofFun.{u_1, u_3} α γ 𝔖;
    let functionProduct := Prod.{(max u_1 u_2), (max u_1 u_3)} (α → β) (α → γ);
    let productFamilyFunctions := UniformOnFun.{u_1, (max u_2 u_3)} α valueProduct 𝔖;
    let wrapProductFamily := UniformOnFun.ofFun.{u_1, (max u_2 u_3)} α valueProduct 𝔖;
    let splitProductValuedFunctions :=
      Equiv.arrowProdEquivProdArrow.{u_1, u_2, u_3} α (fun _x : α => β) (fun _x : α => γ);
    let familyFunctionProduct :=
      Prod.{(max u_1 u_2), (max u_1 u_3)} leftFamilyFunctions rightFamilyFunctions;
    let invertSourceFunctionsEquivalence :=
      Equiv.symm.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1)} (α → valueProduct)
        productFamilyFunctions;
    let wrapFunctionCoordinates :=
      Equiv.prodCongr.{(max u_1 u_2), (max u_1 u_3), (max u_1 u_3), (max u_1 u_2)} (α → β)
        leftFamilyFunctions (α → γ) rightFamilyFunctions wrapLeftFamily wrapRightFamily;
    let composeViaFunctionProduct :=
      Equiv.trans.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
        ((max (max u_1 u_2) u_3) + 1)} (α → valueProduct) functionProduct familyFunctionProduct;
    let composeViaSourceFunctions :=
      Equiv.trans.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
        ((max (max u_1 u_2) u_3) + 1)} productFamilyFunctions (α → valueProduct)
        familyFunctionProduct;
    let equivalenceViaFunctionProduct :=
      composeViaFunctionProduct splitProductValuedFunctions wrapFunctionCoordinates;
    let equivalence :=
      composeViaSourceFunctions (invertSourceFunctionsEquivalence wrapProductFamily)
        equivalenceViaFunctionProduct;
    let firstProjection := Prod.fst.{u_2, u_3} β γ;
    let secondProjection := Prod.snd.{u_2, u_3} β γ;
    let leftFamilyUniformity := UniformOnFun.uniformSpace.{u_1, u_2} α β leftValueUniformity 𝔖;
    let rightFamilyUniformity := UniformOnFun.uniformSpace.{u_1, u_3} α γ rightValueUniformity 𝔖;
    let evaluateProductFamily := UniformOnFun.underlying.{u_1, (max u_2 u_3)} α valueProduct 𝔖;
    let valueProductUniformity :=
      instUniformSpaceProd.{u_2, u_3} β γ leftValueUniformity rightValueUniformity;
    let composeSourceToLeftValue :=
      Function.comp.{(u_1 + 1), ((max u_2 u_3) + 1), (u_2 + 1)} α valueProduct β;
    let composeSourceToRightValue :=
      Function.comp.{(u_1 + 1), ((max u_2 u_3) + 1), (u_3 + 1)} α valueProduct γ;
    let leftCoordinatePullback :=
      UniformSpace.comap.{(max u_2 u_3), u_2} valueProduct β firstProjection;
    let rightCoordinatePullback :=
      UniformSpace.comap.{(max u_2 u_3), u_3} valueProduct γ secondProjection;
    let productFamilyUniformities := UniformSpace.{(max (max u_1 u_2) u_3)} productFamilyFunctions;
    let firstFamilyProjection :=
      Prod.fst.{(max u_1 u_2), (max u_1 u_3)} leftFamilyFunctions rightFamilyFunctions;
    let secondFamilyProjection :=
      Prod.snd.{(max u_1 u_2), (max u_1 u_3)} leftFamilyFunctions rightFamilyFunctions;
    let productFamilyFunctionsMin :=
      instMinUniformSpace.{(max (max u_1 u_2) u_3)} productFamilyFunctions;
    let valueProductUniformitiesInfimum :=
      Min.min.{(max u_2 u_3)} (UniformSpace.{(max u_2 u_3)} valueProduct)
        (instMinUniformSpace.{(max u_2 u_3)} valueProduct);
    let productFamilyUniformity :=
      UniformOnFun.uniformSpace.{u_1, (max u_2 u_3)} α valueProduct valueProductUniformity 𝔖;
    let pullbackFromLeftFamilyToProductFamily :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max u_1 u_2)} productFamilyFunctions
        leftFamilyFunctions;
    let pullbackFromRightFamilyToProductFamily :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max u_1 u_3)} productFamilyFunctions
        rightFamilyFunctions;
    let pullbackFromLeftFamilyToFamilyFunctionProduct :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max u_1 u_2)} familyFunctionProduct
        leftFamilyFunctions;
    let pullbackFromRightFamilyToFamilyFunctionProduct :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max u_1 u_3)} familyFunctionProduct
        rightFamilyFunctions;
    let composeProductFamilyFunctionsToSourceFunctions :=
      Function.comp.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
        ((max u_1 u_2) + 1)} productFamilyFunctions (α → valueProduct) (α → β);
    let postcomposeWithConstructLeftFamily :=
      Function.comp.{((max (max u_1 u_2) u_3) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)}
        productFamilyFunctions (α → β) leftFamilyFunctions (UniformOnFun.mk.{u_1, u_2} α β 𝔖);
    let postcomposeWithConstructRightFamily :=
      Function.comp.{((max (max u_1 u_2) u_3) + 1), ((max u_1 u_3) + 1), ((max u_1 u_3) + 1)}
        productFamilyFunctions (α → γ) rightFamilyFunctions (UniformOnFun.mk.{u_1, u_3} α γ 𝔖);
    let pullbackFromFamilyFunctionProductToProductFamily :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)} productFamilyFunctions
        familyFunctionProduct;
    let familyProductUniformity :=
      instUniformSpaceProd.{(max u_1 u_2), (max u_1 u_3)} leftFamilyFunctions rightFamilyFunctions
        leftFamilyUniformity rightFamilyUniformity;
    let productFamilyUniformitiesInfimum :=
      Min.min.{(max (max u_1 u_2) u_3)} productFamilyUniformities productFamilyFunctionsMin;
    let leftFamilyProjectionPullback :=
      pullbackFromLeftFamilyToFamilyFunctionProduct firstFamilyProjection;
    let rightFamilyProjectionPullback :=
      pullbackFromRightFamilyToFamilyFunctionProduct secondFamilyProjection;
    let postcomposeWithLeftFamilyProjection :=
      Function.comp.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
        ((max u_1 u_2) + 1)} productFamilyFunctions familyFunctionProduct leftFamilyFunctions
        firstFamilyProjection;
    let postcomposeWithRightFamilyProjection :=
      Function.comp.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
        ((max u_1 u_3) + 1)} productFamilyFunctions familyFunctionProduct rightFamilyFunctions
        secondFamilyProjection;
    let postcomposeWithConstructLeftFamilyPullback :=
      pullbackFromLeftFamilyToProductFamily
        (postcomposeWithConstructLeftFamily
          (composeProductFamilyFunctionsToSourceFunctions
            (fun x : α → valueProduct => composeSourceToLeftValue firstProjection x)
            evaluateProductFamily));
    let postcomposeWithConstructRightFamilyPullback :=
      pullbackFromRightFamilyToProductFamily
        (postcomposeWithConstructRightFamily
          (Function.comp.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
            ((max u_1 u_3) + 1)} productFamilyFunctions (α → valueProduct) (α → γ)
            (fun x : α → valueProduct => composeSourceToRightValue secondProjection x)
            evaluateProductFamily));
    let splitFamilyCoordinates :=
      Equiv.toFun.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1)}
        productFamilyFunctions familyFunctionProduct equivalence;
    let viaSourceFunctionsMapPullback :=
      pullbackFromFamilyFunctionProductToProductFamily splitFamilyCoordinates;
    let viaSourceFunctionsMapPullbackUniformity :=
      viaSourceFunctionsMapPullback (leftFamilyProjectionPullback leftFamilyUniformity);
    let equivalenceType :=
      UniformEquiv.{(max (max u_3 u_2) u_1), (max (max u_3 u_1) (max u_2 u_1))}
        (UniformOnFun.{u_1, (max u_3 u_2)} α valueProduct 𝔖)
        (Prod.{(max u_2 u_1), (max u_3 u_1)} leftFamilyFunctions rightFamilyFunctions)
        productFamilyUniformity familyProductUniformity; : equivalenceType :=
  Equiv.toUniformEquivOfIsUniformInducing.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)}
    productFamilyFunctions familyFunctionProduct productFamilyUniformity familyProductUniformity
    equivalence
    (Iff.mpr
      (IsUniformInducing.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)} productFamilyFunctions
        familyFunctionProduct productFamilyUniformity familyProductUniformity
        splitFamilyCoordinates)
      (Eq.{((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities
        (viaSourceFunctionsMapPullback familyProductUniformity) productFamilyUniformity)
      (isUniformInducing_iff_uniformSpace.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)}
        productFamilyFunctions familyFunctionProduct productFamilyUniformity familyProductUniformity
        splitFamilyCoordinates)
      (Eq.trans.{((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities
        (viaSourceFunctionsMapPullback
          (Min.min.{(max (max u_1 u_2) u_3)}
            (UniformSpace.{(max (max u_1 u_2) u_3)} familyFunctionProduct)
            (instMinUniformSpace.{(max (max u_1 u_2) u_3)} familyFunctionProduct)
            (leftFamilyProjectionPullback leftFamilyUniformity)
            (rightFamilyProjectionPullback rightFamilyUniformity)))
        (productFamilyUniformitiesInfimum viaSourceFunctionsMapPullbackUniformity
          (viaSourceFunctionsMapPullback (rightFamilyProjectionPullback rightFamilyUniformity)))
        productFamilyUniformity
        (UniformSpace.comap_inf.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)}
          productFamilyFunctions familyFunctionProduct
          (leftFamilyProjectionPullback leftFamilyUniformity)
          (rightFamilyProjectionPullback rightFamilyUniformity) splitFamilyCoordinates)
        (Eq.trans.{((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities
          (productFamilyUniformitiesInfimum viaSourceFunctionsMapPullbackUniformity
            (viaSourceFunctionsMapPullback (rightFamilyProjectionPullback rightFamilyUniformity)))
          (productFamilyUniformitiesInfimum
            (pullbackFromLeftFamilyToProductFamily
              (postcomposeWithLeftFamilyProjection splitFamilyCoordinates) leftFamilyUniformity)
            (pullbackFromRightFamilyToProductFamily
              (postcomposeWithRightFamilyProjection splitFamilyCoordinates) rightFamilyUniformity))
          productFamilyUniformity
          (congrArg₂.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
            ((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities productFamilyUniformities
            productFamilyUniformities
            (fun x1 : productFamilyUniformities =>
              fun x2 : productFamilyUniformities => productFamilyUniformitiesInfimum x1 x2)
            viaSourceFunctionsMapPullbackUniformity
            (pullbackFromLeftFamilyToProductFamily
              (postcomposeWithLeftFamilyProjection splitFamilyCoordinates) leftFamilyUniformity)
            (viaSourceFunctionsMapPullback (rightFamilyProjectionPullback rightFamilyUniformity))
            (pullbackFromRightFamilyToProductFamily
              (postcomposeWithRightFamilyProjection splitFamilyCoordinates) rightFamilyUniformity)
            (Eq.symm.{((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities
              (pullbackFromLeftFamilyToProductFamily
                (postcomposeWithLeftFamilyProjection splitFamilyCoordinates) leftFamilyUniformity)
              viaSourceFunctionsMapPullbackUniformity
              (UniformSpace.comap_comap.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3),
                (max u_1 u_2)} productFamilyFunctions familyFunctionProduct leftFamilyFunctions
                leftFamilyUniformity splitFamilyCoordinates firstFamilyProjection))
            (Eq.symm.{((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities
              (pullbackFromRightFamilyToProductFamily
                (postcomposeWithRightFamilyProjection splitFamilyCoordinates) rightFamilyUniformity)
              (viaSourceFunctionsMapPullback (rightFamilyProjectionPullback rightFamilyUniformity))
              (UniformSpace.comap_comap.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3),
                (max u_1 u_3)} productFamilyFunctions familyFunctionProduct rightFamilyFunctions
                rightFamilyUniformity splitFamilyCoordinates secondFamilyProjection)))
          (Eq.symm.{((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities
            (UniformOnFun.uniformSpace.{u_1, (max u_2 u_3)} α valueProduct
              (valueProductUniformitiesInfimum (leftCoordinatePullback leftValueUniformity)
                (rightCoordinatePullback rightValueUniformity)) 𝔖)
            (productFamilyUniformitiesInfimum
              (postcomposeWithConstructLeftFamilyPullback leftFamilyUniformity)
              (postcomposeWithConstructRightFamilyPullback rightFamilyUniformity))
            (Eq.trans.{((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities
              (UniformOnFun.uniformSpace.{u_1, (max u_2 u_3)} α valueProduct
                (valueProductUniformitiesInfimum (leftCoordinatePullback leftValueUniformity)
                  (rightCoordinatePullback rightValueUniformity)) 𝔖)
              (productFamilyUniformitiesInfimum
                (UniformOnFun.uniformSpace.{u_1, (max u_2 u_3)} α valueProduct
                  (leftCoordinatePullback leftValueUniformity) 𝔖)
                (UniformOnFun.uniformSpace.{u_1, (max u_2 u_3)} α valueProduct
                  (rightCoordinatePullback rightValueUniformity) 𝔖))
              (productFamilyUniformitiesInfimum
                (postcomposeWithConstructLeftFamilyPullback leftFamilyUniformity)
                (postcomposeWithConstructRightFamilyPullback rightFamilyUniformity))
              (UniformOnFun.inf_eq.{u_1, (max u_2 u_3)} α valueProduct 𝔖
                (leftCoordinatePullback leftValueUniformity)
                (rightCoordinatePullback rightValueUniformity))
              (congrArg₂.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
                ((max (max u_1 u_2) u_3) + 1)} productFamilyUniformities productFamilyUniformities
                productFamilyUniformities
                (fun x1 : productFamilyUniformities =>
                  fun x2 : productFamilyUniformities => productFamilyUniformitiesInfimum x1 x2)
                (UniformOnFun.uniformSpace.{u_1, (max u_2 u_3)} α valueProduct
                  (leftCoordinatePullback leftValueUniformity) 𝔖)
                (postcomposeWithConstructLeftFamilyPullback leftFamilyUniformity)
                (UniformOnFun.uniformSpace.{u_1, (max u_2 u_3)} α valueProduct
                  (rightCoordinatePullback rightValueUniformity) 𝔖)
                (postcomposeWithConstructRightFamilyPullback rightFamilyUniformity)
                (UniformOnFun.comap_eq.{u_1, u_2, (max u_2 u_3)} α β valueProduct
                  leftValueUniformity 𝔖 firstProjection)
                (UniformOnFun.comap_eq.{u_1, u_3, (max u_2 u_3)} α γ valueProduct
                  rightValueUniformity 𝔖 secondProjection)))))))
end_def

explicit_def computable
/-- The natural bijection between `α → Π i, δ i` and `Π i, α → δ i`, upgraded to a uniform
isomorphism between `α →ᵤ[𝔖] (Π i, δ i)` and `Π i, α →ᵤ[𝔖] δ i`. -/
@[expose] protected
uniformEquivPiComm.{u_1, u_4, u_5}
    {α : Type u_1}
    {ι : Type u_4}
    (𝔖 : Set.{u_1} (Set.{u_1} α))
    (δ : ι → Type u_5)
    [_ as uniformityOfEachFiber : ∀ i : ι, UniformSpace.{u_5} (δ i)]
    -- Pi-valued functions and their coordinate uniformities.
    let piValuedFamilyFunctions := UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i : ι, δ i) 𝔖;
    let forgetPiValuedFamily := UniformOnFun.toFun.{u_1, (max u_4 u_5)} α (∀ i : ι, δ i) 𝔖;
    let swapFunctionArguments :=
      Equiv.piComm.{(u_1 + 1), (u_4 + 1), (u_5 + 1)} α ι (fun _x : α => δ);
    let composeViaCoordinateFunctions :=
      Equiv.trans.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
        ((max (max u_1 u_4) u_5) + 1)} (α → ∀ b : ι, δ b) (∀ b : ι, α → δ b)
        (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖);
    let composeViaSourceFunctions :=
      Equiv.trans.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
        ((max (max u_1 u_4) u_5) + 1)} piValuedFamilyFunctions (α → ∀ i : ι, δ i)
        (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖);
    let equivalenceViaCoordinateFunctions :=
      composeViaCoordinateFunctions swapFunctionArguments
        (Equiv.piCongrRight.{(u_4 + 1), ((max u_1 u_5) + 1), ((max u_1 u_5) + 1)} ι
          (fun b : ι => α → δ b) (fun i : ι => UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
          (fun x : ι => UniformOnFun.ofFun.{u_1, u_5} α (δ x) 𝔖));
    let equivalence :=
      composeViaSourceFunctions forgetPiValuedFamily equivalenceViaCoordinateFunctions;
    let coordinateUniformity :=
      fun i : ι =>
        UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
          (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
          (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
            (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)
          (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖);
    let fiberConvergence :=
      fun i : ι =>
        UniformOnFun.uniformSpace.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i')
          (UniformSpace.comap.{(max u_4 u_5), u_5} (∀ i' : ι, δ i') (δ i)
            (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i)) 𝔖;
    let dependentProductInfSet := instInfSetUniformSpace.{(max u_4 u_5)} (∀ x : ι, δ x);
    let coordinateUniformities :=
      UniformSpace.{(max (max u_1 u_4) u_5)} (∀ x : ι, UniformOnFun.{u_1, u_5} α (δ x) 𝔖);
    let piValuedFamilyUniformities :=
      UniformSpace.{(max (max u_1 u_4) u_5)} piValuedFamilyFunctions;
    let coordinateFunctionsInfSet :=
      instInfSetUniformSpace.{(max (max u_1 u_4) u_5)}
        (∀ x : ι, UniformOnFun.{u_1, u_5} α (δ x) 𝔖);
    let piValuedFamilyFunctionsInfSet :=
      instInfSetUniformSpace.{(max (max u_1 u_4) u_5)} piValuedFamilyFunctions;
    let piValuedFamilyUniformity :=
      UniformOnFun.uniformSpace.{u_1, (max u_4 u_5)} α (∀ i : ι, δ i)
        (Pi.uniformSpace.{u_5, u_4} ι δ uniformityOfEachFiber) 𝔖;
    let piValuedFamilyUniformitiesEquality :=
      Eq.{((max (max u_1 u_4) u_5) + 1)} piValuedFamilyUniformities;
    let dependentProductUniformitiesInfimum :=
      iInf.{(max u_4 u_5), (u_4 + 1)} (UniformSpace.{(max u_4 u_5)} (∀ x : ι, δ x)) ι
        dependentProductInfSet;
    let pullbackFromCoordinateToPiValuedFamily :=
      UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)} piValuedFamilyFunctions
        (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖);
    let piUniformity :=
      Pi.uniformSpace.{(max u_1 u_5), u_4} ι (fun i : ι => UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
        (fun i : ι => UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖);
    let coordinateUniformitiesInfimum :=
      iInf.{(max (max u_1 u_4) u_5), (u_4 + 1)} coordinateUniformities ι coordinateFunctionsInfSet;
    let piValuedFamilyUniformitiesInfimum :=
      iInf.{(max (max u_1 u_4) u_5), (u_4 + 1)} piValuedFamilyUniformities ι
        piValuedFamilyFunctionsInfSet;
    let equivalenceViaSourceFunctions :=
      Equiv.trans.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
        ((max (max u_1 u_4) u_5) + 1)} (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
        (α → ∀ i' : ι, δ i') (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
        (UniformOnFun.toFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
        (Equiv.trans.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
          ((max (max u_1 u_4) u_5) + 1)} (α → ∀ b : ι, δ b) (∀ b : ι, α → δ b)
          (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) swapFunctionArguments
          (Equiv.piCongrRight.{(u_4 + 1), ((max u_1 u_5) + 1), ((max u_1 u_5) + 1)} ι
            (fun b : ι => α → δ b) (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
            (fun x : ι => UniformOnFun.ofFun.{u_1, u_5} α (δ x) 𝔖)));
    let swapDependentArguments :=
      Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
        piValuedFamilyFunctions (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖) equivalence;
    let viaSourceFunctionsMapPullback :=
      pullbackFromCoordinateToPiValuedFamily swapDependentArguments;
    let viaSourceFunctionsMapPullbackUniformity :=
      viaSourceFunctionsMapPullback
        (iInf.{(max (max u_1 u_4) u_5), (u_4 + 1)}
          (UniformSpace.{(max (max u_1 u_4) u_5)} (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖)) ι
          (instInfSetUniformSpace.{(max (max u_1 u_4) u_5)}
            (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖)) (fun i : ι => coordinateUniformity i));
    let equivalenceType :=
      UniformEquiv.{(max (max u_4 u_5) u_1), (max (max u_1 u_4) u_5)} piValuedFamilyFunctions
        (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖) piValuedFamilyUniformity
        piUniformity; : equivalenceType :=
  Equiv.toUniformEquivOfIsUniformInducing.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
    piValuedFamilyFunctions (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖) piValuedFamilyUniformity
    piUniformity equivalence
    (Iff.mpr
      (IsUniformInducing.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)} piValuedFamilyFunctions
        (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖) piValuedFamilyUniformity piUniformity
        swapDependentArguments)
      (piValuedFamilyUniformitiesEquality (viaSourceFunctionsMapPullback piUniformity)
        piValuedFamilyUniformity)
      (isUniformInducing_iff_uniformSpace.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
        piValuedFamilyFunctions (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
        piValuedFamilyUniformity piUniformity swapDependentArguments)
      (have expandProductUniformity :
        piValuedFamilyUniformitiesEquality (viaSourceFunctionsMapPullback piUniformity)
          (viaSourceFunctionsMapPullback
            (coordinateUniformitiesInfimum
              (fun i : ι =>
                UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
                  (∀ x : ι, UniformOnFun.{u_1, u_5} α (δ x) 𝔖) (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                  (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
                    (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)
                  (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖)))) :=
        congrArg.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
          (UniformSpace.{(max (max u_1 u_4) u_5)} (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖))
          piValuedFamilyUniformities piUniformity
          (coordinateUniformitiesInfimum
            (fun i : ι =>
              UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
                (∀ x : ι, UniformOnFun.{u_1, u_5} α (δ x) 𝔖) (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
                  (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)
                (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖)))
          viaSourceFunctionsMapPullback
          (Pi.uniformSpace_eq.{(max u_1 u_5), u_4} ι
            (fun i : ι => UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
            (fun i : ι =>
              UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖));
      have distributePullback :
        piValuedFamilyUniformitiesEquality viaSourceFunctionsMapPullbackUniformity
          (piValuedFamilyUniformitiesInfimum
            (fun i : ι =>
              UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
                (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                  (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions)
                (coordinateUniformity i))) :=
        UniformSpace.comap_iInf.{(u_4 + 1), (max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)} ι
          piValuedFamilyFunctions (∀ i : ι, UniformOnFun.{u_1, u_5} α (δ i) 𝔖) coordinateUniformity
          swapDependentArguments;
      have identifyCoordinatePullback :
        ∀ i : ι,
          Eq.{((max (max u_1 u_4) u_5) + 1)}
            (UniformSpace.{(max (max u_1 u_4) u_5)}
              (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖))
            (UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
              (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
              (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
              (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions)
              (coordinateUniformity i)) (fiberConvergence i) :=
        fun i : ι =>
          Eq.trans.{((max (max u_1 u_4) u_5) + 1)}
            (UniformSpace.{(max (max u_1 u_4) u_5)}
              (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖))
            (UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
              (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
              (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
              (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions)
              (UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
                (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
                  (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)
                (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖)))
            (UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
              (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
              (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
              (Function.comp.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
                ((max u_1 u_5) + 1)} (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
                  (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)
                (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                  (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions))
              (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖))
            (fiberConvergence i)
            (Eq.symm.{((max (max u_1 u_4) u_5) + 1)}
              (UniformSpace.{(max (max u_1 u_4) u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖))
              (UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                (Function.comp.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
                  ((max u_1 u_5) + 1)} (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
                  (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                  (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
                    (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)
                  (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                    (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                    (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions))
                (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖))
              (UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
                (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                  (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions)
                (UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
                  (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                  (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
                    (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)
                  (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖)))
              (UniformSpace.comap_comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5),
                (max u_1 u_5)} (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖)
                (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                  (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions)
                (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
                  (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)))
            (Eq.symm.{((max (max u_1 u_4) u_5) + 1)}
              (UniformSpace.{(max (max u_1 u_4) u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖))
              (UniformOnFun.uniformSpace.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x)
                (UniformSpace.comap.{(max u_4 u_5), u_5} (∀ x : ι, δ x) (δ i)
                  (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i)) 𝔖)
              (UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖)
                (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                (Function.comp.{((max (max u_1 u_4) u_5) + 1), ((max u_1 u_5) + 1),
                  ((max u_1 u_5) + 1)} (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖)
                  (α → δ i) (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                  (UniformOnFun.mk.{u_1, u_5} α (δ i) 𝔖)
                  (Function.comp.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
                    ((max u_1 u_5) + 1)} (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖)
                    (α → ∀ x : ι, δ x) (α → δ i)
                    (fun x : α → ∀ x : ι, δ x =>
                      Function.comp.{(u_1 + 1), ((max u_4 u_5) + 1), (u_5 + 1)} α (∀ x' : ι, δ x')
                      (δ i) (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) x)
                    (UniformOnFun.underlying.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖)))
                (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖))
              (UniformOnFun.comap_eq.{u_1, u_5, (max u_4 u_5)} α (δ i) (∀ x : ι, δ x)
                (uniformityOfEachFiber i) 𝔖 (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i)));
      have assembleSourceUniformity :
        piValuedFamilyUniformitiesEquality
          (piValuedFamilyUniformitiesInfimum (fun i : ι => fiberConvergence i))
          piValuedFamilyUniformity :=
        Eq.trans.{((max (max u_1 u_4) u_5) + 1)}
          (UniformSpace.{(max (max u_1 u_4) u_5)}
            (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖))
          (iInf.{(max (max u_1 u_4) u_5), (u_4 + 1)}
            (UniformSpace.{(max (max u_1 u_4) u_5)}
              (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖)) ι
            (instInfSetUniformSpace.{(max (max u_1 u_4) u_5)}
              (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖))
            (fun i : ι =>
              UniformOnFun.uniformSpace.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x)
                (UniformSpace.comap.{(max u_4 u_5), u_5} (∀ x : ι, δ x) (δ i)
                  (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i)) 𝔖))
          (UniformOnFun.uniformSpace.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x)
            (dependentProductUniformitiesInfimum
              (fun i : ι =>
                UniformSpace.comap.{(max u_4 u_5), u_5} (∀ x : ι, δ x) (δ i)
                  (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i))) 𝔖)
          piValuedFamilyUniformity
          (Eq.symm.{((max (max u_1 u_4) u_5) + 1)}
            (UniformSpace.{(max (max u_1 u_4) u_5)}
              (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖))
            (UniformOnFun.uniformSpace.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x)
              (dependentProductUniformitiesInfimum
                (fun i : ι =>
                  UniformSpace.comap.{(max u_4 u_5), u_5} (∀ x : ι, δ x) (δ i)
                    (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i))) 𝔖)
            (iInf.{(max (max u_1 u_4) u_5), (u_4 + 1)}
              (UniformSpace.{(max (max u_1 u_4) u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖)) ι
              (instInfSetUniformSpace.{(max (max u_1 u_4) u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x) 𝔖))
              (fun i : ι =>
                UniformOnFun.uniformSpace.{u_1, (max u_4 u_5)} α (∀ x : ι, δ x)
                  (UniformSpace.comap.{(max u_4 u_5), u_5} (∀ x : ι, δ x) (δ i)
                    (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i)) 𝔖))
            (UniformOnFun.iInf_eq.{u_1, (max u_4 u_5), u_4} α (∀ x : ι, δ x) ι 𝔖
              (fun i : ι =>
                UniformSpace.comap.{(max u_4 u_5), u_5} (∀ x : ι, δ x) (δ i)
                  (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i))))
          (congrArg.{((max u_4 u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
            (UniformSpace.{(max u_4 u_5)} (∀ i : ι, δ i)) piValuedFamilyUniformities
            (dependentProductUniformitiesInfimum
              (fun i : ι =>
                UniformSpace.comap.{(max u_4 u_5), u_5} (∀ x : ι, δ x) (δ i)
                  (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i)))
            (Pi.uniformSpace.{u_5, u_4} ι δ uniformityOfEachFiber)
            (fun u' : UniformSpace.{(max u_4 u_5)} (∀ i : ι, δ i) =>
              UniformOnFun.uniformSpace.{u_1, (max u_4 u_5)} α (∀ i : ι, δ i) u' 𝔖)
            (Eq.symm.{((max u_4 u_5) + 1)} (UniformSpace.{(max u_4 u_5)} (∀ i : ι, δ i))
              (Pi.uniformSpace.{u_5, u_4} ι δ uniformityOfEachFiber)
              (dependentProductUniformitiesInfimum
                (fun i : ι =>
                  UniformSpace.comap.{(max u_4 u_5), u_5} (∀ x : ι, δ x) (δ i)
                    (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i) (uniformityOfEachFiber i)))
              (Pi.uniformSpace_eq.{u_5, u_4} ι δ uniformityOfEachFiber)));
      Eq.trans.{((max (max u_1 u_4) u_5) + 1)} piValuedFamilyUniformities
        (viaSourceFunctionsMapPullback piUniformity)
        (viaSourceFunctionsMapPullback
          (coordinateUniformitiesInfimum
            (fun i : ι =>
              UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)}
                (∀ x : ι, UniformOnFun.{u_1, u_5} α (δ x) 𝔖) (UniformOnFun.{u_1, u_5} α (δ i) 𝔖)
                (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
                  (fun i' : ι => UniformOnFun.{u_1, u_5} α (δ i') 𝔖) i)
                (UniformOnFun.uniformSpace.{u_1, u_5} α (δ i) (uniformityOfEachFiber i) 𝔖))))
        piValuedFamilyUniformity expandProductUniformity
        (Eq.trans.{((max (max u_1 u_4) u_5) + 1)} piValuedFamilyUniformities
          viaSourceFunctionsMapPullbackUniformity
          (piValuedFamilyUniformitiesInfimum
            (fun i : ι =>
              UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
                (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
                (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                  (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions)
                (coordinateUniformity i))) piValuedFamilyUniformity distributePullback
          (Eq.trans.{((max (max u_1 u_4) u_5) + 1)} piValuedFamilyUniformities
            (piValuedFamilyUniformitiesInfimum
              (fun i : ι =>
                UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
                  (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
                  (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                    (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                    (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions)
                  (coordinateUniformity i)))
            (piValuedFamilyUniformitiesInfimum (fun i : ι => fiberConvergence i))
            piValuedFamilyUniformity
            (iInf_congr.{(max (max u_1 u_4) u_5), (u_4 + 1)} piValuedFamilyUniformities ι
              piValuedFamilyFunctionsInfSet
              (fun i : ι =>
                UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
                  (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                  (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖)
                  (Equiv.toFun.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                    (UniformOnFun.{u_1, (max u_4 u_5)} α (∀ i' : ι, δ i') 𝔖)
                    (∀ i' : ι, UniformOnFun.{u_1, u_5} α (δ i') 𝔖) equivalenceViaSourceFunctions)
                  (coordinateUniformity i)) fiberConvergence identifyCoordinatePullback)
            assembleSourceUniformity))))
end_def

end UniformOnFun
