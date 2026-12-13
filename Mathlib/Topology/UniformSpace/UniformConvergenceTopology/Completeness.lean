/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.OnComposition
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Continuity and completeness for convergence on a family

Restriction and evaluation on the covered union determine the continuity and
completeness results.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_theorem
/-- If `𝔖` covers `α`, then the topology of `𝔖`-convergence is T₂. -/
t2Space_of_covering.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    [_ as ambient : UniformSpace.{u_2} β]
    let domainSubsets := Set.{u_1} α;
    let domainSetFamilies := Set.{u_1} domainSubsets;
    {𝔖 : domainSetFamilies}
    let ambientTopology := UniformSpace.toTopologicalSpace.{u_2} β ambient;
    [_ as inst' : T2Space.{u_2} β ambientTopology]
    let cover := Set.sUnion.{u_1} α 𝔖;
    let eq := Eq.{(u_1 + 1)} domainSubsets;
    (h : eq cover (Set.univ.{u_1} α))
    let eq' := Eq.{(u_2 + 1)} β;
    let domainPointExists := Exists.{(u_1 + 1)} α;
    let domainPointMembershipInstance := Set.instMembership.{u_1} α;
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let domainSubsetExists := Exists.{(u_1 + 1)} domainSubsets;
    let toEquiv := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let domainSubsetMembershipInstance := Set.instMembership.{u_1} domainSubsets;
    let convergence := UniformOnFun.uniformSpace.{u_1, u_2} α β ambient 𝔖;
    let topology := UniformOnFun.topologicalSpace.{u_1, u_2} α β ambient 𝔖;
    let wrappedFunctionSubsets := Set.{(max u_1 u_2)} wrapped;
    let eval := Function.eval.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β);
    let wrappedFunctionMembershipInstance := Set.instMembership.{(max u_1 u_2)} wrapped;
    let domainPointMembership := Membership.mem.{u_1, u_1} α domainSubsets
      domainPointMembershipInstance;
    let wrappedFunctionSubsetExists := Exists.{((max u_1 u_2) + 1)} wrappedFunctionSubsets;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let domainSubsetMembership := Membership.mem.{u_1, u_1} domainSubsets domainSetFamilies
      domainSubsetMembershipInstance;
    let isOpen := IsOpen.{(max u_1 u_2)} wrapped topology;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let comp :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (u_2 + 1)} wrapped
        (∀ _x : α, β) β;
    let wrappedUniformTopology := UniformSpace.toTopologicalSpace.{(max u_1 u_2)} wrapped
      convergence;
    let wrappedPointwiseCoercion :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)} wrapped α (fun _x : α => β)
        (instFunLikeUniformOnFun.{u_1, u_2} α β 𝔖);
    let wrappedFunctionMembership := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} wrapped
      wrappedFunctionSubsets wrappedFunctionMembershipInstance;
    let wrappedSubsetCompleteBooleanAlgebra :=
      CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{(max u_1 u_2)} wrappedFunctionSubsets
        (Set.instCompleteAtomicBooleanAlgebra.{(max u_1 u_2)} wrapped);
    let wrappedSubsetCompleteLattice := CompleteBooleanAlgebra.toCompleteLattice.{(max u_1 u_2)}
      wrappedFunctionSubsets wrappedSubsetCompleteBooleanAlgebra;
    let wrappedSubsetCompleteDistribLattice := CompleteBooleanAlgebra.toCompleteDistribLattice.{(max
      u_1 u_2)} wrappedFunctionSubsets wrappedSubsetCompleteBooleanAlgebra;
    let funLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
        (u_1 + 1) (u_2 + 1))} equiv wrapped (α → β) equivLike;
    let wrappedSubsetFrame := CompleteDistribLattice.toFrame.{(max u_1 u_2)} wrappedFunctionSubsets
      wrappedSubsetCompleteDistribLattice;
    let wrappedSubsetConditionalCompleteLattice :=
      CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)} wrappedFunctionSubsets
        wrappedSubsetCompleteLattice;
    let wrappedSubsetHeytingAlgebra := Order.Frame.toHeytingAlgebra.{(max u_1 u_2)}
      wrappedFunctionSubsets wrappedSubsetFrame;
    let wrappedSubsetConditionalPartialOrder :=
      ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{(max u_1 u_2)}
        wrappedFunctionSubsets wrappedSubsetConditionalCompleteLattice;
    let wrappedSubsetOrderBot := HeytingAlgebra.toOrderBot.{(max u_1 u_2)} wrappedFunctionSubsets
      wrappedSubsetHeytingAlgebra;
    let unwrapFunction := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
      (u_1 + 1)
        (u_2 + 1))} equiv wrapped (fun _x : wrapped => α → β) funLike toEquiv;
    let wrappedSubsetConditionalSupOrder :=
      ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup.{(max u_1 u_2)}
        wrappedFunctionSubsets wrappedSubsetConditionalPartialOrder;
    let wrappedSubsetPartialOrder := ConditionallyCompletePartialOrderSup.toPartialOrder.{(max u_1
      u_2)} wrappedFunctionSubsets wrappedSubsetConditionalSupOrder;
    let wrappedSubsetDisjointness := Disjoint.{(max u_1 u_2)} wrappedFunctionSubsets
      wrappedSubsetPartialOrder wrappedSubsetOrderBot; :
    T2Space.{(max u_2 u_1)} wrapped topology :=
  T2Space.mk.{(max u_1 u_2)} wrapped topology
    (fun f : wrapped =>
      fun g : wrapped =>
        fun hfg : Ne.{((max u_1 u_2) + 1)} wrapped f g =>
          Exists.casesOn.{(u_1 + 1)} α (fun x : α => Not (eq' (wrappedPointwiseCoercion f x)
            (wrappedPointwiseCoercion g x)))
            (fun _x : domainPointExists (fun x : α => Not (eq' (wrappedPointwiseCoercion f x)
              (wrappedPointwiseCoercion g x))) =>
              wrappedFunctionSubsetExists
                (fun u : wrappedFunctionSubsets =>
                  wrappedFunctionSubsetExists
                    (fun v : wrappedFunctionSubsets =>
                      And (isOpen u)
                        (And (isOpen v) (And (wrappedFunctionMembership u f) (And
                          (wrappedFunctionMembership v g) (wrappedSubsetDisjointness u v)))))))
            (Iff.mp (Not (∀ x : α, eq' (wrappedPointwiseCoercion f x) (wrappedPointwiseCoercion g
              x)))
              (domainPointExists (fun x : α => Not (eq' (wrappedPointwiseCoercion f x)
                (wrappedPointwiseCoercion g x))))
              (Classical.not_forall.{(u_1 + 1)} α (fun x : α => eq' (wrappedPointwiseCoercion f x)
                (wrappedPointwiseCoercion g x)))
              (mt (∀ x : α, eq' (wrappedPointwiseCoercion f x) (wrappedPointwiseCoercion g x))
                (Eq.{(max (u_1 + 1) (u_2 + 1))} wrapped f g)
                (DFunLike.ext.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)} wrapped α
                  (fun _x : α => β) (instFunLikeUniformOnFun.{u_1, u_2} α β 𝔖) f g) hfg))
            (fun x : α =>
              fun hx : Not (eq' (wrappedPointwiseCoercion f x) (wrappedPointwiseCoercion g x)) =>
                Exists.casesOn.{(u_1 + 1)} domainSubsets (fun s : domainSubsets => And
                  (domainSubsetMembership 𝔖 s) (domainPointMembership s x))
                  (fun _x : domainSubsetExists (fun s : domainSubsets => And (domainSubsetMembership
                    𝔖 s) (domainPointMembership s x)) =>
                    wrappedFunctionSubsetExists
                      (fun u : wrappedFunctionSubsets =>
                        wrappedFunctionSubsetExists
                          (fun v : wrappedFunctionSubsets =>
                            And (isOpen u)
                            (And (isOpen v) (And (wrappedFunctionMembership u f) (And
                              (wrappedFunctionMembership v g) (wrappedSubsetDisjointness u v)))))))
                  (Iff.mp (domainPointMembership cover x) (domainSubsetExists (fun t : domainSubsets
                    => And (domainSubsetMembership 𝔖 t) (domainPointMembership t x)))
                    (Set.mem_sUnion.{u_1} α x 𝔖)
                    (Eq.rec.{0, (u_1 + 1)} domainSubsets (Set.univ.{u_1} α)
                      (fun x' : domainSubsets => fun _x : eq (Set.univ.{u_1} α) x' =>
                        domainPointMembership x' x) True.intro
                      cover (Eq.symm.{(u_1 + 1)} domainSubsets cover (Set.univ.{u_1} α) h)))
                  (fun s : domainSubsets =>
                    fun h' : And (domainSubsetMembership 𝔖 s) (domainPointMembership s x) =>
                      And.casesOn.{0} (domainSubsetMembership 𝔖 s) (domainPointMembership s x)
                        (fun _x : And (domainSubsetMembership 𝔖 s) (domainPointMembership s x) =>
                          wrappedFunctionSubsetExists
                            (fun u : wrappedFunctionSubsets =>
                              wrappedFunctionSubsetExists
                                (fun v : wrappedFunctionSubsets =>
                                  And (isOpen u)
                          (And (isOpen v) (And (wrappedFunctionMembership u f) (And
                            (wrappedFunctionMembership v g) (wrappedSubsetDisjointness u v)))))))
                        h'
                        (fun hs : domainSubsetMembership 𝔖 s =>
                          fun hxs : domainPointMembership s x =>
                            separated_by_continuous.{(max u_1 u_2), u_2} wrapped β
                              wrappedUniformTopology
                              ambientTopology inst' (comp (eval x) unwrapFunction)
                              (UniformContinuous.continuous.{(max u_1 u_2), u_2} wrapped β
                                convergence ambient (comp (eval x) unwrapFunction)
                          (UniformOnFun.uniformContinuous_eval_of_mem.{u_1, u_2} α β s ambient 𝔖
                                  x hxs hs)) f g hx))))
end_theorem

explicit_theorem
/-- The restriction map from `α →ᵤ[𝔖] β` to `⋃₀ 𝔖 → β` is uniformly continuous. -/
uniformContinuous_restrict_toFun.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    [_ as ambient : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    {𝔖 : sets'}
    let cover := Set.sUnion.{u_1} α 𝔖;
    let setMembership := Set.instMembership.{u_1} α;
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let toEquiv := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let setMembership' := Set.instMembership.{u_1} sets;
    let subtype := Set.Elem.{u_1} α cover;
    let convergence := UniformOnFun.uniformSpace.{u_1, u_2} α β ambient 𝔖;
    let restrict := Set.domRestrict.{u_1, u_2} α (fun _x : α => β) cover;
    let mem := Membership.mem.{u_1, u_1} α sets setMembership;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let mem' := Membership.mem.{u_1, u_1} sets sets' setMembership';
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let wrappedToValueUniformContinuity := UniformContinuous.{(max u_1 u_2), u_2} wrapped β
      convergence ambient;
    let val := Subtype.val.{(u_1 + 1)} α (fun x' : α => mem cover x');
    let piUniformity :=
      Pi.uniformSpace.{u_2, u_1} subtype (fun _x : subtype => β) (fun _x : subtype => ambient);
    let funLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
        (u_1 + 1) (u_2 + 1))} equiv wrapped (α → β) equivLike;
    let coverArrowUniformContinuity :=
      UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} wrapped (subtype → β) convergence
        piUniformity;
    let coverPiUniformContinuity :=
      UniformContinuous.{(max u_1 u_2), (max u_2 u_1)} wrapped (∀ _x : subtype, β) convergence
        piUniformity;
    let unwrapFunction := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
      (u_1 + 1)
        (u_2 + 1))} equiv wrapped (fun _x : wrapped => α → β) funLike toEquiv;
    let restrictWrappedFunctionToCover := Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
      (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        wrapped (α → β) (subtype → β) restrict unwrapFunction; :
    coverArrowUniformContinuity restrictWrappedFunctionToCover :=
  Iff.mpr (coverPiUniformContinuity restrictWrappedFunctionToCover)
    (∀ i : subtype, wrappedToValueUniformContinuity (fun x : wrapped =>
      restrictWrappedFunctionToCover x i))
    (uniformContinuous_pi.{u_2, u_1, (max u_1 u_2)} subtype (fun _x : subtype => β)
      (fun _x : subtype => ambient) wrapped convergence restrictWrappedFunctionToCover)
    (fun x : subtype =>
      Exists.elim.{(u_1 + 1)} sets (fun t : sets => And (mem' 𝔖 t) (mem t (val x)))
        (wrappedToValueUniformContinuity (fun x' : wrapped => restrictWrappedFunctionToCover x' x))
        (Iff.mp (mem cover (val x))
          (Exists.{(u_1 + 1)} sets (fun t : sets => And (mem' 𝔖 t) (mem t (val x))))
          (Set.mem_sUnion.{u_1} α (val x) 𝔖)
          (Subtype.property.{(u_1 + 1)} α (fun x' : α => mem cover x') x))
        (fun _s : sets =>
          fun h : And (mem' 𝔖 _s) (mem _s (val x)) =>
            UniformOnFun.uniformContinuous_eval_of_mem.{u_1, u_2} α β _s ambient 𝔖 (val x)
              (And.right (mem' 𝔖 _s) (mem _s (val x)) h) (And.left (mem' 𝔖 _s) (mem _s (val x)) h)))
end_theorem

explicit_theorem
/-- The map sending a function `f : α →ᵤ[𝔖] β` to the family of restrictions of `f` to each `s ∈ 𝔖`
(each coordinate equipped with its respective uniform structure `s →ᵤ β`) induces the uniformity on
`α →ᵤ[𝔖] β`. -/
isUniformInducing_pi_restrict.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    [_ as ambient : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    {𝔖 : sets'}
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let subtype := Set.Elem.{u_1} sets 𝔖;
    let toEquiv := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let setMembership := Set.instMembership.{u_1} sets;
    let convergence := UniformOnFun.uniformSpace.{u_1, u_2} α β ambient 𝔖;
    let spaces := UniformSpace.{(max u_1 u_2)} wrapped;
    let eq := Eq.{(max (u_1 + 1) (u_2 + 1))} spaces;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let memberSetPredicate := fun x : sets => mem 𝔖 x;
    let subtype' := Subtype.{(u_1 + 1)} sets memberSetPredicate;
    let memberSetConstructor := Subtype.mk.{(u_1 + 1)} sets memberSetPredicate;
    let memberSetValue := Subtype.val.{(u_1 + 1)} sets memberSetPredicate;
    let infOver :=
      iInf.{(max u_1 u_2), (u_1 + 1)} spaces subtype
        (instInfSetUniformSpace.{(max u_1 u_2)} wrapped);
    let wrappedUniformCompleteSemilatticeInf :=
      CompleteLattice.toCompleteSemilatticeInf.{(max u_1 u_2)} spaces
        (instCompleteLatticeUniformSpace.{(max u_1 u_2)} wrapped);
    let equalsConvergence := fun _a : spaces => eq _a convergence;
    let restrictionProduct := ∀ s : subtype, UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue
      s)) β;
    let indexedRestrictionProduct := ∀ i : subtype, UniformFun.{u_1, u_2} (Set.Elem.{u_1} α
      (memberSetValue i)) β;
    let alternateIndexedRestrictionProduct := ∀ x : subtype, UniformFun.{u_1, u_2} (Set.Elem.{u_1} α
      (memberSetValue x)) β;
    let restrictionFiber := fun s : subtype => UniformFun.{u_1, u_2} (Set.Elem.{u_1} α
      (memberSetValue s)) β;
    let restrictionFiberUniformity :=
      fun i : subtype => UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue i)) β
        ambient;
    let indexedRestrictionProductUniformSpaces := UniformSpace.{(max u_1 u_2)}
      indexedRestrictionProduct;
    let restrictionProductUniformSpaces := UniformSpace.{(max u_1 u_2)} restrictionProduct;
    let alternateRestrictionProductUniformSpaces := UniformSpace.{(max u_1 u_2)}
      alternateIndexedRestrictionProduct;
    let alternateIndexedProductInfSet := instInfSetUniformSpace.{(max u_1 u_2)}
      alternateIndexedRestrictionProduct;
    let alternateIndexedProductComap := UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)}
      alternateIndexedRestrictionProduct;
    let wrappedUniformInfSetFromSemilattice := CompleteSemilatticeInf.toInfSet.{(max u_1 u_2)}
      spaces wrappedUniformCompleteSemilatticeInf;
    let restrictionProductComap := UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} wrapped
      restrictionProduct;
    let restrictionCoordinateEval := Function.eval.{(u_1 + 1), ((max u_1 u_2) + 1)} subtype
      restrictionFiber;
    let funLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
        (u_1 + 1) (u_2 + 1))} equiv wrapped (α → β) equivLike;
    let restrictionProductComposition :=
      Function.comp.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1), ((max u_1 u_2) + 1)} wrapped
        restrictionProduct;
    let wrappedUniformInfimumOverExplicitSubtype := iInf.{(max u_1 u_2), (max 1 (u_1 + 1))} spaces
      subtype' wrappedUniformInfSetFromSemilattice;
    let piUniformity := Pi.uniformSpace.{(max u_1 u_2), u_1} subtype restrictionFiber
      restrictionFiberUniformity;
    let piUniformity' := Pi.uniformSpace.{(max u_2 u_1), u_1} subtype restrictionFiber
      restrictionFiberUniformity;
    let restrictionProductInfimumOverMembers :=
      iInf.{(max u_1 u_2), (u_1 + 1)} restrictionProductUniformSpaces subtype
        (instInfSetUniformSpace.{(max u_1 u_2)} restrictionProduct);
    let toFun' := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))} equiv wrapped (fun _x : wrapped => α → β) funLike toEquiv;
    let coordinateEvalComapUniformity :=
      fun i : subtype =>
        alternateIndexedProductComap (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue i)) β)
          (restrictionCoordinateEval i)
          (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue i)) β ambient);
    let coordinateEvalUniformityInfimum := iInf.{(max u_1 u_2), (u_1 + 1)}
      alternateRestrictionProductUniformSpaces subtype alternateIndexedProductInfSet
        coordinateEvalComapUniformity;
    let restrictionMap :=
      fun f : wrapped =>
        fun s : subtype =>
            DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
              (u_1 + 1))}
            (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
              ((Set.Elem.{u_1} α (memberSetValue s)) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α
                (memberSetValue s)) β))
            ((Set.Elem.{u_1} α (memberSetValue s)) → β)
            (fun _x : (Set.Elem.{u_1} α (memberSetValue s)) → β =>
              UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue s)) β)
            (
              EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max
                (u_2 + 1) (u_1 + 1))}
              (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                ((Set.Elem.{u_1} α (memberSetValue s)) → β)
                (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue s)) β))
              ((Set.Elem.{u_1} α (memberSetValue s)) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α
                (memberSetValue s)) β)
              (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
                ((Set.Elem.{u_1} α (memberSetValue s)) → β)
                (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue s)) β)))
            (UniformFun.ofFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue s)) β)
            (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) (memberSetValue s) (toFun' f));
    let restrictionMapComap := restrictionProductComap restrictionMap;
    let restrictionMapUniformInducing := IsUniformInducing.{(max u_1 u_2), (max u_1 u_2)} wrapped
      restrictionProduct convergence piUniformity restrictionMap;
    let coordinateUniformityViaProductComap :=
      fun i : subtype =>
        restrictionMapComap
          (alternateIndexedProductComap (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue i))
            β) (restrictionCoordinateEval i)
            (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue i)) β ambient));
    let coordinateUniformityViaComposedRestriction :=
      fun i : subtype =>
        UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} wrapped
          (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue i)) β)
          (restrictionProductComposition (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue
            i)) β) (restrictionCoordinateEval i) restrictionMap)
          (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue i)) β ambient);
    let nestedComapUniformityInfimum := infOver coordinateUniformityViaProductComap;
    let composedRestrictionUniformityInfimum := infOver coordinateUniformityViaComposedRestriction;
    let comappedCoordinateUniformityInfimum := restrictionMapComap coordinateEvalUniformityInfimum;
    let comappedInfimumEqConvergence := eq comappedCoordinateUniformityInfimum convergence;
    let restrictionUniformityInfimumOverMembershipProofs :=
      fun i : sets =>
        iInf.{(max u_1 u_2), 0} spaces (mem 𝔖 i) wrappedUniformInfSetFromSemilattice
          (fun h : mem 𝔖 i =>
            UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} wrapped
              (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue (memberSetConstructor i h)))
                β)
              (restrictionProductComposition (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α
                (memberSetValue (memberSetConstructor i h))) β)
                (restrictionCoordinateEval (memberSetConstructor i h)) restrictionMap)
              (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue
                (memberSetConstructor i h))) β ambient));
    let restrictionUniformityInfimumOverSets := iInf.{(max u_1 u_2), (u_1 + 1)} spaces sets
      wrappedUniformInfSetFromSemilattice restrictionUniformityInfimumOverMembershipProofs; :
    restrictionMapUniformInducing :=
  Iff.mpr restrictionMapUniformInducing (Eq.{((max u_1 u_2) + 1)} spaces (restrictionMapComap
    piUniformity) convergence)
    (isUniformInducing_iff_uniformSpace.{(max u_1 u_2), (max u_1 u_2)} wrapped restrictionProduct
      convergence
      piUniformity restrictionMap)
    (Eq.mpr.{0} (eq (restrictionMapComap piUniformity') convergence) comappedInfimumEqConvergence
      (congrArg.{((max u_1 u_2) + 1), 1} indexedRestrictionProductUniformSpaces Prop piUniformity
        coordinateEvalUniformityInfimum
        (fun _a : indexedRestrictionProductUniformSpaces => eq (restrictionMapComap _a) convergence)
        (Pi.uniformSpace_eq.{(max u_1 u_2), u_1} subtype restrictionFiber
          restrictionFiberUniformity))
      (Eq.mpr.{0} comappedInfimumEqConvergence (eq nestedComapUniformityInfimum convergence)
        (congrArg.{((max u_1 u_2) + 1), 1} spaces Prop (restrictionMapComap
          (restrictionProductInfimumOverMembers coordinateEvalComapUniformity))
            nestedComapUniformityInfimum equalsConvergence
          (UniformSpace.comap_iInf.{(u_1 + 1), (max u_1 u_2), (max u_1 u_2)} subtype wrapped
            restrictionProduct
            coordinateEvalComapUniformity restrictionMap))
        (Eq.trans.{(max (u_1 + 1) (u_2 + 1))} spaces nestedComapUniformityInfimum
          composedRestrictionUniformityInfimum convergence
          (iInf_congr.{(max u_1 u_2), (u_1 + 1)} spaces subtype
            (instInfSetUniformSpace.{(max u_1 u_2)} wrapped) coordinateUniformityViaProductComap
            (fun x : subtype =>
              UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} wrapped
                (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue x)) β)
                (restrictionProductComposition (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α
                  (memberSetValue x)) β) (restrictionCoordinateEval x) restrictionMap)
                (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue x)) β
                  ambient))
            (fun x : subtype =>
              Eq.symm.{((max u_1 u_2) + 1)} spaces
                (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} wrapped
                  (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue x)) β)
                  (restrictionProductComposition (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α
                    (memberSetValue x)) β) (restrictionCoordinateEval x) restrictionMap)
                  (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue x)) β
                    ambient))
                (restrictionProductComap restrictionMap
                  (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} restrictionProduct
                    (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue x)) β)
                      (restrictionCoordinateEval x)
                    (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue x)) β
                      ambient)))
                (UniformSpace.comap_comap.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} wrapped
                  restrictionProduct
                  (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue x)) β)
                  (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (memberSetValue x)) β
                    ambient) restrictionMap
                  (restrictionCoordinateEval x))))
          (Eq.mpr.{0} (eq composedRestrictionUniformityInfimum convergence) (eq
            restrictionUniformityInfimumOverSets convergence)
            (congrArg.{((max u_1 u_2) + 1), 1} spaces Prop (wrappedUniformInfimumOverExplicitSubtype
              coordinateUniformityViaComposedRestriction) restrictionUniformityInfimumOverSets
                equalsConvergence
              (iInf_subtype.{(max u_1 u_2), (u_1 + 1)} spaces sets
                (instCompleteLatticeUniformSpace.{(max u_1 u_2)} wrapped) memberSetPredicate
                  coordinateUniformityViaComposedRestriction))
            (Eq.refl.{(max (u_1 + 1) (u_2 + 1))} spaces restrictionUniformityInfimumOverSets)))))
end_theorem

explicit_theorem
/-- If `𝔖` covers `α`, the natural map `UniformOnFun.toFun` from `α →ᵤ[𝔖] β` to `α → β` is
uniformly continuous.

In other words, if `𝔖` covers `α`, then the uniform structure of `𝔖`-convergence is finer than
that of pointwise convergence. -/
protected uniformContinuous_toFun.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    [_ as ambient : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    {𝔖 : Set.{u_1} sets}
    (h : Eq.{(u_1 + 1)} sets (Set.sUnion.{u_1} α 𝔖) (Set.univ.{u_1} α))
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let toEquiv := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let convergence := UniformOnFun.uniformSpace.{u_1, u_2} α β ambient 𝔖;
    let piUniformity := Pi.uniformSpace.{u_2, u_1} α (fun _x : α => β) (fun _x : α => ambient);
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let wrappedToValueUniformContinuity := UniformContinuous.{(max u_1 u_2), u_2} wrapped β
      convergence ambient;
    let domainArrowUniformContinuity :=
      UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} wrapped (α → β) convergence piUniformity;
    let domainPiUniformContinuity :=
      UniformContinuous.{(max u_1 u_2), (max u_2 u_1)} wrapped (∀ _x : α, β) convergence
        piUniformity;
    let funLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
        (u_1 + 1) (u_2 + 1))} equiv wrapped (α → β) equivLike;
    let unwrapFunction := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
      (u_1 + 1)
        (u_2 + 1))} equiv wrapped (fun _x : wrapped => α → β) funLike toEquiv; :
    domainArrowUniformContinuity unwrapFunction :=
  Iff.mpr (domainPiUniformContinuity unwrapFunction) (∀ i : α, wrappedToValueUniformContinuity (fun
    x : wrapped => unwrapFunction x i))
    (uniformContinuous_pi.{u_2, u_1, (max u_1 u_2)} α (fun _x : α => β)
      (fun _x : α => ambient) wrapped
      convergence unwrapFunction) (UniformOnFun.uniformContinuous_eval.{u_1, u_2} α β ambient 𝔖 h)
end_theorem

explicit_theorem
/-- If `f : α →ᵤ[𝔖] β` is continuous at `x` and `x` admits a neighbourhood `V ∈ 𝔖`,
then evaluation of `g : α →ᵤ[𝔖] β` at `y : α` is continuous in `(g, y)` at `(f, x)`. -/
protected continuousAt_eval₂.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    [_ as ambient : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let domainSetCollection := Set.{u_1} sets;
    {𝔖 : domainSetCollection}
    [_ as inst' : TopologicalSpace.{u_1} α]
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    {f : wrapped}
    {x : α}
    let filters := Filter.{u_1} α;
    let nearby := nhds.{u_1} α inst';
    let filterMembership := Filter.instMembership.{u_1} α;
    let setMembership := Set.instMembership.{u_1} sets;
    let mem := Membership.mem.{u_1, u_1} sets filters filterMembership;
    let domainSetCollectionContains := Membership.mem.{u_1, u_1} sets domainSetCollection
      setMembership;
    let coverNeighborhoodPredicate := fun V : sets => And (domainSetCollectionContains 𝔖 V) (mem
      (nearby x) V);
    (h𝔖 : Exists.{(u_1 + 1)} sets coverNeighborhoodPredicate)
    let toEquiv := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let ambientTopology := UniformSpace.toTopologicalSpace.{u_2} β ambient;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let unwrapFunLikeInstance := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2
      + 1)), (max
        (u_1 + 1) (u_2 + 1))} equiv wrapped (α → β) equivLike;
    let coercedUnwrapMap := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
      (u_1 + 1)
        (u_2 + 1))} equiv wrapped (fun _x : wrapped => α → β) unwrapFunLikeInstance toEquiv;
    let underlyingFunctionAtBase := coercedUnwrapMap f;
    (hc : ContinuousAt.{u_1, u_2} α β inst' ambientTopology underlyingFunctionAtBase x)
    let valueFilters := Filter.{u_2} β;
    let pair := Prod.{u_2, u_2} β β;
    let relations := SetRel.{u_2, u_2} β β;
    let setInter := Set.instInter.{u_1} α;
    let makePair := Prod.mk.{u_2, u_2} β β;
    let ambientUniformity := uniformity.{u_2} β ambient;
    let domainSetMembership := Set.instMembership.{u_1} α;
    let valuePairSets := Set.{u_2} pair;
    let composeRel := SetRel.comp.{u_2, u_2, u_2} β β β;
    let valuePairFilters := Filter.{u_2} pair;
    let valuePairSetMembership := Set.instMembership.{u_2} pair;
    let valuePairFilterMembershipInstance := Filter.instMembership.{u_2} pair;
    let topology := UniformOnFun.topologicalSpace.{u_1, u_2} α β ambient 𝔖;
    let wrappedFunctionSets := Set.{(max u_1 u_2)} wrapped;
    let inter := Inter.inter.{u_1} sets setInter;
    let setOf := Set.ofPred.{(max u_1 u_2)} wrapped;
    let evaluationInputPair := Prod.{(max u_2 u_1), u_1} wrapped α;
    let evaluationRectanglePair := Prod.{(max u_1 u_2), u_1} wrapped α;
    let makeEvaluationInput := Prod.mk.{(max u_1 u_2), u_1} wrapped α;
    let first := Prod.fst.{(max u_1 u_2), u_1} wrapped α;
    let second := Prod.snd.{(max u_1 u_2), u_1} wrapped α;
    let wrappedFunctionSetMembership := Set.instMembership.{(max u_1 u_2)} wrapped;
    let domainSetContainsPoint := Membership.mem.{u_1, u_1} α sets domainSetMembership;
    let evaluationRectangleSets := Set.{(max u_1 u_2)} evaluationRectanglePair;
    let valueRelationContainsPair := Membership.mem.{u_2, u_2} pair relations
      valuePairSetMembership;
    let valuePairSetContainsPair := Membership.mem.{u_2, u_2} pair valuePairSets
      valuePairSetMembership;
    let productTopology := instTopologicalSpaceProd.{(max u_1 u_2), u_1} wrapped α topology inst';
    let comp := Function.comp.{((max u_1 u_2) + 1), (u_2 + 1), (u_2 + 1)} evaluationInputPair β
      pair;
    let selfComposedEntourageLift := Filter.lift'.{u_2, u_2} pair pair ambientUniformity (fun s :
      relations => composeRel s s);
    let ambientUniformityContainsPairSet := Membership.mem.{u_2, u_2} valuePairSets valuePairFilters
      valuePairFilterMembershipInstance ambientUniformity;
    let wrappedSetContainsFunction := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} wrapped
      wrappedFunctionSets wrappedFunctionSetMembership;
    let product := SProd.sprod.{(max u_1 u_2), u_1, (max u_1 u_2)} wrappedFunctionSets sets
      evaluationRectangleSets (Set.instSProd.{(max u_1 u_2), u_1} wrapped α);
    let continuousAt := ContinuousAt.{(max u_1 u_2), u_2} evaluationInputPair β productTopology
      ambientTopology;
    let evaluationInputSetContainsPair :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} evaluationInputPair (Set.{(max u_1 u_2)}
        evaluationInputPair)
        (Set.instMembership.{(max u_1 u_2)} evaluationInputPair);
    let baseInputNeighborhoodFilter := nhds.{(max u_1 u_2)} evaluationInputPair productTopology
      (makeEvaluationInput f x);
    let baseEvaluationValue := underlyingFunctionAtBase x;
    let pairWithBaseValue := makePair baseEvaluationValue;
    let preimage := Set.preimage.{u_1, u_2} α β underlyingFunctionAtBase;
    let ball := UniformSpace.ball.{u_2} β baseEvaluationValue;
    let baseValueNeighborhoodFilter := nhds.{u_2} β ambientTopology baseEvaluationValue;
    let uniformityComapAtBaseValue := Filter.comap.{u_2, u_2} β pair pairWithBaseValue
      ambientUniformity;
    let evaluationMap := fun fx : evaluationInputPair => coercedUnwrapMap (first fx) (second fx);
    let evaluationTendstoFromBaseInput := Filter.Tendsto.{(max u_1 u_2), u_2} evaluationInputPair β
      evaluationMap baseInputNeighborhoodFilter;
    let evaluationPairedWithBaseValue := comp pairWithBaseValue evaluationMap;
    let evaluationTendstoUniformityComap := evaluationTendstoFromBaseInput
      uniformityComapAtBaseValue;
    let pairedEvaluationTendstoFromBaseInput := Filter.Tendsto.{(max u_1 u_2), u_2}
      evaluationInputPair pair evaluationPairedWithBaseValue baseInputNeighborhoodFilter;
    let pairedEvaluationTendstoUniformity := pairedEvaluationTendstoFromBaseInput ambientUniformity;
    let pairedEvaluationTendstoSelfComposedEntourageLift := pairedEvaluationTendstoFromBaseInput
      selfComposedEntourageLift; :
    continuousAt evaluationMap (makeEvaluationInput f x) :=
  Eq.mpr.{0} (evaluationTendstoFromBaseInput baseValueNeighborhoodFilter)
    evaluationTendstoUniformityComap
    (congrArg.{(u_2 + 1), 1} valueFilters Prop baseValueNeighborhoodFilter
      uniformityComapAtBaseValue (fun _a : valueFilters => evaluationTendstoFromBaseInput _a)
      (nhds_eq_comap_uniformity.{u_2} β ambient baseEvaluationValue))
    (Iff.mpr evaluationTendstoUniformityComap pairedEvaluationTendstoUniformity
      (Filter.tendsto_comap_iff.{(max u_1 u_2), u_2, u_2} evaluationInputPair β pair evaluationMap
        pairWithBaseValue baseInputNeighborhoodFilter
        ambientUniformity)
      (Eq.mpr.{0} pairedEvaluationTendstoUniformity pairedEvaluationTendstoSelfComposedEntourageLift
        (congrArg.{(u_2 + 1), 1} valuePairFilters Prop ambientUniformity selfComposedEntourageLift
          (fun _a : valuePairFilters => pairedEvaluationTendstoFromBaseInput _a)
          (Eq.symm.{(u_2 + 1)} valuePairFilters selfComposedEntourageLift ambientUniformity
            (lift'_comp_uniformity.{u_2} β ambient)))
        (Iff.mpr pairedEvaluationTendstoSelfComposedEntourageLift
          (∀ s : valuePairSets,
            (ambientUniformityContainsPairSet s) →
              Filter.Eventually.{(max u_1 u_2)} evaluationInputPair
                (fun a : evaluationInputPair =>
                  valuePairSetContainsPair (composeRel s s)
                    (comp (makePair (underlyingFunctionAtBase x)) (fun fx : evaluationInputPair =>
                      coercedUnwrapMap (first fx) (second fx))
                      a)) baseInputNeighborhoodFilter)
          (Filter.tendsto_lift'.{u_2, u_2, (max u_1 u_2)} pair pair evaluationInputPair
            ambientUniformity
            (fun s : relations => composeRel s s) evaluationPairedWithBaseValue
              baseInputNeighborhoodFilter)
          (fun U : valuePairSets =>
            fun hU : ambientUniformityContainsPairSet U =>
              Exists.elim.{(u_1 + 1)} sets coverNeighborhoodPredicate
                (Filter.Eventually.{(max u_1 u_2)} evaluationInputPair
                  (fun a : evaluationInputPair => valuePairSetContainsPair (composeRel U U)
                    (evaluationPairedWithBaseValue a)) baseInputNeighborhoodFilter) h𝔖
                (fun V : sets =>
                  fun hV : And (domainSetCollectionContains 𝔖 V) (mem (nearby x) V) =>
                    Filter.mem_of_superset.{(max u_1 u_2)} evaluationInputPair
                      baseInputNeighborhoodFilter
                      (product
                        (setOf
                          (fun g : wrapped =>
                            ∀ x' : α,
                            (domainSetContainsPoint V x') → valuePairSetContainsPair U (makePair
                              (underlyingFunctionAtBase x') (coercedUnwrapMap g x'))))
                        (inter V (preimage (ball U))))
                      (Set.ofPred.{(max u_1 u_2)} evaluationInputPair
                        (fun x' : evaluationInputPair => (fun a : evaluationInputPair =>
                          valuePairSetContainsPair (composeRel U U)
                          (evaluationPairedWithBaseValue a)) x'))
                      (prod_mem_nhds.{(max u_1 u_2), u_1} wrapped α topology inst'
                        (setOf
                          (fun g : wrapped =>
                            ∀ x' : α,
                            (domainSetContainsPoint V x') → valuePairSetContainsPair U (makePair
                              (underlyingFunctionAtBase x') (coercedUnwrapMap g x'))))
                        (inter V (preimage (ball U))) f x
                        (UniformOnFun.gen_mem_nhds.{u_1, u_2} α β V ambient 𝔖 f
                          (And.left (domainSetCollectionContains 𝔖 V) (mem (nearby x) V) hV) U hU)
                        (Filter.inter_mem.{u_1} α (nearby x) V (preimage (ball U))
                          (And.right (domainSetCollectionContains 𝔖 V) (mem (nearby x) V) hV)
                          (hc (ball U) (UniformSpace.ball_mem_nhds.{u_2} β ambient
                            baseEvaluationValue U hU))))
                      (fun fx : evaluationInputPair =>
                        fun hfx :
                          evaluationInputSetContainsPair
                            (product
                              (setOf
                                (fun g : wrapped =>
                                  ∀ x' : α,
                          (domainSetContainsPoint V x') → valuePairSetContainsPair U (makePair
                            (underlyingFunctionAtBase x') (coercedUnwrapMap g x'))))
                              (inter V (preimage (ball U)))) fx =>
                          Exists.intro.{(u_2 + 1)} β
                            (fun b : β =>
                            And (valueRelationContainsPair U (pairWithBaseValue b))
                              (valueRelationContainsPair U (makePair b (evaluationMap fx))))
                            (underlyingFunctionAtBase (second fx))
                            (And.intro (valueRelationContainsPair U (pairWithBaseValue
                              (underlyingFunctionAtBase (second fx))))
                            (valueRelationContainsPair U (makePair (underlyingFunctionAtBase (second
                              fx)) (evaluationMap fx)))
                              (And.right (domainSetContainsPoint V (second fx))
                                (domainSetContainsPoint (preimage (ball U)) (second fx))
                                (And.right
                                  (wrappedSetContainsFunction
                                    (setOf
                                      (fun g : wrapped =>
                                        ∀ x' : α,
                                          (domainSetContainsPoint V x') →
                            valuePairSetContainsPair U (makePair (underlyingFunctionAtBase x')
                              (coercedUnwrapMap g x'))))
                            (first fx)) (domainSetContainsPoint (inter V (preimage (ball U)))
                              (second fx))
                                  hfx))
                              (And.left
                                (wrappedSetContainsFunction
                                  (setOf
                                    (fun g : wrapped =>
                                      ∀ x' : α,
                                        (domainSetContainsPoint V x') →
                            valuePairSetContainsPair U (makePair (underlyingFunctionAtBase x')
                              (coercedUnwrapMap g x'))))
                            (first fx)) (domainSetContainsPoint (inter V (preimage (ball U)))
                              (second fx)) hfx
                                (second fx)
                                (And.left (domainSetContainsPoint V (second fx))
                                  (domainSetContainsPoint (preimage (ball U)) (second fx))
                                  (And.right
                                    (wrappedSetContainsFunction
                                      (setOf
                                        (fun g : wrapped =>
                                          ∀ x' : α,
                                            (domainSetContainsPoint V x') →
                            valuePairSetContainsPair U (makePair (underlyingFunctionAtBase x')
                              (coercedUnwrapMap g x'))))
                            (first fx)) (domainSetContainsPoint (inter V (preimage (ball U)))
                              (second fx))
                                    hfx))))))))))
end_theorem

explicit_theorem
/-- If each point of `α` admits a neighbourhood `V ∈ 𝔖`,
then the evaluation of `f : α →ᵤ[𝔖] β` at `x : α` is continuous in `(f, x)`
on the set of `(f, x)` such that `f` is continuous at `x`. -/
protected continuousOn_eval₂.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    [_ as ambient : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    {𝔖 : sets'}
    [_ as inst' : TopologicalSpace.{u_1} α]
    let domainSubsetMembership := Membership.mem.{u_1, u_1} sets sets' (Set.instMembership.{u_1}
      sets);
    (h𝔖 :
      ∀ x : α,
        Exists.{(u_1 + 1)} sets
          (fun V : sets =>
            And (domainSubsetMembership 𝔖 V)
              (Membership.mem.{u_1, u_1} sets (Filter.{u_1} α) (Filter.instMembership.{u_1} α)
                (nhds.{u_1} α inst' x) V)))
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let toEquiv := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let ambientTopology := UniformSpace.toTopologicalSpace.{u_2} β ambient;
    let topology := UniformOnFun.topologicalSpace.{u_1, u_2} α β ambient 𝔖;
    let pair := Prod.{(max u_2 u_1), u_1} wrapped α;
    let first := Prod.fst.{(max u_1 u_2), u_1} wrapped α;
    let second := Prod.snd.{(max u_1 u_2), u_1} wrapped α;
    let continuousAt := ContinuousAt.{u_1, u_2} α β inst' ambientTopology;
    let setOf := Set.ofPred.{(max u_1 u_2)} pair;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let productTopology := instTopologicalSpaceProd.{(max u_1 u_2), u_1} wrapped α topology inst';
    let functionPointPairMembership :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pair (Set.{(max u_1 u_2)} pair)
        (Set.instMembership.{(max u_1 u_2)} pair);
    let funLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
        (u_1 + 1) (u_2 + 1))} equiv wrapped (α → β) equivLike;
    let unwrapFunction := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
      (u_1 + 1)
        (u_2 + 1))} equiv wrapped (fun _x : wrapped => α → β) funLike toEquiv;
    let functionContinuousAtPairedPoint := fun fx' : pair => continuousAt (unwrapFunction (first
      fx')) (second fx');
    let functionPointContinuitySet := setOf functionContinuousAtPairedPoint; :
    ContinuousOn.{(max u_1 u_2), u_2} pair β productTopology ambientTopology
      (fun fx : pair => unwrapFunction (first fx) (second fx))
      (setOf (fun fx : pair => continuousAt (unwrapFunction (first fx)) (second fx))) :=
  fun fx : pair =>
    fun hc : functionPointPairMembership functionPointContinuitySet fx =>
      ContinuousAt.continuousWithinAt.{(max u_1 u_2), u_2} pair β productTopology ambientTopology
        (fun fx' : pair => unwrapFunction (first fx') (second fx')) functionPointContinuitySet
        (Prod.mk.{(max u_1 u_2), u_1} wrapped α (first fx) (second fx))
        (UniformOnFun.continuousAt_eval₂.{u_1, u_2} α β ambient 𝔖 inst' (first fx) (second fx)
          (h𝔖 (second fx)) hc)
end_theorem

explicit_theorem
/-- Convergence in the topology of `𝔖`-convergence means uniform convergence on `S` (in the sense
of `TendstoUniformlyOn`) for all `S ∈ 𝔖`. -/
protected tendsto_iff_tendstoUniformlyOn.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2}
    {ι : Type u_4} {p : Filter.{u_4} ι} [_ as ambient : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let families := Set.{u_1} sets;
    {𝔖 : families}
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    {F : ι → wrapped} {f : wrapped}
    let functions := α → β;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped functions;
    let like := EquivLike.toFunLike.{
      (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      equiv wrapped functions
      (Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        wrapped functions);
    let toFun := DFunLike.coe.{
      (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      equiv wrapped (fun _g : wrapped => functions) like (UniformOnFun.toFun.{u_1, u_2} α β 𝔖);
    let tendstoUniformly :=
      TendstoUniformlyOn.{u_1, u_2, u_4} α β ι ambient
        (Function.comp.{(u_4 + 1), (max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
          ι wrapped functions toFun F) (toFun f) p;
    let familyMem := Membership.mem.{u_1, u_1} sets families (Set.instMembership.{u_1} sets) 𝔖;
    let target := ∀ s : sets, familyMem s → tendstoUniformly s;
    let pairs := Prod.{u_2, u_2} β β;
    let relations := Set.{u_2} pairs;
    let relationMem :=
      Membership.mem.{u_2, u_2} pairs relations (Set.instMembership.{u_2} pairs);
    let entourage :=
      Membership.mem.{u_2, u_2} relations (Filter.{u_2} pairs) (Filter.instMembership.{u_2} pairs)
        (uniformity.{u_2} β ambient);
    let pointMem := Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α);
    let neighborhoods := nhds.{(max u_1 u_2)} wrapped
      (UniformOnFun.topologicalSpace.{u_1, u_2} α β ambient 𝔖) f;
    let filters := Filter.{(max u_1 u_2)} wrapped;
    let infSet := Filter.instInfSet.{(max u_1 u_2)} wrapped;
    let tendsto := Filter.Tendsto.{u_4, (max u_1 u_2)} ι wrapped F p;
    let close := fun s : sets => fun U : relations =>
      Set.ofPred.{(max u_1 u_2)} wrapped
        (fun g : wrapped =>
          ∀ x : α, pointMem s x →
            relationMem U (Prod.mk.{u_2, u_2} β β (toFun f x) (toFun g x)));
    let onEntourage := fun s : sets => fun U : relations =>
      Filter.principal.{(max u_1 u_2)} wrapped (close s U);
    let byEntourage := fun s : sets => fun U : relations =>
      iInf.{(max u_1 u_2), 0} filters (entourage U) infSet
        (fun _hU : entourage U => onEntourage s U);
    let onSet := fun s : sets =>
      iInf.{(max u_1 u_2), (u_2 + 1)} filters relations infSet (byEntourage s);
    let bySet := fun s : sets =>
      iInf.{(max u_1 u_2), 0} filters (familyMem s) infSet (fun _hs : familyMem s => onSet s);
    let localFilter := iInf.{(max u_1 u_2), (u_1 + 1)} filters sets infSet bySet;
    let atAllSets := ∀ s : sets, tendsto (bySet s);
    let atChosenSet := fun s : sets => ∀ _hs : familyMem s, tendsto (onSet s);
    let atAllEntourages := fun s : sets => ∀ U : relations, tendsto (byEntourage s U);
    let atChosenEntourage := fun s : sets => fun U : relations =>
      ∀ _hU : entourage U, tendsto (onEntourage s U);
    let eventual := fun s : sets => fun U : relations =>
      Filter.Eventually.{u_4} ι
        (fun i : ι =>
          Membership.mem.{(max u_1 u_2), (max u_1 u_2)} wrapped
            (Set.{(max u_1 u_2)} wrapped) (Set.instMembership.{(max u_1 u_2)} wrapped)
            (close s U) (F i)) p;
    let outer := Filter.tendsto_iInf.{u_4, (max u_1 u_2), (u_1 + 1)} ι wrapped sets F p bySet;
    let inner := fun s : sets =>
      Filter.tendsto_iInf.{u_4, (max u_1 u_2), 0} ι wrapped (familyMem s) F p
        (fun _hs : familyMem s => onSet s);
    let outerEntourage := fun s : sets =>
      Filter.tendsto_iInf.{u_4, (max u_1 u_2), (u_2 + 1)} ι wrapped relations F p (byEntourage s);
    let innerEntourage := fun s : sets => fun U : relations =>
      Filter.tendsto_iInf.{u_4, (max u_1 u_2), 0} ι wrapped (entourage U) F p
        (fun _hU : entourage U => onEntourage s U);
    let principalIff := fun s : sets => fun U : relations =>
      Filter.tendsto_principal.{u_4, (max u_1 u_2)} ι wrapped F p (close s U); :
    Iff (tendsto neighborhoods) target :=
  Iff.trans (tendsto neighborhoods) (tendsto localFilter) target
    (Iff.of_eq (tendsto neighborhoods) (tendsto localFilter)
      (congrArg.{(max (u_1 + 1) (u_2 + 1)), 1} filters Prop neighborhoods localFilter tendsto
        (UniformOnFun.nhds_eq.{u_1, u_2} α β ambient 𝔖 f)))
    (Iff.intro (tendsto localFilter) target
      (fun h : tendsto localFilter => fun s : sets => fun hs : familyMem s =>
        fun U : relations => fun hU : entourage U =>
          Iff.mp (tendsto (onEntourage s U)) (eventual s U) (principalIff s U)
            (Iff.mp (tendsto (byEntourage s U)) (atChosenEntourage s U) (innerEntourage s U)
              (Iff.mp (tendsto (onSet s)) (atAllEntourages s) (outerEntourage s)
                (Iff.mp (tendsto (bySet s)) (atChosenSet s) (inner s)
                  (Iff.mp (tendsto localFilter) atAllSets outer h s) hs) U) hU))
      (fun h : target =>
        Iff.mpr (tendsto localFilter) atAllSets outer (fun s : sets =>
          Iff.mpr (tendsto (bySet s)) (atChosenSet s) (inner s) (fun hs : familyMem s =>
            Iff.mpr (tendsto (onSet s)) (atAllEntourages s) (outerEntourage s) (fun U : relations =>
              Iff.mpr (tendsto (byEntourage s U)) (atChosenEntourage s U) (innerEntourage s U)
                (fun hU : entourage U =>
                  Iff.mpr (tendsto (onEntourage s U)) (eventual s U) (principalIff s U)
                    (h s hs U hU)))))))
end_theorem

explicit_theorem
protected continuous_rng_iff.{u_1, u_2, u_5} {α : Type u_1}
    {β : Type u_2}
    [_ as ambient : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    {𝔖 : sets'}
    {X : Type u_5}
    [_ as inst' : TopologicalSpace.{u_5} X]
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    {f : X → wrapped}
    let subtype := Set.Elem.{u_1} sets 𝔖;
    let toEquiv := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let setMembership := Set.instMembership.{u_1} sets;
    let convergence := UniformOnFun.uniformSpace.{u_1, u_2} α β ambient 𝔖;
    let compositionEquivType := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped
      (α → β);
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let compositionEquivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let continuous :=
      Continuous.{u_5, (max u_1 u_2)} X wrapped inst'
        (UniformOnFun.topologicalSpace.{u_1, u_2} α β ambient 𝔖);
    let ambientTopology := UniformSpace.toTopologicalSpace.{(max u_2 u_1)} wrapped convergence;
    let memberSetPredicate := fun x : sets => mem 𝔖 x;
    let val := Subtype.val.{(u_1 + 1)} sets memberSetPredicate;
    let continuous' := Continuous.{u_5, (max u_2 u_1)} X wrapped inst' ambientTopology;
    let restrictionProduct := ∀ s : subtype, UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val s)) β;
    let restrictionFiber := fun s : subtype => UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val s)) β;
    let restrictionFiberUniformity :=
      fun i : subtype => UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α (val i)) β ambient;
    let compositionFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 +
      1)), (max
        (u_1 + 1) (u_2 + 1))} compositionEquivType wrapped (α → β) compositionEquivLike;
    let piUniformity := Pi.uniformSpace.{(max u_1 u_2), u_1} subtype restrictionFiber
      restrictionFiberUniformity;
    let restrictionFiberTopology :=
      fun i : subtype => UniformSpace.toTopologicalSpace.{(max u_1 u_2)} (restrictionFiber i)
        (restrictionFiberUniformity i);
    let parallelUnwrapMap := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
      (max (u_1 + 1)
        (u_2 + 1))} compositionEquivType wrapped (fun _x : wrapped => α → β) compositionFunLike
          toEquiv;
    let unwrappedFamilyMap := Function.comp.{(u_5 + 1), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
      (u_2 + 1))} X wrapped
        (α → β) parallelUnwrapMap f;
    let uniformityInducedProductTopology := UniformSpace.toTopologicalSpace.{(max u_2 u_1)}
      restrictionProduct piUniformity;
    let continuousIntoUniformityInducedProduct := Continuous.{u_5, (max u_2 u_1)} X
      restrictionProduct inst' uniformityInducedProductTopology;
    let continuousIntoFiberwiseProductTopology :=
      Continuous.{u_5, (max u_1 u_2)} X
        (∀ i : subtype, UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val i)) β) inst'
        (Pi.topologicalSpace.{(max u_1 u_2), u_1} subtype restrictionFiber
          restrictionFiberTopology);
    let continuousOnEveryMemberSet :=
      ∀ s : sets,
        (mem 𝔖 s) →
          Continuous.{u_5, (max u_2 u_1)} X (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β) inst'
            (UniformFun.topologicalSpace.{u_1, u_2} (Set.Elem.{u_1} α s) β ambient)
            (Function.comp.{(u_5 + 1), (max (u_2 + 1) (u_1 + 1)), ((max u_2 u_1) + 1)} X
              ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
              (
                DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max
                  (u_2 + 1) (u_1 + 1))}
                (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                  ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
                ((Set.Elem.{u_1} α s) → β)
                (fun _x' : (Set.Elem.{u_1} α s) → β => UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
                (
                  EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
                    (max (u_2 + 1) (u_1 + 1))}
                  (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                    ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
                  ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
                  (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
                    ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)))
                (UniformFun.ofFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
              (Function.comp.{(u_5 + 1), (max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} X
                (α → β) ((Set.Elem.{u_1} α s) → β)
                (Set.domRestrict.{u_1, u_2} α (fun _x' : α => β) s) unwrappedFamilyMap));
    let restrictionMap :=
      fun f' : wrapped =>
        fun s : subtype =>
            DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
              (u_1 + 1))}
            (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
              ((Set.Elem.{u_1} α (val s)) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val s)) β))
            ((Set.Elem.{u_1} α (val s)) → β)
            (fun _x : (Set.Elem.{u_1} α (val s)) → β =>
              UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val s)) β)
            (
              EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max
                (u_2 + 1) (u_1 + 1))}
              (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                ((Set.Elem.{u_1} α (val s)) → β)
                (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val s)) β))
              ((Set.Elem.{u_1} α (val s)) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val s)) β)
              (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
                ((Set.Elem.{u_1} α (val s)) → β)
                (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val s)) β)))
            (UniformFun.ofFun.{u_1, u_2} (Set.Elem.{u_1} α (val s)) β)
            (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) (val s) (parallelUnwrapMap f'));
    let restrictedFamilyMap := Function.comp.{(u_5 + 1), ((max u_2 u_1) + 1), ((max u_2 u_1) + 1)} X
      wrapped restrictionProduct restrictionMap f;
    let continuousAtEveryProductCoordinate :=
      ∀ i : subtype,
        Continuous.{u_5, (max u_1 u_2)} X (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α (val i)) β) inst'
          (UniformSpace.toTopologicalSpace.{(max u_1 u_2)} (restrictionFiber i)
            (restrictionFiberUniformity i))
          (fun a : X => restrictedFamilyMap a i); :
    Iff (continuous f) continuousOnEveryMemberSet :=
  Iff.trans (continuous' f) (continuousIntoUniformityInducedProduct restrictedFamilyMap)
    continuousOnEveryMemberSet
    (Topology.IsInducing.continuous_iff.{u_5, (max u_2 u_1), (max u_2 u_1)} X wrapped
      restrictionProduct f restrictionMap
      ambientTopology inst' uniformityInducedProductTopology
      (IsUniformInducing.isInducing.{(max u_2 u_1), (max u_2 u_1)} wrapped restrictionProduct
        convergence
        piUniformity restrictionMap (UniformOnFun.isUniformInducing_pi_restrict.{u_1, u_2} α β
          ambient 𝔖)))
    (Iff.trans (continuousIntoFiberwiseProductTopology restrictedFamilyMap)
      continuousAtEveryProductCoordinate continuousOnEveryMemberSet
      (continuous_pi_iff.{u_5, u_1, (max u_1 u_2)} X subtype restrictionFiber inst'
        restrictionFiberTopology restrictedFamilyMap)
      (Iff.intro continuousAtEveryProductCoordinate continuousOnEveryMemberSet
        (fun h : continuousAtEveryProductCoordinate =>
          fun s : sets => fun hs : mem 𝔖 s => h (Subtype.mk.{(u_1 + 1)} sets memberSetPredicate s
            hs))
        (fun h : continuousOnEveryMemberSet => fun s : subtype => h (val s)
          (Subtype.property.{(u_1 + 1)} sets memberSetPredicate s))))
end_theorem

explicit_instance
instCompleteSpace.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    [_ as ambient : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let domainSetCollection := Set.{u_1} sets;
    {𝔖 : domainSetCollection}
    [_ as inst' : CompleteSpace.{u_2} β ambient]
    let pair := Prod.{u_2, u_2} β β;
    let cover := Set.sUnion.{u_1} α 𝔖;
    let exists := Exists.{(u_2 + 1)} β;
    let relations := SetRel.{u_2, u_2} β β;
    let makePair := Prod.mk.{u_2, u_2} β β;
    let ambientUniformity := uniformity.{u_2} β ambient;
    let setMembership := Set.instMembership.{u_1} α;
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let valuePairSets := Set.{u_2} pair;
    let gen := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let filters := Filter.{u_2} pair;
    let toEquiv := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let ofEquiv := UniformOnFun.ofFun.{u_1, u_2} α β 𝔖;
    let domainSetCollectionMembership := Set.instMembership.{u_1} sets;
    let setOrder := Set.instLE.{u_2} pair;
    let ambientTopology := UniformSpace.toTopologicalSpace.{u_2} β ambient;
    let valuePairSetMembership := Set.instMembership.{u_2} pair;
    let convergence := UniformOnFun.uniformSpace.{u_1, u_2} α β ambient 𝔖;
    let filterMembership := Filter.instMembership.{u_2} pair;
    let topology := UniformOnFun.topologicalSpace.{u_1, u_2} α β ambient 𝔖;
    let wrappedFunctionSets := Set.{(max u_1 u_2)} wrapped;
    let wrappedFunctionFilters := Filter.{(max u_1 u_2)} wrapped;
    let setOf := Set.ofPred.{(max u_1 u_2)} wrapped;
    let nearby := nhds.{u_2} β ambientTopology;
    let nonemptyFilter := Filter.NeBot.{(max u_1 u_2)} wrapped;
    let wrappedFunctionSetMembership := Set.instMembership.{(max u_1 u_2)} wrapped;
    let wrappedFilterMembershipInstance := Filter.instMembership.{(max u_1 u_2)} wrapped;
    let mem := Membership.mem.{u_1, u_1} α sets setMembership;
    let filterOrder := Filter.instPartialOrder.{(max u_1 u_2)} wrapped;
    let existsWrappedFunctionSet := Exists.{((max u_1 u_2) + 1)} wrappedFunctionSets;
    let le := LE.le.{u_2} valuePairSets setOrder;
    let wrappedFunctionPair := Prod.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let unwrapEquivType := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α →
      β);
    let wrapEquivType := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} (α → β)
      wrapped;
    let makeWrappedFunctionPair := Prod.mk.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let cauchy := Cauchy.{(max u_1 u_2)} wrapped convergence;
    let wrappedTopologyNeighborhoods := nhds.{(max u_1 u_2)} wrapped topology;
    let domainSetCollectionContains := Membership.mem.{u_1, u_1} sets domainSetCollection
      domainSetCollectionMembership;
    let wrappedFunctionUniformity := uniformity.{(max u_1 u_2)} wrapped convergence;
    let filterProduct := Filter.instSProd.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let unwrapEquivLikeInstance :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let wrapEquivLikeInstance :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} (α → β) wrapped;
    let valueRelationContainsPair := Membership.mem.{u_2, u_2} pair relations
      valuePairSetMembership;
    let wrappedPairSets := Set.{(max u_1 u_2)} wrappedFunctionPair;
    let wrappedPairFilters := Filter.{(max u_1 u_2)} wrappedFunctionPair;
    let wrappedPairSetOrder := Set.instLE.{(max u_1 u_2)} wrappedFunctionPair;
    let wrappedUniformSpaceTopology := UniformSpace.toTopologicalSpace.{(max u_1 u_2)} wrapped
      convergence;
    let valuePairSetContainsPair := Membership.mem.{u_2, u_2} pair valuePairSets
      valuePairSetMembership;
    let productTopology := instTopologicalSpaceProd.{u_2, u_2} β β ambientTopology ambientTopology;
    let wrappedPairFilterMembershipInstance := Filter.instMembership.{(max u_1 u_2)}
      wrappedFunctionPair;
    let wrappedPairFilterPartialOrder := Filter.instPartialOrder.{(max u_1 u_2)}
      wrappedFunctionPair;
    let valueUniformityContainsRelation := Membership.mem.{u_2, u_2} relations filters
      filterMembership ambientUniformity;
    let map :=
      Filter.map.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped (id.{((max u_1 u_2) + 1)} wrapped);
    let tendsto :=
      Filter.Tendsto.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped
        (id.{((max u_1 u_2) + 1)} wrapped);
    let preorder := PartialOrder.toPreorder.{(max u_1 u_2)} wrappedFunctionFilters filterOrder;
    let closed := IsClosed.{u_2} pair productTopology;
    let valueUniformityContainsPairSet := Membership.mem.{u_2, u_2} valuePairSets filters
      filterMembership ambientUniformity;
    let wrappedUniformTopologyNeighborhoods := nhds.{(max u_1 u_2)} wrapped
      wrappedUniformSpaceTopology;
    let wrappedSetContainsFunction := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} wrapped
      wrappedFunctionSets wrappedFunctionSetMembership;
    let wrappedFilterContainsSet := Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
      wrappedFunctionSets wrappedFunctionFilters wrappedFilterMembershipInstance;
    let order := Preorder.toLE.{(max u_1 u_2)} wrappedFunctionFilters preorder;
    let wrappedPairSetLe := LE.le.{(max u_1 u_2)} wrappedPairSets wrappedPairSetOrder;
    let wrappedPairFilterPreorder := PartialOrder.toPreorder.{(max u_1 u_2)} wrappedPairFilters
      wrappedPairFilterPartialOrder;
    let wrappedFilterLe := LE.le.{(max u_1 u_2)} wrappedFunctionFilters order;
    let unwrapFunLikeInstance := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2
      + 1)), (max
        (u_1 + 1) (u_2 + 1))} unwrapEquivType wrapped (α → β) unwrapEquivLikeInstance;
    let wrapFunLikeInstance := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 +
      1)), (max
        (u_1 + 1) (u_2 + 1))} wrapEquivType (α → β) wrapped wrapEquivLikeInstance;
    let product := SProd.sprod.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} wrappedFunctionSets
      wrappedFunctionSets wrappedPairSets (Set.instSProd.{(max u_1 u_2), (max u_1 u_2)} wrapped
        wrapped);
    let wrappedFilterProduct :=
      SProd.sprod.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} wrappedFunctionFilters
        wrappedFunctionFilters wrappedPairFilters
        filterProduct;
    let wrappedPairFilterLeInstance := Preorder.toLE.{(max u_1 u_2)} wrappedPairFilters
      wrappedPairFilterPreorder;
    let wrappedUniformityContainsPairSet := Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
      wrappedPairSets wrappedPairFilters wrappedPairFilterMembershipInstance
        wrappedFunctionUniformity;
    let wrappedPairFilterLe := LE.le.{(max u_1 u_2)} wrappedPairFilters wrappedPairFilterLeInstance;
    let coercedWrapMap := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max
      (u_1 + 1)
        (u_2 + 1))} wrapEquivType (α → β) (fun _x : α → β => wrapped) wrapFunLikeInstance ofEquiv;
    let parallelCoercedUnwrapMap := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 +
      1)), (max (u_1 + 1)
        (u_2 + 1))} unwrapEquivType wrapped (fun _x : wrapped => α → β) unwrapFunLikeInstance
          toEquiv;
    let parallelIdentityAfterUnwrapping := Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 +
      1)), (max (u_2 + 1) (u_1 + 1))}
        wrapped wrapped (α → β) parallelCoercedUnwrapMap (id.{((max u_1 u_2) + 1)} wrapped); :
    CompleteSpace.{(max u_2 u_1)} wrapped convergence :=
  Or.elim (IsEmpty.{(u_2 + 1)} β) (Nonempty.{(u_2 + 1)} β)
    (CompleteSpace.{(max u_2 u_1)} wrapped convergence) (isEmpty_or_nonempty.{(u_2 + 1)} β)
    (fun h : IsEmpty.{(u_2 + 1)} β =>
      DiscreteUniformity.instCompleteSpace.{(max u_1 u_2)} wrapped convergence
        (DiscreteUniformity.instOfFiniteOfDiscreteTopology.{(max u_1 u_2)} wrapped
          (Finite.of_subsingleton.{(max (u_1 + 1) (u_2 + 1))} wrapped
            (instSubsingletonUniformOnFun.{u_1, u_2} α β 𝔖 (IsEmpty.subsingleton.{(u_2 + 1)} β h)))
          convergence
          (Subsingleton.discreteTopology.{(max u_1 u_2)} wrapped wrappedUniformSpaceTopology
            (instSubsingletonUniformOnFun.{u_1, u_2} α β 𝔖
              (IsEmpty.subsingleton.{(u_2 + 1)} β h)))))
    (fun hβ : Nonempty.{(u_2 + 1)} β =>
      CompleteSpace.mk.{(max u_1 u_2)} wrapped convergence
        (fun F : wrappedFunctionFilters =>
          fun hF : cauchy F =>
            have hlim :
              ∀ x : α,
                (mem cover x) →
                  exists
                    (fun b : β =>
                      Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                        (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby b)) :=
              fun x : α =>
                fun hx : mem cover x =>
                  CompleteSpace.complete.{u_2} β ambient inst'
                    (Filter.map.{(max u_1 u_2), u_2} wrapped β (fun f : wrapped =>
                      parallelCoercedUnwrapMap f x)
                      F)
                    (Cauchy.map.{(max u_1 u_2), u_2} wrapped β convergence ambient F
                      (fun f : wrapped => parallelCoercedUnwrapMap f x) hF
                      (UniformOnFun.uniformContinuous_eval_of_mem_sUnion.{u_1, u_2} α β ambient 𝔖
                        x hx));
              have htotal :
                ∀ x : α,
                  exists
                    (fun b : β =>
                      (mem cover x) →
                        Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                          (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby b)) :=
                fun x : α =>
                  Classical.byCases (mem cover x)
                    (exists
                      (fun b : β =>
                        (mem cover x) →
                          Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                            (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby b)))
                    (fun hx : mem cover x =>
                      Exists.imp.{(u_2 + 1)} β
                        (fun x' : β =>
                          Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                            (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby x'))
                        (fun b : β =>
                          (mem cover x) →
                            Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                              (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby b))
                        (fun x' : β =>
                          fun h :
                            Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                              (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby x') =>
                            fun _x : mem cover x => h) (hlim x hx))
                    (fun hx : Not (mem cover x) =>
                      Exists.intro.{(u_2 + 1)} β
                        (fun b : β =>
                          (mem cover x) →
                            Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                              (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby b))
                        (Classical.choice.{(u_2 + 1)} β hβ)
                        (fun hx' : mem cover x =>
                          False.elim.{0}
                            (Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                              (fun f : wrapped => parallelCoercedUnwrapMap f x) F
                              (nearby (Classical.choice.{(u_2 + 1)} β hβ))) (hx hx')));
                Exists.elim.{(max (u_1 + 1) (u_2 + 1))} (∀ _x : α, β)
                  (fun f : ∀ _x : α, β =>
                    ∀ x : α,
                      (mem cover x) →
                        Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                          (fun f' : wrapped => parallelCoercedUnwrapMap f' x) F (nearby (f x)))
                  (Exists.{((max u_1 u_2) + 1)} wrapped (fun x : wrapped => wrappedFilterLe F
                    (wrappedUniformTopologyNeighborhoods x)))
                  (Classical.axiomOfChoice.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β)
                    (fun x : α =>
                      fun y : β =>
                        (mem cover x) →
                          Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                            (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby y)) htotal)
                  (fun g : ∀ _x : α, β =>
                    fun hg :
                      ∀ x : α,
                        (mem cover x) →
                          Filter.Tendsto.{(max u_1 u_2), u_2} wrapped β
                            (fun f : wrapped => parallelCoercedUnwrapMap f x) F (nearby (g x)) =>
                      Exists.intro.{(max (u_1 + 1) (u_2 + 1))} wrapped
                        (fun x : wrapped => wrappedFilterLe F (wrappedUniformTopologyNeighborhoods
                          x)) (coercedWrapMap g)
                        (have hTendsto : tendsto F (wrappedTopologyNeighborhoods (coercedWrapMap
                          g)) :=
                          Iff.mpr (tendsto F (wrappedTopologyNeighborhoods (coercedWrapMap g)))
                            (∀ s : sets,
                              (domainSetCollectionContains 𝔖 s) →
                          TendstoUniformlyOn.{u_1, u_2, (max u_1 u_2)} α β wrapped ambient
                            parallelIdentityAfterUnwrapping
                                  (parallelCoercedUnwrapMap (coercedWrapMap g)) F s)
                            (UniformOnFun.tendsto_iff_tendstoUniformlyOn.{u_1, u_2, (max u_1 u_2)} α
                          β wrapped F ambient 𝔖 (id.{((max u_1 u_2) + 1)} wrapped) (coercedWrapMap
                            g))
                            (fun s : sets =>
                              fun hs : domainSetCollectionContains 𝔖 s =>
                                fun U : valuePairSets =>
                                  fun hU : valueUniformityContainsPairSet U =>
                                    Exists.elim.{(u_2 + 1)} relations
                            (fun i : relations => And (And (valueUniformityContainsRelation i)
                              (closed i)) (le i U))
                                      (Filter.Eventually.{(max u_1 u_2)} wrapped
                                        (fun n : wrapped =>
                                          ∀ x : α,
                                            (mem s x) →
                                              valuePairSetContainsPair U
                            (makePair (parallelCoercedUnwrapMap (coercedWrapMap g) x)
                                                  (parallelIdentityAfterUnwrapping n x))) F)
                                      (Iff.mp (valueUniformityContainsPairSet U)
                                        (Exists.{(u_2 + 1)} relations
                                          (fun i : relations =>
                            And (And (valueUniformityContainsRelation i) (closed i)) (le i U)))
                                        (Filter.HasBasis.mem_iff.{u_2, (u_2 + 1)} pair relations
                                          ambientUniformity
                            (fun V : relations => And (valueUniformityContainsRelation V) (closed
                              V))
                                          (id.{(u_2 + 1)} relations) U
                                          (uniformity_hasBasis_closed.{u_2} β ambient)) hU)
                                      (fun C : relations =>
                            fun hC : And (And (valueUniformityContainsRelation C) (closed C)) (le C
                              U) =>
                            Exists.elim.{(max (u_1 + 1) (u_2 + 1))} wrappedFunctionSets
                                            (fun t : wrappedFunctionSets =>
                            And (wrappedFilterContainsSet F t) (wrappedPairSetLe (product t t) (gen
                              s C)))
                                            (Filter.Eventually.{(max u_1 u_2)} wrapped
                                              (fun n : wrapped =>
                                                ∀ x : α,
                                                  (mem s x) →
                                                    valuePairSetContainsPair U
                            (makePair (parallelCoercedUnwrapMap (coercedWrapMap g) x)
                                                        (parallelIdentityAfterUnwrapping n x))) F)
                                            (And.right (nonemptyFilter F)
                                              (∀ s' : wrappedPairSets,
                                                (wrappedUniformityContainsPairSet s') →
                                                  existsWrappedFunctionSet
                                                    (fun t : wrappedFunctionSets =>
                            And (wrappedFilterContainsSet F t) (wrappedPairSetLe (product t t) s')))
                                              (Iff.mp (cauchy F)
                                                (And (nonemptyFilter F)
                                                  (∀ s' : wrappedPairSets,
                                                    (wrappedUniformityContainsPairSet s') →
                                                      existsWrappedFunctionSet
                                                        (fun t : wrappedFunctionSets =>
                                                          And (wrappedFilterContainsSet F t)
                                                            (wrappedPairSetLe (product t t) s'))))
                                                (cauchy_iff.{(max u_1 u_2)} wrapped convergence F)
                                                hF) (gen s C)
                          (UniformOnFun.gen_mem_uniformity.{u_1, u_2} α β s ambient
                                                𝔖 hs C
                            (And.left (valueUniformityContainsRelation C) (closed C)
                          (And.left (And (valueUniformityContainsRelation C) (closed C)) (le C U)
                            hC))))
                                            (fun V : wrappedFunctionSets =>
                                              fun hV :
                            And (wrappedFilterContainsSet F V) (wrappedPairSetLe (product V V) (gen
                              s C))
                                                =>
                                                Filter.mem_of_superset.{(max u_1 u_2)} wrapped F V
                                                  (setOf
                                                    (fun x : wrapped =>
                                                        (fun n : wrapped =>
                                                          ∀ x' : α,
                                                            (mem s x') →
                                                              valuePairSetContainsPair U
                                                                (makePair
                            (parallelCoercedUnwrapMap (coercedWrapMap g) x')
                            (parallelIdentityAfterUnwrapping n x'))) x))
                                                  (And.left (wrappedFilterContainsSet F V)
                                                    (wrappedPairSetLe (product V V) (gen s C)) hV)
                                                  (fun f : wrapped =>
                                                    fun hf : wrappedSetContainsFunction V f =>
                                                      fun x : α =>
                                                        fun hx : mem s x =>
                                                          have hx' : mem cover x :=
                                                            Iff.mpr (mem cover x)
                                                              (Exists.{(u_1 + 1)} sets
                                                                (fun t : sets =>
                            And (domainSetCollectionContains 𝔖 t) (mem t x)))
                                                              (Set.mem_sUnion.{u_1} α x 𝔖)
                                                              (Exists.intro.{(u_1 + 1)} sets
                                                                (fun t : sets =>
                            And (domainSetCollectionContains 𝔖 t) (mem t x)) s
                            (And.intro (domainSetCollectionContains 𝔖 s) (mem s x) hs
                                                                  hx));
                                                            have he :
                                                              Filter.Eventually.{(max u_1 u_2)}
                                                                wrapped
                                                                (fun f' : wrapped =>
                                                                  valueRelationContainsPair C
                            (makePair (parallelCoercedUnwrapMap f' x)
                            (parallelCoercedUnwrapMap f x))) F :=
                                                              Filter.mem_of_superset.{(max u_1 u_2)}
                                                                wrapped F V
                                                                (setOf
                                                                  (fun x' : wrapped =>
                                                                      (fun f' : wrapped =>
                                                                        valueRelationContainsPair C
                                                                          (makePair
                            (parallelCoercedUnwrapMap f' x)
                            (parallelCoercedUnwrapMap f x))) x'))
                            (And.left (wrappedFilterContainsSet F V)
                            (wrappedPairSetLe (product V V) (gen s C)) hV)
                                                                (fun f' : wrapped =>
                            fun hf' : wrappedSetContainsFunction V f' =>
                            And.right (wrappedFilterContainsSet F V)
                            (wrappedPairSetLe (product V V) (gen s C))
                            hV (makeWrappedFunctionPair f' f)
                                                                      (
                          Set.mk_mem_prod.{(max u_1 u_2), (max u_1 u_2)}
                                                                        wrapped wrapped f' f V V hf'
                                                                        hf) x hx);
                            And.right (And (valueUniformityContainsRelation C) (closed C))
                                                                (le C U) hC
                                                                (makePair
                            (parallelCoercedUnwrapMap (coercedWrapMap g) x)
                            (parallelIdentityAfterUnwrapping f x))
                                                                (
                          IsClosed.mem_of_tendsto.{u_2, (max u_1 u_2)}
                                                                  pair productTopology wrapped
                                                                  (makePair
                            (parallelCoercedUnwrapMap (coercedWrapMap g) x)
                            (parallelIdentityAfterUnwrapping f x)) C
                                                                  (fun c : wrapped =>
                            makePair (parallelCoercedUnwrapMap c x)
                            (parallelIdentityAfterUnwrapping f x)) F
                                                                  (And.left (nonemptyFilter F)
                            (wrappedPairFilterLe (wrappedFilterProduct F F)
                                                                      wrappedFunctionUniformity) hF)
                            (And.right (valueUniformityContainsRelation C) (closed C)
                                                                    (And.left
                            (And (valueUniformityContainsRelation C) (closed C))
                                                                      (le C U) hC))
                                                                  (
                          Filter.Tendsto.prodMk_nhds.{u_2, u_2, (max u_1 u_2)}
                                                                    β β ambientTopology
                                                                    ambientTopology wrapped (g x)
                            (parallelIdentityAfterUnwrapping f x) F
                                                                    (fun f' : wrapped =>
                                                                      parallelCoercedUnwrapMap f' x)
                            (fun _x : wrapped => parallelIdentityAfterUnwrapping f x)
                                                                    (hg x hx')
                                                                    (
                          tendsto_const_nhds.{u_2, (max u_1 u_2)}
                                                                      β ambientTopology wrapped
                            (parallelIdentityAfterUnwrapping f x) F)) he)))));
                          Eq.mp.{0} (wrappedFilterLe (map F) (wrappedTopologyNeighborhoods
                            (coercedWrapMap g)))
                            (wrappedFilterLe F (wrappedUniformTopologyNeighborhoods (coercedWrapMap
                              g)))
                            (congrArg.{(max (u_1 + 1) (u_2 + 1)), 1} wrappedFunctionFilters Prop
                              (map F) F
                            (fun l : wrappedFunctionFilters => wrappedFilterLe l
                              (wrappedTopologyNeighborhoods (coercedWrapMap g)))
                              (Filter.map_id.{(max u_1 u_2)} wrapped F)) hTendsto))))
end_theorem

end UniformOnFun
