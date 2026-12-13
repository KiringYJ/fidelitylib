/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.OnNeighborhoods
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Comparing families of uniform convergence

The comparison maps retain the topology and uniformity of each family. The direction
of the maps also determines where point evaluation is uniformly continuous.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_def computable
/-- The uniformity on `α →ᵤ[𝔖] β` is the same as the uniformity on `α →ᵤ β`,
provided that `Set.univ ∈ 𝔖`.

Here we formulate it as a `UniformEquiv`. -/
@[expose]
uniformEquivUniformFun.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let univSet := Set.univ.{u_1} α;
    let mem := Membership.mem.{u_1, u_1} sets sets' (Set.instMembership.{u_1} sets);
    (h : mem 𝔖 univSet)
    let onFunctions := UniformOnFun.{u_1, u_2} α β 𝔖;
    let uniformFunctions := UniformFun.{u_1, u_2} α β;
    let plain := α → β;
    let onSpace := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta 𝔖;
    let uniformSpace := UniformFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let fromOnEquiv := Equiv.{(max (u_2 + 1) (u_1 + 1)),
      (max (u_1 + 1) (u_2 + 1))} onFunctions plain;
    let fromOnLike := EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} fromOnEquiv onFunctions plain
      (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1))} onFunctions plain);
    let fromOn := DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} fromOnEquiv onFunctions (fun f : onFunctions => plain) fromOnLike
      (UniformOnFun.toFun.{u_1, u_2} α β 𝔖);
    let toOnEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} plain onFunctions;
    let toOnLike := EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} toOnEquiv plain onFunctions
      (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1))} plain onFunctions);
    let toOn := DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} toOnEquiv plain (fun f : plain => onFunctions) toOnLike
      (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖);
    let fromUniformEquiv := Equiv.{(max (u_2 + 1) (u_1 + 1)),
      (max (u_1 + 1) (u_2 + 1))} uniformFunctions plain;
    let fromUniformLike := EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} fromUniformEquiv uniformFunctions plain
      (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1))} uniformFunctions plain);
    let fromUniform := DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} fromUniformEquiv uniformFunctions (fun f : uniformFunctions
        => plain) fromUniformLike
      (UniformFun.toFun.{u_1, u_2} α β);
    let toUniformEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)),
      (max (u_2 + 1) (u_1 + 1))} plain uniformFunctions;
    let toUniformLike := EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} toUniformEquiv plain uniformFunctions
      (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1))} plain uniformFunctions);
    let toUniform := DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} toUniformEquiv plain (fun f : plain => uniformFunctions)
        toUniformLike
      (UniformFun.ofFun.{u_1, u_2} α β);
    let forward := fun f : onFunctions => toUniform (fromOn f);
    let backward := fun f : uniformFunctions => toOn (fromUniform f);
    let sourcePairs := Prod.{(max u_1 u_2), (max u_1 u_2)} onFunctions onFunctions;
    let targetPairs := Prod.{(max u_2 u_1), (max u_2 u_1)} uniformFunctions uniformFunctions;
    let fst := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} onFunctions onFunctions;
    let snd := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} onFunctions onFunctions;
    let forwardPair := fun fg : sourcePairs => Prod.mk.{(max u_1 u_2), (max u_1 u_2)}
      uniformFunctions uniformFunctions (forward (fst fg)) (forward (snd fg));
    let sourceEntourages := uniformity.{(max u_1 u_2)} onFunctions onSpace;
    let targetEntourages := uniformity.{(max u_2 u_1)} uniformFunctions uniformSpace;
    let valuePairs := Prod.{u_2, u_2} β β;
    let relations := Set.{u_2} valuePairs;
    let entails := Membership.mem.{u_2, u_2} relations (Filter.{u_2} valuePairs)
      (Filter.instMembership.{u_2} valuePairs) (uniformity.{u_2} β uniformBeta);
    let onGen := UniformOnFun.gen.{u_1, u_2} α β 𝔖 univSet;
    let uniformGen := UniformFun.gen.{u_1, u_2} α β;
    let sourceMember := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sourcePairs
      (Set.{(max u_1 u_2)} sourcePairs) (Set.instMembership.{(max u_1 u_2)} sourcePairs);
    let targetMember := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} targetPairs
      (Set.{(max u_1 u_2)} targetPairs) (Set.instMembership.{(max u_1 u_2)} targetPairs);
    let satisfies := fun U : relations => fun fg : sourcePairs =>
      targetMember (uniformGen U) (forwardPair fg);
    let tends := Filter.Tendsto.{(max u_1 u_2), (max u_1 u_2)} sourcePairs targetPairs forwardPair
      sourceEntourages targetEntourages;
    let basisCondition := ∀ U : relations, (entails U) →
      Filter.Eventually.{(max u_1 u_2)} sourcePairs (satisfies U) sourceEntourages;
    let continuity := Iff.mpr tends basisCondition
      (Filter.HasBasis.tendsto_right_iff.{(max u_1 u_2), (max u_1 u_2), (u_2 + 1)}
        sourcePairs targetPairs relations sourceEntourages targetEntourages entails uniformGen
        forwardPair (UniformFun.hasBasis_uniformity.{u_1, u_2} α β uniformBeta))
      (fun U : relations => fun hU : entails U =>
        Filter.mem_of_superset.{(max u_1 u_2)} sourcePairs sourceEntourages (onGen U)
          (Set.ofPred.{(max u_1 u_2)} sourcePairs (satisfies U))
          (UniformOnFun.gen_mem_uniformity.{u_1, u_2} α β univSet uniformBeta 𝔖 h U hU)
          (fun fg : sourcePairs => fun membership : sourceMember (onGen U) fg =>
            fun x : α => membership x (Set.mem_univ.{u_1} α x))); :
    UniformEquiv.{(max u_2 u_1), (max u_2 u_1)} onFunctions uniformFunctions onSpace uniformSpace :=
  UniformEquiv.mk.{(max u_1 u_2), (max u_1 u_2)} onFunctions uniformFunctions onSpace uniformSpace
    (Equiv.mk.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1)} onFunctions uniformFunctions
      forward backward (fun f : onFunctions => Eq.refl.{((max u_1 u_2) + 1)} onFunctions f)
      (fun f : uniformFunctions => Eq.refl.{((max u_1 u_2) + 1)} uniformFunctions f))
    continuity (UniformOnFun.uniformContinuous_ofUniformFun.{u_1, u_2} α β uniformBeta 𝔖)
end_def

explicit_theorem
/-- If `𝔖` and `𝔗` are families of sets in `α`, then the comparison map
`(α →ᵤ[𝔗] β) → (α →ᵤ[𝔖] β)` is uniformly continuous if every `s ∈ 𝔖` is contained in a finite
union of elements of `𝔗`.

With more API around `Order.Ideal`, this could be phrased in that language instead. -/
uniformContinuous_ofFun_toFun.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    (𝔗 : sets')
    let subsetOrder := Set.instLE.{u_1} α;
    let union := Set.sUnion.{u_1} α;
    let subsetOrder' := Set.instLE.{u_1} sets;
    let setMembership := Set.instMembership.{u_1} sets;
    let le := LE.le.{u_1} sets subsetOrder;
    let le' := LE.le.{u_1} sets' subsetOrder';
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    (h : ∀ s : sets,
           (mem 𝔖 s) →
             Exists.{(u_1 + 1)} sets'
               (fun T : sets' => And (le' T 𝔗) (And (Set.Finite.{u_1} sets T) (le s (union T)))))
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔗;
    let functions' := functionsOn 𝔖;
    let ofFun := UniformOnFun.ofFun.{u_1, u_2} α β 𝔖;
    let toFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔗;
    let equivalence :=
      Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} (α → β) functions';
    let equivalence' :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} (α → β) functions';
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let funLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence (α → β) functions' equivLike;
    let funLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence' functions (α → β) equivLike';
    let applyFun :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence (α → β) (fun _x : α → β => functions') funLike ofFun;
    let applyFun' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence' functions (fun _x : functions => α → β) funLike' toFun;
    let composite :=
      Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        functions (α → β) functions' applyFun applyFun';
    let compare := composite;
    let pairs := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let pair := Prod.mk.{(max u_1 u_2), (max u_1 u_2)} functions' functions';
    let fst := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} functions functions;
    let snd := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} functions functions;
    let comparePairs := fun fg : pairs => pair (compare (fst fg)) (compare (snd fg));
    let pairs' := Prod.{u_2, u_2} β β;
    let setMembership' := Set.instMembership.{u_1} α;
    let entourages := uniformity.{u_2} β uniformBeta;
    let sets'' := Set.{u_2} pairs';
    let gen := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let gen' := UniformOnFun.gen.{u_1, u_2} α β 𝔗;
    let filters := Filter.{u_2} pairs';
    let toFun' := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let functionUniformSpace := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let uniformFunctions := functionUniformSpace 𝔗;
    let uniformFunctions' := functionUniformSpace 𝔖;
    let mem' := Membership.mem.{u_1, u_1} α sets setMembership';
    let pairs'' := Prod.{(max u_1 u_2), (max u_1 u_2)} functions' functions';
    let pairs''' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions' functions';
    let equivalence'' :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions' (α → β);
    let fst' := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} functions' functions';
    let snd' := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} functions' functions';
    let equivLike'' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions' (α → β);
    let entourages' := uniformity.{(max u_2 u_1)} functions uniformFunctions;
    let entourages'' := uniformity.{(max u_1 u_2)} functions' uniformFunctions';
    let sets''' := Set.{(max u_1 u_2)} pairs'';
    let sets'''' := Set.{(max u_1 u_2)} pairs;
    let filters' := Filter.{(max u_1 u_2)} pairs''';
    let filters'' := Filter.{(max u_1 u_2)} pairs'';
    let filters''' := Filter.{(max u_1 u_2)} pairs;
    let setOf := Set.ofPred.{(max u_1 u_2)} pairs;
    let mem'' := Membership.mem.{u_2, u_2} pairs' sets'' (Set.instMembership.{u_2} pairs');
    let principal := Filter.principal.{(max u_1 u_2)} pairs''';
    let principal' := Filter.principal.{(max u_1 u_2)} pairs'';
    let setMembership'' := Set.instMembership.{(max u_1 u_2)} pairs'';
    let setMembership''' := Set.instMembership.{(max u_1 u_2)} pairs;
    let mem''' := Membership.mem.{u_2, u_2} sets'' filters (Filter.instMembership.{u_2} pairs');
    let congr := congrArg.{((max u_1 u_2) + 1), 1} filters'' Prop;
    let tendsto := Filter.Tendsto.{(max u_1 u_2), (max u_1 u_2)} pairs pairs'' comparePairs;
    let indexedInf :=
      iInf.{(max u_1 u_2), (u_1 + 1)} filters' sets (Filter.instInfSet.{(max u_1 u_2)} pairs''');
    let indexedInf' :=
      iInf.{(max u_1 u_2), (u_1 + 1)} filters'' sets (Filter.instInfSet.{(max u_1 u_2)} pairs'');
    let indexedInf'' :=
      iInf.{(max u_1 u_2), (u_2 + 1)} filters' sets'' (Filter.instInfSet.{(max u_1 u_2)} pairs''');
    let indexedInf''' :=
      iInf.{(max u_1 u_2), (u_2 + 1)} filters'' sets'' (Filter.instInfSet.{(max u_1 u_2)} pairs'');
    let funLike'' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence'' functions' (α → β) equivLike'';
    let tendstoInf :=
      Filter.tendsto_iInf.{(max u_1 u_2), (max u_1 u_2), (u_1 + 1)} pairs pairs'' sets comparePairs
        entourages';
    let mem'''' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pairs'' sets''' setMembership'';
    let mem''''' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pairs sets'''' setMembership''';
    let tendstoInf' :=
      Filter.tendsto_iInf.{(max u_1 u_2), (max u_1 u_2), (u_2 + 1)} pairs pairs'' sets''
        comparePairs entourages';
    let mem'''''' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sets'''' filters'''
        (Filter.instMembership.{(max u_1 u_2)} pairs);
    let applyFun'' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence'' functions' (fun _x : functions' => α → β) funLike'' toFun';
    let transportBack :=
      Eq.mpr.{0}
        (UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} functions functions' uniformFunctions
          uniformFunctions' composite)
        (tendsto entourages'
          (indexedInf
            (fun s : sets =>
              iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 s)
                (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                (fun _x : mem 𝔖 s =>
                  indexedInf''
                    (fun V : sets'' =>
                      iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                        (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                        (fun _x' : mem''' entourages V => principal (gen s V)))))));
    let backward :=
      Iff.mpr
        (tendsto entourages'
          (indexedInf'
            (fun i : sets =>
              iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 i)
                (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                (fun _x : mem 𝔖 i =>
                  indexedInf''
                    (fun V : sets'' =>
                      iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                        (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                        (fun _x' : mem''' entourages V => principal (gen i V)))))))
        (∀ i : sets,
          tendsto entourages'
            (iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 i) (Filter.instInfSet.{(max u_1 u_2)} pairs''')
              (fun _x : mem 𝔖 i =>
                indexedInf''
                  (fun V : sets'' =>
                    iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                      (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                      (fun _x' : mem''' entourages V => principal (gen i V)))))); :
    UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} functions functions' uniformFunctions
      uniformFunctions' composite :=
  transportBack
    (congr entourages''
      (indexedInf
        (fun s : sets =>
          iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 s) (Filter.instInfSet.{(max u_1 u_2)} pairs''')
            (fun _x : mem 𝔖 s =>
              indexedInf''
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem''' entourages V => principal (gen s V)))))) (tendsto entourages')
      (UniformOnFun.uniformity_eq.{u_1, u_2} α β uniformBeta 𝔖))
    (backward
      (tendstoInf
        (fun s : sets =>
          iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 s) (Filter.instInfSet.{(max u_1 u_2)} pairs''')
            (fun _x : mem 𝔖 s =>
              indexedInf''
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem''' entourages V => principal (gen s V))))))
      (fun S : sets =>
        Iff.mpr
          (tendsto entourages'
            (iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 S) (Filter.instInfSet.{(max u_1 u_2)} pairs'')
              (fun _x : mem 𝔖 S =>
                indexedInf''
                  (fun V : sets'' =>
                    iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                      (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                      (fun _x' : mem''' entourages V => principal (gen S V))))))
          (∀ _x : mem 𝔖 S,
            tendsto entourages'
              (indexedInf''
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem''' entourages V => principal (gen S V)))))
          (Filter.tendsto_iInf.{(max u_1 u_2), (max u_1 u_2), 0} pairs pairs'' (mem 𝔖 S)
            comparePairs entourages'
            (fun _x : mem 𝔖 S =>
              indexedInf''
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem''' entourages V => principal (gen S V)))))
          (fun hS : mem 𝔖 S =>
            Iff.mpr
              (tendsto entourages'
                (indexedInf'''
                  (fun i : sets'' =>
                    iInf.{(max u_1 u_2), 0} filters' (mem''' entourages i)
                      (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                      (fun _x : mem''' entourages i => principal (gen S i)))))
              (∀ i : sets'',
                tendsto entourages'
                  (iInf.{(max u_1 u_2), 0} filters' (mem''' entourages i)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x : mem''' entourages i => principal (gen S i))))
              (tendstoInf'
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem''' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x : mem''' entourages V => principal (gen S V))))
              (fun U : sets'' =>
                Iff.mpr
                  (tendsto entourages'
                    (iInf.{(max u_1 u_2), 0} filters'' (mem''' entourages U)
                      (Filter.instInfSet.{(max u_1 u_2)} pairs'')
                      (fun _x : mem''' entourages U => principal (gen S U))))
                  (∀ _x : mem''' entourages U, tendsto entourages' (principal (gen S U)))
                  (Filter.tendsto_iInf.{(max u_1 u_2), (max u_1 u_2), 0} pairs pairs''
                    (mem''' entourages U) comparePairs entourages'
                    (fun _x : mem''' entourages U => principal (gen S U)))
                  (fun hU : mem''' entourages U =>
                    Iff.mpr (tendsto entourages' (principal' (gen S U)))
                      (Filter.Eventually.{(max u_1 u_2)} pairs
                        (fun a : pairs => mem'''' (gen S U) (comparePairs a)) entourages')
                      (Filter.tendsto_principal.{(max u_1 u_2), (max u_1 u_2)} pairs pairs''
                        comparePairs entourages' (gen S U))
                      (Exists.elim.{(u_1 + 1)} sets'
                        (fun T : sets' =>
                          And (le' T 𝔗) (And (Set.Finite.{u_1} sets T) (le S (union T))))
                        (Filter.Eventually.{(max u_1 u_2)} pairs
                          (fun a : pairs => mem'''' (gen S U) (comparePairs a)) entourages')
                        (h S hS)
                        (fun T : sets' =>
                          fun hT : And (le' T 𝔗) (And (Set.Finite.{u_1} sets T) (le S (union T))) =>
                            Filter.mem_of_superset.{(max u_1 u_2)} pairs entourages'
                              (Set.iInter.{(max u_1 u_2), (u_1 + 1)} pairs sets
                                (fun i : sets =>
                                  Set.iInter.{(max u_1 u_2), 0} pairs (mem T i)
                                    (fun _x : mem T i => gen' i U)))
                              (setOf
                                (fun x : pairs =>
                                  (fun a : pairs => mem'''' (gen S U) (comparePairs a)) x))
                              (Iff.mpr
                                (mem'''''' entourages'
                                  (Set.iInter.{(max u_1 u_2), (u_1 + 1)} pairs sets
                                    (fun i : sets =>
                                      Set.iInter.{(max u_1 u_2), 0} pairs (mem T i)
                                        (fun _x : mem T i => gen' i U))))
                                (∀ i : sets, (mem T i) → mem'''''' entourages' (gen' i U))
                                (Filter.biInter_mem.{(max u_1 u_2), u_1} pairs entourages' sets
                                  (fun t : sets => gen' t U) T
                                  (And.left (Set.Finite.{u_1} sets T) (le S (union T))
                                    (And.right (le' T 𝔗)
                                      (And (Set.Finite.{u_1} sets T) (le S (union T))) hT)))
                                (fun t : sets =>
                                  fun ht : mem T t =>
                                    UniformOnFun.gen_mem_uniformity.{u_1, u_2} α β t uniformBeta 𝔗
                                      (And.left (le' T 𝔗)
                                        (And (Set.Finite.{u_1} sets T) (le S (union T))) hT t ht) U
                                      hU))
                              (fun x : pairs =>
                                fun hfg :
                                  mem'''''
                                    (Set.iInter.{(max u_1 u_2), (u_1 + 1)} pairs sets
                                      (fun i : sets =>
                                        Set.iInter.{(max u_1 u_2), 0} pairs (mem T i)
                                          (fun _x : mem T i => gen' i U))) x =>
                                  fun x' : α =>
                                    fun hx : mem' S x' =>
                                      Exists.elim.{(u_1 + 1)} sets
                                        (fun t : sets => And (mem T t) (mem' t x'))
                                        (mem'' U
                                          (Prod.mk.{u_2, u_2} β β
                                            (applyFun'' (fst' (comparePairs x)) x')
                                            (applyFun'' (snd' (comparePairs x)) x')))
                                        (Iff.mp (mem' (union T) x')
                                          (Exists.{(u_1 + 1)} sets
                                            (fun t : sets => And (mem T t) (mem' t x')))
                                          (Set.mem_sUnion.{u_1} α x' T)
                                          (And.right (Set.Finite.{u_1} sets T) (le S (union T))
                                            (And.right (le' T 𝔗)
                                              (And (Set.Finite.{u_1} sets T) (le S (union T))) hT)
                                            x' hx))
                                        (fun t : sets =>
                                          fun ht : And (mem T t) (mem' t x') =>
                                            Iff.mp
                                              (mem'''''
                                                (Set.iInter.{(max u_1 u_2), (u_1 + 1)} pairs sets
                                                  (fun i : sets =>
                                                    Set.iInter.{(max u_1 u_2), 0} pairs (mem T i)
                                                      (fun _x : mem T i => gen' i U))) x)
                                              (∀ i : sets, ∀ _x : mem T i, mem''''' (gen' i U) x)
                                              (Set.mem_iInter₂.{(max u_1 u_2), (u_1 + 1), 0} pairs
                                                sets (mem T) x
                                                (fun i : sets => fun _x : mem T i => gen' i U)) hfg
                                              t (And.left (mem T t) (mem' t x') ht) x'
                                              (And.right (mem T t) (mem' t x') ht))))))))))
end_theorem

explicit_theorem
/-- A specialized version of `UniformOnFun.uniformContinuous_ofFun_toFun` for convenience. -/
uniformContinuous_ofFun_toFun_of_subset.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    (𝔗 : sets')
    let subsetOrder := Set.instLE.{u_1} sets;
    let le := LE.le.{u_1} sets' subsetOrder;
    (h : le 𝔖 𝔗)
    let subsetOrder' := Set.instLE.{u_1} α;
    let union := Set.sUnion.{u_1} α;
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔗;
    let functions' := functionsOn 𝔖;
    let setMembership := Set.instMembership.{u_1} sets;
    let singleton := Set.instSingletonSet.{u_1} sets;
    let le' := LE.le.{u_1} sets subsetOrder';
    let functionUniformSpace := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let equivalence :=
      Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} (α → β) functions';
    let equivalence' :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} (α → β) functions';
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let funLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence (α → β) functions' equivLike;
    let funLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence' functions (α → β) equivLike';
    let applyFun :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence (α → β) (fun _x : α → β => functions') funLike
        (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖);
    let applyFun' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence' functions (fun _x : functions => α → β) funLike'
        (UniformOnFun.toFun.{u_1, u_2} α β 𝔗);
    let composite :=
      Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        functions (α → β) functions' applyFun applyFun'; :
    UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} functions functions' (functionUniformSpace 𝔗)
      (functionUniformSpace 𝔖) composite :=
  UniformOnFun.uniformContinuous_ofFun_toFun.{u_1, u_2} α β uniformBeta 𝔖 𝔗
    (fun S : sets =>
      fun hS : mem 𝔖 S =>
        Exists.intro.{(u_1 + 1)} sets'
          (fun T : sets' => And (le T 𝔗) (And (Set.Finite.{u_1} sets T) (le' S (union T))))
          (Singleton.singleton.{u_1, u_1} sets sets' singleton S)
          (And.intro (le (Singleton.singleton.{u_1, u_1} sets sets' singleton S) 𝔗)
            (And (Set.Finite.{u_1} sets (Singleton.singleton.{u_1, u_1} sets sets' singleton S))
              (le' S (union (Singleton.singleton.{u_1, u_1} sets sets' singleton S))))
            (Iff.mpr (le (Singleton.singleton.{u_1, u_1} sets sets' singleton S) 𝔗) (mem 𝔗 S)
              (Set.singleton_subset_iff.{u_1} sets S 𝔗) (h S hS))
            (And.intro
              (Set.Finite.{u_1} sets (Singleton.singleton.{u_1, u_1} sets sets' singleton S))
              (le' S (union (Singleton.singleton.{u_1, u_1} sets sets' singleton S)))
              (Set.finite_singleton.{u_1} sets S)
              (fun x : α =>
                fun hx : Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α) S x =>
                  Set.mem_sUnion_of_mem.{u_1} α x S
                    (Singleton.singleton.{u_1, u_1} sets sets' singleton S) hx
                    (Set.mem_singleton.{u_1} sets S)))))
end_theorem

explicit_theorem
/-- A specialized version of `UniformOnFun.uniformContinuous_ofFun_toFun` for convenience. -/
uniformContinuous_ofFun_toFun_of_mem.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    (s : sets)
    let setMembership := Set.instMembership.{u_1} sets;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    (h : mem 𝔖 s)
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    let singleton := Set.instSingletonSet.{u_1} sets;
    let functionUniformSpace := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let functions' := functionsOn (Singleton.singleton.{u_1, u_1} sets sets' singleton s);
    let ofFun :=
      UniformOnFun.ofFun.{u_1, u_2} α β (Singleton.singleton.{u_1, u_1} sets sets' singleton s);
    let uniformFunctions :=
      functionUniformSpace (Singleton.singleton.{u_1, u_1} sets sets' singleton s);
    let equivalence' :=
      Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} (α → β) functions';
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} (α → β) functions';
    let backward :=
      Iff.mpr
        (LE.le.{u_1} sets' (Set.instLE.{u_1} sets)
          (Singleton.singleton.{u_1, u_1} sets sets' singleton s) 𝔖) (mem 𝔖 s);
    let funLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (α → β) equivLike;
    let applyFun :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (fun _x : functions => α → β) funLike
        (UniformOnFun.toFun.{u_1, u_2} α β 𝔖);
    let funLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence' (α → β) functions' equivLike';
    let applyFun' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence' (α → β) (fun _x : α → β => functions') funLike' ofFun;
    let composite :=
      Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        functions (α → β) functions' applyFun' applyFun; :
    UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} functions functions' (functionUniformSpace 𝔖)
      uniformFunctions composite :=
  UniformOnFun.uniformContinuous_ofFun_toFun_of_subset.{u_1, u_2} α β uniformBeta
    (Singleton.singleton.{u_1, u_1} sets sets' singleton s) 𝔖
    (backward (Set.singleton_subset_iff.{u_1} sets s 𝔖) h)
end_theorem

explicit_theorem
/-- If `u₁ ≤ u₂` and `𝔖₂ ⊆ 𝔖₁`, the uniform structure of `𝔖₁`-convergence for `u₁` is finer
than the pullback of the uniform structure of `𝔖₂`-convergence for `u₂` along the comparison map. -/
protected mono.{u_1, u_3} {α : Type u_1}
    {γ : Type u_3}
    ⦃u₁ : UniformSpace.{u_3} γ⦄
    ⦃u₂ : UniformSpace.{u_3} γ⦄
    let le :=
      LE.le.{u_3} (UniformSpace.{u_3} γ)
        (Preorder.toLE.{u_3} (UniformSpace.{u_3} γ)
          (PartialOrder.toPreorder.{u_3} (UniformSpace.{u_3} γ)
            (instPartialOrderUniformSpace.{u_3} γ)));
    (hu : le u₁ u₂)
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    ⦃𝔖₁ : sets'⦄
    ⦃𝔖₂ : sets'⦄
    (h𝔖 : LE.le.{u_1} sets' (Set.instLE.{u_1} sets) 𝔖₂ 𝔖₁)
    let members := Set.Elem.{u_1} α;
    let leftFunctions := UniformOnFun.{u_1, u_3} α γ 𝔖₁;
    let rightFunctions := UniformOnFun.{u_1, u_3} α γ 𝔖₂;
    let leftUniformities := UniformSpace.{(max u_3 u_1)} leftFunctions;
    let rightUniformities := UniformSpace.{(max u_1 u_3)} rightFunctions;
    let leftSpace := UniformOnFun.uniformSpace.{u_1, u_3} α γ u₁ 𝔖₁;
    let rightSpace := UniformOnFun.uniformSpace.{u_1, u_3} α γ u₂ 𝔖₂;
    let leftLattice := instCompleteLatticeUniformSpace.{(max u_1 u_3)} leftFunctions;
    let leftInfSet := instInfSetUniformSpace.{(max u_1 u_3)} leftFunctions;
    let rightInfSet := instInfSetUniformSpace.{(max u_1 u_3)} rightFunctions;
    let leLeft := LE.le.{(max u_1 u_3)} leftUniformities
      (Preorder.toLE.{(max u_1 u_3)} leftUniformities
        (PartialOrder.toPreorder.{(max u_1 u_3)} leftUniformities
          (instPartialOrderUniformSpace.{(max u_1 u_3)} leftFunctions)));
    let familyMember := Membership.mem.{u_1, u_1} sets sets' (Set.instMembership.{u_1} sets);
    let pointMember := Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α);
    let inLeft := familyMember 𝔖₁;
    let inRight := familyMember 𝔖₂;
    let leftEquiv :=
      Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))} leftFunctions (α → γ);
    let rightEquiv :=
      Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))} rightFunctions (α → γ);
    let fromEquiv :=
      Equiv.{(max (u_1 + 1) (u_3 + 1)), (max (u_3 + 1) (u_1 + 1))} (α → γ) rightFunctions;
    let leftLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1)),
      (max (u_1 + 1) (u_3 + 1))} leftEquiv leftFunctions (α → γ)
      (Equiv.instEquivLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
        leftFunctions (α → γ));
    let rightLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1)),
      (max (u_1 + 1) (u_3 + 1))} rightEquiv rightFunctions (α → γ)
      (Equiv.instEquivLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
        rightFunctions (α → γ));
    let fromLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1)),
      (max (u_1 + 1) (u_3 + 1))} fromEquiv (α → γ) rightFunctions
      (Equiv.instEquivLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
        (α → γ) rightFunctions);
    let applyLeft := DFunLike.coe.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1)),
      (max (u_1 + 1) (u_3 + 1))} leftEquiv leftFunctions (fun f : leftFunctions => α → γ) leftLike
      (UniformOnFun.toFun.{u_1, u_3} α γ 𝔖₁);
    let applyRight := DFunLike.coe.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1)),
      (max (u_1 + 1) (u_3 + 1))} rightEquiv rightFunctions (fun f : rightFunctions => α → γ)
      rightLike (UniformOnFun.toFun.{u_1, u_3} α γ 𝔖₂);
    let ofFun := DFunLike.coe.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1)),
      (max (u_1 + 1) (u_3 + 1))} fromEquiv (α → γ) (fun f : α → γ => rightFunctions) fromLike
      (UniformOnFun.ofFun.{u_1, u_3} α γ 𝔖₂);
    let compare := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_3 + 1)),
      ((max u_1 u_3) + 1)} leftFunctions (α → γ) rightFunctions ofFun applyLeft;
    let pullback := UniformSpace.comap.{(max u_1 u_3), (max u_1 u_3)} leftFunctions rightFunctions
      compare;
    let restricted := fun S : sets => UniformFun.{u_1, u_3} (members S) γ;
    let leftRestrict := fun S : sets => fun f : leftFunctions => fun x : members S =>
      applyLeft f (Subtype.val.{(u_1 + 1)} α (pointMember S) x);
    let rightRestrict := fun S : sets => fun f : rightFunctions => fun x : members S =>
      applyRight f (Subtype.val.{(u_1 + 1)} α (pointMember S) x);
    let atSpace := fun S : sets => UniformFun.uniformSpace.{u_1, u_3} (members S) γ;
    let leftLift := fun S : sets => UniformSpace.comap.{(max u_1 u_3), (max u_1 u_3)}
      leftFunctions (restricted S) (leftRestrict S);
    let rightLift := fun S : sets => UniformSpace.comap.{(max u_1 u_3), (max u_1 u_3)}
      rightFunctions (restricted S) (rightRestrict S) (atSpace S u₂);
    let leftPieces := fun S : sets => fun hS : inLeft S => leftLift S (atSpace S u₁);
    let rightPieces := fun S : sets => fun hS : inRight S => pullback (rightLift S);
    let rightForSet := fun S : sets =>
      iInf.{(max u_1 u_3), 0} rightUniformities (inRight S) rightInfSet
        (fun hS : inRight S => rightLift S);
    let mappedForSet := fun S : sets =>
      iInf.{(max u_1 u_3), 0} leftUniformities (inRight S) leftInfSet (rightPieces S);
    let infLeft := iInf.{(max u_1 u_3), (u_1 + 1)} leftUniformities sets leftInfSet;
    let mappedSpace := infLeft mappedForSet;
    let pullbackInf := Eq.trans.{((max u_1 u_3) + 1)} leftUniformities
      (pullback rightSpace) (infLeft (fun S : sets => pullback (rightForSet S))) mappedSpace
      (UniformSpace.comap_iInf.{(u_1 + 1), (max u_1 u_3), (max u_1 u_3)} sets leftFunctions
        rightFunctions rightForSet compare)
      (iInf_congr.{(max u_1 u_3), (u_1 + 1)} leftUniformities sets leftInfSet
        (fun S : sets => pullback (rightForSet S)) mappedForSet
        (fun S : sets => UniformSpace.comap_iInf.{0, (max u_1 u_3), (max u_1 u_3)}
          (inRight S) leftFunctions rightFunctions (fun hS : inRight S => rightLift S) compare)); :
    leLeft leftSpace (pullback rightSpace) :=
  Eq.mpr.{0} (leLeft leftSpace (pullback rightSpace)) (leLeft leftSpace mappedSpace)
    (congrArg.{((max u_1 u_3) + 1), 1} leftUniformities Prop (pullback rightSpace)
      mappedSpace (leLeft leftSpace) pullbackInf)
    (le_iInf₂.{(max u_1 u_3), (u_1 + 1), 0} leftUniformities sets inRight leftLattice
      leftSpace rightPieces (fun S : sets => fun hS : inRight S =>
        iInf₂_le_of_le.{(max u_1 u_3), (u_1 + 1), 0} leftUniformities sets inLeft leftLattice
          (pullback (rightLift S)) leftPieces S (h𝔖 S hS)
          (Eq.mp.{0} (leLeft (leftLift S (atSpace S u₁)) (leftLift S (atSpace S u₂)))
            (leLeft (leftLift S (atSpace S u₁)) (pullback (rightLift S)))
            (congrArg.{((max u_1 u_3) + 1), 1} leftUniformities Prop (leftLift S (atSpace S u₂))
              (pullback (rightLift S)) (leLeft (leftLift S (atSpace S u₁)))
              (UniformSpace.comap_comap.{(max u_1 u_3), (max u_1 u_3), (max u_1 u_3)}
                leftFunctions rightFunctions (restricted S) (atSpace S u₂) compare
                  (rightRestrict S)))
            (UniformSpace.comap_mono.{(max u_1 u_3), (max u_1 u_3)} leftFunctions (restricted S)
              (leftRestrict S) (atSpace S u₁) (atSpace S u₂)
              (UniformFun.mono.{u_1, u_3} (members S) γ u₁ u₂ hu)))))
end_theorem

explicit_theorem
/-- If `x : α` is in some `S ∈ 𝔖`, then evaluation at `x` is uniformly continuous on
`α →ᵤ[𝔖] β`. -/
uniformContinuous_eval_of_mem.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    let sets := Set.{u_1} α;
    {s : sets}
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    {x : α}
    let setMembership := Set.instMembership.{u_1} α;
    let mem := Membership.mem.{u_1, u_1} α sets setMembership;
    (hxs : mem s x)
    let mem' := Membership.mem.{u_1, u_1} sets sets' (Set.instMembership.{u_1} sets);
    (hs : mem' 𝔖 s)
    let members := Set.Elem.{u_1} α;
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    let toFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let functions' := UniformFun.{u_1, u_2} (members s) β;
    let functionUniformSpace := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let uniformFunctions := functionUniformSpace 𝔖;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let equivalence' :=
      Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} ((members s) → β) functions';
    let functions'' := UniformFun.{u_1, u_2} (Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) β;
    let plainToFun :=
      UniformFun.toFun.{u_1, u_2} (Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) β;
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} ((members s) → β)
        functions';
    let functionUniformSpace' :=
      UniformFun.uniformSpace.{u_1, u_2} (Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) β;
    let uniformFunctions' := functionUniformSpace' uniformBeta;
    let equivalence'' :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions''
        ((Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) → β);
    let equivLike'' :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} functions''
        ((Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) → β);
    let funLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (α → β) equivLike;
    let evaluate :=
      Function.eval.{(u_1 + 1), (u_2 + 1)} (Subtype.{(u_1 + 1)} α (fun x' : α => mem s x'))
        (fun _x : Subtype.{(u_1 + 1)} α (fun x' : α => mem s x') => β)
        (Subtype.mk.{(u_1 + 1)} α (fun x' : α => mem s x') x hxs);
    let funLike' :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1))}
        equivalence' ((members s) → β) functions' equivLike';
    let applyFun :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (fun _x : functions => α → β) funLike toFun;
    let applyFun' :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equivalence' ((members s) → β) (fun _x : (members s) → β => functions') funLike'
        (UniformFun.ofFun.{u_1, u_2} (members s) β);
    let composite :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (u_2 + 1)} functions
        (∀ _x : α, β) β (Function.eval.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β) x) applyFun;
    let composite' :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
        functions (∀ _x : α, β) ((members s) → β)
        (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) s) applyFun;
    let funLike'' :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1))}
        equivalence'' functions'' ((Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) → β)
          equivLike'';
    let composite'' :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_2 + 1) (u_1 + 1)), ((max u_2 u_1) + 1)} functions
        ((members s) → β) functions' applyFun' composite';
    let applyFun'' :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equivalence'' functions''
        (fun _x : functions'' => (Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) → β) funLike''
        plainToFun;
    let composite''' :=
      Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (u_2 + 1)} functions''
        ((Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) → β) β evaluate applyFun''; :
    UniformContinuous.{(max u_1 u_2), u_2} functions β uniformFunctions uniformBeta composite :=
  UniformContinuous.comp.{(max u_1 u_2), (max u_1 u_2), u_2} functions functions'' β
    uniformFunctions uniformFunctions' uniformBeta composite''' composite''
    (UniformFun.uniformContinuous_eval.{u_1, u_2} (Subtype.{(u_1 + 1)} α (fun x' : α => mem s x')) β
      uniformBeta (Subtype.mk.{(u_1 + 1)} α (fun x' : α => mem s x') x hxs))
    (UniformOnFun.uniformContinuous_restrict.{u_1, u_2} α β s uniformBeta 𝔖 hs)
end_theorem

explicit_theorem
uniformContinuous_eval_of_mem_sUnion.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    {x : α}
    let union := Set.sUnion.{u_1} α;
    let setMembership := Set.instMembership.{u_1} α;
    let mem := Membership.mem.{u_1, u_1} α sets setMembership;
    (hx : mem (union 𝔖) x)
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    let toFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let setMembership' := Set.instMembership.{u_1} sets;
    let functionUniformSpace := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let uniformFunctions := functionUniformSpace 𝔖;
    let evaluate := Function.eval.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β) x;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let mem' := Membership.mem.{u_1, u_1} sets sets' setMembership';
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let forward :=
      Iff.mp (mem (union 𝔖) x) (Exists.{(u_1 + 1)} sets (fun t : sets => And (mem' 𝔖 t) (mem t x)));
    let funLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (α → β) equivLike;
    let applyFun :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (fun _x : functions => α → β) funLike toFun;
    let composite :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (u_2 + 1)} functions
        (∀ _x : α, β) β evaluate applyFun; :
    UniformContinuous.{(max u_1 u_2), u_2} functions β uniformFunctions uniformBeta composite :=
  Exists.elim.{(u_1 + 1)} sets (fun t : sets => And (mem' 𝔖 t) (mem t x))
    (UniformContinuous.{(max u_1 u_2), u_2} functions β uniformFunctions uniformBeta composite)
    (forward (Set.mem_sUnion.{u_1} α x 𝔖) hx)
    (fun S : sets =>
      fun hS : And (mem' 𝔖 S) (mem S x) =>
        UniformOnFun.uniformContinuous_eval_of_mem.{u_1, u_2} α β S uniformBeta 𝔖 x
          (And.right (mem' 𝔖 S) (mem S x) hS) (And.left (mem' 𝔖 S) (mem S x) hS))
end_theorem

explicit_theorem
uniformContinuous_eval.{u_1, u_2} {α : Type u_1}
    {β : Type u_2}
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    {𝔖 : Set.{u_1} sets}
    let univSet := Set.univ.{u_1} α;
    let union := Set.sUnion.{u_1} α;
    let eq := Eq.{(u_1 + 1)} sets;
    (h : eq (union 𝔖) univSet)
    (x : α)
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let funLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (α → β) equivLike;
    let applyFun :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (fun _x : functions => α → β) funLike
        (UniformOnFun.toFun.{u_1, u_2} α β 𝔖);
    let composite :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (u_2 + 1)} functions
        (∀ _x : α, β) β (Function.eval.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β) x) applyFun; :
    UniformContinuous.{(max u_1 u_2), u_2} functions β
      (UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta 𝔖) uniformBeta composite :=
  UniformOnFun.uniformContinuous_eval_of_mem_sUnion.{u_1, u_2} α β uniformBeta 𝔖 x
    (Eq.rec.{0, (u_1 + 1)} sets univSet
      (fun x' : sets =>
        fun _x : eq univSet x' => Membership.mem.{u_1,
          u_1} α sets (Set.instMembership.{u_1} α) x' x)
      (Set.mem_univ.{u_1} α x) (union 𝔖) (Eq.symm.{(u_1 + 1)} sets (union 𝔖) univSet h))
end_theorem

end UniformOnFun
