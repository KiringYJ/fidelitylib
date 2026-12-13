/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.OnBasis
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Uniformity and neighborhood formulas for arbitrary families

The infimum descriptions do not require the family to be directed or nonempty.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_theorem
/-- A version of `UniformOnFun.hasBasis_uniformity_of_basis`
with weaker conclusion and weaker assumptions.

We make no assumptions about the set `𝔖`
but conclude only that the uniformity is equal to some indexed infimum. -/
protected uniformity_eq_of_basis.{u_1, u_2, u_5} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    {ι : Sort u_5}
    {p : ι → Prop}
    let pairs := Prod.{u_2, u_2} β β;
    let sets'' := Set.{u_2} pairs;
    {V : ι → sets''}
    (h : Filter.HasBasis.{u_2, u_5} pairs ι (uniformity.{u_2} β uniformBeta) p V)
    let members := Set.Elem.{u_1} α;
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    let toFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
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
        equivalence functions (fun _x : functions => α → β) funLike toFun;
    let restriction :=
      fun S : sets =>
          Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
            (max (u_1 + 1) (u_2 + 1))}
          functions (α → β) (UniformFun.{u_1, u_2} (members S) β)
          (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) applyFun;
    let spaces :=
      fun S : sets =>
        UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} functions
          (UniformFun.{u_1, u_2} (members S) β) (restriction S)
          (UniformFun.uniformSpace.{u_1, u_2} (members S) β uniformBeta);
    let gen := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let setMembership := Set.instMembership.{u_1} sets;
    let infOfUniformities := instInfSetUniformSpace.{(max u_1 u_2)} functions;
    let pairs' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let pairs'' := Prod.{(max u_1 u_2), (max u_1 u_2)} functions functions;
    let equivalence' :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let entourages :=
      uniformity.{(max u_2 u_1)} functions (UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta 𝔖);
    let sets''' := Set.{(max u_2 u_1)} pairs';
    let filters := Filter.{(max u_2 u_1)} pairs';
    let filters' := Filter.{(max u_1 u_2)} pairs';
    let filters'' := Filter.{(max u_1 u_2)} pairs'';
    let principal := Filter.principal.{(max u_1 u_2)} pairs';
    let principal' := Filter.principal.{(max u_1 u_2)} pairs'';
    let eq := Eq.{(max (u_1 + 1) (u_2 + 1))} filters;
    let symm := Eq.symm.{(max (u_1 + 1) (u_2 + 1))} sets''';
    let trans := Eq.trans.{(max (u_1 + 1) (u_2 + 1))} filters'';
    let indexedInf :=
      iInf.{(max u_1 u_2), (u_1 + 1)} (UniformSpace.{(max u_1 u_2)} functions) sets
        infOfUniformities;
    let indexedInf' :=
      iInf.{(max u_1 u_2), u_5} filters' ι (Filter.instInfSet.{(max u_1 u_2)} pairs');
    let indexedInf'' :=
      iInf.{(max u_1 u_2), u_5} filters'' ι (Filter.instInfSet.{(max u_1 u_2)} pairs'');
    let indexedInf''' :=
      iInf.{(max u_1 u_2), (u_1 + 1)} filters' sets (Filter.instInfSet.{(max u_1 u_2)} pairs');
    let indexedInf'''' :=
      iInf.{(max u_1 u_2), (u_1 + 1)} filters'' sets (Filter.instInfSet.{(max u_1 u_2)} pairs'');
    let funLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence' functions (α → β) equivLike';
    let entourages' :=
      uniformity.{(max u_1 u_2)} functions
        (indexedInf
          (fun S : sets =>
            iInf.{(max u_1 u_2), 0} (UniformSpace.{(max u_1 u_2)} functions) (mem 𝔖 S)
              infOfUniformities (fun _x : mem 𝔖 S => spaces S)));
    let applyFun' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence' functions (fun _x'' : functions => α → β) funLike' toFun;
    let congrInf :=
      iInf_congr.{(max u_1 u_2), (u_1 + 1)} filters'' sets
        (Filter.instInfSet.{(max u_1 u_2)} pairs'')
        (fun i : sets =>
          uniformity.{(max u_1 u_2)} functions
            (iInf.{(max u_1 u_2), 0} (UniformSpace.{(max u_1 u_2)} functions) (mem 𝔖 i)
              infOfUniformities (fun _x : mem 𝔖 i => spaces i))); :
    eq entourages
      (indexedInf'''
        (fun s : sets =>
          iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 s) (Filter.instInfSet.{(max u_1 u_2)} pairs')
            (fun _x : mem 𝔖 s =>
              indexedInf'
                (fun i : ι =>
                  iInf.{(max u_1 u_2), 0} filters' (p i) (Filter.instInfSet.{(max u_1 u_2)} pairs')
                    (fun _x' : p i => principal (gen s (V i))))))) :=
  trans entourages'
    (indexedInf''''
      (fun i : sets =>
        uniformity.{(max u_1 u_2)} functions
          (iInf.{(max u_1 u_2), 0} (UniformSpace.{(max u_1 u_2)} functions) (mem 𝔖 i)
            infOfUniformities (fun _x : mem 𝔖 i => spaces i))))
    (indexedInf''''
      (fun i : sets =>
        iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 i) (Filter.instInfSet.{(max u_1 u_2)} pairs'')
          (fun _x : mem 𝔖 i =>
            indexedInf''
              (fun i' : ι =>
                iInf.{(max u_1 u_2), 0} filters'' (p i') (Filter.instInfSet.{(max u_1 u_2)} pairs'')
                  (fun _x' : p i' => principal' (gen i (V i')))))))
    (iInf_uniformity.{(max u_1 u_2), (u_1 + 1)} functions sets
      (fun S : sets =>
        iInf.{(max u_1 u_2), 0} (UniformSpace.{(max u_1 u_2)} functions) (mem 𝔖 S) infOfUniformities
          (fun _x : mem 𝔖 S => spaces S)))
    (congrInf
      (fun S : sets =>
        iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 S) (Filter.instInfSet.{(max u_1 u_2)} pairs'')
          (fun _x : mem 𝔖 S =>
            indexedInf''
              (fun i : ι =>
                iInf.{(max u_1 u_2), 0} filters'' (p i) (Filter.instInfSet.{(max u_1 u_2)} pairs'')
                  (fun _x' : p i => principal' (gen S (V i))))))
      (fun S : sets =>
        trans
          (uniformity.{(max u_1 u_2)} functions
            (iInf.{(max u_1 u_2), 0} (UniformSpace.{(max u_1 u_2)} functions) (mem 𝔖 S)
              infOfUniformities (fun _x : mem 𝔖 S => spaces S)))
          (iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 S) (Filter.instInfSet.{(max u_1 u_2)} pairs'')
            (fun _x : mem 𝔖 S => uniformity.{(max u_1 u_2)} functions (spaces S)))
          (iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 S) (Filter.instInfSet.{(max u_1 u_2)} pairs'')
            (fun _x : mem 𝔖 S =>
              indexedInf''
                (fun i : ι =>
                  iInf.{(max u_1 u_2), 0} filters'' (p i)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs'')
                    (fun _x' : p i => principal' (gen S (V i))))))
          (iInf_uniformity.{(max u_1 u_2), 0} functions (mem 𝔖 S) (fun _x : mem 𝔖 S => spaces S))
          (iInf_congr.{(max u_1 u_2), 0} filters'' (mem 𝔖 S)
            (Filter.instInfSet.{(max u_1 u_2)} pairs'')
            (fun _x : mem 𝔖 S => uniformity.{(max u_1 u_2)} functions (spaces S))
            (fun _x : mem 𝔖 S =>
              indexedInf''
                (fun i : ι =>
                  iInf.{(max u_1 u_2), 0} filters'' (p i)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs'')
                    (fun _x' : p i => principal' (gen S (V i)))))
            (fun _x : mem 𝔖 S =>
              Filter.HasBasis.eq_biInf.{(max u_1 u_2), u_5} pairs'' ι
                (Filter.comap.{(max u_1 u_2), (max u_1 u_2)} pairs''
                  (Prod.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} (members S) β)
                    (UniformFun.{u_1, u_2} (members S) β))
                  (Prod.map.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} functions
                    (UniformFun.{u_1, u_2} (members S) β) functions
                    (UniformFun.{u_1, u_2} (members S) β) (restriction S) (restriction S))
                  (uniformity.{(max u_2 u_1)} (UniformFun.{u_1, u_2} (members S) β)
                    (UniformFun.uniformSpace.{u_1, u_2} (members S) β uniformBeta))) p
                (fun i : ι => gen S (V i))
                (Filter.HasBasis.congr.{(max u_1 u_2), u_5} pairs'' ι
                  (Filter.comap.{(max u_1 u_2), (max u_1 u_2)} pairs''
                    (Prod.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} (members S) β)
                      (UniformFun.{u_1, u_2} (members S) β))
                    (Prod.map.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} functions
                      (UniformFun.{u_1, u_2} (members S) β) functions
                      (UniformFun.{u_1, u_2} (members S) β) (restriction S) (restriction S))
                    (uniformity.{(max u_2 u_1)} (UniformFun.{u_1, u_2} (members S) β)
                      (UniformFun.uniformSpace.{u_1, u_2} (members S) β uniformBeta))) p
                  (fun i : ι =>
                    Set.preimage.{(max u_1 u_2), (max u_1 u_2)} pairs''
                      (Prod.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} (members S) β)
                        (UniformFun.{u_1, u_2} (members S) β))
                      (Prod.map.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2), (max u_1 u_2)}
                        functions (UniformFun.{u_1, u_2} (members S) β) functions
                        (UniformFun.{u_1, u_2} (members S) β) (restriction S) (restriction S))
                      (Function.comp.{u_5, (u_2 + 1), (max (u_1 + 1) (u_2 + 1))} ι sets''
                        (Set.{(max u_1 u_2)}
                          (Prod.{(max u_2 u_1), (max u_2 u_1)} (UniformFun.{u_1, u_2} (members S) β)
                            (UniformFun.{u_1, u_2} (members S) β)))
                        (UniformFun.gen.{u_1, u_2} (members S) β) V i))
                  (Filter.HasBasis.comap.{(max u_1 u_2), (max u_1 u_2), u_5}
                    (Prod.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} (members S) β)
                      (UniformFun.{u_1, u_2} (members S) β)) pairs'' ι
                    (uniformity.{(max u_2 u_1)} (UniformFun.{u_1, u_2} (members S) β)
                      (UniformFun.uniformSpace.{u_1, u_2} (members S) β uniformBeta)) p
                    (Function.comp.{u_5, (u_2 + 1), (max (u_1 + 1) (u_2 + 1))} ι sets''
                      (Set.{(max u_1 u_2)}
                        (Prod.{(max u_2 u_1), (max u_2 u_1)} (UniformFun.{u_1, u_2} (members S) β)
                          (UniformFun.{u_1, u_2} (members S) β)))
                      (UniformFun.gen.{u_1, u_2} (members S) β) V)
                    (Prod.map.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} functions
                      (UniformFun.{u_1, u_2} (members S) β) functions
                      (UniformFun.{u_1, u_2} (members S) β) (restriction S) (restriction S))
                    (UniformFun.hasBasis_uniformity_of_basis.{u_1, u_2, u_5} (members S) β
                      uniformBeta ι p V h)) p (fun i : ι => gen S (V i))
                  (fun x : ι => Iff.rfl (p x))
                  (fun i : ι =>
                    fun _x' : p i =>
                      symm (gen S (V i))
                        (Set.preimage.{(max u_1 u_2), (max u_1 u_2)} pairs''
                          (Prod.{(max u_1 u_2), (max u_1 u_2)} (∀ _x'' : members S, β)
                            (∀ _x'' : members S, β))
                          (Prod.map.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2), (max u_1 u_2)}
                            functions (∀ _x'' : members S, β) functions (∀ _x'' : members S, β)
                            (
                              Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)),
                                ((max u_1 u_2) + 1)}
                              functions (∀ _x'' : α, β) (∀ _x'' : members S, β)
                              (Set.domRestrict.{u_1, u_2} α (fun _x'' : α => β) S) applyFun')
                            (
                              Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)),
                                ((max u_1 u_2) + 1)}
                              functions (∀ _x'' : α, β) (∀ _x'' : members S, β)
                              (Set.domRestrict.{u_1, u_2} α (fun _x'' : α => β) S) applyFun'))
                          (UniformFun.gen.{u_1, u_2} (members S) β (V i)))
                        (UniformOnFun.gen_eq_preimage_restrict.{u_1, u_2} α β 𝔖 S (V i))))))))
end_theorem

explicit_theorem protected
uniformity_eq.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let pairs := Prod.{u_2, u_2} β β;
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    let entourages := uniformity.{u_2} β uniformBeta;
    let sets'' := Set.{u_2} pairs;
    let filters := Filter.{u_2} pairs;
    let setMembership := Set.instMembership.{u_1} sets;
    let pairs' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let entourages' :=
      uniformity.{(max u_2 u_1)} functions (UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta 𝔖);
    let filters' := Filter.{(max u_2 u_1)} pairs';
    let filters'' := Filter.{(max u_1 u_2)} pairs';
    let principal := Filter.principal.{(max u_1 u_2)} pairs';
    let mem' := Membership.mem.{u_2, u_2} sets'' filters (Filter.instMembership.{u_2} pairs);
    let eq := Eq.{(max (u_1 + 1) (u_2 + 1))} filters';
    let indexedInf :=
      iInf.{(max u_1 u_2), (u_1 + 1)} filters'' sets (Filter.instInfSet.{(max u_1 u_2)} pairs');
    let indexedInf' :=
      iInf.{(max u_1 u_2), (u_2 + 1)} filters'' sets'' (Filter.instInfSet.{(max u_1 u_2)} pairs'); :
    eq entourages'
      (indexedInf
        (fun s : sets =>
          iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 s) (Filter.instInfSet.{(max u_1 u_2)} pairs')
            (fun _x : mem 𝔖 s =>
              indexedInf'
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters'' (mem' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs')
                    (fun _x' : mem' entourages V =>
                      principal (UniformOnFun.gen.{u_1, u_2} α β 𝔖 s V)))))) :=
  UniformOnFun.uniformity_eq_of_basis.{u_1, u_2, (u_2 + 1)} α β uniformBeta 𝔖 sets''
    (mem' entourages) (fun V : sets'' => V) (Filter.basis_sets.{u_2} pairs entourages)
end_theorem

explicit_theorem protected
gen_mem_uniformity.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    let sets := Set.{u_1} α;
    {s : sets}
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let setMembership := Set.instMembership.{u_1} sets;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    (hs : mem 𝔖 s)
    let pairs := Prod.{u_2, u_2} β β;
    let sets'' := Set.{u_2} pairs;
    {V : sets''}
    let entourages := uniformity.{u_2} β uniformBeta;
    let filters := Filter.{u_2} pairs;
    let mem' := Membership.mem.{u_2, u_2} sets'' filters (Filter.instMembership.{u_2} pairs);
    (hV : mem' entourages V)
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    let gen := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let genOn := gen s;
    let functionUniformSpace := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let uniformFunctions := functionUniformSpace 𝔖;
    let pairs' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let entourages' := uniformity.{(max u_2 u_1)} functions uniformFunctions;
    let sets''' := Set.{(max u_2 u_1)} pairs';
    let filters' := Filter.{(max u_2 u_1)} pairs';
    let filters'' := Filter.{(max u_1 u_2)} pairs';
    let principal := Filter.principal.{(max u_1 u_2)} pairs';
    let congr := congrArg.{((max u_1 u_2) + 1), 1} filters' Prop;
    let indexedInf :=
      iInf.{(max u_1 u_2), (u_1 + 1)} filters'' sets (Filter.instInfSet.{(max u_1 u_2)} pairs');
    let indexedInf' :=
      iInf.{(max u_1 u_2), (u_2 + 1)} filters'' sets'' (Filter.instInfSet.{(max u_1 u_2)} pairs');
    let mem'' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sets''' filters'
        (Filter.instMembership.{(max u_1 u_2)} pairs');
    let transportBack :=
      Eq.mpr.{0} (mem'' entourages' (genOn V))
        (mem''
          (indexedInf
            (fun s' : sets =>
              iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 s')
                (Filter.instInfSet.{(max u_1 u_2)} pairs')
                (fun _x : mem 𝔖 s' =>
                  indexedInf'
                    (fun V' : sets'' =>
                      iInf.{(max u_1 u_2), 0} filters'' (mem' entourages V')
                        (Filter.instInfSet.{(max u_1 u_2)} pairs')
                        (fun _x' : mem' entourages V' => principal (gen s' V')))))) (genOn V)); :
    mem'' entourages' (genOn V) :=
  transportBack
    (congr entourages'
      (indexedInf
        (fun s' : sets =>
          iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 s') (Filter.instInfSet.{(max u_1 u_2)} pairs')
            (fun _x : mem 𝔖 s' =>
              indexedInf'
                (fun V' : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters'' (mem' entourages V')
                    (Filter.instInfSet.{(max u_1 u_2)} pairs')
                    (fun _x' : mem' entourages V' => principal (gen s' V'))))))
      (fun F : filters' => mem'' F (genOn V))
      (UniformOnFun.uniformity_eq.{u_1, u_2} α β uniformBeta 𝔖))
    (Filter.mem_iInf_of_mem.{(max u_1 u_2), (u_1 + 1)} pairs' sets
      (fun s' : sets =>
        iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 s') (Filter.instInfSet.{(max u_1 u_2)} pairs')
          (fun _x : mem 𝔖 s' =>
            indexedInf'
              (fun V' : sets'' =>
                iInf.{(max u_1 u_2), 0} filters'' (mem' entourages V')
                  (Filter.instInfSet.{(max u_1 u_2)} pairs')
                  (fun _x' : mem' entourages V' => principal (gen s' V'))))) s (genOn V)
      (Filter.mem_iInf_of_mem.{(max u_1 u_2), 0} pairs' (mem 𝔖 s)
        (fun _x : mem 𝔖 s =>
          indexedInf'
            (fun V' : sets'' =>
              iInf.{(max u_1 u_2), 0} filters'' (mem' entourages V')
                (Filter.instInfSet.{(max u_1 u_2)} pairs')
                (fun _x' : mem' entourages V' => principal (genOn V')))) hs (genOn V)
        (Filter.mem_iInf_of_mem.{(max u_1 u_2), (u_2 + 1)} pairs' sets''
          (fun V' : sets'' =>
            iInf.{(max u_1 u_2), 0} filters'' (mem' entourages V')
              (Filter.instInfSet.{(max u_1 u_2)} pairs')
              (fun _x : mem' entourages V' => principal (genOn V'))) V (genOn V)
          (Filter.mem_iInf_of_mem.{(max u_1 u_2), 0} pairs' (mem' entourages V)
            (fun _x : mem' entourages V => principal (genOn V)) hV (genOn V)
            (Filter.mem_principal_self.{(max u_1 u_2)} pairs' (genOn V))))))
end_theorem

explicit_theorem
/-- A version of `UniformOnFun.hasBasis_nhds_of_basis`
with weaker conclusion and weaker assumptions.

We make no assumptions about the set `𝔖`
but conclude only that the neighbourhoods filter is equal to some indexed infimum. -/
protected nhds_eq_of_basis.{u_1, u_2, u_5} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    {ι : Sort u_5}
    {p : ι → Prop}
    let pairs := Prod.{u_2, u_2} β β;
    let sets'' := Set.{u_2} pairs;
    {V : ι → sets''}
    (h : Filter.HasBasis.{u_2, u_5} pairs ι (uniformity.{u_2} β uniformBeta) p V)
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    (f : functions)
    let functionPairs := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let filters := Filter.{(max u_1 u_2)} functions;
    let pairFilters := Filter.{(max u_1 u_2)} functionPairs;
    let infFilters := Filter.instInfSet.{(max u_1 u_2)} functions;
    let infPairFilters := Filter.instInfSet.{(max u_1 u_2)} functionPairs;
    let uniformFunctions := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta 𝔖;
    let entourages := uniformity.{(max u_2 u_1)} functions uniformFunctions;
    let neighborhood := nhds.{(max u_1 u_2)} functions
      (UniformOnFun.topologicalSpace.{u_1, u_2} α β uniformBeta 𝔖) f;
    let pairWithF := Prod.mk.{(max u_1 u_2), (max u_1 u_2)} functions functions f;
    let comapFilter := Filter.comap.{(max u_1 u_2),
      (max u_1 u_2)} functions functionPairs pairWithF;
    let gen := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let pairPrincipal := Filter.principal.{(max u_1 u_2)} functionPairs;
    let principal := Filter.principal.{(max u_1 u_2)} functions;
    let inFamily := Membership.mem.{u_1, u_1} sets sets' (Set.instMembership.{u_1} sets) 𝔖;
    let inSet := Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α);
    let inRelation := Membership.mem.{u_2, u_2} pairs sets'' (Set.instMembership.{u_2} pairs);
    let valuePair := Prod.mk.{u_2, u_2} β β;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let funLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
      (max (u_1 + 1) (u_2 + 1))} equivalence functions (α → β) equivLike;
    let applyFun := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
      (max (u_1 + 1) (u_2 + 1))} equivalence functions (fun _g : functions => α → β) funLike
      (UniformOnFun.toFun.{u_1, u_2} α β 𝔖);
    let leaf := fun S : sets => fun i : ι => principal (Set.ofPred.{(max u_1 u_2)} functions
      (fun g : functions => ∀ x : α, (inSet S x) → inRelation (V i) (valuePair (applyFun f x)
        (applyFun g x))));
    let pairLeaf := fun S : sets => fun i : ι => pairPrincipal (gen S (V i));
    let infSets := iInf.{(max u_1 u_2), (u_1 + 1)} filters sets infFilters;
    let infIndices := iInf.{(max u_1 u_2), u_5} filters ι infFilters;
    let infProofs := fun P : Prop => iInf.{(max u_1 u_2), 0} filters P infFilters;
    let pairInfSets := iInf.{(max u_1 u_2), (u_1 + 1)} pairFilters sets infPairFilters;
    let pairInfIndices := iInf.{(max u_1 u_2), u_5} pairFilters ι infPairFilters;
    let pairInfProofs := fun P : Prop => iInf.{(max u_1 u_2), 0} pairFilters P infPairFilters;
    let choices := fun S : sets => fun i : ι => infProofs (p i) (fun hi : p i => leaf S i);
    let pairChoices := fun S : sets => fun i : ι =>
      pairInfProofs (p i) (fun hi : p i => pairLeaf S i);
    let indices := fun S : sets => infIndices (choices S);
    let pairIndices := fun S : sets => pairInfIndices (pairChoices S);
    let bySet := fun S : sets => infProofs (inFamily S) (fun hS : inFamily S => indices S);
    let pairBySet := fun S : sets =>
      pairInfProofs (inFamily S) (fun hS : inFamily S => pairIndices S);
    let target := infSets bySet;
    let pairTarget := pairInfSets pairBySet;
    let eq := Eq.{(max (u_1 + 1) (u_2 + 1))} filters;
    let trans := Eq.trans.{(max (u_1 + 1) (u_2 + 1))} filters;
    let comapConstant := fun P : Prop => fun F : pairFilters => fun G : filters =>
      fun hFG : eq (comapFilter F) G =>
        trans (comapFilter (pairInfProofs P (fun hp : P => F)))
          (infProofs P (fun hp : P => comapFilter F)) (infProofs P (fun hp : P => G))
          (Filter.comap_iInf.{(max u_1 u_2), (max u_1 u_2), 0} functions functionPairs P
            pairWithF (fun hp : P => F))
          (iInf_congr.{(max u_1 u_2), 0} filters P infFilters (fun hp : P => comapFilter F)
            (fun hp : P => G) (fun hp : P => hFG));
    let comapIndices := fun S : sets =>
      trans (comapFilter (pairIndices S))
        (infIndices (fun i : ι => comapFilter (pairChoices S i))) (indices S)
        (Filter.comap_iInf.{(max u_1 u_2), (max u_1 u_2), u_5} functions functionPairs ι pairWithF
          (pairChoices S))
        (iInf_congr.{(max u_1 u_2), u_5} filters ι infFilters
          (fun i : ι => comapFilter (pairChoices S i)) (choices S)
          (fun i : ι => comapConstant (p i) (pairLeaf S i) (leaf S i)
            (Filter.comap_principal.{(max u_1 u_2), (max u_1 u_2)} functions functionPairs pairWithF
              (gen S (V i))))); :
    eq neighborhood
      (infSets (fun S : sets =>
        iInf.{(max u_1 u_2), 0} filters (inFamily S) infFilters (fun hS : inFamily S =>
          infIndices (fun i : ι => iInf.{(max u_1 u_2), 0} filters (p i) infFilters
            (fun hi : p i => principal (Set.ofPred.{(max u_1 u_2)} functions
              (fun g : functions => ∀ x : α, (inSet S x) → inRelation (V i)
                (valuePair (applyFun f x) (applyFun g x))))))))) :=
  trans neighborhood (comapFilter entourages) target
    (nhds_eq_comap_uniformity.{(max u_1 u_2)} functions uniformFunctions f)
    (trans (comapFilter entourages) (comapFilter pairTarget) target
      (congrArg.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} pairFilters filters
        entourages pairTarget comapFilter
        (UniformOnFun.uniformity_eq_of_basis.{u_1, u_2, u_5} α β uniformBeta 𝔖 ι p V h))
      (trans (comapFilter pairTarget) (infSets (fun S : sets => comapFilter (pairBySet S))) target
        (Filter.comap_iInf.{(max u_1 u_2), (max u_1 u_2), (u_1 + 1)} functions functionPairs sets
          pairWithF pairBySet)
        (iInf_congr.{(max u_1 u_2), (u_1 + 1)} filters sets infFilters
          (fun S : sets => comapFilter (pairBySet S)) bySet
          (fun S : sets =>
            comapConstant (inFamily S) (pairIndices S) (indices S) (comapIndices S)))))
end_theorem

explicit_theorem protected
nhds_eq.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    (f : functions)
    let pairs := Prod.{u_2, u_2} β β;
    let entourages := uniformity.{u_2} β uniformBeta;
    let sets'' := Set.{u_2} pairs;
    let filters := Filter.{u_2} pairs;
    let toFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let setMembership := Set.instMembership.{u_1} sets;
    let filters' := Filter.{(max u_1 u_2)} functions;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let neighborhoods :=
      nhds.{(max u_1 u_2)} functions (UniformOnFun.topologicalSpace.{u_1, u_2} α β uniformBeta 𝔖);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let mem' := Membership.mem.{u_2, u_2} pairs sets'' (Set.instMembership.{u_2} pairs);
    let mem'' := Membership.mem.{u_2, u_2} sets'' filters (Filter.instMembership.{u_2} pairs);
    let indexedInf :=
      iInf.{(max u_1 u_2), (u_1 + 1)} filters' sets (Filter.instInfSet.{(max u_1 u_2)} functions);
    let indexedInf' :=
      iInf.{(max u_1 u_2), (u_2 + 1)} filters' sets'' (Filter.instInfSet.{(max u_1 u_2)} functions);
    let funLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (α → β) equivLike;
    let applyFun :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (fun _x''' : functions => α → β) funLike toFun; :
    Eq.{(max (u_1 + 1) (u_2 + 1))} filters' (neighborhoods f)
      (indexedInf
        (fun s : sets =>
          iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 s) (Filter.instInfSet.{(max u_1 u_2)} functions)
            (fun _x : mem 𝔖 s =>
              indexedInf'
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem'' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} functions)
                    (fun _x' : mem'' entourages V =>
                      Filter.principal.{(max u_1 u_2)} functions
                        (Set.ofPred.{(max u_1 u_2)} functions
                          (fun g : functions =>
                            ∀ x : α,
                              (Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α) s x) →
                                mem' V (Prod.mk.{u_2,
                                  u_2} β β (applyFun f x) (applyFun g x))))))))) :=
  UniformOnFun.nhds_eq_of_basis.{u_1, u_2, (u_2 + 1)} α β uniformBeta 𝔖 sets''
    (fun s : sets'' => mem'' entourages s) (id.{(u_2 + 1)} sets'')
    (Filter.basis_sets.{u_2} pairs entourages) f
end_theorem

explicit_theorem protected
gen_mem_nhds.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    let sets := Set.{u_1} α;
    {s : sets}
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions := functionsOn 𝔖;
    (f : functions)
    let mem := Membership.mem.{u_1, u_1} sets sets' (Set.instMembership.{u_1} sets);
    (hs : mem 𝔖 s)
    let pairs := Prod.{u_2, u_2} β β;
    let sets'' := Set.{u_2} pairs;
    {V : sets''}
    let mem' :=
      Membership.mem.{u_2, u_2} sets'' (Filter.{u_2} pairs) (Filter.instMembership.{u_2} pairs);
    (hV : mem' (uniformity.{u_2} β uniformBeta) V)
    let pair := Prod.mk.{u_2, u_2} β β;
    let setMembership := Set.instMembership.{u_1} α;
    let toFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let setMembership' := Set.instMembership.{u_2} pairs;
    let sets''' := Set.{(max u_1 u_2)} functions;
    let functionUniformSpace := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let filters := Filter.{(max u_1 u_2)} functions;
    let uniformFunctions := functionUniformSpace 𝔖;
    let topology := UniformOnFun.topologicalSpace.{u_1, u_2} α β uniformBeta 𝔖;
    let setOf := Set.ofPred.{(max u_1 u_2)} functions;
    let mem'' := Membership.mem.{u_1, u_1} α sets setMembership;
    let pairs' := Prod.{(max u_1 u_2), (max u_1 u_2)} functions functions;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let pair' := Prod.mk.{(max u_1 u_2), (max u_1 u_2)} functions functions;
    let neighborhoods := nhds.{(max u_1 u_2)} functions topology;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let entourages := uniformity.{(max u_1 u_2)} functions uniformFunctions;
    let entourages' := uniformity.{(max u_2 u_1)} functions uniformFunctions;
    let mem''' := Membership.mem.{u_2, u_2} pairs sets'' setMembership';
    let mem'''' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sets''' filters
        (Filter.instMembership.{(max u_1 u_2)} functions);
    let comapFilter := Filter.comap.{(max u_1 u_2), (max u_1 u_2)} functions pairs' (pair' f);
    let funLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (α → β) equivLike;
    let applyFun :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence functions (fun _x' : functions => α → β) funLike toFun;
    let transportBack :=
      Eq.mpr.{0}
        (mem'''' (neighborhoods f)
          (setOf
            (fun g : functions =>
              ∀ x : α, (mem'' s x) → mem''' V (pair (applyFun f x) (applyFun g x)))))
        (mem'''' (comapFilter entourages)
          (setOf
            (fun g : functions =>
              ∀ x : α, (mem'' s x) → mem''' V (pair (applyFun f x) (applyFun g x))))); :
    mem'''' (neighborhoods f)
      (setOf
        (fun g : functions => ∀ x : α,
          (mem'' s x) → mem''' V (pair (applyFun f x) (applyFun g x)))) :=
  transportBack
    (congrArg.{((max u_1 u_2) + 1), 1} filters Prop (neighborhoods f) (comapFilter entourages)
      (fun F : filters =>
        mem'''' F
          (setOf
            (fun g : functions =>
              ∀ x : α, (mem'' s x) → mem''' V (pair (applyFun f x) (applyFun g x)))))
      (nhds_eq_comap_uniformity.{(max u_1 u_2)} functions uniformFunctions f))
    (Filter.preimage_mem_comap.{(max u_1 u_2), (max u_1 u_2)} functions pairs' entourages' (pair' f)
      (UniformOnFun.gen.{u_1, u_2} α β 𝔖 s V)
      (UniformOnFun.gen_mem_uniformity.{u_1, u_2} α β s uniformBeta 𝔖 hs V hV))
end_theorem

explicit_theorem
uniformContinuous_ofUniformFun.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let functions := UniformFun.{u_1, u_2} α β;
    let functionsOn := UniformOnFun.{u_1, u_2} α β;
    let functions' := functionsOn 𝔖;
    let plainToFun := UniformFun.toFun.{u_1, u_2} α β;
    let ofFun := UniformOnFun.ofFun.{u_1, u_2} α β 𝔖;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let equivalence' :=
      Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} (α → β) functions';
    let equivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} functions (α → β);
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} (α → β) functions';
    let funLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1))}
        equivalence functions (α → β) equivLike;
    let funLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))}
        equivalence' (α → β) functions' equivLike';
    let applyFun :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equivalence functions (fun _x : functions => α → β) funLike plainToFun;
    let applyFun' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equivalence' (α → β) (fun _x : α → β => functions') funLike' ofFun;
    let compare := fun f : functions => applyFun' (applyFun f);
    let pairs := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let pair := Prod.mk.{(max u_1 u_2), (max u_1 u_2)} functions' functions';
    let comparePairs :=
      fun fg : pairs =>
        pair (compare (Prod.fst.{(max u_1 u_2), (max u_1 u_2)} functions functions fg))
          (compare (Prod.snd.{(max u_1 u_2), (max u_1 u_2)} functions functions fg));
    let pairs' := Prod.{u_2, u_2} β β;
    let gen := UniformFun.gen.{u_1, u_2} α β;
    let entourages := uniformity.{u_2} β uniformBeta;
    let sets'' := Set.{u_2} pairs';
    let gen' := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let filters := Filter.{u_2} pairs';
    let functionUniformSpace := UniformFun.uniformSpace.{u_1, u_2} α β;
    let setMembership := Set.instMembership.{u_1} sets;
    let uniformFunctions := functionUniformSpace uniformBeta;
    let functionUniformSpace' := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let uniformFunctions' := functionUniformSpace' 𝔖;
    let pairs'' := Prod.{(max u_1 u_2), (max u_1 u_2)} functions' functions';
    let pairs''' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions' functions';
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let entourages' := uniformity.{(max u_2 u_1)} functions uniformFunctions;
    let sets''' := Set.{(max u_1 u_2)} pairs;
    let entourages'' := uniformity.{(max u_1 u_2)} functions' uniformFunctions';
    let setOf := Set.ofPred.{(max u_1 u_2)} pairs;
    let sets'''' := Set.{(max u_1 u_2)} pairs'';
    let filters' := Filter.{(max u_1 u_2)} pairs''';
    let filters'' := Filter.{(max u_1 u_2)} pairs'';
    let setMembership' := Set.instMembership.{(max u_1 u_2)} pairs;
    let principal := Filter.principal.{(max u_1 u_2)} pairs''';
    let principal' := Filter.principal.{(max u_1 u_2)} pairs'';
    let setMembership'' := Set.instMembership.{(max u_1 u_2)} pairs'';
    let mem' := Membership.mem.{u_2, u_2} sets'' filters (Filter.instMembership.{u_2} pairs');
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
    let mem'' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pairs sets''' setMembership';
    let tendstoInf :=
      Filter.tendsto_iInf.{(max u_1 u_2), (max u_1 u_2), (u_1 + 1)} pairs pairs'' sets comparePairs
        entourages';
    let mem''' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pairs'' sets'''' setMembership'';
    let tendstoInf' :=
      Filter.tendsto_iInf.{(max u_1 u_2), (max u_1 u_2), (u_2 + 1)} pairs pairs'' sets''
        comparePairs entourages';
    let transportBack :=
      Eq.mpr.{0}
        (UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} functions functions' uniformFunctions
          uniformFunctions' (fun f : functions => applyFun' (applyFun f)))
        (tendsto entourages'
          (indexedInf
            (fun s : sets =>
              iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 s)
                (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                (fun _x : mem 𝔖 s =>
                  indexedInf''
                    (fun V : sets'' =>
                      iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                        (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                        (fun _x' : mem' entourages V => principal (gen' s V)))))));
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
                      iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                        (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                        (fun _x' : mem' entourages V => principal (gen' i V)))))))
        (∀ i : sets,
          tendsto entourages'
            (iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 i) (Filter.instInfSet.{(max u_1 u_2)} pairs''')
              (fun _x : mem 𝔖 i =>
                indexedInf''
                  (fun V : sets'' =>
                    iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                      (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                      (fun _x' : mem' entourages V => principal (gen' i V)))))); :
    UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} functions functions' uniformFunctions
      uniformFunctions' (fun f : functions => applyFun' (applyFun f)) :=
  transportBack
    (congr entourages''
      (indexedInf
        (fun s : sets =>
          iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 s) (Filter.instInfSet.{(max u_1 u_2)} pairs''')
            (fun _x : mem 𝔖 s =>
              indexedInf''
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem' entourages V => principal (gen' s V)))))) (tendsto entourages')
      (UniformOnFun.uniformity_eq.{u_1, u_2} α β uniformBeta 𝔖))
    (backward
      (tendstoInf
        (fun s : sets =>
          iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 s) (Filter.instInfSet.{(max u_1 u_2)} pairs''')
            (fun _x : mem 𝔖 s =>
              indexedInf''
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem' entourages V => principal (gen' s V))))))
      (fun S : sets =>
        Iff.mpr
          (tendsto entourages'
            (iInf.{(max u_1 u_2), 0} filters'' (mem 𝔖 S) (Filter.instInfSet.{(max u_1 u_2)} pairs'')
              (fun _x : mem 𝔖 S =>
                indexedInf''
                  (fun V : sets'' =>
                    iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                      (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                      (fun _x' : mem' entourages V => principal (gen' S V))))))
          (∀ _x : mem 𝔖 S,
            tendsto entourages'
              (indexedInf''
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem' entourages V => principal (gen' S V)))))
          (Filter.tendsto_iInf.{(max u_1 u_2), (max u_1 u_2), 0} pairs pairs'' (mem 𝔖 S)
            comparePairs entourages'
            (fun _x : mem 𝔖 S =>
              indexedInf''
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem' entourages V => principal (gen' S V)))))
          (fun _x : mem 𝔖 S =>
            Iff.mpr
              (tendsto entourages'
                (indexedInf'''
                  (fun i : sets'' =>
                    iInf.{(max u_1 u_2), 0} filters' (mem' entourages i)
                      (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                      (fun _x' : mem' entourages i => principal (gen' S i)))))
              (∀ i : sets'',
                tendsto entourages'
                  (iInf.{(max u_1 u_2), 0} filters' (mem' entourages i)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem' entourages i => principal (gen' S i))))
              (tendstoInf'
                (fun V : sets'' =>
                  iInf.{(max u_1 u_2), 0} filters' (mem' entourages V)
                    (Filter.instInfSet.{(max u_1 u_2)} pairs''')
                    (fun _x' : mem' entourages V => principal (gen' S V))))
              (fun U : sets'' =>
                Iff.mpr
                  (tendsto entourages'
                    (iInf.{(max u_1 u_2), 0} filters'' (mem' entourages U)
                      (Filter.instInfSet.{(max u_1 u_2)} pairs'')
                      (fun _x' : mem' entourages U => principal (gen' S U))))
                  (∀ _x' : mem' entourages U, tendsto entourages' (principal (gen' S U)))
                  (Filter.tendsto_iInf.{(max u_1 u_2), (max u_1 u_2), 0} pairs pairs''
                    (mem' entourages U) comparePairs entourages'
                    (fun _x' : mem' entourages U => principal (gen' S U)))
                  (fun hU : mem' entourages U =>
                    Iff.mpr (tendsto entourages' (principal' (gen' S U)))
                      (Filter.Eventually.{(max u_1 u_2)} pairs
                        (fun a : pairs => mem''' (gen' S U) (comparePairs a)) entourages')
                      (Filter.tendsto_principal.{(max u_1 u_2), (max u_1 u_2)} pairs pairs''
                        comparePairs entourages' (gen' S U))
                      (Filter.mem_of_superset.{(max u_1 u_2)} pairs entourages' (gen U)
                        (setOf
                          (fun x : pairs => (fun a : pairs => mem''' (gen' S U) (comparePairs
                            a)) x))
                        (Filter.HasBasis.mem_of_mem.{(max u_1 u_2), (u_2 + 1)} pairs sets''
                          entourages' (fun x : sets'' => mem' entourages x) gen U
                          (UniformFun.hasBasis_uniformity.{u_1, u_2} α β uniformBeta) hU)
                        (fun x : pairs =>
                          fun hfg : mem'' (gen U) x =>
                            fun x' : α =>
                              fun _x' :
                                Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α) S x'
                                => hfg x')))))))
end_theorem

end UniformOnFun
