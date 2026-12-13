/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.Functions
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Bases for uniform convergence

The generating relations test an entourage at every argument. The Galois connection
for the associated filter gives the order properties of the uniform structure.
-/

@[expose] public section

noncomputable section

namespace UniformFun

explicit_def computable
/-- Basis sets for the uniformity of uniform convergence: `gen α β V` is the set of pairs `(f, g)`
of functions `α →ᵤ β` such that `∀ x, (f x, g x) ∈ V`. -/
@[expose] protected gen.{u_1, u_2} (α : Type u_1) (β : Type u_2)
    let pair := Prod.{u_2, u_2} β β;
    let sets := Set.{u_2} pair;
    (V : sets)
    let wrapped := UniformFun.{u_1, u_2} α β;
    let pair' := Prod.{(max u_2 u_1), (max u_2 u_1)} wrapped wrapped;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} wrapped (α → β);
    let sets' := Set.{(max u_2 u_1)} pair';
    let setOf := Set.ofPred.{(max u_1 u_2)} pair';
    let mem := Membership.mem.{u_2, u_2} pair sets (Set.instMembership.{u_2} pair);
    let funLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max
        (u_2 + 1) (u_1 + 1))}
        equiv wrapped (α → β) equivLike;
    let toFun :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equiv wrapped (fun _x : wrapped => α → β) funLike;
    let toFun' := toFun (UniformFun.toFun.{u_1, u_2} α β); :
    sets' :=
  setOf
    (fun uv : pair' =>
      ∀ x : α,
        mem V
          (Prod.mk.{u_2, u_2} β β
            (toFun' (Prod.fst.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped uv) x)
            (toFun' (Prod.snd.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped uv) x)))
end_def

explicit_theorem
/-- If `𝓕` is a filter on `β × β`, then the set of all `UniformFun.gen α β V` for
`V ∈ 𝓕` is a filter basis on `(α →ᵤ β) × (α →ᵤ β)`. This will only be applied to `𝓕 = 𝓤 β` when
`β` is equipped with a `UniformSpace` structure, but it is useful to define it for any filter in
order to be able to state that it has a lower adjoint (see `UniformFun.gc`). -/
protected isBasis_gen.{u_1, u_2} (α : Type u_1) (β : Type u_2)
    let pair := Prod.{u_2, u_2} β β;
    let filters := Filter.{u_2} pair;
    (𝓑 : filters)
    let makePair := Prod.mk.{u_2, u_2} β β;
    let wrapped := UniformFun.{u_1, u_2} α β;
    let gen := UniformFun.gen.{u_1, u_2} α β;
    let sets := Set.{u_2} pair;
    let setInter := Set.instInter.{u_2} pair;
    let setMembership := Set.instMembership.{u_2} pair;
    let filterMembership := Filter.instMembership.{u_2} pair;
    let pair' := Prod.{(max u_2 u_1), (max u_2 u_1)} wrapped wrapped;
    let inter := Inter.inter.{u_2} sets setInter;
    let first := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let second := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} wrapped (α → β);
    let sets' := Set.{(max u_1 u_2)} pair';
    let setOrder := Set.instLE.{(max u_1 u_2)} pair';
    let setInter' := Set.instInter.{(max u_1 u_2)} pair';
    let setMembership' := Set.instMembership.{(max u_1 u_2)} pair';
    let mem := Membership.mem.{u_2, u_2} pair sets setMembership;
    let mem' := Membership.mem.{u_2, u_2} sets filters filterMembership;
    let le := LE.le.{(max u_1 u_2)} sets' setOrder;
    let inter' := Inter.inter.{(max u_1 u_2)} sets' setInter';
    let funLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max
        (u_2 + 1) (u_1 + 1))}
        equiv wrapped (α → β) equivLike;
    let mem'' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pair' sets' setMembership';
    let toFun :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equiv wrapped (fun _x : wrapped => α → β) funLike;
    let toFun' := toFun (UniformFun.toFun.{u_1, u_2} α β); :
    Filter.IsBasis.{(max u_1 u_2), (u_2 + 1)} pair' sets (fun V : sets => mem' 𝓑 V) gen :=
  Filter.IsBasis.mk.{(max u_1 u_2), (u_2 + 1)} pair' sets (fun V : sets => mem' 𝓑 V) gen
    (Exists.intro.{(u_2 + 1)} sets (fun i : sets => mem' 𝓑 i) (Set.univ.{u_2} pair)
      (Filter.univ_mem.{u_2} pair 𝓑))
    (fun U : sets =>
      fun V : sets =>
        fun hU : mem' 𝓑 U =>
          fun hV : mem' 𝓑 V =>
            Exists.intro.{(u_2 + 1)} sets
              (fun k : sets => And (mem' 𝓑 k) (le (gen k) (inter' (gen U) (gen V)))) (inter U V)
              (And.intro (mem' 𝓑 (inter U V)) (le (gen (inter U V)) (inter' (gen U) (gen V)))
                (Filter.inter_mem.{u_2} pair 𝓑 U V hU hV)
                (fun x : pair' =>
                  fun huv : mem'' (gen (inter U V)) x =>
                    And.intro (mem'' (gen U) x) (mem'' (gen V) x)
                      (fun x' : α =>
                        And.left (mem U (makePair (toFun' (first x) x') (toFun' (second x) x')))
                          (mem V (makePair (toFun' (first x) x') (toFun' (second x) x'))) (huv x'))
                      (fun x' : α =>
                        And.right (mem U (makePair (toFun' (first x) x') (toFun' (second x) x')))
                          (mem V (makePair (toFun' (first x) x') (toFun' (second x) x')))
                            (huv x')))))
end_theorem

explicit_def computable
/-- For `𝓕 : Filter (β × β)`, this is the set of all `UniformFun.gen α β V` for
`V ∈ 𝓕` as a bundled `FilterBasis` over `(α →ᵤ β) × (α →ᵤ β)`. This will only be applied to
`𝓕 = 𝓤 β` when `β` is equipped with a `UniformSpace` structure, but it is useful to define it for
any filter in order to be able to state that it has a lower adjoint
(see `UniformFun.gc`). -/
@[expose] protected basis.{u_1, u_2} (α : Type u_1) (β : Type u_2)
    let pair := Prod.{u_2, u_2} β β;
    let filters := Filter.{u_2} pair;
    (𝓕 : filters)
    let wrapped := UniformFun.{u_1, u_2} α β;
    let sets := Set.{u_2} pair;
    let pair' := Prod.{(max u_2 u_1), (max u_2 u_1)} wrapped wrapped;
    let bases := FilterBasis.{(max u_2 u_1)} pair';
    let mem := Membership.mem.{u_2, u_2} sets filters (Filter.instMembership.{u_2} pair); :
    bases :=
  Filter.IsBasis.filterBasis.{(max u_1 u_2), (u_2 + 1)} pair' sets (fun V : sets => mem 𝓕 V)
    (UniformFun.gen.{u_1, u_2} α β) (UniformFun.isBasis_gen.{u_1, u_2} α β 𝓕)
end_def

explicit_def computable
/-- For `𝓕 : Filter (β × β)`, this is the filter generated by the filter basis
`UniformFun.basis α β 𝓕`. For `𝓕 = 𝓤 β`, this will be the uniformity of uniform
convergence on `α`. -/
@[expose] protected filter.{u_1, u_2} (α : Type u_1) (β : Type u_2)
    (𝓕 : Filter.{u_2} (Prod.{u_2, u_2} β β))
    let wrapped := UniformFun.{u_1, u_2} α β;
    let pair := Prod.{(max u_2 u_1), (max u_2 u_1)} wrapped wrapped;
    let filters := Filter.{(max u_2 u_1)} pair;
    let generated := FilterBasis.filter.{(max u_1 u_2)} pair; :
    filters :=
  generated (UniformFun.basis.{u_1, u_2} α β 𝓕)
end_def

explicit_def computable
@[expose] protected phi.{u_5, u_6} (α : Type u_5) (β : Type u_6)
    let wrapped := UniformFun.{u_5, u_6} α β;
    let pair := Prod.{(max u_6 u_5), (max u_6 u_5)} wrapped wrapped;
    let pair' := Prod.{(max u_6 u_5), u_5} pair α;
    (uvx : pair')
    let first := Prod.fst.{(max u_5 u_6), u_5} pair α;
    let second := Prod.snd.{(max u_5 u_6), u_5} pair α; :
    Prod.{u_6, u_6} β β :=
  Prod.mk.{u_6, u_6} β β
    (Prod.fst.{(max u_5 u_6), (max u_5 u_6)} wrapped wrapped (first uvx) (second uvx))
    (Prod.snd.{(max u_5 u_6), (max u_5 u_6)} wrapped wrapped (first uvx) (second uvx))
end_def

explicit_theorem
/-- The function `UniformFun.filter α β : Filter (β × β) → Filter ((α →ᵤ β) × (α →ᵤ β))`
has a lower adjoint `l` (in the sense of `GaloisConnection`). The exact definition of `l` is not
interesting; we will only use that it exists (in `UniformFun.mono` and
`UniformFun.iInf_eq`) and that
`l (Filter.map (Prod.map f f) 𝓕) = Filter.map (Prod.map ((∘) f) ((∘) f)) (l 𝓕)` for each
`𝓕 : Filter (γ × γ)` and `f : γ → α` (in `UniformFun.comap_eq`). -/
protected gc.{u_1, u_2} (α : Type u_1) (β : Type u_2)
    let filters := Filter.{u_1} α;
    let pair := Prod.{u_2, u_2} β β;
    let filterTop := Filter.instTop.{u_1} α;
    let wrapped := UniformFun.{u_1, u_2} α β;
    let phi := UniformFun.phi.{u_1, u_2} α β;
    let gen := UniformFun.gen.{u_1, u_2} α β;
    let basis := UniformFun.basis.{u_1, u_2} α β;
    let sets := Set.{u_2} pair;
    let uniformFilter := UniformFun.filter.{u_1, u_2} α β;
    let filters' := Filter.{u_2} pair;
    let filterMembership := Filter.instMembership.{u_2} pair;
    let filterOrder := Filter.instPartialOrder.{u_2} pair;
    let top := Top.top.{u_1} filters filterTop;
    let pair' := Prod.{(max u_2 u_1), (max u_2 u_1)} wrapped wrapped;
    let sets' := Set.{(max u_1 u_2)} pair';
    let sets'' := Set.{(max u_2 u_1)} pair';
    let filters'' := Filter.{(max u_1 u_2)} pair';
    let filters''' := Filter.{(max u_2 u_1)} pair';
    let preorder := PartialOrder.toPreorder.{u_2} filters' filterOrder;
    let setOf := Set.ofPred.{(max u_1 u_2)} pair';
    let pair'' := Prod.{(max u_2 u_1), u_1} pair' α;
    let pair''' := Prod.{(max u_1 u_2), u_1} pair' α;
    let filterSets := Filter.sets.{(max u_1 u_2)} pair';
    let makePair := Prod.mk.{(max u_1 u_2), u_1} pair' α;
    let generate := Filter.generate.{(max u_1 u_2)} pair';
    let basisSets := FilterBasis.sets.{(max u_1 u_2)} pair';
    let filterMembership' := Filter.instMembership.{(max u_1 u_2)} pair';
    let leGenerate := Filter.le_generate_iff.{(max u_1 u_2)} pair';
    let filterOrder' := Filter.instPartialOrder.{(max u_1 u_2)} pair';
    let filterProduct := Filter.instSProd.{(max u_1 u_2), u_1} pair' α;
    let sets''' := Set.{(max u_1 u_2)} sets';
    let setOrder := Set.instLE.{(max u_1 u_2)} sets';
    let sets'''' := Set.{(max u_1 u_2)} pair'';
    let sets''''' := Set.{(max u_1 u_2)} pair''';
    let filters'''' := Filter.{(max u_1 u_2)} pair''';
    let mem := Membership.mem.{u_2, u_2} sets filters' filterMembership;
    let setMembership := Set.instMembership.{(max u_1 u_2)} pair''';
    let filterMembership'' := Filter.instMembership.{(max u_1 u_2)} pair''';
    let order := Preorder.toLE.{u_2} filters' preorder;
    let map := Filter.map.{(max u_1 u_2), u_2} pair'' pair phi;
    let preimage := Set.preimage.{(max u_1 u_2), u_2} pair'' pair phi;
    let preimage' := Set.preimage.{(max u_1 u_2), u_2} pair''' pair phi;
    let le := LE.le.{u_2} filters' order;
    let preorder' := PartialOrder.toPreorder.{(max u_1 u_2)} filters'' filterOrder';
    let preorder'' := PartialOrder.toPreorder.{(max u_1 u_2)} filters''' filterOrder';
    let le' := LE.le.{(max u_1 u_2)} sets''' setOrder;
    let mem' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sets'' filters''' filterMembership';
    let mem'' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sets' filters'' filterMembership';
    let order' := Preorder.toLE.{(max u_1 u_2)} filters''' preorder'';
    let product :=
      SProd.sprod.{(max u_1 u_2), u_1, (max u_1 u_2)} filters'' filters filters'''' filterProduct;
    let product' :=
      SProd.sprod.{(max u_1 u_2), u_1, (max u_1 u_2)} filters''' filters filters'''' filterProduct;
    let mem''' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pair''' sets''''' setMembership;
    let mem'''' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sets'''' filters'''' filterMembership'';
    let mem''''' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sets''''' filters'''' filterMembership'';
    let le'' := LE.le.{(max u_1 u_2)} filters''' order'; :
    GaloisConnection.{(max u_1 u_2), u_2} filters'' filters' preorder' preorder
      (fun 𝓐 : filters'' => map (product 𝓐 top)) (fun 𝓕 : filters' => uniformFilter 𝓕) :=
  fun 𝓐 : filters''' =>
    fun 𝓕 : filters' =>
      have h₁ : Iff (le'' 𝓐 (uniformFilter 𝓕)) (le' (basisSets (basis 𝓕)) (filterSets 𝓐)) :=
        Eq.mp.{0}
          (Iff (le'' 𝓐 (generate (basisSets (basis 𝓕)))) (le' (basisSets (basis 𝓕)) (filterSets 𝓐)))
          (Iff (le'' 𝓐 (uniformFilter 𝓕)) (le' (basisSets (basis 𝓕)) (filterSets 𝓐)))
          (congrArg.{(max (u_1 + 1) (u_2 + 1)), 1} filters''' Prop (generate (basisSets (basis 𝓕)))
            (uniformFilter 𝓕)
            (fun F : filters''' => Iff (le'' 𝓐 F) (le' (basisSets (basis 𝓕)) (filterSets 𝓐)))
            (FilterBasis.generate.{(max u_1 u_2)} pair' (basis 𝓕)))
          (leGenerate (basisSets (basis 𝓕)) 𝓐);
        have h₂ :
          Iff (le' (basisSets (basis 𝓕)) (filterSets 𝓐)) (∀ U : sets, (mem 𝓕 U) → mem' 𝓐 (gen U)) :=
          Set.image_subset_iff.{u_2, (max u_1 u_2)} sets sets' (Filter.sets.{u_2} pair 𝓕)
            (filterSets 𝓐) gen;
          have h₃ :
            Iff (∀ U : sets, (mem 𝓕 U) → mem' 𝓐 (gen U))
              (∀ U : sets, (mem 𝓕 U) → mem'''' (product' 𝓐 top) (preimage U)) :=
            forall₂_congr.{(u_2 + 1), 0} sets (mem 𝓕)
              (fun U : sets => fun _x : mem 𝓕 U => mem' 𝓐 (gen U))
              (fun U : sets => fun _x : mem 𝓕 U => mem'''' (product' 𝓐 top) (preimage U))
              (fun U : sets =>
                fun _x : mem 𝓕 U =>
                  Iff.symm (mem''''' (product 𝓐 top) (preimage' U))
                    (mem'' 𝓐
                      (setOf (fun a : pair' => ∀ b : α, mem''' (preimage' U) (makePair a b))))
                    (Filter.mem_prod_top.{(max u_1 u_2), u_1} pair' α 𝓐 (preimage' U)));
            Iff.symm (le'' 𝓐 (uniformFilter 𝓕))
              (le ((fun 𝓐' : filters''' => map (product' 𝓐' top)) 𝓐) 𝓕)
              (Iff.trans (le'' 𝓐 (uniformFilter 𝓕)) (le' (basisSets (basis 𝓕)) (filterSets 𝓐))
                (le ((fun 𝓐' : filters''' => map (product' 𝓐' top)) 𝓐) 𝓕) h₁
                (Iff.trans (le' (basisSets (basis 𝓕)) (filterSets 𝓐))
                  (∀ U : sets, (mem 𝓕 U) → mem' 𝓐 (gen U))
                  (le ((fun 𝓐' : filters''' => map (product' 𝓐' top)) 𝓐) 𝓕) h₂ h₃))
end_theorem

explicit_def computable
/-- Core of the uniform structure of uniform convergence. -/
@[expose] protected uniformCore.{u_1, u_2} (α : Type u_1) (β : Type u_2)
    [_ as ambient : UniformSpace.{u_2} β]
    let pair := Prod.{u_2, u_2} β β;
    let relations := SetRel.{u_2, u_2} β β;
    let makePair := Prod.mk.{u_2, u_2} β β;
    let uniformity := uniformity.{u_2} β ambient;
    let wrapped := UniformFun.{u_1, u_2} α β;
    let gen := UniformFun.gen.{u_1, u_2} α β;
    let basis := UniformFun.basis.{u_1, u_2} α β;
    let sets := Set.{u_2} pair;
    let compose := SetRel.comp.{u_2, u_2, u_2} β β;
    let filters := Filter.{u_2} pair;
    let setOrder := Set.instLE.{u_2} pair;
    let setMembership := Set.instMembership.{u_2} pair;
    let filterMembership := Filter.instMembership.{u_2} pair;
    let exists := Exists.{(u_2 + 1)} sets;
    let le := LE.le.{u_2} relations setOrder;
    let pair' := Prod.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let pair'' := Prod.{(max u_2 u_1), (max u_2 u_1)} wrapped wrapped;
    let relations' := SetRel.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let makePair' := Prod.mk.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let preimage := Set.preimage.{u_2, u_2} pair pair (Prod.swap.{u_2, u_2} β β);
    let first := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let second := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} wrapped (α → β);
    let sets' := Set.{(max u_1 u_2)} pair';
    let sets'' := Set.{(max u_2 u_1)} pair'';
    let sets''' := Set.{(max u_1 u_2)} pair'';
    let compose' := SetRel.comp.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} wrapped wrapped;
    let setOrder' := Set.instLE.{(max u_1 u_2)} pair';
    let mem := Membership.mem.{u_2, u_2} pair relations setMembership;
    let bases := FilterBasis.{(max u_1 u_2)} pair';
    let setMembership' := Set.instMembership.{(max u_1 u_2)} pair';
    let mkCore := UniformSpace.Core.mkOfBasis.{(max u_1 u_2)} wrapped (basis uniformity);
    let eq := Eq.{((max u_2 u_1) + 1)} sets'';
    let eq' := Eq.{((max u_1 u_2) + 1)} sets''';
    let exists' := Exists.{((max u_1 u_2) + 1)} sets';
    let eq'' := Eq.{(max (u_1 + 1) (u_2 + 1))} sets'';
    let mem' := Membership.mem.{u_2, u_2} sets filters filterMembership;
    let le' := LE.le.{(max u_1 u_2)} relations' setOrder';
    let le'' := LE.le.{(max u_1 u_2)} sets' setOrder';
    let preimage' :=
      Set.preimage.{(max u_1 u_2), (max u_1 u_2)} pair' pair'
        (Prod.swap.{(max u_1 u_2), (max u_1 u_2)} wrapped wrapped);
    let funLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max
        (u_2 + 1) (u_1 + 1))}
        equiv wrapped (α → β) equivLike;
    let mem'' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pair' relations' setMembership';
    let mem''' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pair' sets' setMembership';
    let mem'''' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sets' bases
        (instMembershipSetFilterBasis.{(max u_1 u_2)} pair');
    let toFun :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equiv wrapped (fun _x : wrapped => α → β) funLike;
    let toFun' := toFun (UniformFun.toFun.{u_1, u_2} α β); :
    UniformSpace.Core.{(max u_2 u_1)} wrapped :=
  mkCore
    (fun U : sets' =>
      fun hU : mem'''' (basis uniformity) U =>
        Exists.elim.{(u_2 + 1)} sets (fun x : sets => And (mem' uniformity x) (eq'' (gen x) U))
          (∀ x : wrapped, mem''' U (makePair' x x))
          (have this : exists (fun V : sets => And (mem' uniformity V) (eq'' (gen V) U)) := hU;
            this)
          (fun V : sets =>
            fun h : And (mem' uniformity V) (eq'' (gen V) U) =>
              Eq.rec.{0, ((max u_2 u_1) + 1)} sets'' (gen V)
                (fun x : sets'' =>
                  fun _x : eq (gen V) x => ∀ x' : wrapped, mem''' x (makePair' x' x'))
                (fun u : wrapped =>
                  fun x : α =>
                    refl_mem_uniformity.{u_2} β ambient (toFun' u x) V
                      (And.left (mem' uniformity V) (eq'' (gen V) U) h)) U
                (And.right (mem' uniformity V) (eq'' (gen V) U) h)))
    (fun U : sets' =>
      fun hU : mem'''' (basis uniformity) U =>
        Exists.elim.{(u_2 + 1)} sets (fun x : sets => And (mem' uniformity x) (eq'' (gen x) U))
          (exists' (fun t : sets' => And (mem'''' (basis uniformity) t) (le'' t (preimage' U))))
          (have this : exists (fun V : sets => And (mem' uniformity V) (eq'' (gen V) U)) := hU;
            this)
          (fun V : sets =>
            fun h : And (mem' uniformity V) (eq'' (gen V) U) =>
              Eq.rec.{0, ((max u_2 u_1) + 1)} sets'' (gen V)
                (fun x : sets'' =>
                  fun _x : eq (gen V) x =>
                    exists'
                      (fun t : sets' => And (mem'''' (basis uniformity) t) (le'' t (preimage' x))))
                (Exists.intro.{(max (u_1 + 1) (u_2 + 1))} sets'
                  (fun t : sets' => And (mem'''' (basis uniformity) t) (le'' t (preimage' (gen V))))
                  (gen (preimage V))
                  (And.intro (mem'''' (basis uniformity) (gen (preimage V)))
                    (le'' (gen (preimage V)) (preimage' (gen V)))
                    (Exists.intro.{(u_2 + 1)} sets
                      (fun i : sets =>
                        And ((fun V' : sets => mem' uniformity V') i)
                          (eq' (gen i) (gen (preimage V)))) (preimage V)
                      (And.intro ((fun V' : sets => mem' uniformity V') (preimage V))
                        (eq' (gen (preimage V)) (gen (preimage V)))
                        (tendsto_swap_uniformity.{u_2} β ambient V
                          (And.left (mem' uniformity V) (eq'' (gen V) U) h))
                        (rfl.{(max (u_1 + 1) (u_2 + 1))} sets''' (gen (preimage V)))))
                    (fun x : pair' => fun huv : mem''' (gen
                      (preimage V)) x => fun x' : α => huv x')))
                U (And.right (mem' uniformity V) (eq'' (gen V) U) h)))
    (fun U : sets' =>
      fun hU : mem'''' (basis uniformity) U =>
        Exists.elim.{(u_2 + 1)} sets (fun x : sets => And (mem' uniformity x) (eq'' (gen x) U))
          (exists'
            (fun t : sets' => And (mem'''' (basis uniformity) t) (le' (compose' wrapped t t) U)))
          (have this : exists (fun V : sets => And (mem' uniformity V) (eq'' (gen V) U)) := hU;
            this)
          (fun V : sets =>
            fun h : And (mem' uniformity V) (eq'' (gen V) U) =>
              Eq.rec.{0, ((max u_2 u_1) + 1)} sets'' (gen V)
                (fun x : sets'' =>
                  fun _x : eq (gen V) x =>
                    exists'
                      (fun t : sets' =>
                        And (mem'''' (basis uniformity) t) (le' (compose' wrapped t t) x)))
                (Exists.elim.{(u_2 + 1)} sets
                  (fun x : sets => And (mem' uniformity x) (le (compose β x x) V))
                  (exists'
                    (fun t : sets' =>
                      And (mem'''' (basis uniformity) t) (le' (compose' wrapped t t) (gen V))))
                  (comp_mem_uniformity_sets.{u_2} β ambient V
                    (And.left (mem' uniformity V) (eq'' (gen V) U) h))
                  (fun W : sets =>
                    fun hW : And (mem' uniformity W) (le (compose β W W) V) =>
                      Exists.intro.{(max (u_1 + 1) (u_2 + 1))} sets'
                        (fun t : sets' =>
                          And (mem'''' (basis uniformity) t) (le' (compose' wrapped t t) (gen V)))
                        (gen W)
                        (And.intro (mem'''' (basis uniformity) (gen W))
                          (le' (compose' wrapped (gen W) (gen W)) (gen V))
                          (Exists.intro.{(u_2 + 1)} sets
                            (fun i : sets =>
                              And ((fun V' : sets => mem' uniformity V') i) (eq' (gen i) (gen W))) W
                            (And.intro ((fun V' : sets => mem' uniformity V') W)
                              (eq' (gen W) (gen W))
                              (And.left (mem' uniformity W) (le (compose β W W) V) hW)
                              (rfl.{(max (u_1 + 1) (u_2 + 1))} sets''' (gen W))))
                          (fun x : pair' =>
                            fun hp : mem''' (compose' wrapped (gen W) (gen W)) x =>
                              Exists.elim.{(max (u_1 + 1) (u_2 + 1))} wrapped
                                (fun x' : wrapped =>
                                  And (mem'' (gen W) (makePair' (first x) x'))
                                    (mem'' (gen W) (makePair' x' (second x)))) (mem''' (gen V) x) hp
                                (fun w : wrapped =>
                                  fun hw :
                                    And (mem'' (gen W) (makePair' (first x) w))
                                      (mem'' (gen W) (makePair' w (second x))) =>
                                    fun x' : α =>
                                      And.right (mem' uniformity W) (le (compose β W W) V) hW
                                        (makePair (toFun' (first x) x') (toFun' (second x) x'))
                                        (Exists.intro.{(u_2 + 1)} β
                                          (fun b : β =>
                                            And (mem W (makePair (toFun' (first x) x') b))
                                              (mem W (makePair b (toFun' (second x) x')))) (w x')
                                          (And.intro (mem W (makePair (toFun' (first x) x') (w x')))
                                            (mem W (makePair (w x') (toFun' (second x) x')))
                                            (And.left (mem'' (gen W) (makePair' (first x) w))
                                              (mem'' (gen W) (makePair' w (second x))) hw x')
                                            (And.right (mem'' (gen W) (makePair' (first x) w))
                                              (mem'' (gen W) (makePair' w (second x))) hw x'))))))))
                U (And.right (mem' uniformity V) (eq'' (gen V) U) h)))
end_def

explicit_instance computable
/-- Uniform structure of uniform convergence, declared as an instance on `α →ᵤ β`.
We will denote it `𝒰(α, β, uβ)` in the rest of this file. -/
uniformSpace.{u_1, u_2} (α : Type u_1) (β : Type u_2)
    [_ as ambient : UniformSpace.{u_2} β]
    let wrapped := UniformFun.{u_1, u_2} α β; :
    UniformSpace.{(max u_2 u_1)} wrapped :=
  UniformSpace.ofCore.{(max u_1 u_2)} wrapped (UniformFun.uniformCore.{u_1, u_2} α β ambient)
end_theorem

explicit_instance computable
/-- Topology of uniform convergence, declared as an instance on `α →ᵤ β`. -/
topologicalSpace.{u_1, u_2} (α : Type u_1) (β : Type u_2)
    [_ as ambient : UniformSpace.{u_2} β]
    let wrapped := UniformFun.{u_1, u_2} α β; :
    TopologicalSpace.{(max u_2 u_1)} wrapped :=
  UniformSpace.toTopologicalSpace.{(max u_1 u_2)} wrapped
    (UniformFun.uniformSpace.{u_1, u_2} α β ambient)
end_theorem

explicit_theorem
/-- By definition, the uniformity of `α →ᵤ β` admits the family `{(f, g) | ∀ x, (f x, g x) ∈ V}`
for `V ∈ 𝓤 β` as a filter basis. -/
protected hasBasis_uniformity.{u_1, u_2} (α : Type u_1)
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let pairs := Prod.{u_2, u_2} β β;
    let functions := UniformFun.{u_1, u_2} α β;
    let gen := UniformFun.gen.{u_1, u_2} α β;
    let entourages := uniformity.{u_2} β uniformBeta;
    let sets := Set.{u_2} pairs;
    let filters := Filter.{u_2} pairs;
    let pairs' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let entourages' :=
      uniformity.{(max u_2 u_1)} functions (UniformFun.uniformSpace.{u_1, u_2} α β uniformBeta);
    let mem := Membership.mem.{u_2, u_2} sets filters (Filter.instMembership.{u_2} pairs);
    let hasBasis := Filter.HasBasis.{(max u_1 u_2), (u_2 + 1)} pairs' sets entourages';
    let basisOf := hasBasis (fun x : sets => mem entourages x) gen; :
    basisOf :=
  Filter.IsBasis.hasBasis.{(max u_1 u_2), (u_2 + 1)} pairs' sets (fun V : sets => mem entourages V)
    gen (UniformFun.isBasis_gen.{u_1, u_2} α β entourages)
end_theorem

explicit_theorem
/-- The uniformity of `α →ᵤ β` admits the family `{(f, g) | ∀ x, (f x, g x) ∈ V}` for `V ∈ 𝓑` as
a filter basis, for any basis `𝓑` of `𝓤 β` (in the case `𝓑 = (𝓤 β).as_basis` this is true by
definition). -/
protected hasBasis_uniformity_of_basis.{u_1, u_2, u_5} (α : Type u_1)
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    {ι : Sort u_5}
    {p : ι → Prop}
    let pairs := Prod.{u_2, u_2} β β;
    let sets := Set.{u_2} pairs;
    {s : ι → sets}
    let entourages := uniformity.{u_2} β uniformBeta;
    (h : Filter.HasBasis.{u_2, u_5} pairs ι entourages p s)
    let functions := UniformFun.{u_1, u_2} α β;
    let gen := UniformFun.gen.{u_1, u_2} α β;
    let toFun := UniformFun.toFun.{u_1, u_2} α β;
    let filters := Filter.{u_2} pairs;
    let functionUniformSpace := UniformFun.uniformSpace.{u_1, u_2} α β;
    let uniformFunctions := functionUniformSpace uniformBeta;
    let uniformityBasis := UniformFun.hasBasis_uniformity.{u_1, u_2} α β uniformBeta;
    let le := LE.le.{u_2} sets (Set.instLE.{u_2} pairs);
    let pairs' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let entourages' := uniformity.{(max u_2 u_1)} functions uniformFunctions;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} functions (α → β);
    let sets' := Set.{(max u_1 u_2)} pairs';
    let setMembership := Set.instMembership.{(max u_1 u_2)} pairs';
    let mem := Membership.mem.{u_2, u_2} sets filters (Filter.instMembership.{u_2} pairs);
    let hasBasis := Filter.HasBasis.{(max u_1 u_2), u_5} pairs' ι entourages';
    let composite := Function.comp.{u_5, (u_2 + 1), (max (u_1 + 1) (u_2 + 1))} ι sets sets' gen s;
    let le' := LE.le.{(max u_1 u_2)} sets' (Set.instLE.{(max u_1 u_2)} pairs');
    let funLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1))}
        equivalence functions (α → β) equivLike;
    let mem' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pairs' sets' setMembership;
    let basisOf := hasBasis p composite;
    let applyFun :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equivalence functions (fun _x : functions => α → β) funLike toFun; :
    basisOf :=
  Filter.HasBasis.to_hasBasis'.{(max u_1 u_2), (u_2 + 1), u_5} pairs' sets ι entourages'
    (fun x : sets => mem entourages x) gen p composite uniformityBasis
    (fun x : sets =>
      fun hU : mem entourages x =>
        Exists.elim.{u_5} ι (fun i : ι => And (p i) (le (s i) x))
          (Exists.{u_5} ι (fun i' : ι => And (p i') (le' (composite i') (gen x))))
          (Iff.mp (mem entourages x) (Exists.{u_5} ι (fun i : ι => And (p i) (le (s i) x)))
            (Filter.HasBasis.mem_iff.{u_2, u_5} pairs ι entourages p s x h) hU)
          (fun i : ι =>
            fun hi : And (p i) (le (s i) x) =>
              Exists.intro.{u_5} ι (fun i' : ι => And (p i') (le' (composite i') (gen x))) i
                (And.intro (p i) (le' (composite i) (gen x)) (And.left (p i) (le (s i) x) hi)
                  (fun x' : pairs' =>
                    fun huv : mem' (composite i) x' =>
                      fun x'' : α =>
                        And.right (p i) (le (s i) x) hi
                          (Prod.mk.{u_2, u_2} β β
                            (applyFun
                              (Prod.fst.{(max u_1 u_2), (max u_1 u_2)} functions functions x') x'')
                            (applyFun
                              (Prod.snd.{(max u_1 u_2), (max u_1 u_2)} functions functions x') x''))
                          (huv x'')))))
    (fun x : ι =>
      fun hi : p x =>
        Filter.HasBasis.mem_of_mem.{(max u_1 u_2), (u_2 + 1)} pairs' sets entourages'
          (fun x' : sets => mem entourages x') gen (s x) uniformityBasis
          (Filter.HasBasis.mem_of_mem.{u_2, u_5} pairs ι entourages p s x h hi))
end_theorem

explicit_theorem
/-- For `f : α →ᵤ β`, `𝓝 f` admits the family `{g | ∀ x, (f x, g x) ∈ V}` for `V ∈ 𝓑` as a filter
basis, for any basis `𝓑` of `𝓤 β`. -/
protected hasBasis_nhds_of_basis.{u_1, u_2, u_4} (α : Type u_1)
    (β : Type u_2)
    {ι : Type u_4}
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let functions := UniformFun.{u_1, u_2} α β;
    (f : functions)
    {p : ι → Prop}
    let pairs := Prod.{u_2, u_2} β β;
    let sets := Set.{u_2} pairs;
    {s : ι → sets}
    (h : Filter.HasBasis.{u_2, (u_4 + 1)} pairs ι (uniformity.{u_2} β uniformBeta) p s)
    let gen := UniformFun.gen.{u_1, u_2} α β;
    let pairs' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let neighborhoods :=
      nhds.{(max u_1 u_2)} functions (UniformFun.topologicalSpace.{u_1, u_2} α β uniformBeta);
    let sets' := Set.{(max u_2 u_1)} pairs';
    let sets'' := Set.{(max u_1 u_2)} pairs';
    let setMembership := Set.instMembership.{(max u_1 u_2)} pairs';
    let hasBasis := Filter.HasBasis.{(max u_1 u_2), (u_4 + 1)} functions ι (neighborhoods f);
    let composite :=
      Function.comp.{(u_4 + 1), (u_2 + 1), (max (u_1 + 1) (u_2 + 1))} ι sets sets'' gen s;
    let mem :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
        (Prod.{(max u_1 u_2), (max u_1 u_2)} functions functions) sets' setMembership;
    let basisOf :=
      hasBasis p
        (fun i : ι =>
          Set.ofPred.{(max u_1 u_2)} functions
            (fun g : functions =>
              mem (gen (s i)) (Prod.mk.{(max u_1 u_2), (max u_1 u_2)} functions functions f g))); :
    basisOf :=
  nhds_basis_uniformity'.{(max u_1 u_2), (u_4 + 1)} functions ι
    (UniformFun.uniformSpace.{u_1, u_2} α β uniformBeta) p composite
    (UniformFun.hasBasis_uniformity_of_basis.{u_1, u_2, (u_4 + 1)} α β uniformBeta ι p s h) f
end_theorem

explicit_theorem
/-- For `f : α →ᵤ β`, `𝓝 f` admits the family `{g | ∀ x, (f x, g x) ∈ V}` for `V ∈ 𝓤 β` as a
filter basis. -/
protected hasBasis_nhds.{u_1, u_2} (α : Type u_1)
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    let functions := UniformFun.{u_1, u_2} α β;
    (f : functions)
    let pairs := Prod.{u_2, u_2} β β;
    let entourages := uniformity.{u_2} β uniformBeta;
    let sets := Set.{u_2} pairs;
    let filters := Filter.{u_2} pairs;
    let pairs' := Prod.{(max u_2 u_1), (max u_2 u_1)} functions functions;
    let neighborhoods :=
      nhds.{(max u_1 u_2)} functions (UniformFun.topologicalSpace.{u_1, u_2} α β uniformBeta);
    let sets' := Set.{(max u_2 u_1)} pairs';
    let setMembership := Set.instMembership.{(max u_1 u_2)} pairs';
    let mem := Membership.mem.{u_2, u_2} sets filters (Filter.instMembership.{u_2} pairs);
    let hasBasis := Filter.HasBasis.{(max u_1 u_2), (u_2 + 1)} functions sets (neighborhoods f);
    let mem' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
        (Prod.{(max u_1 u_2), (max u_1 u_2)} functions functions) sets' setMembership;
    let basisOf :=
      hasBasis (fun V : sets => mem entourages V)
        (fun V : sets =>
          Set.ofPred.{(max u_1 u_2)} functions
            (fun g : functions =>
              mem' (UniformFun.gen.{u_1, u_2} α β V)
                (Prod.mk.{(max u_1 u_2), (max u_1 u_2)} functions functions f g))); :
    basisOf :=
  UniformFun.hasBasis_nhds_of_basis.{u_1, u_2, u_2} α β sets uniformBeta f
    (fun V : sets => mem entourages V) (fun V : sets => V)
    (Filter.basis_sets.{u_2} pairs entourages)
end_theorem

explicit_theorem
/-- Evaluation at a fixed point is uniformly continuous on `α →ᵤ β`. -/
uniformContinuous_eval.{u_1, u_2} {α : Type u_1}
    (β : Type u_2)
    [_ as uniformBeta : UniformSpace.{u_2} β]
    (x : α)
    let functions := UniformFun.{u_1, u_2} α β;
    let uniformFunctions := UniformFun.uniformSpace.{u_1, u_2} α β uniformBeta;
    let toFun := UniformFun.toFun.{u_1, u_2} α β;
    let equivalence :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} functions (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} functions (α → β);
    let funLike := EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} equivalence functions (α → β) equivLike;
    let applyFun := DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
      (max (u_2 + 1) (u_1 + 1))} equivalence functions (fun f : functions => α → β) funLike toFun;
    let evaluate := Function.eval.{(u_1 + 1), (u_2 + 1)} α (fun a : α => β) x;
    let eval :=
      Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (u_2 + 1)}
        functions (α → β) β evaluate applyFun;
    let targetPairs := Prod.{u_2, u_2} β β;
    let sourcePairs := Prod.{(max u_1 u_2), (max u_1 u_2)} functions functions;
    let targetRelations := Set.{u_2} targetPairs;
    let sourceRelations := Set.{(max u_1 u_2)} sourcePairs;
    let targetEntourages := uniformity.{u_2} β uniformBeta;
    let sourceEntourages := uniformity.{(max u_1 u_2)} functions uniformFunctions;
    let gen := UniformFun.gen.{u_1, u_2} α β;
    let targetMember := Membership.mem.{u_2, u_2} targetRelations (Filter.{u_2} targetPairs)
      (Filter.instMembership.{u_2} targetPairs) targetEntourages;
    let sourceMember := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sourcePairs sourceRelations
      (Set.instMembership.{(max u_1 u_2)} sourcePairs);
    let fst := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} functions functions;
    let snd := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} functions functions;
    let evalPair := fun fg : sourcePairs => Prod.mk.{u_2, u_2} β β (eval (fst fg)) (eval (snd fg));
    let preimage := Set.preimage.{(max u_1 u_2), u_2} sourcePairs targetPairs evalPair;
    let basis := UniformFun.hasBasis_uniformity.{u_1, u_2} α β uniformBeta; :
    UniformContinuous.{(max u_1 u_2), u_2} functions β uniformFunctions uniformBeta eval :=
  fun U : targetRelations => fun hU : targetMember U =>
    Filter.mem_of_superset.{(max u_1 u_2)} sourcePairs sourceEntourages (gen U) (preimage U)
      (Filter.HasBasis.mem_of_mem.{(max u_1 u_2), (u_2 + 1)} sourcePairs targetRelations
        sourceEntourages targetMember gen U basis hU)
      (fun fg : sourcePairs => fun hfg : sourceMember (gen U) fg => hfg x)
end_theorem

explicit_theorem @[simp] protected
mem_gen.{u_1, u_5} {α : Type u_1}
    {β : Type u_5}
    let functions := UniformFun.{u_1, u_5} α β;
    {f : functions}
    {g : functions}
    let pairs := Prod.{u_5, u_5} β β;
    let sets := Set.{u_5} pairs;
    {V : sets}
    let gen := UniformFun.gen.{u_1, u_5} α β;
    let toFun := UniformFun.toFun.{u_1, u_5} α β;
    let pairs' := Prod.{(max u_1 u_5), (max u_1 u_5)} functions functions;
    let pairs'' := Prod.{(max u_5 u_1), (max u_5 u_1)} functions functions;
    let pair := Prod.mk.{(max u_1 u_5), (max u_1 u_5)} functions functions;
    let equivalence :=
      Equiv.{(max (u_5 + 1) (u_1 + 1)), (max (u_1 + 1) (u_5 + 1))} functions (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_5 + 1) (u_1 + 1)), (max (u_5 + 1) (u_1 + 1))} functions (α → β);
    let sets' := Set.{(max u_5 u_1)} pairs'';
    let setMembership := Set.instMembership.{(max u_1 u_5)} pairs'';
    let mem := Membership.mem.{u_5, u_5} pairs sets (Set.instMembership.{u_5} pairs);
    let funLike :=
      EquivLike.toFunLike.{(max (u_5 + 1) (u_1 + 1)), (max (u_5 + 1) (u_1 + 1)),
        (max (u_5 + 1) (u_1 + 1))}
        equivalence functions (α → β) equivLike;
    let mem' := Membership.mem.{(max u_1 u_5), (max u_1 u_5)} pairs' sets' setMembership;
    let applyFun :=
      DFunLike.coe.{(max (u_5 + 1) (u_1 + 1)), (max (u_5 + 1) (u_1 + 1)), (max (u_5 + 1) (u_1 + 1))}
        equivalence functions (fun _x : functions => α → β) funLike toFun; :
    Iff (mem' (gen V) (pair f g))
      (∀ x : α, mem V (Prod.mk.{u_5, u_5} β β (applyFun f x) (applyFun g x))) :=
  Iff.rfl (mem' (gen V) (pair f g))
end_theorem

explicit_theorem
/-- If `u₁` and `u₂` are two uniform structures on `γ` and `u₁ ≤ u₂`, then
`𝒰(α, γ, u₁) ≤ 𝒰(α, γ, u₂)`. -/
protected mono.{u_1, u_3} {α : Type u_1}
    {γ : Type u_3}
    let filters := Filter.{u_1} α;
    let pairs := Prod.{u_3, u_3} γ γ;
    let functions := UniformFun.{u_1, u_3} α γ;
    let filters' := Filter.{u_3} pairs;
    let pairs' := Prod.{(max u_3 u_1), (max u_3 u_1)} functions functions;
    let filters'' := Filter.{(max u_1 u_3)} pairs';
    let pairs'' := Prod.{(max u_3 u_1), u_1} pairs' α;
    let pairs''' := Prod.{(max u_1 u_3), u_1} pairs' α;
    let filters''' := Filter.{(max u_1 u_3)} pairs''';
    let le :=
      LE.le.{u_3} (UniformSpace.{u_3} γ)
        (Preorder.toLE.{u_3} (UniformSpace.{u_3} γ)
          (PartialOrder.toPreorder.{u_3} (UniformSpace.{u_3} γ)
            (instPartialOrderUniformSpace.{u_3} γ)));
    let mapFilter := Filter.map.{(max u_1 u_3), u_3} pairs'' pairs (UniformFun.phi.{u_1, u_3} α γ);
    let productFilter :=
      SProd.sprod.{(max u_1 u_3), u_1, (max u_1 u_3)} filters'' filters filters'''
        (Filter.instSProd.{(max u_1 u_3), u_1} pairs' α); :
    Monotone.{u_3, (max u_1 u_3)} (UniformSpace.{u_3} γ) (UniformSpace.{(max u_3 u_1)} functions)
      (PartialOrder.toPreorder.{u_3} (UniformSpace.{u_3} γ) (instPartialOrderUniformSpace.{u_3} γ))
      (PartialOrder.toPreorder.{(max u_1 u_3)} (UniformSpace.{(max u_3 u_1)} functions)
        (instPartialOrderUniformSpace.{(max u_1 u_3)} functions))
      (UniformFun.uniformSpace.{u_1, u_3} α γ) :=
  fun x : UniformSpace.{u_3} γ =>
    fun x' : UniformSpace.{u_3} γ =>
      fun hu : le x x' =>
        GaloisConnection.monotone_u.{(max u_1 u_3), u_3} filters'' filters'
          (PartialOrder.toPreorder.{(max u_1 u_3)} filters''
            (Filter.instPartialOrder.{(max u_1 u_3)} pairs'))
          (PartialOrder.toPreorder.{u_3} filters' (Filter.instPartialOrder.{u_3} pairs))
          (fun 𝓐 : filters'' =>
            mapFilter (productFilter 𝓐 (Top.top.{u_1} filters (Filter.instTop.{u_1} α))))
          (fun 𝓕 : filters' => UniformFun.filter.{u_1, u_3} α γ 𝓕) (UniformFun.gc.{u_1, u_3} α γ)
          (uniformity.{u_3} γ x) (uniformity.{u_3} γ x') hu
end_theorem

explicit_theorem
/-- If `u` is a family of uniform structures on `γ`, then
`𝒰(α, γ, (⨅ i, u i)) = ⨅ i, 𝒰(α, γ, u i)`. -/
protected iInf_eq.{u_1, u_3, u_4} {α : Type u_1}
    {γ : Type u_3}
    {ι : Type u_4}
    {u : ι → UniformSpace.{u_3} γ}
    let functions := UniformFun.{u_1, u_3} α γ;
    let targetUniformSpace := UniformSpace.{u_3} γ;
    let sourceUniformSpace := UniformSpace.{(max u_3 u_1)} functions;
    let uniformFunctions := UniformFun.uniformSpace.{u_1, u_3} α γ;
    let family := fun i : ι => uniformFunctions (u i);
    let targetInf := iInf.{u_3, (u_4 + 1)} targetUniformSpace ι (instInfSetUniformSpace.{u_3} γ);
    let sourceInf := iInf.{(max u_1 u_3), (u_4 + 1)} sourceUniformSpace ι
      (instInfSetUniformSpace.{(max u_1 u_3)} functions);
    let liftedInf := uniformFunctions (targetInf (fun i : ι => u i));
    let infOfLifts := sourceInf family;
    let targetPairs := Prod.{u_3, u_3} γ γ;
    let sourcePairs := Prod.{(max u_3 u_1), (max u_3 u_1)} functions functions;
    let targetFilters := Filter.{u_3} targetPairs;
    let sourceFilters := Filter.{(max u_1 u_3)} sourcePairs;
    let targetEntourages := uniformity.{u_3} γ;
    let sourceEntourages := uniformity.{(max u_1 u_3)} functions;
    let liftFilter := UniformFun.filter.{u_1, u_3} α γ;
    let indexFilters := Filter.{u_1} α;
    let joint := Prod.{(max u_1 u_3), u_1} sourcePairs α;
    let jointFilters := Filter.{(max u_1 u_3)} joint;
    let top := Top.top.{u_1} indexFilters (Filter.instTop.{u_1} α);
    let product := SProd.sprod.{(max u_1 u_3), u_1, (max u_1 u_3)} sourceFilters indexFilters
      jointFilters (Filter.instSProd.{(max u_1 u_3), u_1} sourcePairs α);
    let lower := fun F : sourceFilters =>
      Filter.map.{(max u_1 u_3), u_3} joint targetPairs (UniformFun.phi.{u_1, u_3} α γ)
        (product F top);
    let familyEntourages := fun i : ι => targetEntourages (u i);
    let targetFilterInf := iInf.{u_3,
      (u_4 + 1)} targetFilters ι (Filter.instInfSet.{u_3} targetPairs);
    let sourceFilterInf := iInf.{(max u_1 u_3), (u_4 + 1)} sourceFilters ι
      (Filter.instInfSet.{(max u_1 u_3)} sourcePairs);
    let infOfEntourages := targetFilterInf familyEntourages;
    let infOfLiftedEntourages := sourceFilterInf (fun i : ι => liftFilter (familyEntourages i));
    let trans := Eq.trans.{(max (u_1 + 1) (u_3 + 1))} sourceFilters; :
    Eq.{(max (u_1 + 1) (u_3 + 1))} sourceUniformSpace liftedInf infOfLifts :=
  UniformSpace.ext.{(max u_1 u_3)} functions liftedInf infOfLifts
    (trans (sourceEntourages liftedInf) (liftFilter infOfEntourages) (sourceEntourages infOfLifts)
      (congrArg.{(u_3 + 1), (max (u_1 + 1) (u_3 + 1))} targetFilters sourceFilters
        (targetEntourages (targetInf u)) infOfEntourages liftFilter
        (iInf_uniformity.{u_3, (u_4 + 1)} γ ι u))
      (trans (liftFilter infOfEntourages) infOfLiftedEntourages (sourceEntourages infOfLifts)
        (GaloisConnection.u_iInf.{u_3, (max u_1 u_3), (u_4 + 1)} targetFilters sourceFilters ι
          (Filter.instCompleteLatticeFilter.{u_3} targetPairs)
          (Filter.instCompleteLatticeFilter.{(max u_1 u_3)} sourcePairs)
          liftFilter lower (UniformFun.gc.{u_1, u_3} α γ) familyEntourages)
        (Eq.symm.{(max (u_1 + 1) (u_3 + 1))} sourceFilters (sourceEntourages infOfLifts)
          infOfLiftedEntourages (iInf_uniformity.{(max u_1 u_3), (u_4 + 1)} functions ι family))))
end_theorem

explicit_theorem
/-- If `u₁` and `u₂` are two uniform structures on `γ`, then
`𝒰(α, γ, u₁ ⊓ u₂) = 𝒰(α, γ, u₁) ⊓ 𝒰(α, γ, u₂)`. -/
protected inf_eq.{u_1, u_3} {α : Type u_1}
    {γ : Type u_3}
    {u₁ : UniformSpace.{u_3} γ}
    {u₂ : UniformSpace.{u_3} γ}
    let filters := Filter.{u_1} α;
    let pairs := Prod.{u_3, u_3} γ γ;
    let functions := UniformFun.{u_1, u_3} α γ;
    let filters' := Filter.{u_3} pairs;
    let functionUniformSpace := UniformFun.uniformSpace.{u_1, u_3} α γ;
    let uniformFunctions := functionUniformSpace u₁;
    let uniformFunctions' := functionUniformSpace u₂;
    let min := Min.min.{u_3} (UniformSpace.{u_3} γ) (instMinUniformSpace.{u_3} γ);
    let pairs' := Prod.{(max u_3 u_1), (max u_3 u_1)} functions functions;
    let uniformFunctions'' := functionUniformSpace (min u₁ u₂);
    let filters'' := Filter.{(max u_1 u_3)} pairs';
    let pairs'' := Prod.{(max u_3 u_1), u_1} pairs' α;
    let pairs''' := Prod.{(max u_1 u_3), u_1} pairs' α;
    let filters''' := Filter.{(max u_1 u_3)} pairs''';
    let min' :=
      Min.min.{(max u_1 u_3)} (UniformSpace.{(max u_3 u_1)} functions)
        (instMinUniformSpace.{(max u_1 u_3)} functions);
    let mapFilter := Filter.map.{(max u_1 u_3), u_3} pairs'' pairs (UniformFun.phi.{u_1, u_3} α γ);
    let productFilter :=
      SProd.sprod.{(max u_1 u_3), u_1, (max u_1 u_3)} filters'' filters filters'''
        (Filter.instSProd.{(max u_1 u_3), u_1} pairs' α);
    let preservesInf :=
      GaloisConnection.u_inf.{u_3, (max u_1 u_3)} filters' filters'' (uniformity.{u_3} γ u₁)
        (uniformity.{u_3} γ u₂)
        (Lattice.toSemilatticeInf.{u_3} filters'
          (ConditionallyCompleteLattice.toLattice.{u_3} filters'
            (CompleteLattice.toConditionallyCompleteLattice.{u_3} filters'
              (Filter.instCompleteLatticeFilter.{u_3} pairs))))
        (Lattice.toSemilatticeInf.{(max u_1 u_3)} filters''
          (ConditionallyCompleteLattice.toLattice.{(max u_1 u_3)} filters''
            (CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_3)} filters''
              (Filter.instCompleteLatticeFilter.{(max u_1 u_3)} pairs'))))
        (fun 𝓕 : filters' => UniformFun.filter.{u_1, u_3} α γ 𝓕)
        (fun 𝓐 : filters'' =>
          mapFilter (productFilter 𝓐 (Top.top.{u_1} filters (Filter.instTop.{u_1} α)))); :
    Eq.{(max (u_1 + 1) (u_3 + 1))} (UniformSpace.{(max u_3 u_1)} functions) uniformFunctions''
      (min' uniformFunctions uniformFunctions') :=
  UniformSpace.ext.{(max u_1 u_3)} functions uniformFunctions''
    (min' uniformFunctions uniformFunctions') (preservesInf (UniformFun.gc.{u_1, u_3} α γ))
end_theorem

end UniformFun
