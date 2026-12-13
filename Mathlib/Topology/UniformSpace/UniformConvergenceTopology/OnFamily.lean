/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.Cover
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Uniform convergence on a family of sets

For each member of the family, pull back the uniform structure along restriction.
The infimum defines the uniform structure even for the empty family.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_def computable
/-- Basis sets for the uniformity of `𝔖`-convergence: for `S : Set α` and `V : Set (β × β)`,
`gen 𝔖 S V` is the set of pairs `(f, g)` of functions `α →ᵤ[𝔖] β` such that
`∀ x ∈ S, (f x, g x) ∈ V`. Note that the family `𝔖 : Set (Set α)` is only used to specify which
type alias of `α → β` to use here. -/
@[expose] protected
gen.{u_1, u_2}
    {α : Type u_1}
    {β : Type u_2}
    let sets := Set.{u_1} α;
    (𝔖 : Set.{u_1} sets)
    (S : sets)
    let pairType := Prod.{u_2, u_2} β β;
    let sets' := Set.{u_2} pairType;
    (V : sets')
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let pairType' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let first := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let second := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let sets'' := Set.{(max u_2 u_1)} pairType';
    let setOf := Set.ofPred.{(max u_1 u_2)} pairType';
    let mem := Membership.mem.{u_2, u_2} pairType sets' (Set.instMembership.{u_2} pairType);
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x' : familyFun => α → β) equivFunLike familyToFun; :
    sets'' :=
  setOf
    (fun uv : pairType' =>
      ∀ x : α,
        (Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α) S x) →
          mem V (Prod.mk.{u_2, u_2} β β (applyEquiv (first uv) x) (applyEquiv (second uv) x)))
end_def

explicit_theorem
/-- For `S : Set α` and `V : Set (β × β)`, we have
`UniformOnFun.gen 𝔖 S V = (S.domRestrict × S.domRestrict) ⁻¹' (UniformFun.gen S β V)`.
This is the crucial fact for proving that the family `UniformOnFun.gen S V` for `S ∈ 𝔖` and
`V ∈ 𝓤 β` is indeed a basis for the uniformity `α →ᵤ[𝔖] β` endowed with `𝒱(α, β, 𝔖, uβ)`
the uniform structure of `𝔖`-convergence, as defined in `UniformOnFun.uniformSpace`. -/
 protected
gen_eq_preimage_restrict.{u_1, u_2}
    {α : Type u_1}
    {β : Type u_2}
    let sets := Set.{u_1} α;
    {𝔖 : Set.{u_1} sets}
    (S : sets)
    (V : Set.{u_2} (Prod.{u_2, u_2} β β))
    let domain := Set.Elem.{u_1} α S;
    let setMembership := Set.instMembership.{u_1} α;
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let restrict := Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S;
    let uniformGen := UniformFun.gen.{u_1, u_2} domain β;
    let mem := Membership.mem.{u_1, u_1} α sets setMembership;
    let pairType := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let pairType' := Prod.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let pairType'' := Prod.{(max u_1 u_2), (max u_1 u_2)} (∀ _x : domain, β) (∀ _x : domain, β);
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let sets' := Set.{(max u_2 u_1)} pairType;
    let sets'' := Set.{(max u_1 u_2)} pairType;
    let setMembership' := Set.instMembership.{(max u_1 u_2)} pairType;
    let equals := Eq.{(max (u_1 + 1) (u_2 + 1))} sets';
    let compose :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)} familyFun
        (∀ _x : α, β) (∀ _x : domain, β);
    let mapPair :=
      Prod.map.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} familyFun
        (∀ _x : domain, β) familyFun (∀ _x : domain, β);
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let mem' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pairType sets'' setMembership';
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun;
    let preimage :=
      Set.preimage.{(max u_1 u_2), (max u_1 u_2)} pairType' pairType''
        (mapPair (compose restrict applyEquiv) (compose restrict applyEquiv)); :
    equals (genFamily S V) (preimage (uniformGen V)) :=
  Set.ext.{(max u_1 u_2)} pairType (genFamily S V) (preimage (uniformGen V))
    (fun _uv : pairType =>
      Iff.intro (mem' (genFamily S V) _uv) (mem' (preimage (uniformGen V)) _uv)
        (fun h : mem' (genFamily S V) _uv =>
          fun x : domain =>
            h (Subtype.val.{(u_1 + 1)} α (fun x' : α => mem S x') x)
              (Subtype.property.{(u_1 + 1)} α (fun x' : α => mem S x') x))
        (fun h : mem' (preimage (uniformGen V)) _uv =>
          fun x : α =>
            fun hx : mem S x => h (Subtype.mk.{(u_1 + 1)} α (fun x' : α => mem S x') x hx)))
end_theorem

explicit_theorem
/-- `UniformOnFun.gen` is antitone in the first argument and monotone in the second. -/
 protected
gen_mono.{u_1, u_2}
    {α : Type u_1}
    {β : Type u_2}
    let sets := Set.{u_1} α;
    {𝔖 : Set.{u_1} sets}
    {S : sets}
    {S' : sets}
    let pairType := Prod.{u_2, u_2} β β;
    let sets' := Set.{u_2} pairType;
    {V : sets'}
    {V' : sets'}
    (hS : LE.le.{u_1} sets (Set.instLE.{u_1} α) S' S)
    (hV : LE.le.{u_2} sets' (Set.instLE.{u_2} pairType) V V')
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let pairType' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let first := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let second := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let sets'' := Set.{(max u_2 u_1)} pairType';
    let sets''' := Set.{(max u_1 u_2)} pairType';
    let setOrder := Set.instLE.{(max u_1 u_2)} pairType';
    let setMembership := Set.instMembership.{(max u_1 u_2)} pairType';
    let included := LE.le.{(max u_2 u_1)} sets'' setOrder;
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let mem := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pairType' sets''' setMembership;
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun; :
    included (genFamily S V) (genFamily S' V') :=
  fun _uv : pairType' =>
    fun h : mem (genFamily S V) _uv =>
      fun x : α =>
        fun hx : Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α) S' x =>
          hV (Prod.mk.{u_2, u_2} β β (applyEquiv (first _uv) x) (applyEquiv (second _uv) x))
            (h x (hS x hx))
end_theorem

explicit_theorem
/-- If `𝔖 : Set (Set α)` is nonempty and directed and `𝓑` is a filter basis on `β × β`, then the
family `UniformOnFun.gen 𝔖 S V` for `S ∈ 𝔖` and `V ∈ 𝓑` is a filter basis on
`(α →ᵤ[𝔖] β) × (α →ᵤ[𝔖] β)`.
We will show in `has_basis_uniformity_of_basis` that, if `𝓑` is a basis for `𝓤 β`, then the
corresponding filter is the uniformity of `α →ᵤ[𝔖] β`. -/
 protected
isBasis_gen.{u_1, u_2}
    {α : Type u_1}
    {β : Type u_2}
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    (h : Set.Nonempty.{u_1} sets 𝔖)
    let setOrder := Set.instLE.{u_1} α;
    let included := LE.le.{u_1} sets setOrder;
    (h' : DirectedOn.{u_1} sets (fun x1 : sets => fun x2 : sets => included x1 x2) 𝔖)
    let pairType := Prod.{u_2, u_2} β β;
    (𝓑 : FilterBasis.{u_2} pairType)
    let pair := Prod.mk.{u_2, u_2} β β;
    let setMembership := Set.instMembership.{u_1} α;
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let sets'' := Set.{u_2} pairType;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let setMembership' := Set.instMembership.{u_1} sets;
    let setOrder' := Set.instLE.{u_2} pairType;
    let sets''' := Set.{u_2} sets'';
    let setMembership'' := Set.instMembership.{u_2} pairType;
    let setMembership''' := Set.instMembership.{u_2} sets'';
    let pairType' := Prod.{u_1, u_2} sets sets'';
    let first := Prod.fst.{u_1, u_2} sets sets'';
    let second := Prod.snd.{u_1, u_2} sets sets'';
    let mem := Membership.mem.{u_1, u_1} α sets setMembership;
    let included' := LE.le.{u_2} sets'' setOrder';
    let pairType'' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let first' := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let second' := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let mem' := Membership.mem.{u_1, u_1} sets sets' setMembership';
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let sets'''' := Set.{(max u_1 u_2)} pairType'';
    let setOrder'' := Set.instLE.{(max u_1 u_2)} pairType'';
    let mem'' := Membership.mem.{u_2, u_2} pairType sets'' setMembership'';
    let setMembership'''' := Set.instMembership.{(max u_1 u_2)} pairType'';
    let mem''' :=
      Membership.mem.{u_2, u_2} sets'' (FilterBasis.{u_2} pairType)
        (instMembershipSetFilterBasis.{u_2} pairType);
    let mem'''' := Membership.mem.{u_2, u_2} sets'' sets''' setMembership''';
    let included'' := LE.le.{(max u_1 u_2)} sets'''' setOrder'';
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let mem''''' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)} pairType'' sets'''' setMembership'''';
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun; :
    Filter.IsBasis.{(max u_1 u_2), (max (u_1 + 1) (u_2 + 1))} pairType'' pairType'
      (fun SV : pairType' => And (mem' 𝔖 (first SV)) (mem''' 𝓑 (second SV)))
      (fun SV : pairType' => genFamily (first SV) (second SV)) :=
  Filter.IsBasis.mk.{(max u_1 u_2), (max (u_1 + 1) (u_2 + 1))} pairType'' pairType'
    (fun SV : pairType' => And (mem' 𝔖 (first SV)) (mem''' 𝓑 (second SV)))
    (fun SV : pairType' => genFamily (first SV) (second SV))
    (Set.Nonempty.prod.{u_1, u_2} sets sets'' 𝔖 (FilterBasis.sets.{u_2} pairType 𝓑) h
      (FilterBasis.nonempty.{u_2} pairType 𝓑))
    (fun i : pairType' =>
      fun j : pairType' =>
        fun h₁ : And (mem' 𝔖 (first i)) (mem''' 𝓑 (second i)) =>
          fun h₂ : And (mem' 𝔖 (first j)) (mem''' 𝓑 (second j)) =>
            Exists.elim.{(u_1 + 1)} sets
              (fun z : sets =>
                And (mem' 𝔖 z)
                  (And ((fun x1 : sets => fun x2 : sets => included x1 x2) (first i) z)
                    ((fun x1 : sets => fun x2 : sets => included x1 x2) (first j) z)))
              (Exists.{(max (u_1 + 1) (u_2 + 1))} pairType'
                (fun k : pairType' =>
                  And (And (mem' 𝔖 (first k)) (mem''' 𝓑 (second k)))
                    (included'' (genFamily (first k) (second k))
                      (Inter.inter.{(max u_1 u_2)} sets''''
                        (Set.instInter.{(max u_1 u_2)} pairType'') (genFamily (first i) (second i))
                        (genFamily (first j) (second j))))))
              (h' (first i) (And.left (mem' 𝔖 (first i)) (mem''' 𝓑 (second i)) h₁) (first j)
                (And.left (mem' 𝔖 (first j)) (mem''' 𝓑 (second j)) h₂))
              (fun U₃ : sets =>
                fun hU :
                  And (mem' 𝔖 U₃)
                    (And ((fun x1 : sets => fun x2 : sets => included x1 x2) (first i) U₃)
                      ((fun x1 : sets => fun x2 : sets => included x1 x2) (first j) U₃)) =>
                  Exists.elim.{(u_2 + 1)} sets''
                    (fun z : sets'' =>
                      And (mem'''' (FilterBasis.sets.{u_2} pairType 𝓑) z)
                        (included' z
                          (Inter.inter.{u_2} sets'' (Set.instInter.{u_2} pairType) (second i)
                            (second j))))
                    (Exists.{(max (u_1 + 1) (u_2 + 1))} pairType'
                      (fun k : pairType' =>
                        And (And (mem' 𝔖 (first k)) (mem''' 𝓑 (second k)))
                          (included'' (genFamily (first k) (second k))
                            (Inter.inter.{(max u_1 u_2)} sets''''
                              (Set.instInter.{(max u_1 u_2)} pairType'')
                              (genFamily (first i) (second i)) (genFamily (first j) (second j))))))
                    (FilterBasis.inter_sets.{u_2} pairType 𝓑 (second i) (second j)
                      (And.right (mem' 𝔖 (first i)) (mem''' 𝓑 (second i)) h₁)
                      (And.right (mem' 𝔖 (first j)) (mem''' 𝓑 (second j)) h₂))
                    (fun V₃ : sets'' =>
                      fun hV :
                        And (mem'''' (FilterBasis.sets.{u_2} pairType 𝓑) V₃)
                          (included' V₃
                            (Inter.inter.{u_2} sets'' (Set.instInter.{u_2} pairType) (second i)
                              (second j))) =>
                        Exists.intro.{(max (u_1 + 1) (u_2 + 1))} pairType'
                          (fun k : pairType' =>
                            And (And (mem' 𝔖 (first k)) (mem''' 𝓑 (second k)))
                              (included'' (genFamily (first k) (second k))
                                (Inter.inter.{(max u_1 u_2)} sets''''
                                  (Set.instInter.{(max u_1 u_2)} pairType'')
                                  (genFamily (first i) (second i)) (genFamily (first j) (second
                                    j)))))
                          (Prod.mk.{u_1, u_2} sets sets'' U₃ V₃)
                          (And.intro (And (mem' 𝔖 U₃) (mem''' 𝓑 V₃))
                            (included'' (genFamily U₃ V₃)
                              (Inter.inter.{(max u_1 u_2)} sets''''
                                (Set.instInter.{(max u_1 u_2)} pairType'')
                                (genFamily (first i) (second i)) (genFamily (first j) (second j))))
                            (And.intro (mem' 𝔖 U₃) (mem''' 𝓑 V₃)
                              (And.left (mem' 𝔖 U₃)
                                (And
                                  ((fun x1 : sets => fun x2 : sets => included x1 x2) (first i) U₃)
                                  ((fun x1 : sets => fun x2 : sets => included x1 x2) (first j) U₃))
                                hU)
                              (And.left (mem'''' (FilterBasis.sets.{u_2} pairType 𝓑) V₃)
                                (included' V₃
                                  (Inter.inter.{u_2} sets'' (Set.instInter.{u_2} pairType)
                                    (second i) (second j))) hV))
                            (fun x : pairType'' =>
                              fun H : mem''''' (genFamily U₃ V₃) x =>
                                And.intro (mem''''' (genFamily (first i) (second i)) x)
                                  (mem''''' (genFamily (first j) (second j)) x)
                                  (fun x' : α =>
                                    fun hx : mem (first i) x' =>
                                      And.left
                                        (mem'' (second i)
                                          (pair (applyEquiv (first' x) x')
                                            (applyEquiv (second' x) x')))
                                        (mem'' (second j)
                                          (pair (applyEquiv (first' x) x')
                                            (applyEquiv (second' x) x')))
                                        (And.right (mem'''' (FilterBasis.sets.{u_2} pairType 𝓑) V₃)
                                          (included' V₃
                                            (Inter.inter.{u_2} sets'' (Set.instInter.{u_2} pairType)
                                              (second i) (second j))) hV
                                          (pair (applyEquiv (first' x) x')
                                            (applyEquiv (second' x) x'))
                                          (H x'
                                            (And.left
                                              ((fun x1 : sets => fun x2 : sets => included x1 x2)
                                                (first i) U₃)
                                              ((fun x1 : sets => fun x2 : sets => included x1 x2)
                                                (first j) U₃)
                                              (And.right (mem' 𝔖 U₃)
                                                (And
                                                  (
                                                    (fun x1 : sets =>
                                                      fun x2 : sets => included x1 x2) (first i) U₃)
                                                  (
                                                    (fun x1 : sets =>
                                                      fun x2 : sets => included x1 x2) (first j)
                                                        U₃))
                                                hU) x' hx))))
                                  (fun x' : α =>
                                    fun hx : mem (first j) x' =>
                                      And.right
                                        (mem'' (second i)
                                          (pair (applyEquiv (first' x) x')
                                            (applyEquiv (second' x) x')))
                                        (mem'' (second j)
                                          (pair (applyEquiv (first' x) x')
                                            (applyEquiv (second' x) x')))
                                        (And.right (mem'''' (FilterBasis.sets.{u_2} pairType 𝓑) V₃)
                                          (included' V₃
                                            (Inter.inter.{u_2} sets'' (Set.instInter.{u_2} pairType)
                                              (second i) (second j))) hV
                                          (pair (applyEquiv (first' x) x')
                                            (applyEquiv (second' x) x'))
                                          (H x'
                                            (And.right
                                              ((fun x1 : sets => fun x2 : sets => included x1 x2)
                                                (first i) U₃)
                                              ((fun x1 : sets => fun x2 : sets => included x1 x2)
                                                (first j) U₃)
                                              (And.right (mem' 𝔖 U₃)
                                                (And
                                                  (
                                                    (fun x1 : sets =>
                                                      fun x2 : sets => included x1 x2) (first i) U₃)
                                                  (
                                                    (fun x1 : sets =>
                                                      fun x2 : sets => included x1 x2) (first j)
                                                        U₃))
                                                hU) x' hx)))))))))
end_theorem

explicit_instance computable
/-- Uniform structure of `𝔖`-convergence, i.e uniform convergence on the elements of `𝔖`,
declared as an instance on `α →ᵤ[𝔖] β`. It is defined as the infimum, for `S ∈ 𝔖`, of the pullback
by `S.domRestrict`, the map of restriction to `S`, of the uniform structure `𝒰(s, β, uβ)` on
`↥S →ᵤ β`. We will denote it `𝒱(α, β, 𝔖, uβ)`, where `uβ` is the uniform structure on `β`. -/
uniformSpace.{u_1, u_2}
    (α : Type u_1)
    (β : Type u_2)
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let setMembership := Set.instMembership.{u_1} sets;
    let uniformSpaces := UniformSpace.{(max u_2 u_1)} familyFun;
    let uniformInf := instInfSetUniformSpace.{(max u_1 u_2)} familyFun;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let infimum := iInf.{(max u_1 u_2), (u_1 + 1)} uniformSpaces sets uniformInf;
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x' : familyFun => α → β) equivFunLike
        (UniformOnFun.toFun.{u_1, u_2} α β 𝔖); :
    uniformSpaces :=
  infimum
    (fun s : sets =>
      iInf.{(max u_1 u_2), 0} uniformSpaces (mem 𝔖 s) uniformInf
        (fun _x : mem 𝔖 s =>
          UniformSpace.comap.{(max u_1 u_2), (max u_2 u_1)} familyFun
            (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
            (
              Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1)), ((max u_2 u_1) +
                1)}
              familyFun ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
              (
                DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
                  (u_1 + 1))}
                (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                  ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
                ((Set.Elem.{u_1} α s) → β)
                (fun _x' : (Set.Elem.{u_1} α s) → β => UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
                (
                  EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max
                    (u_2 + 1) (u_1 + 1))}
                  (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                    ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
                  ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
                  (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
                    ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)))
                (UniformFun.ofFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
              (
                Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1)
                  (u_1 + 1))}
                familyFun (α → β) ((Set.Elem.{u_1} α s) → β)
                (Set.domRestrict.{u_1, u_2} α (fun _x' : α => β) s) applyEquiv))
            (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α s) β uniformβ)))
end_theorem

explicit_instance computable
/-- Topology of `𝔖`-convergence, i.e uniform convergence on the elements of `𝔖`, declared as an
instance on `α →ᵤ[𝔖] β`. -/
topologicalSpace.{u_1, u_2}
    (α : Type u_1)
    (β : Type u_2)
    [_ as uniformβ : UniformSpace.{u_2} β]
    (𝔖 : Set.{u_1} (Set.{u_1} α))
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖; :
    TopologicalSpace.{(max u_2 u_1)} familyFun :=
  UniformSpace.toTopologicalSpace.{(max u_1 u_2)} familyFun
    (UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ 𝔖)
end_theorem

explicit_theorem
/-- The topology of `𝔖`-convergence is the infimum, for `S ∈ 𝔖`, of topology induced by the map
of `S.domRestrict : (α →ᵤ[𝔖] β) → (↥S →ᵤ β)` of restriction to `S`, where `↥S →ᵤ β` is endowed with
the topology of uniform convergence. -/
 protected
topologicalSpace_eq.{u_1, u_2}
    (α : Type u_1)
    (β : Type u_2)
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun;
    let setMembership := Set.instMembership.{u_1} sets;
    let familyTopology := UniformOnFun.topologicalSpace.{u_1, u_2} α β uniformβ 𝔖;
    let uniformSpaces := UniformSpace.{(max u_1 u_2)} familyFun;
    let topologies := TopologicalSpace.{(max u_2 u_1)} familyFun;
    let topologies' := TopologicalSpace.{(max u_1 u_2)} familyFun;
    let uniformInf := instInfSetUniformSpace.{(max u_1 u_2)} familyFun;
    let toTopology := UniformSpace.toTopologicalSpace.{(max u_1 u_2)} familyFun;
    let topologyLattice := TopologicalSpace.instCompleteLattice.{(max u_1 u_2)} familyFun;
    let equiv' := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let trans := Eq.trans.{(max (u_1 + 1) (u_2 + 1))} topologies;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let congr :=
      congrArg.{(max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)} (sets → topologies) topologies;
    let conditionalLattice :=
      CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)} topologies' topologyLattice;
    let conditionalLattice' :=
      CompleteLattice.toConditionallyCompleteLattice.{(max u_1 u_2)} topologies topologyLattice;
    let equivFunLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv' familyFun (α → β) equivLike';
    let conditionalOrder :=
      ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{(max u_1 u_2)} topologies'
        conditionalLattice;
    let conditionalOrder' :=
      ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{(max u_1 u_2)} topologies
        conditionalLattice';
    let conditionalInfOrder :=
      ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderInf.{(max u_1 u_2)}
        topologies' conditionalOrder;
    let conditionalInfOrder' :=
      ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderInf.{(max u_1 u_2)}
        topologies conditionalOrder';
    let infSet :=
      ConditionallyCompletePartialOrderInf.toInfSet.{(max u_1 u_2)} topologies' conditionalInfOrder;
    let infSet' :=
      ConditionallyCompletePartialOrderInf.toInfSet.{(max u_1 u_2)} topologies conditionalInfOrder';
    let applyEquiv' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv' familyFun (fun _x' : familyFun => α → β) equivFunLike' familyToFun;
    let infimum := iInf.{(max u_1 u_2), (u_1 + 1)} topologies' sets infSet;
    let infimum' := iInf.{(max u_1 u_2), (u_1 + 1)} topologies sets infSet';
    let declaredTopologies :=
        (fun s : sets =>
          iInf.{(max u_1 u_2), 0} topologies' (mem 𝔖 s) infSet
            (fun _x : mem 𝔖 s =>
              TopologicalSpace.induced.{(max u_1 u_2), (max u_2 u_1)} familyFun
                (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
                (Function.comp.{((max u_1 u_2) + 1), (max (u_2 + 1) (u_1 + 1)), ((max u_2 u_1) + 1)}
                  familyFun ((Set.Elem.{u_1} α s) → β)
                  (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
                  (
                    DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 +
                      1) (u_1 + 1))}
                    (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                      ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
                    ((Set.Elem.{u_1} α s) → β)
                    (fun _x' : (Set.Elem.{u_1} α s) → β =>
                      UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
                    (
                      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)),
                        (max (u_2 + 1) (u_1 + 1))}
                      (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                        ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
                      ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)
                      (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
                        ((Set.Elem.{u_1} α s) → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s) β)))
                    (UniformFun.ofFun.{u_1, u_2} (Set.Elem.{u_1} α s) β))
                  (
                    Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1)
                      (u_1 + 1))}
                    familyFun (α → β) ((Set.Elem.{u_1} α s) → β)
                    (Set.domRestrict.{u_1, u_2} α (fun _x' : α => β) s) applyEquiv'))
                (UniformFun.topologicalSpace.{u_1, u_2} (Set.Elem.{u_1} α s) β uniformβ)));
    let restrictedUniformity := fun S : sets =>
      UniformSpace.comap.{(max u_1 u_2), (max u_2 u_1)} familyFun
        (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α S) β)
        (fun f : familyFun =>
          Equiv.toFun.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
            (Set.Elem.{u_1} α S → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α S) β)
            (UniformFun.ofFun.{u_1, u_2} (Set.Elem.{u_1} α S) β)
            (Set.domRestrict.{u_1, u_2} α (fun x : α => β) S (applyEquiv f)))
        (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β uniformβ);
    let localUniformities := fun S : sets =>
      iInf.{(max u_1 u_2), 0} uniformSpaces (mem 𝔖 S) uniformInf
        (fun hS : mem 𝔖 S => restrictedUniformity S);
    let localTopologies := fun S : sets => toTopology (localUniformities S); :
    Eq.{(max (u_1 + 1) (u_2 + 1))} topologies familyTopology (infimum declaredTopologies) :=
  trans familyTopology (infimum' localTopologies) (infimum declaredTopologies)
    (UniformSpace.toTopologicalSpace_iInf.{(max u_1 u_2), (u_1 + 1)}
      familyFun sets localUniformities)
    (congr localTopologies declaredTopologies infimum'
      (funext.{(u_1 + 1), (max (u_1 + 1) (u_2 + 1))} sets (fun S : sets => topologies)
        localTopologies declaredTopologies
        (fun S : sets =>
          UniformSpace.toTopologicalSpace_iInf.{(max u_1 u_2), 0} familyFun (mem 𝔖 S)
            (fun hS : mem 𝔖 S => restrictedUniformity S))))
end_theorem

explicit_theorem protected
hasBasis_uniformity_of_basis_aux₁.{u_1, u_2, u_4}
    (α : Type u_1)
    (β : Type u_2)
    {ι : Type u_4}
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    (𝔖 : Set.{u_1} sets)
    {p : ι → Prop}
    let pairType := Prod.{u_2, u_2} β β;
    let sets' := Set.{u_2} pairType;
    {s : ι → sets'}
    (hb : Filter.HasBasis.{u_2, (u_4 + 1)} pairType ι (uniformity.{u_2} β uniformβ) p s)
    (S : sets)
    let domain := Set.Elem.{u_1} α S;
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let uniformFun := UniformFun.{u_1, u_2} domain β;
    let restrict := Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S;
    let uniformGen := UniformFun.gen.{u_1, u_2} domain β;
    let restrict' := Set.domRestrict.{u_1, u_2} α (fun _x' : α => β) S;
    let uniformSpace := UniformFun.uniformSpace.{u_1, u_2} domain β uniformβ;
    let uniformityFilter := uniformity.{(max u_2 u_1)} uniformFun;
    let pairType' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let pairType'' := Prod.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let pairType''' := Prod.{(max u_1 u_2), (max u_1 u_2)} (∀ _x : domain, β) (∀ _x : domain, β);
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equiv' := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let pairType'''' :=
      Prod.{(max u_1 u_2), (max u_1 u_2)} (∀ _x' : domain, β) (∀ _x' : domain, β);
    let pullbackUniform :=
      UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun (∀ _x : domain, β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let sets'' := Set.{(max u_2 u_1)} pairType';
    let pairType''''' := Prod.{(max u_2 u_1), (max u_2 u_1)} uniformFun uniformFun;
    let hasBasis := Filter.HasBasis.{(max u_1 u_2), (u_4 + 1)} pairType' ι;
    let sets''' := Set.{(max u_1 u_2)} pairType''''';
    let compose :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)} familyFun
        (∀ _x : α, β) (∀ _x : domain, β);
    let compose' :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)} familyFun
        (∀ _x' : α, β) (∀ _x' : domain, β);
    let compose'' :=
      Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)}
        familyFun (∀ _x : α, β) (∀ _x : domain, β);
    let mapPair :=
      Prod.map.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} familyFun
        (∀ _x : domain, β) familyFun (∀ _x : domain, β);
    let mapPair' :=
      Prod.map.{(max u_1 u_2), (max u_1 u_2), (max u_1 u_2), (max u_1 u_2)} familyFun
        (∀ _x' : domain, β) familyFun (∀ _x' : domain, β);
    let compose''' :=
      Function.comp.{(u_4 + 1), (u_2 + 1), (max (u_1 + 1) (u_2 + 1))} ι sets' sets''';
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let equivFunLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv' familyFun (α → β) equivLike';
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun;
    let applyEquiv' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv' familyFun (fun _x' : familyFun => α → β) equivFunLike' familyToFun;
    let preimage :=
      Set.preimage.{(max u_1 u_2), (max u_1 u_2)} pairType'' pairType'''
        (mapPair (compose restrict applyEquiv) (compose restrict applyEquiv));
    let preimage' :=
      Set.preimage.{(max u_1 u_2), (max u_1 u_2)} pairType'' pairType''''
        (mapPair' (compose' restrict' applyEquiv') (compose' restrict' applyEquiv')); :
    hasBasis
      (uniformity.{(max u_2 u_1)} familyFun
        (pullbackUniform (compose'' restrict applyEquiv) uniformSpace)) p
      (fun i : ι => genFamily S (s i)) :=
  Filter.HasBasis.congr.{(max u_1 u_2), (u_4 + 1)} pairType'' ι
    (Filter.comap.{(max u_1 u_2), (max u_1 u_2)} pairType'' pairType'''
      (mapPair (compose restrict applyEquiv) (compose restrict applyEquiv))
      (uniformityFilter uniformSpace)) p (fun i : ι => preimage (compose''' uniformGen s i))
    (Filter.HasBasis.comap.{(max u_1 u_2), (max u_1 u_2), (u_4 + 1)} pairType''' pairType'' ι
      (uniformityFilter uniformSpace) p (compose''' uniformGen s)
      (mapPair (compose restrict applyEquiv) (compose restrict applyEquiv))
      (UniformFun.hasBasis_uniformity_of_basis.{u_1, u_2, (u_4 + 1)} domain β uniformβ ι p s hb)) p
    (fun i : ι => genFamily S (s i)) (fun x : ι => Iff.rfl (p x))
    (fun i : ι =>
      fun _x : p i =>
        Eq.symm.{(max (u_1 + 1) (u_2 + 1))} sets'' (genFamily S (s i))
          (preimage' (uniformGen (s i)))
          (UniformOnFun.gen_eq_preimage_restrict.{u_1, u_2} α β 𝔖 S (s i)))
end_theorem

explicit_theorem protected
hasBasis_uniformity_of_basis_aux₂.{u_1, u_2, u_4}
    (α : Type u_1)
    (β : Type u_2)
    {ι : Type u_4}
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    (𝔖 : Set.{u_1} sets)
    let setOrder := Set.instLE.{u_1} α;
    let included := LE.le.{u_1} sets setOrder;
    (h : DirectedOn.{u_1} sets (fun x1 : sets => fun x2 : sets => included x1 x2) 𝔖)
    {p : ι → Prop}
    let pairType := Prod.{u_2, u_2} β β;
    let sets' := Set.{u_2} pairType;
    {s : ι → sets'}
    (hb : Filter.HasBasis.{u_2, (u_4 + 1)} pairType ι (uniformity.{u_2} β uniformβ) p s)
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let uniformityFilter := uniformity.{(max u_2 u_1)} familyFun;
    let uniformSpaces := UniformSpace.{(max u_1 u_2)} familyFun;
    let basisAtSet :=
      UniformOnFun.hasBasis_uniformity_of_basis_aux₁.{u_1, u_2, u_4} α β ι uniformβ 𝔖 p s hb;
    let pairType' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let sets'' := Set.{(max u_1 u_2)} pairType';
    let filters := Filter.{(max u_1 u_2)} pairType';
    let setOrder' := Set.instLE.{(max u_1 u_2)} pairType';
    let included' := LE.le.{(max u_1 u_2)} sets'' setOrder';
    let conditionalLattice :=
      CompleteLattice.toConditionallyCompleteLattice.{u_2} sets'
        (CompleteBooleanAlgebra.toCompleteLattice.{u_2} sets'
          (CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_2} sets'
            (Set.instCompleteAtomicBooleanAlgebra.{u_2} pairType)));
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let conditionalOrder :=
      ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{u_2} sets'
        conditionalLattice;
    let included'' :=
      LE.le.{(max u_1 u_2)} filters
        (Preorder.toLE.{(max u_1 u_2)} filters
          (PartialOrder.toPreorder.{(max u_1 u_2)} filters
            (Filter.instPartialOrder.{(max u_1 u_2)} pairType')));
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun; :
    DirectedOn.{u_1} sets
      (Order.Preimage.{u_1, (max u_1 u_2)} sets uniformSpaces
        (fun s' : sets =>
          UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun
            (∀ _x : Set.Elem.{u_1} α s', β)
            (Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)}
              familyFun (∀ _x : α, β) (∀ _x : Set.Elem.{u_1} α s', β)
              (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) s') applyEquiv)
            (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α s') β uniformβ))
        (GE.ge.{(max u_1 u_2)} uniformSpaces
          (Preorder.toLE.{(max u_1 u_2)} uniformSpaces
            (PartialOrder.toPreorder.{(max u_1 u_2)} uniformSpaces
              (instPartialOrderUniformSpace.{(max u_1 u_2)} familyFun))))) 𝔖 :=
  DirectedOn.mono.{u_1} sets (fun x1 : sets => fun x2 : sets => included x1 x2)
    (Order.Preimage.{u_1, (max u_1 u_2)} sets uniformSpaces
      (fun s' : sets =>
        UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun (∀ _x : Set.Elem.{u_1} α s', β)
          (Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)}
            familyFun (∀ _x : α, β) (∀ _x : Set.Elem.{u_1} α s', β)
            (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) s') applyEquiv)
          (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α s') β uniformβ))
      (GE.ge.{(max u_1 u_2)} uniformSpaces
        (Preorder.toLE.{(max u_1 u_2)} uniformSpaces
          (PartialOrder.toPreorder.{(max u_1 u_2)} uniformSpaces
            (instPartialOrderUniformSpace.{(max u_1 u_2)} familyFun))))) 𝔖 h
    (fun x : sets =>
      fun x' : sets =>
        fun hst : included x x' =>
          Iff.mpr
            (included''
              (uniformityFilter
                (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun
                  (∀ _x : Set.Elem.{u_1} α x', β)
                  (
                    Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), ((max u_1
                      u_2) + 1)}
                    familyFun (∀ _x : α, β) (∀ _x : Set.Elem.{u_1} α x', β)
                    (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) x') applyEquiv)
                  (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α x') β uniformβ)))
              (uniformityFilter
                (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun
                  (∀ _x : Set.Elem.{u_1} α x, β)
                  (
                    Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), ((max u_1
                      u_2) + 1)}
                    familyFun (∀ _x : α, β) (∀ _x : Set.Elem.{u_1} α x, β)
                    (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) x) applyEquiv)
                  (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α x) β uniformβ))))
            (∀ i' : ι,
              (p i') →
                Exists.{(u_4 + 1)} ι
                  (fun i : ι => And (p i) (included' (genFamily x' (s i)) (genFamily x (s i')))))
            (Filter.HasBasis.le_basis_iff.{(max u_1 u_2), (u_4 + 1), (u_4 + 1)} pairType' ι ι
              (uniformityFilter
                (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun
                  (∀ _x : Set.Elem.{u_1} α x', β)
                  (
                    Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), ((max u_1
                      u_2) + 1)}
                    familyFun (∀ _x : α, β) (∀ _x : Set.Elem.{u_1} α x', β)
                    (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) x') applyEquiv)
                  (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α x') β uniformβ)))
              (uniformityFilter
                (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun
                  (∀ _x : Set.Elem.{u_1} α x, β)
                  (
                    Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), ((max u_1
                      u_2) + 1)}
                    familyFun (∀ _x : α, β) (∀ _x : Set.Elem.{u_1} α x, β)
                    (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) x) applyEquiv)
                  (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α x) β uniformβ))) p
              (fun i : ι => genFamily x' (s i)) p (fun i : ι => genFamily x (s i)) (basisAtSet x')
              (basisAtSet x))
            (fun V : ι =>
              fun hV : p V =>
                Exists.intro.{(u_4 + 1)} ι
                  (fun i : ι => And (p i) (included' (genFamily x' (s i)) (genFamily x (s V)))) V
                  (And.intro (p V) (included' (genFamily x' (s V)) (genFamily x (s V))) hV
                    (UniformOnFun.gen_mono.{u_1, u_2} α β 𝔖 x' x (s V) (s V) hst
                      (subset_rfl.{u_2} sets' (Set.instUsesSetNotationForOrder.{u_2} pairType)
                        (PartialOrder.toPreorder.{u_2} sets'
                          (ConditionallyCompletePartialOrderSup.toPartialOrder.{u_2} sets'
                            (
                  ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup.{u_2}
                              sets' conditionalOrder))) (s V))))))
end_theorem

explicit_theorem
/-- If `𝔖 : Set (Set α)` is nonempty and directed and `𝓑` is a filter basis of `𝓤 β`, then the
uniformity of `α →ᵤ[𝔖] β` admits the family `{(f, g) | ∀ x ∈ S, (f x, g x) ∈ V}` for `S ∈ 𝔖` and
`V ∈ 𝓑` as a filter basis. -/
 protected
hasBasis_uniformity_of_basis.{u_1, u_2, u_4}
    (α : Type u_1)
    (β : Type u_2)
    {ι : Type u_4}
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    (h : Set.Nonempty.{u_1} sets 𝔖)
    (h' :
      DirectedOn.{u_1} sets
        (fun x1 : sets => fun x2 : sets => LE.le.{u_1} sets (Set.instLE.{u_1} α) x1 x2) 𝔖)
    {p : ι → Prop}
    let pairType := Prod.{u_2, u_2} β β;
    let sets'' := Set.{u_2} pairType;
    {s : ι → sets''}
    (hb : Filter.HasBasis.{u_2, (u_4 + 1)} pairType ι (uniformity.{u_2} β uniformβ) p s)
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun;
    let restrictedUniformity :=
      fun S : sets =>
        UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun (∀ _x : Set.Elem.{u_1} α S, β)
          (Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)}
            familyFun (∀ _x : α, β) (∀ _x : Set.Elem.{u_1} α S, β)
            (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) applyEquiv)
          (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β uniformβ);
    let pairType' := Prod.{u_1, u_4} sets ι;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let first := Prod.fst.{u_1, u_4} sets ι;
    let second := Prod.snd.{u_1, u_4} sets ι;
    let setMembership := Set.instMembership.{u_1} sets;
    let familyUniformity := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ 𝔖;
    let uniformityFilter := uniformity.{(max u_2 u_1)} familyFun;
    let uniformityFilter' := uniformity.{(max u_1 u_2)} familyFun;
    let uniformSpaces := UniformSpace.{(max u_1 u_2)} familyFun;
    let uniformInf := instInfSetUniformSpace.{(max u_1 u_2)} familyFun;
    let pairType'' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let pairType''' := Prod.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let sets''' := Set.{(max u_1 u_2)} pairType'';
    let filters := Filter.{(max u_2 u_1)} pairType'';
    let filters' := Filter.{(max u_1 u_2)} pairType''';
    let filters'' := Filter.{(max u_1 u_2)} pairType'';
    let filterInf := Filter.instInfSet.{(max u_1 u_2)} pairType'';
    let filterInf' := Filter.instInfSet.{(max u_1 u_2)} pairType''';
    let trans := Eq.trans.{(max (u_1 + 1) (u_2 + 1))} filters'';
    let congr := congrArg.{((max u_1 u_2) + 1), 1} filters'' Prop;
    let hasBasis := Filter.HasBasis.{(max u_1 u_2), (max (u_1 + 1) (u_4 + 1))} pairType'' pairType';
    let compose := Function.comp.{(u_4 + 1), (u_2 + 1), ((max u_1 u_2) + 1)} ι sets'' sets''';
    let infimum := iInf.{(max u_1 u_2), (u_1 + 1)} filters sets filterInf;
    let infimum' := iInf.{(max u_1 u_2), (u_1 + 1)} filters' sets filterInf';
    let congr' :=
      congrArg.{(max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) + 1)} (sets → filters) filters;
    let castProof :=
      Eq.mpr.{0}
        (hasBasis (uniformityFilter familyUniformity)
          (fun Si : pairType' => And (mem 𝔖 (first Si)) (p (second Si)))
          (fun Si : pairType' => genFamily (first Si) (s (second Si))))
        (hasBasis
          (infimum
            (fun S : sets =>
              iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 S) filterInf'
                (fun _x : mem 𝔖 S => uniformityFilter' (restrictedUniformity S))))
          (fun Si : pairType' => And (mem 𝔖 (first Si)) (p (second Si)))
          (fun Si : pairType' => genFamily (first Si) (s (second Si)))); :
    hasBasis (uniformityFilter familyUniformity)
      (fun Si : pairType' => And (mem 𝔖 (first Si)) (p (second Si)))
      (fun Si : pairType' => genFamily (first Si) (s (second Si))) :=
  castProof
    (congr (uniformityFilter familyUniformity)
      (infimum
        (fun S : sets =>
          iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 S) filterInf'
            (fun _x : mem 𝔖 S => uniformityFilter' (restrictedUniformity S))))
      (fun l : filters'' =>
        hasBasis l (fun Si : pairType' => And (mem 𝔖 (first Si)) (p (second Si)))
          (fun Si : pairType' => genFamily (first Si) (s (second Si))))
      (trans (uniformityFilter familyUniformity)
        (infimum'
          (fun i : sets =>
            uniformityFilter'
              (iInf.{(max u_1 u_2), 0} uniformSpaces (mem 𝔖 i) uniformInf
                (fun _x : mem 𝔖 i => restrictedUniformity i))))
        (infimum
          (fun S : sets =>
            iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 S) filterInf'
              (fun _x : mem 𝔖 S => uniformityFilter' (restrictedUniformity S))))
        (iInf_uniformity.{(max u_1 u_2), (u_1 + 1)} familyFun sets
          (fun S : sets =>
            iInf.{(max u_1 u_2), 0} uniformSpaces (mem 𝔖 S) uniformInf
              (fun _x : mem 𝔖 S => restrictedUniformity S)))
        (congr'
          (fun i : sets =>
            uniformityFilter'
              (iInf.{(max u_1 u_2), 0} uniformSpaces (mem 𝔖 i) uniformInf
                (fun _x : mem 𝔖 i => restrictedUniformity i)))
          (fun S : sets =>
            iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 S) filterInf'
              (fun _x : mem 𝔖 S => uniformityFilter' (restrictedUniformity S)))
          (fun f : sets → filters => infimum (fun S : sets => f S))
          (funext.{(u_1 + 1), (max (u_1 + 1) (u_2 + 1))} sets (fun _x : sets => filters')
            (fun i : sets =>
              uniformityFilter'
                (iInf.{(max u_1 u_2), 0} uniformSpaces (mem 𝔖 i) uniformInf
                  (fun _x : mem 𝔖 i => restrictedUniformity i)))
            (fun S : sets =>
              iInf.{(max u_1 u_2), 0} filters' (mem 𝔖 S) filterInf'
                (fun _x : mem 𝔖 S => uniformityFilter' (restrictedUniformity S)))
            (fun S : sets =>
              iInf_uniformity.{(max u_1 u_2), 0} familyFun (mem 𝔖 S)
                (fun _x : mem 𝔖 S => restrictedUniformity S))))))
    (Filter.hasBasis_biInf_of_directed.{(max u_1 u_2), u_1, u_4} pairType'' sets ι 𝔖 h
      (fun S : sets =>
        uniformityFilter
          (UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun
            (∀ _x : Set.Elem.{u_1} α S, β)
            (
              Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), ((max u_1 u_2) +
                1)}
              familyFun (∀ _x : α, β) (∀ _x : Set.Elem.{u_1} α S, β)
              (Set.domRestrict.{u_1, u_2} α (fun _x : α => β) S) applyEquiv)
            (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α S) β uniformβ)))
      (fun S : sets => compose (genFamily S) s) (fun _x : sets => p)
      (fun S : sets =>
        fun _x : mem 𝔖 S =>
          UniformOnFun.hasBasis_uniformity_of_basis_aux₁.{u_1, u_2, u_4} α β ι uniformβ 𝔖 p s hb S)
      (UniformOnFun.hasBasis_uniformity_of_basis_aux₂.{u_1, u_2, u_4} α β ι uniformβ 𝔖 h' p s hb))
end_theorem

explicit_theorem
/-- If `𝔖 : Set (Set α)` is nonempty and directed, then the uniformity of `α →ᵤ[𝔖] β` admits the
family `{(f, g) | ∀ x ∈ S, (f x, g x) ∈ V}` for `S ∈ 𝔖` and `V ∈ 𝓤 β` as a filter basis. -/
  protected
hasBasis_uniformity.{u_1, u_2}
    (α : Type u_1)
    (β : Type u_2)
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    (h : Set.Nonempty.{u_1} sets 𝔖)
    (h' :
      DirectedOn.{u_1} sets
        (fun x1 : sets => fun x2 : sets => LE.le.{u_1} sets (Set.instLE.{u_1} α) x1 x2) 𝔖)
    let uniformityFilter := uniformity.{u_2} β;
    let pairType := Prod.{u_2, u_2} β β;
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let sets'' := Set.{u_2} pairType;
    let filters := Filter.{u_2} pairType;
    let pairType' := Prod.{u_1, u_2} sets sets'';
    let first := Prod.fst.{u_1, u_2} sets sets'';
    let second := Prod.snd.{u_1, u_2} sets sets'';
    let mem := Membership.mem.{u_1, u_1} sets sets' (Set.instMembership.{u_1} sets);
    let mem' := Membership.mem.{u_2, u_2} sets'' filters (Filter.instMembership.{u_2} pairType);
    let hasBasis :=
      Filter.HasBasis.{(max u_1 u_2), (max (u_1 + 1) (u_2 + 1))}
        (Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun) pairType'; :
    hasBasis
      (uniformity.{(max u_2 u_1)} familyFun (UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ 𝔖))
      (fun SV : pairType' => And (mem 𝔖 (first SV)) (mem' (uniformityFilter uniformβ) (second SV)))
      (fun SV : pairType' => UniformOnFun.gen.{u_1, u_2} α β 𝔖 (first SV) (second SV)) :=
  UniformOnFun.hasBasis_uniformity_of_basis.{u_1, u_2, u_2} α β sets'' uniformβ 𝔖 h h'
    (fun s : sets'' => mem' (uniformityFilter uniformβ) s) (id.{(u_2 + 1)} sets'')
    (Filter.basis_sets.{u_2} pairType (uniformityFilter uniformβ))
end_theorem

end UniformOnFun
