/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.OnFamily
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Bases and restrictions for convergence on a family

Directed families give bases for the uniformity and neighborhoods. For convergence on
finite sets, the underlying map into the product is a uniform embedding.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_theorem
/-- Let `t i` be a nonempty directed subfamily of `𝔖`
such that every `s ∈ 𝔖` is included in some `t i`.
Let `V` bounded by `p` be a basis of entourages of `β`.

Then `UniformOnFun.gen 𝔖 (t i) (V j)` bounded by `p j` is a basis of entourages of `α →ᵤ[𝔖] β`. -/
  protected
hasBasis_uniformity_of_covering_of_basis.{u_1, u_2, u_5, u_6}
    {α : Type u_1}
    {β : Type u_2}
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    {ι : Type u_5}
    {ι' : Type u_6}
    [_ as nonempty : Nonempty.{(u_5 + 1)} ι]
    {t : ι → sets}
    {p : ι' → Prop}
    let pairType := Prod.{u_2, u_2} β β;
    {V : ι' → Set.{u_2} pairType}
    let setMembership := Set.instMembership.{u_1} sets;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    (ht : ∀ i : ι, mem 𝔖 (t i))
    let setOrder := Set.instLE.{u_1} α;
    let included := LE.le.{u_1} sets setOrder;
    (hdir : Directed.{u_1, (u_5 + 1)} sets ι (fun x1 : sets => fun x2 : sets => included x1 x2) t)
    (hex : ∀ s : sets, (mem 𝔖 s) → Exists.{(u_5 + 1)} ι (fun i : ι => included s (t i)))
    (hb : Filter.HasBasis.{u_2, (u_6 + 1)} pairType ι' (uniformity.{u_2} β uniformβ) p V)
    let backward :=
      Iff.mpr (LE.le.{u_1} sets' (Set.instLE.{u_1} sets) (Set.range.{u_1, (u_5 + 1)} sets ι t) 𝔖)
        (∀ y : ι, mem 𝔖 (t y));
    let hne :=
      Set.Nonempty.mono.{u_1} sets (Set.range.{u_1, (u_5 + 1)} sets ι t) 𝔖
        (backward (Set.range_subset_iff.{u_1, (u_5 + 1)} sets ι t 𝔖) ht)
        (Set.range_nonempty.{u_1, (u_5 + 1)} sets ι nonempty t);
    let setMembership' := Set.instMembership.{u_1} α;
    let mem' := Membership.mem.{u_1, u_1} α sets setMembership';
    let hd :=
      fun s₁ : sets =>
        fun hs₁ : mem 𝔖 s₁ =>
          fun s₂ : sets =>
            fun hs₂ : mem 𝔖 s₂ =>
              Exists.elim.{(u_5 + 1)} ι (fun i : ι => included s₁ (t i))
                (Exists.{(u_1 + 1)} sets
                  (fun z : sets =>
                    And (mem 𝔖 z)
                      (And ((fun x1 : sets => fun x2 : sets => included x1 x2) s₁ z)
                        ((fun x1 : sets => fun x2 : sets => included x1 x2) s₂ z)))) (hex s₁ hs₁)
                (fun i₁ : ι =>
                  fun hi₁ : included s₁ (t i₁) =>
                    Exists.elim.{(u_5 + 1)} ι (fun i : ι => included s₂ (t i))
                      (Exists.{(u_1 + 1)} sets
                        (fun z : sets =>
                          And (mem 𝔖 z)
                            (And ((fun x1 : sets => fun x2 : sets => included x1 x2) s₁ z)
                              ((fun x1 : sets => fun x2 : sets => included x1 x2) s₂ z))))
                      (hex s₂ hs₂)
                      (fun i₂ : ι =>
                        fun hi₂ : included s₂ (t i₂) =>
                          Exists.elim.{(u_5 + 1)} ι
                            (fun z : ι =>
                              And ((fun x1 : sets => fun x2 : sets => included x1 x2) (t i₁) (t z))
                                ((fun x1 : sets => fun x2 : sets => included x1 x2) (t i₂) (t z)))
                            (Exists.{(u_1 + 1)} sets
                              (fun z : sets =>
                                And (mem 𝔖 z)
                                  (And ((fun x1 : sets => fun x2 : sets => included x1 x2) s₁ z)
                                    ((fun x1 : sets => fun x2 : sets => included x1 x2) s₂ z))))
                            (hdir i₁ i₂)
                            (fun i : ι =>
                              fun hi :
                                And
                                  ((fun x1 : sets => fun x2 : sets => included x1 x2) (t i₁) (t i))
                                  ((fun x1 : sets => fun x2 : sets => included x1 x2) (t i₂) (t i))
                                =>
                                Exists.intro.{(u_1 + 1)} sets
                                  (fun z : sets =>
                                    And (mem 𝔖 z)
                                      (And ((fun x1 : sets => fun x2 : sets => included x1 x2) s₁ z)
                                        ((fun x1 : sets => fun x2 : sets => included x1 x2) s₂ z)))
                                  (t i)
                                  (And.intro (mem 𝔖 (t i))
                                    (And
                                      ((fun x1 : sets => fun x2 : sets => included x1 x2) s₁ (t i))
                                      ((fun x1 : sets => fun x2 : sets => included x1 x2) s₂ (t i)))
                                    (ht i)
                                    (And.intro
                                      ((fun x1 : sets => fun x2 : sets => included x1 x2) s₁ (t i))
                                      ((fun x1 : sets => fun x2 : sets => included x1 x2) s₂ (t i))
                                      (fun x : α =>
                                        fun hx : mem' s₁ x =>
                                          And.left
                                            ((fun x1 : sets => fun x2 : sets => included x1 x2)
                                              (t i₁) (t i))
                                            ((fun x1 : sets => fun x2 : sets => included x1 x2)
                                              (t i₂) (t i)) hi x (hi₁ x hx))
                                      (fun x : α =>
                                        fun hx : mem' s₂ x =>
                                          And.right
                                            ((fun x1 : sets => fun x2 : sets => included x1 x2)
                                              (t i₁) (t i))
                                            ((fun x1 : sets => fun x2 : sets => included x1 x2)
                                              (t i₂) (t i)) hi x (hi₂ x hx)))))));
    let pairType' := Prod.{u_5, u_6} ι ι';
    let second := Prod.snd.{u_5, u_6} ι ι';
    let first := Prod.fst.{u_5, u_6} ι ι';
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let pairType'' := Prod.{u_1, u_6} sets ι';
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let first' := Prod.fst.{u_1, u_6} sets ι';
    let second' := Prod.snd.{u_1, u_6} sets ι';
    let familyUniformity := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ 𝔖;
    let uniformityFilter := uniformity.{(max u_2 u_1)} familyFun;
    let pairType''' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let sets'' := Set.{(max u_1 u_2)} pairType''';
    let setOrder' := Set.instLE.{(max u_1 u_2)} pairType''';
    let hasBasis :=
      Filter.HasBasis.{(max u_1 u_2), (max (u_5 + 1) (u_6 + 1))} pairType''' pairType';
    let included' := LE.le.{(max u_1 u_2)} sets'' setOrder'; :
    hasBasis (uniformityFilter familyUniformity) (fun i : pairType' => p (second i))
      (fun i : pairType' => genFamily (t (first i)) (V (second i))) :=
  Filter.HasBasis.to_hasBasis.{(max u_1 u_2), (max (u_1 + 1) (u_6 + 1)), (max (u_5 + 1) (u_6 + 1))}
    pairType''' pairType'' pairType' (uniformityFilter familyUniformity)
    (fun Si : pairType'' => And (mem 𝔖 (first' Si)) (p (second' Si)))
    (fun Si : pairType'' => genFamily (first' Si) (V (second' Si)))
    (fun i : pairType' => p (second i))
    (fun i : pairType' => genFamily (t (first i)) (V (second i)))
    (UniformOnFun.hasBasis_uniformity_of_basis.{u_1, u_2, u_6} α β ι' uniformβ 𝔖 hne hd p V hb)
    (fun q : pairType'' =>
      fun hq : And (mem 𝔖 (first' q)) (p (second' q)) =>
        Exists.elim.{(u_5 + 1)} ι (fun i : ι => included (first' q) (t i))
          (Exists.{(max (u_5 + 1) (u_6 + 1))} pairType'
            (fun i' : pairType' =>
              And (p (second i'))
                (included' (genFamily (t (first i')) (V (second i')))
                  (genFamily (first' q) (V (second' q))))))
          (hex (first' q) (And.left (mem 𝔖 (first' q)) (p (second' q)) hq))
          (fun i : ι =>
            fun hi : included (first' q) (t i) =>
              Exists.intro.{(max (u_5 + 1) (u_6 + 1))} pairType'
                (fun i' : pairType' =>
                  And (p (second i'))
                    (included' (genFamily (t (first i')) (V (second i')))
                      (genFamily (first' q) (V (second' q)))))
                (Prod.mk.{u_5, u_6} ι ι' i (second' q))
                (And.intro (p (second' q))
                  (included' (genFamily (t i) (V (second' q)))
                    (genFamily (first' q) (V (second' q))))
                  (And.right (mem 𝔖 (first' q)) (p (second' q)) hq)
                  (UniformOnFun.gen_mono.{u_1, u_2} α β 𝔖 (t i) (first' q) (V (second' q))
                    (V (second' q)) hi (Set.Subset.rfl.{u_2} pairType (V (second' q)))))))
    (fun q : pairType' =>
      fun hq : p (second q) =>
        Exists.intro.{(max (u_1 + 1) (u_6 + 1))} pairType''
          (fun i : pairType'' =>
            And (And (mem 𝔖 (first' i)) (p (second' i)))
              (included' (genFamily (first' i) (V (second' i)))
                (genFamily (t (first q)) (V (second q)))))
          (Prod.mk.{u_1, u_6} sets ι' (t (first q)) (second q))
          (And.intro (And (mem 𝔖 (t (first q))) (p (second q)))
            (included' (genFamily (t (first q)) (V (second q)))
              (genFamily (t (first q)) (V (second q))))
            (And.intro (mem 𝔖 (t (first q))) (p (second q)) (ht (first q)) hq)
            (Set.Subset.rfl.{(max u_1 u_2)} pairType''' (genFamily (t (first q)) (V (second q))))))
end_theorem

explicit_theorem
/-- If `t n` is a monotone sequence of sets in `𝔖`
such that each `s ∈ 𝔖` is included in some `t n`
and `V n` is an antitone basis of entourages of `β`,
then `UniformOnFun.gen 𝔖 (t n) (V n)` is an antitone basis of entourages of `α →ᵤ[𝔖] β`. -/
  protected
hasAntitoneBasis_uniformity.{u_1, u_2, u_5}
    {α : Type u_1}
    {β : Type u_2}
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    {ι : Type u_5}
    [_ as order : Preorder.{u_5} ι]
    [_ as directed : IsDirectedOrder.{u_5} ι (Preorder.toLE.{u_5} ι order)]
    {t : ι → sets}
    let pairType := Prod.{u_2, u_2} β β;
    {V : ι → Set.{u_2} pairType}
    let setMembership := Set.instMembership.{u_1} sets;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    (ht : ∀ n : ι, mem 𝔖 (t n))
    let conditionalLattice :=
      CompleteLattice.toConditionallyCompleteLattice.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets
          (CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets
            (Set.instCompleteAtomicBooleanAlgebra.{u_1} α)));
    let conditionalOrder :=
      ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{u_1} sets
        conditionalLattice;
    (hmono :
      Monotone.{u_5, u_1} ι sets order
        (PartialOrder.toPreorder.{u_1} sets
          (ConditionallyCompletePartialOrderSup.toPartialOrder.{u_1} sets
            (ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup.{u_1} sets
              conditionalOrder))) t)
    (hex :
      ∀ s : sets,
        (mem 𝔖 s) →
          Exists.{(u_5 + 1)} ι (fun n : ι => LE.le.{u_1} sets (Set.instLE.{u_1} α) s (t n)))
    let uniformityFilter := uniformity.{u_2} β;
    (hb : Filter.HasAntitoneBasis.{u_2, u_5} pairType ι order (uniformityFilter uniformβ) V)
    let toBasis :=
      Filter.HasAntitoneBasis.toHasBasis.{u_2, u_5} pairType ι order (uniformityFilter uniformβ) V;
    let this :=
      Filter.HasBasis.nonempty.{u_2, (u_5 + 1)} pairType ι (uniformityFilter uniformβ)
        (fun _x : ι => True) V (toBasis hb);
    let pairType' := Prod.{u_5, u_5} ι ι;
    let first := Prod.fst.{u_5, u_5} ι ι;
    let second := Prod.snd.{u_5, u_5} ι ι;
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let included := LE.le.{u_5} ι (Preorder.toLE.{u_5} ι order);
    let familyUniformity := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ 𝔖;
    let uniformityFilter' := uniformity.{(max u_2 u_1)} familyFun;
    let pairType'' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let sets'' := Set.{(max u_1 u_2)} pairType'';
    let setOrder := Set.instLE.{(max u_1 u_2)} pairType'';
    let antitoneBasis := Filter.HasAntitoneBasis.{(max u_1 u_2), u_5} pairType'' ι order;
    let included' := LE.le.{(max u_1 u_2)} sets'' setOrder; :
    antitoneBasis (uniformityFilter' familyUniformity) (fun n : ι => genFamily (t n) (V n)) :=
  Filter.HasAntitoneBasis.mk.{(max u_1 u_2), u_5} pairType'' ι order
    (uniformityFilter' familyUniformity) (fun n : ι => genFamily (t n) (V n))
    (Filter.HasBasis.to_hasBasis.{(max u_1 u_2), (u_5 + 1), (u_5 + 1)} pairType'' pairType' ι
      (uniformityFilter' familyUniformity) (fun _x : pairType' => True)
      (fun i : pairType' => genFamily (t (first i)) (V (second i))) (fun _x : ι => True)
      (fun n : ι => genFamily (t n) (V n))
      (UniformOnFun.hasBasis_uniformity_of_covering_of_basis.{u_1, u_2, u_5, u_5} α β uniformβ 𝔖 ι ι
        this t (fun _x : ι => True) V ht
        (Monotone.directed_le.{u_5, u_1} ι sets order directed
          (PartialOrder.toPreorder.{u_1} sets
            (ConditionallyCompletePartialOrderSup.toPartialOrder.{u_1} sets
              (ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup.{u_1} sets
                conditionalOrder))) t hmono) hex (toBasis hb))
      (fun i : pairType' =>
        Prod.casesOn.{0, u_5, u_5} ι ι
          (fun x : pairType' =>
            True →
              Exists.{(u_5 + 1)} ι
                (fun i' : ι =>
                  And True
                    (included' (genFamily (t i') (V i')) (genFamily (t (first x)) (V (second x))))))
          i
          (fun k : ι =>
            fun l : ι =>
              fun _x : True =>
                Exists.casesOn.{(u_5 + 1)} ι (fun c : ι => And (included k c) (included l c))
                  (fun _x' : Exists.{(u_5 + 1)} ι (fun c : ι => And (included k c) (included l c))
                    =>
                    Exists.{(u_5 + 1)} ι
                      (fun i' : ι =>
                        And True (included' (genFamily (t i') (V i')) (genFamily (t k) (V l)))))
                  (directed_of.{u_5} ι (fun x1 : ι => fun x2 : ι => included x1 x2) directed k l)
                  (fun n : ι =>
                    fun h : And (included k n) (included l n) =>
                      And.casesOn.{0} (included k n) (included l n)
                        (fun _x' : And (included k n) (included l n) =>
                          Exists.{(u_5 + 1)} ι
                            (fun i' : ι =>
                              And True (included' (genFamily (t i') (V i')) (genFamily (t k) (V
                                l)))))
                        h
                        (fun hkn : included k n =>
                          fun hln : included l n =>
                            Exists.intro.{(u_5 + 1)} ι
                              (fun i' : ι =>
                                And True
                                  (included' (genFamily (t i') (V i')) (genFamily (t k) (V l)))) n
                              (And.intro True
                                (included' (genFamily (t n) (V n)) (genFamily (t k) (V l))) trivial
                                (UniformOnFun.gen_mono.{u_1, u_2} α β 𝔖 (t n) (t k) (V n) (V l)
                                  (hmono k n hkn)
                                  (Filter.HasAntitoneBasis.antitone.{u_2, u_5} pairType ι order
                                    (uniformityFilter uniformβ) V hb l n hln)))))))
      (fun i : ι =>
        fun _x : True =>
          Exists.intro.{(u_5 + 1)} pairType'
            (fun i' : pairType' =>
              And True
                (included' (genFamily (t (first i')) (V (second i'))) (genFamily (t i) (V i))))
            (Prod.mk.{u_5, u_5} ι ι i i)
            (And.intro True (included' (genFamily (t i) (V i)) (genFamily (t i) (V i))) trivial
              (Set.Subset.rfl.{(max u_1 u_2)} pairType'' (genFamily (t i) (V i))))))
    (fun k : ι =>
      fun l : ι =>
        fun h : included k l =>
          UniformOnFun.gen_mono.{u_1, u_2} α β 𝔖 (t l) (t k) (V l) (V k) (hmono k l h)
            (Filter.HasAntitoneBasis.antitone.{u_2, u_5} pairType ι order
              (uniformityFilter uniformβ) V hb k l h))
end_theorem

explicit_theorem protected
isCountablyGenerated_uniformity.{u_1, u_2}
    {α : Type u_1}
    {β : Type u_2}
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let uniformityFilter := uniformity.{u_2} β;
    let pairType := Prod.{u_2, u_2} β β;
    [_ as countablyGenerated :
      Filter.IsCountablyGenerated.{u_2} pairType (uniformityFilter uniformβ)]
    {t : Nat → sets}
    let setMembership := Set.instMembership.{u_1} sets;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    (ht : ∀ n : Nat, mem 𝔖 (t n))
    let conditionalLattice :=
      CompleteLattice.toConditionallyCompleteLattice.{u_1} sets
        (CompleteBooleanAlgebra.toCompleteLattice.{u_1} sets
          (CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} sets
            (Set.instCompleteAtomicBooleanAlgebra.{u_1} α)));
    let conditionalOrder :=
      ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{u_1} sets
        conditionalLattice;
    (hmono :
      Monotone.{0, u_1} Nat sets Nat.instPreorder
        (PartialOrder.toPreorder.{u_1} sets
          (ConditionallyCompletePartialOrderSup.toPartialOrder.{u_1} sets
            (ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup.{u_1} sets
              conditionalOrder))) t)
    (hex :
      ∀ s : sets,
        (mem 𝔖 s) → Exists.{1} Nat (fun n : Nat => LE.le.{u_1} sets (Set.instLE.{u_1} α) s (t n)))
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let sets'' := Set.{u_2} pairType;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let familyUniformity := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ 𝔖;
    let uniformityFilter' := uniformity.{(max u_2 u_1)} familyFun;
    let antitoneBasis := Filter.HasAntitoneBasis.{u_2, 0} pairType Nat Nat.instPreorder;
    let pairType' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let eliminate :=
      Exists.elim.{(u_2 + 1)} (Nat → sets'') (antitoneBasis (uniformityFilter uniformβ)); :
    Filter.IsCountablyGenerated.{(max u_1 u_2)} pairType' (uniformityFilter' familyUniformity) :=
  eliminate
    (Filter.IsCountablyGenerated.{(max u_1 u_2)} pairType' (uniformityFilter' familyUniformity))
    (Filter.exists_antitone_basis.{u_2} pairType (uniformityFilter uniformβ) countablyGenerated)
    (fun _V : Nat → sets'' =>
      fun hV : antitoneBasis (uniformityFilter uniformβ) _V =>
        Filter.HasBasis.isCountablyGenerated.{(max u_1 u_2), 0} pairType' Nat instCountableNat
          (uniformityFilter' familyUniformity) (fun _x : Nat => True)
          (fun n : Nat => genFamily (t n) (_V n))
          (Filter.HasAntitoneBasis.toHasBasis.{(max u_1 u_2), 0} pairType' Nat Nat.instPreorder
            (uniformityFilter' familyUniformity) (fun n : Nat => genFamily (t n) (_V n))
            (UniformOnFun.hasAntitoneBasis_uniformity.{u_1, u_2, 0} α β uniformβ 𝔖 Nat
              Nat.instPreorder
              (SemilatticeSup.instIsDirectedOrder.{0} Nat
                (Lattice.toSemilatticeSup.{0} Nat Nat.instLattice)) t _V ht hmono hex hV)))
end_theorem

explicit_theorem
/-- For `f : α →ᵤ[𝔖] β`, where `𝔖 : Set (Set α)` is nonempty and directed, `𝓝 f` admits the
family `{g | ∀ x ∈ S, (f x, g x) ∈ V}` for `S ∈ 𝔖` and `V ∈ 𝓑` as a filter basis, for any basis
`𝓑` of `𝓤 β`. -/
 protected
hasBasis_nhds_of_basis.{u_1, u_2, u_4}
    (α : Type u_1)
    (β : Type u_2)
    {ι : Type u_4}
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    (f : familyFun)
    (h : Set.Nonempty.{u_1} sets 𝔖)
    (h' :
      DirectedOn.{u_1} sets
        (fun x1 : sets => fun x2 : sets => LE.le.{u_1} sets (Set.instLE.{u_1} α) x1 x2) 𝔖)
    {p : ι → Prop}
    let pairType := Prod.{u_2, u_2} β β;
    {s : ι → Set.{u_2} pairType}
    (hb : Filter.HasBasis.{u_2, (u_4 + 1)} pairType ι (uniformity.{u_2} β uniformβ) p s)
    let pairType' := Prod.{u_1, u_4} sets ι;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β 𝔖;
    let first := Prod.fst.{u_1, u_4} sets ι;
    let second := Prod.snd.{u_1, u_4} sets ι;
    let setMembership := Set.instMembership.{u_1} sets;
    let pairType'' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let pair := Prod.mk.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    let neighborhood :=
      nhds.{(max u_1 u_2)} familyFun (UniformOnFun.topologicalSpace.{u_1, u_2} α β uniformβ 𝔖);
    let sets'' := Set.{(max u_2 u_1)} pairType'';
    let hasBasis := Filter.HasBasis.{(max u_1 u_2), (max (u_1 + 1) (u_4 + 1))} familyFun pairType';
    let setMembership' := Set.instMembership.{(max u_1 u_2)} pairType'';
    let mem' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
        (Prod.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun) sets'' setMembership'; :
    hasBasis (neighborhood f) (fun Si : pairType' => And (mem 𝔖 (first Si)) (p (second Si)))
      (fun Si : pairType' =>
        Set.ofPred.{(max u_1 u_2)} familyFun
          (fun g : familyFun => mem' (genFamily (first Si) (s (second Si))) (pair g f))) :=
  nhds_basis_uniformity.{(max u_1 u_2), (max (u_1 + 1) (u_4 + 1))} familyFun pairType'
    (UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ 𝔖)
    (fun Si : pairType' => And (mem 𝔖 (first Si)) (p (second Si)))
    (fun Si : pairType' => genFamily (first Si) (s (second Si)))
    (UniformOnFun.hasBasis_uniformity_of_basis.{u_1, u_2, u_4} α β ι uniformβ 𝔖 h h' p s hb) f
end_theorem

explicit_theorem
/-- For `f : α →ᵤ[𝔖] β`, where `𝔖 : Set (Set α)` is nonempty and directed, `𝓝 f` admits the
family `{g | ∀ x ∈ S, (f x, g x) ∈ V}` for `S ∈ 𝔖` and `V ∈ 𝓤 β` as a filter basis. -/
 protected
hasBasis_nhds.{u_1, u_2}
    (α : Type u_1)
    (β : Type u_2)
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    (f : familyFun)
    (h : Set.Nonempty.{u_1} sets 𝔖)
    (h' :
      DirectedOn.{u_1} sets
        (fun x1 : sets => fun x2 : sets => LE.le.{u_1} sets (Set.instLE.{u_1} α) x1 x2) 𝔖)
    let uniformityFilter := uniformity.{u_2} β;
    let pairType := Prod.{u_2, u_2} β β;
    let sets'' := Set.{u_2} pairType;
    let filters := Filter.{u_2} pairType;
    let filterMembership := Filter.instMembership.{u_2} pairType;
    let pairType' := Prod.{u_1, u_2} sets sets'';
    let first := Prod.fst.{u_1, u_2} sets sets'';
    let second := Prod.snd.{u_1, u_2} sets sets'';
    let pairType'' := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let pair := Prod.mk.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let mem := Membership.mem.{u_1, u_1} sets sets' (Set.instMembership.{u_1} sets);
    let neighborhood :=
      nhds.{(max u_1 u_2)} familyFun (UniformOnFun.topologicalSpace.{u_1, u_2} α β uniformβ 𝔖);
    let sets''' := Set.{(max u_2 u_1)} pairType'';
    let setMembership := Set.instMembership.{(max u_1 u_2)} pairType'';
    let mem' := Membership.mem.{u_2, u_2} sets'' filters filterMembership;
    let hasBasis := Filter.HasBasis.{(max u_1 u_2), (max (u_1 + 1) (u_2 + 1))} familyFun pairType';
    let mem'' :=
      Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
        (Prod.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun) sets''' setMembership; :
    hasBasis (neighborhood f)
      (fun SV : pairType' => And (mem 𝔖 (first SV)) (mem' (uniformityFilter uniformβ) (second SV)))
      (fun SV : pairType' =>
        Set.ofPred.{(max u_1 u_2)} familyFun
          (fun g : familyFun =>
            mem'' (UniformOnFun.gen.{u_1, u_2} α β 𝔖 (first SV) (second SV)) (pair g f))) :=
  UniformOnFun.hasBasis_nhds_of_basis.{u_1, u_2, u_2} α β sets'' uniformβ 𝔖 f h h'
    (fun s : sets'' => mem' (uniformityFilter uniformβ) s) (id.{(u_2 + 1)} sets'')
    (Filter.basis_sets.{u_2} pairType (uniformityFilter uniformβ))
end_theorem

explicit_theorem
/-- If `S ∈ 𝔖`, then the restriction to `S` is a uniformly continuous map from `α →ᵤ[𝔖] β` to
`↥S →ᵤ β`. -/
 protected
uniformContinuous_restrict.{u_1, u_2}
    (α : Type u_1)
    (β : Type u_2)
    let sets := Set.{u_1} α;
    {s : sets}
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets' := Set.{u_1} sets;
    (𝔖 : sets')
    let setMembership := Set.instMembership.{u_1} sets;
    let mem := Membership.mem.{u_1, u_1} sets sets' setMembership;
    (h : mem 𝔖 s)
    let domain := Set.Elem.{u_1} α s;
    let familyFun := UniformOnFun.{u_1, u_2} α β 𝔖;
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β 𝔖;
    let uniformFun := UniformFun.{u_1, u_2} domain β;
    let restrict := Set.domRestrict.{u_1, u_2} α (fun _x : α => β) s;
    let uniformOfFun := UniformFun.ofFun.{u_1, u_2} domain β;
    let familyUniformity := UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ 𝔖;
    let uniformSpaces := UniformSpace.{(max u_1 u_2)} familyFun;
    let uniformSpace := UniformFun.uniformSpace.{u_1, u_2} domain β uniformβ;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equiv' := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let pullbackUniform := UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} familyFun uniformFun;
    let equiv'' :=
      Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} (domain → β) uniformFun;
    let equivLike'' :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} (domain → β)
        uniformFun;
    let compose :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
        familyFun (∀ _x : α, β) (domain → β);
    let compose' :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_2 + 1) (u_1 + 1)), ((max u_2 u_1) + 1)} familyFun
        (domain → β) uniformFun;
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let equivFunLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv' familyFun (α → β) equivLike';
    let included :=
      LE.le.{(max u_1 u_2)} uniformSpaces
        (Preorder.toLE.{(max u_1 u_2)} uniformSpaces
          (PartialOrder.toPreorder.{(max u_1 u_2)} uniformSpaces
            (instPartialOrderUniformSpace.{(max u_1 u_2)} familyFun)));
    let equivFunLike'' :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
        (u_1 + 1))}
        equiv'' (domain → β) uniformFun equivLike'';
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun;
    let applyEquiv' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv' familyFun (fun _x' : familyFun => α → β) equivFunLike' familyToFun;
    let applyEquiv'' :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equiv'' (domain → β) (fun _x : domain → β => uniformFun) equivFunLike'' uniformOfFun;
    let backward :=
      Iff.mpr
        (UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} familyFun uniformFun familyUniformity
          uniformSpace (compose' applyEquiv'' (compose restrict applyEquiv)))
        (included familyUniformity
          (pullbackUniform (compose' applyEquiv'' (compose restrict applyEquiv)) uniformSpace)); :
    UniformContinuous.{(max u_1 u_2), (max u_2 u_1)} familyFun uniformFun familyUniformity
      uniformSpace (compose' applyEquiv'' (compose restrict applyEquiv)) :=
  backward
    (uniformContinuous_iff_le_comap.{(max u_1 u_2), (max u_1 u_2)} familyFun uniformFun
      familyUniformity uniformSpace (compose' applyEquiv'' (compose restrict applyEquiv)))
    (iInf₂_le.{(max u_1 u_2), (u_1 + 1), 0} uniformSpaces sets (mem 𝔖)
      (instCompleteLatticeUniformSpace.{(max u_1 u_2)} familyFun)
      (fun s' : sets =>
        fun _x : mem 𝔖 s' =>
          UniformSpace.comap.{(max u_1 u_2), (max u_2 u_1)} familyFun
            (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s') β)
            (
              Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1)), ((max u_2 u_1) +
                1)}
              familyFun ((Set.Elem.{u_1} α s') → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s') β)
              (
                DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
                  (u_1 + 1))}
                (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                  ((Set.Elem.{u_1} α s') → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s') β))
                ((Set.Elem.{u_1} α s') → β)
                (fun _x' : (Set.Elem.{u_1} α s') → β =>
                  UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s') β)
                (
                  EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max
                    (u_2 + 1) (u_1 + 1))}
                  (Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
                    ((Set.Elem.{u_1} α s') → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s') β))
                  ((Set.Elem.{u_1} α s') → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s') β)
                  (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
                    ((Set.Elem.{u_1} α s') → β) (UniformFun.{u_1, u_2} (Set.Elem.{u_1} α s') β)))
                (UniformFun.ofFun.{u_1, u_2} (Set.Elem.{u_1} α s') β))
              (
                Function.comp.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1)
                  (u_1 + 1))}
                familyFun (α → β) ((Set.Elem.{u_1} α s') → β)
                (Set.domRestrict.{u_1, u_2} α (fun _x' : α => β) s') applyEquiv'))
            (UniformFun.uniformSpace.{u_1, u_2} (Set.Elem.{u_1} α s') β uniformβ)) s h)
end_theorem

explicit_theorem
isUniformEmbedding_toFun_finite.{u_1, u_2}
    (α : Type u_1)
    (β : Type u_2)
    [_ as uniformβ : UniformSpace.{u_2} β]
    let domainSubsets := Set.{u_1} α;
    let finite := Set.Finite.{u_1} α;
    let setOf := Set.ofPred.{u_1} domainSubsets;
    let family := setOf (fun s : domainSubsets => finite s);
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β family;
    let asFun := familyToFun;
    let familyFun := UniformOnFun.{u_1, u_2} α β family;
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let familyFunctionPairs := Prod.{(max u_2 u_1), (max u_2 u_1)} familyFun familyFun;
    let first := Prod.fst.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let second := Prod.snd.{(max u_1 u_2), (max u_1 u_2)} familyFun familyFun;
    let equivLike :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv familyFun (α → β) equivLike;
    let applyEquiv :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike asFun;
    let pull :=
      fun z : familyFunctionPairs =>
        Prod.mk.{(max u_1 u_2), (max u_1 u_2)} (α → β) (α → β) (applyEquiv (first z))
          (applyEquiv (second z));
    let pair := Prod.mk.{u_2, u_2} β β;
    let ordinaryFunctionPairs := Prod.{(max u_1 u_2), (max u_1 u_2)} (α → β) (α → β);
    let evalPair :=
      fun x : α =>
        fun z : ordinaryFunctionPairs =>
          pair (Prod.fst.{(max u_1 u_2), (max u_1 u_2)} (α → β) (α → β) z x)
            (Prod.snd.{(max u_1 u_2), (max u_1 u_2)} (α → β) (α → β) z x);
    let uniformityFilter := uniformity.{u_2} β;
    let codomainPairs := Prod.{u_2, u_2} β β;
    let pullbackFilter := Filter.comap.{(max u_1 u_2), u_2} ordinaryFunctionPairs codomainPairs;
    let coordinate := fun x : α => pullbackFilter (evalPair x) (uniformityFilter uniformβ);
    let pullbackFilter' := Filter.comap.{(max u_1 u_2), u_2} familyFunctionPairs codomainPairs;
    let compose :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (u_2 + 1)} familyFunctionPairs
        ordinaryFunctionPairs
        codomainPairs;
    let restricted :=
      fun x : α => pullbackFilter' (compose (evalPair x) pull) (uniformityFilter uniformβ);
    let uniformityFilter' := uniformity.{(max u_2 u_1)} (∀ _x : α, β);
    let pointwiseFunctionPairs := Prod.{(max u_2 u_1), (max u_2 u_1)} (∀ _x : α, β) (∀ _x : α, β);
    let first' := Prod.fst.{(max u_2 u_1), (max u_2 u_1)} (∀ _x : α, β) (∀ _x : α, β);
    let second' := Prod.snd.{(max u_2 u_1), (max u_2 u_1)} (∀ _x : α, β) (∀ _x : α, β);
    let pointwiseUniformity :=
      Pi.uniformSpace.{u_2, u_1} α (fun _x : α => β) (fun _x : α => uniformβ);
    let filters := Filter.{(max u_1 u_2)} ordinaryFunctionPairs;
    let filters' := Filter.{(max u_2 u_1)} pointwiseFunctionPairs;
    let filterInf := Filter.instInfSet.{(max u_2 u_1)} pointwiseFunctionPairs;
    let pullbackFilter'' := Filter.comap.{(max u_2 u_1), u_2} pointwiseFunctionPairs codomainPairs;
    let filters'' := Filter.{(max u_1 u_2)} familyFunctionPairs;
    let filterInf' := Filter.instInfSet.{(max u_1 u_2)} familyFunctionPairs;
    let trans := Eq.trans.{(max (u_1 + 1) (u_2 + 1))} filters'';
    let infimum :=
      iInf.{(max u_1 u_2), (u_1 + 1)} filters α (Filter.instInfSet.{(max u_1 u_2)}
        ordinaryFunctionPairs);
    let pullbackFilter''' := Filter.comap.{(max u_1 u_2), (max u_1 u_2)} familyFunctionPairs
      ordinaryFunctionPairs;
    let infimum' := iInf.{(max u_2 u_1), (u_1 + 1)} filters' α filterInf;
    let congr := congrArg.{((max u_1 u_2) + 1), ((max u_1 u_2) + 1)} filters filters'';
    let infimum'' := iInf.{(max u_1 u_2), (u_1 + 1)} filters'' α filterInf';
    let congr' :=
      congrArg.{(max (u_1 + 1) ((max u_1 u_2) + 1)), ((max u_1 u_2) + 1)} (α → filters'') filters'';
    let pullbackUniformity :=
      trans (pullbackFilter''' pull (uniformityFilter' pointwiseUniformity))
        (pullbackFilter''' pull
          (infimum'
            (fun i : α =>
              pullbackFilter'' (fun a : pointwiseFunctionPairs => pair (first' a i) (second' a i))
                (uniformityFilter uniformβ)))) (infimum'' (fun x : α => restricted x))
        (congr (uniformityFilter' pointwiseUniformity)
          (infimum'
            (fun i : α =>
              pullbackFilter'' (fun a : pointwiseFunctionPairs => pair (first' a i) (second' a i))
                (uniformityFilter uniformβ))) (pullbackFilter''' pull)
          (Pi.uniformity.{u_2, u_1} α (fun _x : α => β) (fun _x : α => uniformβ)))
        (trans (pullbackFilter''' pull (infimum (fun i : α => coordinate i)))
          (infimum'' (fun i : α => pullbackFilter''' pull (coordinate i)))
          (infimum'' (fun x : α => restricted x))
          (Filter.comap_iInf.{(max u_1 u_2), (max u_1 u_2), (u_1 + 1)} familyFunctionPairs
            ordinaryFunctionPairs α pull
            coordinate)
          (congr' (fun i : α => pullbackFilter''' pull (coordinate i)) (fun x : α => restricted x)
            infimum''
            (funext.{(u_1 + 1), (max (u_1 + 1) (u_2 + 1))} α (fun _x : α => filters'')
              (fun i : α => pullbackFilter''' pull (coordinate i)) (fun x : α => restricted x)
              (fun x : α =>
                Filter.comap_comap.{u_2, (max u_1 u_2), (max u_1 u_2)} codomainPairs
                  ordinaryFunctionPairs familyFunctionPairs
                  (uniformityFilter uniformβ) pull (evalPair x)))));
    let domainFamilies := Set.{u_1} domainSubsets;
    let setMembership := Set.instMembership.{u_1} α;
    let entourages := Set.{u_2} codomainPairs;
    let filters''' := Filter.{u_2} codomainPairs;
    let setMembership' := Set.instMembership.{u_1} domainSubsets;
    let genFamily := UniformOnFun.gen.{u_1, u_2} α β family;
    let setMembership'' := Set.instMembership.{u_2} codomainPairs;
    let filterMembership := Filter.instMembership.{u_2} codomainPairs;
    let plainFunctionPairs := Prod.{(max u_1 u_2), (max u_1 u_2)} (α → β) (α → β);
    let intersection := Set.iInter.{u_2, (u_1 + 1)} codomainPairs α;
    let uniformBasisIndices := Prod.{u_1, u_2} domainSubsets entourages;
    let first'' := Prod.fst.{u_1, u_2} domainSubsets entourages;
    let second'' := Prod.snd.{u_1, u_2} domainSubsets entourages;
    let mem := Membership.mem.{u_1, u_1} α domainSubsets setMembership;
    let coordinateBasisIndices := Prod.{u_1, (max u_1 u_2)} domainSubsets (∀ _x : α, entourages);
    let first''' := Prod.fst.{u_1, (max u_1 u_2)} domainSubsets (∀ _x : α, entourages);
    let pair' := Prod.mk.{u_1, (max u_1 u_2)} domainSubsets (∀ _x' : α, entourages);
    let second''' := Prod.snd.{u_1, (max u_1 u_2)} domainSubsets (∀ _x' : α, entourages);
    let equiv' := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let mem' := Membership.mem.{u_1, u_1} domainSubsets domainFamilies setMembership';
    let equivLike' :=
      Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let mem'' := Membership.mem.{u_2, u_2} codomainPairs entourages setMembership'';
    let functionEntourages := Set.{(max u_1 u_2)} familyFunctionPairs;
    let setOrder := Set.instLE.{(max u_1 u_2)} familyFunctionPairs;
    let setMembership''' := Set.instMembership.{(max u_1 u_2)} familyFunctionPairs;
    let mem''' := Membership.mem.{u_2, u_2} entourages filters''' filterMembership;
    let intersection' := Set.iInter.{(max u_1 u_2), (u_1 + 1)} familyFunctionPairs α;
    let preimagePair := Set.preimage.{(max u_1 u_2), u_2} familyFunctionPairs codomainPairs;
    let witness := Exists.intro.{(u_1 + 1)} domainSubsets (fun x : domainSubsets => mem' family x);
    let pullbackBasis :=
      Filter.HasBasis.comap.{u_2, (max u_1 u_2), (u_2 + 1)} codomainPairs familyFunctionPairs
        entourages
        (uniformityFilter uniformβ);
    let conditionalLattice :=
      CompleteLattice.toConditionallyCompleteLattice.{u_1} domainSubsets
        (CompleteBooleanAlgebra.toCompleteLattice.{u_1} domainSubsets
          (CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{u_1} domainSubsets
            (Set.instCompleteAtomicBooleanAlgebra.{u_1} α)));
    let compose' :=
      Function.comp.{((max u_1 u_2) + 1), (max (u_1 + 1) (u_2 + 1)), (u_2 + 1)} familyFunctionPairs
        plainFunctionPairs codomainPairs;
    let included := LE.le.{(max u_1 u_2)} functionEntourages setOrder;
    let equivFunLike' :=
      EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1)
        (u_2 + 1))}
        equiv' familyFun (α → β) equivLike';
    let mem'''' := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} familyFunctionPairs
      functionEntourages setMembership''';
    let applyEquiv' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun;
    let applyEquiv'' :=
      DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
        equiv' familyFun (fun _x' : familyFun => α → β) equivFunLike' familyToFun;
    let compareBases :=
      Filter.HasBasis.ext.{(max u_1 u_2), (max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
        familyFunctionPairs coordinateBasisIndices uniformBasisIndices (infimum'' (fun x : α =>
          restricted x))
        (uniformity.{(max u_2 u_1)} familyFun
          (UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ family))
        (fun If : coordinateBasisIndices =>
          And (finite (first''' If))
            (∀ i : α, (mem (first''' If) i) → mem''' (uniformityFilter uniformβ) (second''' If i)))
        (fun If : coordinateBasisIndices =>
          intersection'
            (fun i : α =>
              Set.iInter.{(max u_1 u_2), 0} familyFunctionPairs (mem (first''' If) i)
                (fun _x : mem (first''' If) i =>
                  preimagePair (compose' (evalPair i) pull) (id.{(u_2 + 1)} entourages (second'''
                    If i)))))
        (fun SV : uniformBasisIndices =>
          And (mem' family (first'' SV)) (mem''' (uniformityFilter uniformβ) (second'' SV)))
        (fun SV : uniformBasisIndices => genFamily (first'' SV) (second'' SV))
        (Filter.HasBasis.iInf'.{(max u_1 u_2), u_1, u_2} familyFunctionPairs α (fun _x : α =>
          entourages)
          restricted (fun _x : α => fun s : entourages => mem''' (uniformityFilter uniformβ) s)
          (fun x : α =>
            fun i : entourages => preimagePair (compose (evalPair x) pull) (id.{(u_2 + 1)}
              entourages i))
          (fun x : α =>
            pullbackBasis (fun s : entourages => mem''' (uniformityFilter uniformβ) s)
              (id.{(u_2 + 1)} entourages) (compose (evalPair x) pull)
              (Filter.basis_sets.{u_2} codomainPairs (uniformityFilter uniformβ))))
        (UniformOnFun.hasBasis_uniformity.{u_1, u_2} α β uniformβ family
          (witness (EmptyCollection.emptyCollection.{u_1} domainSubsets
            (Set.instEmptyCollection.{u_1} α))
            (Set.finite_empty.{u_1} α))
          (directedOn_of_sup_mem.{u_1} domainSubsets
            (Lattice.toSemilatticeSup.{u_1} domainSubsets
              (ConditionallyCompleteLattice.toLattice.{u_1} domainSubsets conditionalLattice))
                family
            (fun x : domainSubsets => fun x' : domainSubsets => Set.Finite.union.{u_1} α x x')))
        (fun q : coordinateBasisIndices =>
          fun hq :
            And (finite (first''' q))
              (∀ i : α, (mem (first''' q) i) → mem''' (uniformityFilter uniformβ) (second''' q i))
            =>
            Exists.intro.{(max (u_1 + 1) (u_2 + 1))} uniformBasisIndices
              (fun i' : uniformBasisIndices =>
                And
                  (And (mem' family (first'' i')) (mem''' (uniformityFilter uniformβ) (second''
                    i')))
                  (included (genFamily (first'' i') (second'' i'))
                    (intersection'
                      (fun i : α =>
                        Set.iInter.{(max u_1 u_2), 0} familyFunctionPairs (mem (first''' q) i)
                          (fun _x : mem (first''' q) i =>
                            preimagePair (compose' (evalPair i) pull)
                              (id.{(u_2 + 1)} entourages (second''' q i)))))))
              (Prod.mk.{u_1, u_2} domainSubsets entourages (first''' q)
                (intersection
                  (fun x : α =>
                    Set.iInter.{u_2, 0} codomainPairs (mem (first''' q) x)
                      (fun _x : mem (first''' q) x => second''' q x))))
              (And.intro
                (And (mem' family (first''' q))
                  (mem''' (uniformityFilter uniformβ)
                    (intersection
                      (fun x : α =>
                        Set.iInter.{u_2, 0} codomainPairs (mem (first''' q) x)
                          (fun _x : mem (first''' q) x => second''' q x)))))
                (included
                  (genFamily (first''' q)
                    (intersection
                      (fun x : α =>
                        Set.iInter.{u_2, 0} codomainPairs (mem (first''' q) x)
                          (fun _x : mem (first''' q) x => second''' q x))))
                  (intersection'
                    (fun i : α =>
                      Set.iInter.{(max u_1 u_2), 0} familyFunctionPairs (mem (first''' q) i)
                        (fun _x : mem (first''' q) i =>
                          preimagePair (compose' (evalPair i) pull)
                            (id.{(u_2 + 1)} entourages (second''' q i))))))
                (And.intro (mem' family (first''' q))
                  (mem''' (uniformityFilter uniformβ)
                    (intersection
                      (fun x : α =>
                        Set.iInter.{u_2, 0} codomainPairs (mem (first''' q) x)
                          (fun _x : mem (first''' q) x => second''' q x))))
                  (And.left (finite (first''' q))
                    (∀ i : α,
                      (mem (first''' q) i) → mem''' (uniformityFilter uniformβ) (second''' q i)) hq)
                  (Iff.mpr
                    (mem''' (uniformityFilter uniformβ)
                      (intersection
                        (fun i : α =>
                          Set.iInter.{u_2, 0} codomainPairs (mem (first''' q) i)
                            (fun _x : mem (first''' q) i => second''' q i))))
                    (∀ i : α,
                      (mem (first''' q) i) → mem''' (uniformityFilter uniformβ) (second''' q i))
                    (Filter.biInter_mem.{u_2, u_1} codomainPairs (uniformityFilter uniformβ) α
                      (Prod.snd.{u_1, (max u_1 u_2)} domainSubsets (∀ _x : α, entourages) q)
                        (first''' q)
                      (And.left (finite (first''' q))
                        (∀ i : α,
                          (mem (first''' q) i) → mem''' (uniformityFilter uniformβ) (second''' q i))
                        hq))
                    (And.right (finite (first''' q))
                      (∀ i : α,
                        (mem (first''' q) i) → mem''' (uniformityFilter uniformβ) (second''' q i))
                      hq)))
                (fun _f : familyFunctionPairs =>
                  fun hf :
                    mem''''
                      (genFamily (first''' q)
                        (intersection
                          (fun x : α =>
                            Set.iInter.{u_2, 0} codomainPairs (mem (first''' q) x)
                              (fun _x : mem (first''' q) x => second''' q x)))) _f =>
                    Iff.mpr
                      (mem''''
                        (intersection'
                          (fun i : α =>
                            Set.iInter.{(max u_1 u_2), 0} familyFunctionPairs (mem (first''' q) i)
                              (fun _x : mem (first''' q) i =>
                                preimagePair (compose' (evalPair i) pull)
                                  (id.{(u_2 + 1)} entourages (second''' q i))))) _f)
                      (∀ i : α,
                        ∀ _x : mem (first''' q) i,
                          mem''''
                            (preimagePair (compose' (evalPair i) pull)
                              (id.{(u_2 + 1)} entourages (second''' q i))) _f)
                      (Set.mem_iInter₂.{(max u_1 u_2), (u_1 + 1), 0} familyFunctionPairs α (mem
                        (first''' q))
                        _f
                        (fun i : α =>
                          fun _x : mem (first''' q) i =>
                            preimagePair (compose' (evalPair i) pull)
                              (id.{(u_2 + 1)} entourages (second''' q i))))
                      (fun x : α =>
                        fun hx : mem (first''' q) x =>
                          Iff.mp
                            (mem''
                              (intersection
                                (fun i : α =>
                                  Set.iInter.{u_2, 0} codomainPairs (mem (first''' q) i)
                                    (fun _x : mem (first''' q) i => second''' q i)))
                              (pair (applyEquiv' (first _f) x) (applyEquiv' (second _f) x)))
                            (∀ i : α,
                              ∀ _x : mem (first''' q) i,
                                mem'' (second''' q i)
                                  (pair (applyEquiv'' (first _f) x) (applyEquiv'' (second _f) x)))
                            (Set.mem_iInter₂.{u_2, (u_1 + 1), 0} codomainPairs α (mem (first''' q))
                              (pair (applyEquiv' (first _f) x) (applyEquiv' (second _f) x))
                              (fun i : α => fun _x : mem (first''' q) i => second''' q i)) (hf x hx)
                            x hx))))
        (fun q : uniformBasisIndices =>
          fun hq : And (mem' family (first'' q)) (mem''' (uniformityFilter uniformβ) (second'' q))
            =>
            Exists.intro.{(max (u_1 + 1) (u_2 + 1))} coordinateBasisIndices
              (fun i : coordinateBasisIndices =>
                And
                  (And (finite (first''' i))
                    (∀ i' : α,
                      (mem (first''' i) i') → mem''' (uniformityFilter uniformβ) (second''' i i')))
                  (included
                    (intersection'
                      (fun i' : α =>
                        Set.iInter.{(max u_1 u_2), 0} familyFunctionPairs (mem (first''' i) i')
                          (fun _x : mem (first''' i) i' =>
                            preimagePair (compose' (evalPair i') pull)
                              (id.{(u_2 + 1)} entourages (second''' i i')))))
                    (genFamily (first'' q) (second'' q))))
              (Prod.mk.{u_1, (max u_1 u_2)} domainSubsets (∀ _x : α, entourages) (first'' q)
                (fun _x : α => second'' q))
              (And.intro
                (And (finite (first'' q))
                  (∀ i : α,
                    (mem (first'' q) i) →
                      mem''' (uniformityFilter uniformβ)
                        (second''' (pair' (first'' q) (fun _x' : α => second'' q)) i)))
                (included
                  (intersection'
                    (fun i : α =>
                      Set.iInter.{(max u_1 u_2), 0} familyFunctionPairs (mem (first'' q) i)
                        (fun _x : mem (first'' q) i =>
                          preimagePair (compose' (evalPair i) pull)
                            (id.{(u_2 + 1)} entourages
                              (second''' (pair' (first'' q) (fun _x' : α => second'' q)) i)))))
                  (genFamily (first'' q) (second'' q)))
                (And.intro (finite (first'' q))
                  (∀ i : α,
                    (mem (first'' q) i) →
                      mem''' (uniformityFilter uniformβ)
                        (second''' (pair' (first'' q) (fun _x' : α => second'' q)) i))
                  (And.left (mem' family (first'' q))
                    (mem''' (uniformityFilter uniformβ) (second'' q)) hq)
                  (fun x : α =>
                    fun _x : mem (first'' q) x =>
                      And.right (mem' family (first'' q))
                        (mem''' (uniformityFilter uniformβ) (second'' q)) hq))
                (fun _f : familyFunctionPairs =>
                  fun hf :
                    mem''''
                      (intersection'
                        (fun i : α =>
                          Set.iInter.{(max u_1 u_2), 0} familyFunctionPairs (mem (first'' q) i)
                            (fun _x : mem (first'' q) i =>
                              preimagePair (compose' (evalPair i) pull)
                                (id.{(u_2 + 1)} entourages
                                  (second''' (pair' (first'' q) (fun _x' : α => second'' q)) i)))))
                      _f =>
                    fun x : α =>
                      fun hx : mem (first'' q) x =>
                        Iff.mp
                          (mem''''
                            (intersection'
                              (fun i : α =>
                                Set.iInter.{(max u_1 u_2), 0} familyFunctionPairs (mem (first'' q)
                                  i)
                                  (fun _x : mem (first'' q) i =>
                                    preimagePair (compose' (evalPair i) pull)
                                      (id.{(u_2 + 1)} entourages
                                        (second''' (pair' (first'' q) (fun _x' : α => second'' q))
                                          i)))))
                            _f)
                          (∀ i : α,
                            ∀ _x : mem (first'' q) i,
                              mem''''
                                (preimagePair (compose' (evalPair i) pull)
                                  (id.{(u_2 + 1)} entourages
                                    (second''' (pair' (first'' q) (fun _x' : α => second'' q)) i)))
                                _f)
                          (Set.mem_iInter₂.{(max u_1 u_2), (u_1 + 1), 0} familyFunctionPairs α
                            (mem (first'' q)) _f
                            (fun i : α =>
                              fun _x : mem (first'' q) i =>
                                preimagePair (compose' (evalPair i) pull)
                                  (id.{(u_2 + 1)} entourages
                                    (second''' (pair' (first'' q) (fun _x' : α => second'' q)) i))))
                          hf x hx)));
    let familyFun' := UniformOnFun.{u_1, u_2} α β (setOf (fun s : domainSubsets => finite s));
    let familyToFun' := UniformOnFun.toFun.{u_1, u_2} α β (setOf (fun s : domainSubsets => finite
      s));
    let familyUniformity :=
      UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ (setOf (fun s : domainSubsets => finite s));
    let uniformityFilter'' := uniformity.{(max u_1 u_2)} familyFun';
    let equiv'' := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun' (α → β);
    let equivLike'' :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} familyFun' (α → β);
    let uniformEmbedding :=
      IsUniformEmbedding.{(max u_1 u_2), (max u_1 u_2)} familyFun' (α → β) familyUniformity
        pointwiseUniformity;
    let equivFunLike'' :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
        (u_1 + 1))}
        equiv'' familyFun' (α → β) equivLike'';
    let applyEquiv''' :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equiv'' familyFun' (fun _x : familyFun' => α → β) equivFunLike'' familyToFun'; :
    uniformEmbedding applyEquiv''' :=
  IsUniformEmbedding.mk.{(max u_1 u_2), (max u_1 u_2)} familyFun' (α → β) familyUniformity
    pointwiseUniformity applyEquiv'''
    (IsUniformInducing.mk.{(max u_1 u_2), (max u_1 u_2)} familyFun' (α → β) familyUniformity
      pointwiseUniformity applyEquiv'''
      (trans (pullbackFilter''' pull (uniformity.{(max u_1 u_2)} (α → β) pointwiseUniformity))
        (infimum'' (fun x : α => restricted x)) (uniformityFilter'' familyUniformity)
          pullbackUniformity compareBases))
    (Equiv.injective.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β) asFun)
end_theorem

explicit_theorem
isEmbedding_toFun_finite.{u_1, u_2}
    (α : Type u_1)
    (β : Type u_2)
    [_ as uniformβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let finite := Set.Finite.{u_1} α;
    let setOf := Set.ofPred.{u_1} sets;
    let familyFun := UniformOnFun.{u_1, u_2} α β (setOf (fun s : sets => finite s));
    let familyToFun := UniformOnFun.toFun.{u_1, u_2} α β (setOf (fun s : sets => finite s));
    let familyUniformity :=
      UniformOnFun.uniformSpace.{u_1, u_2} α β uniformβ (setOf (fun s : sets => finite s));
    let familyTopology :=
      UniformOnFun.topologicalSpace.{u_1, u_2} α β uniformβ (setOf (fun s : sets => finite s));
    let equiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} familyFun (α → β);
    let equivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} familyFun (α → β);
    let equivFunLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
        (u_1 + 1))}
        equiv familyFun (α → β) equivLike;
    let applyEquiv :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        equiv familyFun (fun _x : familyFun => α → β) equivFunLike familyToFun; :
    Topology.IsEmbedding.{(max u_1 u_2), (max u_1 u_2)} familyFun (α → β) familyTopology
      (Pi.topologicalSpace.{u_2, u_1} α (fun _x : α => β)
        (fun _x : α => UniformSpace.toTopologicalSpace.{u_2} β uniformβ)) applyEquiv :=
  IsUniformEmbedding.isEmbedding.{(max u_1 u_2), (max u_1 u_2)} familyFun (α → β) familyUniformity
    (Pi.uniformSpace.{u_2, u_1} α (fun _x : α => β) (fun _x : α => uniformβ)) applyEquiv
    (UniformOnFun.isUniformEmbedding_toFun_finite.{u_1, u_2} α β uniformβ)
end_theorem

end UniformOnFun
