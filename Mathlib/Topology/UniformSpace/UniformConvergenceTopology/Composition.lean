/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.UniformFun
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Composition and products for uniform convergence

This file treats precomposition and postcomposition and the uniform equivalences
for product and dependent function codomains.
-/

@[expose] public section

noncomputable section

namespace UniformFun

explicit_theorem
/-- Post-composition by a uniform inducing function is
a uniform inducing function for the uniform structures of uniform convergence.

More precisely, if `f : γ → β` is uniform inducing,
then `(f ∘ ·) : (α →ᵤ γ) → (α →ᵤ β)` is uniform inducing. -/
postcomp_isUniformInducing.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    [_ as uγ : UniformSpace.{u_3} γ] {f : γ → β}
    (hf : IsUniformInducing.{u_3, u_2} γ β uγ uβ f)
    let source := UniformFun.{u_1, u_3} α γ;
    let target := UniformFun.{u_1, u_2} α β;
    let targetUniform := UniformFun.uniformSpace.{u_1, u_2} α β uβ;
    let targetEquivType := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
      (α → β) target;
    let targetEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        (α → β) target;
    let targetFunLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        targetEquivType (α → β) target targetEquivLike;
    let wrapTarget :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        targetEquivType (α → β) (fun _x : α → β => target) targetFunLike
        (UniformFun.ofFun.{u_1, u_2} α β);
    let sourceEquivType := Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let sourceEquivLike :=
      Equiv.instEquivLike.{(max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        source (α → γ);
    let sourceFunLike :=
      EquivLike.toFunLike.{(max (u_3 + 1) (u_1 + 1)),
        (max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        sourceEquivType source (α → γ) sourceEquivLike;
    let unwrapSource :=
      DFunLike.coe.{(max (u_3 + 1) (u_1 + 1)),
        (max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        sourceEquivType source (fun _x : source => α → γ) sourceFunLike
        (UniformFun.toFun.{u_1, u_3} α γ);
    let postcomposePlain := fun g : α → γ =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α γ β f g;
    let postcomposeAfterUnwrap := Function.comp.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_2 + 1))}
        source (α → γ) (α → β) postcomposePlain unwrapSource;
    let postcompose := Function.comp.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
        source (α → β) target wrapTarget postcomposeAfterUnwrap;
    let sourceUniform := UniformFun.uniformSpace.{u_1, u_3} α γ uγ;
    let sourcePair := Prod.{(max u_1 u_3), (max u_1 u_3)} source source;
    let targetPair := Prod.{(max u_2 u_1), (max u_2 u_1)} target target;
    let targetUniformity := uniformity.{(max u_2 u_1)} target targetUniform;
    let sourceUniformity := uniformity.{(max u_1 u_3)} source sourceUniform;
    let postcomposePair := Prod.map.{(max u_1 u_3), (max u_1 u_2), (max u_1 u_3), (max u_1 u_2)}
      source target source target postcompose postcompose;
    let pullbackUniformity := Filter.comap.{(max u_1 u_3), (max u_2 u_1)}
      sourcePair targetPair postcomposePair targetUniformity;
    let codomainPair := Prod.{u_2, u_2} β β;
    let entourageSets := Set.{u_2} codomainPair;
    let codomainUniformity := uniformity.{u_2} β uβ;
    let isEntourage := fun V : entourageSets =>
      Membership.mem.{u_2, u_2} entourageSets (Filter.{u_2} codomainPair)
        (Filter.instMembership.{u_2} codomainPair) codomainUniformity V;
    let targetBasisSet := UniformFun.gen.{u_1, u_2} α β;
    let pullbackBasisSet := fun V : entourageSets =>
      Set.preimage.{(max u_1 u_3), (max u_2 u_1)} sourcePair targetPair
        postcomposePair (targetBasisSet V);
    let domainPreimage :=
      Set.preimage.{u_3, u_2} (Prod.{u_3, u_3} γ γ) codomainPair
        (Prod.map.{u_3, u_2, u_3, u_2} γ β γ β f f); :
    IsUniformInducing.{(max u_1 u_3), (max u_1 u_2)} source target sourceUniform
      targetUniform postcompose :=
  IsUniformInducing.mk.{(max u_1 u_3), (max u_1 u_2)} source target sourceUniform
    targetUniform postcompose
    (Filter.HasBasis.eq_of_same_basis.{(max u_1 u_3), (u_2 + 1)}
      sourcePair entourageSets pullbackUniformity
      sourceUniformity isEntourage pullbackBasisSet
      (Filter.HasBasis.comap.{(max u_2 u_1), (max u_1 u_3), (u_2 + 1)}
        targetPair sourcePair entourageSets targetUniformity
        isEntourage targetBasisSet postcomposePair
        (UniformFun.hasBasis_uniformity.{u_1, u_2} α β uβ))
      (UniformFun.hasBasis_uniformity_of_basis.{u_1, u_3, (u_2 + 1)} α γ uγ entourageSets
        isEntourage domainPreimage
        (IsUniformInducing.basis_uniformity.{u_3, u_2, (u_2 + 1)} γ β uγ uβ f hf entourageSets
          isEntourage (id.{(u_2 + 1)} entourageSets)
          (Filter.basis_sets.{u_2} codomainPair codomainUniformity))))
end_theorem

explicit_theorem
/-- Post-composition by a uniform embedding is
a uniform embedding for the uniform structures of uniform convergence.

More precisely, if `f : γ → β` is a uniform embedding,
then `(f ∘ ·) : (α →ᵤ γ) → (α →ᵤ β)` is a uniform embedding. -/
protected postcomp_isUniformEmbedding.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    [_ as uγ : UniformSpace.{u_3} γ] {f : γ → β}
    (hf : IsUniformEmbedding.{u_3, u_2} γ β uγ uβ f)
    let source := UniformFun.{u_1, u_3} α γ;
    let target := UniformFun.{u_1, u_2} α β;
    let targetUniform := UniformFun.uniformSpace.{u_1, u_2} α β uβ;
    let targetEquivType := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
      (α → β) target;
    let targetEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        (α → β) target;
    let targetFunLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        targetEquivType (α → β) target targetEquivLike;
    let wrapTarget :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        targetEquivType (α → β) (fun _x : α → β => target) targetFunLike
        (UniformFun.ofFun.{u_1, u_2} α β);
    let sourceEquivType := Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let sourceEquivLike :=
      Equiv.instEquivLike.{(max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        source (α → γ);
    let sourceFunLike :=
      EquivLike.toFunLike.{(max (u_3 + 1) (u_1 + 1)),
        (max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        sourceEquivType source (α → γ) sourceEquivLike;
    let unwrapSource :=
      DFunLike.coe.{(max (u_3 + 1) (u_1 + 1)),
        (max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        sourceEquivType source (fun _x : source => α → γ) sourceFunLike
        (UniformFun.toFun.{u_1, u_3} α γ);
    let postcomposePlain := fun g : α → γ =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α γ β f g;
    let postcomposeAfterUnwrap := Function.comp.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_2 + 1))}
        source (α → γ) (α → β) postcomposePlain unwrapSource;
    let postcompose := Function.comp.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
        source (α → β) target wrapTarget postcomposeAfterUnwrap;
    let sourceUniform := UniformFun.uniformSpace.{u_1, u_3} α γ uγ; :
    IsUniformEmbedding.{(max u_1 u_3), (max u_1 u_2)} source target sourceUniform
      targetUniform postcompose :=
  IsUniformEmbedding.mk.{(max u_1 u_3), (max u_1 u_2)} source target sourceUniform
    targetUniform postcompose
    (UniformFun.postcomp_isUniformInducing.{u_1, u_2, u_3} α β γ uβ uγ f
      (IsUniformEmbedding.isUniformInducing.{u_3, u_2} γ β uγ uβ f hf))
    (fun g : source => fun h : source =>
      fun H : Eq.{((max u_1 u_2) + 1)} target (postcompose g) (postcompose h) =>
        funext.{(u_1 + 1), (u_3 + 1)} α (fun _x : α => γ) g h
          (fun x : α =>
            IsUniformEmbedding.injective.{u_3, u_2} γ β uγ uβ f hf (g x) (h x)
              (congrFun.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β)
                (postcompose g) (postcompose h) H x)))
end_theorem

explicit_theorem
/-- If `u` is a uniform structures on `β` and `f : γ → β`, then
`𝒰(α, γ, comap f u) = comap (fun g ↦ f ∘ g) 𝒰(α, γ, u₁)`. -/
protected comap_eq.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    {f : γ → β}
    let source := UniformFun.{u_1, u_3} α γ;
    let target := UniformFun.{u_1, u_2} α β;
    let targetUniform := UniformFun.uniformSpace.{u_1, u_2} α β uβ;
    let targetEquivType := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
      (α → β) target;
    let targetEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        (α → β) target;
    let targetFunLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        targetEquivType (α → β) target targetEquivLike;
    let wrapTarget :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        targetEquivType (α → β) (fun _x : α → β => target) targetFunLike
        (UniformFun.ofFun.{u_1, u_2} α β);
    let sourceEquivType := Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let sourceEquivLike :=
      Equiv.instEquivLike.{(max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        source (α → γ);
    let sourceFunLike :=
      EquivLike.toFunLike.{(max (u_3 + 1) (u_1 + 1)),
        (max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        sourceEquivType source (α → γ) sourceEquivLike;
    let unwrapSource :=
      DFunLike.coe.{(max (u_3 + 1) (u_1 + 1)),
        (max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        sourceEquivType source (fun _x : source => α → γ) sourceFunLike
        (UniformFun.toFun.{u_1, u_3} α γ);
    let postcomposePlain := fun g : α → γ =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α γ β f g;
    let postcomposeAfterUnwrap := Function.comp.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_2 + 1))}
        source (α → γ) (α → β) postcomposePlain unwrapSource;
    let postcompose := Function.comp.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
        source (α → β) target wrapTarget postcomposeAfterUnwrap;
    let domainComap := UniformSpace.comap.{u_3, u_2} γ β f uβ;
    let sourceUniform := UniformFun.uniformSpace.{u_1, u_3} α γ domainComap;
    let postcomposeComap :=
      UniformSpace.comap.{(max u_1 u_3), (max u_1 u_2)} (α → γ) (α → β)
        postcomposePlain targetUniform;
    let domainPair := Prod.{u_3, u_3} γ γ;
    let domainUniformity := Filter.comap.{u_3, u_2} domainPair (Prod.{u_2, u_2} β β)
      (Prod.map.{u_3, u_2, u_3, u_2} γ β γ β f f) (uniformity.{u_2} β uβ);
    let sourceUniformStructures := UniformSpace.{(max u_3 u_1)} source; :
    Eq.{(max (u_1 + 1) (u_3 + 1))} sourceUniformStructures sourceUniform postcomposeComap :=
  Eq.symm.{(max (u_3 + 1) (u_1 + 1))} sourceUniformStructures postcomposeComap sourceUniform
    (IsUniformInducing.comap_uniformSpace.{(max u_3 u_1), (max u_2 u_1)} source target
      sourceUniform targetUniform postcompose
      (UniformFun.postcomp_isUniformInducing.{u_1, u_2, u_3} α β γ uβ domainComap f
        (IsUniformInducing.mk.{u_3, u_2} γ β domainComap uβ f
          (rfl.{(u_3 + 1)} (Filter.{u_3} domainPair) domainUniformity))))
end_theorem

explicit_theorem
/-- Post-composition by a uniformly continuous function is uniformly continuous on `α →ᵤ β`.

More precisely, if `f : γ → β` is uniformly continuous, then `(fun g ↦ f ∘ g) : (α →ᵤ γ) → (α →ᵤ β)`
is uniformly continuous. -/
protected postcomp_uniformContinuous.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    [_ as uγ : UniformSpace.{u_3} γ] {f : γ → β}
    let continuousF := UniformContinuous.{u_3, u_2} γ β uγ uβ f;
    (hf : continuousF)
    let source := UniformFun.{u_1, u_3} α γ;
    let target := UniformFun.{u_1, u_2} α β;
    let targetUniform := UniformFun.uniformSpace.{u_1, u_2} α β uβ;
    let targetEquivType := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
      (α → β) target;
    let targetEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        (α → β) target;
    let targetFunLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        targetEquivType (α → β) target targetEquivLike;
    let wrapTarget :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        targetEquivType (α → β) (fun _x : α → β => target) targetFunLike
        (UniformFun.ofFun.{u_1, u_2} α β);
    let sourceEquivType := Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let sourceEquivLike :=
      Equiv.instEquivLike.{(max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        source (α → γ);
    let sourceFunLike :=
      EquivLike.toFunLike.{(max (u_3 + 1) (u_1 + 1)),
        (max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        sourceEquivType source (α → γ) sourceEquivLike;
    let unwrapSource :=
      DFunLike.coe.{(max (u_3 + 1) (u_1 + 1)),
        (max (u_3 + 1) (u_1 + 1)), (max (u_3 + 1) (u_1 + 1))}
        sourceEquivType source (fun _x : source => α → γ) sourceFunLike
        (UniformFun.toFun.{u_1, u_3} α γ);
    let postcomposePlain := fun g : α → γ =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α γ β f g;
    let postcomposeAfterUnwrap := Function.comp.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_2 + 1))}
        source (α → γ) (α → β) postcomposePlain unwrapSource;
    let postcompose := Function.comp.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
        source (α → β) target wrapTarget postcomposeAfterUnwrap;
    let sourceUniform := UniformFun.uniformSpace.{u_1, u_3} α γ uγ;
    let domainComap := UniformSpace.comap.{u_3, u_2} γ β f uβ;
    let postcomposeContinuous := UniformContinuous.{(max u_1 u_3), (max u_1 u_2)} source target
      sourceUniform targetUniform postcompose;
    let postcomposeComap := UniformSpace.comap.{(max u_1 u_3), (max u_1 u_2)} source target
      postcompose targetUniform;
    let domainUniformStructures := UniformSpace.{u_3} γ;
    let domainUniformLE := Preorder.toLE.{u_3} domainUniformStructures
      (PartialOrder.toPreorder.{u_3} domainUniformStructures
        (instPartialOrderUniformSpace.{u_3} γ));
    let sourceUniformStructures := UniformSpace.{(max u_1 u_3)} source;
    let sourceUniformLE := Preorder.toLE.{(max u_1 u_3)} sourceUniformStructures
      (PartialOrder.toPreorder.{(max u_1 u_3)} sourceUniformStructures
        (instPartialOrderUniformSpace.{(max u_1 u_3)} source)); :
    postcomposeContinuous :=
  Iff.mpr postcomposeContinuous
    (LE.le.{(max u_1 u_3)} sourceUniformStructures sourceUniformLE sourceUniform postcomposeComap)
    (uniformContinuous_iff_le_comap.{(max u_1 u_3), (max u_1 u_2)} source target
      sourceUniform targetUniform postcompose)
    (le_of_le_of_eq.{(max u_1 u_3)} sourceUniformStructures sourceUniform
      (UniformFun.uniformSpace.{u_1, u_3} α γ domainComap) postcomposeComap sourceUniformLE
      (UniformFun.mono.{u_1, u_3} α γ uγ domainComap
        (Iff.mp continuousF (LE.le.{u_3} domainUniformStructures domainUniformLE uγ domainComap)
          (uniformContinuous_iff_le_comap.{u_3, u_2} γ β uγ uβ f) hf))
      (UniformFun.comap_eq.{u_1, u_2, u_3} α β γ uβ f))
end_theorem

explicit_def computable
/-- Turn a uniform isomorphism `γ ≃ᵤ β` into a uniform isomorphism `(α →ᵤ γ) ≃ᵤ (α →ᵤ β)` by
post-composing. -/
@[expose] protected congrRight.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    [_ as uγ : UniformSpace.{u_3} γ]
    (e : UniformEquiv.{u_3, u_2} γ β uγ uβ)
    let source := UniformFun.{u_1, u_3} α γ;
    let target := UniformFun.{u_1, u_2} α β;
    let sourceUniform := UniformFun.uniformSpace.{u_1, u_3} α γ uγ;
    let targetUniform := UniformFun.uniformSpace.{u_1, u_2} α β uβ;
    let pointEquiv := UniformEquiv.toEquiv.{u_3, u_2} γ β uγ uβ e; :
    UniformEquiv.{(max u_3 u_1), (max u_2 u_1)} source target sourceUniform targetUniform :=
  UniformEquiv.mk.{(max u_1 u_3), (max u_1 u_2)} source target sourceUniform targetUniform
    (Equiv.piCongrRight.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α (fun _x : α => γ)
      (fun _x : α => β) (fun _x : α => pointEquiv))
    (UniformFun.postcomp_uniformContinuous.{u_1, u_2, u_3} α β γ uβ uγ
      (Equiv.toFun.{(u_3 + 1), (u_2 + 1)} γ β pointEquiv)
      (UniformEquiv.uniformContinuous.{u_3, u_2} γ β uγ uβ e))
    (UniformFun.postcomp_uniformContinuous.{u_1, u_3, u_2} α γ β uγ uβ
      (Equiv.invFun.{(u_3 + 1), (u_2 + 1)} γ β pointEquiv)
      (UniformEquiv.uniformContinuous.{u_2, u_3} β γ uβ uγ
        (UniformEquiv.symm.{u_3, u_2} γ β uγ uβ e)))
end_def

explicit_theorem
/-- Pre-composition by any function is uniformly continuous for the uniform structures of
uniform convergence.

More precisely, for any `f : γ → α`, the function `(· ∘ f) : (α →ᵤ β) → (γ →ᵤ β)` is uniformly
continuous. -/
protected precomp_uniformContinuous.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    {f : γ → α}
    let source := UniformFun.{u_1, u_2} α β;
    let target := UniformFun.{u_3, u_2} γ β;
    let sourceUniform := UniformFun.uniformSpace.{u_1, u_2} α β uβ;
    let targetUniform := UniformFun.uniformSpace.{u_3, u_2} γ β uβ;
    let targetEquivType := Equiv.{(max (u_3 + 1) (u_2 + 1)), (max (u_2 + 1) (u_3 + 1))}
      (γ → β) target;
    let targetEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_3 + 1)), (max (u_2 + 1) (u_3 + 1))}
        (γ → β) target;
    let targetFunLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_3 + 1)),
        (max (u_2 + 1) (u_3 + 1)), (max (u_2 + 1) (u_3 + 1))}
        targetEquivType (γ → β) target targetEquivLike;
    let wrapTarget :=
      DFunLike.coe.{(max (u_2 + 1) (u_3 + 1)),
        (max (u_2 + 1) (u_3 + 1)), (max (u_2 + 1) (u_3 + 1))}
        targetEquivType (γ → β) (fun _x : γ → β => target) targetFunLike
        (UniformFun.ofFun.{u_3, u_2} γ β);
    let sourceEquivType := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
      source (α → β);
    let sourceEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        source (α → β);
    let sourceFunLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        sourceEquivType source (α → β) sourceEquivLike;
    let unwrapSource :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        sourceEquivType source (fun _x : source => α → β) sourceFunLike
        (UniformFun.toFun.{u_1, u_2} α β);
    let precompose := fun g : source =>
      wrapTarget (Function.comp.{(u_3 + 1), (u_1 + 1), (u_2 + 1)} γ α β (unwrapSource g) f);
    let precomposeContinuous :=
      UniformContinuous.{(max u_1 u_2), (max u_2 u_3)} source target
        sourceUniform targetUniform precompose;
    let sourcePair := Prod.{(max u_2 u_1), (max u_2 u_1)} source source;
    let targetPair := Prod.{(max u_2 u_3), (max u_2 u_3)} target target;
    let sourceBasis := UniformFun.gen.{u_1, u_2} α β;
    let targetBasis := UniformFun.gen.{u_3, u_2} γ β;
    let codomainPair := Prod.{u_2, u_2} β β;
    let entourageSets := Set.{u_2} codomainPair;
    let codomainUniformity := uniformity.{u_2} β uβ;
    let isEntourage := fun V : entourageSets =>
      Membership.mem.{u_2, u_2} entourageSets (Filter.{u_2} codomainPair)
        (Filter.instMembership.{u_2} codomainPair) codomainUniformity V;
    let sourceMem := Membership.mem.{(max u_1 u_2), (max u_1 u_2)} sourcePair
      (Set.{(max u_1 u_2)} sourcePair) (Set.instMembership.{(max u_1 u_2)} sourcePair);
    let targetMem := Membership.mem.{(max u_2 u_3), (max u_2 u_3)} targetPair
      (Set.{(max u_2 u_3)} targetPair) (Set.instMembership.{(max u_2 u_3)} targetPair);
    let precomposePair := Prod.map.{(max u_1 u_2), (max u_2 u_3), (max u_1 u_2), (max u_2 u_3)}
      source target source target precompose precompose;
    let mapsEntourages := fun U : entourageSets => fun V : entourageSets => ∀ uv : sourcePair,
      sourceMem (sourceBasis U) uv → targetMem (targetBasis V) (precomposePair uv);
    let entourageWitness := fun V : entourageSets => fun U : entourageSets =>
      And (isEntourage U) (mapsEntourages U V); :
    precomposeContinuous :=
  Iff.mpr precomposeContinuous
    (∀ V : entourageSets, isEntourage V → Exists.{(u_2 + 1)} entourageSets (entourageWitness V))
    (Filter.HasBasis.tendsto_iff.{(max u_1 u_2), (max u_2 u_3), (u_2 + 1), (u_2 + 1)}
      sourcePair targetPair entourageSets entourageSets
      (uniformity.{(max u_2 u_1)} source sourceUniform)
      isEntourage sourceBasis (uniformity.{(max u_2 u_3)} target targetUniform)
      isEntourage targetBasis precomposePair
      (UniformFun.hasBasis_uniformity.{u_1, u_2} α β uβ)
      (UniformFun.hasBasis_uniformity.{u_3, u_2} γ β uβ))
    (fun V : entourageSets => fun hV : isEntourage V =>
      Exists.intro.{(u_2 + 1)} entourageSets (entourageWitness V) V
        (And.intro (isEntourage V) (mapsEntourages V V) hV
          (fun uv : sourcePair => fun huv : sourceMem (sourceBasis V) uv =>
            fun x : γ => huv (f x))))
end_theorem

explicit_def computable
/-- Turn a bijection `γ ≃ α` into a uniform isomorphism
`(γ →ᵤ β) ≃ᵤ (α →ᵤ β)` by pre-composing. -/
@[expose] protected congrLeft.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    (e : Equiv.{(u_3 + 1), (u_1 + 1)} γ α)
    let source := UniformFun.{u_3, u_2} γ β;
    let target := UniformFun.{u_1, u_2} α β;
    let sourceUniform := UniformFun.uniformSpace.{u_3, u_2} γ β uβ;
    let targetUniform := UniformFun.uniformSpace.{u_1, u_2} α β uβ; :
    UniformEquiv.{(max u_2 u_3), (max u_2 u_1)} source target sourceUniform targetUniform :=
  UniformEquiv.mk.{(max u_2 u_3), (max u_1 u_2)} source target sourceUniform targetUniform
    (Equiv.arrowCongr.{(u_3 + 1), (u_2 + 1), (u_1 + 1), (u_2 + 1)} γ β α β e
      (Equiv.refl.{(u_2 + 1)} β))
    (UniformFun.precomp_uniformContinuous.{u_3, u_2, u_1} γ β α uβ
      (Equiv.invFun.{(u_3 + 1), (u_1 + 1)} γ α e))
    (UniformFun.precomp_uniformContinuous.{u_1, u_2, u_3} α β γ uβ
      (Equiv.toFun.{(u_3 + 1), (u_1 + 1)} γ α e))
end_def

explicit_theorem
/-- The natural map `UniformFun.toFun` from `α →ᵤ β` to `α → β` is uniformly continuous.

In other words, the uniform structure of uniform convergence is finer than that of pointwise
convergence, aka the product uniform structure. -/
protected uniformContinuous_toFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    [_ as uβ : UniformSpace.{u_2} β]
    let source := UniformFun.{u_1, u_2} α β;
    let sourceUniform := UniformFun.uniformSpace.{u_1, u_2} α β uβ;
    let pointwiseUniform := Pi.uniformSpace.{u_2, u_1} α (fun _x : α => β) (fun _x : α => uβ);
    let sourceEquivType := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
      source (α → β);
    let sourceEquivLike :=
      Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        source (α → β);
    let sourceFunLike :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        sourceEquivType source (α → β) sourceEquivLike;
    let unwrapSource :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)),
        (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        sourceEquivType source (fun _x : source => α → β) sourceFunLike
        (UniformFun.toFun.{u_1, u_2} α β);
    let toFunContinuous := UniformContinuous.{(max u_1 u_2), (max u_1 u_2)} source (α → β)
      sourceUniform pointwiseUniform unwrapSource; :
    toFunContinuous :=
  Iff.mpr toFunContinuous
    (∀ i : α, UniformContinuous.{(max u_1 u_2), u_2} source β sourceUniform uβ
      (fun g : source => unwrapSource g i))
    (uniformContinuous_pi.{u_2, u_1, (max u_1 u_2)} α (fun _x : α => β) (fun _x : α => uβ)
      source sourceUniform unwrapSource)
    (fun x : α => UniformFun.uniformContinuous_eval.{u_1, u_2} α β uβ x)
end_theorem

explicit_instance
/-- The topology of uniform convergence is T₂. -/
instT2Space.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    [_ as uβ : UniformSpace.{u_2} β]
    let codomainTopology := UniformSpace.toTopologicalSpace.{u_2} β uβ;
    [_ as hausdorff : T2Space.{u_2} β codomainTopology]
    let source := UniformFun.{u_1, u_2} α β;
    let sourceTopology := UniformFun.topologicalSpace.{u_1, u_2} α β uβ;
    let pointwiseUniform := Pi.uniformSpace.{u_2, u_1} α (fun _x : α => β) (fun _x : α => uβ);
    let pointwiseTopology :=
      UniformSpace.toTopologicalSpace.{(max u_2 u_1)} (α → β) pointwiseUniform;
    let toFunEquiv := UniformFun.toFun.{u_1, u_2} α β;
    let toPlainFunction := Equiv.toFun.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
      source (α → β) toFunEquiv; :
    T2Space.{(max u_2 u_1)} source sourceTopology :=
  T2Space.of_injective_continuous.{(max u_1 u_2), (max u_2 u_1)} source (α → β)
    sourceTopology pointwiseTopology
    (Pi.t2Space.{u_2, u_1} α (fun _x : α => β) (fun _x : α => codomainTopology)
      (fun _x : α => hausdorff)) toPlainFunction
    (Equiv.injective.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
      source (α → β) toFunEquiv)
    (UniformContinuous.continuous.{(max u_2 u_1), (max u_2 u_1)} source (α → β)
      (UniformFun.uniformSpace.{u_1, u_2} α β uβ) pointwiseUniform toPlainFunction
      (UniformFun.uniformContinuous_toFun.{u_1, u_2} α β uβ))
end_theorem

explicit_theorem
/-- The topology of uniform convergence indeed gives the same notion of convergence as
`TendstoUniformly`. -/
protected tendsto_iff_tendstoUniformly.{u_1, u_2, u_4} {α : Type u_1}
    {β : Type u_2}
    {ι : Type u_4}
    {p : Filter.{u_4} ι}
    [_ as inst : UniformSpace.{u_2} β]
    {F : ι → UniformFun.{u_1, u_2} α β}
    {f : UniformFun.{u_1, u_2} α β}
    let toFunEquivType :=
      Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} (UniformFun.{u_1, u_2} α β)
        (α → β);
    let toFunLikeOfEquiv :=
      EquivLike.toFunLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1)
        (u_1 + 1))}
        toFunEquivType (UniformFun.{u_1, u_2} α β) (α → β);
    let coeToFunEquiv :=
      DFunLike.coe.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
        toFunEquivType (UniformFun.{u_1, u_2} α β) (fun _x : UniformFun.{u_1, u_2} α β => α → β);
    let toFunDictionary :=
      toFunLikeOfEquiv
        (Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))}
          (UniformFun.{u_1, u_2} α β) (α → β));
    let unwrap := coeToFunEquiv toFunDictionary (UniformFun.toFun.{u_1, u_2} α β);
    let inBasicNeighborhood :=
      fun V : Set.{u_2} (Prod.{u_2, u_2} β β) =>
        fun g : UniformFun.{u_1, u_2} α β =>
          Membership.mem.{(max u_1 u_2), (max u_1 u_2)}
            (Prod.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
              (UniformFun.{u_1, u_2} α β))
            (Set.{(max u_2 u_1)}
              (Prod.{(max u_2 u_1), (max u_2 u_1)} (UniformFun.{u_1, u_2} α β)
                (UniformFun.{u_1, u_2} α β)))
            (Set.instMembership.{(max u_1 u_2)}
              (Prod.{(max u_2 u_1), (max u_2 u_1)} (UniformFun.{u_1, u_2} α β)
                (UniformFun.{u_1, u_2} α β))) (UniformFun.gen.{u_1, u_2} α β V)
            (Prod.mk.{(max u_1 u_2), (max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
              (UniformFun.{u_1, u_2} α β) f g);
    let basicNeighborhood :=
      fun V : Set.{u_2} (Prod.{u_2, u_2} β β) =>
        Set.ofPred.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β) (inBasicNeighborhood V); :
    Iff
      (Filter.Tendsto.{u_4, (max u_1 u_2)} ι (UniformFun.{u_1, u_2} α β) F p
        (nhds.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
          (UniformFun.topologicalSpace.{u_1, u_2} α β inst) f))
      (TendstoUniformly.{u_1, u_2, u_4} α β ι inst
        (Function.comp.{(u_4 + 1), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} ι
          (UniformFun.{u_1, u_2} α β) (α → β) unwrap F) (unwrap f) p) :=
  Filter.HasBasis.tendsto_right_iff.{u_4, (max u_1 u_2), (u_2 + 1)} ι (UniformFun.{u_1, u_2} α β)
    (Set.{u_2} (Prod.{u_2, u_2} β β)) p
    (nhds.{(max u_1 u_2)} (UniformFun.{u_1, u_2} α β)
      (UniformFun.topologicalSpace.{u_1, u_2} α β inst) f)
    (Membership.mem.{u_2, u_2} (Set.{u_2} (Prod.{u_2, u_2} β β))
      (Filter.{u_2} (Prod.{u_2, u_2} β β)) (Filter.instMembership.{u_2} (Prod.{u_2, u_2} β β))
      (uniformity.{u_2} β inst)) basicNeighborhood F (UniformFun.hasBasis_nhds.{u_1, u_2} α β inst
        f)
end_theorem

explicit_def computable
/-- The natural bijection between `α → β × γ` and `(α → β) × (α → γ)`, upgraded to a uniform
isomorphism between `α →ᵤ β × γ` and `(α →ᵤ β) × (α →ᵤ γ)`. -/
@[expose] protected uniformEquivProdArrow.{u_1, u_2, u_3} {α : Type u_1}
    {β : Type u_2}
    {γ : Type u_3}
    [_ as inst : UniformSpace.{u_2} β]
    [_ as inst' : UniformSpace.{u_3} γ]
    let leftFunctionSpace := UniformFun.uniformSpace.{u_1, u_2} α β inst;
    let rightFunctionSpace := UniformFun.uniformSpace.{u_1, u_3} α γ inst';
    let productValuedFunctions := UniformFun.{u_1, (max u_3 u_2)} α (Prod.{u_2, u_3} β γ);
    let pairedWrappedFunctions :=
      Prod.{(max u_2 u_1), (max u_3 u_1)} (UniformFun.{u_1, u_2} α β) (UniformFun.{u_1, u_3} α γ);
    let targetSpace :=
      instUniformSpaceProd.{(max u_1 u_2), (max u_1 u_3)} (UniformFun.{u_1, u_2} α β)
        (UniformFun.{u_1, u_3} α γ) leftFunctionSpace rightFunctionSpace;
    let spacesOnProduct := UniformSpace.{(max u_3 u_2)} (Prod.{u_2, u_3} β γ);
    let ordinaryProductValuedFunctions := ∀ _x : α, Prod.{u_2, u_3} β γ;
    let pairedFunctions := Prod.{(max u_2 u_1), (max u_3 u_1)} (∀ _x : α, β) (∀ _x : α, γ);
    let functionSpaceEq :=
      Eq.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1))} (UniformSpace.{(max (max u_1 u_2) u_3)}
        ordinaryProductValuedFunctions);
    let symmFunctionSpaceEq :=
      Eq.symm.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1))}
        (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions);
    let comapCodomainFst :=
      UniformSpace.comap.{(max u_2 u_3), u_2} (Prod.{u_2, u_3} β γ) β (Prod.fst.{u_2, u_3} β γ);
    let comapCodomainSnd :=
      UniformSpace.comap.{(max u_2 u_3), u_3} (Prod.{u_2, u_3} β γ) γ (Prod.snd.{u_2, u_3} β γ);
    let wrappedSpaceEq :=
      Eq.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1))}
        (UniformSpace.{(max (max u_3 u_2) u_1)} productValuedFunctions);
    let infOnProduct :=
      Min.min.{(max u_2 u_3)} spacesOnProduct (instMinUniformSpace.{(max u_2 u_3)} (Prod.{u_2, u_3}
        β γ));
    let comapFromPairToLeft :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max u_1 u_2)} pairedWrappedFunctions
        (UniformFun.{u_1, u_2} α β);
    let comapFromPairToRight :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max u_1 u_3)} pairedWrappedFunctions
        (UniformFun.{u_1, u_3} α γ);
    let splittingEquivType :=
      Equiv.{(max (max (u_2 + 1) (u_3 + 1)) (u_1 + 1)), (max ((max u_3 u_1) + 1) ((max u_2 u_1) +
        1))}
        ordinaryProductValuedFunctions pairedFunctions;
    let splittingEquivLike :=
      Equiv.instEquivLike.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)), (max (max (u_1 + 1) (u_2 +
        1)) (u_3 + 1))}
        ordinaryProductValuedFunctions pairedFunctions;
    let comapFromProductValued := UniformSpace.comap.{(max (max u_1 u_2) u_3), (max (max u_1 u_2)
      u_3)} ordinaryProductValuedFunctions pairedFunctions;
    let composeFromProductValuedLeft :=
      Function.comp.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1), ((max u_1 u_2) +
        1)}
        ordinaryProductValuedFunctions pairedFunctions;
    let composeFromProductValuedRight :=
      Function.comp.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1), ((max u_1 u_3) +
        1)}
        ordinaryProductValuedFunctions pairedFunctions;
    let infOnFunctionSpaces :=
      Min.min.{(max (max u_1 u_2) u_3)} (UniformSpace.{(max (max u_1 u_2) u_3)}
        ordinaryProductValuedFunctions)
        (instMinUniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions);
    let transToWrappedEq :=
      instTransEq.{0, (max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)), (max (max (u_1 + 1) (u_2 + 1))
        (u_3 + 1))}
        (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
        (UniformSpace.{(max (max u_3 u_2) u_1)} productValuedFunctions);
    let liftedCodomainFst :=
      UniformFun.uniformSpace.{u_1, (max u_3 u_2)} α (Prod.{u_2, u_3} β γ) (comapCodomainFst inst);
    let liftedCodomainSnd :=
      UniformFun.uniformSpace.{u_1, (max u_3 u_2)} α (Prod.{u_2, u_3} β γ) (comapCodomainSnd inst');
    let infOnWrappedSpaces :=
      Min.min.{(max (max u_1 u_2) u_3)} (UniformSpace.{(max (max u_3 u_2) u_1)}
        productValuedFunctions)
        (instMinUniformSpace.{(max (max u_1 u_2) u_3)} productValuedFunctions);
    let composeToLeftFunctions := composeFromProductValuedLeft (UniformFun.{u_1, u_2} α β);
    let composeToRightFunctions := composeFromProductValuedRight (UniformFun.{u_1, u_3} α γ);
    let infOnPairedSpaces :=
      Min.min.{(max (max u_1 u_2) u_3)} (UniformSpace.{(max (max u_1 u_2) u_3)} pairedFunctions)
        (instMinUniformSpace.{(max (max u_1 u_2) u_3)} pairedFunctions);
    let coeSplittingEquiv :=
      DFunLike.coe.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)), (max (max (u_1 + 1) (u_2 + 1)) (u_3
        + 1)), (max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1))}
        splittingEquivType ordinaryProductValuedFunctions;
    let splittingFunLikeOfEquiv :=
      EquivLike.toFunLike.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)), (max (max (u_1 + 1) (u_2 +
        1)) (u_3 + 1)), (max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1))}
        splittingEquivType ordinaryProductValuedFunctions;
    let infWithCodomainFst := infOnProduct (comapCodomainFst inst);
    let comapFunctionFst :=
      comapFromPairToLeft
        (Prod.fst.{(max u_2 u_1), (max u_3 u_1)} (UniformFun.{u_1, u_2} α β)
          (UniformFun.{u_1, u_3} α γ));
    let comapFunctionSnd :=
      comapFromPairToRight
        (Prod.snd.{(max u_2 u_1), (max u_3 u_1)} (UniformFun.{u_1, u_2} α β)
          (UniformFun.{u_1, u_3} α γ));
    let composeFunctionFst :=
      composeToLeftFunctions
        (Prod.fst.{(max u_2 u_1), (max u_3 u_1)} (UniformFun.{u_1, u_2} α β)
          (UniformFun.{u_1, u_3} α γ));
    let composeFunctionSnd :=
      composeToRightFunctions
        (Prod.snd.{(max u_2 u_1), (max u_3 u_1)} (UniformFun.{u_1, u_2} α β)
          (UniformFun.{u_1, u_3} α γ));
    let splitCodomainSpace := infWithCodomainFst (comapCodomainSnd inst');
    let coeSplittingToPair := coeSplittingEquiv (fun _x : ordinaryProductValuedFunctions =>
      pairedFunctions);
    let liftedSplitCodomain := UniformFun.uniformSpace.{u_1, (max u_3 u_2)} α (Prod.{u_2, u_3} β γ)
      splitCodomainSpace;
    let splittingFunLike := splittingFunLikeOfEquiv pairedFunctions splittingEquivLike;
    let infWithFunctionFst := infOnPairedSpaces (comapFunctionFst leftFunctionSpace);
    let infOfLiftedProjections := infOnWrappedSpaces liftedCodomainFst liftedCodomainSnd;
    let splitTargetSpace := infWithFunctionFst (comapFunctionSnd rightFunctionSpace);
    let splitFunctions :=
      coeSplittingToPair splittingFunLike
        (Equiv.arrowProdEquivProdArrow.{u_1, u_2, u_3} α (fun _x : α => β) (fun _x : α => γ));
    let comapSplitFst :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max u_1 u_2)} ordinaryProductValuedFunctions
        (UniformFun.{u_1, u_2} α β)
        (composeFunctionFst splitFunctions);
    let comapSplitSnd :=
      UniformSpace.comap.{(max (max u_1 u_2) u_3), (max u_1 u_3)} ordinaryProductValuedFunctions
        (UniformFun.{u_1, u_3} α γ)
        (composeFunctionSnd splitFunctions);
    let iteratedComapFst := comapFromProductValued splitFunctions (comapFunctionFst
      leftFunctionSpace);
    let iteratedComapSnd := comapFromProductValued splitFunctions (comapFunctionSnd
      rightFunctionSpace);
    let comapSplitTarget := comapFromProductValued splitFunctions splitTargetSpace;
    let pullbackUniformityEq :=
      congrArg.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)), (max (max (u_1 + 1) (u_2 + 1)) (u_3 +
        1))}
      (UniformSpace.{(max (max u_3 u_2) u_1)} productValuedFunctions)
      (Filter.{(max (max u_1 u_2) u_3)}
        (Prod.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)} productValuedFunctions
          productValuedFunctions))
      comapSplitTarget liftedSplitCodomain (UniformSpace.uniformity.{(max (max u_1 u_2) u_3)}
        productValuedFunctions)
      (
        Trans.trans.{0, 0, 0, ((max (max u_1 u_2) u_3) + 1), ((max (max u_3 u_2) u_1) + 1), ((max
          (max u_3 u_2) u_1) + 1)}
        (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
        (UniformSpace.{(max (max u_3 u_2) u_1)} productValuedFunctions)
        (UniformSpace.{(max (max u_3 u_2) u_1)} productValuedFunctions) functionSpaceEq
          wrappedSpaceEq wrappedSpaceEq (transToWrappedEq wrappedSpaceEq)
        comapSplitTarget infOfLiftedProjections liftedSplitCodomain
        (
          Trans.trans.{0, 0, 0, ((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1),
            ((max (max u_3 u_2) u_1) + 1)}
          (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
          (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
          (UniformSpace.{(max (max u_3 u_2) u_1)} productValuedFunctions) functionSpaceEq
            functionSpaceEq functionSpaceEq (transToWrappedEq functionSpaceEq) comapSplitTarget
          (infOnFunctionSpaces iteratedComapFst iteratedComapSnd) infOfLiftedProjections
          (UniformSpace.comap_inf.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)}
            ordinaryProductValuedFunctions pairedFunctions
            (comapFunctionFst leftFunctionSpace) (comapFunctionSnd rightFunctionSpace)
              splitFunctions)
          (
            congrArg₂.{((max (max u_1 u_2) u_3) + 1), ((max (max u_1 u_2) u_3) + 1), ((max (max
              u_1 u_2) u_3) + 1)}
            (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
            (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
            (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
              infOnFunctionSpaces iteratedComapFst liftedCodomainFst
            iteratedComapSnd liftedCodomainSnd
            (Eq.trans.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1))}
              (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
                iteratedComapFst (comapSplitFst leftFunctionSpace)
              liftedCodomainFst
              (symmFunctionSpaceEq (comapSplitFst leftFunctionSpace) iteratedComapFst
                (
                  UniformSpace.comap_comap.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3),
                    (max u_1 u_2)}
                  ordinaryProductValuedFunctions pairedFunctions (UniformFun.{u_1, u_2} α β)
                leftFunctionSpace splitFunctions
                  (Prod.fst.{(max u_2 u_1), (max u_3 u_1)} (UniformFun.{u_1, u_2} α β)
                    (UniformFun.{u_1, u_3} α γ))))
              (symmFunctionSpaceEq liftedCodomainFst (comapSplitFst leftFunctionSpace)
                (UniformFun.comap_eq.{u_1, u_2, (max u_2 u_3)} α β (Prod.{u_2, u_3} β γ) inst
                  (Prod.fst.{u_2, u_3} β γ))))
            (Eq.trans.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1))}
              (UniformSpace.{(max (max u_1 u_2) u_3)} ordinaryProductValuedFunctions)
                iteratedComapSnd (comapSplitSnd rightFunctionSpace)
              liftedCodomainSnd
              (symmFunctionSpaceEq (comapSplitSnd rightFunctionSpace) iteratedComapSnd
                (
                  UniformSpace.comap_comap.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3),
                    (max u_1 u_3)}
                  ordinaryProductValuedFunctions pairedFunctions (UniformFun.{u_1, u_3} α γ)
                rightFunctionSpace splitFunctions
                  (Prod.snd.{(max u_2 u_1), (max u_3 u_1)} (UniformFun.{u_1, u_2} α β)
                    (UniformFun.{u_1, u_3} α γ))))
              (symmFunctionSpaceEq liftedCodomainSnd (comapSplitSnd rightFunctionSpace)
                (UniformFun.comap_eq.{u_1, u_3, (max u_2 u_3)} α γ (Prod.{u_2, u_3} β γ) inst'
                  (Prod.snd.{u_2, u_3} β γ))))))
        (Eq.symm.{(max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1))}
          (UniformSpace.{(max (max u_3 u_2) u_1)} productValuedFunctions) liftedSplitCodomain
            infOfLiftedProjections
          (UniformFun.inf_eq.{u_1, (max u_2 u_3)} α (Prod.{u_2, u_3} β γ) (comapCodomainFst inst)
            (comapCodomainSnd inst'))));
    let inducingProof :=
      IsUniformInducing.mk.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)} productValuedFunctions
        pairedWrappedFunctions
      liftedSplitCodomain
      (Min.min.{(max (max u_1 u_2) u_3)} (UniformSpace.{(max (max u_1 u_2) u_3)}
        pairedWrappedFunctions)
        (instMinUniformSpace.{(max (max u_1 u_2) u_3)} pairedWrappedFunctions) (comapFunctionFst
          leftFunctionSpace) (comapFunctionSnd rightFunctionSpace))
      splitFunctions
      pullbackUniformityEq; :
    UniformEquiv.{(max (max u_3 u_2) u_1), (max (max u_3 u_1) (max u_2 u_1))} productValuedFunctions
      pairedWrappedFunctions
      (UniformFun.uniformSpace.{u_1, (max u_2 u_3)} α (Prod.{u_2, u_3} β γ)
        (instUniformSpaceProd.{u_2, u_3} β γ inst inst')) targetSpace :=
  Equiv.toUniformEquivOfIsUniformInducing.{(max (max u_1 u_2) u_3), (max (max u_1 u_2) u_3)}
    productValuedFunctions pairedWrappedFunctions
    (UniformFun.uniformSpace.{u_1, (max u_2 u_3)} α (Prod.{u_2, u_3} β γ)
      (instUniformSpaceProd.{u_2, u_3} β γ inst inst')) targetSpace
    (Equiv.arrowProdEquivProdArrow.{u_1, u_2, u_3} α (fun _x : α => β) (fun _x : α => γ))
    inducingProof
end_def

explicit_def computable
/-- The natural bijection between `α → Π i, δ i` and `Π i, α → δ i`, upgraded to a uniform
isomorphism between `α →ᵤ (Π i, δ i)` and `Π i, α →ᵤ δ i`. -/
@[expose] protected uniformEquivPiComm.{u_1, u_4, u_5} (α : Type u_1)
    {ι : Type u_4}
    (δ : ι → Type u_5)
    [_ as inst : ∀ i : ι, UniformSpace.{u_5} (δ i)]
    let piValues := ∀ i : ι, δ i;
    let piValueSpace := Pi.uniformSpace.{u_5, u_4} ι δ inst;
    let piValuedFunctions := UniformFun.{u_1, (max u_4 u_5)} α piValues;
    let wrappedFunctionProduct := ∀ i : ι, UniformFun.{u_1, u_5} α (δ i);
    let wrappedFunctionFiber := fun i : ι => UniformFun.{u_1, u_5} α (δ i);
    let fiberUniformSpace := fun i : ι => UniformFun.uniformSpace.{u_1, u_5} α (δ i) (inst i);
    let sourceSpace := UniformFun.uniformSpace.{u_1, (max u_4 u_5)} α piValues piValueSpace;
    let functionProduct := ∀ b : ι, ∀ _x : α, δ b;
    let functionFiber := fun b : ι => ∀ _x : α, δ b;
    let sourceSpaceType := UniformSpace.{(max (max u_1 u_4) u_5)} (∀ _x : α, piValues);
    let wrappedSpaceEq :=
      Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))}
        (UniformSpace.{(max (max u_4 u_5) u_1)} piValuedFunctions);
    let swapCodomain := fun _x : ∀ _x : α, piValues => functionProduct;
    let comapFromPiValued :=
      UniformSpace.comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)} (∀ _x : α, piValues)
        functionProduct;
    let swappingEquivType :=
      Equiv.{(max (u_1 + 1) (max (u_4 + 1) (u_5 + 1))), (max (u_4 + 1) (max (u_1 + 1) (u_5 + 1)))}
        (∀ _x : α, piValues) functionProduct;
    let swappingEquivLike :=
      Equiv.instEquivLike.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1)), (max (max (u_1 + 1) (u_4 +
        1)) (u_5 + 1))}
        (∀ _x : α, piValues) functionProduct;
    let composeFromPiValued :=
      Function.comp.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1), ((max u_1 u_5) +
        1)}
        (∀ _x : α, piValues) functionProduct;
    let infOnPiValues :=
      iInf.{(max u_4 u_5), (u_4 + 1)} (UniformSpace.{(max u_4 u_5)} piValues) ι
        (instInfSetUniformSpace.{(max u_4 u_5)} piValues);
    let comapValueEval :=
      fun i : ι =>
        UniformSpace.comap.{(max u_4 u_5), u_5} piValues (δ i)
          (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ i);
    let wrappedSwappingEquivType :=
      Equiv.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)} piValuedFunctions
        wrappedFunctionProduct;
    let valueEvalSpaces := fun i : ι => comapValueEval i (inst i);
    let transToWrappedEq :=
      instTransEq.{0, (max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1)), (max (max (u_1 + 1) (u_4 + 1))
        (u_5 + 1))}
        sourceSpaceType (UniformSpace.{(max (max u_4 u_5) u_1)} piValuedFunctions);
    let infOnPiValued :=
      iInf.{(max (max u_1 u_4) u_5), (u_4 + 1)} sourceSpaceType ι
        (instInfSetUniformSpace.{(max (max u_1 u_4) u_5)} (∀ _x : α, piValues));
    let infOnFunctionProduct :=
      iInf.{(max (max u_1 u_4) u_5), (u_4 + 1)} (UniformSpace.{(max (max u_1 u_4) u_5)}
        functionProduct) ι
        (instInfSetUniformSpace.{(max (max u_1 u_4) u_5)} functionProduct);
    let targetSpace := Pi.uniformSpace.{(max u_5 u_1), u_4} ι wrappedFunctionFiber
      fiberUniformSpace;
    let infOnWrappedSpaces :=
      iInf.{(max (max u_1 u_4) u_5), (u_4 + 1)} (UniformSpace.{(max (max u_4 u_5) u_1)}
        piValuedFunctions) ι
        (instInfSetUniformSpace.{(max (max u_1 u_4) u_5)} piValuedFunctions);
    let composeToFunctionFiber := fun _i : ι => composeFromPiValued (functionFiber _i);
    let coeSwappingEquiv :=
      DFunLike.coe.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1)), (max (max (u_1 + 1) (u_4 + 1)) (u_5
        + 1)), (max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))}
        swappingEquivType (∀ _x : α, piValues);
    let swappingFunLikeOfEquiv :=
      EquivLike.toFunLike.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1)), (max (max (u_1 + 1) (u_4 +
        1)) (u_5 + 1)), (max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))}
        swappingEquivType (∀ _x : α, piValues);
    let comapFunctionEval :=
      fun i : ι =>
        UniformSpace.comap.{(max u_4 (max u_1 u_5)), (max u_1 u_5)} functionProduct (functionFiber
          i)
          (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι functionFiber i);
    let liftedValueEvalSpaces := fun i : ι => UniformFun.uniformSpace.{u_1, (max u_4 u_5)} α
      piValues (valueEvalSpaces i);
    let composeFunctionEval :=
      fun _i : ι => composeToFunctionFiber _i (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι
        functionFiber _i);
    let functionEvalSpaces := fun i : ι => comapFunctionEval i (fiberUniformSpace i);
    let liftedInfValueEvalSpaces := UniformFun.uniformSpace.{u_1, (max u_4 u_5)} α piValues
      (infOnPiValues valueEvalSpaces);
    let swappingFunLike := swappingFunLikeOfEquiv functionProduct swappingEquivLike;
    let applySwappingEquiv := coeSwappingEquiv swapCodomain swappingFunLike;
    let swapFunctions := applySwappingEquiv (Equiv.piComm.{(u_1 + 1), (u_4 + 1), (u_5 + 1)} α ι (fun
      _x : α => δ));
    let evalSwappedFunctions := fun _i : ι => composeFunctionEval _i swapFunctions;
    let comapTargetSpace := comapFromPiValued swapFunctions targetSpace;
    let comapSwappedEval :=
      fun _i : ι =>
        UniformSpace.comap.{(max (max u_1 u_4) u_5), (max u_1 u_5)} (∀ _x : α, piValues)
          (functionFiber _i)
          (evalSwappedFunctions _i);
    let iteratedComapEvalSpaces := fun i : ι => comapFromPiValued swapFunctions (functionEvalSpaces
      i);
    let singleComapEvalSpaces := fun _i : ι => comapSwappedEval _i (fiberUniformSpace _i);
    let coordinatePullbacksAgree :=
      fun _i : ι =>
        Eq.trans.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType
          (iteratedComapEvalSpaces _i)
          (singleComapEvalSpaces _i) (liftedValueEvalSpaces _i)
          (Eq.symm.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType
            (singleComapEvalSpaces _i)
            (iteratedComapEvalSpaces _i)
            (
              UniformSpace.comap_comap.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5), (max u_1
                u_5)}
              (∀ _x : α, piValues) functionProduct (functionFiber _i) (fiberUniformSpace _i)
                swapFunctions
              (Function.eval.{(u_4 + 1), ((max u_1 u_5) + 1)} ι functionFiber _i)))
          (Eq.symm.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType
            (liftedValueEvalSpaces _i)
            (singleComapEvalSpaces _i)
            (UniformFun.comap_eq.{u_1, u_5, (max u_4 u_5)} α (δ _i) piValues (inst _i)
              (Function.eval.{(u_4 + 1), (u_5 + 1)} ι δ _i)));
    let pullbackUniformityEq :=
      congrArg.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1)), (max (max (u_1 + 1) (u_4 + 1)) (u_5 +
        1))}
      (UniformSpace.{(max (max u_4 u_5) u_1)} piValuedFunctions)
      (Filter.{(max (max u_1 u_4) u_5)}
        (Prod.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)} piValuedFunctions
          piValuedFunctions))
      comapTargetSpace sourceSpace (UniformSpace.uniformity.{(max (max u_1 u_4) u_5)}
        piValuedFunctions)
      (
        Trans.trans.{0, 0, 0, ((max (max u_1 u_4) u_5) + 1), ((max (max u_4 u_5) u_1) + 1), (max
          (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))}
        sourceSpaceType (UniformSpace.{(max (max u_4 u_5) u_1)} piValuedFunctions)
        (UniformSpace.{(max (max u_4 u_5) u_1)} piValuedFunctions) wrappedSpaceEq wrappedSpaceEq
          wrappedSpaceEq (transToWrappedEq wrappedSpaceEq) comapTargetSpace
        liftedInfValueEvalSpaces sourceSpace
        (
          Trans.trans.{0, 0, 0, ((max (max u_1 u_4) u_5) + 1), ((max (max u_4 u_5) u_1) + 1),
            ((max (max u_4 u_5) u_1) + 1)}
          sourceSpaceType (UniformSpace.{(max (max u_4 u_5) u_1)} piValuedFunctions)
          (UniformSpace.{(max (max u_4 u_5) u_1)} piValuedFunctions)
          (Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType) wrappedSpaceEq
            wrappedSpaceEq (transToWrappedEq wrappedSpaceEq)
          comapTargetSpace (infOnWrappedSpaces liftedValueEvalSpaces) liftedInfValueEvalSpaces
          (
            Trans.trans.{0, 0, 0, ((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
              ((max (max u_4 u_5) u_1) + 1)}
            sourceSpaceType sourceSpaceType (UniformSpace.{(max (max u_4 u_5) u_1)}
              piValuedFunctions)
            (Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType)
            (Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType)
            (Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType)
            (transToWrappedEq (Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType))
              comapTargetSpace
            (infOnPiValued iteratedComapEvalSpaces) (infOnWrappedSpaces liftedValueEvalSpaces)
            (
              Trans.trans.{0, 0, 0, ((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1),
                ((max (max u_1 u_4) u_5) + 1)}
              sourceSpaceType sourceSpaceType sourceSpaceType (Eq.{(max (max (u_1 + 1) (u_4 + 1))
                (u_5 + 1))} sourceSpaceType)
              (Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType)
              (Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))} sourceSpaceType)
              (
                instTransEq.{0, (max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1)), (max (max (u_1 + 1)
                  (u_4 + 1)) (u_5 + 1))}
                sourceSpaceType sourceSpaceType (Eq.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))}
                sourceSpaceType))
              comapTargetSpace (comapFromPiValued swapFunctions (infOnFunctionProduct
                functionEvalSpaces)) (infOnPiValued iteratedComapEvalSpaces)
              (congrArg.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
                (UniformSpace.{(max (max u_1 u_4) u_5)} functionProduct) sourceSpaceType targetSpace
                (infOnFunctionProduct functionEvalSpaces) (comapFromPiValued swapFunctions)
                (UniformSpace.ext.{(max (max u_1 u_4) u_5)} wrappedFunctionProduct targetSpace
                  (infOnFunctionProduct functionEvalSpaces)
                  (rfl.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))}
                    (Filter.{(max (max u_1 u_4) u_5)}
                      (Prod.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
                wrappedFunctionProduct wrappedFunctionProduct))
                    (uniformity.{(max (max u_1 u_4) u_5)} wrappedFunctionProduct targetSpace))))
              (
                UniformSpace.comap_iInf.{(u_4 + 1), (max (max u_1 u_4) u_5), (max (max u_1 u_4)
                  u_5)}
                ι (∀ _x : α, piValues) functionProduct functionEvalSpaces swapFunctions))
            (iInf_congr.{(max (max u_1 u_4) u_5), (u_4 + 1)} sourceSpaceType ι
              (instInfSetUniformSpace.{(max (max u_1 u_4) u_5)} (∀ _x : α, piValues))
                iteratedComapEvalSpaces
              liftedValueEvalSpaces coordinatePullbacksAgree))
          (Eq.symm.{(max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))}
            (UniformSpace.{(max (max u_4 u_5) u_1)} piValuedFunctions) liftedInfValueEvalSpaces
              (infOnWrappedSpaces liftedValueEvalSpaces)
            (UniformFun.iInf_eq.{u_1, (max u_4 u_5), u_4} α piValues ι valueEvalSpaces)))
        (congrArg.{(max (u_4 + 1) (u_5 + 1)), (max (max (u_1 + 1) (u_4 + 1)) (u_5 + 1))}
          (UniformSpace.{(max u_4 u_5)} piValues) (UniformSpace.{(max (max u_4 u_5) u_1)}
            piValuedFunctions)
          (infOnPiValues valueEvalSpaces) piValueSpace (UniformFun.uniformSpace.{u_1, (max u_4 u_5)}
            α piValues)
          (UniformSpace.ext.{(max u_4 u_5)} piValues (infOnPiValues valueEvalSpaces) piValueSpace
            (rfl.{(max (u_4 + 1) (u_5 + 1))}
              (Filter.{(max u_4 u_5)} (Prod.{(max u_4 u_5), (max u_4 u_5)} piValues piValues))
              (uniformity.{(max u_4 u_5)} piValues (infOnPiValues valueEvalSpaces))))));
    let inducingProof :=
      IsUniformInducing.mk.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)} piValuedFunctions
        wrappedFunctionProduct
      sourceSpace targetSpace
      (
        DFunLike.coe.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1), ((max (max u_1
          u_4) u_5) + 1)}
        wrappedSwappingEquivType piValuedFunctions (fun _x : piValuedFunctions =>
          wrappedFunctionProduct)
        (
          EquivLike.toFunLike.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1), ((max
            (max u_1 u_4) u_5) + 1)}
          wrappedSwappingEquivType piValuedFunctions wrappedFunctionProduct
          (Equiv.instEquivLike.{((max (max u_1 u_4) u_5) + 1), ((max (max u_1 u_4) u_5) + 1)}
            piValuedFunctions wrappedFunctionProduct))
        (Equiv.piComm.{(u_1 + 1), (u_4 + 1), (u_5 + 1)} α ι (fun _x : α => δ)))
      pullbackUniformityEq; :
    UniformEquiv.{(max (max u_4 u_5) u_1), (max (max u_1 u_4) u_5)} piValuedFunctions
      wrappedFunctionProduct sourceSpace
      (Pi.uniformSpace.{(max u_1 u_5), u_4} ι wrappedFunctionFiber fiberUniformSpace) :=
  Equiv.toUniformEquivOfIsUniformInducing.{(max (max u_1 u_4) u_5), (max (max u_1 u_4) u_5)}
    piValuedFunctions wrappedFunctionProduct sourceSpace targetSpace
    (Equiv.piComm.{(u_1 + 1), (u_4 + 1), (u_5 + 1)} α ι (fun _x : α => δ))
    inducingProof
end_def

end UniformFun
