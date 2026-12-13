/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology.Comparison
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Composition for uniform convergence on a family

These results describe precomposition and postcomposition under the stated
conditions on the indexing families.
-/

@[expose] public section

noncomputable section

namespace UniformOnFun

explicit_theorem
/-- If `u` is a family of uniform structures on `γ`, then
`𝒱(α, γ, 𝔖, (⨅ i, u i)) = ⨅ i, 𝒱(α, γ, 𝔖, u i)`. -/
protected iInf_eq.{u_1, u_3, u_4} {α : Type u_1} {γ : Type u_3} {ι : Type u_4}
    let sets := Set.{u_1} α;
    let families := Set.{u_1} sets;
    {𝔖 : families}
    let gammaStructures := UniformSpace.{u_3} γ;
    {u : ι → gammaStructures}
    let source := UniformOnFun.{u_1, u_3} α γ 𝔖;
    let structures := UniformSpace.{(max u_1 u_3)} source;
    let lattice := instCompleteLatticeUniformSpace.{(max u_1 u_3)} source;
    let infSet := instInfSetUniformSpace.{(max u_1 u_3)} source;
    let inFamily := Membership.mem.{u_1, u_1} sets families (Set.instMembership.{u_1} sets) 𝔖;
    let gammaPoints := Set.Elem.{u_1} α;
    let gammaFunctions := fun s : sets =>
      UniformFun.{u_1, u_3} (gammaPoints s) γ;
    let gammaRestrict := fun s : sets => fun g : source =>
      Set.domRestrict.{u_1, u_3} α (fun _x : α => γ) s
        (UniformOnFun.underlying.{u_1, u_3} α γ 𝔖 g);
    let piece := fun s : sets => fun w : UniformSpace.{u_3} γ =>
      UniformSpace.comap.{(max u_1 u_3), (max u_1 u_3)} source (gammaFunctions s)
        (gammaRestrict s) (UniformFun.uniformSpace.{u_1, u_3} (gammaPoints s) γ w);
    let familyInfSets := iInf.{(max u_1 u_3), (u_1 + 1)} structures sets infSet;
    let familyInfMembers := fun s : sets =>
      iInf.{(max u_1 u_3), 0} structures (inFamily s) infSet;
    let familyBiInf := fun g : sets → structures =>
      familyInfSets (fun s : sets => familyInfMembers s (fun _h : inFamily s => g s));
    let uInf := iInf.{u_3, (u_4 + 1)} gammaStructures ι (instInfSetUniformSpace.{u_3} γ)
      (fun i : ι => u i);
    let sourceUniform := UniformOnFun.uniformSpace.{u_1, u_3} α γ uInf 𝔖;
    let indexedInf := iInf.{(max u_1 u_3), (u_4 + 1)} structures ι infSet;
    let targetUniform :=
      iInf.{(max u_1 u_3), (u_4 + 1)} (UniformSpace.{(max u_3 u_1)} source) ι infSet
        (fun i : ι => UniformOnFun.uniformSpace.{u_1, u_3} α γ (u i) 𝔖);
    let indexedPiece := fun s : sets => fun i : ι => piece s (u i);
    let first := familyBiInf (fun s : sets => indexedInf (indexedPiece s));
    let second := familyInfSets (fun s : sets => indexedInf (fun i : ι =>
      familyInfMembers s (fun _h : inFamily s => indexedPiece s i)));
    let pointUniform := fun s : sets => fun i : ι =>
      UniformFun.uniformSpace.{u_1, u_3} (gammaPoints s) γ (u i);
    let pointInf := fun s : sets =>
      iInf.{(max u_1 u_3), (u_4 + 1)} (UniformSpace.{(max u_1 u_3)} (gammaFunctions s)) ι
        (instInfSetUniformSpace.{(max u_1 u_3)} (gammaFunctions s)) (pointUniform s);
    let pull := fun s : sets =>
      UniformSpace.comap.{(max u_1 u_3), (max u_1 u_3)} source (gammaFunctions s) (gammaRestrict s);
    let trans := Eq.trans.{(max (u_1 + 1) (u_3 + 1))} structures; :
    Eq.{(max (u_1 + 1) (u_3 + 1))} (UniformSpace.{(max u_3 u_1)} source)
      sourceUniform targetUniform :=
  trans sourceUniform first targetUniform
    (iInf_congr.{(max u_1 u_3), (u_1 + 1)} structures sets infSet
      (fun s : sets => familyInfMembers s (fun _h : inFamily s => piece s uInf))
      (fun s : sets => familyInfMembers s (fun _h : inFamily s => indexedInf (indexedPiece s)))
      (fun s : sets =>
        iInf_congr.{(max u_1 u_3), 0} structures (inFamily s) infSet
          (fun _h : inFamily s => piece s uInf)
          (fun _h : inFamily s => indexedInf (indexedPiece s))
          (fun _h : inFamily s =>
            trans (piece s uInf) (pull s (pointInf s)) (indexedInf (indexedPiece s))
              (congrArg.{((max u_1 u_3) + 1), ((max u_1 u_3) + 1)}
                (UniformSpace.{(max u_1 u_3)} (gammaFunctions s)) structures
                (UniformFun.uniformSpace.{u_1, u_3} (gammaPoints s) γ uInf) (pointInf s)
                (pull s) (UniformFun.iInf_eq.{u_1, u_3, u_4} (gammaPoints s) γ ι u))
              (UniformSpace.comap_iInf.{(u_4 + 1), (max u_1 u_3), (max u_1 u_3)}
                ι source (gammaFunctions s) (pointUniform s) (gammaRestrict s)))))
    (trans first second targetUniform
      (iInf_congr.{(max u_1 u_3), (u_1 + 1)} structures sets infSet
        (fun s : sets => familyInfMembers s (fun _h : inFamily s => indexedInf (indexedPiece s)))
        (fun s : sets => indexedInf (fun i : ι =>
          familyInfMembers s (fun _h : inFamily s => indexedPiece s i)))
        (fun s : sets =>
          iInf_comm.{(max u_1 u_3), 0, (u_4 + 1)} structures (inFamily s) ι lattice
            (fun _h : inFamily s => indexedPiece s)))
      (iInf_comm.{(max u_1 u_3), (u_1 + 1), (u_4 + 1)} structures sets ι lattice
        (fun s : sets => fun i : ι =>
          familyInfMembers s (fun _h : inFamily s => indexedPiece s i))))
end_theorem

explicit_theorem
/-- If `u₁` and `u₂` are two uniform structures on `γ`, then
`𝒱(α, γ, 𝔖, u₁ ⊓ u₂) = 𝒱(α, γ, 𝔖, u₁) ⊓ 𝒱(α, γ, 𝔖, u₂)`. -/
protected inf_eq.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
    {𝔖 : Set.{u_1} (Set.{u_1} α)}
    let gammaStructures := UniformSpace.{u_3} γ;
    {u₁ : gammaStructures} {u₂ : gammaStructures}
    let source := UniformOnFun.{u_1, u_3} α γ 𝔖;
    let structures := UniformSpace.{(max u_3 u_1)} source;
    let lattice := instCompleteLatticeUniformSpace.{(max u_1 u_3)} source;
    let infSet := instInfSetUniformSpace.{(max u_1 u_3)} source;
    let gammaInf := Min.min.{u_3} gammaStructures (instMinUniformSpace.{u_3} γ) u₁ u₂;
    let start := UniformOnFun.uniformSpace.{u_1, u_3} α γ gammaInf 𝔖;
    let firstUniform := UniformOnFun.uniformSpace.{u_1, u_3} α γ u₁ 𝔖;
    let secondUniform := UniformOnFun.uniformSpace.{u_1, u_3} α γ u₂ 𝔖;
    let finish := Min.min.{(max u_1 u_3)} structures (instMinUniformSpace.{(max u_1 u_3)} source)
      firstUniform secondUniform;
    let gammaBranches := fun b : Bool => cond.{(u_3 + 1)} gammaStructures b u₁ u₂;
    let mappedBranches := fun b : Bool =>
      UniformOnFun.uniformSpace.{u_1, u_3} α γ (gammaBranches b) 𝔖;
    let branches := fun b : Bool => cond.{((max u_1 u_3) + 1)} structures b firstUniform
      secondUniform;
    let gammaMeet := iInf.{u_3, 1} gammaStructures Bool (instInfSetUniformSpace.{u_3} γ)
      gammaBranches;
    let mappedMeet := UniformOnFun.uniformSpace.{u_1, u_3} α γ gammaMeet 𝔖;
    let boolInf := iInf.{(max u_1 u_3), 1} structures Bool infSet;
    let eq := Eq.{(max (u_1 + 1) (u_3 + 1))} structures;
    let trans := Eq.trans.{(max (u_1 + 1) (u_3 + 1))} structures; :
    eq start finish :=
  trans start mappedMeet finish
    (congrArg.{(u_3 + 1), ((max u_1 u_3) + 1)} gammaStructures structures gammaInf gammaMeet
      (fun w : gammaStructures => UniformOnFun.uniformSpace.{u_1, u_3} α γ w 𝔖)
      (inf_eq_iInf.{u_3} gammaStructures (instCompleteLatticeUniformSpace.{u_3} γ) u₁ u₂))
    (trans mappedMeet (boolInf mappedBranches) finish
      (UniformOnFun.iInf_eq.{u_1, u_3, 0} α γ Bool 𝔖 gammaBranches)
      (trans (boolInf mappedBranches) (boolInf branches) finish
        (iInf_congr.{(max u_1 u_3), 1} structures Bool infSet mappedBranches branches
          (fun b : Bool =>
            Bool.rec.{0} (fun c : Bool => eq (mappedBranches c) (branches c))
              (rfl.{((max u_1 u_3) + 1)} structures secondUniform)
              (rfl.{((max u_1 u_3) + 1)} structures firstUniform) b))
        (Eq.symm.{((max u_1 u_3) + 1)} structures finish (boolInf branches)
          (inf_eq_iInf.{(max u_1 u_3)} structures lattice firstUniform secondUniform))))
end_theorem

explicit_theorem
/-- If `u` is a uniform structure on `β` and `f : γ → β`, then
`𝒱(α, γ, 𝔖, comap f u) = comap (fun g ↦ f ∘ g) 𝒱(α, γ, 𝔖, u₁)`. -/
protected comap_eq.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let families := Set.{u_1} sets;
    {𝔖 : families}
    {f : γ → β}
    let source := UniformOnFun.{u_1, u_3} α γ 𝔖;
    let target := UniformOnFun.{u_1, u_2} α β 𝔖;
    let targetUniform := UniformOnFun.uniformSpace.{u_1, u_2} α β uβ 𝔖;
    let ofTargetEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
      (α → β) target;
    let ofTargetLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      (α → β) target;
    let ofTargetFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      ofTargetEquiv (α → β) target ofTargetLike;
    let ofTarget := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      ofTargetEquiv (α → β) (fun _x : (α → β) => target) ofTargetFunLike
      (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖);
    let toSourceEquiv := Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let toSourceLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let toSourceFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      toSourceEquiv source (α → γ) toSourceLike;
    let toSource := DFunLike.coe.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      toSourceEquiv source (fun _x : source => (α → γ)) toSourceFunLike
      (UniformOnFun.toFun.{u_1, u_3} α γ 𝔖);
    let postcompose := fun g : α → γ =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α γ β f g;
    let postToFun := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_2 + 1))} source (α → γ) (α → β) postcompose toSource;
    let post := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_2 + 1)),
        ((max u_1 u_2) + 1)} source (α → β) target ofTarget postToFun;
    let structures := UniformSpace.{(max u_1 u_3)} source;
    let infSet := instInfSetUniformSpace.{(max u_1 u_3)} source;
    let postUniform := UniformSpace.comap.{(max u_1 u_3), (max u_1 u_2)} source target
      post targetUniform;
    let pulledBack := UniformSpace.comap.{u_3, u_2} γ β f uβ;
    let inFamily := Membership.mem.{u_1, u_1} sets families (Set.instMembership.{u_1} sets) 𝔖;
    let gammaPoints := Set.Elem.{u_1} α;
    let gammaFunctions := fun s : sets =>
      UniformFun.{u_1, u_3} (gammaPoints s) γ;
    let gammaRestrict := fun s : sets => fun g : source =>
      Set.domRestrict.{u_1, u_3} α (fun _x : α => γ) s
        (UniformOnFun.underlying.{u_1, u_3} α γ 𝔖 g);
    let betaPoints := Set.Elem.{u_1} α;
    let betaFunctions := fun s : sets =>
      UniformFun.{u_1, u_2} (betaPoints s) β;
    let betaRestrict := fun s : sets => fun g : target =>
      Set.domRestrict.{u_1, u_2} α (fun _x : α => β) s
        (UniformOnFun.underlying.{u_1, u_2} α β 𝔖 g);
    let piece := fun s : sets => fun w : UniformSpace.{u_3} γ =>
      UniformSpace.comap.{(max u_1 u_3), (max u_1 u_3)} source (gammaFunctions s)
        (gammaRestrict s) (UniformFun.uniformSpace.{u_1, u_3} (gammaPoints s) γ w);
    let familyInfSets := iInf.{(max u_1 u_3), (u_1 + 1)} structures sets infSet;
    let familyInfMembers := fun s : sets =>
      iInf.{(max u_1 u_3), 0} structures (inFamily s) infSet;
    let familyBiInf := fun g : sets → structures =>
      familyInfSets (fun s : sets => familyInfMembers s (fun _h : inFamily s => g s));
    let targetStructures := UniformSpace.{(max u_1 u_2)} target;
    let targetInf := instInfSetUniformSpace.{(max u_1 u_2)} target;
    let targetPieces := fun s : sets =>
      UniformFun.uniformSpace.{u_1, u_2} (betaPoints s) β uβ;
    let restrictedPost := fun s : sets => fun g : gammaFunctions s =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} (gammaPoints s) γ β f g;
    let sourcePointComap := fun s : sets =>
      UniformSpace.comap.{(max u_1 u_3), (max u_1 u_2)} (gammaFunctions s) (betaFunctions s)
        (restrictedPost s) (targetPieces s);
    let fromSource := fun s : sets =>
      UniformSpace.comap.{(max u_1 u_3), (max u_1 u_3)} source (gammaFunctions s) (gammaRestrict s);
    let pull := UniformSpace.comap.{(max u_1 u_3), (max u_1 u_2)} source target post;
    let intoTarget := fun s : sets =>
      UniformSpace.comap.{(max u_1 u_2), (max u_1 u_2)} target (betaFunctions s)
        (betaRestrict s) (targetPieces s);
    let onTargetMembers := fun s : sets => fun _h : inFamily s => intoTarget s;
    let atTargetSet := fun s : sets =>
      iInf.{(max u_1 u_2), 0} targetStructures (inFamily s) targetInf (onTargetMembers s);
    let onSource := fun s : sets => piece s pulledBack;
    let throughRestriction := fun s : sets =>
      UniformSpace.comap.{(max u_1 u_3), (max u_1 u_2)} source (betaFunctions s)
        (Function.comp.{((max u_1 u_3) + 1), ((max u_1 u_3) + 1), ((max u_1 u_2) + 1)}
          source (gammaFunctions s) (betaFunctions s) (restrictedPost s) (gammaRestrict s))
        (targetPieces s);
    let fromPost := fun s : sets => pull (intoTarget s);
    let sourceUniform := UniformOnFun.uniformSpace.{u_1, u_3} α γ pulledBack 𝔖;
    let first := familyBiInf fromPost;
    let second := familyInfSets (fun s : sets => pull (atTargetSet s));
    let symm := Eq.symm.{((max u_1 u_3) + 1)} structures;
    let trans := Eq.trans.{((max u_1 u_3) + 1)} structures; :
    Eq.{(max (u_1 + 1) (u_3 + 1))} (UniformSpace.{(max u_3 u_1)} source)
      sourceUniform postUniform :=
  trans sourceUniform first postUniform
    (iInf_congr.{(max u_1 u_3), (u_1 + 1)} structures sets infSet
      (fun s : sets => familyInfMembers s (fun _h : inFamily s => onSource s))
      (fun s : sets => familyInfMembers s (fun _h : inFamily s => fromPost s))
      (fun s : sets =>
        iInf_congr.{(max u_1 u_3), 0} structures (inFamily s) infSet
          (fun _h : inFamily s => onSource s)
          (fun _h : inFamily s => fromPost s)
          (fun _h : inFamily s =>
            trans (onSource s) (fromSource s (sourcePointComap s)) (fromPost s)
              (congrArg.{((max u_1 u_3) + 1), ((max u_1 u_3) + 1)}
                (UniformSpace.{(max u_1 u_3)} (gammaFunctions s)) structures
                (UniformFun.uniformSpace.{u_1, u_3} (gammaPoints s) γ pulledBack)
                (sourcePointComap s) (fromSource s)
                (UniformFun.comap_eq.{u_1, u_2, u_3} (gammaPoints s) β γ uβ f))
              (trans (fromSource s (sourcePointComap s)) (throughRestriction s) (fromPost s)
                (symm (throughRestriction s) (fromSource s (sourcePointComap s))
                  (UniformSpace.comap_comap.{(max u_1 u_3), (max u_1 u_3), (max u_1 u_2)}
                    source (gammaFunctions s) (betaFunctions s) (targetPieces s)
                    (gammaRestrict s) (restrictedPost s)))
                (UniformSpace.comap_comap.{(max u_1 u_3), (max u_1 u_2), (max u_1 u_2)}
                  source target (betaFunctions s) (targetPieces s) post (betaRestrict s))))))
    (trans first second postUniform
      (iInf_congr.{(max u_1 u_3), (u_1 + 1)} structures sets infSet
        (fun s : sets => familyInfMembers s (fun _h : inFamily s => fromPost s))
        (fun s : sets => pull (atTargetSet s))
        (fun s : sets =>
          symm (pull (atTargetSet s)) (familyInfMembers s (fun _h : inFamily s => fromPost s))
            (UniformSpace.comap_iInf.{0, (max u_1 u_3), (max u_1 u_2)}
              (inFamily s) source target (onTargetMembers s) post)))
      (symm postUniform second
        (UniformSpace.comap_iInf.{(u_1 + 1), (max u_1 u_3), (max u_1 u_2)}
          sets source target atTargetSet post)))
end_theorem

explicit_theorem
/-- Post-composition by a uniformly continuous function is uniformly continuous for the
uniform structures of `𝔖`-convergence.

More precisely, if `f : γ → β` is uniformly continuous, then
`(fun g ↦ f ∘ g) : (α →ᵤ[𝔖] γ) → (α →ᵤ[𝔖] β)` is uniformly continuous. -/
protected postcomp_uniformContinuous.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let families := Set.{u_1} sets;
    {𝔖 : families}
    [_ as uγ : UniformSpace.{u_3} γ] {f : γ → β}
    let continuous := UniformContinuous.{u_3, u_2} γ β uγ uβ f;
    (hf : continuous)
    let source := UniformOnFun.{u_1, u_3} α γ 𝔖;
    let target := UniformOnFun.{u_1, u_2} α β 𝔖;
    let targetUniform := UniformOnFun.uniformSpace.{u_1, u_2} α β uβ 𝔖;
    let ofTargetEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
      (α → β) target;
    let ofTargetLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      (α → β) target;
    let ofTargetFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      ofTargetEquiv (α → β) target ofTargetLike;
    let ofTarget := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      ofTargetEquiv (α → β) (fun _x : (α → β) => target) ofTargetFunLike
      (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖);
    let toSourceEquiv := Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let toSourceLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let toSourceFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      toSourceEquiv source (α → γ) toSourceLike;
    let toSource := DFunLike.coe.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      toSourceEquiv source (fun _x : source => (α → γ)) toSourceFunLike
      (UniformOnFun.toFun.{u_1, u_3} α γ 𝔖);
    let postcompose := fun g : α → γ =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α γ β f g;
    let postToFun := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_2 + 1))} source (α → γ) (α → β) postcompose toSource;
    let post := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_2 + 1)),
        ((max u_1 u_2) + 1)} source (α → β) target ofTarget postToFun;
    let sourceUniform := UniformOnFun.uniformSpace.{u_1, u_3} α γ uγ 𝔖;
    let structures := UniformSpace.{(max u_1 u_3)} source;
    let lattice := instCompleteLatticeUniformSpace.{(max u_1 u_3)} source;
    let postUniform := UniformSpace.comap.{(max u_1 u_3), (max u_1 u_2)} source target
      post targetUniform;
    let pulledBack := UniformSpace.comap.{u_3, u_2} γ β f uβ;
    let inFamily := Membership.mem.{u_1, u_1} sets families (Set.instMembership.{u_1} sets) 𝔖;
    let gammaPoints := Set.Elem.{u_1} α;
    let gammaFunctions := fun s : sets =>
      UniformFun.{u_1, u_3} (gammaPoints s) γ;
    let gammaRestrict := fun s : sets => fun g : source =>
      Set.domRestrict.{u_1, u_3} α (fun _x : α => γ) s
        (UniformOnFun.underlying.{u_1, u_3} α γ 𝔖 g);
    let piece := fun s : sets => fun w : UniformSpace.{u_3} γ =>
      UniformSpace.comap.{(max u_1 u_3), (max u_1 u_3)} source (gammaFunctions s)
        (gammaRestrict s) (UniformFun.uniformSpace.{u_1, u_3} (gammaPoints s) γ w);
    let middle := UniformOnFun.uniformSpace.{u_1, u_3} α γ pulledBack 𝔖;
    let gammaStructures := UniformSpace.{u_3} γ;
    let gammaLE := Preorder.toLE.{u_3} gammaStructures
      (PartialOrder.toPreorder.{u_3} gammaStructures (instPartialOrderUniformSpace.{u_3} γ));
    let uniformLE := Preorder.toLE.{(max u_1 u_3)} structures
      (PartialOrder.toPreorder.{(max u_1 u_3)} structures
        (instPartialOrderUniformSpace.{(max u_1 u_3)} source));
    let continuity := UniformContinuous.{(max u_1 u_3), (max u_1 u_2)} source target
      sourceUniform targetUniform post; :
    continuity :=
  Iff.mpr continuity (LE.le.{(max u_1 u_3)} structures uniformLE sourceUniform postUniform)
    (uniformContinuous_iff_le_comap.{(max u_1 u_3), (max u_1 u_2)} source target
      sourceUniform targetUniform post)
    (le_of_le_of_eq.{(max u_1 u_3)} structures sourceUniform middle postUniform uniformLE
      (iInf₂_mono.{(max u_1 u_3), (u_1 + 1), 0} structures sets inFamily lattice
        (fun s : sets => fun _h : inFamily s => piece s pulledBack)
        (fun s : sets => fun _h : inFamily s => piece s uγ)
        (fun s : sets => fun _h : inFamily s =>
          UniformSpace.comap_mono.{(max u_1 u_3), (max u_1 u_3)} source (gammaFunctions s)
            (gammaRestrict s)
            (UniformFun.uniformSpace.{u_1, u_3} (gammaPoints s) γ uγ)
            (UniformFun.uniformSpace.{u_1, u_3} (gammaPoints s) γ pulledBack)
            (UniformFun.mono.{u_1, u_3} (gammaPoints s) γ uγ pulledBack
              (Iff.mp continuous (LE.le.{u_3} gammaStructures gammaLE uγ pulledBack)
                (uniformContinuous_iff_le_comap.{u_3, u_2} γ β uγ uβ f) hf))))
      (UniformOnFun.comap_eq.{u_1, u_2, u_3} α β γ uβ 𝔖 f))
end_theorem

explicit_theorem
/-- Post-composition by a uniform inducing is a uniform inducing for the
uniform structures of `𝔖`-convergence.

More precisely, if `f : γ → β` is a uniform inducing, then
`(fun g ↦ f ∘ g) : (α →ᵤ[𝔖] γ) → (α →ᵤ[𝔖] β)` is a uniform inducing. -/
postcomp_isUniformInducing.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let families := Set.{u_1} sets;
    {𝔖 : families}
    [_ as uγ : UniformSpace.{u_3} γ] {f : γ → β}
    (hf : IsUniformInducing.{u_3, u_2} γ β uγ uβ f)
    let source := UniformOnFun.{u_1, u_3} α γ 𝔖;
    let target := UniformOnFun.{u_1, u_2} α β 𝔖;
    let targetUniform := UniformOnFun.uniformSpace.{u_1, u_2} α β uβ 𝔖;
    let ofTargetEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
      (α → β) target;
    let ofTargetLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      (α → β) target;
    let ofTargetFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      ofTargetEquiv (α → β) target ofTargetLike;
    let ofTarget := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      ofTargetEquiv (α → β) (fun _x : (α → β) => target) ofTargetFunLike
      (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖);
    let toSourceEquiv := Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let toSourceLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let toSourceFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      toSourceEquiv source (α → γ) toSourceLike;
    let toSource := DFunLike.coe.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      toSourceEquiv source (fun _x : source => (α → γ)) toSourceFunLike
      (UniformOnFun.toFun.{u_1, u_3} α γ 𝔖);
    let postcompose := fun g : α → γ =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α γ β f g;
    let postToFun := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_2 + 1))} source (α → γ) (α → β) postcompose toSource;
    let post := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_2 + 1)),
        ((max u_1 u_2) + 1)} source (α → β) target ofTarget postToFun;
    let sourceUniform := UniformOnFun.uniformSpace.{u_1, u_3} α γ uγ 𝔖;
    let structures := UniformSpace.{(max u_1 u_3)} source;
    let pulledBack := UniformSpace.comap.{u_3, u_2} γ β f uβ;
    let postUniform := UniformSpace.comap.{(max u_1 u_3), (max u_1 u_2)} source target
      post targetUniform;
    let gammaStructures := UniformSpace.{u_3} γ;
    let middle := UniformOnFun.uniformSpace.{u_1, u_3} α γ pulledBack 𝔖;
    let inducing := IsUniformInducing.{(max u_1 u_3), (max u_1 u_2)} source target sourceUniform
      targetUniform post; :
    inducing :=
  Iff.mpr inducing (Eq.{((max u_1 u_3) + 1)} structures postUniform sourceUniform)
    (isUniformInducing_iff_uniformSpace.{(max u_1 u_3), (max u_1 u_2)} source target
      sourceUniform targetUniform post)
    (Eq.trans.{((max u_1 u_3) + 1)} structures postUniform middle sourceUniform
      (Eq.symm.{((max u_1 u_3) + 1)} structures middle postUniform
        (UniformOnFun.comap_eq.{u_1, u_2, u_3} α β γ uβ 𝔖 f))
      (congrArg.{(u_3 + 1), ((max u_1 u_3) + 1)} gammaStructures structures pulledBack uγ
        (fun w : gammaStructures => UniformOnFun.uniformSpace.{u_1, u_3} α γ w 𝔖)
        (IsUniformInducing.comap_uniformSpace.{u_3, u_2} γ β uγ uβ f hf)))
end_theorem

explicit_theorem
/-- Post-composition by a uniform embedding is a uniform embedding for the
uniform structures of `𝔖`-convergence.

More precisely, if `f : γ → β` is a uniform embedding, then
`(fun g ↦ f ∘ g) : (α →ᵤ[𝔖] γ) → (α →ᵤ[𝔖] β)` is a uniform embedding. -/
protected postcomp_isUniformEmbedding.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let families := Set.{u_1} sets;
    {𝔖 : families}
    [_ as uγ : UniformSpace.{u_3} γ] {f : γ → β}
    (hf : IsUniformEmbedding.{u_3, u_2} γ β uγ uβ f)
    let source := UniformOnFun.{u_1, u_3} α γ 𝔖;
    let target := UniformOnFun.{u_1, u_2} α β 𝔖;
    let targetUniform := UniformOnFun.uniformSpace.{u_1, u_2} α β uβ 𝔖;
    let ofTargetEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))}
      (α → β) target;
    let ofTargetLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      (α → β) target;
    let ofTargetFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      ofTargetEquiv (α → β) target ofTargetLike;
    let ofTarget := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      ofTargetEquiv (α → β) (fun _x : (α → β) => target) ofTargetFunLike
      (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖);
    let toSourceEquiv := Equiv.{(max (u_3 + 1) (u_1 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let toSourceLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      source (α → γ);
    let toSourceFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      toSourceEquiv source (α → γ) toSourceLike;
    let toSource := DFunLike.coe.{(max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1))}
      toSourceEquiv source (fun _x : source => (α → γ)) toSourceFunLike
      (UniformOnFun.toFun.{u_1, u_3} α γ 𝔖);
    let postcompose := fun g : α → γ =>
      Function.comp.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α γ β f g;
    let postToFun := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_2 + 1))} source (α → γ) (α → β) postcompose toSource;
    let post := Function.comp.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_2 + 1)),
        ((max u_1 u_2) + 1)} source (α → β) target ofTarget postToFun;
    let sourceUniform := UniformOnFun.uniformSpace.{u_1, u_3} α γ uγ 𝔖; :
    IsUniformEmbedding.{(max u_1 u_3), (max u_1 u_2)} source target
      sourceUniform targetUniform post :=
  IsUniformEmbedding.mk.{(max u_1 u_3), (max u_1 u_2)} source target sourceUniform
    targetUniform post
    (UniformOnFun.postcomp_isUniformInducing.{u_1, u_2, u_3} α β γ uβ 𝔖 uγ f
      (IsUniformEmbedding.isUniformInducing.{u_3, u_2} γ β uγ uβ f hf))
    (fun g : source => fun h : source =>
      fun H : Eq.{((max u_1 u_2) + 1)} target (post g) (post h) =>
        Equiv.injective.{((max u_1 u_3) + 1), (max (u_1 + 1) (u_3 + 1))} source (α → γ)
          (UniformOnFun.toFun.{u_1, u_3} α γ 𝔖) g h
          (funext.{(u_1 + 1), (u_3 + 1)} α (fun _x : α => γ) (toSource g) (toSource h)
            (fun x : α =>
              IsUniformEmbedding.injective.{u_3, u_2} γ β uγ uβ f hf
                (toSource g x) (toSource h x)
                (congrArg.{((max u_1 u_2) + 1), (u_2 + 1)} target β (post g) (post h)
                  (fun k : target => UniformOnFun.underlying.{u_1, u_2} α β 𝔖 k x) H))))
end_theorem

explicit_def computable
/-- Turn a uniform isomorphism `γ ≃ᵤ β` into a uniform isomorphism `(α →ᵤ[𝔖] γ) ≃ᵤ (α →ᵤ[𝔖] β)`
by post-composing. -/
@[expose] protected congrRight.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    {𝔖 : Set.{u_1} (Set.{u_1} α)}
    [_ as uγ : UniformSpace.{u_3} γ]
    (e : UniformEquiv.{u_3, u_2} γ β uγ uβ)
    let source := UniformOnFun.{u_1, u_3} α γ 𝔖;
    let target := UniformOnFun.{u_1, u_2} α β 𝔖;
    let sourceUniform := UniformOnFun.uniformSpace.{u_1, u_3} α γ uγ 𝔖;
    let targetUniform := UniformOnFun.uniformSpace.{u_1, u_2} α β uβ 𝔖;
    let equivalence := UniformEquiv.toEquiv.{u_3, u_2} γ β uγ uβ e;
    let pointwise := Equiv.piCongrRight.{(u_1 + 1), (u_3 + 1), (u_2 + 1)} α
      (fun _x : α => γ) (fun _x : α => β) (fun _x : α => equivalence); :
    UniformEquiv.{(max u_3 u_1), (max u_2 u_1)} source target sourceUniform targetUniform :=
  UniformEquiv.mk.{(max u_1 u_3), (max u_1 u_2)} source target sourceUniform targetUniform
    (Equiv.trans.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_3 + 1)),
        (max (u_1 + 1) (u_2 + 1))} source (α → γ) target
      (UniformOnFun.toFun.{u_1, u_3} α γ 𝔖)
      (Equiv.trans.{(max (u_1 + 1) (u_3 + 1)), (max (u_1 + 1) (u_2 + 1)),
          (max (u_1 + 1) (u_2 + 1))} (α → γ) (α → β) target
        pointwise (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖)))
    (UniformOnFun.postcomp_uniformContinuous.{u_1, u_2, u_3} α β γ uβ 𝔖 uγ
      (Equiv.toFun.{(u_3 + 1), (u_2 + 1)} γ β equivalence)
      (UniformEquiv.uniformContinuous.{u_3, u_2} γ β uγ uβ e))
    (UniformOnFun.postcomp_uniformContinuous.{u_1, u_3, u_2} α γ β uγ 𝔖 uβ
      (Equiv.invFun.{(u_3 + 1), (u_2 + 1)} γ β equivalence)
      (UniformEquiv.uniformContinuous.{u_2, u_3} β γ uβ uγ
        (UniformEquiv.symm.{u_3, u_2} γ β uγ uβ e)))
end_def

explicit_theorem
/-- Let `f : γ → α`, `𝔖 : Set (Set α)`, `𝔗 : Set (Set γ)`, and assume that `∀ T ∈ 𝔗, f '' T ∈ 𝔖`.
Then, the function `(fun g ↦ g ∘ f) : (α →ᵤ[𝔖] β) → (γ →ᵤ[𝔗] β)` is uniformly continuous.

The weaker assumption `∀ T ∈ 𝔗, ∃ S ∈ 𝔖, f '' T ⊆ S` would suffice as well, since the
noncovering bornology generated by `𝔖` gives the same notion of convergence. -/
protected precomp_uniformContinuous.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    let sets := Set.{u_1} α;
    let families := Set.{u_1} sets;
    {𝔖 : families}
    let gammaSets := Set.{u_3} γ;
    let gammaFamilies := Set.{u_3} gammaSets;
    {𝔗 : gammaFamilies} {f : γ → α}
    let image := Set.image.{u_3, u_1} γ α f;
    (hf : Set.MapsTo.{u_3, u_1} gammaSets sets (fun t : gammaSets => image t) 𝔗 𝔖)
    let source := UniformOnFun.{u_1, u_2} α β 𝔖;
    let target := UniformOnFun.{u_3, u_2} γ β 𝔗;
    let sourceUniform := UniformOnFun.uniformSpace.{u_1, u_2} α β uβ 𝔖;
    let targetUniform := UniformOnFun.uniformSpace.{u_3, u_2} γ β uβ 𝔗;
    let ofTargetEquiv := Equiv.{(max (u_3 + 1) (u_2 + 1)), (max (u_2 + 1) (u_3 + 1))}
      (γ → β) target;
    let ofTargetLike := Equiv.instEquivLike.{(max (u_3 + 1) (u_2 + 1)), (max (u_3 + 1) (u_2 + 1))}
      (γ → β) target;
    let ofTargetFunLike := EquivLike.toFunLike.{(max (u_3 + 1) (u_2 + 1)),
        (max (u_3 + 1) (u_2 + 1)), (max (u_3 + 1) (u_2 + 1))}
      ofTargetEquiv (γ → β) target ofTargetLike;
    let ofTarget := DFunLike.coe.{(max (u_3 + 1) (u_2 + 1)),
        (max (u_3 + 1) (u_2 + 1)), (max (u_3 + 1) (u_2 + 1))}
      ofTargetEquiv (γ → β) (fun _x : (γ → β) => target) ofTargetFunLike
      (UniformOnFun.ofFun.{u_3, u_2} γ β 𝔗);
    let toSourceEquiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
      source (α → β);
    let toSourceLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      source (α → β);
    let toSourceFunLike := EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      toSourceEquiv source (α → β) toSourceLike;
    let toSource := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      toSourceEquiv source (fun _x : source => (α → β)) toSourceFunLike
      (UniformOnFun.toFun.{u_1, u_2} α β 𝔖);
    let pre := fun g : source =>
      ofTarget (Function.comp.{(u_3 + 1), (u_1 + 1), (u_2 + 1)} γ α β (toSource g) f);
    let targetStructures := UniformSpace.{(max u_3 u_2)} target;
    let targetInfSet := instInfSetUniformSpace.{(max u_3 u_2)} target;
    let inFamily := Membership.mem.{u_3, u_3} gammaSets gammaFamilies
      (Set.instMembership.{u_3} gammaSets) 𝔗;
    let memα := Membership.mem.{u_1, u_1} α sets (Set.instMembership.{u_1} α);
    let memγ := Membership.mem.{u_3, u_3} γ gammaSets (Set.instMembership.{u_3} γ);
    let targetPoints := Set.Elem.{u_3} γ;
    let targetFunctions := fun s : gammaSets =>
      UniformFun.{u_3, u_2} (targetPoints s) β;
    let targetRestrict := fun s : gammaSets => fun g : target =>
      Set.domRestrict.{u_3, u_2} γ (fun _x : γ => β) s
        (UniformOnFun.underlying.{u_3, u_2} γ β 𝔗 g);
    let sourcePoints := Set.Elem.{u_1} α;
    let sourceFunctions := fun s : sets =>
      UniformFun.{u_1, u_2} (sourcePoints s) β;
    let sourceRestrict := fun s : sets => fun g : source =>
      Set.domRestrict.{u_1, u_2} α (fun _x : α => β) s
        (UniformOnFun.underlying.{u_1, u_2} α β 𝔖 g);
    let targetPointUniform := fun s : gammaSets =>
      UniformFun.uniformSpace.{u_3, u_2} (targetPoints s) β uβ;
    let sourcePointUniform := fun s : sets =>
      UniformFun.uniformSpace.{u_1, u_2} (sourcePoints s) β uβ;
    let piece := fun t : gammaSets =>
      UniformSpace.comap.{(max u_3 u_2), (max u_3 u_2)} target (targetFunctions t)
        (targetRestrict t) (targetPointUniform t);
    let atMembers := fun t : gammaSets => fun _ht : inFamily t => piece t;
    let atSet := fun t : gammaSets =>
      iInf.{(max u_3 u_2), 0} targetStructures (inFamily t) targetInfSet (atMembers t);
    let imagePoint := fun t : gammaSets => fun x : targetPoints t =>
      Subtype.mk.{(u_1 + 1)} α (fun a : α => memα (image t) a)
        (f (Subtype.val.{(u_3 + 1)} γ (fun b : γ => memγ t b) x))
        (Set.mem_image_of_mem.{u_3, u_1} γ α f
          (Subtype.val.{(u_3 + 1)} γ (fun b : γ => memγ t b) x) t
          (Subtype.property.{(u_3 + 1)} γ (fun b : γ => memγ t b) x));
    let restrictedPre := fun t : gammaSets => fun g : sourceFunctions (image t) =>
      Function.comp.{(u_3 + 1), (u_1 + 1), (u_2 + 1)} (targetPoints t) (sourcePoints (image t))
        β g (imagePoint t);
    let continuous := fun w : targetStructures =>
      UniformContinuous.{(max u_1 u_2), (max u_3 u_2)} source target sourceUniform w pre; :
    UniformContinuous.{(max u_1 u_2), (max u_3 u_2)} source target sourceUniform
      targetUniform pre :=
  Iff.mpr (continuous targetUniform) (∀ t : gammaSets, continuous (atSet t))
    (uniformContinuous_iInf_rng.{(max u_1 u_2), (max u_3 u_2), (u_3 + 1)}
      source target gammaSets pre sourceUniform atSet)
    (fun t : gammaSets =>
      Iff.mpr (continuous (atSet t)) (∀ _ht : inFamily t, continuous (piece t))
        (uniformContinuous_iInf_rng.{(max u_1 u_2), (max u_3 u_2), 0}
          source target (inFamily t) pre sourceUniform (atMembers t))
        (fun ht : inFamily t =>
          uniformContinuous_comap'.{(max u_1 u_2), (max u_3 u_2), (max u_3 u_2)}
            source (targetFunctions t) target (targetRestrict t) pre
            (targetPointUniform t) sourceUniform
            (UniformContinuous.comp.{(max u_1 u_2), (max u_1 u_2), (max u_3 u_2)} source
              (sourceFunctions (image t)) (targetFunctions t) sourceUniform
              (sourcePointUniform (image t)) (targetPointUniform t)
              (restrictedPre t) (sourceRestrict (image t))
              (UniformFun.precomp_uniformContinuous.{u_1, u_2, u_3}
                (sourcePoints (image t)) β (targetPoints t) uβ (imagePoint t))
              (UniformOnFun.uniformContinuous_restrict.{u_1, u_2} α β (image t) uβ 𝔖 (hf t ht)))))
end_theorem

explicit_def computable
/-- Turn a bijection `e : γ ≃ α` such that we have both `∀ T ∈ 𝔗, e '' T ∈ 𝔖` and
`∀ S ∈ 𝔖, e ⁻¹' S ∈ 𝔗` into a uniform isomorphism `(γ →ᵤ[𝔗] β) ≃ᵤ (α →ᵤ[𝔖] β)` by pre-composing. -/
@[expose] protected congrLeft.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
    [_ as uβ : UniformSpace.{u_2} β]
    let setsα := Set.{u_1} α;
    let familiesα := Set.{u_1} setsα;
    {𝔖 : familiesα}
    let setsγ := Set.{u_3} γ;
    let familiesγ := Set.{u_3} setsγ;
    {𝔗 : familiesγ}
    let equivalences := Equiv.{(u_3 + 1), (u_1 + 1)} γ α;
    (e : equivalences)
    let forward := DFunLike.coe.{(max (u_1 + 1) (u_3 + 1)), (u_3 + 1), (u_1 + 1)}
      equivalences γ (fun _x : γ => α)
      (EquivLike.toFunLike.{(max (u_1 + 1) (u_3 + 1)), (u_3 + 1), (u_1 + 1)}
        equivalences γ α (Equiv.instEquivLike.{(u_3 + 1), (u_1 + 1)} γ α)) e;
    let preimage := Set.preimage.{u_3, u_1} γ α forward;
    (he : LE.le.{u_3} familiesγ (Set.instLE.{u_3} setsγ) 𝔗
      (Set.preimage.{u_3, u_1} setsγ setsα (Set.image.{u_3, u_1} γ α forward) 𝔖))
    (he' : LE.le.{u_1} familiesα (Set.instLE.{u_1} setsα) 𝔖
      (Set.preimage.{u_1, u_3} setsα setsγ preimage 𝔗))
    let source := UniformOnFun.{u_3, u_2} γ β 𝔗;
    let target := UniformOnFun.{u_1, u_2} α β 𝔖;
    let sourceUniform := UniformOnFun.uniformSpace.{u_3, u_2} γ β uβ 𝔗;
    let targetUniform := UniformOnFun.uniformSpace.{u_1, u_2} α β uβ 𝔖;
    let pointwise := Equiv.arrowCongr.{(u_3 + 1), (u_2 + 1), (u_1 + 1), (u_2 + 1)}
      γ β α β e (Equiv.refl.{(u_2 + 1)} β);
    let inverse := Equiv.invFun.{(u_3 + 1), (u_1 + 1)} γ α e;
    let invImage := Set.image.{u_1, u_3} α γ inverse;
    let inFamilyα := Membership.mem.{u_1, u_1} setsα familiesα (Set.instMembership.{u_1} setsα) 𝔖;
    let inFamilyγ := Membership.mem.{u_3, u_3} setsγ familiesγ (Set.instMembership.{u_3} setsγ) 𝔗; :
    UniformEquiv.{(max u_2 u_3), (max u_2 u_1)} source target sourceUniform targetUniform :=
  UniformEquiv.mk.{(max u_3 u_2), (max u_1 u_2)} source target sourceUniform targetUniform
    (Equiv.trans.{(max (u_3 + 1) (u_2 + 1)), (max (u_3 + 1) (u_2 + 1)),
        (max (u_1 + 1) (u_2 + 1))} source (γ → β) target
      (UniformOnFun.toFun.{u_3, u_2} γ β 𝔗)
      (Equiv.trans.{(max (u_3 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)),
          (max (u_1 + 1) (u_2 + 1))} (γ → β) (α → β) target
        pointwise (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖)))
    (UniformOnFun.precomp_uniformContinuous.{u_3, u_2, u_1} γ β α uβ 𝔗 𝔖 inverse
      (fun s : setsα => fun hs : inFamilyα s =>
        Eq.subst.{(u_3 + 1)} setsγ inFamilyγ (preimage s) (invImage s)
          (Eq.symm.{(u_3 + 1)} setsγ (invImage s) (preimage s)
            (Equiv.image_symm_eq_preimage.{u_3, u_1} γ α e s))
          (he' s hs)))
    (UniformOnFun.precomp_uniformContinuous.{u_1, u_2, u_3} α β γ uβ 𝔖 𝔗 forward he)
end_def

end UniformOnFun
