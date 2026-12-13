/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Topology.Coherent
public import Mathlib.Topology.UniformSpace.Equiv
public import Mathlib.Topology.UniformSpace.Pi
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic.ApplyFun
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Function spaces for uniform convergence

The type of functions with uniform convergence on a family contains that family in its
parameters. The conversions to and from functions and the type-specific notation use
the same parameters.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Uniformity

section FunctionSpaces

/-- The type of functions from `α` to `β` equipped with the uniform structure and topology of
uniform convergence. We denote it `α →ᵤ β`. -/
def UniformFun (α β : Type*) :=
  α → β

/-- The type of functions from `α` to `β` equipped with the uniform structure and topology of
uniform convergence on some family `𝔖` of subsets of `α`. We denote it `α →ᵤ[𝔖] β`. -/
structure UniformOnFun (α β : Type*) (𝔖 : Set (Set α)) where
  /-- The underlying function. -/
  underlying : α → β

@[inherit_doc] scoped[UniformConvergence] notation:25 α " →ᵤ " β:0 => UniformFun α β

@[inherit_doc] scoped[UniformConvergence] notation:25 α " →ᵤ[" 𝔖 "] " β:0 => UniformOnFun α β 𝔖

open UniformConvergence

variable {α β : Type*} {𝔖 : Set (Set α)}

instance [Nonempty β] : Nonempty (α →ᵤ β) := Pi.instNonempty

instance : FunLike (α →ᵤ[𝔖] β) α β where
  coe := UniformOnFun.underlying
  coe_injective _ _ h := congrArg UniformOnFun.mk h

instance [Nonempty β] : Nonempty (α →ᵤ[𝔖] β) :=
  Nonempty.map UniformOnFun.mk (Pi.instNonempty : Nonempty (α → β))

instance [Subsingleton β] : Subsingleton (α →ᵤ β) :=
  inferInstanceAs <| Subsingleton <| α → β

instance [Subsingleton β] : Subsingleton (α →ᵤ[𝔖] β) :=
  ⟨fun _ _ => DFunLike.ext _ _ fun _ => Subsingleton.elim _ _⟩

/-- Reinterpret `f : α → β` as an element of `α →ᵤ β`. -/
def UniformFun.ofFun : (α → β) ≃ (α →ᵤ β) :=
  ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

/-- Reinterpret `f : α → β` as an element of `α →ᵤ[𝔖] β`. -/
def UniformOnFun.ofFun (𝔖) : (α → β) ≃ (α →ᵤ[𝔖] β) :=
  ⟨UniformOnFun.mk, UniformOnFun.underlying, fun _ => rfl, fun _ => rfl⟩

/-- Reinterpret `f : α →ᵤ β` as an element of `α → β`. -/
def UniformFun.toFun : (α →ᵤ β) ≃ (α → β) :=
  UniformFun.ofFun.symm

/-- Reinterpret `f : α →ᵤ[𝔖] β` as an element of `α → β`. -/
def UniformOnFun.toFun (𝔖) : (α →ᵤ[𝔖] β) ≃ (α → β) :=
  (UniformOnFun.ofFun 𝔖).symm

explicit_theorem @[simp]
UniformFun.toFun_ofFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    let functions := ∀ _x : α, β;
    let wrapped := UniformFun.{u_1, u_2} α β;
    let ofEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} functions wrapped;
    let toEquiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped functions;
    let coe := DFunLike.coe.{
      (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))};
    let funLike := EquivLike.toFunLike.{
      (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))};
    let equivLike := Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))};
    let ofFun := coe ofEquiv functions (fun _f : functions => wrapped)
      (funLike ofEquiv functions wrapped (equivLike functions wrapped))
      (UniformFun.ofFun.{u_1, u_2} α β);
    let toFun := coe toEquiv wrapped (fun _f : wrapped => functions)
      (funLike toEquiv wrapped functions (equivLike wrapped functions))
      (UniformFun.toFun.{u_1, u_2} α β);
    (f : functions) : Eq.{(max (u_1 + 1) (u_2 + 1))} functions (toFun (ofFun f)) f :=
  rfl.{(max (u_1 + 1) (u_2 + 1))} functions (toFun (ofFun f))
end_theorem

explicit_theorem @[simp]
UniformFun.ofFun_toFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    let functions := ∀ _x : α, β;
    let wrapped := UniformFun.{u_1, u_2} α β;
    let ofEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} functions wrapped;
    let toEquiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped functions;
    let coe := DFunLike.coe.{
      (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))};
    let funLike := EquivLike.toFunLike.{
      (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))};
    let equivLike := Equiv.instEquivLike.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))};
    let ofFun := coe ofEquiv functions (fun _f : functions => wrapped)
      (funLike ofEquiv functions wrapped (equivLike functions wrapped))
      (UniformFun.ofFun.{u_1, u_2} α β);
    let toFun := coe toEquiv wrapped (fun _f : wrapped => functions)
      (funLike toEquiv wrapped functions (equivLike wrapped functions))
      (UniformFun.toFun.{u_1, u_2} α β);
    (f : wrapped) : Eq.{(max (u_1 + 1) (u_2 + 1))} wrapped (ofFun (toFun f)) f :=
  rfl.{(max (u_1 + 1) (u_2 + 1))} wrapped (ofFun (toFun f))
end_theorem

explicit_theorem @[simp]
UniformOnFun.toFun_ofFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    {𝔖 : Set.{u_1} (Set.{u_1} α)}
    let functions := ∀ _x : α, β;
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let ofEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} functions wrapped;
    let toEquiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped functions;
    let coe := DFunLike.coe.{
      (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))};
    let funLike := EquivLike.toFunLike.{
      (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))};
    let equivLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))};
    let ofFun := coe ofEquiv functions (fun _f : functions => wrapped)
      (funLike ofEquiv functions wrapped (equivLike functions wrapped))
      (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖);
    let toFun := coe toEquiv wrapped (fun _f : wrapped => functions)
      (funLike toEquiv wrapped functions (equivLike wrapped functions))
      (UniformOnFun.toFun.{u_1, u_2} α β 𝔖);
    (f : functions) : Eq.{(max (u_1 + 1) (u_2 + 1))} functions (toFun (ofFun f)) f :=
  rfl.{(max (u_1 + 1) (u_2 + 1))} functions (toFun (ofFun f))
end_theorem

explicit_theorem @[simp]
UniformOnFun.ofFun_toFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    {𝔖 : Set.{u_1} (Set.{u_1} α)}
    let functions := ∀ _x : α, β;
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let ofEquiv := Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} functions wrapped;
    let toEquiv := Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped functions;
    let coe := DFunLike.coe.{
      (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))};
    let funLike := EquivLike.toFunLike.{
      (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))};
    let equivLike := Equiv.instEquivLike.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))};
    let ofFun := coe ofEquiv functions (fun _f : functions => wrapped)
      (funLike ofEquiv functions wrapped (equivLike functions wrapped))
      (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖);
    let toFun := coe toEquiv wrapped (fun _f : wrapped => functions)
      (funLike toEquiv wrapped functions (equivLike wrapped functions))
      (UniformOnFun.toFun.{u_1, u_2} α β 𝔖);
    (f : wrapped) : Eq.{(max (u_1 + 1) (u_2 + 1))} wrapped (ofFun (toFun f)) f :=
  rfl.{(max (u_1 + 1) (u_2 + 1))} wrapped (ofFun (toFun f))
end_theorem

end FunctionSpaces
