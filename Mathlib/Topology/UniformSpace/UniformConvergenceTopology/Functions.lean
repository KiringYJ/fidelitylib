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

explicit_def computable
/-- The type of functions from `α` to `β` equipped with the uniform structure and topology of
uniform convergence. We denote it `α →ᵤ β`. -/
@[expose] UniformFun.{u_1, u_2} (α : Type u_1) (β : Type u_2) :
    Sort (max (u_1 + 1) (u_2 + 1)) :=
  α → β
end_def

section

universe u_1 u_2

/-- The type of functions from `α` to `β` equipped with the uniform structure and topology of
uniform convergence on some family `𝔖` of subsets of `α`. We denote it `α →ᵤ[𝔖] β`. -/
structure UniformOnFun (α : Type u_1) (β : Type u_2)
    (𝔖 : field_type% (α β) [] .{u_1} Set.{u_1} (Set.{u_1} α) end_field) where
  /-- The underlying function. -/
  underlying : field_type% (α β 𝔖) [] .{u_1, u_2} α → β end_field

end

@[inherit_doc] scoped[UniformConvergence] notation:25 α " →ᵤ " β:0 => UniformFun α β

@[inherit_doc] scoped[UniformConvergence] notation:25 α " →ᵤ[" 𝔖 "] " β:0 => UniformOnFun α β 𝔖

explicit_instance instNonemptyUniformFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    [_ as nonempty : Nonempty.{(u_2 + 1)} β] :
    Nonempty.{(max (u_2 + 1) (u_1 + 1))} (UniformFun.{u_1, u_2} α β) :=
  Pi.instNonempty.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β) (fun _x : α => nonempty)
end_theorem

explicit_instance computable instFunLikeUniformOnFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    {𝔖 : Set.{u_1} (Set.{u_1} α)}
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let underlying := UniformOnFun.underlying.{u_1, u_2} α β 𝔖;
    let wrap := UniformOnFun.mk.{u_1, u_2} α β 𝔖;
    let functions := α → β; :
    FunLike.{(max (u_2 + 1) (u_1 + 1)), (u_1 + 1), (u_2 + 1)} wrapped α β :=
  DFunLike.mk.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)} wrapped α
    (fun _x : α => β) underlying
    (fun x : wrapped => fun y : wrapped =>
      fun h : Eq.{(max (u_1 + 1) (u_2 + 1))} functions (underlying x) (underlying y) =>
        congrArg.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} functions wrapped
          (underlying x) (underlying y) wrap h)
end_theorem

explicit_instance instNonemptyUniformOnFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    {𝔖 : Set.{u_1} (Set.{u_1} α)} [_ as nonempty : Nonempty.{(u_2 + 1)} β]
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖; :
    Nonempty.{(max (u_2 + 1) (u_1 + 1))} wrapped :=
  Nonempty.map.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))}
    (α → β) wrapped (UniformOnFun.mk.{u_1, u_2} α β 𝔖)
    (Pi.instNonempty.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β) (fun _x : α => nonempty))
end_theorem

explicit_instance instSubsingletonUniformFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    [_ as subsingleton : Subsingleton.{(u_2 + 1)} β] :
    Subsingleton.{(max (u_2 + 1) (u_1 + 1))} (UniformFun.{u_1, u_2} α β) :=
  Pi.instSubsingleton.{(u_1 + 1), (u_2 + 1)} α (fun _x : α => β) (fun _x : α => subsingleton)
end_theorem

explicit_instance instSubsingletonUniformOnFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    {𝔖 : Set.{u_1} (Set.{u_1} α)} [_ as subsingleton : Subsingleton.{(u_2 + 1)} β]
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖;
    let codomain := fun _x : α => β;
    let funLike := instFunLikeUniformOnFun.{u_1, u_2} α β 𝔖;
    let underlying := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      wrapped α codomain funLike; :
    Subsingleton.{(max (u_2 + 1) (u_1 + 1))} wrapped :=
  Subsingleton.intro.{(max (u_1 + 1) (u_2 + 1))} wrapped
    (fun x : wrapped => fun y : wrapped =>
      DFunLike.ext.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
        wrapped α codomain funLike x y
        (fun a : α => Subsingleton.elim.{(u_2 + 1)} β subsingleton
          (underlying x a) (underlying y a)))
end_theorem

explicit_def computable
/-- Reinterpret `f : α → β` as an element of `α →ᵤ β`. -/
@[expose] UniformFun.ofFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    let functions := α → β;
    let wrapped := UniformFun.{u_1, u_2} α β; :
    Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} functions wrapped :=
  Equiv.mk.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions wrapped
    (fun f : functions => f) (fun f : wrapped => f)
    (fun f : functions => rfl.{(max (u_1 + 1) (u_2 + 1))} functions f)
    (fun f : wrapped => rfl.{(max (u_1 + 1) (u_2 + 1))} wrapped f)
end_def

explicit_def computable
/-- Reinterpret `f : α → β` as an element of `α →ᵤ[𝔖] β`. -/
@[expose] UniformOnFun.ofFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    (𝔖 : Set.{u_1} (Set.{u_1} α))
    let functions := α → β;
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖; :
    Equiv.{(max (u_1 + 1) (u_2 + 1)), (max (u_2 + 1) (u_1 + 1))} functions wrapped :=
  Equiv.mk.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions wrapped
    (UniformOnFun.mk.{u_1, u_2} α β 𝔖) (UniformOnFun.underlying.{u_1, u_2} α β 𝔖)
    (fun f : functions => rfl.{(max (u_1 + 1) (u_2 + 1))} functions f)
    (fun f : wrapped => rfl.{(max (u_1 + 1) (u_2 + 1))} wrapped f)
end_def

explicit_def computable
/-- Reinterpret `f : α →ᵤ β` as an element of `α → β`. -/
@[expose] UniformFun.toFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    let functions := α → β;
    let wrapped := UniformFun.{u_1, u_2} α β; :
    Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped functions :=
  Equiv.symm.{(max (u_2 + 1) (u_1 + 1)), (max (u_2 + 1) (u_1 + 1))} functions wrapped
    (UniformFun.ofFun.{u_1, u_2} α β)
end_def

explicit_def computable
/-- Reinterpret `f : α →ᵤ[𝔖] β` as an element of `α → β`. -/
@[expose] UniformOnFun.toFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    (𝔖 : Set.{u_1} (Set.{u_1} α))
    let functions := α → β;
    let wrapped := UniformOnFun.{u_1, u_2} α β 𝔖; :
    Equiv.{(max (u_2 + 1) (u_1 + 1)), (max (u_1 + 1) (u_2 + 1))} wrapped functions :=
  Equiv.symm.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))} functions wrapped
    (UniformOnFun.ofFun.{u_1, u_2} α β 𝔖)
end_def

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
