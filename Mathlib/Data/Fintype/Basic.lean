/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Instances for finite types

This file is a collection of basic `Fintype` instances for types such as `Fin`, `Prod` and pi types.
-/

@[expose] public section

assert_not_exists Monoid

open Function

open Nat

universe u v

variable {α β : Type*}

open Finset

explicit_instance computable
Fin.fintype (n : Nat)
    let fin := Fin n; :
    Fintype.{0} fin :=
  Fintype.mk.{0} fin
    (Finset.mk.{0} fin (Multiset.ofList.{0} fin (List.finRange n)) (List.nodup_finRange n))
    (List.mem_finRange n)
end_theorem

explicit_theorem
Fin.univ_def (n : Nat)
    let fin := Fin n;
    let finsets := Finset.{0} fin;
    let univ := Finset.univ.{0} fin (Fin.fintype n); :
    Eq.{1} finsets univ
      (Finset.mk.{0} fin (Multiset.ofList.{0} fin (List.finRange n)) (List.nodup_finRange n)) :=
  rfl.{1} finsets univ
end_theorem

explicit_theorem
Finset.univ_fin2
    let two := OfNat.ofNat.{0} Nat 2 (instOfNatNat 2);
    let nonzero := Nat.instNeZeroSucc (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1));
    let fin := Fin two;
    let finsets := Finset.{0} fin;
    let univ := Finset.univ.{0} fin (Fin.fintype two);
    let zero :=
      OfNat.ofNat.{0} fin 0
        (Fin.instOfNat two nonzero 0); :
    Eq.{1} finsets univ
      (Insert.insert.{0, 0} fin finsets
        (Finset.instInsert.{0} fin (instDecidableEqFin two))
        zero
        (Singleton.singleton.{0, 0} fin finsets (Finset.instSingleton.{0} fin)
          (OfNat.ofNat.{0} fin 1
            (Fin.instOfNat two nonzero 1)))) :=
  rfl.{1} finsets univ
end_theorem

explicit_theorem
Finset.val_univ_fin (n : Nat)
    let fin := Fin n;
    let multisets := Multiset.{0} fin;
    let univ := Finset.univ.{0} fin (Fin.fintype n); :
    Eq.{1} multisets (Finset.val.{0} fin univ) (Multiset.ofList.{0} fin (List.finRange n)) :=
  rfl.{1} multisets (Finset.val.{0} fin univ)
end_theorem

explicit_theorem
/-- See also `nonempty_encodable`, `nonempty_denumerable`. -/
nonempty_fintype.{u_3} (α : Type u_3) [_ as inst : Finite.{(u_3 + 1)} α]
    let finite := Fintype.{u_3} α;
    let equiv := fun n : Nat => Equiv.{(u_3 + 1), 1} α (Fin n);
    let witness := fun n : Nat => Nonempty.{(u_3 + 1)} (equiv n); :
    Nonempty.{(u_3 + 1)} finite :=
  Exists.elim.{1} Nat witness (Nonempty.{(u_3 + 1)} finite)
    (Finite.exists_equiv_fin.{(u_3 + 1)} α inst)
    (fun n : Nat =>
      Nonempty.map.{(u_3 + 1), (u_3 + 1)} (equiv n) finite (fun e : equiv n =>
        Fintype.ofEquiv.{u_3, 0} α (Fin n) (Fin.fintype n)
          (Equiv.symm.{(u_3 + 1), 1} α (Fin n) e)))
end_theorem

explicit_theorem @[simp]
List.toFinset_finRange (n : Nat)
    let fin := Fin n;
    let dec := instDecidableEqFin n;
    let range := List.finRange n;
    let univ := Finset.univ.{0} fin (Fin.fintype n);
    let elems := List.toFinset.{0} fin dec range;
    let mem := Membership.mem.{0, 0} fin (Finset.{0} fin)
      (SetLike.instMembership.{0, 0} (Finset.{0} fin) fin (Finset.instSetLike.{0} fin)); :
    Eq.{1} (Finset.{0} fin) elems univ :=
  Finset.ext.{0} fin elems univ (fun a : fin =>
    iff_of_true (mem elems a) (mem univ a)
      (Iff.mpr (mem elems a)
        (Membership.mem.{0, 0} fin (List.{0} fin) (List.instMembership.{0} fin) range a)
        (List.mem_toFinset.{0} fin dec range a) (List.mem_finRange n a))
      (Finset.mem_univ.{0} fin (Fin.fintype n) a))
end_theorem

explicit_theorem @[simp]
Fin.univ_val_map.{u_1} {α : Type u_1} {n : Nat} (f : Fin n → α)
    let source := Finset.univ.{0} (Fin n) (Fin.fintype n);
    let mapped := List.map.{0, u_1} (Fin n) α f (List.finRange n);
    let values := List.ofFn.{u_1} α n f;
    let lists := List.{u_1} α;
    let multisets := Multiset.{u_1} α; :
    Eq.{(u_1 + 1)} multisets
      (Multiset.map.{u_1, 0} (Fin n) α f (Finset.val.{0} (Fin n) source))
      (Multiset.ofList.{u_1} α values) :=
  congrArg.{(u_1 + 1), (u_1 + 1)} lists multisets mapped values (Multiset.ofList.{u_1} α)
    (Eq.symm.{(u_1 + 1)} lists values mapped (List.ofFn_eq_map.{u_1} α n f))
end_theorem

explicit_theorem
Fin.univ_image_def.{u_1} {α : Type u_1} {n : Nat} [_ as inst : DecidableEq.{(u_1 + 1)} α]
    (f : Fin n → α)
    let source := Finset.univ.{0} (Fin n) (Fin.fintype n);
    let toFinset := Multiset.toFinset.{u_1} α inst;
    let mapped := Multiset.map.{u_1, 0} (Fin n) α f (Finset.val.{0} (Fin n) source);
    let values := Multiset.ofList.{u_1} α (List.ofFn.{u_1} α n f); :
    Eq.{(u_1 + 1)} (Finset.{u_1} α) (Finset.image.{0, u_1} (Fin n) α inst f source)
      (List.toFinset.{u_1} α inst (List.ofFn.{u_1} α n f)) :=
  congrArg.{(u_1 + 1), (u_1 + 1)} (Multiset.{u_1} α) (Finset.{u_1} α) mapped values toFinset
    (Fin.univ_val_map.{u_1} α n f)
end_theorem

explicit_theorem
Fin.univ_map_def.{u_1} {α : Type u_1} {n : Nat}
    (f : Function.Embedding.{1, (u_1 + 1)} (Fin n) α)
    let source := Finset.univ.{0} (Fin n) (Fin.fintype n);
    let apply := DFunLike.coe.{(u_1 + 1), 1, (u_1 + 1)}
      (Function.Embedding.{1, (u_1 + 1)} (Fin n) α) (Fin n) (fun x : Fin n => α)
      (Function.instFunLikeEmbedding.{1, (u_1 + 1)} (Fin n) α) f;
    let values := List.ofFn.{u_1} α n apply;
    let nodup := List.nodup_ofFn_ofInjective.{u_1} α n apply
      (Function.Embedding.inj'.{1, (u_1 + 1)} (Fin n) α f);
    let lhs := Finset.map.{0, u_1} (Fin n) α f source;
    let rhs := Finset.mk.{u_1} α (Multiset.ofList.{u_1} α values) nodup; :
    Eq.{(u_1 + 1)} (Finset.{u_1} α) lhs rhs :=
  Finset.val_injective.{u_1} α lhs rhs (Fin.univ_val_map.{u_1} α n apply)
end_theorem

explicit_theorem @[simp]
Fin.image_succAbove_univ {n : Nat}
    let plus := HAdd.hAdd.{0, 0, 0} Nat Nat Nat (instHAdd.{0} Nat instAddNat);
    let one := OfNat.ofNat.{0} Nat 1 (instOfNatNat 1);
    let size := plus n one;
    let carrier := Fin size;
    (i : carrier)
    let source := Fin n;
    let finsets := Finset.{0} carrier;
    let dec := instDecidableEqFin size;
    let finite := Fin.fintype size;
    let embed := Fin.succAbove n i;
    let univ := Finset.univ.{0} source (Fin.fintype n);
    let image := Finset.image.{0, 0} source carrier dec embed univ;
    let pivot := Singleton.singleton.{0, 0} carrier finsets (Finset.instSingleton.{0} carrier) i;
    let others := Compl.compl.{0} finsets
      (BooleanAlgebra.toCompl.{0} finsets (Finset.booleanAlgebra.{0} carrier finite dec)) pivot;
    let mem := Membership.mem.{0, 0} carrier finsets
      (SetLike.instMembership.{0, 0} finsets carrier (Finset.instSetLike.{0} carrier));
    let contains := Membership.mem.{0, 0} source (Finset.{0} source)
      (SetLike.instMembership.{0, 0} (Finset.{0} source) source (Finset.instSetLike.{0} source))
      univ;
    let eq := Eq.{1} carrier;
    let hits := fun y : carrier => fun x : source => eq (embed x) y;
    let member := fun y : carrier => fun x : source => And (contains x) (hits y x);
    let exists := Exists.{1} source; :
    Eq.{1} finsets image others :=
  Finset.ext.{0} carrier image others (fun y : carrier =>
    Iff.trans (mem image y) (exists (member y)) (mem others y)
      (Finset.mem_image.{0, 0} source carrier dec embed univ y)
      (Iff.trans (exists (member y)) (exists (hits y)) (mem others y)
        (exists_congr.{1} source (member y) (hits y) (fun x : source =>
          and_iff_right (contains x) (hits y x) (Finset.mem_univ.{0} source (Fin.fintype n) x)))
        (Iff.trans (exists (hits y)) (Not (eq y i)) (mem others y)
          (Fin.exists_succAbove_eq_iff n i y)
          (Iff.symm (mem others y) (Not (eq y i))
            (Iff.trans (mem others y) (Not (mem pivot y)) (Not (eq y i))
              (Finset.mem_compl.{0} carrier pivot finite dec y)
              (not_congr (mem pivot y) (eq y i) (Finset.mem_singleton.{0} carrier i y)))))))
end_theorem

explicit_theorem @[simp]
Fin.image_succ_univ (n : Nat)
    let source := Fin n;
    let plus := HAdd.hAdd.{0, 0, 0} Nat Nat Nat (instHAdd.{0} Nat instAddNat);
    let one := OfNat.ofNat.{0} Nat 1 (instOfNatNat 1);
    let size := plus n one;
    let carrier := Fin size;
    let finsets := Finset.{0} carrier;
    let decEq := instDecidableEqFin size;
    let univ := Finset.univ.{0} source (Fin.fintype n);
    let zero := OfNat.ofNat.{0} Nat 0 (instOfNatNat 0);
    let nonzero := instNeZeroNatHAdd_1 n one (Nat.instNeZeroSucc zero);
    let p := OfNat.ofNat.{0} carrier 0 (Fin.instOfNat size nonzero 0);
    let image := fun f : (source → carrier) =>
      Finset.image.{0, 0} source carrier decEq f univ;
    let pivot := Singleton.singleton.{0, 0} carrier finsets (Finset.instSingleton.{0} carrier) p;
    let others := Compl.compl.{0} finsets
      (BooleanAlgebra.toCompl.{0} finsets
        (Finset.booleanAlgebra.{0} carrier (Fin.fintype size) decEq)) pivot; :
    Eq.{1} finsets (Finset.image.{0, 0} source carrier decEq (Fin.succ n) univ) others :=
  Eq.trans.{1} finsets (image (Fin.succ n)) (image (Fin.succAbove n p)) others
    (congrArg.{1, 1} (source → carrier) finsets (Fin.succ n) (Fin.succAbove n p) image
      (Eq.symm.{1} (source → carrier) (Fin.succAbove n p) (Fin.succ n)
        (Fin.succAbove_zero n)))
    (Fin.image_succAbove_univ n p)
end_theorem

explicit_theorem @[simp]
Fin.image_castSucc (n : Nat)
    let source := Fin n;
    let plus := HAdd.hAdd.{0, 0, 0} Nat Nat Nat (instHAdd.{0} Nat instAddNat);
    let one := OfNat.ofNat.{0} Nat 1 (instOfNatNat 1);
    let size := plus n one;
    let carrier := Fin size;
    let finsets := Finset.{0} carrier;
    let decEq := instDecidableEqFin size;
    let univ := Finset.univ.{0} source (Fin.fintype n);
    let p := Fin.last n;
    let image := fun f : (source → carrier) =>
      Finset.image.{0, 0} source carrier decEq f univ;
    let pivot := Singleton.singleton.{0, 0} carrier finsets (Finset.instSingleton.{0} carrier) p;
    let others := Compl.compl.{0} finsets
      (BooleanAlgebra.toCompl.{0} finsets
        (Finset.booleanAlgebra.{0} carrier (Fin.fintype size) decEq)) pivot; :
    Eq.{1} finsets (Finset.image.{0, 0} source carrier decEq (Fin.castSucc n) univ) others :=
  Eq.trans.{1} finsets (image (Fin.castSucc n)) (image (Fin.succAbove n p)) others
    (congrArg.{1, 1} (source → carrier) finsets (Fin.castSucc n) (Fin.succAbove n p) image
      (Eq.symm.{1} (source → carrier) (Fin.succAbove n p) (Fin.castSucc n)
        (Fin.succAbove_last n)))
    (Fin.image_succAbove_univ n p)
end_theorem

/- The following three lemmas use `Finset.cons` instead of `insert` and `Finset.map` instead of
`Finset.image` to reduce proof obligations downstream. -/
explicit_theorem
/-- Embed `Fin n` into `Fin (n + 1)` by prepending zero to the `univ` -/
Fin.univ_succ (n : Nat)
    let source := Fin n;
    let plus := HAdd.hAdd.{0, 0, 0} Nat Nat Nat (instHAdd.{0} Nat instAddNat);
    let one := OfNat.ofNat.{0} Nat 1 (instOfNatNat 1);
    let size := plus n one;
    let carrier := Fin size;
    let finsets := Finset.{0} carrier;
    let finite := Fin.fintype size;
    let decEq := instDecidableEqFin size;
    let univ := Finset.univ.{0} source (Fin.fintype n);
    let target := Finset.univ.{0} carrier finite;
    let zero := OfNat.ofNat.{0} Nat 0 (instOfNatNat 0);
    let nonzero := instNeZeroNatHAdd_1 n one (Nat.instNeZeroSucc zero);
    let p := OfNat.ofNat.{0} carrier 0 (Fin.instOfNat size nonzero 0);
    let embedding :=
      Function.Embedding.mk.{1, 1} source carrier (Fin.succ n) (Fin.succ_injective n);
    let mapped := Finset.map.{0, 0} source carrier embedding univ;
    let image := Finset.image.{0, 0} source carrier decEq (Fin.succ n) univ;
    let pivot := Singleton.singleton.{0, 0} carrier finsets (Finset.instSingleton.{0} carrier) p;
    let others := Compl.compl.{0} finsets
      (BooleanAlgebra.toCompl.{0} finsets
        (Finset.booleanAlgebra.{0} carrier finite decEq)) pivot;
    let mem := Membership.mem.{0, 0} carrier finsets
      (SetLike.instMembership.{0, 0} finsets carrier (Finset.instSetLike.{0} carrier));
    let absent := fun s : finsets => Not (mem s p);
    let mapEq := Eq.trans.{1} finsets mapped image others
      (Finset.map_eq_image.{0, 0} source carrier decEq embedding univ)
      (Fin.image_succ_univ n);
    let missing := Eq.mpr.{0} (absent mapped) (absent others)
      (congrArg.{1, 1} finsets Prop mapped others absent mapEq)
      (Iff.mpr (absent others) (mem pivot p)
        (Finset.notMem_compl.{0} carrier pivot finite decEq p)
        (Finset.mem_singleton_self.{0} carrier p));
    let cons := Finset.cons.{0} carrier p mapped missing;
    let insert := Insert.insert.{0, 0} carrier finsets (Finset.instInsert.{0} carrier decEq) p; :
    Eq.{1} finsets target cons :=
  Eq.symm.{1} finsets cons target
    (Eq.trans.{1} finsets cons (insert mapped) target
      (Finset.cons_eq_insert.{0} carrier decEq p mapped missing)
      (Eq.trans.{1} finsets (insert mapped) (insert others) target
        (congrArg.{1, 1} finsets finsets mapped others insert mapEq)
        (Finset.insert_compl_self.{0} carrier finite decEq p)))
end_theorem

explicit_theorem
/-- Embed `Fin n` into `Fin (n + 1)` by appending a new `Fin.last n` to the `univ` -/
Fin.univ_castSuccEmb (n : Nat)
    let source := Fin n;
    let plus := HAdd.hAdd.{0, 0, 0} Nat Nat Nat (instHAdd.{0} Nat instAddNat);
    let one := OfNat.ofNat.{0} Nat 1 (instOfNatNat 1);
    let size := plus n one;
    let carrier := Fin size;
    let finsets := Finset.{0} carrier;
    let finite := Fin.fintype size;
    let decEq := instDecidableEqFin size;
    let univ := Finset.univ.{0} source (Fin.fintype n);
    let target := Finset.univ.{0} carrier finite;
    let p := Fin.last n;
    let embedding := Fin.castSuccEmb n;
    let mapped := Finset.map.{0, 0} source carrier embedding univ;
    let image := Finset.image.{0, 0} source carrier decEq (Fin.castSucc n) univ;
    let pivot := Singleton.singleton.{0, 0} carrier finsets (Finset.instSingleton.{0} carrier) p;
    let others := Compl.compl.{0} finsets
      (BooleanAlgebra.toCompl.{0} finsets
        (Finset.booleanAlgebra.{0} carrier finite decEq)) pivot;
    let mem := Membership.mem.{0, 0} carrier finsets
      (SetLike.instMembership.{0, 0} finsets carrier (Finset.instSetLike.{0} carrier));
    let absent := fun s : finsets => Not (mem s p);
    let mapEq := Eq.trans.{1} finsets mapped image others
      (Finset.map_eq_image.{0, 0} source carrier decEq embedding univ)
      (Fin.image_castSucc n);
    let missing := Eq.mpr.{0} (absent mapped) (absent others)
      (congrArg.{1, 1} finsets Prop mapped others absent mapEq)
      (Iff.mpr (absent others) (mem pivot p)
        (Finset.notMem_compl.{0} carrier pivot finite decEq p)
        (Finset.mem_singleton_self.{0} carrier p));
    let cons := Finset.cons.{0} carrier p mapped missing;
    let insert := Insert.insert.{0, 0} carrier finsets (Finset.instInsert.{0} carrier decEq) p; :
    Eq.{1} finsets target cons :=
  Eq.symm.{1} finsets cons target
    (Eq.trans.{1} finsets cons (insert mapped) target
      (Finset.cons_eq_insert.{0} carrier decEq p mapped missing)
      (Eq.trans.{1} finsets (insert mapped) (insert others) target
        (congrArg.{1, 1} finsets finsets mapped others insert mapEq)
        (Finset.insert_compl_self.{0} carrier finite decEq p)))
end_theorem

explicit_theorem
/-- Embed `Fin n` into `Fin (n + 1)` by inserting
around a specified pivot `p : Fin (n + 1)` into the `univ` -/
Fin.univ_succAbove (n : Nat) (p : Fin (Nat.succ n))
    let carrier := Fin (Nat.succ n);
    let finsets := Finset.{0} carrier;
    let finite := Fin.fintype (Nat.succ n);
    let decEq := instDecidableEqFin (Nat.succ n);
    let source := Finset.univ.{0} (Fin n) (Fin.fintype n);
    let target := Finset.univ.{0} carrier finite;
    let embedding := Fin.succAboveEmb n p;
    let mapped := Finset.map.{0, 0} (Fin n) carrier embedding source;
    let image := Finset.image.{0, 0} (Fin n) carrier decEq (Fin.succAbove n p) source;
    let pivot := Singleton.singleton.{0, 0} carrier finsets (Finset.instSingleton.{0} carrier) p;
    let others := Compl.compl.{0} finsets
      (BooleanAlgebra.toCompl.{0} finsets (Finset.booleanAlgebra.{0} carrier finite decEq)) pivot;
    let mapEq := Eq.trans.{1} finsets mapped image others
      (Finset.map_eq_image.{0, 0} (Fin n) carrier decEq embedding source)
      (Fin.image_succAbove_univ n p);
    let mem := Membership.mem.{0, 0} carrier finsets
      (SetLike.instMembership.{0, 0} finsets carrier (Finset.instSetLike.{0} carrier));
    let absent := fun s : finsets => Not (mem s p);
    let missing := Eq.mpr.{0} (absent mapped) (absent others)
      (congrArg.{1, 1} finsets Prop mapped others absent mapEq)
      (Iff.mpr (absent others) (mem pivot p) (Finset.notMem_compl.{0} carrier pivot finite decEq p)
        (Finset.mem_singleton_self.{0} carrier p));
    let cons := Finset.cons.{0} carrier p mapped missing;
    let insert := Insert.insert.{0, 0} carrier finsets (Finset.instInsert.{0} carrier decEq) p; :
    Eq.{1} finsets target cons :=
  Eq.symm.{1} finsets cons target
    (Eq.trans.{1} finsets cons (insert mapped) target
      (Finset.cons_eq_insert.{0} carrier decEq p mapped missing)
      (Eq.trans.{1} finsets (insert mapped) (insert others) target
        (congrArg.{1, 1} finsets finsets mapped others insert mapEq)
        (Finset.insert_compl_self.{0} carrier finite decEq p)))
end_theorem

explicit_theorem @[simp]
Fin.univ_image_get.{u_1} {α : Type u_1} [_ as inst : DecidableEq.{(u_1 + 1)} α]
    (l : List.{u_1} α)
    let length := List.length.{u_1} α l;
    let get := List.get.{u_1} α l;
    let univ := Finset.univ.{0} (Fin length) (Fin.fintype length);
    let image := Finset.image.{0, u_1} (Fin length) α inst get univ;
    let values := List.ofFn.{u_1} α length get;
    let toFinset := List.toFinset.{u_1} α inst;
    let finsets := Finset.{u_1} α; :
    Eq.{(u_1 + 1)} finsets image (toFinset l) :=
  Eq.trans.{(u_1 + 1)} finsets image (toFinset values) (toFinset l)
    (Fin.univ_image_def.{u_1} α length inst get)
    (congrArg.{(u_1 + 1), (u_1 + 1)} (List.{u_1} α) finsets values l toFinset
      (List.ofFn_get.{u_1} α l))
end_theorem

explicit_theorem @[simp]
Fin.univ_image_getElem'.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    [_ as inst : DecidableEq.{(u_2 + 1)} β] (l : List.{u_1} α) (f : α → β)
    let length := List.length.{u_1} α l;
    let source := Finset.univ.{0} (Fin length) (Fin.fintype length);
    let toFinset := List.toFinset.{u_2} β inst;
    let get := GetElem.getElem.{u_1, 0, u_1} (List.{u_1} α) Nat α
      (fun xs : List.{u_1} α => fun i : Nat => LT.lt.{0} Nat instLTNat i (List.length.{u_1} α xs))
      (List.instGetElemNatLtLength.{u_1} α) l;
    let apply := fun i : Fin length => f (get (Fin.val length i) (Fin.isLt length i));
    let lhs := Finset.image.{0, u_2} (Fin length) β inst apply source;
    let values := List.ofFn.{u_2} β length apply;
    let mapped := List.map.{u_1, u_2} α β f l;
    let middle := toFinset values;
    let rhs := toFinset mapped; :
    Eq.{(u_2 + 1)} (Finset.{u_2} β) lhs rhs :=
  Eq.trans.{(u_2 + 1)} (Finset.{u_2} β) lhs middle rhs
    (Fin.univ_image_def.{u_2} β length inst apply)
    (congrArg.{(u_2 + 1), (u_2 + 1)} (List.{u_2} β) (Finset.{u_2} β) values mapped toFinset
      (List.ofFn_getElem_eq_map.{u_1, u_2} α β l f))
end_theorem

explicit_theorem
Fin.univ_image_get'.{u_1, u_2}
    {α : Type u_1}
    {β : Type u_2}
    [_ as inst : DecidableEq.{(u_2 + 1)} β]
    (l : List.{u_1} α)
    (f : α → β)
    let finsets := Finset.{u_2} β;
    let toFinset := List.toFinset.{u_2} β inst;
    let fin := Fin (List.length.{u_1} α l);
    let eq := Eq.{(u_2 + 1)} finsets;
    let univ := Finset.univ.{0} fin (Fin.fintype (List.length.{u_1} α l));
    let image := Finset.image.{0, u_2} fin β inst (fun x : fin => f (List.get.{u_1} α l x)); :
    eq (image univ) (toFinset (List.map.{u_1, u_2} α β f l)) :=
  Fin.univ_image_getElem'.{u_1, u_2} α β inst l f
end_theorem

explicit_theorem
Fin.eq_iff_eq_zero_iff
    let fin := Fin (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2));
    (a : fin) (b : fin)
    let eq := Eq.{1} fin;
    let zero :=
      OfNat.ofNat.{0} fin 0
        (Fin.instOfNat (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2))
          (Nat.instNeZeroSucc (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))) 0); :
    Iff (eq a b) (Iff (eq a zero) (eq b zero)) :=
  Iff.intro (eq a b) (Iff (eq a zero) (eq b zero))
    (fun h : eq a b =>
      Eq.ndrec.{0, 1} fin a (fun b' : fin => Iff (eq a zero) (eq b' zero)) (Iff.rfl (eq a zero)) b
        h) (Fin.fin_two_eq_of_eq_zero_iff a b)
end_theorem

explicit_instance computable
Unique.fintype.{u_3} {α : Type u_3}
    [_ as inst : Unique.{(u_3 + 1)} α] :
    Fintype.{u_3} α :=
  Fintype.ofSubsingleton.{u_3} α
    (Inhabited.default.{(u_3 + 1)} α (Unique.instInhabited.{(u_3 + 1)} α inst))
    (Unique.instSubsingleton.{(u_3 + 1)} α inst)
end_theorem

explicit_instance computable
/-- Short-circuit instance to decrease search for `Unique.fintype`,
since that relies on a subsingleton elimination for `Unique`. -/
Fintype.subtypeEq.{u_1} {α : Type u_1} (y : α)
    let predicate := fun x : α => Eq.{(u_1 + 1)} α x y;
    let elems := Singleton.singleton.{u_1, u_1} α
      (Finset.{u_1} α) (Finset.instSingleton.{u_1} α) y; :
    Fintype.{u_1} (Subtype.{(u_1 + 1)} α predicate) :=
  Fintype.subtype.{u_1} α predicate elems (fun x : α => Finset.mem_singleton.{u_1} α y x)
end_theorem

explicit_instance computable
/-- Short-circuit instance to decrease search for `Unique.fintype`,
since that relies on a subsingleton elimination for `Unique`. -/
Fintype.subtypeEq'.{u_1} {α : Type u_1} (y : α)
    let predicate := fun x : α => Eq.{(u_1 + 1)} α y x;
    let elems := Singleton.singleton.{u_1, u_1} α (Finset.{u_1} α) (Finset.instSingleton.{u_1} α) y;
    let mem := Membership.mem.{u_1, u_1} α (Finset.{u_1} α)
      (SetLike.instMembership.{u_1, u_1} (Finset.{u_1} α) α (Finset.instSetLike.{u_1} α)) elems; :
    Fintype.{u_1} (Subtype.{(u_1 + 1)} α predicate) :=
  Fintype.subtype.{u_1} α predicate elems (fun x : α =>
    Iff.trans (mem x) (Eq.{(u_1 + 1)} α x y) (predicate x) (Finset.mem_singleton.{u_1} α y x)
      (eq_comm.{(u_1 + 1)} α x y))
end_theorem

explicit_theorem
Fintype.univ_empty
    let finsets := Finset.{0} Empty;
    let univ := Finset.univ.{0} Empty Fintype.instEmpty; :
    Eq.{1} finsets univ
      (EmptyCollection.emptyCollection.{0} finsets (Finset.instEmptyCollection.{0} Empty)) :=
  rfl.{1} finsets univ
end_theorem

explicit_theorem
Fintype.univ_pempty.{u_3}
    let finsets := Finset.{u_3} PEmpty.{(u_3 + 1)};
    let univ := Finset.univ.{u_3} PEmpty.{(u_3 + 1)} Fintype.instPEmpty.{u_3}; :
    Eq.{(u_3 + 1)} finsets univ
      (EmptyCollection.emptyCollection.{u_3} finsets
        (Finset.instEmptyCollection.{u_3} PEmpty.{(u_3 + 1)})) :=
  rfl.{(u_3 + 1)} finsets univ
end_theorem

explicit_instance computable
Unit.fintype :
    Fintype.{0} Unit :=
  Fintype.ofSubsingleton.{0} Unit Unit.unit instSubsingletonPUnit.{1}
end_theorem

explicit_theorem
Fintype.univ_unit
    let finsets := Finset.{0} Unit;
    let univ := Finset.univ.{0} Unit Unit.fintype; :
    Eq.{1} finsets univ
      (Singleton.singleton.{0, 0} Unit finsets (Finset.instSingleton.{0} Unit) Unit.unit) :=
  rfl.{1} finsets univ
end_theorem

explicit_instance computable
PUnit.fintype.{u_3} :
    Fintype.{u_3} PUnit.{(u_3 + 1)} :=
  Fintype.ofSubsingleton.{u_3} PUnit.{(u_3 + 1)} PUnit.unit.{(u_3 + 1)}
    instSubsingletonPUnit.{(u_3 + 1)}
end_theorem

explicit_theorem
Fintype.univ_punit.{u_3}
    let finsets := Finset.{u_3} PUnit.{(u_3 + 1)};
    let univ := Finset.univ.{u_3} PUnit.{(u_3 + 1)} PUnit.fintype.{u_3}; :
    Eq.{(u_3 + 1)} finsets univ
      (Singleton.singleton.{u_3, u_3} PUnit.{(u_3 + 1)} finsets
        (Finset.instSingleton.{u_3} PUnit.{(u_3 + 1)}) PUnit.unit.{(u_3 + 1)}) :=
  rfl.{(u_3 + 1)} finsets univ
end_theorem

explicit_theorem
@[simp]
Fintype.univ_bool
    let finsets := Finset.{0} Bool;
    let univ := Finset.univ.{0} Bool Bool.fintype; :
    Eq.{1} finsets univ
      (Insert.insert.{0, 0} Bool finsets (Finset.instInsert.{0} Bool instDecidableEqBool) Bool.true
        (Singleton.singleton.{0, 0} Bool finsets (Finset.instSingleton.{0} Bool) Bool.false)) :=
  rfl.{1} finsets univ
end_theorem

explicit_def computable
/-- Given that `α × β` is a fintype, `α` is also a fintype. -/
@[expose] Fintype.prodLeft.{u_3, u_4} {α : Type u_3} {β : Type u_4}
    [_ as dec : DecidableEq.{(u_3 + 1)} α]
    let product := Prod.{u_3, u_4} α β;
    [_ as finite : Fintype.{(max u_4 u_3)} product]
    [_ as nonempty : Nonempty.{(u_4 + 1)} β]
    let proj := Prod.fst.{u_3, u_4} α β;
    let source := Finset.univ.{(max u_4 u_3)} product finite;
    let values := Finset.image.{(max u_4 u_3), u_3} product α dec proj source;
    let sets := Finset.{u_3} α;
    let mem := Membership.mem.{u_3, u_3} α sets
      (SetLike.instMembership.{u_3, u_3} sets α (Finset.instSetLike.{u_3} α)) values; :
    Fintype.{u_3} α :=
  Fintype.mk.{u_3} α values (fun a : α =>
    Nonempty.elim.{(u_4 + 1)} β (mem a) nonempty (fun b : β =>
      Finset.mem_image_of_mem.{(max u_4 u_3), u_3} product α dec source proj
        (Prod.mk.{u_3, u_4} α β a b)
        (Finset.mem_univ.{(max u_4 u_3)} product finite (Prod.mk.{u_3, u_4} α β a b))))
end_def

attribute [instance_reducible] Fintype.prodLeft

explicit_def computable
/-- Given that `α × β` is a fintype, `β` is also a fintype. -/
@[expose] Fintype.prodRight.{u_3, u_4} {α : Type u_3} {β : Type u_4}
    [_ as dec : DecidableEq.{(u_4 + 1)} β]
    let product := Prod.{u_3, u_4} α β;
    [_ as finite : Fintype.{(max u_4 u_3)} product]
    [_ as nonempty : Nonempty.{(u_3 + 1)} α]
    let proj := Prod.snd.{u_3, u_4} α β;
    let source := Finset.univ.{(max u_4 u_3)} product finite;
    let values := Finset.image.{(max u_4 u_3), u_4} product β dec proj source;
    let sets := Finset.{u_4} β;
    let mem := Membership.mem.{u_4, u_4} β sets
      (SetLike.instMembership.{u_4, u_4} sets β (Finset.instSetLike.{u_4} β)) values; :
    Fintype.{u_4} β :=
  Fintype.mk.{u_4} β values (fun b : β =>
    Nonempty.elim.{(u_3 + 1)} α (mem b) nonempty (fun a : α =>
      Finset.mem_image_of_mem.{(max u_4 u_3), u_4} product β dec source proj
        (Prod.mk.{u_3, u_4} α β a b)
        (Finset.mem_univ.{(max u_4 u_3)} product finite (Prod.mk.{u_3, u_4} α β a b))))
end_def

attribute [instance_reducible] Fintype.prodRight

explicit_instance computable
ULift.fintype.{u_3, u_4} (α : Type u_3)
    [_ as inst : Fintype.{u_3} α] :
    Fintype.{(max u_3 u_4)} (ULift.{u_4, u_3} α) :=
  Fintype.ofEquiv.{(max u_3 u_4), u_3} (ULift.{u_4, u_3} α) α inst
    (Equiv.symm.{(max (u_3 + 1) (u_4 + 1)), (u_3 + 1)} (ULift.{u_4, u_3} α) α
      (Equiv.ulift.{u_4, u_3} α))
end_theorem

explicit_instance computable
PLift.fintype.{u_3} (α : Type u_3)
    [_ as inst : Fintype.{u_3} α] :
    Fintype.{(u_3 + 1)} (PLift.{(u_3 + 1)} α) :=
  Fintype.ofEquiv.{(u_3 + 1), u_3} (PLift.{(u_3 + 1)} α) α inst
    (Equiv.symm.{((u_3 + 1) + 1), (u_3 + 1)} (PLift.{(u_3 + 1)} α) α (Equiv.plift.{(u_3 + 1)} α))
end_theorem

explicit_instance computable
PLift.fintypeProp (p : Prop) [_ as inst : Decidable p]
    let lift := PLift.{0} p;
    let finsets := Finset.{0} lift;
    let singletonLift := Singleton.singleton.{0, 0} lift finsets (Finset.instSingleton.{0} lift);
    let emptyLift :=
      EmptyCollection.emptyCollection.{0} finsets (Finset.instEmptyCollection.{0} lift);
    let ofTrue := fun h : p => singletonLift (PLift.up.{0} p h);
    let ofFalse := fun h : Not p => emptyLift;
    let elems := dite.{1} finsets p inst ofTrue ofFalse;
    let mem := Membership.mem.{0, 0} lift finsets
      (SetLike.instMembership.{0, 0} finsets lift (Finset.instSetLike.{0} lift)); :
    Fintype.{0} lift :=
  Fintype.mk.{0} lift elems (fun x : lift =>
    Eq.mpr.{0} (mem elems x) (mem (singletonLift x) x)
      (congrArg.{1, 1} finsets Prop elems (singletonLift x) (fun s : finsets => mem s x)
        (dite_eq_left.{1} p inst (PLift.down.{0} p x) finsets ofTrue ofFalse))
      (Finset.mem_singleton_self.{0} lift x))
end_theorem

explicit_instance computable
Quotient.fintype.{u_1} {α : Type u_1}
    [_ as inst : Fintype.{u_1} α]
    (s : Setoid.{(u_1 + 1)} α)
    let eqv := HasEquiv.Equiv.{(u_1 + 1), 0} α (instHasEquivOfSetoid.{(u_1 + 1)} α s);
    [_ as inst' :
      DecidableRel.{(u_1 + 1), (u_1 + 1)} α α
        (fun x1 : α =>
          fun x2 : α => eqv x1 x2)] :
    Fintype.{u_1} (Quotient.{(u_1 + 1)} α s) :=
  Fintype.ofSurjective.{u_1, u_1} α (Quotient.{(u_1 + 1)} α s)
    (fun a : Quotient.{(u_1 + 1)} α s =>
      fun b : Quotient.{(u_1 + 1)} α s => Quotient.decidableEq.{(u_1 + 1)} α s inst' a b) inst
    (Quotient.mk''.{(u_1 + 1)} α s) (Quotient.mk''_surjective.{(u_1 + 1)} α s)
end_theorem

explicit_instance computable
PSigma.fintypePropLeft.{u_3}
    {α : Prop}
    {β : α → Type u_3}
    [_ as inst : Decidable α]
    [_ as inst' : ∀ a : α, Fintype.{u_3} (β a)]
    let carrier := PSigma.{0, (u_3 + 1)} α (fun a : α => β a);
    let finsets := Finset.{u_3} carrier;
    let fintype := Fintype.{u_3} carrier;
    let empty :=
      EmptyCollection.emptyCollection.{u_3} finsets
        (Finset.instEmptyCollection.{u_3} carrier); :
    fintype :=
  dite.{(u_3 + 1)} fintype α inst
    (fun h : α =>
      Fintype.ofEquiv.{u_3, u_3} carrier (β h) (inst' h)
        (Equiv.mk.{(u_3 + 1), (u_3 + 1)} (β h) carrier
          (fun x : β h => PSigma.mk.{0, (u_3 + 1)} α (fun a : α => β a) h x)
          (PSigma.snd.{0, (u_3 + 1)} α (fun a : α => β a))
          (fun x : β h => Eq.refl.{(u_3 + 1)} (β h) x)
          (fun x : carrier => Eq.refl.{(u_3 + 1)} carrier x)))
    (fun h : Not α =>
      Fintype.mk.{u_3} carrier empty
        (fun x : carrier =>
          False.elim.{0}
            (Membership.mem.{u_3, u_3} carrier finsets
              (SetLike.instMembership.{u_3, u_3} finsets carrier
                (Finset.instSetLike.{u_3} carrier)) empty x)
            (h (PSigma.fst.{0, (u_3 + 1)} α (fun a : α => β a) x))))
end_theorem

explicit_instance computable
PSigma.fintypePropRight.{u_3}
    {α : Type u_3}
    {β : α → Prop}
    [_ as inst : ∀ a : α, Decidable (β a)]
    [_ as inst' : Fintype.{u_3} α]
    let subtype := Subtype.{(u_3 + 1)} α (fun a : α => β a);
    let carrier := PSigma.{(u_3 + 1), 0} α (fun a : α => β a);
    let forward := fun x : subtype =>
      Subtype.casesOn.{(u_3 + 1), (u_3 + 1)} α (fun a : α => β a)
        (fun _x : subtype => carrier) x
        (fun a : α => fun b : β a =>
          PSigma.mk.{(u_3 + 1), 0} α (fun a' : α => β a') a b);
    let backward := fun x : carrier =>
      PSigma.casesOn.{(u_3 + 1), (u_3 + 1), 0} α (fun a : α => β a)
        (fun _x : carrier => subtype) x
        (fun a : α => fun b : β a =>
          Subtype.mk.{(u_3 + 1)} α (fun a' : α => β a') a b); :
    Fintype.{u_3} carrier :=
  Fintype.ofEquiv.{u_3, u_3} carrier subtype (Subtype.fintype.{u_3} α β inst inst')
    (Equiv.mk.{(u_3 + 1), (u_3 + 1)} subtype carrier forward backward
      (fun x : subtype =>
        Subtype.casesOn.{0, (u_3 + 1)} α (fun a : α => β a)
          (fun y : subtype => Eq.{(u_3 + 1)} subtype (backward (forward y)) y) x
          (fun a : α => fun b : β a =>
            Eq.refl.{(u_3 + 1)} subtype
              (Subtype.mk.{(u_3 + 1)} α (fun a' : α => β a') a b)))
      (fun x : carrier =>
        PSigma.casesOn.{0, (u_3 + 1), 0} α (fun a : α => β a)
          (fun y : carrier => Eq.{(u_3 + 1)} carrier (forward (backward y)) y) x
          (fun a : α => fun b : β a =>
            Eq.refl.{(u_3 + 1)} carrier
              (PSigma.mk.{(u_3 + 1), 0} α (fun a' : α => β a') a b))))
end_theorem

explicit_instance computable
PSigma.fintypePropProp
    {α : Prop}
    {β : α → Prop}
    [_ as inst : Decidable α]
    [_ as inst' : ∀ a : α, Decidable (β a)]
    let carrier := PSigma.{0, 0} α (fun a : α => β a);
    let finsets := Finset.{0} carrier;
    let fintype := Fintype.{0} carrier;
    let existsProof := Exists.{0} α (fun a : α => β a);
    let witness := fun h : existsProof =>
      Exists.elim.{0} α (fun a : α => β a) α h
        (fun a : α => fun _b : β a => a);
    let point := fun h : existsProof =>
      PSigma.mk.{0, 0} α (fun a : α => β a) (witness h)
        (Exists.elim.{0} α (fun a : α => β a) (β (witness h)) h
          (fun a : α => fun b : β a => b));
    let singleton :=
      Singleton.singleton.{0, 0} carrier finsets (Finset.instSingleton.{0} carrier);
    let empty :=
      EmptyCollection.emptyCollection.{0} finsets (Finset.instEmptyCollection.{0} carrier);
    let mem := Membership.mem.{0, 0} carrier finsets
      (SetLike.instMembership.{0, 0} finsets carrier (Finset.instSetLike.{0} carrier)); :
    fintype :=
  dite.{1} fintype existsProof (exists_prop_decidable α β inst inst')
    (fun h : existsProof =>
      Fintype.mk.{0} carrier (singleton (point h))
        (fun x : carrier =>
          PSigma.casesOn.{0, 0, 0} α (fun a : α => β a)
            (fun y : carrier => mem (singleton (point h)) y) x
            (fun _a : α => fun _b : β _a =>
              Finset.mem_singleton_self.{0} carrier (point h))))
    (fun h : Not existsProof =>
      Fintype.mk.{0} carrier empty
        (fun x : carrier =>
          False.elim.{0} (mem empty x)
            (h (Exists.intro.{0} α (fun a : α => β a)
              (PSigma.fst.{0, 0} α (fun a : α => β a) x)
              (PSigma.snd.{0, 0} α (fun a : α => β a) x)))))
end_theorem

explicit_instance computable
pfunFintype.{u_3}
    (p : Prop)
    [_ as inst : Decidable p]
    (α : p → Type u_3)
    [_ as inst' : ∀ hp : p, Fintype.{u_3} (α hp)]
    let carrier := ∀ h : p, α h;
    let finsets := Finset.{u_3} carrier;
    let fintype := Fintype.{u_3} carrier;
    let singleton :=
      Singleton.singleton.{u_3, u_3} carrier finsets (Finset.instSingleton.{u_3} carrier);
    let mem := Membership.mem.{u_3, u_3} carrier finsets
      (SetLike.instMembership.{u_3, u_3} finsets carrier (Finset.instSetLike.{u_3} carrier));
    let impossible := fun hp : Not p => fun h : p =>
      False.elim.{(u_3 + 1)} (α h) (hp h); :
    fintype :=
  dite.{(u_3 + 1)} fintype p inst
    (fun hp : p =>
      Fintype.ofEquiv.{u_3, u_3} carrier (α hp) (inst' hp)
        (Equiv.mk.{(u_3 + 1), (u_3 + 1)} (α hp) carrier
          (fun a : α hp => fun _h : p => a)
          (fun f : carrier => f hp)
          (fun a : α hp => Eq.refl.{(u_3 + 1)} (α hp) a)
          (fun f : carrier => Eq.refl.{(u_3 + 1)} carrier f)))
    (fun hp : Not p =>
      Fintype.mk.{u_3} carrier (singleton (impossible hp))
        (fun f : carrier =>
          Eq.mpr.{0}
            (mem (singleton (impossible hp)) f)
            (mem (singleton (impossible hp)) (impossible hp))
            (congrArg.{(u_3 + 1), 1} carrier Prop f (impossible hp)
              (fun g : carrier => mem (singleton (impossible hp)) g)
              (funext.{0, (u_3 + 1)} p (fun h : p => α h) f (impossible hp)
                (fun h : p =>
                  False.elim.{0} (Eq.{(u_3 + 1)} (α h) (f h) (impossible hp h))
                    (hp h))))
            (Finset.mem_singleton_self.{u_3} carrier (impossible hp))))
end_theorem

section Trunc

explicit_def computable
/-- For `s : Multiset α`, we can lift the existential statement that `∃ x, x ∈ s` to a `Trunc α`.
-/
@[expose] truncOfMultisetExistsMem.{u_3} {α : Type u_3} (s : Multiset.{u_3} α)
    let lists := List.{u_3} α;
    let setoid := List.isSetoid.{u_3} α;
    let ofList := Quotient.mk.{(u_3 + 1)} lists setoid;
    let multisets := Multiset.{u_3} α;
    let mem := Membership.mem.{u_3, u_3} α multisets (Multiset.instMembership.{u_3} α);
    let contains := fun t : multisets => Exists.{(u_3 + 1)} α (fun x : α => mem t x);
    let result := Trunc.{(u_3 + 1)} α;
    let motive := fun t : multisets => (contains t) → result;
    let subsingleton := fun l : lists => Pi.instSubsingleton.{0, (u_3 + 1)}
      (contains (ofList l)) (fun h : contains (ofList l) => result)
      (fun h : contains (ofList l) => Trunc.instSubsingletonTrunc.{(u_3 + 1)} α);
    let empty := ofList (List.nil.{u_3} α); :
    (contains s) → result :=
  Quotient.recOnSubsingleton.{(u_3 + 1), (u_3 + 1)} lists setoid motive subsingleton s
    (fun l : lists => fun h : contains (ofList l) =>
      List.casesOn.{(u_3 + 1), u_3} α (fun xs : lists => motive (ofList xs)) l
        (fun impossible : contains empty =>
          False.elim.{(u_3 + 1)} result
            (Exists.elim.{(u_3 + 1)} α (mem empty) False impossible (List.not_mem_nil.{u_3} α)))
        (fun a : α => fun t : lists =>
          fun witness : contains (ofList (List.cons.{u_3} α a t)) =>
            Trunc.mk.{(u_3 + 1)} α a) h)
end_def

explicit_def computable
/-- A `Nonempty` `Fintype` constructively contains an element.
-/
@[expose] truncOfNonemptyFintype.{u_3} (α : Type u_3) [_ as nonempty : Nonempty.{(u_3 + 1)} α]
    [_ as finite : Fintype.{u_3} α]
    let values := Finset.val.{u_3} α (Finset.univ.{u_3} α finite);
    let mem := Membership.mem.{u_3, u_3} α (Multiset.{u_3} α)
      (Multiset.instMembership.{u_3} α) values; :
    Trunc.{(u_3 + 1)} α :=
  truncOfMultisetExistsMem.{u_3} α values
    (Nonempty.elim.{(u_3 + 1)} α (Exists.{(u_3 + 1)} α mem) nonempty
      (fun x : α => Exists.intro.{(u_3 + 1)} α mem x (Finset.mem_univ_val.{u_3} α finite x)))
end_def

explicit_def computable
/-- By iterating over the elements of a fintype, we can lift an existential statement `∃ a, P a`
to `Trunc (Σ' a, P a)`, containing data.
-/
@[expose] truncSigmaOfExists.{u_3} {α : Type u_3} [_ as finite : Fintype.{u_3} α]
    {P : α → Prop} [_ as dec : DecidablePred.{(u_3 + 1)} α P]
    (h : Exists.{(u_3 + 1)} α (fun a : α => P a))
    let witness := PSigma.{(u_3 + 1), 0} α (fun a : α => P a);
    let inhabited := Nonempty.{(u_3 + 1)} witness; :
    Trunc.{(u_3 + 1)} witness :=
  truncOfNonemptyFintype.{u_3} witness
    (Exists.elim.{(u_3 + 1)} α P inhabited h (fun a : α => fun ha : P a =>
      Nonempty.intro.{(u_3 + 1)} witness (PSigma.mk.{(u_3 + 1), 0} α (fun x : α => P x) a ha)))
    (PSigma.fintypePropRight.{u_3} α P dec finite)
end_def

end Trunc

namespace Multiset

variable [Fintype α] [Fintype β]

explicit_theorem
@[simp]
count_univ.{u_1} {α : Type u_1}
    [_ as inst : Fintype.{u_1} α]
    [_ as inst' : DecidableEq.{(u_1 + 1)} α]
    (a : α)
    let univ := Finset.univ.{u_1} α inst; :
    Eq.{1} Nat (Multiset.count.{u_1} α inst' a (Finset.val.{u_1} α univ))
      (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1)) :=
  Multiset.count_eq_one_of_mem.{u_1} α inst' a (Finset.val.{u_1} α univ) (Finset.nodup.{u_1} α univ)
    (Finset.mem_univ.{u_1} α inst a)
end_theorem

explicit_theorem @[simp]
map_univ_val_equiv.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    [_ as source : Fintype.{u_1} α] [_ as target : Fintype.{u_2} β]
    (e : Equiv.{(u_1 + 1), (u_2 + 1)} α β)
    let equiv := Equiv.{(u_1 + 1), (u_2 + 1)} α β;
    let apply := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      equiv α (fun x : α => β)
      (EquivLike.toFunLike.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
        equiv α β (Equiv.instEquivLike.{(u_1 + 1), (u_2 + 1)} α β)) e;
    let sourceSet := Finset.univ.{u_1} α source;
    let targetSet := Finset.univ.{u_2} β target;
    let embedding := Equiv.toEmbedding.{(u_1 + 1), (u_2 + 1)} α β e;
    let mapped := Finset.map.{u_1, u_2} α β embedding sourceSet;
    let val := Finset.val.{u_2} β; :
    Eq.{(u_2 + 1)} (Multiset.{u_2} β)
      (Multiset.map.{u_2, u_1} α β apply (Finset.val.{u_1} α sourceSet)) (val targetSet) :=
  congrArg.{(u_2 + 1), (u_2 + 1)} (Finset.{u_2} β) (Multiset.{u_2} β) mapped targetSet val
    (Finset.map_univ_equiv.{u_2, u_1} β α target source e)
end_theorem

explicit_theorem
/-- For functions on finite sets, they are bijections iff they map universes into universes. -/
@[simp]
bijective_iff_map_univ_eq_univ.{u_1, u_2} {α : Type u_1} {β : Type u_2}
    [_ as source : Fintype.{u_1} α] [_ as target : Fintype.{u_2} β] (f : α → β)
    let bijective := Function.Bijective.{(u_1 + 1), (u_2 + 1)} α β f;
    let injective := Function.Injective.{(u_1 + 1), (u_2 + 1)} α β f;
    let surjective := Function.Surjective.{(u_1 + 1), (u_2 + 1)} α β f;
    let values := Finset.val.{u_1} α (Finset.univ.{u_1} α source);
    let univ := Finset.univ.{u_2} β target;
    let elems := Finset.val.{u_2} β univ;
    let multisets := Multiset.{u_2} β;
    let mapped := Multiset.map.{u_2, u_1} α β f values;
    let equality := Eq.{(u_2 + 1)} multisets mapped elems;
    let nodup := Multiset.Nodup.{u_2} β;
    let contains := Membership.mem.{u_1, u_1} α (Multiset.{u_1} α)
      (Multiset.instMembership.{u_1} α) values;
    let present := Finset.mem_univ_val.{u_1} α source;
    let mem := Membership.mem.{u_2, u_2} β multisets (Multiset.instMembership.{u_2} β);
    let hits := fun b : β => fun a : α => Eq.{(u_2 + 1)} β (f a) b;
    let witness := fun b : β => fun a : α => And (contains a) (hits b a);
    let exists := Exists.{(u_1 + 1)} α;
    let distinct := fun h : equality =>
      Eq.subst.{(u_2 + 1)} multisets nodup elems mapped
        (Eq.symm.{(u_2 + 1)} multisets mapped elems h) (Finset.nodup.{u_2} β univ);
    let covers := fun h : equality => fun b : β =>
      Eq.subst.{(u_2 + 1)} multisets (fun s : multisets => mem s b) elems mapped
        (Eq.symm.{(u_2 + 1)} multisets mapped elems h) (Finset.mem_univ_val.{u_2} β target b); :
    Iff bijective equality :=
  Iff.intro bijective equality
    (fun bij : bijective =>
      Multiset.map_univ_val_equiv.{u_1, u_2} α β source target
        (Equiv.ofBijective.{(u_1 + 1), (u_2 + 1)} α β f bij))
    (fun h : equality =>
      And.intro injective surjective
        (fun a : α => fun a' : α =>
          Multiset.inj_on_of_nodup_map.{u_2, u_1} α β f values (distinct h) a (present a)
            a' (present a'))
        (fun b : β =>
          Iff.mp (exists (witness b)) (exists (hits b))
            (exists_congr.{(u_1 + 1)} α (witness b) (hits b) (fun a : α =>
              and_iff_right (contains a) (hits b a) (present a)))
            (Iff.mp (mem mapped b) (exists (witness b))
              (Multiset.mem_map.{u_2, u_1} α β f b values) (covers h b))))
end_theorem

end Multiset

explicit_def noncomputable
/-- Auxiliary definition to show `exists_seq_of_forall_finset_exists`. -/
@[expose] seqOfForallFinsetExistsAux.{u_3} {α : Type u_3} [_ as dec : DecidableEq.{(u_3 + 1)} α]
    (P : α → Prop) (r : α → α → Prop)
    let sets := Finset.{u_3} α;
    let mem := Membership.mem.{u_3, u_3} α sets
      (SetLike.instMembership.{u_3, u_3} sets α (Finset.instSetLike.{u_3} α));
    let all := fun s : sets => ∀ x : α, (mem s x) → P x;
    let next := fun s : sets => fun y : α =>
      (all s) → And (P y) (∀ x : α, (mem s x) → r x y);
    (h : ∀ s : sets, Exists.{(u_3 + 1)} α (next s))
    let less := LT.lt.{0} Nat instLTNat;
    let previous := fun n : Nat => ∀ m : Nat, (less m n) → α;
    let prefix := fun n : Nat => fun f : Fin n → α =>
      Finset.image.{0, u_3} (Fin n) α dec f (Finset.univ.{0} (Fin n) (Fin.fintype n));
    let choose := fun s : sets => Classical.choose.{(u_3 + 1)} α (next s) (h s);
    let step := fun n : Nat => fun rec : previous n =>
      choose (prefix n (fun i : Fin n => rec (Fin.val n i) (Fin.isLt n i))); :
    Nat → α :=
  WellFounded.Nat.fix.{1, (u_3 + 1)} Nat (fun n : Nat => α) (fun n : Nat => n) step
end_def

explicit_nat_fix_eq seqOfForallFinsetExistsAux

explicit_theorem
/-- Induction principle to build a sequence, by adding one point at a time satisfying a given
relation with respect to all the previously chosen points.

More precisely, Assume that, for any finite set `s`, one can find another point satisfying
some relation `r` with respect to all the points in `s`. Then one may construct a
function `f : ℕ → α` such that `r (f m) (f n)` holds whenever `m < n`.
We also ensure that all constructed points satisfy a given predicate `P`. -/
exists_seq_of_forall_finset_exists.{u_3} {α : Type u_3}
    (P : α → Prop) (r : α → α → Prop)
    let fs := Finset.{u_3} α;
    let mem := Membership.mem.{u_3, u_3} α fs
      (SetLike.instMembership.{u_3, u_3} fs α (Finset.instSetLike.{u_3} α));
    let Good := fun s : fs => ∀ x : α, mem s x → P x;
    let All := fun s : fs => fun y : α => ∀ x : α, mem s x → r x y;
    let W := fun s : fs => fun y : α => And (P y) (All s y);
    (h : ∀ s : fs, Good s → Exists.{(u_3 + 1)} α (W s))
    let lt := LT.lt.{0} Nat instLTNat;
    let seq := Nat → α;
    let Points := fun g : seq => ∀ n : Nat, P (g n);
    let Related := fun g : seq => ∀ m : Nat, ∀ n : Nat, lt m n → r (g m) (g n);
    let Goal := fun g : seq => And (Points g) (Related g);
    let dec := Classical.typeDecidableEq.{(u_3 + 1)} α;
    let empty := EmptyCollection.emptyCollection.{u_3} fs (Finset.instEmptyCollection.{u_3} α);
    let fallback := Classical.choose.{(u_3 + 1)} α (W empty)
      (h empty (fun x : α => fun hx : mem empty x =>
        False.elim.{0} (P x) (Finset.notMem_empty.{u_3} α x hx)));
    let H := fun s : fs => fun y : α => Good s → W s y;
    let h' := fun s : fs =>
      Classical.byCases (Good s) (Exists.{(u_3 + 1)} α (H s))
        (fun hs : Good s =>
          Exists.imp.{(u_3 + 1)} α (W s) (H s)
            (fun y : α => fun hy : W s y => fun ht : Good s => hy) (h s hs))
        (fun ns : Not (Good s) =>
          Exists.intro.{(u_3 + 1)} α (H s) fallback
            (fun hs : Good s => False.elim.{0} (W s fallback) (ns hs)));
    let f := seqOfForallFinsetExistsAux.{u_3} α dec P r h';
    let value := fun n : Nat => fun i : Fin n => f (Fin.val n i);
    let univ := fun n : Nat => Finset.univ.{0} (Fin n) (Fin.fintype n);
    let image := fun n : Nat => Finset.image.{0, u_3} (Fin n) α dec (value n) (univ n);
    let inUniv := fun n : Nat =>
      Membership.mem.{0, 0} (Fin n) (Finset.{0} (Fin n))
        (SetLike.instMembership.{0, 0} (Finset.{0} (Fin n)) (Fin n)
          (Finset.instSetLike.{0} (Fin n))) (univ n);
    let eqAt := fun n : Nat => fun x : α => fun i : Fin n =>
      Eq.{(u_3 + 1)} α (value n i) x;
    let Index := fun n : Nat => fun x : α => fun i : Fin n =>
      And (inUniv n i) (eqAt n x i);
    let HasIndex := fun n : Nat => fun x : α => Exists.{1} (Fin n) (Index n x);
    let memImage := fun n : Nat => fun x : α =>
      Finset.mem_image.{0, u_3} (Fin n) α dec (value n) (univ n) x;
    let prev := fun n : Nat => fun i : Fin n =>
      Finset.mem_image_of_mem.{0, u_3} (Fin n) α dec (univ n) (value n) i
        (Finset.mem_univ.{0} (Fin n) (Fin.fintype n) i);
    let chosen := fun n : Nat =>
      Classical.choose.{(u_3 + 1)} α (H (image n)) (h' (image n));
    let M := fun n : Nat => W (image n) (f n);
    let point := fun n : Nat => fun hn : M n =>
      And.left (P (f n)) (All (image n) (f n)) hn;
    let step := fun n : Nat => fun hs : Good (image n) =>
      Eq.mpr.{0} (M n) (W (image n) (chosen n))
        (congrArg.{(u_3 + 1), 1} α Prop (f n) (chosen n) (W (image n))
          (seqOfForallFinsetExistsAux.eq_1.{u_3} α dec P r h' n))
        (Classical.choose_spec.{(u_3 + 1)} α (H (image n)) (h' (image n)) hs); :
    Exists.{(u_3 + 1)} seq Goal :=
  have A : ∀ n : Nat, M n :=
    fun n : Nat =>
      Nat.strong_induction_on M n (fun k : Nat => fun ih : (∀ j : Nat, lt j k → M j) =>
        step k (fun x : α => fun hx : mem (image k) x =>
          Exists.elim.{1} (Fin k) (Index k x) (P x)
            (Iff.mp (mem (image k) x) (HasIndex k x) (memImage k x) hx)
            (fun i : Fin k => fun hi : Index k x i =>
              Eq.mp.{0} (P (value k i)) (P x)
                (congrArg.{(u_3 + 1), 1} α Prop (value k i) x P
                  (And.right (inUniv k i) (eqAt k x i) hi))
                (point (Fin.val k i) (ih (Fin.val k i) (Fin.isLt k i))))));
  Exists.intro.{(u_3 + 1)} seq Goal f
    (And.intro (Points f) (Related f)
      (fun n : Nat => point n (A n))
      (fun m : Nat => fun n : Nat => fun hmn : lt m n =>
        And.right (P (f n)) (All (image n) (f n)) (A n) (f m)
          (prev n (Fin.mk n m hmn))))
end_theorem

explicit_theorem
/-- Induction principle to build a sequence, by adding one point at a time satisfying a given
symmetric relation with respect to all the previously chosen points.

More precisely, Assume that, for any finite set `s`, one can find another point satisfying
some relation `r` with respect to all the points in `s`. Then one may construct a
function `f : ℕ → α` such that `r (f m) (f n)` holds whenever `m ≠ n`.
We also ensure that all constructed points satisfy a given predicate `P`. -/
exists_seq_of_forall_finset_exists'.{u_3} {α : Type u_3}
    (P : α → Prop) (r : α → α → Prop) [_ as symm : Std.Symm.{(u_3 + 1)} α r]
    let fs := Finset.{u_3} α;
    let mem := Membership.mem.{u_3, u_3} α fs
      (SetLike.instMembership.{u_3, u_3} fs α (Finset.instSetLike.{u_3} α));
    let Good := fun s : fs => ∀ x : α, mem s x → P x;
    let W := fun s : fs => fun y : α => And (P y) (∀ x : α, mem s x → r x y);
    (h : ∀ s : fs, Good s → Exists.{(u_3 + 1)} α (W s))
    let lt := LT.lt.{0} Nat instLTNat;
    let seq := Nat → α;
    let Points := fun f : seq => ∀ n : Nat, P (f n);
    let Related := fun f : seq => ∀ m : Nat, ∀ n : Nat, lt m n → r (f m) (f n);
    let Ordered := fun f : seq => And (Points f) (Related f);
    let Pair := fun f : seq =>
      Pairwise.{0} Nat (Function.onFun.{1, (u_3 + 1), 1} Nat α Prop r f);
    let Out := fun f : seq => And (Points f) (Pair f);
    let Goal := Exists.{(u_3 + 1)} seq Out; :
    Goal :=
  Exists.elim.{(u_3 + 1)} seq Ordered Goal
    (exists_seq_of_forall_finset_exists.{u_3} α P r h)
    (fun f : seq => fun hf : Ordered f =>
      have rel : Related f := And.right (Points f) (Related f) hf;
      Exists.intro.{(u_3 + 1)} seq Out f
        (And.intro (Points f) (Pair f)
          (And.left (Points f) (Related f) hf)
          (fun m : Nat => fun n : Nat => fun hmn : Ne.{1} Nat m n =>
            Or.elim (lt m n) (lt n m) (r (f m) (f n)) (Nat.lt_or_gt_of_ne m n hmn)
              (fun hlt : lt m n => rel m n hlt)
              (fun hgt : lt n m =>
                Std.Symm.symm.{(u_3 + 1)} α r symm (f n) (f m) (rel n m hgt)))))
end_theorem
