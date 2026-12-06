/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.List
import Archive.Imo.Imo1962Q1
import Archive.MiuLanguage.DecisionNec
import Archive.MiuLanguage.DecisionSuf
import Archive.Wiedijk100Theorems.BallotProblem

/-!
# Retirement of `List.takeI`, `List.getI`, `List.headI`, and `List.getLastI`

Regression coverage for issue #223 verifying that the four `[Inhabited α]`-dependent list
operations and their dedicated lemmas are absent, that checked, optional, and explicit-filler
alternatives preserve the intended laws, and that migrated Mathlib and Archive consumers behave
as specified on boundary and empty inputs.
-/

/-! ## Absence of retired definitions and lemmas -/

/-- info: Unknown constant `List.takeI` -/
#guard_msgs in
#check_failure List.takeI

/-- info: Unknown constant `List.getI` -/
#guard_msgs in
#check_failure List.getI

/-- info: Unknown constant `List.headI` -/
#guard_msgs in
#check_failure List.headI

/-- info: Unknown constant `List.getLastI` -/
#guard_msgs in
#check_failure List.getLastI

/-- info: Unknown constant `List.headI_nil` -/
#guard_msgs in
#check_failure List.headI_nil

/-- info: Unknown constant `List.headI_cons` -/
#guard_msgs in
#check_failure List.headI_cons

/-- info: Unknown constant `List.takeI_length` -/
#guard_msgs in
#check_failure List.takeI_length

/-- info: Unknown constant `List.takeI_nil` -/
#guard_msgs in
#check_failure List.takeI_nil

/-- info: Unknown constant `List.takeI_eq_take` -/
#guard_msgs in
#check_failure List.takeI_eq_take

/-- info: Unknown constant `List.takeI_left` -/
#guard_msgs in
#check_failure List.takeI_left

/-- info: Unknown constant `List.takeI_left'` -/
#guard_msgs in
#check_failure List.takeI_left'

/-- info: Unknown constant `List.getI_nil` -/
#guard_msgs in
#check_failure List.getI_nil

/-- info: Unknown constant `List.getI_cons_zero` -/
#guard_msgs in
#check_failure List.getI_cons_zero

/-- info: Unknown constant `List.getI_cons_succ` -/
#guard_msgs in
#check_failure List.getI_cons_succ

/-- info: Unknown constant `List.getI_eq_getElem` -/
#guard_msgs in
#check_failure List.getI_eq_getElem

/-- info: Unknown constant `List.getI_eq_default` -/
#guard_msgs in
#check_failure List.getI_eq_default

/-- info: Unknown constant `List.getD_default_eq_getI` -/
#guard_msgs in
#check_failure List.getD_default_eq_getI

/-- info: Unknown constant `List.getI_append` -/
#guard_msgs in
#check_failure List.getI_append

/-- info: Unknown constant `List.getI_append_right` -/
#guard_msgs in
#check_failure List.getI_append_right

/-- info: Unknown constant `List.getI_eq_getElem?_getD` -/
#guard_msgs in
#check_failure List.getI_eq_getElem?_getD

/-- info: Unknown constant `List.getI_zero_eq_headI` -/
#guard_msgs in
#check_failure List.getI_zero_eq_headI

/-- info: Unknown constant `List.getLastI_eq_getLast?_getD` -/
#guard_msgs in
#check_failure List.getLastI_eq_getLast?_getD

/-- info: Unknown constant `List.headI_dedup` -/
#guard_msgs in
#check_failure List.headI_dedup

/-- info: Unknown constant `List.headI_mul_tail_prod_of_ne_nil` -/
#guard_msgs in
#check_failure List.headI_mul_tail_prod_of_ne_nil

/-- info: Unknown constant `List.headI_add_tail_sum_of_ne_nil` -/
#guard_msgs in
#check_failure List.headI_add_tail_sum_of_ne_nil

/-- info: Unknown constant `List.headI_add_tail_sum` -/
#guard_msgs in
#check_failure List.headI_add_tail_sum

/-- info: Unknown constant `List.headI_le_sum` -/
#guard_msgs in
#check_failure List.headI_le_sum

/-- info: Unknown constant `Nat.testBit_eq_inth` -/
#guard_msgs in
#check_failure Nat.testBit_eq_inth

/-- info: Unknown constant `Primrec.list_headI` -/
#guard_msgs in
#check_failure Primrec.list_headI

/-- info: Unknown constant `Primrec.list_getI` -/
#guard_msgs in
#check_failure Primrec.list_getI

/-- info: Unknown constant `Set.range_list_getI` -/
#guard_msgs in
#check_failure Set.range_list_getI

/-- info: Unknown constant `Turing.PointedMap.headI_map` -/
#guard_msgs in
#check_failure Turing.PointedMap.headI_map

/-- info: Unknown identifier `Ballot.headI_mem_of_nonempty` -/
#guard_msgs in
#check_failure Ballot.headI_mem_of_nonempty

/-! ## Prefix and explicit-padding laws -/

example : List.take 0 [true, false] = [] := rfl
example : List.take 2 [true, false] = [true, false] := rfl
example : List.take 5 [true, false] = [true, false] := rfl

example {α : Type*} {n : ℕ} {l : List α} (h : n ≤ l.length) : (l.take n).length = n :=
  List.length_take_of_le h

example : List.takeD 0 [true, false] true = [] := rfl
example : List.takeD 2 [true, false] true = [true, false] := rfl
example : List.takeD 3 [true] true = [true, true, true] := rfl
example : List.takeD 3 [true] false = [true, false, false] := rfl
example : List.takeD 1 ([] : List Bool) true = [true] := rfl
example : List.takeD 1 ([] : List Bool) false = [false] := rfl

example {α : Type*} {n : ℕ} {l : List α} (d : α) (h : n ≤ l.length) :
    List.takeD n l d = l.take n :=
  List.takeD_eq_take d h

/-! ## Checked, optional, and explicit-filler indexing and endpoint laws -/

example : ([10, 20] : List ℕ)[0] = 10 := rfl
example : ([10, 20] : List ℕ)[1] = 20 := rfl
example : ([10, 20] : List ℕ)[1]? = some 20 := rfl
example : ([10, 20] : List ℕ)[2]? = none := rfl
example : ([10, 20] : List ℕ).getD 1 99 = 20 := rfl
example : ([10, 20] : List ℕ).getD 2 99 = 99 := rfl
example : ([10, 20] : List ℕ).getD 2 42 = 42 := rfl

example {α : Type*} (l : List α) (d : α) {n : ℕ} (hn : n < l.length) :
    l.getD n d = l[n] :=
  List.getD_eq_getElem l d hn

example {α : Type*} (l : List α) (d : α) {n : ℕ} (hn : l.length ≤ n) :
    l.getD n d = d :=
  List.getD_eq_default l d hn

example {α : Type*} (l : List α) (d : α) : l.getD 0 d = l.headD d :=
  List.getD_zero_eq_headD l d

example : ([] : List ℕ).head? = none := rfl
example : ([] : List ℕ).headD 7 = 7 := rfl
example : ([] : List ℕ).headD 9 = 9 := rfl
example : ([10, 20] : List ℕ).head (by simp) = 10 := rfl
example : ([10, 20] : List ℕ).head? = some 10 := rfl
example : ([10, 20] : List ℕ).headD 99 = 10 := rfl

example : ([] : List ℕ).getLast? = none := rfl
example : ([] : List ℕ).getLastD 7 = 7 := rfl
example : ([] : List ℕ).getLastD 9 = 9 := rfl
example : ([10, 20] : List ℕ).getLast (by simp) = 20 := rfl
example : ([10, 20] : List ℕ).getLast? = some 20 := rfl
example : ([10, 20] : List ℕ).getLastD 99 = 20 := rfl

example {α : Type*} (l : List α) (d : α) : l.headD d = l.head?.getD d :=
  List.headD_eq_head? l d

example {α : Type*} (l : List α) (d : α) : l.getLastD d = l.getLast?.getD d :=
  List.getLastD_eq_getLast?

/-! ## General library consumers -/

example : ([] : List ℕ).dedup.head? = none := List.head?_dedup []
example : ([1, 1, 2] : List ℕ).dedup.head? = some 1 := by
  rw [List.head?_dedup]
  simp
example : ([] : List ℕ).dedup.tail = [] := List.tail_dedup []
example : ([1, 1, 2] : List ℕ).dedup.tail = [2] := by
  rw [List.tail_dedup]
  simp

example {M : Type*} [Monoid M] (l : List M) (h : l ≠ []) : l.head h * l.tail.prod = l.prod :=
  List.head_mul_tail_prod l h

example {M : Type*} [AddMonoid M] (l : List M) (h : l ≠ []) : l.head h + l.tail.sum = l.sum :=
  List.head_add_tail_sum l h

example (l : List ℕ) : l[0]?.getD 0 + l.tail.sum = l.sum :=
  List.getElem?_zero_add_tail_sum l

example (l : List ℕ) : l[0]?.getD 0 ≤ l.sum :=
  List.getElem?_zero_le_sum l

example (l : List ℕ) : l.tail.sum = l.sum ∸ l[0]?.getD 0 :=
  List.tail_sum l

example : (0 : ℕ).bits = [] := Nat.zero_bits
example : (0 : ℕ).bodd = (0 : ℕ).bits.headD false := Nat.bodd_eq_bits_head 0
example : (0 : ℕ).testBit 0 = (0 : ℕ).bits.getD 0 false := Nat.testBit_eq_bits_getD 0 0
example : (5 : ℕ).testBit 10 = false := by
  rw [Nat.testBit_eq_bits_getD]
  decide

example (n i : ℕ) (hi : i < n.bits.length) : n.testBit i = n.bits[i] :=
  Nat.testBit_eq_bits_getElem hi

example {α : Type*} [Primcodable α] : Primrec (@List.head? α) := Primrec.list_head?
example {α : Type*} [Primcodable α] (d : α) : Primrec fun l : List α => l.headD d :=
  Primrec.list_headD d
example {α : Type*} [Primcodable α] (d : α) : Primrec₂ fun (l : List α) n => l.getD n d :=
  Primrec.list_getD d

example {α : Type*} (l : List α) : Set.range l.get = { x | x ∈ l } :=
  Set.range_list_get l

example {α : Type*} (l : List α) :
    Set.range (l[·]? : ℕ → Option α) = insert none (some '' { x | x ∈ l }) :=
  Set.range_list_getElem? l

example {α : Type*} (l : List α) (d : α) :
    (Set.range fun n : ℕ => l[n]?.getD d) = insert d { x | x ∈ l } :=
  Set.range_list_getD l d

/-! ## Turing-machine consumers -/

example {Γ Γ' : Type*} [Inhabited Γ] [Inhabited Γ'] (f : Turing.PointedMap Γ Γ') (l : List Γ) :
    (l.map f).headD default = f (l.headD default) := by simp

example : Turing.ListBlank.mk ([] : List Bool) = Turing.ListBlank.mk [default] :=
  (Turing.ListBlank.mk_append_replicate ([] : List Bool) 1).symm

example : (Turing.ListBlank.mk ([true] : List Bool)).nth 0 = true :=
  Turing.ListBlank.nth_mk_of_lt (by simp)

example : (Turing.ListBlank.mk ([true] : List Bool)).nth 5 = default :=
  Turing.ListBlank.nth_mk_of_le (by simp)

example :
    Turing.TM2to1.trInit (K := Unit) (Γ := fun _ => ℕ) () [] = [(true, fun _ => none)] :=
  rfl

example :
    Turing.TM2to1.trInit (K := Unit) (Γ := fun _ => ℕ) () [1, 2] =
      [(true, Function.update (fun _ => none) () (some 2)),
        (false, Function.update (fun _ => none) () (some 1))] :=
  rfl

example (L : List ℕ) :
    Turing.TM2to1.TrCfg
      (Turing.TM2.init (Γ := fun _ : Unit => ℕ) (Λ := Unit) (σ := Unit) () L)
      (Turing.TM1.init (Turing.TM2to1.trInit (Γ := fun _ : Unit => ℕ) () L) :
        Turing.TM1.Cfg (Turing.TM2to1.Γ' Unit (fun _ => ℕ))
          (Turing.TM2to1.Λ' Unit (fun _ => ℕ) Unit Unit) Unit) :=
  Turing.TM2to1.trCfg_init (Γ := fun _ : Unit => ℕ) () L

example (M : Unit → Turing.TM2.Stmt (fun _ : Unit => ℕ) Unit Unit) :
    (Turing.TM1.eval (Turing.TM2to1.tr M) (Turing.TM2to1.trInit () ([] : List ℕ))).Dom ↔
      (Turing.TM2.eval M () []).Dom :=
  Turing.TM2to1.tr_eval_dom M () []

example (M : Unit → Turing.TM2.Stmt (fun _ : Unit => ℕ) Unit Unit) :
    (Turing.TM1.eval (Turing.TM2to1.tr M) (Turing.TM2to1.trInit () ([1, 2] : List ℕ))).Dom ↔
      (Turing.TM2.eval M () [1, 2]).Dom :=
  Turing.TM2to1.tr_eval_dom M () [1, 2]

example : Turing.ToPartrec.Code.head.eval [] = pure [0] := by simp
example : Turing.ToPartrec.Code.succ.eval [] = pure [1] := by simp
example : Turing.ToPartrec.Code.pred.eval [] = pure [0] := by simp
example :
    (Turing.ToPartrec.Code.cons Turing.ToPartrec.Code.nil Turing.ToPartrec.Code.nil).eval [] =
      pure [0] := by
  simp [Part.bind_eq_bind, Part.pure_eq_some]

example :
    (Turing.ToPartrec.Code.case Turing.ToPartrec.Code.zero Turing.ToPartrec.Code.succ).eval [] =
      pure [0] := by
  simp

example :
    (Turing.ToPartrec.Code.case Turing.ToPartrec.Code.zero Turing.ToPartrec.Code.succ).eval
        [0, 5] = pure [0] := by
  simp

example :
    (Turing.ToPartrec.Code.case Turing.ToPartrec.Code.zero Turing.ToPartrec.Code.succ).eval
        [2, 5] = pure [2] := by
  simp

example : (Turing.ToPartrec.Code.fix Turing.ToPartrec.Code.nil).eval [] = pure [] := by
  rw [Turing.ToPartrec.Code.fix_eval]
  exact Part.eq_some_iff.2 (PFun.mem_fix_iff.2 (Or.inl (by simp [Part.pure_eq_some])))

example : (Turing.ToPartrec.Code.fix Turing.ToPartrec.Code.succ).eval [] = Part.none := by
  rw [Turing.ToPartrec.Code.fix_eval, Part.eq_none_iff]
  intro w hw
  refine PFun.fixInduction hw fun v h IH => ?_
  obtain hbase | ⟨b, hb, _⟩ := PFun.mem_fix_iff.1 h
  · simp [Part.pure_eq_some] at hbase
  · exact IH b hb

example :
    StateTransition.eval Turing.ToPartrec.step
        (Turing.ToPartrec.stepNormal (Turing.ToPartrec.Code.fix Turing.ToPartrec.Code.nil)
          Turing.ToPartrec.Cont.halt []) =
      pure (Turing.ToPartrec.Cfg.halt []) := by
  rw [Turing.ToPartrec.stepNormal_eval]
  have hnil : (Turing.ToPartrec.Code.fix Turing.ToPartrec.Code.nil).eval [] = pure [] := by
    rw [Turing.ToPartrec.Code.fix_eval]
    exact Part.eq_some_iff.2 (PFun.mem_fix_iff.2 (Or.inl (by simp [Part.pure_eq_some])))
  rw [hnil]
  rfl

example :
    StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.PartrecToTM2.init (Turing.ToPartrec.Code.fix Turing.ToPartrec.Code.nil) []) =
      pure (Turing.PartrecToTM2.halt []) := by
  rw [Turing.PartrecToTM2.tr_eval]
  have hnil : (Turing.ToPartrec.Code.fix Turing.ToPartrec.Code.nil).eval [] = pure [] := by
    rw [Turing.ToPartrec.Code.fix_eval]
    exact Part.eq_some_iff.2 (PFun.mem_fix_iff.2 (Or.inl (by simp [Part.pure_eq_some])))
  rw [hnil]
  rfl

/-! ## Archive consumers -/

example : ¬ Imo1962Q1.ProblemPredicate 0 := by
  simp [Imo1962Q1.ProblemPredicate]

example (n : ℕ) :
    Imo1962Q1.ProblemPredicate n ↔
      (Nat.digits 10 n).headD 0 = 6 ∧
        Nat.ofDigits 10 ((Nat.digits 10 n).tail.concat 6) = 4 * n := by
  cases h : Nat.digits 10 n with
  | nil => simp [Imo1962Q1.ProblemPredicate, h]
  | cons d ds => simp [Imo1962Q1.ProblemPredicate, h]

example : ([] : List ℤ) ∈ {l : List ℤ | l.head? = some 1}ᶜ := by
  simp

example {p q : ℕ} {l : List ℤ} (hl : l ∈ Ballot.countedSequence p q) (hne : l ≠ []) :
    l ∈ {l : List ℤ | l.head? = some 1}ᶜ ↔ l.head? = some (-1) := by
  cases l with
  | nil => contradiction
  | cons a tl =>
    rcases Ballot.mem_of_mem_countedSequence hl List.mem_cons_self with rfl | rfl <;> simp

example : ¬ Miu.Goodm [] := Miu.not_goodm_nil
example : decide (Miu.Goodm []) = false := rfl
example : Miu.Goodm [.M, .I] := Miu.goodmi
example : ¬ Miu.Goodm [.I, .M] := by decide
example : ¬ Miu.Goodm [.M, .I, .M] := by decide
example : ¬ Miu.Decstr [] := by decide
example : decide (Miu.Decstr []) = false := rfl

example (xs : Miu.Miustr) (hne : xs ≠ []) :
    Miu.Goodm xs ↔ xs.headD .M = .M ∧ .M ∉ xs.tail := by
  cases xs with
  | nil => contradiction
  | cons a tl => simp [Miu.Goodm]

example (xs : Miu.Miustr) :
    Miu.Decstr xs ↔
      (xs.headD .M = .M ∧ .M ∉ xs.tail) ∧ (xs.count .I % 3 = 1 ∨ xs.count .I % 3 = 2) := by
  cases xs with
  | nil => simp [Miu.Decstr, Miu.Goodm]
  | cons a tl => simp [Miu.Decstr, Miu.Goodm]

example {en : Miu.Miustr} : Miu.Derivable en ↔ Miu.Decstr en :=
  ⟨Miu.decstr_of_der, Miu.der_of_decstr⟩
