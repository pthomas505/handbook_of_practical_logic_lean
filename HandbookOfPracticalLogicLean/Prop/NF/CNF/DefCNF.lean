-- Definitional CNF

import HandbookOfPracticalLogicLean.Prop.Replace.Var.One.Rec.Replace
import HandbookOfPracticalLogicLean.Prop.Replace.Formula.Replace
import HandbookOfPracticalLogicLean.Prop.Semantics
import HandbookOfPracticalLogicLean.Prop.Syntax.SubFormula
import HandbookOfPracticalLogicLean.Prop.TruthTable
import HandbookOfPracticalLogicLean.Prop.NF.ListConj.ListConj

import MathlibExtraLean.Fresh


import Mathlib.Tactic

import Init.Data.List.Basic
import Batteries.Data.HashMap


set_option linter.style.docString false
set_option linter.style.emptyLine false
set_option linter.style.longLine false


open Formula_


theorem theorem_2_10
  (X : String)
  (P Q : Formula_)
  (h1 : ¬ var_occurs_in_formula X Q) :
  are_equisatisfiable (replace_var_one_rec X Q P) (and_ (iff_ (var_ X) Q) P) :=
  by
  unfold are_equisatisfiable
  unfold is_satisfiable
  unfold satisfies
  simp only [theorem_2_3_one]
  simp only [eval]
  simp only [bool_iff_prop_and]
  simp only [b_iff_eq_true]
  constructor
  · intro a1
    obtain ⟨V, a1⟩ := a1
    apply Exists.intro (Function.updateITE' V X (eval V Q))
    constructor
    · simp only [Function.updateITE']
      simp only [if_pos]
      apply theorem_2_2
      intro A a2
      unfold Function.updateITE'
      split_ifs
      case pos c1 =>
        rewrite [c1] at h1
        contradiction
      case neg c1 =>
        rfl
    · exact a1
  · intro a1
    obtain ⟨V, a1_left, a1_right⟩ := a1
    apply Exists.intro V
    simp only [← Function.updateITE_eq_Function.updateITE']
    simp only [Function.updateITE_same V X (eval V Q) a1_left]
    exact a1_right


@[nolint defsWithUnderscore]
def mk_defs_aux_1 :
  Formula_ → List Formula_
  | and_ phi psi =>
      let phi_list := mk_defs_aux_1 phi
      let psi_list := mk_defs_aux_1 psi
      [and_ phi psi] ++ phi_list ++ psi_list
  | or_ phi psi =>
      let phi_list := mk_defs_aux_1 phi
      let psi_list := mk_defs_aux_1 psi
      [or_ phi psi] ++ phi_list ++ psi_list
  | _ => []

@[nolint defsWithUnderscore]
def mk_defs_aux_2 :
  List Formula_ → List (String × Formula_)
  | [] => []
  | hd :: tl => ((tl.length + 1).repr, hd) :: mk_defs_aux_2 tl

@[nolint defsWithUnderscore]
def mk_defs_aux_3 :
  List (String × Formula_) → List (String × Formula_)
  | [] => []
  | hd :: tl =>
      let tl' := List.map (fun p => (p.fst, replace_formula_one_rec hd.snd (var_ hd.fst) p.snd)) tl
      hd :: mk_defs_aux_3 tl'
  termination_by l => l.length


#eval mk_defs_aux_1 (Formula_| ((p \/ (q /\ ~ r)) /\ s))

#eval mk_defs_aux_2 (mk_defs_aux_1 (Formula_| ((p \/ (q /\ ~ r)) /\ s)))

#eval mk_defs_aux_3 (mk_defs_aux_2 (mk_defs_aux_1 (Formula_| ((p \/ (q /\ ~ r)) /\ s)))).reverse


partial def test_1
  (defs : List Formula_)
  (F : Formula_) :
  (List Formula_) × Formula_ :=
  match List.head? (mk_defs_aux_1 F).reverse with
  | none => (defs, F)
  | some U =>
      let V := fresh "d" '+' (formula_list_var_set (F :: defs))
      test_1 ((iff_ (var_ V) U) :: defs) (replace_formula_one_rec U (var_ V) F)

#eval (test_1 [] (Formula_| ((p \/ (q /\ ~ r)) /\ s)))


@[nolint defsWithUnderscore]
def mk_defs_aux_4
  (defs : List Formula_) :
  Formula_ → (List Formula_ × Formula_)
  | and_ phi psi =>
      let (defs', phi') := mk_defs_aux_4 defs phi
      let (defs'', psi') := mk_defs_aux_4 defs' psi
      let V := fresh "d" '+' (formula_list_var_set (phi' :: psi' :: defs' ++ defs''))
      (((iff_ (var_ V) (and_ phi' psi')) :: defs''), var_ V)
  | or_ phi psi =>
      let (defs', phi') := mk_defs_aux_4 defs phi
      let (defs'', psi') := mk_defs_aux_4 defs' psi
      let V := fresh "d" '+' (formula_list_var_set (phi' :: psi' :: defs' ++ defs''))
      (((iff_ (var_ V) (or_ phi' psi')) :: defs''), var_ V)
  | F => (defs, F)

#eval (mk_defs_aux_4 [] (Formula_| ((p \/ (d /\ ~ r)) /\ s)))

#eval (mk_defs_aux_4 [] (Formula_| ((((p /\ q) /\ ~ r) \/ (r /\ (~ p \/ ~ q))) /\ (~ s \/ (p /\ t)))))


-- https://avigad.github.io/lamr/decision_procedures_for_propositional_logic.html#the-tseitin-transformation

@[nolint defsWithUnderscore]
def mk_defs_aux
  (acc : Array Formula_) :
  Formula_ → (Formula_ × Array Formula_)
  | false_ => (false_, acc)
  | true_ => (true_, acc)
  | var_ X =>
      (var_ X, acc)
/-
      match acc.findIdx? (· = (var_ X)) with
      | some n => (var_ s!"def_{n}", acc)
      | none => (var_ s!"def_{acc.size}", acc.push (var_ X))
-/
  | not_ (var_ X) =>
      (not_ (var_ X), acc)
/-
      match acc.findIdx? (· = (var_ X)) with
      | some n => (not_ (var_ s!"def_{n}"), acc)
      | none => (not_ (var_ s!"def_{acc.size}"), acc.push (var_ X))
-/
  | and_ phi psi =>
      let (phi_def, phi_acc) := mk_defs_aux acc phi
      let (psi_def, psi_acc) := mk_defs_aux phi_acc psi
      match psi_acc.findIdx? (· = and_ phi_def psi_def) with
      | some n => (var_ s!"def_{n}", psi_acc)
      | none => (var_ s!"def_{psi_acc.size.repr}", psi_acc.push (and_ phi_def psi_def))
  | or_ phi psi =>
      let (phi_def, phi_acc) := mk_defs_aux acc phi
      let (psi_def, psi_acc) := mk_defs_aux phi_acc psi
      match psi_acc.findIdx? (· = or_ phi_def psi_def) with
      | some n => (var_ s!"def_{n}", psi_acc)
      | none => (var_ s!"def_{psi_acc.size.repr}", psi_acc.push (or_ phi_def psi_def))
  | F => (F, acc)


@[nolint defsWithUnderscore]
def mk_defs
  (F : Formula_) :
  (Formula_ × Array Formula_) :=
  mk_defs_aux #[] F


@[nolint defsWithUnderscore]
def print_defs
  (F : Formula_) :
  IO Unit := do
  let ⟨last, defs⟩ := mk_defs F
  IO.println s!"{last}, where"
  for i in [:defs.size] do
    IO.println s!"def_{i} := {defs[i]!}"

#eval print_defs (Formula_| ((p \/ (q /\ ~ r)) /\ s))

#eval print_defs (Formula_| ((((p /\ q) /\ ~ r) \/ (r /\ (~ p \/ ~ q))) /\ (~ s \/ (p /\ t))))


@[nolint defsWithUnderscore]
def defs_to_cnf_aux :
  List Formula_ → Nat → List Formula_
  | [], _ => []
  | hd :: tl, n => (or_ hd (not_ (var_ s!"def_{n}"))) :: defs_to_cnf_aux tl (n + 1)


@[nolint defsWithUnderscore]
def to_cnf
  (F : Formula_) :
  Formula_ :=
  let ⟨last, defs⟩ := mk_defs F
  list_conj (last :: defs_to_cnf_aux defs.toList 0)


#eval (to_cnf (Formula_| ((((p /\ q) /\ ~ r) \/ (r /\ (~ p \/ ~ q))) /\ (~ s \/ (p /\ t))))).toString
