-- Definitional CNF

import HandbookOfPracticalLogicLean.Prop.Replace.Var.One.Rec.Replace
import HandbookOfPracticalLogicLean.Prop.Replace.Formula.Replace
import HandbookOfPracticalLogicLean.Prop.Semantics
import HandbookOfPracticalLogicLean.Prop.Syntax.SubFormula
import HandbookOfPracticalLogicLean.Prop.TruthTable
import HandbookOfPracticalLogicLean.Prop.NF.ListConj.ListConj
import HandbookOfPracticalLogicLean.Prop.NF.ListConj.Semantics

import MathlibExtraLean.Fresh


import Mathlib.Tactic

import Init.Data.List.Basic
import Batteries.Data.HashMap


set_option linter.style.docString false
set_option linter.style.emptyLine false
set_option linter.style.longLine false


open Formula_


theorem theorem_2_10
  (U : String)
  (V : Formula_)
  (F : Formula_)
  (h1 : ¬ var_occurs_in_formula U V) :
  are_equisatisfiable (replace_var_one_rec U V F) (and_ (iff_ (var_ U) V) F) :=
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
    obtain ⟨σ, a1⟩ := a1
    apply Exists.intro (Function.updateITE' σ U (eval σ V))
    constructor
    · simp only [Function.updateITE']
      split
      case isTrue c1 =>
        apply theorem_2_2
        intro A a2
        unfold Function.updateITE'
        split
        case isTrue c2 =>
          rewrite [c2] at h1
          contradiction
        case isFalse c2 =>
          apply Eq.refl
      case isFalse c2 =>
        contradiction
    · exact a1
  · intro a1
    obtain ⟨σ, a1_left, a1_right⟩ := a1
    apply Exists.intro σ
    simp only [← Function.updateITE_eq_Function.updateITE']
    simp only [Function.updateITE_same σ U (eval σ V) a1_left]
    exact a1_right


-- From Claude

structure TseitinResult where
  var_set : Finset String
  def_list : List Formula_
  lit : Formula_


/--
  Introduces a fresh variable `V` and the definition `V ↔ F`.
-/
def add_def
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_) :
  TseitinResult :=
  let V := fresh cs c var_set
  { var_set := insert V var_set
    def_list := iff_ (var_ V) F :: def_list
    lit := var_ V }


def tseitin_aux
  (cs : String)
  (c : Char)
  (var_set : Finset String) :
  Formula_ → TseitinResult
  | false_ => { var_set := var_set, def_list := [], lit := false_ }
  | true_ => { var_set := var_set, def_list := [], lit := true_ }
  | var_ X => { var_set := var_set, def_list := [], lit := var_ X }
  | not_ phi =>
      let r := tseitin_aux cs c var_set phi
      add_def cs c r.var_set r.def_list (not_ r.lit)
  | and_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      add_def cs c r2.var_set (r1.def_list ++ r2.def_list) (and_ r1.lit r2.lit)
  | or_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      add_def cs c r2.var_set (r1.def_list ++ r2.def_list) (or_ r1.lit r2.lit)
  | imp_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      add_def cs c r2.var_set (r1.def_list ++ r2.def_list) (imp_ r1.lit r2.lit)
  | iff_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      add_def cs c r2.var_set (r1.def_list ++ r2.def_list) (iff_ r1.lit r2.lit)


def tseitin
  (cs : String)
  (c : Char)
  (F : Formula_) :
  Formula_ :=
  let r := tseitin_aux cs c F.var_set F
  list_conj (r.lit :: r.def_list)


#eval (tseitin_aux "d" '+' {} false_).def_list.map toString
#eval (tseitin_aux "d" '+' {} false_).lit.toString

#eval let F := (Formula_| X); (tseitin_aux "d" '+' F.var_set F).def_list.map toString
#eval let F := (Formula_| X); (tseitin_aux "d" '+' F.var_set F).lit.toString

#eval let F := (Formula_| ~ X); (tseitin_aux "d" '+' F.var_set F).def_list.map toString
#eval let F := (Formula_| ~ X); (tseitin_aux "d" '+' F.var_set F).lit.toString
#eval let F := (Formula_| ~ X); (tseitin "d" '+' F).toString


example
  (X : String)
  (d : String)
  (h1 : ¬ X = d) :
  are_equisatisfiable (not_ (var_ X)) (and_ (var_ d) (iff_ (var_ d) (not_ (var_ X)))) :=
  by
  unfold are_equisatisfiable
  unfold is_satisfiable
  unfold satisfies
  simp only [eval]
  simp only [bool_iff_prop_and]
  simp only [b_iff_eq_true]
  constructor
  · intro a1
    obtain ⟨σ, a1⟩ := a1
    apply Exists.intro (Function.updateITE σ d true)
    constructor
    · unfold Function.updateITE
      split
      case isTrue c1 =>
        apply Eq.refl
      case isFalse c1 =>
        contradiction
    · unfold Function.updateITE
      split
      case isTrue c1 =>
        rewrite [a1]
        apply Eq.refl
      case isFalse c1 =>
        contradiction
  · intro a1
    obtain ⟨σ, ⟨a1_left, a1_right⟩⟩ := a1
    rewrite [a1_left] at a1_right
    apply Exists.intro σ
    rewrite [← a1_right]
    apply Eq.refl


#eval (tseitin "d" '+' (Formula_| ((p \/ (q /\ ~ r)) /\ (s \/ t)))).toString

#eval let F := (Formula_| ((p \/ (q /\ ~ r)) /\ (s \/ t))); (tseitin_aux "d" '+' F.var_set F).var_set


theorem var_set_subset_add_def_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_) :
  var_set ⊆ (add_def cs c var_set def_list F).var_set :=
  by
  unfold add_def
  simp only
  apply Finset.subset_insert


theorem add_def_lit_var_set_subset_add_def_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_) :
  (add_def cs c var_set def_list F).lit.var_set ⊆
    (add_def cs c var_set def_list F).var_set :=
  by
  unfold add_def
  simp only
  simp only [Formula_.var_set]
  simp only [Finset.singleton_subset_iff]
  apply Finset.mem_insert_self


theorem add_def_def_var_set_subset_add_def_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ var_set)
  (h2 : ∀ (U : Formula_), U ∈ def_list → U.var_set ⊆ var_set)
  (h3 : D ∈ (add_def cs c var_set def_list F).def_list) :
  D.var_set ⊆ (add_def cs c var_set def_list F).var_set :=
  by
  unfold add_def at h3
  simp only at h3
  simp only [List.mem_cons] at h3

  unfold add_def
  simp only
  cases h3
  case inl h3 =>
    rewrite [h3]
    simp only [Formula_.var_set]
    simp only [Finset.singleton_union]
    apply Finset.insert_subset_insert
    exact h1
  case inr h3 =>
    trans var_set
    · apply h2
      exact h3
    · apply Finset.subset_insert


theorem mem_def_list_imp_mem_add_def_def_list
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (D : Formula_)
  (h1 : D ∈ def_list) :
  D ∈ (add_def cs c var_set def_list F).def_list :=
  by
  unfold add_def
  simp only
  simp only [List.mem_cons]
  right
  exact h1


theorem add_def_sound
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (h1 : ∀ (D : Formula_), D ∈ (add_def cs c var_set def_list F).def_list → eval σ D = true) :
  eval σ (add_def cs c var_set def_list F).lit = eval σ F :=
  by
  unfold add_def at h1
  simp only at h1
  simp only [List.mem_cons] at h1
  simp only [forall_eq_or_imp] at h1
  obtain ⟨h1_left, h1_right⟩ := h1
  simp only [eval] at h1_left
  simp only [b_iff_eq_true] at h1_left
  exact h1_left


theorem eval_updateITE_not_mem
  (σ : ValuationAsTotalFunction)
  (V : String)
  (b : Bool)
  (F : Formula_)
  (h1 : V ∉ F.var_set) :
  eval (Function.updateITE σ V b) F = eval σ F :=
  by
  apply theorem_2_2
  intro X a1
  rewrite [var_occurs_in_formula_iff_mem_formula_var_set] at a1
  unfold Function.updateITE
  split
  case isTrue c1 =>
    rewrite [c1] at a1
    contradiction
  case isFalse c1 =>
    apply Eq.refl


theorem eval_updateITE_iff
  (σ : ValuationAsTotalFunction)
  (V : String)
  (F : Formula_)
  (h1 : V ∉ F.var_set) :
  eval (Function.updateITE σ V (eval σ F)) (iff_ (var_ V) F) = true :=
  by
  simp only [eval]
  simp only [b_iff_eq_true]
  simp only [Function.updateITE]
  split
  case isTrue c1 =>
    rewrite [eval_updateITE_not_mem]
    · apply Eq.refl
    · exact h1
  case isFalse c1 =>
    contradiction


/--
  `τ`, except that the variable introduced by `add_def` is given the value of `F`.
-/
def add_def_valuation
  (τ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_) :
  ValuationAsTotalFunction :=
  Function.updateITE τ (fresh cs c var_set) (eval τ F)


theorem add_def_valuation_agree
  (τ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (X : String)
  (h1 : X ∈ var_set) :
  add_def_valuation τ cs c var_set F X = τ X :=
  by
  unfold add_def_valuation
  unfold Function.updateITE
  split
  case isTrue c1 =>
    rewrite [c1] at h1
    exfalso
    apply fresh_not_mem cs c var_set
    exact h1
  case isFalse c1 =>
    apply Eq.refl


theorem add_def_valuation_def
  (τ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ var_set)
  (h2 : ∀ (U : Formula_), U ∈ def_list → U.var_set ⊆ var_set)
  (h3 : ∀ (U : Formula_), U ∈ def_list → eval τ U = true)
  (h4 : D ∈ (add_def cs c var_set def_list F).def_list) :
  eval (add_def_valuation τ cs c var_set F) D = true :=
  by
  unfold add_def at h4
  simp only at h4
  simp only [List.mem_cons] at h4

  unfold add_def_valuation
  cases h4
  case inl h4 =>
    rewrite [h4]
    apply eval_updateITE_iff
    intro contra
    apply fresh_not_mem cs c var_set
    apply h1
    exact contra
  case inr h4 =>
    rewrite [eval_updateITE_not_mem]
    · apply h3
      exact h4
    · intro contra
      apply fresh_not_mem cs c var_set
      apply h2 D
      · exact h4
      · exact contra


theorem var_set_subset_tseitin_aux_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_) :
  var_set ⊆ (tseitin_aux cs c var_set F).var_set :=
  by
  induction F generalizing var_set
  case false_ | true_ | var_ X =>
    apply Finset.Subset.refl
  case not_ phi ih =>
    unfold tseitin_aux
    simp only
    trans (tseitin_aux cs c var_set phi).var_set
    · apply ih
    · apply var_set_subset_add_def_var_set
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold tseitin_aux
    simp only
    trans (tseitin_aux cs c var_set phi).var_set
    · apply phi_ih
    · trans (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set
      · apply psi_ih
      · apply var_set_subset_add_def_var_set


theorem append_var_set_subset
  (css css' : Finset String)
  (FS GS : List Formula_)
  (U : Formula_)
  (h1 : css ⊆ css')
  (h2 : ∀ (F : Formula_), F ∈ FS → F.var_set ⊆ css)
  (h3 : ∀ (G : Formula_), G ∈ GS → G.var_set ⊆ css')
  (h4 : U ∈ FS ++ GS) :
  U.var_set ⊆ css' :=
  by
  simp only [List.mem_append] at h4
  cases h4
  case inl h4 =>
    trans css
    · apply h2
      exact h4
    · exact h1
  case inr h4 =>
    apply h3
    exact h4


theorem tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (h1 : F.var_set ⊆ var_set) :
  (tseitin_aux cs c var_set F).lit.var_set ⊆ (tseitin_aux cs c var_set F).var_set :=
  by
  cases F
  case false_ | true_ | var_ X =>
    unfold tseitin_aux
    simp only
    exact h1
  case not_ phi =>
    unfold tseitin_aux
    apply add_def_lit_var_set_subset_add_def_var_set
  case
      and_ phi psi
    | or_ phi psi
    | imp_ phi psi
    | iff_ phi psi =>
    unfold tseitin_aux
    apply add_def_lit_var_set_subset_add_def_var_set


theorem tseitin_aux_lit_union_lit_subset_tseitin_aux_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (phi psi : Formula_)
  (h1 : phi.var_set ⊆ var_set)
  (h2 : psi.var_set ⊆ var_set) :
  (tseitin_aux cs c var_set phi).lit.var_set ∪
    (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).lit.var_set ⊆
    (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set :=
  by
  apply Finset.union_subset
  · trans (tseitin_aux cs c var_set phi).var_set
    · apply tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
      exact h1
    · apply var_set_subset_tseitin_aux_var_set
  · apply tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
    trans var_set
    · exact h2
    · apply var_set_subset_tseitin_aux_var_set


theorem tseitin_aux_def_var_set_subset_tseitin_aux_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ var_set)
  (h2 : D ∈ (tseitin_aux cs c var_set F).def_list) :
  D.var_set ⊆ (tseitin_aux cs c var_set F).var_set :=
  by
  induction F generalizing var_set D
  case false_ | true_ | var_ X =>
    unfold tseitin_aux at h2
    simp only at h2
    simp only [List.not_mem_nil] at h2
  case not_ phi ih =>
    unfold Formula_.var_set at h1
    unfold tseitin_aux at h2
    unfold tseitin_aux
    apply add_def_def_var_set_subset_add_def_var_set
    · apply tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
      exact h1
    · intro U a1
      apply ih
      · exact h1
      · exact a1
    · exact h2
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold Formula_.var_set at h1
    simp only [Finset.union_subset_iff] at h1
    obtain ⟨h1_left, h1_right⟩ := h1

    unfold tseitin_aux at h2
    unfold tseitin_aux
    apply add_def_def_var_set_subset_add_def_var_set
    · apply tseitin_aux_lit_union_lit_subset_tseitin_aux_var_set
      · exact h1_left
      · exact h1_right
    · intro U a1
      apply append_var_set_subset
        (tseitin_aux cs c var_set phi).var_set
        (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set
        (tseitin_aux cs c var_set phi).def_list
        (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).def_list
        U
      · apply var_set_subset_tseitin_aux_var_set
      · intro V a2
        apply phi_ih
        · exact h1_left
        · exact a2
      · intro V a2
        apply psi_ih
        · trans var_set
          · exact h1_right
          · apply var_set_subset_tseitin_aux_var_set
        · exact a2
      · exact a1
    · exact h2


theorem tseitin_aux_sound
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (h1 : ∀ (D : Formula_), D ∈ (tseitin_aux cs c var_set F).def_list → eval σ D = true) :
  eval σ (tseitin_aux cs c var_set F).lit = eval σ F :=
  by
  induction F generalizing var_set
  case false_ | true_ | var_ X =>
    unfold tseitin_aux
    simp only
  case not_ phi ih =>
    unfold tseitin_aux at h1
    simp only at h1

    unfold tseitin_aux
    simp only
    rewrite [add_def_sound]
    · unfold eval
      rewrite [ih]
      · apply Eq.refl
      · intro D a1
        apply h1
        apply mem_def_list_imp_mem_add_def_def_list
        exact a1
    · exact h1
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold tseitin_aux at h1
    simp only at h1

    unfold tseitin_aux
    simp only
    rewrite [add_def_sound]
    · unfold eval
      rewrite [phi_ih]
      · rewrite [psi_ih]
        · apply Eq.refl
        · intro D a1
          apply h1
          apply mem_def_list_imp_mem_add_def_def_list
          simp only [List.mem_append]
          right
          exact a1
      · intro D a1
        apply h1
        apply mem_def_list_imp_mem_add_def_def_list
        simp only [List.mem_append]
        left
        exact a1
    · exact h1


theorem eval_eq_true_of_agree
  (σ τ : ValuationAsTotalFunction)
  (css : Finset String)
  (F : Formula_)
  (h1 : ∀ (X : String), X ∈ css → τ X = σ X)
  (h2 : F.var_set ⊆ css)
  (h3 : eval σ F = true) :
  eval τ F = true :=
  by
  rewrite [← h3]
  apply theorem_2_2
  intro X a1
  rewrite [var_occurs_in_formula_iff_mem_formula_var_set] at a1
  apply h1
  apply h2
  exact a1


/--
  Extends `σ` by giving each variable that is introduced by `tseitin_aux` the value of the
  formula that it stands for.
-/
def tseitin_valuation
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String) :
  Formula_ → ValuationAsTotalFunction
  | false_ => σ
  | true_ => σ
  | var_ _ => σ
  | not_ phi =>
      let r := tseitin_aux cs c var_set phi
      let τ := tseitin_valuation σ cs c var_set phi
      add_def_valuation τ cs c r.var_set (not_ r.lit)
  | and_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      let τ1 := tseitin_valuation σ cs c var_set phi
      let τ2 := tseitin_valuation τ1 cs c r1.var_set psi
      add_def_valuation τ2 cs c r2.var_set (and_ r1.lit r2.lit)
  | or_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      let τ1 := tseitin_valuation σ cs c var_set phi
      let τ2 := tseitin_valuation τ1 cs c r1.var_set psi
      add_def_valuation τ2 cs c r2.var_set (or_ r1.lit r2.lit)
  | imp_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      let τ1 := tseitin_valuation σ cs c var_set phi
      let τ2 := tseitin_valuation τ1 cs c r1.var_set psi
      add_def_valuation τ2 cs c r2.var_set (imp_ r1.lit r2.lit)
  | iff_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      let τ1 := tseitin_valuation σ cs c var_set phi
      let τ2 := tseitin_valuation τ1 cs c r1.var_set psi
      add_def_valuation τ2 cs c r2.var_set (iff_ r1.lit r2.lit)


#eval
  let F := (Formula_| ((p /\ q) /\ ~ d))
  let σ : ValuationAsTotalFunction := fun X => X == "p" || X == "q"
  let τ := tseitin_valuation σ "d" '+' F.var_set F
  (["p", "q", "d", "d+", "d++", "d+++"].map (fun X => (X, τ X)), eval τ (tseitin "d" '+' F))


theorem tseitin_valuation_agree
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (V : String)
  (h1 : V ∈ var_set) :
  tseitin_valuation σ cs c var_set F V = σ V :=
  by
  induction F generalizing var_set σ
  case false_ | true_ | var_ X =>
    unfold tseitin_valuation
    apply Eq.refl
  case not_ phi ih =>
    unfold tseitin_valuation
    simp only
    rewrite [add_def_valuation_agree]
    · apply ih
      exact h1
    · apply var_set_subset_tseitin_aux_var_set
      exact h1
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold tseitin_valuation
    simp only
    rewrite [add_def_valuation_agree]
    · rewrite [psi_ih]
      · apply phi_ih
        exact h1
      · apply var_set_subset_tseitin_aux_var_set
        exact h1
    · apply var_set_subset_tseitin_aux_var_set
      apply var_set_subset_tseitin_aux_var_set
      exact h1


theorem tseitin_valuation_def
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ var_set)
  (h2 : D ∈ (tseitin_aux cs c var_set F).def_list) :
  eval (tseitin_valuation σ cs c var_set F) D = true :=
  by
  induction F generalizing var_set σ D
  case false_ | true_ | var_ X =>
    unfold tseitin_aux at h2
    simp only at h2
    simp only [List.not_mem_nil] at h2
  case not_ phi ih =>
    unfold Formula_.var_set at h1

    unfold tseitin_aux at h2
    simp only at h2

    unfold tseitin_valuation
    simp only
    apply add_def_valuation_def
      (tseitin_valuation σ cs c var_set phi)
      cs c
      (tseitin_aux cs c var_set phi).var_set
      (tseitin_aux cs c var_set phi).def_list
      (not_ (tseitin_aux cs c var_set phi).lit)
      D
    · apply tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
      exact h1
    · intro U a1
      apply tseitin_aux_def_var_set_subset_tseitin_aux_var_set
      · exact h1
      · exact a1
    · intro U a1
      apply ih
      · exact h1
      · exact a1
    · exact h2
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold Formula_.var_set at h1
    simp only [Finset.union_subset_iff] at h1
    obtain ⟨h1_left, h1_right⟩ := h1

    unfold tseitin_aux at h2
    simp only at h2

    unfold tseitin_valuation
    simp only
    apply add_def_valuation_def
      (tseitin_valuation (tseitin_valuation σ cs c var_set phi) cs c
        (tseitin_aux cs c var_set phi).var_set psi)
      cs c
      (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set
      ((tseitin_aux cs c var_set phi).def_list ++
        (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).def_list)
    · apply tseitin_aux_lit_union_lit_subset_tseitin_aux_var_set
      · exact h1_left
      · exact h1_right
    · intro U a1
      apply append_var_set_subset
        (tseitin_aux cs c var_set phi).var_set
        (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set
        (tseitin_aux cs c var_set phi).def_list
        (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).def_list
        U
      · apply var_set_subset_tseitin_aux_var_set
      · intro V a2
        apply tseitin_aux_def_var_set_subset_tseitin_aux_var_set
        · exact h1_left
        · exact a2
      · intro V a2
        apply tseitin_aux_def_var_set_subset_tseitin_aux_var_set
        · trans var_set
          · exact h1_right
          · apply var_set_subset_tseitin_aux_var_set
        · exact a2
      · exact a1
    · intro U a1
      simp only [List.mem_append] at a1
      cases a1
      case inl a1 =>
        apply eval_eq_true_of_agree
          (tseitin_valuation σ cs c var_set phi)
          (tseitin_valuation (tseitin_valuation σ cs c var_set phi) cs c
            (tseitin_aux cs c var_set phi).var_set psi)
          (tseitin_aux cs c var_set phi).var_set
          U
        · intro X a2
          apply tseitin_valuation_agree
          exact a2
        · apply tseitin_aux_def_var_set_subset_tseitin_aux_var_set
          · exact h1_left
          · exact a1
        · apply phi_ih
          · exact h1_left
          · exact a1
      case inr a1 =>
        apply psi_ih
        · trans var_set
          · exact h1_right
          · apply var_set_subset_tseitin_aux_var_set
        · exact a1
    · exact h2


/-- If `σ` satisfies `F`, then the extended valuation satisfies the transformed formula. -/
theorem satisfies_imp_satisfies_tseitin
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (F : Formula_)
  (h1 : satisfies σ F) :
  satisfies (tseitin_valuation σ cs c F.var_set F) (tseitin cs c F) :=
  by
  unfold satisfies at h1
  unfold satisfies
  unfold tseitin
  simp only [eval_list_conj_eq_true_iff_forall_eval_eq_true]
  intro D a1
  simp only [List.mem_cons] at a1
  cases a1
  case inl a1 =>
    rewrite [a1]
    rewrite [tseitin_aux_sound]
    · apply eval_eq_true_of_agree σ (tseitin_valuation σ cs c F.var_set F) F.var_set F
      · intro X a2
        apply tseitin_valuation_agree
        exact a2
      · apply Finset.Subset.refl
      · exact h1
    · intro U a2
      apply tseitin_valuation_def
      · apply Finset.Subset.refl
      · exact a2
  case inr a1 =>
    apply tseitin_valuation_def
    · apply Finset.Subset.refl
    · exact a1


/-- If `σ` satisfies the transformed formula, then it also satisfies `F`. -/
theorem satisfies_tseitin_imp_satisfies
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (F : Formula_)
  (h1 : satisfies σ (tseitin cs c F)) :
  satisfies σ F :=
  by
  unfold satisfies at h1
  unfold tseitin at h1
  simp only [eval_list_conj_eq_true_iff_forall_eval_eq_true] at h1
  simp only [List.mem_cons] at h1
  simp only [forall_eq_or_imp] at h1
  obtain ⟨h1_left, h1_right⟩ := h1

  unfold satisfies
  rewrite [← tseitin_aux_sound σ cs c F.var_set F]
  · exact h1_left
  · exact h1_right


theorem tseitin_are_equisatisfiable
  (cs : String)
  (c : Char)
  (F : Formula_) :
  are_equisatisfiable F (tseitin cs c F) :=
  by
  unfold are_equisatisfiable
  unfold is_satisfiable
  constructor
  · intro a1
    obtain ⟨σ, a1⟩ := a1
    apply Exists.intro (tseitin_valuation σ cs c F.var_set F)
    apply satisfies_imp_satisfies_tseitin
    exact a1
  · intro a1
    obtain ⟨σ, a1⟩ := a1
    apply Exists.intro σ
    apply satisfies_tseitin_imp_satisfies σ cs c F
    exact a1
