-- Definitional CNF

import HandbookOfPracticalLogicLean.Prop.Replace.Var.One.Rec.Replace
import HandbookOfPracticalLogicLean.Prop.Replace.Formula.Replace
import HandbookOfPracticalLogicLean.Prop.Semantics
import HandbookOfPracticalLogicLean.Prop.Syntax.SubFormula
import HandbookOfPracticalLogicLean.Prop.TruthTable
import HandbookOfPracticalLogicLean.Prop.NF.ListConj.ListConj
import HandbookOfPracticalLogicLean.Prop.NF.ListConj.IsCNF
import HandbookOfPracticalLogicLean.Prop.NF.ListConj.Semantics
import HandbookOfPracticalLogicLean.Prop.NF.ListDisj.IsDisj
import HandbookOfPracticalLogicLean.Prop.NF.ListOfListsTo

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
  acc_var_set : Finset String
  def_list : List Formula_
  lit : Formula_


def add_def
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_) :
  TseitinResult :=
  let V := fresh cs c acc_var_set
  { acc_var_set := insert V acc_var_set
    def_list := iff_ (var_ V) F :: def_list
    lit := var_ V }


def tseitin_aux
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String) :
  Formula_ → TseitinResult
  | false_ => { acc_var_set := acc_var_set, def_list := [], lit := false_ }
  | true_ => { acc_var_set := acc_var_set, def_list := [], lit := true_ }
  | var_ X => { acc_var_set := acc_var_set, def_list := [], lit := var_ X }
  | not_ phi =>
      let r := tseitin_aux cs c acc_var_set phi
      add_def cs c r.acc_var_set r.def_list (not_ r.lit)
  | and_ phi psi =>
      let r1 := tseitin_aux cs c acc_var_set phi
      let r2 := tseitin_aux cs c r1.acc_var_set psi
      add_def cs c r2.acc_var_set (r1.def_list ++ r2.def_list) (and_ r1.lit r2.lit)
  | or_ phi psi =>
      let r1 := tseitin_aux cs c acc_var_set phi
      let r2 := tseitin_aux cs c r1.acc_var_set psi
      add_def cs c r2.acc_var_set (r1.def_list ++ r2.def_list) (or_ r1.lit r2.lit)
  | imp_ phi psi =>
      let r1 := tseitin_aux cs c acc_var_set phi
      let r2 := tseitin_aux cs c r1.acc_var_set psi
      add_def cs c r2.acc_var_set (r1.def_list ++ r2.def_list) (imp_ r1.lit r2.lit)
  | iff_ phi psi =>
      let r1 := tseitin_aux cs c acc_var_set phi
      let r2 := tseitin_aux cs c r1.acc_var_set psi
      add_def cs c r2.acc_var_set (r1.def_list ++ r2.def_list) (iff_ r1.lit r2.lit)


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

#eval let F := (Formula_| ((p \/ (q /\ ~ r)) /\ (s \/ t))); (tseitin_aux "d" '+' F.var_set F).acc_var_set


--------------------------------------------------------------------------------


/--
  The set `acc_var_set` is a subset of the variable set accumulated by `add_def`.
-/
theorem acc_var_set_subset_add_def_acc_var_set
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_) :
  acc_var_set ⊆ (add_def cs c acc_var_set def_list F).acc_var_set :=
  by
  unfold add_def
  simp only
  apply Finset.subset_insert


/--
  The variables that occur in the literal returned by `add_def` belong to the variable set accumulated by `add_def`.
-/
theorem add_def_lit_var_set_subset_acc_var_set
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_) :
  (add_def cs c acc_var_set def_list F).lit.var_set ⊆
    (add_def cs c acc_var_set def_list F).acc_var_set :=
  by
  unfold add_def
  simp only
  simp only [Formula_.var_set]
  simp only [Finset.singleton_subset_iff]
  apply Finset.mem_insert_self


/--
  If the variables that occur in `F` and in each definition in `def_list` belong to `acc_var_set`, then the variables that occur in each definition returned by `add_def` belong to the variable set accumulated by `add_def`.
-/
theorem add_def_def_list_subset_acc_var_set
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ acc_var_set)
  (h2 : ∀ (U : Formula_), U ∈ def_list → U.var_set ⊆ acc_var_set)
  (h3 : D ∈ (add_def cs c acc_var_set def_list F).def_list) :
  D.var_set ⊆ (add_def cs c acc_var_set def_list F).acc_var_set :=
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
    trans acc_var_set
    · apply h2
      exact h3
    · apply Finset.subset_insert


/--
  Each definition in `def_list` is among the definitions returned by `add_def`.
-/
theorem mem_def_list_imp_mem_add_def_def_list
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (D : Formula_)
  (h1 : D ∈ def_list) :
  D ∈ (add_def cs c acc_var_set def_list F).def_list :=
  by
  unfold add_def
  simp only
  simp only [List.mem_cons]
  right
  exact h1


/--
  The definition introduced by `add_def` is among the definitions returned by `add_def`.
-/
theorem def_mem_add_def_def_list
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_) :
  iff_ (var_ (fresh cs c acc_var_set)) F ∈ (add_def cs c acc_var_set def_list F).def_list :=
  by
  unfold add_def
  simp only
  apply List.mem_cons_self


/--
  If `σ` satisfies the definition introduced by `add_def`, then the literal returned by `add_def` and the formula `F` have the same value under `σ`.
-/
theorem add_def_sound
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (h1 : satisfies σ (iff_ (var_ (fresh cs c acc_var_set)) F)) :
  eval σ (add_def cs c acc_var_set def_list F).lit = eval σ F :=
  by
  unfold satisfies at h1
  simp only [eval] at h1
  simp only [b_iff_eq_true] at h1

  unfold add_def
  simp only
  simp only [eval]
  exact h1


--------------------------------------------------------------------------------


/--
  The set `acc_var_set` is a subset of the variable set accumulated by `tseitin_aux`.
-/
theorem acc_var_set_subset_tseitin_aux_acc_var_set
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_) :
  acc_var_set ⊆ (tseitin_aux cs c acc_var_set F).acc_var_set :=
  by
  induction F generalizing acc_var_set
  case false_ | true_ | var_ X =>
    apply Finset.Subset.refl
  case not_ phi ih =>
    unfold tseitin_aux
    simp only
    set r := tseitin_aux cs c acc_var_set phi
    trans r.acc_var_set
    · apply ih
    · apply acc_var_set_subset_add_def_acc_var_set
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold tseitin_aux
    simp only
    set r1 := tseitin_aux cs c acc_var_set phi
    set r2 := tseitin_aux cs c r1.acc_var_set psi
    trans r1.acc_var_set
    · apply phi_ih
    · trans r2.acc_var_set
      · apply psi_ih
      · apply acc_var_set_subset_add_def_acc_var_set


/--
  If `css` is a subset of `acc_var_set`, then `css` is a subset of the variable set accumulated by `tseitin_aux`.
-/
theorem subset_acc_var_set_imp_subset_tseitin_aux_acc_var_set
  (cs : String)
  (c : Char)
  (css : Finset String)
  (acc_var_set : Finset String)
  (F : Formula_)
  (h1 : css ⊆ acc_var_set) :
  css ⊆ (tseitin_aux cs c acc_var_set F).acc_var_set :=
  by
  trans acc_var_set
  · exact h1
  · apply acc_var_set_subset_tseitin_aux_acc_var_set


/--
  If the variables that occur in `F` belong to `acc_var_set`, then the variables that occur in the literal returned by `tseitin_aux` belong to the variable set accumulated by `tseitin_aux`.
-/
theorem tseitin_aux_lit_var_set_subset_acc_var_set
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_)
  (h1 : F.var_set ⊆ acc_var_set) :
  (tseitin_aux cs c acc_var_set F).lit.var_set ⊆ (tseitin_aux cs c acc_var_set F).acc_var_set :=
  by
  cases F
  case false_ | true_ | var_ X =>
    unfold tseitin_aux
    simp only
    exact h1
  case
      not_ phi
    | and_ phi psi
    | or_ phi psi
    | imp_ phi psi
    | iff_ phi psi =>
    unfold tseitin_aux
    apply add_def_lit_var_set_subset_acc_var_set


/--
  If the variables that occur in `phi` belong to `acc_var_set`, and the variables that occur in `psi` belong to the variable set accumulated by `tseitin_aux` over `phi`, then the variables that occur in the literals returned by `tseitin_aux` for `phi` and for `psi` belong to the variable set accumulated by `tseitin_aux` over `phi` followed by `psi`.
-/
theorem tseitin_aux_lit_union_lit_subset_acc_var_set
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (phi psi : Formula_)
  (h1 : phi.var_set ⊆ acc_var_set)
  (h2 : psi.var_set ⊆ (tseitin_aux cs c acc_var_set phi).acc_var_set) :
  (tseitin_aux cs c acc_var_set phi).lit.var_set ∪
    (tseitin_aux cs c (tseitin_aux cs c acc_var_set phi).acc_var_set psi).lit.var_set ⊆
    (tseitin_aux cs c (tseitin_aux cs c acc_var_set phi).acc_var_set psi).acc_var_set :=
  by
  apply Finset.union_subset
  · trans (tseitin_aux cs c acc_var_set phi).acc_var_set
    · apply tseitin_aux_lit_var_set_subset_acc_var_set
      exact h1
    · apply acc_var_set_subset_tseitin_aux_acc_var_set
  · apply tseitin_aux_lit_var_set_subset_acc_var_set
    exact h2


/--
  If the variables that occur in `F` belong to `acc_var_set`, then the variables that occur in each definition returned by `tseitin_aux` belong to the variable set accumulated by `tseitin_aux`.
-/
theorem tseitin_aux_def_list_subset_acc_var_set
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ acc_var_set)
  (h2 : D ∈ (tseitin_aux cs c acc_var_set F).def_list) :
  D.var_set ⊆ (tseitin_aux cs c acc_var_set F).acc_var_set :=
  by
  induction F generalizing acc_var_set D
  case false_ | true_ | var_ X =>
    unfold tseitin_aux at h2
    simp only at h2
    simp only [List.not_mem_nil] at h2
  case not_ phi ih =>
    unfold Formula_.var_set at h1

    unfold tseitin_aux at h2
    simp only at h2

    unfold tseitin_aux
    simp only
    set r := tseitin_aux cs c acc_var_set phi
    apply add_def_def_list_subset_acc_var_set
    · apply tseitin_aux_lit_var_set_subset_acc_var_set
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
    simp only at h2

    unfold tseitin_aux
    simp only
    set r1 := tseitin_aux cs c acc_var_set phi
    set r2 := tseitin_aux cs c r1.acc_var_set psi
    apply add_def_def_list_subset_acc_var_set
    · apply tseitin_aux_lit_union_lit_subset_acc_var_set
      · exact h1_left
      · apply subset_acc_var_set_imp_subset_tseitin_aux_acc_var_set
        exact h1_right
    · intro U a1
      simp only [List.mem_append] at a1
      cases a1
      case inl a1 =>
        apply subset_acc_var_set_imp_subset_tseitin_aux_acc_var_set
        apply phi_ih
        · exact h1_left
        · exact a1
      case inr a1 =>
        apply psi_ih
        · apply subset_acc_var_set_imp_subset_tseitin_aux_acc_var_set
          exact h1_right
        · exact a1
    · exact h2


--------------------------------------------------------------------------------


/--
  If `σ` satisfies each definition returned by `tseitin_aux`, then the literal returned by `tseitin_aux` and the formula `F` have the same value under `σ`.
-/
theorem tseitin_aux_sound
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_)
  (h1 : ∀ (D : Formula_), D ∈ (tseitin_aux cs c acc_var_set F).def_list → satisfies σ D) :
  eval σ (tseitin_aux cs c acc_var_set F).lit = eval σ F :=
  by
  induction F generalizing acc_var_set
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
    · apply h1
      apply def_mem_add_def_def_list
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
    · apply h1
      apply def_mem_add_def_def_list


--------------------------------------------------------------------------------


/--
  If `τ` agrees with `σ` on `css` and the variables that occur in `F` belong to `css`, then `F` has the same value under `τ` and under `σ`.
-/
theorem eval_eq_of_agree
  (σ τ : ValuationAsTotalFunction)
  (css : Finset String)
  (F : Formula_)
  (h1 : ∀ (X : String), X ∈ css → τ X = σ X)
  (h2 : F.var_set ⊆ css) :
  eval τ F = eval σ F :=
  by
  apply theorem_2_2
  intro X a1
  rewrite [var_occurs_in_formula_iff_mem_formula_var_set] at a1
  apply h1
  apply h2
  exact a1


/--
  If `V` does not occur in `F`, then `F` has the same value under `σ` and under the valuation obtained from `σ` by assigning `b` to `V`.
-/
theorem eval_updateITE_not_mem
  (σ : ValuationAsTotalFunction)
  (V : String)
  (b : Bool)
  (F : Formula_)
  (h1 : V ∉ F.var_set) :
  eval (Function.updateITE σ V b) F = eval σ F :=
  by
  apply eval_eq_of_agree σ (Function.updateITE σ V b) F.var_set F
  · intro X a1
    unfold Function.updateITE
    split
    case isTrue c1 =>
      rewrite [c1] at a1
      contradiction
    case isFalse c1 =>
      apply Eq.refl
  · apply Finset.Subset.refl


/--
  If `V` does not occur in `F`, then the valuation obtained from `σ` by assigning to `V` the value of `F` under `σ` satisfies `V ↔ F`.
-/
theorem satisfies_updateITE_iff
  (σ : ValuationAsTotalFunction)
  (V : String)
  (F : Formula_)
  (h1 : V ∉ F.var_set) :
  satisfies (Function.updateITE σ V (eval σ F)) (iff_ (var_ V) F) :=
  by
  unfold satisfies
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


def add_def_valuation
  (τ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_) :
  ValuationAsTotalFunction :=
  Function.updateITE τ (fresh cs c acc_var_set) (eval τ F)


/--
  The valuation `add_def_valuation` agrees with `τ` on `acc_var_set`.
-/
theorem add_def_valuation_agree
  (τ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_)
  (V : String)
  (h1 : V ∈ acc_var_set) :
  add_def_valuation τ cs c acc_var_set F V = τ V :=
  by
  unfold add_def_valuation
  unfold Function.updateITE
  split
  case isTrue c1 =>
    rewrite [c1] at h1
    exfalso
    apply fresh_not_mem cs c acc_var_set
    exact h1
  case isFalse c1 =>
    apply Eq.refl


/--
  If the variables that occur in `F` and in each definition in `def_list` belong to `acc_var_set`, and `τ` satisfies each definition in `def_list`, then `add_def_valuation` satisfies each definition returned by `add_def`.
-/
theorem add_def_valuation_satisfies_def_list
  (τ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ acc_var_set)
  (h2 : ∀ (U : Formula_), U ∈ def_list → U.var_set ⊆ acc_var_set)
  (h3 : ∀ (U : Formula_), U ∈ def_list → satisfies τ U)
  (h4 : D ∈ (add_def cs c acc_var_set def_list F).def_list) :
  satisfies (add_def_valuation τ cs c acc_var_set F) D :=
  by
  unfold add_def at h4
  simp only at h4
  simp only [List.mem_cons] at h4

  unfold add_def_valuation
  cases h4
  case inl h4 =>
    rewrite [h4]
    apply satisfies_updateITE_iff
    intro contra
    apply fresh_not_mem cs c acc_var_set
    apply h1
    exact contra
  case inr h4 =>
    unfold satisfies
    rewrite [eval_updateITE_not_mem]
    · apply h3
      exact h4
    · intro contra
      apply fresh_not_mem cs c acc_var_set
      apply h2 D
      · exact h4
      · exact contra


def tseitin_valuation
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String) :
  Formula_ → ValuationAsTotalFunction
  | false_ => σ
  | true_ => σ
  | var_ _ => σ
  | not_ phi =>
      let r := tseitin_aux cs c acc_var_set phi
      let τ := tseitin_valuation σ cs c acc_var_set phi
      add_def_valuation τ cs c r.acc_var_set (not_ r.lit)
  | and_ phi psi =>
      let r1 := tseitin_aux cs c acc_var_set phi
      let r2 := tseitin_aux cs c r1.acc_var_set psi
      let τ1 := tseitin_valuation σ cs c acc_var_set phi
      let τ2 := tseitin_valuation τ1 cs c r1.acc_var_set psi
      add_def_valuation τ2 cs c r2.acc_var_set (and_ r1.lit r2.lit)
  | or_ phi psi =>
      let r1 := tseitin_aux cs c acc_var_set phi
      let r2 := tseitin_aux cs c r1.acc_var_set psi
      let τ1 := tseitin_valuation σ cs c acc_var_set phi
      let τ2 := tseitin_valuation τ1 cs c r1.acc_var_set psi
      add_def_valuation τ2 cs c r2.acc_var_set (or_ r1.lit r2.lit)
  | imp_ phi psi =>
      let r1 := tseitin_aux cs c acc_var_set phi
      let r2 := tseitin_aux cs c r1.acc_var_set psi
      let τ1 := tseitin_valuation σ cs c acc_var_set phi
      let τ2 := tseitin_valuation τ1 cs c r1.acc_var_set psi
      add_def_valuation τ2 cs c r2.acc_var_set (imp_ r1.lit r2.lit)
  | iff_ phi psi =>
      let r1 := tseitin_aux cs c acc_var_set phi
      let r2 := tseitin_aux cs c r1.acc_var_set psi
      let τ1 := tseitin_valuation σ cs c acc_var_set phi
      let τ2 := tseitin_valuation τ1 cs c r1.acc_var_set psi
      add_def_valuation τ2 cs c r2.acc_var_set (iff_ r1.lit r2.lit)


#eval
  let F := (Formula_| ((p /\ q) /\ ~ d))
  let σ : ValuationAsTotalFunction := fun X => X == "p" || X == "q"
  let τ := tseitin_valuation σ "d" '+' F.var_set F
  (["p", "q", "d", "d+", "d++", "d+++"].map (fun X => (X, τ X)), eval τ (tseitin "d" '+' F))


/--
  The valuation `tseitin_valuation` agrees with `σ` on `acc_var_set`.
-/
theorem tseitin_valuation_agree
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_)
  (V : String)
  (h1 : V ∈ acc_var_set) :
  tseitin_valuation σ cs c acc_var_set F V = σ V :=
  by
  induction F generalizing acc_var_set σ
  case false_ | true_ | var_ X =>
    unfold tseitin_valuation
    apply Eq.refl
  case not_ phi ih =>
    unfold tseitin_valuation
    simp only
    rewrite [add_def_valuation_agree]
    · apply ih
      exact h1
    · apply acc_var_set_subset_tseitin_aux_acc_var_set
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
      · apply acc_var_set_subset_tseitin_aux_acc_var_set
        exact h1
    · apply acc_var_set_subset_tseitin_aux_acc_var_set
      apply acc_var_set_subset_tseitin_aux_acc_var_set
      exact h1


/--
  If the variables that occur in `F` belong to `acc_var_set`, then `tseitin_valuation` satisfies each definition returned by `tseitin_aux`.
-/
theorem tseitin_valuation_satisfies_def_list
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ acc_var_set)
  (h2 : D ∈ (tseitin_aux cs c acc_var_set F).def_list) :
  satisfies (tseitin_valuation σ cs c acc_var_set F) D :=
  by
  induction F generalizing acc_var_set σ D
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
    set r := tseitin_aux cs c acc_var_set phi
    set τ := tseitin_valuation σ cs c acc_var_set phi
    apply add_def_valuation_satisfies_def_list τ cs c r.acc_var_set r.def_list (not_ r.lit) D
    · apply tseitin_aux_lit_var_set_subset_acc_var_set
      exact h1
    · intro U a1
      apply tseitin_aux_def_list_subset_acc_var_set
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
    set r1 := tseitin_aux cs c acc_var_set phi
    set r2 := tseitin_aux cs c r1.acc_var_set psi
    set τ1 := tseitin_valuation σ cs c acc_var_set phi
    set τ2 := tseitin_valuation τ1 cs c r1.acc_var_set psi
    apply add_def_valuation_satisfies_def_list τ2 cs c r2.acc_var_set (r1.def_list ++ r2.def_list)
    · apply tseitin_aux_lit_union_lit_subset_acc_var_set
      · exact h1_left
      · apply subset_acc_var_set_imp_subset_tseitin_aux_acc_var_set
        exact h1_right
    · intro U a1
      simp only [List.mem_append] at a1
      cases a1
      case inl a1 =>
        apply subset_acc_var_set_imp_subset_tseitin_aux_acc_var_set
        apply tseitin_aux_def_list_subset_acc_var_set
        · exact h1_left
        · exact a1
      case inr a1 =>
        apply tseitin_aux_def_list_subset_acc_var_set
        · apply subset_acc_var_set_imp_subset_tseitin_aux_acc_var_set
          exact h1_right
        · exact a1
    · intro U a1
      simp only [List.mem_append] at a1
      cases a1
      case inl a1 =>
        unfold satisfies
        rewrite [eval_eq_of_agree τ1 τ2 r1.acc_var_set U]
        · apply phi_ih
          · exact h1_left
          · exact a1
        · intro X a2
          apply tseitin_valuation_agree
          exact a2
        · apply tseitin_aux_def_list_subset_acc_var_set
          · exact h1_left
          · exact a1
      case inr a1 =>
        apply psi_ih
        · apply subset_acc_var_set_imp_subset_tseitin_aux_acc_var_set
          exact h1_right
        · exact a1
    · exact h2


--------------------------------------------------------------------------------


/--
  If `σ` satisfies `F`, then `tseitin_valuation` satisfies the Tseitin transformation of `F`.
-/
theorem satisfies_imp_satisfies_tseitin
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (F : Formula_)
  (h1 : satisfies σ F) :
  satisfies (tseitin_valuation σ cs c F.var_set F) (tseitin cs c F) :=
  by
  unfold satisfies
  unfold tseitin
  simp only [eval_list_conj_eq_true_iff_forall_eval_eq_true]
  intro D a1
  simp only [List.mem_cons] at a1
  cases a1
  case inl a1 =>
    rewrite [a1]
    rewrite [tseitin_aux_sound]
    · rewrite [eval_eq_of_agree σ (tseitin_valuation σ cs c F.var_set F) F.var_set F]
      · exact h1
      · intro X a2
        apply tseitin_valuation_agree
        exact a2
      · apply Finset.Subset.refl
    · intro U a2
      apply tseitin_valuation_satisfies_def_list
      · apply Finset.Subset.refl
      · exact a2
  case inr a1 =>
    apply tseitin_valuation_satisfies_def_list
    · apply Finset.Subset.refl
    · exact a1


/--
  If `σ` satisfies the Tseitin transformation of `F`, then `σ` satisfies `F`.
-/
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


/--
  Every formula is equisatisfiable with its Tseitin transformation.
-/
theorem tseitin_equisatisfiable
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


--------------------------------------------------------------------------------


def negate_atom :
  Formula_ → Formula_
  | false_ => true_
  | true_ => false_
  | var_ X => not_ (var_ X)
  | phi => not_ phi


def def_to_clause_list :
  Formula_ → List (List Formula_)
  | iff_ V (not_ phi) =>
      [ [negate_atom V, negate_atom phi],
        [V, phi] ]
  | iff_ V (and_ phi psi) =>
      [ [negate_atom V, phi],
        [negate_atom V, psi],
        [V, negate_atom phi, negate_atom psi] ]
  | iff_ V (or_ phi psi) =>
      [ [negate_atom V, phi, psi],
        [V, negate_atom phi],
        [V, negate_atom psi] ]
  | iff_ V (imp_ phi psi) =>
      [ [negate_atom V, negate_atom phi, psi],
        [V, phi],
        [V, negate_atom psi] ]
  | iff_ V (iff_ phi psi) =>
      [ [negate_atom V, negate_atom phi, psi],
        [negate_atom V, phi, negate_atom psi],
        [V, phi, psi],
        [V, negate_atom phi, negate_atom psi] ]
  | F => [[F]]


def tseitin_cnf
  (cs : String)
  (c : Char)
  (F : Formula_) :
  Formula_ :=
  let r := tseitin_aux cs c F.var_set F
  list_of_lists_to_conjunction_of_disjunctions ([r.lit] :: r.def_list.flatMap def_to_clause_list)


#eval (tseitin_cnf "d" '+' (Formula_| (p -> ~ q))).toString


/--
  The value of `negate_atom F` under `σ` is the negation of the value of `F` under `σ`.
-/
theorem eval_negate_atom
  (σ : ValuationAsTotalFunction)
  (F : Formula_) :
  eval σ (negate_atom F) = b_not (eval σ F) :=
  by
  cases F
  all_goals
    apply Eq.refl


/--
  The valuation `σ` satisfies the disjunction of each clause in `def_to_clause_list F` if and only if `σ` satisfies `F`.
-/
theorem forall_eval_def_to_clause_list_eq_true_iff_eval_eq_true
  (σ : ValuationAsTotalFunction)
  (F : Formula_) :
  (∀ (C : List Formula_), C ∈ def_to_clause_list F → eval σ (list_disj C) = true) ↔ eval σ F = true :=
  by
  cases F
  case
      false_
    | true_
    | var_ X
    | not_ phi
    | and_ phi psi
    | or_ phi psi
    | imp_ phi psi =>
    simp only [def_to_clause_list]
    simp only [List.forall_mem_singleton]
    simp only [list_disj]
  case iff_ V F =>
    cases F
    case false_ | true_ | var_ X =>
      simp only [def_to_clause_list]
      simp only [List.forall_mem_singleton]
      simp only [list_disj]
    case not_ phi =>
      simp only [def_to_clause_list]
      simp only [List.forall_mem_cons]
      simp only [List.not_mem_nil]
      simp only [false_implies]
      simp only [implies_true]
      simp only [list_disj]
      simp only [eval]
      simp only [eval_negate_atom]
      cases eval σ V
      all_goals
        cases eval σ phi
        all_goals
          decide
    case
        and_ phi psi
      | or_ phi psi
      | imp_ phi psi
      | iff_ phi psi =>
      simp only [def_to_clause_list]
      simp only [List.forall_mem_cons]
      simp only [List.not_mem_nil]
      simp only [false_implies]
      simp only [implies_true]
      simp only [list_disj]
      simp only [eval]
      simp only [eval_negate_atom]
      cases eval σ V
      all_goals
        cases eval σ phi
        all_goals
          cases eval σ psi
          all_goals
            decide


/--
  The valuation `σ` satisfies `tseitin_cnf cs c F` if and only if `σ` satisfies `tseitin cs c F`.
-/
theorem satisfies_tseitin_cnf_iff_satisfies_tseitin
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (F : Formula_) :
  satisfies σ (tseitin_cnf cs c F) ↔ satisfies σ (tseitin cs c F) :=
  by
  unfold satisfies
  unfold tseitin_cnf
  unfold tseitin
  unfold list_of_lists_to_conjunction_of_disjunctions
  simp only [eval_list_conj_eq_true_iff_forall_eval_eq_true]
  simp only [List.forall_mem_map]
  simp only [List.forall_mem_cons]
  simp only [List.forall_mem_flatMap]
  simp only [list_disj]
  simp only [forall_eval_def_to_clause_list_eq_true_iff_eval_eq_true]


/--
  Every formula `F` is equisatisfiable with `tseitin_cnf cs c F`.
-/
theorem tseitin_cnf_equisatisfiable
  (cs : String)
  (c : Char)
  (F : Formula_) :
  are_equisatisfiable F (tseitin_cnf cs c F) :=
  by
  unfold are_equisatisfiable
  unfold is_satisfiable
  simp only [satisfies_tseitin_cnf_iff_satisfies_tseitin]
  apply tseitin_equisatisfiable


--------------------------------------------------------------------------------


def Formula_.is_atom :
  Formula_ → Prop
  | false_ => True
  | true_ => True
  | var_ _ => True
  | _ => False


def Formula_.is_tseitin_def :
  Formula_ → Prop
  | iff_ (var_ _) (not_ phi) => phi.is_atom
  | iff_ (var_ _) (and_ phi psi) => phi.is_atom ∧ psi.is_atom
  | iff_ (var_ _) (or_ phi psi) => phi.is_atom ∧ psi.is_atom
  | iff_ (var_ _) (imp_ phi psi) => phi.is_atom ∧ psi.is_atom
  | iff_ (var_ _) (iff_ phi psi) => phi.is_atom ∧ psi.is_atom
  | _ => False


/--
  If `F` is an atom, then `F` is a constant or a literal.
-/
theorem is_atom_imp_is_constant_ind_or_is_literal_ind
  (F : Formula_)
  (h1 : F.is_atom) :
  is_constant_ind F ∨ is_literal_ind F :=
  by
  cases F
  case false_ =>
    left
    apply is_constant_ind.rule_1
  case true_ =>
    left
    apply is_constant_ind.rule_2
  case var_ X =>
    right
    apply is_literal_ind.rule_1
  case
      not_ phi
    | and_ phi psi
    | or_ phi psi
    | imp_ phi psi
    | iff_ phi psi =>
    unfold is_atom at h1
    contradiction


/--
  If `F` is an atom, then `negate_atom F` is a constant or a literal.
-/
theorem is_atom_imp_negate_atom_is_constant_ind_or_is_literal_ind
  (F : Formula_)
  (h1 : F.is_atom) :
  is_constant_ind (negate_atom F) ∨ is_literal_ind (negate_atom F) :=
  by
  cases F
  case false_ =>
    left
    apply is_constant_ind.rule_2
  case true_ =>
    left
    apply is_constant_ind.rule_1
  case var_ X =>
    right
    apply is_literal_ind.rule_2
  case
      not_ phi
    | and_ phi psi
    | or_ phi psi
    | imp_ phi psi
    | iff_ phi psi =>
    unfold is_atom at h1
    contradiction


/--
  If `F` is a definition of the form introduced by `tseitin_aux`, then each formula in each clause in `def_to_clause_list F` is a constant or a literal.
-/
theorem def_to_clause_list_is_constant_ind_or_is_literal_ind
  (F : Formula_)
  (h1 : F.is_tseitin_def) :
  ∀ (C : List Formula_), C ∈ def_to_clause_list F →
    ∀ (L : Formula_), L ∈ C → (is_constant_ind L ∨ is_literal_ind L) :=
  by
  cases F
  case
      false_
    | true_
    | var_ X
    | not_ phi
    | and_ phi psi
    | or_ phi psi
    | imp_ phi psi =>
    unfold is_tseitin_def at h1
    contradiction
  case iff_ V F =>
    cases V
    case
        false_
      | true_
      | not_ phi
      | and_ phi psi
      | or_ phi psi
      | imp_ phi psi
      | iff_ phi psi =>
      simp only [is_tseitin_def] at h1
    case var_ V =>
      cases F
      case false_ | true_ | var_ X =>
        unfold is_tseitin_def at h1
        contradiction
      case not_ phi =>
        unfold is_tseitin_def at h1

        simp only [def_to_clause_list]
        simp only [List.forall_mem_cons]
        simp only [List.not_mem_nil]
        simp only [false_implies]
        simp only [implies_true]
        simp only [is_atom_imp_is_constant_ind_or_is_literal_ind (var_ V) True.intro]
        simp only [is_atom_imp_negate_atom_is_constant_ind_or_is_literal_ind (var_ V) True.intro]
        simp only [is_atom_imp_is_constant_ind_or_is_literal_ind phi h1]
        simp only [is_atom_imp_negate_atom_is_constant_ind_or_is_literal_ind phi h1]
        simp only [and_self]
      case
          and_ phi psi
        | or_ phi psi
        | imp_ phi psi
        | iff_ phi psi =>
        unfold is_tseitin_def at h1
        obtain ⟨h1_left, h1_right⟩ := h1

        simp only [def_to_clause_list]
        simp only [List.forall_mem_cons]
        simp only [List.not_mem_nil]
        simp only [false_implies]
        simp only [implies_true]
        simp only [is_atom_imp_is_constant_ind_or_is_literal_ind (var_ V) True.intro]
        simp only [is_atom_imp_negate_atom_is_constant_ind_or_is_literal_ind (var_ V) True.intro]
        simp only [is_atom_imp_is_constant_ind_or_is_literal_ind phi h1_left]
        simp only [is_atom_imp_is_constant_ind_or_is_literal_ind psi h1_right]
        simp only [is_atom_imp_negate_atom_is_constant_ind_or_is_literal_ind phi h1_left]
        simp only [is_atom_imp_negate_atom_is_constant_ind_or_is_literal_ind psi h1_right]
        simp only [and_self]


/--
  The literal returned by `tseitin_aux` is an atom.
-/
theorem tseitin_aux_lit_is_atom
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_) :
  (tseitin_aux cs c acc_var_set F).lit.is_atom :=
  by
  cases F
  all_goals
    exact True.intro


/--
  If the definition introduced by `add_def` and each definition in `def_list` are of the form introduced by `tseitin_aux`, then each definition returned by `add_def` is of the form introduced by `tseitin_aux`.
-/
theorem add_def_def_list_is_tseitin_def
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (def_list : List Formula_)
  (F : Formula_)
  (h1 : (iff_ (var_ (fresh cs c acc_var_set)) F).is_tseitin_def)
  (h2 : ∀ (D : Formula_), D ∈ def_list → D.is_tseitin_def) :
  ∀ (D : Formula_), D ∈ (add_def cs c acc_var_set def_list F).def_list → D.is_tseitin_def :=
  by
  intro D a1
  unfold add_def at a1
  simp only at a1
  simp only [List.mem_cons] at a1
  cases a1
  case inl a1 =>
    rewrite [a1]
    exact h1
  case inr a1 =>
    apply h2
    exact a1


/--
  Each definition returned by `tseitin_aux` is of the form introduced by `tseitin_aux`.
-/
theorem tseitin_aux_def_list_is_tseitin_def
  (cs : String)
  (c : Char)
  (acc_var_set : Finset String)
  (F : Formula_) :
  ∀ (D : Formula_), D ∈ (tseitin_aux cs c acc_var_set F).def_list → D.is_tseitin_def :=
  by
  induction F generalizing acc_var_set
  case false_ | true_ | var_ X =>
    intro D a1
    unfold tseitin_aux at a1
    simp only at a1
    simp only [List.not_mem_nil] at a1
  case not_ phi ih =>
    unfold tseitin_aux
    simp only
    set r := tseitin_aux cs c acc_var_set phi
    apply add_def_def_list_is_tseitin_def
    · unfold is_tseitin_def
      apply tseitin_aux_lit_is_atom
    · apply ih
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold tseitin_aux
    simp only
    set r1 := tseitin_aux cs c acc_var_set phi
    set r2 := tseitin_aux cs c r1.acc_var_set psi
    apply add_def_def_list_is_tseitin_def
    · unfold is_tseitin_def
      constructor
      · apply tseitin_aux_lit_is_atom
      · apply tseitin_aux_lit_is_atom
    · intro U a1
      simp only [List.mem_append] at a1
      cases a1
      case inl a1 =>
        apply phi_ih acc_var_set U
        exact a1
      case inr a1 =>
        apply psi_ih r1.acc_var_set U
        exact a1


/--
  For every formula `F`, `tseitin_cnf cs c F` is in conjunctive normal form.
-/
theorem tseitin_cnf_is_cnf_rec_v1
  (cs : String)
  (c : Char)
  (F : Formula_) :
  (tseitin_cnf cs c F).is_cnf_rec_v1 :=
  by
  unfold tseitin_cnf
  unfold list_of_lists_to_conjunction_of_disjunctions
  simp only
  apply is_cnf_ind_v1_imp_is_cnf_rec_v1
  apply list_conj_of_is_disj_ind_v1_is_cnf_ind_v1
  simp only [List.forall_mem_map]
  intro C a1
  apply list_disj_of_list_of_is_constant_ind_or_is_literal_ind_is_disj_ind_v1
  simp only [List.mem_cons] at a1
  cases a1
  case inl a1 =>
    rewrite [a1]
    simp only [List.forall_mem_singleton]
    apply is_atom_imp_is_constant_ind_or_is_literal_ind
    apply tseitin_aux_lit_is_atom
  case inr a1 =>
    simp only [List.mem_flatMap] at a1
    obtain ⟨D, a1_left, a1_right⟩ := a1
    apply def_to_clause_list_is_constant_ind_or_is_literal_ind D
    · apply tseitin_aux_def_list_is_tseitin_def cs c F.var_set F D
      exact a1_left
    · exact a1_right
