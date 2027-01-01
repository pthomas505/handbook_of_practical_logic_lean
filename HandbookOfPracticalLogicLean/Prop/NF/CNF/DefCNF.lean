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

/--
  The result of running `tseitin_aux` on a formula.
  `var_set` : every variable name that is taken so far.
  `def_list` : the definitions `V ↔ ...` that were introduced.
  `lit`  : the formula that now stands for the input formula.
-/
structure TseitinResult where
  var_set : Finset String
  def_list : List Formula_
  lit : Formula_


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
      let V := fresh cs c r.var_set
      { var_set := insert V r.var_set
        def_list := iff_ (var_ V) (not_ r.lit) :: r.def_list
        lit := var_ V }
  | and_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      let V := fresh cs c r2.var_set
      { var_set := insert V r2.var_set
        def_list := iff_ (var_ V) (and_ r1.lit r2.lit) :: (r1.def_list ++ r2.def_list)
        lit := var_ V }
  | or_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      let V := fresh cs c r2.var_set
      { var_set := insert V r2.var_set
        def_list := iff_ (var_ V) (or_ r1.lit r2.lit) :: (r1.def_list ++ r2.def_list)
        lit := var_ V }
  | imp_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      let V := fresh cs c r2.var_set
      { var_set := insert V r2.var_set
        def_list := iff_ (var_ V) (imp_ r1.lit r2.lit) :: (r1.def_list ++ r2.def_list)
        lit := var_ V }
  | iff_ phi psi =>
      let r1 := tseitin_aux cs c var_set phi
      let r2 := tseitin_aux cs c r1.var_set psi
      let V := fresh cs c r2.var_set
      { var_set := insert V r2.var_set
        def_list := iff_ (var_ V) (iff_ r1.lit r2.lit) :: (r1.def_list ++ r2.def_list)
        lit := var_ V }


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


theorem var_set_subset_tseitin_aux_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_) :
  var_set ⊆ (tseitin_aux cs c var_set F).var_set :=
  by
  induction F generalizing var_set
  case false_ | true_ | var_ X =>
    unfold tseitin_aux
    simp only
    apply Set.Subset.refl
  case not_ phi ih =>
    unfold tseitin_aux
    simp only
    trans (tseitin_aux cs c var_set phi).var_set
    · apply ih
    · apply Finset.subset_insert
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold tseitin_aux
    simp only
    trans (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set
    · trans (tseitin_aux cs c var_set phi).var_set
      · apply phi_ih
      · apply psi_ih
    · apply Finset.subset_insert


theorem tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (h1 : F.var_set ⊆ var_set) :
  (tseitin_aux cs c var_set F).lit.var_set ⊆ (tseitin_aux cs c var_set F).var_set :=
  by
  cases F
  case false_ | true_ =>
    unfold tseitin_aux
    simp only
    unfold Formula_.var_set
    apply Finset.empty_subset
  case var_ X =>
    unfold tseitin_aux
    simp only
    exact h1
  case not_ phi =>
    unfold tseitin_aux
    simp only
    unfold Formula_.var_set
    simp only [Finset.singleton_subset_iff]
    apply Finset.mem_insert_self
  case
      and_ phi psi
    | or_ phi psi
    | imp_ phi psi
    | iff_ phi psi =>
    unfold tseitin_aux
    simp only
    unfold Formula_.var_set
    simp only [Finset.singleton_subset_iff]
    apply Finset.mem_insert_self


theorem tseitin_aux_def_var_set_subset_var_set
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (D : Formula_)
  (h1 : F.var_set ⊆ var_set)
  (h2 : D ∈ (tseitin_aux cs c var_set F).def_list) :
  D.var_set ⊆ (tseitin_aux cs c var_set F).var_set :=
  by
  induction F generalizing var_set
  case false_ | true_ | var_ X =>
    unfold tseitin_aux at h2
    simp only at h2
    simp only [List.not_mem_nil] at h2
  case not_ phi ih =>
    unfold Formula_.var_set at h1

    unfold tseitin_aux at h2
    simp only at h2
    simp only [List.mem_cons] at h2

    unfold tseitin_aux
    simp only
    cases h2
    case inl h2 =>
      rewrite [h2]
      simp only [Formula_.var_set]
      simp only [Finset.singleton_union]
      apply Finset.insert_subset_insert
      apply tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
      exact h1
    case inr h2 =>
      trans (tseitin_aux cs c var_set phi).var_set
      · apply ih
        · exact h1
        · exact h2
      · apply Finset.subset_insert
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
    simp only [List.mem_cons, List.mem_append] at h2

    unfold tseitin_aux
    simp only
    cases h2
    case inl h2 =>
      rewrite [h2]
      simp only [Formula_.var_set]
      simp only [Finset.singleton_union]
      apply Finset.insert_subset_insert
      simp only [Finset.union_subset_iff]
      constructor
      · trans (tseitin_aux cs c var_set phi).var_set
        · apply tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
          exact h1_left
        · apply var_set_subset_tseitin_aux_var_set
      · apply tseitin_aux_lit_var_set_subset_tseitin_aux_var_set
        trans var_set
        · exact h1_right
        · apply var_set_subset_tseitin_aux_var_set
    case inr h2 =>
      cases h2
      case inl h2 =>
        trans (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set
        · trans (tseitin_aux cs c var_set phi).var_set
          · apply phi_ih
            · exact h1_left
            · exact h2
          · apply var_set_subset_tseitin_aux_var_set
        · apply Finset.subset_insert
      case inr h2 =>
        trans (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set
        · apply psi_ih
          · trans var_set
            · exact h1_right
            · apply var_set_subset_tseitin_aux_var_set
          · exact h2
        · apply Finset.subset_insert


theorem tseitin_aux_sound
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (h1 : ∀ (D : Formula_), D ∈ (tseitin_aux cs c var_set F).def_list → eval σ D = true) :
  eval σ (tseitin_aux cs c var_set F).lit =
    eval σ F :=
  by
  induction F generalizing var_set
  case false_ | true_ | var_ X =>
    unfold tseitin_aux
    simp only
  case not_ phi ih =>
    unfold tseitin_aux at h1
    simp only at h1
    simp only [List.mem_cons] at h1
    simp only [forall_eq_or_imp] at h1
    obtain ⟨h1_left, h1_right⟩ := h1
    simp only [eval] at h1_left
    simp only [b_iff_eq_true] at h1_left

    unfold tseitin_aux
    simp only
    specialize ih var_set h1_right
    unfold eval
    rewrite [← ih]
    exact h1_left
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold tseitin_aux at h1
    simp only at h1
    simp only [List.mem_cons, List.mem_append] at h1
    simp only [forall_eq_or_imp] at h1
    obtain ⟨h1_left, h1_right⟩ := h1
    simp only [eval] at h1_left
    simp only [b_iff_eq_true] at h1_left

    unfold tseitin_aux
    simp only
    unfold eval
    rewrite [← phi_ih var_set]
    · rewrite [← psi_ih ((tseitin_aux cs c var_set phi).var_set)]
      · exact h1_left
      · intro D a1
        apply h1_right
        right
        exact a1
    · intro D a1
      apply h1_right
      left
      exact a1


theorem extend_valuation
  (σ : ValuationAsTotalFunction)
  (css : Finset String)
  (V : String)
  (F : Formula_)
  (FS : List Formula_)
  (h1 : V ∉ css)
  (h2 : F.var_set ⊆ css)
  (h3 : ∀ (U : Formula_), U ∈ FS → U.var_set ⊆ css)
  (h4 : ∀ (U : Formula_), U ∈ FS → eval σ U = true) :
  ∃ (τ : ValuationAsTotalFunction),
    (∀ (X : String), X ∈ css → τ X = σ X) ∧
    (∀ (U : Formula_), U ∈ (iff_ (var_ V) F) :: FS → eval τ U = true) :=
  by
  apply Exists.intro (Function.updateITE σ V (eval σ F))
  simp only [List.mem_cons]
  constructor
  · intro X a1
    unfold Function.updateITE
    split
    case isTrue c1 =>
      rewrite [c1] at a1
      contradiction
    case isFalse c1 =>
      apply Eq.refl
  · intro U a1
    cases a1
    case inl a1 =>
      rewrite [a1]
      simp only [eval]
      simp only [b_iff_eq_true]
      simp only [Function.updateITE]
      split
      case isTrue c1 =>
        apply theorem_2_2
        intro X a2
        unfold Function.updateITE
        split
        case isTrue c2 =>
          rewrite [c2] at a2
          simp only [var_occurs_in_formula_iff_mem_formula_var_set] at a2
          exfalso
          apply h1
          apply Finset.mem_of_subset h2 a2
        case isFalse c2 =>
          apply Eq.refl
      case isFalse c1 =>
        contradiction
    case inr a1 =>
      rewrite [← h4 U a1]
      apply theorem_2_2
      intro X a2
      unfold Function.updateITE
      split
      case isTrue c1 =>
        rewrite [c1] at a2
        simp only [var_occurs_in_formula_iff_mem_formula_var_set] at a2
        exfalso
        apply h1
        specialize h3 U a1
        apply Finset.mem_of_subset h3 a2
      case isFalse c1 =>
        apply Eq.refl


theorem extend_valuation_of_agree
  (σ τ : ValuationAsTotalFunction)
  (css css' : Finset String)
  (V : String)
  (F : Formula_)
  (FS : List Formula_)
  (h1 : css ⊆ css')
  (h2 : ∀ (X : String), X ∈ css → τ X = σ X)
  (h3 : V ∉ css')
  (h4 : F.var_set ⊆ css')
  (h5 : ∀ (U : Formula_), U ∈ FS → U.var_set ⊆ css')
  (h6 : ∀ (U : Formula_), U ∈ FS → eval τ U = true) :
  ∃ (τ' : ValuationAsTotalFunction),
    (∀ (X : String), X ∈ css → τ' X = σ X) ∧
    (∀ (U : Formula_), U ∈ (iff_ (var_ V) F) :: FS → eval τ' U = true) :=
  by
  obtain ⟨τ', a1, a2⟩ := extend_valuation τ css' V F FS h3 h4 h5 h6
  apply Exists.intro τ'
  constructor
  · intro X b1
    rewrite [a1 X (h1 b1)]
    exact h2 X b1
  · exact a2


theorem tseitin_aux_complete
  (σ : ValuationAsTotalFunction)
  (cs : String)
  (c : Char)
  (var_set : Finset String)
  (F : Formula_)
  (h1 : F.var_set ⊆ var_set) :
  ∃ (τ : ValuationAsTotalFunction),
    (∀ (X : String), X ∈ var_set → τ X = σ X) ∧
    (∀ (D : Formula_), D ∈ (tseitin_aux cs c var_set F).def_list → eval τ D = true) :=
  by
  induction F generalizing var_set σ
  case false_ | true_ | var_ X =>
    apply Exists.intro σ
    unfold tseitin_aux
    simp only
    constructor
    · intro X a1
      exact True.intro
    · intro D a1
      simp only [List.not_mem_nil] at a1
  case not_ phi ih =>
    unfold Formula_.var_set at h1
    specialize ih σ var_set h1
    obtain ⟨τ1, ih_left, ih_right⟩ := ih

    unfold tseitin_aux
    simp only
    apply extend_valuation_of_agree σ τ1 var_set (tseitin_aux cs c var_set phi).var_set
    · apply var_set_subset_tseitin_aux_var_set
    · exact ih_left
    · apply fresh_not_mem
    · exact tseitin_aux_lit_var_set_subset_tseitin_aux_var_set cs c var_set phi h1
    · intro D a1
      apply tseitin_aux_def_var_set_subset_var_set
      · exact h1
      · exact a1
    · exact ih_right
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold Formula_.var_set at h1
    simp only [Finset.union_subset_iff] at h1
    obtain ⟨h1_left, h1_right⟩ := h1

    specialize phi_ih σ var_set h1_left
    obtain ⟨τ1, phi_ih_left, phi_ih_right⟩ := phi_ih

    have s1 : var_set ⊆ (tseitin_aux cs c var_set phi).var_set :=
      var_set_subset_tseitin_aux_var_set cs c var_set phi

    have s2 : psi.var_set ⊆ (tseitin_aux cs c var_set phi).var_set :=
      Finset.Subset.trans h1_right s1

    specialize psi_ih τ1 (tseitin_aux cs c var_set phi).var_set s2
    obtain ⟨τ2, psi_ih_left, psi_ih_right⟩ := psi_ih

    have s3 : (tseitin_aux cs c var_set phi).var_set ⊆
      (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set :=
      var_set_subset_tseitin_aux_var_set cs c (tseitin_aux cs c var_set phi).var_set psi

    unfold tseitin_aux
    simp only
    apply extend_valuation_of_agree σ τ2 var_set
      (tseitin_aux cs c (tseitin_aux cs c var_set phi).var_set psi).var_set
    · exact Finset.Subset.trans s1 s3
    · intro X a1
      rewrite [psi_ih_left X (s1 a1)]
      exact phi_ih_left X a1
    · apply fresh_not_mem
    · simp only [Formula_.var_set]
      simp only [Finset.union_subset_iff]
      constructor
      · trans (tseitin_aux cs c var_set phi).var_set
        · exact tseitin_aux_lit_var_set_subset_tseitin_aux_var_set cs c var_set phi h1_left
        · exact s3
      · exact tseitin_aux_lit_var_set_subset_tseitin_aux_var_set cs c _ psi s2
    · intro U a1
      simp only [List.mem_append] at a1
      cases a1
      case inl a1 =>
        trans (tseitin_aux cs c var_set phi).var_set
        · exact tseitin_aux_def_var_set_subset_var_set cs c var_set phi U h1_left a1
        · exact s3
      case inr a1 =>
        exact tseitin_aux_def_var_set_subset_var_set cs c _ psi U s2 a1
    · intro U a1
      simp only [List.mem_append] at a1
      cases a1
      case inl a1 =>
        rewrite [← phi_ih_right U a1]
        apply theorem_2_2
        intro X a2
        rewrite [var_occurs_in_formula_iff_mem_formula_var_set] at a2
        apply psi_ih_left
        exact tseitin_aux_def_var_set_subset_var_set cs c var_set phi U h1_left a1 a2
      case inr a1 =>
        exact psi_ih_right U a1


theorem tseitin_are_equisatisfiable
  (cs : String)
  (c : Char)
  (F : Formula_) :
  are_equisatisfiable F (tseitin cs c F) :=
  by
  unfold are_equisatisfiable
  unfold is_satisfiable
  unfold satisfies
  unfold tseitin
  simp only [eval_list_conj_eq_true_iff_forall_eval_eq_true]
  simp only [List.mem_cons]
  simp only [forall_eq_or_imp]
  constructor
  · intro a1
    obtain ⟨σ, a1⟩ := a1
    obtain ⟨τ, a2, a3⟩ := tseitin_aux_complete σ cs c F.var_set F (Finset.Subset.refl F.var_set)
    apply Exists.intro τ
    constructor
    · rewrite [tseitin_aux_sound τ cs c F.var_set F a3]
      rewrite [← a1]
      apply theorem_2_2
      intro X a4
      rewrite [var_occurs_in_formula_iff_mem_formula_var_set] at a4
      exact a2 X a4
    · exact a3
  · intro a1
    obtain ⟨σ, ⟨a1_left, a1_right⟩⟩ := a1
    apply Exists.intro σ
    rewrite [← tseitin_aux_sound σ cs c F.var_set F a1_right]
    exact a1_left
