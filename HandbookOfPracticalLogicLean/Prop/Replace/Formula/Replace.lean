import HandbookOfPracticalLogicLean.Prop.Semantics

import Mathlib.Tactic


set_option linter.style.docString false
set_option linter.style.emptyLine false
set_option linter.style.longLine false


open Formula_


/--
  `is_repl_of_formula_in_formula_rec U V P_u P_v` := True if and only if `P_v` is the result of replacing one or more specified occurrences (but not necessarily all occurrences) of `U` in `P_u` by occurrences of `V`.
-/
@[nolint defsWithUnderscore]
def is_repl_of_formula_in_formula_rec
  (U V : Formula_) :
  Formula_ → Formula_ → Prop
  | not_ P_u, not_ P_v =>
    not_ P_u = not_ P_v ∨ (not_ P_u = U ∧ not_ P_v = V) ∨
    is_repl_of_formula_in_formula_rec U V P_u P_v

  | and_ P_u Q_u, and_ P_v Q_v =>
    and_ P_u Q_u = and_ P_v Q_v ∨ (and_ P_u Q_u = U ∧ and_ P_v Q_v = V) ∨
    is_repl_of_formula_in_formula_rec U V P_u P_v ∧ is_repl_of_formula_in_formula_rec U V Q_u Q_v

  | or_ P_u Q_u, or_ P_v Q_v =>
    or_ P_u Q_u = or_ P_v Q_v ∨ (or_ P_u Q_u = U ∧ or_ P_v Q_v = V) ∨
    is_repl_of_formula_in_formula_rec U V P_u P_v ∧ is_repl_of_formula_in_formula_rec U V Q_u Q_v

  | imp_ P_u Q_u, imp_ P_v Q_v =>
    imp_ P_u Q_u = imp_ P_v Q_v ∨ (imp_ P_u Q_u = U ∧ imp_ P_v Q_v = V) ∨
    is_repl_of_formula_in_formula_rec U V P_u P_v ∧ is_repl_of_formula_in_formula_rec U V Q_u Q_v

  | iff_ P_u Q_u, iff_ P_v Q_v =>
    iff_ P_u Q_u = iff_ P_v Q_v ∨ (iff_ P_u Q_u = U ∧ iff_ P_v Q_v = V) ∨
    is_repl_of_formula_in_formula_rec U V P_u P_v ∧ is_repl_of_formula_in_formula_rec U V Q_u Q_v

  | P_u, P_v => P_u = P_v ∨ (P_u = U ∧ P_v = V)

@[nolint defsWithUnderscore]
instance (U V F F' : Formula_) : Decidable (is_repl_of_formula_in_formula_rec U V F F') :=
  by
  induction F generalizing F'
  all_goals
    cases F'
    all_goals
      unfold is_repl_of_formula_in_formula_rec
      infer_instance


/--
  `is_repl_of_formula_in_formula_ind U V P_u P_v` := True if and only if `P_v` is the result of replacing one or more specified occurrences (but not necessarily all occurrences) of `U` in `P_u` by occurrences of `V`.
-/
inductive is_repl_of_formula_in_formula_ind
  (U V : Formula_) :
  Formula_ → Formula_ → Prop

    -- not replacing an occurrence
  | same_
    (P_u P_v : Formula_) :
    P_u = P_v →
    is_repl_of_formula_in_formula_ind U V P_u P_v

    -- replacing an occurrence
  | diff_
    (P_u P_v : Formula_) :
    P_u = U →
    P_v = V →
    is_repl_of_formula_in_formula_ind U V P_u P_v

  | not_
    (P_u P_v : Formula_) :
    is_repl_of_formula_in_formula_ind U V P_u P_v →
    is_repl_of_formula_in_formula_ind U V P_u.not_ P_v.not_

  | and_
    (P_u Q_u : Formula_)
    (P_v Q_v : Formula_) :
    is_repl_of_formula_in_formula_ind U V P_u P_v →
    is_repl_of_formula_in_formula_ind U V Q_u Q_v →
    is_repl_of_formula_in_formula_ind U V (P_u.and_ Q_u) (P_v.and_ Q_v)

  | or_
    (P_u Q_u : Formula_)
    (P_v Q_v : Formula_) :
    is_repl_of_formula_in_formula_ind U V P_u P_v →
    is_repl_of_formula_in_formula_ind U V Q_u Q_v →
    is_repl_of_formula_in_formula_ind U V (P_u.or_ Q_u) (P_v.or_ Q_v)

  | imp_
    (P_u Q_u : Formula_)
    (P_v Q_v : Formula_) :
    is_repl_of_formula_in_formula_ind U V P_u P_v →
    is_repl_of_formula_in_formula_ind U V Q_u Q_v →
    is_repl_of_formula_in_formula_ind U V (P_u.imp_ Q_u) (P_v.imp_ Q_v)

  | iff_
    (P_u Q_u : Formula_)
    (P_v Q_v : Formula_) :
    is_repl_of_formula_in_formula_ind U V P_u P_v →
    is_repl_of_formula_in_formula_ind U V Q_u Q_v →
    is_repl_of_formula_in_formula_ind U V (P_u.iff_ Q_u) (P_v.iff_ Q_v)


theorem is_repl_of_formula_in_formula_rec_imp_is_repl_of_formula_in_formula_ind
  (U V : Formula_)
  (F F' : Formula_)
  (h1 : is_repl_of_formula_in_formula_rec U V F F') :
  is_repl_of_formula_in_formula_ind U V F F' :=
  by
  induction F generalizing F'
  all_goals
    cases F'
  case
      true_.true_
    | false_.false_ =>
    apply is_repl_of_formula_in_formula_ind.same_
    apply Eq.refl
  case var_.var_ X X' =>
    unfold is_repl_of_formula_in_formula_rec at h1

    cases h1
    case inl h1 =>
      apply is_repl_of_formula_in_formula_ind.same_
      exact h1
    case inr h1 =>
      obtain ⟨h1_left, h1_right⟩ := h1

      apply is_repl_of_formula_in_formula_ind.diff_
      · exact h1_left
      · exact h1_right
  case not_.not_ phi ih phi' =>
    unfold is_repl_of_formula_in_formula_rec at h1

    cases h1
    case inl h1 =>
      apply is_repl_of_formula_in_formula_ind.same_
      exact h1
    case inr h1 =>
      cases h1
      case inl h1 =>
        obtain ⟨h1_left, h1_right⟩ := h1

        apply is_repl_of_formula_in_formula_ind.diff_
        · exact h1_left
        · exact h1_right
      case inr h1 =>
        apply is_repl_of_formula_in_formula_ind.not_
        apply ih
        exact h1
  case
      and_.and_ phi psi phi_ih psi_ih phi' psi'
    | or_.or_ phi psi phi_ih psi_ih phi' psi'
    | imp_.imp_ phi psi phi_ih psi_ih phi' psi'
    | iff_.iff_ phi psi phi_ih psi_ih phi' psi' =>
    unfold is_repl_of_formula_in_formula_rec at h1

    cases h1
    case inl h1 =>
      apply is_repl_of_formula_in_formula_ind.same_
      exact h1
    case inr h1 =>
      cases h1
      case inl h1 =>
        obtain ⟨h1_left, h1_right⟩ := h1

        apply is_repl_of_formula_in_formula_ind.diff_
        · exact h1_left
        · exact h1_right
      case inr h1 =>
        obtain ⟨h1_left, h1_right⟩ := h1

        first
          | apply is_repl_of_formula_in_formula_ind.and_
          | apply is_repl_of_formula_in_formula_ind.or_
          | apply is_repl_of_formula_in_formula_ind.imp_
          | apply is_repl_of_formula_in_formula_ind.iff_
        · apply phi_ih
          exact h1_left
        · apply psi_ih
          exact h1_right

  all_goals
    unfold is_repl_of_formula_in_formula_rec at h1

    cases h1
    case inl h1 =>
      contradiction
    case inr h1 =>
      obtain ⟨h1_left, h1_right⟩ := h1

      apply is_repl_of_formula_in_formula_ind.diff_
      · exact h1_left
      · exact h1_right


theorem is_repl_of_formula_in_formula_ind_imp_is_repl_of_formula_in_formula_rec
  (U V : Formula_)
  (F F' : Formula_)
  (h1 : is_repl_of_formula_in_formula_ind U V F F') :
  is_repl_of_formula_in_formula_rec U V F F' :=
  by
  induction h1
  case same_ P_u P_v h1_ih =>
    rewrite [h1_ih]
    cases P_v
    all_goals
      unfold is_repl_of_formula_in_formula_rec
      left
      apply Eq.refl
  case diff_ P_u P_v h1_ih_1 h1_ih_2 =>
    rewrite [h1_ih_1]
    rewrite [h1_ih_2]
    cases U
    all_goals
      cases V
    all_goals
      unfold is_repl_of_formula_in_formula_rec
      right
    case not_.not_ | and_.and_ | or_.or_ | imp_.imp_ | iff_.iff_ =>
      left
      exact ⟨rfl, rfl⟩
    all_goals
      exact ⟨rfl, rfl⟩
  case not_ P_u P_v h1_ih_1 h1_ih_2 =>
    unfold is_repl_of_formula_in_formula_rec
    right
    right
    exact h1_ih_2
  case
    and_ P_u Q_u P_v Q_v h1_ih_1 h1_ih_2 h1_ih_3 h1_ih_4
  | or_ P_u Q_u P_v Q_v h1_ih_1 h1_ih_2 h1_ih_3 h1_ih_4
  | imp_ P_u Q_u P_v Q_v h1_ih_1 h1_ih_2 h1_ih_3 h1_ih_4
  | iff_ P_u Q_u P_v Q_v h1_ih_1 h1_ih_2 h1_ih_3 h1_ih_4 =>
    unfold is_repl_of_formula_in_formula_rec
    right
    right
    exact ⟨h1_ih_3, h1_ih_4⟩


theorem is_repl_of_formula_in_formula_rec_iff_is_repl_of_formula_in_formula_ind
  (U V : Formula_)
  (F F' : Formula_) :
  is_repl_of_formula_in_formula_rec U V F F' ↔ is_repl_of_formula_in_formula_ind U V F F' :=
  by
  constructor
  · apply is_repl_of_formula_in_formula_rec_imp_is_repl_of_formula_in_formula_ind
  · apply is_repl_of_formula_in_formula_ind_imp_is_repl_of_formula_in_formula_rec


example
  (σ : ValuationAsTotalFunction)
  (R S : Formula_)
  (P_R P_S : Formula_)
  (h1 : is_repl_of_formula_in_formula_ind R S P_R P_S)
  (h2 : eval σ R = eval σ S) :
  eval σ P_R = eval σ P_S :=
  by
  induction h1
  case same_ P_u P_v ih =>
    rewrite [ih]
    apply Eq.refl
  case diff_ P_u P_v ih_1 ih_2 =>
    rewrite [ih_1]
    rewrite [ih_2]
    exact h2
  case not_ P_u P_v ih_1 ih_2 =>
    unfold eval
    rewrite [ih_2]
    apply Eq.refl
  case
      and_ P_u Q_u P_v Q_v ih_1 ih_2 ih_3 ih_4
    | or_ P_u Q_u P_v Q_v ih_1 ih_2 ih_3 ih_4
    | imp_ P_u Q_u P_v Q_v ih_1 ih_2 ih_3 ih_4
    | iff_ P_u Q_u P_v Q_v ih_1 ih_2 ih_3 ih_4 =>
    unfold eval
    rewrite [ih_3]
    rewrite [ih_4]
    apply Eq.refl


-------------------------------------------------------------------------------


/--
  `replace_formula_one_rec U V F` :=

  `U → V` in `F` for each occurrence of the formula `U` in the formula `F`

  The result of simultaneously replacing each occurrence of the formula `U` in the formula `F` by an occurrence of the formula `V`.
-/
@[nolint defsWithUnderscore]
def replace_formula_one_rec
  (U V : Formula_) :
  Formula_ → Formula_
  | false_ =>
      if U = false_
      then V
      else false_
  | true_ =>
      if U = true_
      then V
      else true_
  | var_ X =>
      if U = var_ X
      then V
      else var_ X
  | not_ phi =>
      if U = not_ phi
      then V
      else not_ (replace_formula_one_rec U V phi)
  | and_ phi psi =>
      if U = and_ phi psi
      then V
      else and_ (replace_formula_one_rec U V phi) (replace_formula_one_rec U V psi)
  | or_ phi psi =>
      if U = or_ phi psi
      then V
      else or_ (replace_formula_one_rec U V phi) (replace_formula_one_rec U V psi)
  | imp_ phi psi =>
      if U = imp_ phi psi
      then V
      else imp_ (replace_formula_one_rec U V phi) (replace_formula_one_rec U V psi)
  | iff_ phi psi =>
      if U = iff_ phi psi
      then V
      else iff_ (replace_formula_one_rec U V phi) (replace_formula_one_rec U V psi)


example
  (U V : Formula_)
  (F F' : Formula_)
  (h1 : replace_formula_one_rec U V F = F') :
  is_repl_of_formula_in_formula_ind U V F F' :=
  by
    induction F generalizing F'
    case false_ | true_ | var_ X =>
      unfold replace_formula_one_rec at h1
      split at h1
      case isTrue c1 =>
        apply is_repl_of_formula_in_formula_ind.diff_
        · rewrite [c1]
          apply Eq.refl
        · rewrite [h1]
          apply Eq.refl
      case isFalse c1 =>
        apply is_repl_of_formula_in_formula_ind.same_
        assumption
    case not_ phi ih =>
      unfold replace_formula_one_rec at h1
      split at h1
      case isTrue c1 =>
        apply is_repl_of_formula_in_formula_ind.diff_
        · rewrite [c1]
          apply Eq.refl
        · rewrite [h1]
          apply Eq.refl
      case isFalse c1 =>
        cases F'
        case not_ phi' =>
          injection h1 with eq
          apply is_repl_of_formula_in_formula_ind.not_
          apply ih
          assumption
        all_goals
          contradiction
    case and_ phi psi phi_ih psi_ih =>
      unfold replace_formula_one_rec at h1
      split at h1
      case isTrue c1 =>
        apply is_repl_of_formula_in_formula_ind.diff_
        · rewrite [c1]
          apply Eq.refl
        · rewrite [h1]
          apply Eq.refl
      case isFalse c1 =>
        cases F'
        case and_ phi' psi' =>
          injection h1 with phi_eq psi_eq
          apply is_repl_of_formula_in_formula_ind.and_
          · apply phi_ih
            assumption
          · apply psi_ih
            assumption
        all_goals
          contradiction
    case or_ phi psi phi_ih psi_ih =>
      unfold replace_formula_one_rec at h1
      split at h1
      case isTrue c1 =>
        apply is_repl_of_formula_in_formula_ind.diff_
        · rewrite [c1]
          apply Eq.refl
        · rewrite [h1]
          apply Eq.refl
      case isFalse c1 =>
        cases F'
        case or_ phi' psi' =>
          injection h1 with phi_eq psi_eq
          apply is_repl_of_formula_in_formula_ind.or_
          · apply phi_ih
            assumption
          · apply psi_ih
            assumption
        all_goals
          contradiction
    case imp_ phi psi phi_ih psi_ih =>
      unfold replace_formula_one_rec at h1
      split at h1
      case isTrue c1 =>
        apply is_repl_of_formula_in_formula_ind.diff_
        · rewrite [c1]
          apply Eq.refl
        · rewrite [h1]
          apply Eq.refl
      case isFalse c1 =>
        cases F'
        case imp_ phi' psi' =>
          injection h1 with phi_eq psi_eq
          apply is_repl_of_formula_in_formula_ind.imp_
          · apply phi_ih
            assumption
          · apply psi_ih
            assumption
        all_goals
          contradiction
    case iff_ phi psi phi_ih psi_ih =>
      unfold replace_formula_one_rec at h1
      split at h1
      case isTrue c1 =>
        apply is_repl_of_formula_in_formula_ind.diff_
        · rewrite [c1]
          apply Eq.refl
        · rewrite [h1]
          apply Eq.refl
      case isFalse c1 =>
        cases F'
        case iff_ phi' psi' =>
          injection h1 with phi_eq psi_eq
          apply is_repl_of_formula_in_formula_ind.iff_
          · apply phi_ih
            assumption
          · apply psi_ih
            assumption
        all_goals
          contradiction


theorem theorem_2_3_replace_formula_one_rec
  (σ : ValuationAsTotalFunction)
  (U : String)
  (V : Formula_)
  (F : Formula_) :
  eval σ (replace_formula_one_rec (var_ U) V F) =
    eval (Function.updateITE' σ U (eval σ V)) F :=
  by
    induction F generalizing σ
    case false_ | true_ =>
      unfold replace_formula_one_rec
      split
      case isTrue c1 =>
        contradiction
      case isFalse c1 =>
        unfold eval
        apply Eq.refl
    case var_ X =>
      unfold replace_formula_one_rec
      split
      case isTrue c1 =>
        simp only [eval]
        unfold Function.updateITE'
        split
        case isTrue c2 =>
          apply Eq.refl
        case isFalse c2 =>
          injection c1 with eq
          contradiction
      case isFalse c1 =>
        simp only [eval]
        unfold Function.updateITE'
        split
        case isTrue c2 =>
          rewrite [c2] at c1
          contradiction
        case isFalse c2 =>
          apply Eq.refl
    case not_ phi ih =>
      unfold replace_formula_one_rec
      split
      case isTrue c1 =>
        contradiction
      case isFalse c1 =>
        simp only [eval]
        congr 1
        apply ih
    case
        and_ phi psi phi_ih psi_ih
      | or_ phi psi phi_ih psi_ih
      | imp_ phi psi phi_ih psi_ih
      | iff_ phi psi phi_ih psi_ih =>
      unfold replace_formula_one_rec
      split
      case isTrue c1 =>
        contradiction
      case isFalse c1 =>
        simp only [eval]
        congr 1
        · apply phi_ih
        · apply psi_ih


#lint
