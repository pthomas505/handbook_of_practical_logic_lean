import HandbookOfPracticalLogicLean.Prop.Semantics
import HandbookOfPracticalLogicLean.Prop.Syntax.Size
import HandbookOfPracticalLogicLean.Prop.Syntax.SubFormula

import Mathlib.Tactic


set_option linter.style.docString false
set_option linter.style.emptyLine false
set_option linter.style.longLine false


open Formula_


/--
  Helper function for `simplify`.
-/
@[nolint defsWithUnderscore]
def simplify_aux :
  Formula_ → Formula_
  | not_ false_ => true_
  | not_ true_ => false_
  | not_ (not_ phi) => phi
  | and_ _ false_ => false_
  | and_ false_ _ => false_
  | and_ phi true_ => phi
  | and_ true_ psi => psi
  | or_ phi false_ => phi
  | or_ false_ psi => psi
  | or_ _ true_ => true_
  | or_ true_ _ => true_
  | imp_ false_ _ => true_
  | imp_ _ true_ => true_
  | imp_ true_ psi => psi
  | imp_ phi false_ => not_ phi
  | iff_ phi true_ => phi
  | iff_ true_ psi => psi
  | iff_ phi false_ => not_ phi
  | iff_ false_ psi => not_ psi
  | phi => phi


/--
  `simplify F` := Translates the formula `F` to a logically equivalent formula with a size less than or equal to that of `F`.
-/
def simplify :
  Formula_ → Formula_
  | not_ phi => simplify_aux (not_ (simplify phi))
  | and_ phi psi => simplify_aux (and_ (simplify phi) (simplify psi))
  | or_ phi psi => simplify_aux (or_ (simplify phi) (simplify psi))
  | imp_ phi psi => simplify_aux (imp_ (simplify phi) (simplify psi))
  | iff_ phi psi => simplify_aux (iff_ (simplify phi) (simplify psi))
  | phi => phi


#eval (simplify (Formula_| ((T. -> (X <-> F.)) -> ~ (Y \/ (F. /\ Z))))).toString

#eval simplify (Formula_| (((P -> Q) -> T.) \/ ~ F.))


-------------------------------------------------------------------------------


#eval simplify (iff_ false_ false_)

-- false_ can be a proper subformula
example :
  simplify (iff_ false_ false_) = not_ false_ :=
  by
    simp only [simplify]
    simp only [simplify_aux]


-------------------------------------------------------------------------------


/--
  `simplify_aux_not F` := If the formula `F` is of the form `not_ _` then `simplify_aux F`. If the formula `F` is not of the form `not_ _` then `F`.
-/
@[nolint defsWithUnderscore]
def simplify_aux_not :
  Formula_ → Formula_
  | not_ false_ => true_
  | not_ true_ => false_
  | not_ (not_ phi) => phi
  | phi => phi


example
  (F : Formula_)
  (h1 : ∃ (phi : Formula_), F = not_ phi) :
  simplify_aux_not F = simplify_aux F :=
  by
  obtain ⟨phi, h1⟩ := h1
  rewrite [h1]
  cases phi
  all_goals
    simp only [simplify_aux_not]
    simp only [simplify_aux]


example
  (F : Formula_)
  (h1 : ¬ ∃ (phi : Formula_), F = not_ phi) :
  simplify_aux_not F = F :=
  by
  simp only [not_exists] at h1
  cases F
  case not_ phi =>
    specialize h1 phi
    contradiction
  all_goals
    simp only [simplify_aux_not]


example :
  simplify_aux_not (not_ false_) = true_ :=
  by
  simp only [simplify_aux_not]


example :
  simplify_aux_not (not_ true_) = false_ :=
  by
  simp only [simplify_aux_not]


example
  (F : Formula_) :
  simplify_aux_not (not_ (not_ F)) = F :=
  by
  simp only [simplify_aux_not]


example
  (F : Formula_)
  (h1 : ¬ F = false_)
  (h2 : ¬ F = true_)
  (h3 : ¬ ∃ (phi : Formula_), F = not_ phi) :
  simplify_aux_not (not_ F) = not_ F :=
  by
  simp only [not_exists] at h3
  cases F
  any_goals
    contradiction
  case not_ phi =>
    specialize h3 phi
    contradiction
  all_goals
    simp only [simplify_aux_not]


-------------------------------------------------------------------------------


/--
  `simplify_aux_and F` := If the formula `F` is of the form `and_ _ _` then `simplify_aux F`. If the formula `F` is not of the form `and_ _ _` then `F`.
-/
@[nolint defsWithUnderscore]
def simplify_aux_and :
  Formula_ → Formula_
  | and_ _ false_ => false_
  | and_ false_ _ => false_
  | and_ phi true_ => phi
  | and_ true_ psi => psi
  | phi => phi


example
  (F : Formula_)
  (h1 : ∃ (phi psi : Formula_), F = and_ phi psi) :
  simplify_aux_and F = simplify_aux F :=
  by
  obtain ⟨phi, psi, h1⟩ := h1
  rewrite [h1]
  cases phi
  all_goals
    cases psi
    all_goals
      simp only [simplify_aux_and]
      simp only [simplify_aux]


example
  (F : Formula_)
  (h1 : ¬ ∃ (phi psi : Formula_), F = and_ phi psi) :
  simplify_aux_and F = F :=
  by
  simp only [not_exists] at h1
  cases F
  case and_ phi psi =>
    specialize h1 phi psi
    contradiction
  all_goals
    simp only [simplify_aux_and]


example
  (F : Formula_) :
  simplify_aux_and (and_ F false_) = false_ :=
  by
  simp only [simplify_aux_and]


example
  (F : Formula_) :
  simplify_aux_and (and_ false_ F) = false_ :=
  by
  cases F
  all_goals
    simp only [simplify_aux_and]


example
  (F : Formula_) :
  simplify_aux_and (and_ F true_) = F :=
  by
  cases F
  all_goals
    simp only [simplify_aux_and]


example
  (F : Formula_) :
  simplify_aux_and (and_ true_ F) = F :=
  by
  cases F
  all_goals
    simp only [simplify_aux_and]


example
  (P Q : Formula_)
  (h1 : ¬ P = false_)
  (h2 : ¬ P = true_)
  (h3 : ¬ Q = false_)
  (h4 : ¬ Q = true_) :
  simplify_aux_and (and_ P Q) = and_ P Q :=
  by
  unfold simplify_aux_and
  split
  case _ phi psi ih_1 =>
    simp only [and_.injEq] at ih_1
    obtain ⟨ih_1_left, ih_1_right⟩ := ih_1
    contradiction
  case _ phi psi ih_1 ih_2 =>
    simp only [and_.injEq] at ih_2
    obtain ⟨ih_2_left, ih_2_right⟩ := ih_2
    contradiction
  case _ phi psi ih_1 ih_2 =>
    simp only [and_.injEq] at ih_2
    obtain ⟨ih_2_left, ih_2_right⟩ := ih_2
    contradiction
  case _ phi psi ih_1 ih_2 ih_3 =>
    simp only [and_.injEq] at ih_3
    obtain ⟨ih_3_left, ih_3_right⟩ := ih_3
    contradiction
  · apply Eq.refl


theorem simplify_aux_and_cases
  (P Q : Formula_) :
  simplify_aux (and_ P Q) = P ∨
  simplify_aux (and_ P Q) = Q ∨
  simplify_aux (and_ P Q) = and_ P Q :=
  by
  cases P
  all_goals
    cases Q
    all_goals
      simp only [simplify_aux]
      tauto


theorem simplify_aux_and_false_left
  (Q : Formula_) :
  simplify_aux (and_ false_ Q) = false_ :=
  by
  cases Q
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_and_false_right
  (P : Formula_) :
  simplify_aux (and_ P false_) = false_ :=
  by
  cases P
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_and_true_left
  (Q : Formula_) :
  simplify_aux (and_ true_ Q) = Q :=
  by
  cases Q
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_and_true_right
  (P : Formula_) :
  simplify_aux (and_ P true_) = P :=
  by
  cases P
  all_goals
    simp only [simplify_aux]


-------------------------------------------------------------------------------


/--
  `simplify_aux_or F` := If the formula `F` is of the form `or_ _ _` then `simplify_aux F`. If the formula `F` is not of the form `or_ _ _` then `F`.
-/
@[nolint defsWithUnderscore]
def simplify_aux_or :
  Formula_ → Formula_
  | or_ phi false_ => phi
  | or_ false_ psi => psi
  | or_ _ true_ => true_
  | or_ true_ _ => true_
  | phi => phi


example
  (F : Formula_)
  (h1 : ∃ (phi psi : Formula_), F = or_ phi psi) :
  simplify_aux_or F = simplify_aux F :=
  by
  obtain ⟨phi, psi, h1⟩ := h1
  rewrite [h1]
  cases phi
  all_goals
    cases psi
    all_goals
      simp only [simplify_aux_or]
      simp only [simplify_aux]


example
  (F : Formula_)
  (h1 : ¬ ∃ (phi psi : Formula_), F = or_ phi psi) :
  simplify_aux_or F = F :=
  by
  simp only [not_exists] at h1
  cases F
  case or_ phi psi =>
    specialize h1 phi psi
    contradiction
  all_goals
    simp only [simplify_aux_or]


example
  (F : Formula_) :
  simplify_aux_or (or_ F false_) = F :=
  by
  simp only [simplify_aux_or]


example
  (F : Formula_) :
  simplify_aux_or (or_ false_ F) = F :=
  by
  cases F
  all_goals
    simp only [simplify_aux_or]


example
  (F : Formula_) :
  simplify_aux_or (or_ F true_) = true_ :=
  by
  cases F
  all_goals
    simp only [simplify_aux_or]


example
  (F : Formula_) :
  simplify_aux_or (or_ true_ F) = true_ :=
  by
  cases F
  all_goals
    simp only [simplify_aux_or]


example
  (P Q : Formula_)
  (h1 : ¬ P = false_)
  (h2 : ¬ P = true_)
  (h3 : ¬ Q = false_)
  (h4 : ¬ Q = true_) :
  simplify_aux_or (or_ P Q) = or_ P Q :=
  by
  unfold simplify_aux_or
  split
  case _ phi psi ih_1 =>
    simp only [or_.injEq] at ih_1
    obtain ⟨ih_1_left, ih_1_right⟩ := ih_1
    contradiction
  case _ phi psi ih_1 ih_2 =>
    simp only [or_.injEq] at ih_2
    obtain ⟨ih_2_left, ih_2_right⟩ := ih_2
    contradiction
  case _ phi psi ih_1 ih_2 =>
    simp only [or_.injEq] at ih_2
    obtain ⟨ih_2_left, ih_2_right⟩ := ih_2
    contradiction
  case _ phi psi ih_1 ih_2 ih_3 =>
    simp only [or_.injEq] at ih_3
    obtain ⟨ih_3_left, ih_3_right⟩ := ih_3
    contradiction
  · apply Eq.refl


theorem simplify_aux_or_cases
  (P Q : Formula_) :
  simplify_aux (or_ P Q) = P ∨
  simplify_aux (or_ P Q) = Q ∨
  simplify_aux (or_ P Q) = or_ P Q :=
  by
  cases P
  all_goals
    cases Q
    all_goals
      simp only [simplify_aux]
      tauto


theorem simplify_aux_or_false_left
  (Q : Formula_) :
  simplify_aux (or_ false_ Q) = Q :=
  by
  cases Q
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_or_false_right
  (P : Formula_) :
  simplify_aux (or_ P false_) = P :=
  by
  cases P
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_or_true_left
  (Q : Formula_) :
  simplify_aux (or_ true_ Q) = true_ :=
  by
  cases Q
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_or_true_right
  (P : Formula_) :
  simplify_aux (or_ P true_) = true_ :=
  by
  cases P
  all_goals
    simp only [simplify_aux]


-------------------------------------------------------------------------------


/--
  `simplify_aux_imp F` := If the formula `F` is of the form `imp_ _ _` then `simplify_aux F`. If the formula `F` is not of the form `imp_ _ _` then `F`.
-/
@[nolint defsWithUnderscore]
def simplify_aux_imp :
  Formula_ → Formula_
  | imp_ false_ _ => true_
  | imp_ _ true_ => true_
  | imp_ true_ psi => psi
  | imp_ phi false_ => not_ phi
  | phi => phi


example
  (F : Formula_)
  (h1 : ∃ (phi psi : Formula_), F = imp_ phi psi) :
  simplify_aux_imp F = simplify_aux F :=
  by
  obtain ⟨phi, psi, h1⟩ := h1
  rewrite [h1]
  cases phi
  all_goals
    cases psi
    all_goals
      simp only [simplify_aux_imp]
      simp only [simplify_aux]


example
  (F : Formula_)
  (h1 : ¬ ∃ (phi psi : Formula_), F = imp_ phi psi) :
  simplify_aux_imp F = F :=
  by
  simp only [not_exists] at h1
  cases F
  case imp_ phi psi =>
    specialize h1 phi psi
    contradiction
  all_goals
    simp only [simplify_aux_imp]


example
  (F : Formula_) :
  simplify_aux_imp (imp_ false_ F) = true_ :=
  by
  simp only [simplify_aux_imp]


example
  (F : Formula_) :
  simplify_aux_imp (imp_ F true_) = true_ :=
  by
  cases F
  all_goals
    simp only [simplify_aux_imp]


example
  (F : Formula_) :
  simplify_aux_imp (imp_ true_ F) = F :=
  by
  cases F
  all_goals
    simp only [simplify_aux_imp]


example
  (F : Formula_)
  (h1 : ¬ F = false_)
  (h2 : ¬ F = true_) :
  simplify_aux_imp (imp_ F false_) = not_ F :=
  by
  cases F
  any_goals
    contradiction
  all_goals
    simp only [simplify_aux_imp]


example
  (P Q : Formula_)
  (h1 : ¬ P = false_)
  (h2 : ¬ P = true_)
  (h3 : ¬ Q = false_)
  (h4 : ¬ Q = true_) :
  simplify_aux_imp (imp_ P Q) = imp_ P Q :=
  by
  unfold simplify_aux_imp
  split
  case _ phi psi ih_1 =>
    simp only [imp_.injEq] at ih_1
    obtain ⟨ih_1_left, ih_1_right⟩ := ih_1
    contradiction
  case _ phi psi ih_1 ih_2 =>
    simp only [imp_.injEq] at ih_2
    obtain ⟨ih_2_left, ih_2_right⟩ := ih_2
    contradiction
  case _ phi psi ih_1 ih_2 =>
    simp only [imp_.injEq] at ih_2
    obtain ⟨ih_2_left, ih_2_right⟩ := ih_2
    contradiction
  case _ phi psi ih_1 ih_2 ih_3 =>
    simp only [imp_.injEq] at ih_3
    obtain ⟨ih_3_left, ih_3_right⟩ := ih_3
    contradiction
  · apply Eq.refl


theorem simplify_aux_imp_cases
  (P Q : Formula_) :
  simplify_aux (imp_ P Q) = true_ ∨
  simplify_aux (imp_ P Q) = Q ∨
  simplify_aux (imp_ P Q) = not_ P ∨
  simplify_aux (imp_ P Q) = imp_ P Q :=
  by
  cases P
  all_goals
    cases Q
    all_goals
      simp only [simplify_aux]
      tauto


theorem simplify_aux_imp_false_left
  (Q : Formula_) :
  simplify_aux (imp_ false_ Q) = true_ :=
  by
  cases Q
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_imp_false_right
  (P : Formula_) :
  simplify_aux (imp_ P false_) = false_ ∨
  simplify_aux (imp_ P false_) = true_ ∨
  simplify_aux (imp_ P false_) = not_ P :=
  by
  cases P
  all_goals
    simp only [simplify_aux]
    tauto

theorem simplify_aux_imp_true_left
  (Q : Formula_) :
  simplify_aux (imp_ true_ Q) = Q :=
  by
  cases Q
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_imp_true_right
  (P : Formula_) :
  simplify_aux (imp_ P true_) = true_ :=
  by
  cases P
  all_goals
    simp only [simplify_aux]


-------------------------------------------------------------------------------


/--
  `simplify_aux_iff F` := If the formula `F` is of the form `iff_ _ _` then `simplify_aux F`. If the formula `F` is not of the form `iff_ _ _` then `F`.
-/
@[nolint defsWithUnderscore]
def simplify_aux_iff :
  Formula_ → Formula_
  | iff_ phi true_ => phi
  | iff_ true_ psi => psi
  | iff_ phi false_ => not_ phi
  | iff_ false_ psi => not_ psi
  | phi => phi


example
  (F : Formula_)
  (h1 : ∃ (phi psi : Formula_), F = iff_ phi psi) :
  simplify_aux_iff F = simplify_aux F :=
  by
  obtain ⟨phi, psi, h1⟩ := h1
  rewrite [h1]
  cases phi
  all_goals
    cases psi
    all_goals
      simp only [simplify_aux_iff]
      simp only [simplify_aux]


example
  (F : Formula_)
  (h1 : ¬ ∃ (phi psi : Formula_), F = iff_ phi psi) :
  simplify_aux_iff F = F :=
  by
  simp only [not_exists] at h1
  cases F
  case iff_ phi psi =>
    specialize h1 phi psi
    contradiction
  all_goals
    simp only [simplify_aux_iff]


example
  (F : Formula_) :
  simplify_aux_iff (iff_ F true_) = F :=
  by
  simp only [simplify_aux_iff]


example
  (F : Formula_) :
  simplify_aux_iff (iff_ true_ F) = F :=
  by
  cases F
  all_goals
    simp only [simplify_aux_iff]


example
  (F : Formula_)
  (h1 : ¬ F = true_) :
  simplify_aux_iff (iff_ F false_) = not_ F :=
  by
  cases F
  any_goals
    contradiction
  all_goals
    simp only [simplify_aux_iff]


example
  (F : Formula_)
  (h1 : ¬ F = false_)
  (h2 : ¬ F = true_) :
  simplify_aux_iff (iff_ false_ F) = not_ F :=
  by
  cases F
  any_goals
    contradiction
  all_goals
    simp only [simplify_aux_iff]


example
  (P Q : Formula_)
  (h1 : ¬ P = false_)
  (h2 : ¬ P = true_)
  (h3 : ¬ Q = false_)
  (h4 : ¬ Q = true_) :
  simplify_aux_iff (iff_ P Q) = iff_ P Q :=
  by
  unfold simplify_aux_iff
  split
  case _ phi psi ih_1 =>
    simp only [iff_.injEq] at ih_1
    obtain ⟨ih_1_left, ih_1_right⟩ := ih_1
    contradiction
  case _ phi psi ih_1 ih_2 =>
    simp only [iff_.injEq] at ih_2
    obtain ⟨ih_2_left, ih_2_right⟩ := ih_2
    contradiction
  case _ phi psi ih_1 ih_2 =>
    simp only [iff_.injEq] at ih_2
    obtain ⟨ih_2_left, ih_2_right⟩ := ih_2
    contradiction
  case _ phi psi ih_1 ih_2 ih_3 =>
    simp only [iff_.injEq] at ih_3
    obtain ⟨ih_3_left, ih_3_right⟩ := ih_3
    contradiction
  · apply Eq.refl


theorem simplify_aux_iff_cases
  (P Q : Formula_) :
  simplify_aux (iff_ P Q) = P ∨
  simplify_aux (iff_ P Q) = Q ∨
  simplify_aux (iff_ P Q) = not_ P ∨
  simplify_aux (iff_ P Q) = not_ Q ∨
  simplify_aux (iff_ P Q) = iff_ P Q :=
  by
  cases P
  all_goals
    cases Q
    all_goals
      simp only [simplify_aux]
      tauto


theorem simplify_aux_iff_false_left
  (Q : Formula_) :
  simplify_aux (iff_ false_ Q) = false_ ∨
  simplify_aux (iff_ false_ Q) = not_ Q :=
  by
  cases Q
  all_goals
    simp only [simplify_aux]
    tauto

theorem simplify_aux_iff_false_right
  (P : Formula_) :
  simplify_aux (iff_ P false_) = false_ ∨
  simplify_aux (iff_ P false_) = not_ P :=
  by
  cases P
  all_goals
    simp only [simplify_aux]
    tauto

theorem simplify_aux_iff_true_left
  (Q : Formula_) :
  simplify_aux (iff_ true_ Q) = Q :=
  by
  cases Q
  all_goals
    simp only [simplify_aux]

theorem simplify_aux_iff_true_right
  (P : Formula_) :
  simplify_aux (iff_ P true_) = P :=
  by
  cases P
  all_goals
    simp only [simplify_aux]


-------------------------------------------------------------------------------


theorem not_is_proper_subformula_true_simplify_aux_not
  (P : Formula_)
  (h1 : is_subformula true_ P → true_ = P)
  (h2 : is_subformula true_ (simplify_aux P.not_)) :
  true_ = simplify_aux P.not_ :=
  by
    cases P
    case false_ =>
      simp only [simplify_aux]
    case true_ =>
      simp only [simplify_aux] at h2
      unfold is_subformula at h2
      contradiction
    case not_ P =>
      simp only [simplify_aux] at h2
      unfold is_subformula at h1
      tauto
    all_goals
      simp only [simplify_aux] at h2
      unfold is_subformula at h2
      tauto


-- `true_` is not a proper subformula of `simplify F`.
theorem not_is_proper_subformula_true_simplify
  (F : Formula_)
  (h1 : is_subformula true_ (simplify F)) :
  true_ = simplify F :=
  by
    induction F
    case false_ =>
      unfold simplify at h1
      unfold is_subformula at h1
      contradiction
    case true_ =>
      unfold simplify
      apply Eq.refl
    case var_ X =>
      unfold simplify at h1
      unfold is_subformula at h1
      contradiction
    case not_ phi ih =>
      simp only [simplify]
      simp only [simplify] at h1
      apply not_is_proper_subformula_true_simplify_aux_not (simplify phi) ih h1
    case and_ phi psi phi_ih psi_ih =>
      unfold simplify at h1
      unfold simplify
      set P := (simplify phi)
      set Q := (simplify psi)

      obtain s1 := simplify_aux_and_cases P Q
      cases s1
      case inl s1 =>
        rewrite [s1] at h1
        rewrite [s1]
        apply phi_ih
        assumption
      case inr s1 =>
        cases s1
        case inl s1 =>
          rewrite [s1] at h1
          rewrite [s1]
          apply psi_ih
          assumption
        case inr s1 =>
          rewrite [s1] at h1
          simp only [is_subformula] at h1
          cases h1
          case inl h1 =>
            contradiction
          case inr h1 =>
            cases h1
            case inl h1 =>
              specialize phi_ih h1
              rewrite [← phi_ih] at s1
              obtain s2 := simplify_aux_and_true_left Q
              rewrite [s2] at s1
              rewrite [s1] at psi_ih
              simp only [is_subformula] at psi_ih
              tauto
            case inr h1 =>
              specialize psi_ih h1
              rewrite [← psi_ih] at s1
              obtain s2 := simplify_aux_and_true_right P
              rewrite [s2] at s1
              rewrite [s1] at phi_ih
              simp only [is_subformula] at phi_ih
              tauto
    case or_ phi psi phi_ih psi_ih =>
      unfold simplify at h1
      unfold simplify
      set P := (simplify phi)
      set Q := (simplify psi)

      obtain s1 := simplify_aux_or_cases P Q

      cases s1
      case inl s1 =>
        rewrite [s1] at h1
        specialize phi_ih h1
        rewrite [← phi_ih]
        obtain s2 := simplify_aux_or_true_left Q
        rewrite [s2]
        apply Eq.refl
      case inr s1 =>
        cases s1
        case inl s1 =>
          rewrite [s1] at h1
          specialize psi_ih h1
          rewrite [← psi_ih]
          obtain s2 := simplify_aux_or_true_right P
          rewrite [s2]
          apply Eq.refl
        case inr s1 =>
          rewrite [s1] at h1
          simp only [is_subformula] at h1
          cases h1
          case inl h1 =>
            contradiction
          case inr h1 =>
            cases h1
            case inl h1 =>
              specialize phi_ih h1
              rewrite [← phi_ih]
              obtain s2 := simplify_aux_or_true_left Q
              rewrite [s2]
              apply Eq.refl
            case inr h1 =>
              specialize psi_ih h1
              rewrite [← psi_ih]
              obtain s2 := simplify_aux_or_true_right P
              rewrite [s2]
              apply Eq.refl
    case imp_ phi psi phi_ih psi_ih =>
      unfold simplify at h1
      unfold simplify
      set P := (simplify phi)
      set Q := (simplify psi)

      obtain s1 := simplify_aux_imp_cases P Q

      cases s1
      case inl s1 =>
        rewrite [s1]
        apply Eq.refl
      case inr s1 =>
        cases s1
        case inl s1 =>
          rewrite [s1] at h1
          rewrite [s1]
          apply psi_ih
          assumption
        case inr s1 =>
          cases s1
          case inl s1 =>
            rewrite [s1] at h1
            unfold is_subformula at h1
            cases h1
            case inl h1 =>
              contradiction
            case inr h1 =>
              specialize phi_ih h1
              obtain s2 := simplify_aux_imp_true_left Q
              rewrite [phi_ih] at s2
              rewrite [s2] at s1
              rewrite [s1] at psi_ih
              simp only [is_subformula] at psi_ih
              tauto
          case inr s1 =>
            rewrite [s1] at h1
            unfold is_subformula at h1
            cases h1
            case inl h1 =>
              contradiction
            case inr h1 =>
              cases h1
              case inl h1 =>
                specialize phi_ih h1
                obtain s2 := simplify_aux_imp_true_left Q
                rewrite [phi_ih] at s2
                rewrite [s2] at s1
                rewrite [s1] at psi_ih
                simp only [is_subformula] at psi_ih
                tauto
              case inr h1 =>
                specialize psi_ih h1
                rewrite [← psi_ih] at s1
                obtain s2 := simplify_aux_imp_true_right P
                rewrite [s2] at s1
                contradiction
    case iff_ phi psi phi_ih psi_ih =>
      unfold simplify at h1
      unfold simplify
      set P := (simplify phi)
      set Q := (simplify psi)

      obtain s1 := simplify_aux_iff_cases P Q
      cases s1
      case inl s1 =>
        rewrite [s1] at h1
        rewrite [s1]
        specialize phi_ih h1
        assumption
      case inr s1 =>
        cases s1
        case inl s1 =>
          rewrite [s1] at h1
          rewrite [s1]
          specialize psi_ih h1
          assumption
        case inr s1 =>
          cases s1
          case inl s1 =>
            rewrite [s1] at h1
            unfold is_subformula at h1
            cases h1
            case inl h1 =>
              contradiction
            case inr h1 =>
              specialize phi_ih h1
              rewrite [← phi_ih] at s1
              obtain s2 := simplify_aux_iff_true_left Q
              rewrite [s2] at s1
              rewrite [s1] at psi_ih
              unfold is_subformula at psi_ih
              tauto
          case inr s1 =>
            cases s1
            case inl s1 =>
              rewrite [s1] at h1
              unfold is_subformula at h1
              cases h1
              case inl h1 =>
                contradiction
              case inr h1 =>
                specialize psi_ih h1
                rewrite [← psi_ih] at s1
                obtain s2 := simplify_aux_iff_true_right P
                rewrite [s2] at s1
                rewrite [s1] at phi_ih
                simp only [is_subformula] at phi_ih
                tauto
            case inr s1 =>
              rewrite [s1] at h1
              unfold is_subformula at h1
              cases h1
              case inl h1 =>
                contradiction
              case inr h1 =>
                cases h1
                case inl h1 =>
                  specialize phi_ih h1
                  rewrite [← phi_ih] at s1
                  obtain s2 := simplify_aux_iff_true_left Q
                  rewrite [s2] at s1
                  rewrite [s1] at psi_ih
                  simp only [is_subformula] at psi_ih
                  tauto
                case inr h1 =>
                  specialize psi_ih h1
                  rewrite [← psi_ih] at s1
                  obtain s2 := simplify_aux_iff_true_right P
                  rewrite [s2] at s1
                  rewrite [s1] at phi_ih
                  simp only [is_subformula] at phi_ih
                  tauto


theorem is_subformula_false_simplify_aux
  (F : Formula_)
  (h1 : is_subformula false_ (simplify_aux F)) :
  is_subformula false_ F ∨ is_subformula true_ F :=
  by
  cases F
  case false_ =>
    left
    unfold is_subformula
    apply Eq.refl
  case true_ =>
    right
    unfold is_subformula
    apply Eq.refl
  case var_ X =>
    simp only [simplify_aux] at h1
    unfold is_subformula at h1
    contradiction
  case not_ phi =>
    cases phi
    case false_ =>
      simp only [simplify_aux] at h1
      unfold is_subformula at h1
      contradiction
    case true_ =>
      right
      simp only [is_subformula]
      right
      exact True.intro
    case not_ phi =>
      simp only [simplify_aux] at h1
      left
      simp only [is_subformula]
      right
      right
      assumption
    all_goals
      left
      simp only [simplify_aux] at h1
      assumption
  case and_ phi psi =>
    obtain s1 := simplify_aux_and_cases phi psi
    cases s1
    case inl s1 =>
      rewrite [s1] at h1
      left
      unfold is_subformula
      right
      left
      assumption
    case inr s1 =>
      cases s1
      case inl s1 =>
        rewrite [s1] at h1
        left
        unfold is_subformula
        right
        right
        assumption
      case inr s1 =>
        rewrite [s1] at h1
        left
        assumption
  case or_ phi psi =>
    obtain s1 := simplify_aux_or_cases phi psi
    cases s1
    case inl s1 =>
      rewrite [s1] at h1
      left
      unfold is_subformula
      right
      left
      assumption
    case inr s1 =>
      cases s1
      case inl s1 =>
        rewrite [s1] at h1
        left
        unfold is_subformula
        right
        right
        assumption
      case inr s1 =>
        rewrite [s1] at h1
        left
        assumption
  case imp_ phi psi =>
    obtain s1 := simplify_aux_imp_cases phi psi
    cases s1
    case inl s1 =>
      rewrite [s1] at h1
      unfold is_subformula at h1
      contradiction
    case inr s1 =>
      cases s1
      case inl s1 =>
        rewrite [s1] at h1
        left
        unfold is_subformula
        right
        right
        assumption
      case inr s1 =>
        cases s1
        case inl s1 =>
          rewrite [s1] at h1
          unfold is_subformula at h1
          cases h1
          case inl h1 =>
            contradiction
          case inr h1 =>
            left
            unfold is_subformula
            right
            left
            assumption
        case inr s1 =>
          rewrite [s1] at h1
          left
          assumption
  case iff_ phi psi =>
    obtain s1 := simplify_aux_iff_cases phi psi
    cases s1
    case inl s1 =>
      rewrite [s1] at h1
      left
      unfold is_subformula
      right
      left
      assumption
    case inr s1 =>
      cases s1
      case inl s1 =>
        rewrite [s1] at h1
        left
        unfold is_subformula
        right
        right
        assumption
      case inr s1 =>
        cases s1
        case inl s1 =>
          rewrite [s1] at h1
          unfold is_subformula at h1
          cases h1
          case inl h1 =>
            contradiction
          case inr h1 =>
            left
            unfold is_subformula
            right
            left
            assumption
        case inr s1 =>
          cases s1
          case inl s1 =>
            rewrite [s1] at h1
            unfold is_subformula at h1
            cases h1
            case inl h1 =>
              contradiction
            case inr h1 =>
              left
              unfold is_subformula
              right
              right
              assumption
          case inr s1 =>
            rewrite [s1] at h1
            left
            assumption


-------------------------------------------------------------------------------


theorem simplify_aux_is_logically_equivalent
  (σ : ValuationAsTotalFunction)
  (F : Formula_) :
  eval σ (simplify_aux F) = eval σ F :=
  by
  cases F
  case false_ | true_ | var_ X =>
    simp only [simplify_aux]
  case not_ phi =>
    cases phi
    all_goals
      simp only [simplify_aux]
    all_goals
      simp only [eval]
      rewrite [Bool.eq_iff_iff]
      simp only [bool_iff_prop_not]
    all_goals
      tauto
  case
      and_ phi psi
    | or_ phi psi
    | imp_ phi psi
    | iff_ phi psi =>
    cases phi
    all_goals
      cases psi
      all_goals
        simp only [simplify_aux]
      all_goals
        simp only [eval]
        rewrite [Bool.eq_iff_iff]
        simp only [bool_iff_prop_not, bool_iff_prop_and, bool_iff_prop_or, bool_iff_prop_imp, bool_iff_prop_iff]
      all_goals
        tauto


theorem simplify_is_logically_equivalent
  (σ : ValuationAsTotalFunction)
  (F : Formula_) :
  eval σ (simplify F) = eval σ F :=
  by
  induction F
  case false_ | true_ | var_ X =>
    unfold simplify
    apply Eq.refl
  case not_ phi ih =>
    unfold simplify
    rewrite [simplify_aux_is_logically_equivalent]
    unfold eval
    rewrite [ih]
    apply Eq.refl
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    unfold simplify
    rewrite [simplify_aux_is_logically_equivalent]
    unfold eval
    rewrite [phi_ih]
    rewrite [psi_ih]
    apply Eq.refl


example
  (F : Formula_) :
  are_logically_equivalent (simplify F) F :=
  by
  simp only [are_logically_equivalent_iff_eval_eq]
  intro σ
  apply simplify_is_logically_equivalent


-------------------------------------------------------------------------------


theorem simplify_aux_size_le_size
  (F : Formula_) :
  size (simplify_aux F) ≤ size F :=
  by
  cases F
  case false_ | true_ | var_ X =>
    simp only [simplify_aux]
    apply Nat.le_of_eq
    apply Eq.refl
  case not_ phi =>
    cases phi
    all_goals
      simp only [simplify_aux]
      simp only [size]
    case false_ | true_ =>
      apply Nat.le_add_right
    case not_ phi =>
      apply Nat.le_add_right_of_le
      apply Nat.le_add_right
    all_goals
      apply Nat.le_refl
  case and_ phi psi =>
    obtain s1 := simplify_aux_and_cases phi psi
    cases s1
    case inl s1 =>
      rewrite [s1]
      simp only [size]
      apply Nat.le_add_right_of_le
      apply Nat.le_add_right
    case inr s1 =>
      cases s1
      case inl s1 =>
        rewrite [s1]
        simp only [size]
        apply Nat.le_add_right_of_le
        apply Nat.le_add_left
      case inr s1 =>
        rewrite [s1]
        simp only [size]
        apply Nat.le_refl
  case or_ phi psi =>
    obtain s1 := simplify_aux_or_cases phi psi
    cases s1
    case inl s1 =>
      rewrite [s1]
      simp only [size]
      apply Nat.le_add_right_of_le
      apply Nat.le_add_right
    case inr s1 =>
      cases s1
      case inl s1 =>
        rewrite [s1]
        simp only [size]
        apply Nat.le_add_right_of_le
        apply Nat.le_add_left
      case inr s1 =>
        rewrite [s1]
        simp only [size]
        apply Nat.le_refl
  case imp_ phi psi =>
    obtain s1 := simplify_aux_imp_cases phi psi
    cases s1
    case inl s1 =>
      rewrite [s1]
      simp only [size]
      apply Nat.le_add_left
    case inr s1 =>
      cases s1
      case inl s1 =>
        rewrite [s1]
        simp only [size]
        apply Nat.le_add_right_of_le
        apply Nat.le_add_left
      case inr s1 =>
        cases s1
        case inl s1 =>
          rewrite [s1]
          simp only [size]
          apply Nat.add_le_add_right
          apply Nat.le_add_right
        case inr s1 =>
          rewrite [s1]
          simp only [size]
          apply Nat.le_refl
  case iff_ phi psi =>
    obtain s1 := simplify_aux_iff_cases phi psi
    cases s1
    case inl s1 =>
      rewrite [s1]
      simp only [size]
      apply Nat.le_add_right_of_le
      apply Nat.le_add_right
    case inr s1 =>
      cases s1
      case inl s1 =>
        rewrite [s1]
        simp only [size]
        apply Nat.le_add_right_of_le
        apply Nat.le_add_left
      case inr s1 =>
        cases s1
        case inl s1 =>
          rewrite [s1]
          simp only [size]
          apply Nat.add_le_add_right
          apply Nat.le_add_right
        case inr s1 =>
          cases s1
          case inl s1 =>
            rewrite [s1]
            simp only [size]
            apply Nat.le_add_left
          case inr s1 =>
            rewrite [s1]
            simp only [size]
            apply Nat.le_refl


example
  (F : Formula_) :
  size (simplify F) <= size F :=
  by
  induction F
  case false_ | true_ | var_ X =>
    simp only [simplify]
    apply Nat.le_refl
  case not_ phi ih =>
    simp only [simplify]
    trans
    · apply simplify_aux_size_le_size
    · unfold size
      apply Nat.add_le_add_right
      exact ih
  case
      and_ phi psi phi_ih psi_ih
    | or_ phi psi phi_ih psi_ih
    | imp_ phi psi phi_ih psi_ih
    | iff_ phi psi phi_ih psi_ih =>
    simp only [simplify]
    trans
    · apply simplify_aux_size_le_size
    · unfold size
      apply Nat.add_le_add_right
      apply Nat.add_le_add
      · exact phi_ih
      · exact psi_ih


#lint
