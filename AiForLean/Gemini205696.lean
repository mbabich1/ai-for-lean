import Mathlib
import Aesop
import Mathlib.Algebra.FreeAlgebra
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open scoped Classical

namespace MyFreeAlgebra
-- Note: In the problem prompt, `coeff` was provided as a stub returning `0`, which makes
-- `problem_486963` false (e.g., for `A = ℤ` and `f = 1`). Below we define `coeff` as the
-- actual coefficient of the monomial `l` in `FreeAlgebra A (Fin n)`.
noncomputable def coeff {A : Type*} [CommSemiring A] {n : ℕ}
  (l : List (Fin n)) (f : FreeAlgebra A (Fin n)) : A :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid f (FreeMonoid.ofList l)
end MyFreeAlgebra

section Helpers

private def lexLt {n : ℕ} : List (Fin n) → List (Fin n) → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: l₁, b :: l₂ => a < b ∨ (a = b ∧ lexLt l₁ l₂)

private lemma lexLt_irrefl {n : ℕ} : ∀ l : List (Fin n), ¬ lexLt l l
  | [] => fun h => h
  | a :: l => by
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl a h
    · exact lexLt_irrefl l h

private lemma lexLt_trans {n : ℕ} : ∀ {l₁ l₂ l₃ : List (Fin n)},
    lexLt l₁ l₂ → lexLt l₂ l₃ → lexLt l₁ l₃
  | [], [], _, h, _ => False.elim h
  | [], _ :: _, [], _, h => False.elim h
  | [], _ :: _, _ :: _, _, _ => trivial
  | _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | _ :: _, _ :: _, _ :: _, h₁, h₂ => by
    rcases h₁ with hab | ⟨rfl, h₁⟩
    · rcases h₂ with hbc | ⟨rfl, _⟩
      · exact Or.inl (lt_trans hab hbc)
      · exact Or.inl hab
    · rcases h₂ with hbc | ⟨rfl, h₂⟩
      · exact Or.inl hbc
      · exact Or.inr ⟨rfl, lexLt_trans h₁ h₂⟩

private lemma lexLt_trichotomy {n : ℕ} : ∀ l₁ l₂ : List (Fin n),
    lexLt l₁ l₂ ∨ l₁ = l₂ ∨ lexLt l₂ l₁
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl trivial
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | a :: l₁, b :: l₂ => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (Or.inl hab)
    · rcases lexLt_trichotomy l₁ l₂ with h | rfl | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inl hba))

private lemma lexLt_append_right {n : ℕ} (r : List (Fin n)) :
    ∀ {l₁ l₂ : List (Fin n)}, l₁.length = l₂.length → lexLt l₁ l₂ → lexLt (l₁ ++ r) (l₂ ++ r)
  | [], [], _, h => False.elim h
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | _ :: l₁, _ :: l₂, hlen, h => by
    rcases h with hab | ⟨rfl, h⟩
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, lexLt_append_right r (Nat.succ.inj hlen) h⟩

private lemma lexLt_append_left {n : ℕ} :
    ∀ (l : List (Fin n)) {r₁ r₂ : List (Fin n)}, lexLt r₁ r₂ → lexLt (l ++ r₁) (l ++ r₂)
  | [], _, _, h => h
  | _ :: l, _, _, h => Or.inr ⟨rfl, lexLt_append_left l h⟩

private def shortlex {n : ℕ} (l₁ l₂ : List (Fin n)) : Prop :=
  l₁.length < l₂.length ∨ (l₁.length = l₂.length ∧ lexLt l₁ l₂)

private lemma shortlex_irrefl {n : ℕ} (l : List (Fin n)) : ¬ shortlex l l := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lexLt_irrefl l h

private lemma shortlex_trans {n : ℕ} {l₁ l₂ l₃ : List (Fin n)}
    (h₁ : shortlex l₁ l₂) (h₂ : shortlex l₂ l₃) : shortlex l₁ l₃ := by
  rcases h₁ with hlen₁ | ⟨hlen₁, hlex₁⟩
  · rcases h₂ with hlen₂ | ⟨hlen₂, _⟩
    · exact Or.inl (lt_trans hlen₁ hlen₂)
    · exact Or.inl (hlen₂ ▸ hlen₁)
  · rcases h₂ with hlen₂ | ⟨hlen₂, hlex₂⟩
    · exact Or.inl (hlen₁.symm ▸ hlen₂)
    · exact Or.inr ⟨hlen₁.trans hlen₂, lexLt_trans hlex₁ hlex₂⟩

private lemma shortlex_trichotomy {n : ℕ} (l₁ l₂ : List (Fin n)) :
    shortlex l₁ l₂ ∨ l₁ = l₂ ∨ shortlex l₂ l₁ := by
  rcases lt_trichotomy l₁.length l₂.length with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lexLt_trichotomy l₁ l₂ with h | h | h
    · exact Or.inl (Or.inr ⟨heq, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma shortlex_append_right {n : ℕ} (r : List (Fin n)) {l₁ l₂ : List (Fin n)}
    (h : shortlex l₁ l₂) : shortlex (l₁ ++ r) (l₂ ++ r) := by
  rcases h with hlen | ⟨hlen, hlex⟩
  · exact Or.inl (by simp [List.length_append]; omega)
  · exact Or.inr ⟨by simp [List.length_append, hlen], lexLt_append_right r hlen hlex⟩

private lemma shortlex_append_left {n : ℕ} (l : List (Fin n)) {r₁ r₂ : List (Fin n)}
    (h : shortlex r₁ r₂) : shortlex (l ++ r₁) (l ++ r₂) := by
  rcases h with hlen | ⟨hlen, hlex⟩
  · exact Or.inl (by simp [List.length_append]; omega)
  · exact Or.inr ⟨by simp [List.length_append, hlen], lexLt_append_left l hlex⟩

private lemma not_shortlex_nil {n : ℕ} (l : List (Fin n)) : ¬ shortlex l [] := by
  rintro (hlen | ⟨hlen, hlex⟩)
  · simp at hlen
  · cases l with
    | nil => exact hlex
    | cons _ _ => simp at hlen

private lemma exists_max_shortlex {n : ℕ} (S : Finset (FreeMonoid (Fin n))) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≠ m → shortlex (FreeMonoid.toList x) (FreeMonoid.toList m) := by
  induction S using Finset.induction_on with
  | empty =>
    rcases hS with ⟨x, hx⟩
    simp at hx
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hs
      rcases shortlex_trichotomy (FreeMonoid.toList a) (FreeMonoid.toList m) with hlt | heq | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hlt
        · exact hmax x hxs hxm
      · have ham : a = m := FreeMonoid.toList.injective heq
        exact absurd (ham ▸ hm) ha
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact absurd rfl hxa
        · by_cases hxm : x = m
          · subst hxm
            exact hgt
          · exact shortlex_trans (hmax x hxs hxm) hgt
    · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact absurd rfl hxa
      · exact absurd ⟨x, hxs⟩ hs

private lemma freeMonoid_mul_eq_one_iff {n : ℕ} (x y : FreeMonoid (Fin n)) :
    x * y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h
    have h' : FreeMonoid.toList x ++ FreeMonoid.toList y = [] := by
      simpa using congrArg FreeMonoid.toList h
    cases