import Mathlib
import Aesop
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Matrix

universe u
variables {m n : Type*} [DecidableEq m] [DecidableEq n]
def Is01Matrix {α : Type u} [Zero α] [One α] (A : Matrix m n α) : Prop :=
  ∀ i j, A i j = (0 : α) ∨ A i j = (1 : α)
theorem problem_411793 {α : Type u} [Zero α] [One α] [DecidableEq α]
  {A : Matrix m n α}
  (h : ∀ i j, A i j = (0 : α) ∨ A i j = (1 : α)) : Is01Matrix A := by
  unfold Is01Matrix
  intro i j
  have hij : A i j = (0 : α) ∨ A i j = (1 : α) := h i j
  cases hij with
  | inl h0 =>
    left
    exact h0
  | inr h1 =>
    right
    exact h1