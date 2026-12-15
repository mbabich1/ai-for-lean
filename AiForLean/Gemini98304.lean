import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

theorem problem_258095 :
  (∀ m₁ m₂ p₁ p₂ : Nat,
      Nat.min (m₁ + m₂) (p₁ + p₂) ≥ Nat.min m₁ p₁ + Nat.min m₂ p₂) ∨
  (∃ m₁ m₂ p₁ p₂ : Nat,
      Nat.min (m₁ + m₂) (p₁ + p₂) < Nat.min m₁ p₁ + Nat.min m₂ p₂) := by
  left
  intro m₁ m₂ p₁ p₂
  have h_min_left (a b : Nat) : Nat.min a b ≤ a := by
    unfold Nat.min
    by_cases h : a ≤ b
    · rw [if_pos h]
      exact Nat.le_refl a
    · rw [if_neg h]
      rcases Nat.le_total a b with h_le | h_ge
      · exact False.elim (h h_le)
      · exact h_ge
  have h_min_right (a b : Nat) : Nat.min a b ≤ b := by
    unfold Nat.min
    by_cases h : a ≤ b
    · rw [if_pos h]
      exact h
    · rw [if_neg h]
      exact Nat.le_refl b
  have h_le_min {c a b : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ Nat.min a b := by
    unfold Nat.min
    by_cases h : a ≤ b
    · rw [if_pos h]
      exact ha
    · rw [if_neg h]
      exact hb
  have hm₁ : Nat.min m₁ p₁ ≤ m₁ := h_min_left m₁ p₁
  have hm₂ : Nat.min m₂ p₂ ≤ m₂ := h_min_left m₂ p₂
  have hm_sum : Nat.min m₁ p₁ + Nat.min m₂ p₂ ≤ m₁ + m₂ :=
    Nat.add_le_add hm₁ hm₂
  have hp₁ : Nat.min m₁ p₁ ≤ p₁ := h_min_right m₁ p₁
  have hp₂ : Nat.min m₂ p₂ ≤ p₂ := h_min_right m₂ p₂
  have hp_sum : Nat.min m₁ p₁ + Nat.min m₂ p₂ ≤ p₁ + p₂ :=
    Nat.add_le_add hp₁ hp₂
  exact h_le_min hm_sum hp_sum