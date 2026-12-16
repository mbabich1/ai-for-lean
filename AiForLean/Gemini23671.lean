import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

theorem problem_250956 {a b c : Nat} (h : a ^ 2 + b ^ 2 = c ^ 2) : c ≥ a ∧ c ≥ b := by
  have le_of_sq_le_sq : ∀ x y : Nat, x ^ 2 ≤ y ^ 2 → x ≤ y := by
    intro x y hsq
    rcases Nat.lt_or_ge y x with hlt | hle
    · have hsucc : y + 1 ≤ x := hlt
      have hmul : (y + 1) * (y + 1) ≤ x * x := Nat.mul_le_mul hsucc hsucc
      have hexpand : (y + 1) * (y + 1) = y ^ 2 + 2 * y + 1 := by ring
      have hxsq : x * x = x ^ 2 := by ring
      rw [hexpand, hxsq] at hmul
      have hle_mid : y ^ 2 ≤ y ^ 2 + 2 * y := Nat.le_add_right (y ^ 2) (2 * y)
      have hstrict : y ^ 2 < y ^ 2 + 2 * y + 1 :=
        Nat.lt_of_le_of_lt hle_mid (Nat.lt_succ_self (y ^ 2 + 2 * y))
      have hlt_sq : y ^ 2 < x ^ 2 := Nat.lt_of_lt_of_le hstrict hmul
      have hcontra : y ^ 2 < y ^ 2 := Nat.lt_of_lt_of_le hlt_sq hsq
      exact False.elim (Nat.lt_irrefl (y ^ 2) hcontra)
    · exact hle
  have ha_sq : a ^ 2 ≤ c ^ 2 := by
    rw [← h]
    exact Nat.le_add_right (a ^ 2) (b ^ 2)
  have hb_sq : b ^ 2 ≤ c ^ 2 := by
    rw [← h]
    exact Nat.le_add_left (b ^ 2) (a ^ 2)
  constructor
  · exact le_of_sq_le_sq a c ha_sq
  · exact le_of_sq_le_sq b c hb_sq