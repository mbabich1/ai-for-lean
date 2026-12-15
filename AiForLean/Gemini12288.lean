import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def IsPrime (p : ℕ) : Prop :=
  (2 ≤ p) ∧ ∀ d : ℕ, d ∣ p → d = 1 ∨ d = p
theorem problem_152793 {p : ℕ} (hp : IsPrime p) (hgt : 3 < p) :
  ∀ x : ℤ, (x ^ 4 + 1) ∣ (x ^ (p ^ 2 - 1) - 1) := by
  intro x
  have h2 : ¬ (2 ∣ p) := by
    intro hdiv
    rcases hp.2 2 hdiv with h1 | h2
    · omega
    · omega
  have hodd : p % 2 = 1 := by
    by_contra h
    have h0 : p % 2 = 0 := by omega
    exact h2 (Nat.dvd_of_mod_eq_zero h0)
  have h8 : ∃ m : ℕ, p ^ 2 - 1 = 8 * m := by
    set k := p / 2
    have hpk : p = 2 * k + 1 := by omega
    rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨2 * q ^ 2 + q, ?_⟩
      have hpq : p = 4 * q + 1 := by omega
      rw [hpq]
      have hsq : (4 * q + 1) ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by ring
      rw [hsq, Nat.add_sub_cancel]
    · refine ⟨2 * q ^ 2 + 3 * q + 1, ?_⟩
      have hpq : p = 4 * q + 3 := by omega
      rw [hpq]
      have hsq : (4 * q + 3) ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by ring
      rw [hsq, Nat.add_sub_cancel]
  have hdiv4 : (x ^ 4 + 1) ∣ (x ^ 8 - 1) := by
    refine ⟨x ^ 4 - 1, ?_⟩
    ring
  have hdiv8 : ∀ m : ℕ, (x ^ 8 - 1) ∣ (x ^ (8 * m) - 1) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rcases ih with ⟨c, hc⟩
      refine ⟨c * x ^ 8 + 1, ?_⟩
      have hpow : x ^ (8 * (m + 1)) = x ^ (8 * m) * x ^ 8 := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
      rw [hpow]
      linear_combination x ^ 8 * hc
  obtain ⟨m, hm⟩ := h8
  rw [hm]
  exact dvd_trans hdiv4 (hdiv8 m)