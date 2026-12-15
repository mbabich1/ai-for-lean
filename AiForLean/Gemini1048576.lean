import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def IsPrime (p : ℕ) : Prop :=
  p ≥ 2 ∧ ∀ a b : ℕ, p = a * b → a = 1 ∨ b = 1
theorem problem_498793 {n p : ℕ}
  (hn : 0 < n)
  (hp : IsPrime p)
  (h_not_dvd : ¬ p ∣ Nat.factorial (3 * n))
  (h_dvd_sum : p ∣ Nat.factorial (3 * n + 1) + Nat.factorial (3 * n + 2))
  : 3 ∣ p - 1 := by
  have hprime : Nat.Prime p := by
    refine ⟨?_, fun a b hab => ?_⟩
    · rw [Nat.isUnit_iff]
      have := hp.1
      omega
    · simp only [Nat.isUnit_iff]
      exact hp.2 a b hab
  have h_gt : 3 * n < p := by
    by_contra h
    have hle : p ≤ 3 * n := by omega
    have hpos : 0 < p := by
      have := hp.1
      omega
    exact h_not_dvd (Nat.dvd_factorial hpos hle)
  have h_fact : Nat.factorial (3 * n + 1) + Nat.factorial (3 * n + 2) =
      Nat.factorial (3 * n) * (3 * n + 1) * (3 * (n + 1)) := by
    have h1 : Nat.factorial (3 * n + 1) = (3 * n + 1) * Nat.factorial (3 * n) :=
      Nat.factorial_succ (3 * n)
    have h2 : Nat.factorial (3 * n + 2) = (3 * n + 2) * Nat.factorial (3 * n + 1) :=
      Nat.factorial_succ (3 * n + 1)
    rw [h2, h1]
    ring
  rw [h_fact] at h_dvd_sum
  have h_not_dvd_3 : ¬ p ∣ 3 := by
    intro h
    have hle : p ≤ 3 := Nat.le_of_dvd (by omega) h
    omega
  have h_not_dvd_n1 : ¬ p ∣ n + 1 := by
    intro h
    have hle : p ≤ n + 1 := Nat.le_of_dvd (by omega) h
    omega
  have h_not_dvd_rhs : ¬ p ∣ 3 * (n + 1) := by
    intro h
    rcases hprime.dvd_mul.mp h with h3 | hn1
    · exact h_not_dvd_3 h3
    · exact h_not_dvd_n1 hn1
  have h_dvd_lhs : p ∣ Nat.factorial (3 * n) * (3 * n + 1) := by
    rcases hprime.dvd_mul.mp h_dvd_sum with hlhs | hrhs
    · exact hlhs
    · exact absurd hrhs h_not_dvd_rhs
  have h_dvd_3n1 : p ∣ 3 * n + 1 := by
    rcases hprime.dvd_mul.mp h_dvd_lhs with hfac | h3n1
    · exact absurd hfac h_not_dvd
    · exact h3n1
  have h_le : p ≤ 3 * n + 1 := Nat.le_of_dvd (by omega) h_dvd_3n1
  refine ⟨n, ?_⟩
  omega