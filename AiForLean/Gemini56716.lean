import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def F : ℕ → ℤ
| 0        => 0
| 1        => 1
| 2        => 4
| n + 3    => 3 * (F (n + 2) - F (n + 1)) + F n
theorem problem_12306 (n : ℕ) : F n = (n : ℤ) * n := by
  have h : ∀ k : ℕ,
      F k = (k : ℤ) * (k : ℤ) ∧
      F (k + 1) = ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) ∧
      F (k + 2) = ((k + 2 : ℕ) : ℤ) * ((k + 2 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · norm_num [F]
      · norm_num [F]
      · norm_num [F]
    | succ m ih =>
      rcases ih with ⟨hm0, hm1, hm2⟩
      refine ⟨hm1, hm2, ?_⟩
      change F (m + 3) = ((m + 3 : ℕ) : ℤ) * ((m + 3 : ℕ) : ℤ)
      calc
        F (m + 3) = 3 * (F (m + 2) - F (m + 1)) + F m := by simp only [F]
        _ = 3 * (((m + 2 : ℕ) : ℤ) * ((m + 2 : ℕ) : ℤ) -
                 ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) +
            (m : ℤ) * (m : ℤ) := by rw [hm2, hm1, hm0]
        _ = ((m + 3 : ℕ) : ℤ) * ((m + 3 : ℕ) : ℤ) := by
            push_cast
            ring
  exact (h n).1