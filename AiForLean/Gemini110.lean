import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/--
Command:
python afl/load_data.py lean.jsonl -n 110 -p main_prompt.md
--/

def a : ℕ → ℕ
| 0       => 0
| 1       => 1
| (n + 2) => a (n + 1) + 2 * a n

theorem problem_508168 (n : ℕ) (h : 3 ∣ n) : 3 ∣ a n := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero =>
    simp [a]
  | succ k ih =>
    have hstep : a (3 * k + 3) = 3 * a (3 * k + 1) + 2 * a (3 * k) := by
      have h1 : a (3 * k + 3) = a (3 * k + 2) + 2 * a (3 * k + 1) := by
        conv_lhs =>
          rw [show 3 * k + 3 = (3 * k + 1) + 2 by ring]
          unfold a
        rfl
      have h2 : a (3 * k + 2) = a (3 * k + 1) + 2 * a (3 * k) := by
        conv_lhs => unfold a
        rfl
      rw [h1, h2]
      ring
    have hmul : 3 * (k + 1) = 3 * k + 3 := by ring
    rw [hmul, hstep]
    rcases ih with ⟨c, hc⟩
    refine ⟨a (3 * k + 1) + 2 * c, ?_⟩
    rw [hc]
    ring
