import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/--
Command:
python afl/load_data.py lean.jsonl -n 16 -p main_prompt.md
-/

def Composite (n : Nat) : Prop :=
  ∃ a b : Nat, 1 < a ∧ 1 < b ∧ a * b = n
theorem problem_365244 (x : Nat) (hcomp : Composite (x ^ 2 + x + 1)) :
    ∃ n : Nat, n ≠ x ∧ (n ^ 2 + n + 1) ∣ (x ^ 2 + x + 1) := by
  refine ⟨0, ?_, ?_⟩
  · intro hx
    rcases hcomp with ⟨a, b, ha, hb, hab⟩
    rw [← hx] at hab
    have h1 : 0 ^ 2 + 0 + 1 = 1 := rfl
    rw [h1] at hab
    have h4 : 2 * 2 ≤ a * b := Nat.mul_le_mul ha hb
    rw [hab] at h4
    exact absurd h4 (by decide)
  · refine ⟨x ^ 2 + x + 1, ?_⟩
    have h1 : 0 ^ 2 + 0 + 1 = 1 := rfl
    rw [h1, Nat.one_mul]
