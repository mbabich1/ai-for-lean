import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/--
Command:
python afl/load_data.py lean.jsonl -n 60 -p main_prompt.md
-/

theorem problem_237483 : ∃ f : ℕ → ℕ, ∀ n : ℕ, f n = n := by
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ prev => prev + 1)
  refine ⟨f, ?_⟩
  intro n
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    calc
      f (k + 1) = f k + 1 := rfl
      _ = k + 1 := by rw [ih]
