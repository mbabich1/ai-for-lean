import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

/--
Command:
python afl/load_data.py lean.jsonl -n 25 -p main_prompt.md
-/

theorem problem_125924 : ∀ x : ℝ, x > 0 → Real.exp x - Real.sin x - 1 / (1 + x) ^ 2 > 0 := by
  intro x hx
  have hexp : x + 1 < Real.exp x := Real.add_one_lt_exp (ne_of_gt hx)
  have hsin : Real.sin x < x := Real.sin_lt hx
  have hsq : 1 < (1 + x) ^ 2 := by nlinarith
  have hsq_pos : 0 < (1 + x) ^ 2 := by linarith
  have hdiv : 1 / (1 + x) ^ 2 < 1 := (div_lt_one hsq_pos).mpr hsq
  linarith
