import Mathlib
import Aesop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

/--
Command:
python afl/load_data.py lean.jsonl -n 35 -p main_prompt.md
-/

theorem problem_451083 {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h_sum : A + B + C = Real.pi) :
    Real.cos A + Real.cos B + Real.cos C ≤ (3 / 2 : ℝ) := by
  set x : ℝ := (A + B) / 2
  set y : ℝ := (A - B) / 2
  have hA_eq : A = x + y := by
    dsimp [x, y]
    ring
  have hB_eq : B = x - y := by
    dsimp [x, y]
    ring
  have hC_eq : C = Real.pi - (x + x) := by
    dsimp [x]
    linarith
  have h_cosA : Real.cos A = Real.cos x * Real.cos y - Real.sin x * Real.sin y := by
    rw [hA_eq, Real.cos_add]
  have h_cosB : Real.cos B = Real.cos x * Real.cos y + Real.sin x * Real.sin y := by
    rw [hB_eq, Real.cos_sub]
  have h_cosC : Real.cos C = 1 - 2 * Real.cos x ^ 2 := by
    rw [hC_eq, Real.cos_pi_sub, Real.cos_add]
    have hx : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    linear_combination hx
  have hy : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  have h_diff :
      (3 / 2 : ℝ) - (Real.cos A + Real.cos B + Real.cos C) =
        2 * (Real.cos x - (1 / 2 : ℝ) * Real.cos y) ^ 2 + (1 / 2 : ℝ) * Real.sin y ^ 2 := by
    rw [h_cosA, h_cosB, h_cosC]
    linear_combination -(1 / 2 : ℝ) * hy
  have h_sq1 : 0 ≤ (Real.cos x - (1 / 2 : ℝ) * Real.cos y) ^ 2 := sq_nonneg _
  have h_sq2 : 0 ≤ Real.sin y ^ 2 := sq_nonneg _
  linarith
