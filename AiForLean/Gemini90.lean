import Mathlib
import Aesop
import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Classical
open Real
open Topology

/--
Command:
python afl/load_data.py lean.jsonl -n 90 -p main_prompt.md
-/

noncomputable section
def f : ℝ × ℝ → ℝ
| (x, y) =>
    if h : x ^ 2 + y ^ 2 = 0 then
      (1 : ℝ)
    else
      x / Real.sqrt (x ^ 2 + y ^ 2)

theorem problem_180949 : ¬ContinuousAt f (0, 0) := by
  intro h
  rw [Metric.continuousAt_iff] at h
  obtain ⟨δ, hδ_pos, hδ⟩ := h 1 zero_lt_one
  have hdist : dist ((0 : ℝ), δ / 2) ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos (by linarith : (0 : ℝ) < δ / 2)]
    exact max_lt hδ_pos (by linarith)
  have hlt : dist (f (0, δ / 2)) (f (0, 0)) < 1 := hδ hdist
  have hf0 : f (0, 0) = 1 := by
    rw [f]
    have h0 : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [dif_pos h0]
  have hfa : f (0, δ / 2) = 0 := by
    rw [f]
    have hpos : (0 : ℝ) < (0 : ℝ) ^ 2 + (δ / 2) ^ 2 := by nlinarith
    have hne : (0 : ℝ) ^ 2 + (δ / 2) ^ 2 ≠ 0 := ne_of_gt hpos
    rw [dif_neg hne]
    exact zero_div _
  rw [hfa, hf0, Real.dist_eq] at hlt
  norm_num at hlt
