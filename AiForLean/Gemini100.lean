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

/-- python afl/load_data.py lean.jsonl -n 100 -p main_prompt.md --/

noncomputable -- section
def f : ℝ × ℝ → ℝ
| (x, y) =>
    if h : x ^ 2 + y ^ 2 = 0 then
      (1 : ℝ)
    else
      x / Real.sqrt (x ^ 2 + y ^ 2)
theorem problem_180949 : ¬ContinuousAt f (0, 0) := by
  intro hc
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc 1 (by norm_num)
  have hdist : dist ((0 : ℝ), δ / 2) (0, 0) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_self]
      exact hδ
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
  have hne : (0 : ℝ) ^ 2 + (δ / 2) ^ 2 ≠ 0 := by
    intro hzero
    nlinarith
  have hfa : f (0, δ / 2) = 0 := by
    simp only [f]
    rw [dif_neg hne]
    exact zero_div _
  have hf0 : f (0, 0) = 1 := by
    simp only [f]
    have h0 : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [dif_pos h0]
  have hlt : dist (f (0, δ / 2)) (f (0, 0)) < 1 := h hdist
  rw [hfa, hf0, Real.dist_eq] at hlt
  norm_num at hlt
