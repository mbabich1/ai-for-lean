import Mathlib
import Aesop
import Mathlib.Analysis.SpecialFunctions.Sqrt
-- import Mathlib.Topology.Instances.Real
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real
open Filter

/--
Command:
python afl/load_data.py lean.jsonl -n 290 -p main_prompt.md
--/

noncomputable def x : ℕ → ℝ
| 0 => Real.sqrt (2 : ℝ)
| Nat.succ n => Real.sqrt (x n + 2)
theorem problem_77547 :
  (∃ B : ℝ, ∀ n : ℕ, |x n| ≤ B) ∧ Tendsto x atTop (𝓝 (2 : ℝ)) := by
  have h_bounds : ∀ n : ℕ, 0 ≤ x n ∧ x n ≤ 2 := by
    intro n
    induction n with
    | zero =>
      simp only [x]
      have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      exact ⟨h0, by nlinarith⟩
    | succ n ih =>
      simp only [x]
      have h_add : 0 ≤ x n + 2 := by linarith [ih.1]
      have h0 : 0 ≤ Real.sqrt (x n + 2) := Real.sqrt_nonneg (x n + 2)
      have hsq : (Real.sqrt (x n + 2)) ^ 2 = x n + 2 := Real.sq_sqrt h_add
      exact ⟨h0, by nlinarith [ih.2]⟩
  have h_step : ∀ n : ℕ, 2 - x (n + 1) ≤ (2 - x n) / 2 := by
    intro n
    have h_add : 0 ≤ x n + 2 := by linarith [(h_bounds n).1]
    have hsq : (x (n + 1)) ^ 2 = x n + 2 := by
      simpa [x] using Real.sq_sqrt h_add
    have h_nonneg : 0 ≤ x (n + 1) := (h_bounds (n + 1)).1
    have h_le : x (n + 1) ≤ 2 := (h_bounds (n + 1)).2
    nlinarith
  have h_decay : ∀ n : ℕ, 2 - x n ≤ 2 / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, div_one]
      linarith [(h_bounds 0).1]
    | succ n ih =>
      have h1 : 2 - x (n + 1) ≤ (2 - x n) / 2 := h_step n
      have h2 : (2 - x n) / 2 ≤ (2 / (2 : ℝ) ^ n) / 2 := by linarith
      have h3 : (2 / (2 : ℝ) ^ n) / 2 = 2 / (2 : ℝ) ^ (n + 1) := by
        rw [div_div]
        congr 1
        ring
      linarith
  have h_pow_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  constructor
  · refine ⟨2, fun n => ?_⟩
    rw [abs_le]
    exact ⟨by linarith [(h_bounds n).1], (h_bounds n).2⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith [(h_bounds n).2])]
    have h_n_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h_pow_gt : 2 / ε < (2 : ℝ) ^ n := by
      linarith [h_pow_ge n]
    have h_pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h_pow_pos
    have h_eq1 : (2 / ε) * ε = 2 := by field_simp [hε_ne]
    have h_eq2 : (2 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = 2 := by field_simp [hpow_ne]
    have h_2lt : 2 < (2 : ℝ) ^ n * ε := by nlinarith
    have h_div_lt : 2 / (2 : ℝ) ^ n < ε := by nlinarith
    linarith [h_decay n]
