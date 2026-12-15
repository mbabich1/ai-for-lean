import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Interval
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Finset

theorem problem_143343 (n : ℕ) (hn : 0 < n) :
  ((Finset.Icc 1 n).prod fun i : ℕ => (1 : ℝ) + (1 / ((i : ℝ) ^ 3))) < (3 : ℝ) := by
  have h_bound : ∀ k : ℕ, 0 < k →
      ((Finset.Icc 1 k).prod fun i : ℕ => (1 : ℝ) + (1 / ((i : ℝ) ^ 3))) ≤ 3 - 1 / (k : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp
        norm_num
      | succ r =>
        rw [Finset.prod_Icc_succ_top (by omega)]
        calc
          ((Finset.Icc 1 (r + 1)).prod fun i : ℕ => (1 : ℝ) + (1 / ((i : ℝ) ^ 3))) *
              ((1 : ℝ) + (1 / (((r + 1 + 1 : ℕ) : ℝ) ^ 3)))
            ≤ (3 - 1 / ((r + 1 : ℕ) : ℝ)) *
                ((1 : ℝ) + (1 / (((r + 1 + 1 : ℕ) : ℝ) ^ 3))) := by
              apply mul_le_mul_of_nonneg_right (ih (Nat.succ_pos r))
              positivity
          _ ≤ 3 - 1 / ((r + 1 + 1 : ℕ) : ℝ) := by
              push_cast
              have h1 : (r : ℝ) + 1 ≠ 0 := by positivity
              have h2 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
              have hdiff : (3 - 1 / ((r : ℝ) + 1 + 1)) -
                  (3 - 1 / ((r : ℝ) + 1)) * (1 + 1 / ((r : ℝ) + 1 + 1) ^ 3) =
                  ((r : ℝ) ^ 2 + (r : ℝ) + 2) / (((r : ℝ) + 1) * ((r : ℝ) + 1 + 1) ^ 3) := by
                field_simp
                ring
              have hpos : 0 ≤ ((r : ℝ) ^ 2 + (r : ℝ) + 2) /
                  (((r : ℝ) + 1) * ((r : ℝ) + 1 + 1) ^ 3) := by
                positivity
              linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_lt : 3 - 1 / (n : ℝ) < 3 := by
    linarith [div_pos zero_lt_one hn_pos]
  exact lt_of_le_of_lt (h_bound n hn) h_lt