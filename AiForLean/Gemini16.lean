import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

/--
Command:
python afl/load_data.py lean.jsonl -n 16 -p main_prompt.md
-/

theorem problem_208384 :
  Summable (fun n : ℕ => (4 : ℝ) ^ n / ((Nat.factorial n : ℝ) + (3 : ℝ) ^ n)) := by
  have h_bound : ∀ k : ℕ,
      (4 : ℝ) ^ (k + 8) / (Nat.factorial (k + 8) : ℝ) ≤
        ((4 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have h_step : (4 : ℝ) ^ (k + 1 + 8) / (Nat.factorial (k + 1 + 8) : ℝ) =
          (4 / (k + 9 : ℝ)) * ((4 : ℝ) ^ (k + 8) / (Nat.factorial (k + 8) : ℝ)) := by
        have h_eq : k + 1 + 8 = (k + 8) + 1 := by ring
        have h_fact : (Nat.factorial (k + 1 + 8) : ℝ) =
            (k + 9 : ℝ) * (Nat.factorial (k + 8) : ℝ) := by
          rw [h_eq, Nat.factorial_succ]
          push_cast
          ring
        have h_pow : (4 : ℝ) ^ (k + 1 + 8) = 4 * (4 : ℝ) ^ (k + 8) := by
          rw [h_eq, pow_succ]
          ring
        rw [h_fact, h_pow]
        exact mul_div_mul_comm _ _ _ _
      have h_ratio : (4 : ℝ) / (k + 9 : ℝ) ≤ 1 / 2 := by
        calc (4 : ℝ) / (k + 9 : ℝ)
            ≤ 4 / 8 := by
              apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              linarith
          _ = 1 / 2 := by norm_num
      calc (4 : ℝ) ^ (k + 1 + 8) / (Nat.factorial (k + 1 + 8) : ℝ)
          = (4 / (k + 9 : ℝ)) * ((4 : ℝ) ^ (k + 8) / (Nat.factorial (k + 8) : ℝ)) := h_step
        _ ≤ (1 / 2 : ℝ) * (((4 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ)) * (1 / 2 : ℝ) ^ k) := by
            apply mul_le_mul h_ratio ih
            · exact div_nonneg (by positivity) (Nat.cast_nonneg _)
            · norm_num
        _ = ((4 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]
            ring
  rw [← summable_nat_add_iff 8]
  have h_geom_base : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h_geom : Summable (fun k : ℕ => ((4 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ)) * (1 / 2 : ℝ) ^ k) :=
    h_geom_base.mul_left _
  refine Summable.of_nonneg_of_le ?_ ?_ h_geom
  · intro k
    exact div_nonneg (by positivity) (add_nonneg (Nat.cast_nonneg _) (by positivity))
  · intro k
    calc (4 : ℝ) ^ (k + 8) / ((Nat.factorial (k + 8) : ℝ) + (3 : ℝ) ^ (k + 8))
        ≤ (4 : ℝ) ^ (k + 8) / (Nat.factorial (k + 8) : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
          have h3 : (0 : ℝ) ≤ (3 : ℝ)
