import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open scoped BigOperators

theorem problem_359330 {n : ℕ} (a : Fin n → ℝ)
  (h : ∀ i, 0 ≤ a i ∧ a i < 1) :
  (∏ i, (1 - a i)) ≥ (1 - ∑ i, a i) := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have h_ih : (∏ i : Fin k, (1 - a i.castSucc)) ≥ 1 - ∑ i : Fin k, a i.castSucc :=
      ih (fun i => a i.castSucc) (fun i => h i.castSucc)
    have h_last : 0 ≤ a (Fin.last k) ∧ a (Fin.last k) < 1 := h (Fin.last k)
    have h_one_sub_nonneg : 0 ≤ 1 - a (Fin.last k) := by linarith [h_last.2]
    have h_mul : (∏ i : Fin k, (1 - a i.castSucc)) * (1 - a (Fin.last k)) ≥
        (1 - ∑ i : Fin k, a i.castSucc) * (1 - a (Fin.last k)) :=
      mul_le_mul_of_nonneg_right h_ih h_one_sub_nonneg
    have h_sum_nonneg : 0 ≤ ∑ i : Fin k, a i.castSucc :=
      Finset.sum_nonneg (fun i _ => (h i.castSucc).1)
    have h_prod_nonneg : 0 ≤ (∑ i : Fin k, a i.castSucc) * a (Fin.last k) :=
      mul_nonneg h_sum_nonneg h_last.1
    have h_alg : (1 - ∑ i : Fin k, a i.castSucc) * (1 - a (Fin.last k)) =
        1 - ((∑ i : Fin k, a i.castSucc) + a (Fin.last k)) +
        (∑ i : Fin k, a i.castSucc) * a (Fin.last k) := by
      ring
    linarith