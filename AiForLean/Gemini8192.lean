import Mathlib
import Aesop
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open scoped BigOperators

theorem problem_182776 {n s : ℕ}
  {v : Fin s → (Fin n → ℝ) → ℝ}
  {p : Fin s → ℝ}
  (hp_nonneg : ∀ i, 0 ≤ p i)
  (hp_sum    : (∑ i, p i) = 1)
  (hv        : ∀ i, ConvexOn ℝ (Set.univ) (v i))
  : ConvexOn ℝ (Set.univ) (fun x => ∑ i, p i * v i x) := by
  constructor
  · exact convex_univ
  · intro x hx y hy a b ha hb hab
    have h_term : ∀ i : Fin s,
        p i * v i (a • x + b • y) ≤ p i * (a * v i x + b * v i y) := by
      intro i
      have hvi := (hv i).2 hx hy ha hb hab
      simp only [smul_eq_mul] at hvi
      exact mul_le_mul_of_nonneg_left hvi (hp_nonneg i)
    calc
      ∑ i, p i * v i (a • x + b • y)
        ≤ ∑ i, p i * (a * v i x + b * v i y) := by
          exact Finset.sum_le_sum (fun i _ => h_term i)
      _ = ∑ i, (a * (p i * v i x) + b * (p i * v i y)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (∑ i, a * (p i * v i x)) + (∑ i, b * (p i * v i y)) := by
          rw [Finset.sum_add_distrib]
      _ = a * (∑ i, p i * v i x) + b * (∑ i, p i * v i y) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = a • (∑ i, p i * v i x) + b • (∑ i, p i * v i y) := by
          simp only [smul_eq_mul]