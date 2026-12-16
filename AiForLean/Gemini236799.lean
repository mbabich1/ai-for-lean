import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open scoped BigOperators

theorem problem_123729 {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
  (∑ i, a i * b i) ^ 2 ≤ (∑ j, a j ^ 2) * (∑ k, b k ^ 2) := by
  -- We prove the Cauchy-Schwarz inequality via Lagrange's identity:
  -- ∑_j ∑_k (a_j b_k - a_k b_j)^2 = 2 * ((∑_j a_j^2) * (∑_k b_k^2) - (∑_i a_i b_i)^2) ≥ 0.
  have h_nonneg : 0 ≤ ∑ j : ι, ∑ k : ι, (a j * b k - a k * b j) ^ 2 := by
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro k _
    exact sq_nonneg _
  have h_expand :
      ∑ j : ι, ∑ k : ι, (a j * b k - a k * b j) ^ 2 =
        2 * ((∑ j : ι, a j ^ 2) * (∑ k : ι, b k ^ 2) - (∑ i : ι, a i * b i) ^ 2) := by
    have h1 : ∀ j k : ι,
        (a j * b k - a k * b j) ^ 2 =
          a j ^ 2 * b k ^ 2 + a k ^ 2 * b j ^ 2 - 2 * ((a j * b j) * (a k * b k)) := by
      intro j k
      ring
    have h_term1 :
        ∑ j : ι, ∑ k : ι, a j ^ 2 * b k ^ 2 = (∑ j : ι, a j ^ 2) * (∑ k : ι, b k ^ 2) := by
      calc
        ∑ j : ι, ∑ k : ι, a j ^ 2 * b k ^ 2
            = ∑ j : ι, a j ^ 2 * ∑ k : ι, b k ^ 2 := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
        _ = (∑ j : ι, a j ^ 2) * ∑ k : ι, b k ^ 2 := by
              rw [Finset.sum_mul]
    have h_term2 :
        ∑ j : ι, ∑ k : ι, a k ^ 2 * b j ^ 2 = (∑ j : ι, a j ^ 2) * (∑ k : ι, b k ^ 2) := by
      rw [Finset.sum_comm]
      exact h_term1
    have h_term3 :
        ∑ j : ι, ∑ k : ι, 2 * ((a j * b j) * (a k * b k)) = 2 * (∑ i : ι, a i * b i) ^ 2 := by
      calc
        ∑ j : ι, ∑ k : ι, 2 * ((a j * b j) * (a k * b k))
            = ∑ j : ι, 2 * ∑ k : ι, (a j * b j) * (a k * b k) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
        _ = 2 * ∑ j : ι, ∑ k : ι, (a j * b j) * (a k * b k) := by
              rw [Finset.mul_sum]
        _ = 2 * ∑ j : ι, (a j * b j) * ∑ k : ι, a k * b k := by
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
        _ = 2 * ((∑ j : ι, a j * b j) * ∑ k : ι, a k * b k) := by
              rw [Finset.sum_mul]
        _ = 2 * (∑ i : ι, a i * b i) ^ 2 := by
              rw [sq]
    calc
      ∑ j : ι, ∑ k : ι, (a j * b k - a k * b j) ^ 2
          = ∑ j : ι, ∑ k : ι,
              (a j ^ 2 * b k ^ 2 + a k ^ 2 * b j ^ 2 - 2 * ((a j * b j) * (a k * b k))) := by
            simp_rw [h1]
      _ = (∑ j : ι, ∑ k : ι, a j ^ 2 * b k ^ 2) +
            (∑ j : ι, ∑ k : ι, a k ^ 2 * b j ^ 2) -
            (∑ j : ι, ∑ k : ι, 2 * ((a j * b j) * (a k * b k))) := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ j : ι, a j ^ 2) * (∑ k : ι, b k ^ 2) +
            (∑ j : ι, a j ^ 2) * (∑ k : ι, b k ^ 2) -
            2 * (∑ i : ι, a i * b i) ^ 2 := by
            rw [h_term1, h_term2, h_term3]
      _ = 2 * ((∑ j : ι, a j ^ 2) * (∑ k : ι, b k ^ 2) - (∑ i : ι, a i * b i) ^ 2) := by
            ring
  linarith