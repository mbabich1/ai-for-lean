import Mathlib
import Aesop
import Mathlib.Data.Matrix.Basic
-- import Mathlib.Data.Matrix.Notation
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Matrix

theorem problem_170677
  {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
  [DecidableEq m] [DecidableEq k] [DecidableEq n]
  {α : Type*} [CommSemiring α]
  (X : Matrix m k α) (W : Matrix k n α) (e : Matrix m n α) :
  ((X * W) + e) * ((X * W) + e)ᵀ =
    X * W * Wᵀ * Xᵀ + (X * W) * eᵀ + e * (X * W)ᵀ + e * eᵀ := by
  -- Step 1: Linearity of matrix transpose over addition
  have h_trans_add : ((X * W) + e)ᵀ = (X * W)ᵀ + eᵀ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply]

  -- Step 2: Left distributivity of matrix multiplication over addition
  have h_mul_add (A : Matrix m n α) (B C : Matrix n m α) :
      A * (B + C) = A * B + A * C := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

  -- Step 3: Right distributivity of matrix multiplication over addition
  have h_add_mul (A B : Matrix m n α) (C : Matrix n m α) :
      (A + B) * C = A * C + B * C := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

  -- Step 4: Transpose of a matrix product reverses multiplication order (using commutativity of α)
  have h_trans_mul : (X * W)ᵀ = Wᵀ * Xᵀ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact mul_comm (X j r) (W r i)

  -- Step 5: Associativity of matrix multiplication for (X * W) * (Wᵀ * Xᵀ)
  have h_mul_assoc : (X * W) * (Wᵀ * Xᵀ) = X * W * Wᵀ * Xᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    have h_inner :
        ∀ r : n,
          (∑ p : k, ∑ q : k, X i p * (W p r * (Wᵀ r q * Xᵀ q j))) =
            ∑ q : k, ∑ p : k, X i p * (W p r * (Wᵀ r q * Xᵀ q j)) :=
      fun _ => Finset.sum_comm
    simp_rw [h_inner]
    rw [Finset.sum_comm]

  -- Combine Steps 4 and 5 for the leading quadratic term
  have h_quad_term : (X * W) * (X * W)ᵀ = X * W * Wᵀ * Xᵀ := by
    rw [h_trans_mul, h_mul_assoc]

  -- Main algebraic expansion
  calc
    ((X * W) + e) * ((X * W) + e)ᵀ
      = ((X * W) + e) * ((X * W)ᵀ + eᵀ) := by
          rw [h_trans_add]
    _ = ((X * W) + e) * (X * W)ᵀ + ((X * W) + e) * eᵀ := by
          rw [h_mul_add]
    _ = ((X * W) * (X * W)ᵀ + e * (X * W)ᵀ) + ((X * W) * eᵀ + e * eᵀ) := by
          rw [h_add_mul (X * W) e (X * W)ᵀ, h_add_mul (X * W) e eᵀ]
    _ = (X * W * Wᵀ * Xᵀ + e * (X * W)ᵀ) + ((X * W) * eᵀ + e * eᵀ) := by
          rw [h_quad_term]
    _ = X * W * Wᵀ * Xᵀ + (e * (X * W)ᵀ + ((X * W) * eᵀ + e * eᵀ)) := by
          rw [add_assoc]
    _ = X * W * Wᵀ * Xᵀ + ((e * (X * W)ᵀ + (X * W) * eᵀ) + e * eᵀ) := by
          rw [← add_assoc (e * (X * W)ᵀ)]
    _ = X * W * Wᵀ * Xᵀ + (((X * W) * eᵀ + e * (X * W)ᵀ) + e * eᵀ) := by
          rw [add_comm (e * (X * W)ᵀ) ((X * W) * eᵀ)]
    _ = X * W * Wᵀ * Xᵀ + (X * W) * eᵀ + e * (X * W)ᵀ + e * eᵀ := by
          rw [← add_assoc (X * W * Wᵀ * Xᵀ), ← add_assoc (X * W * Wᵀ * Xᵀ)]
