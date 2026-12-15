import Mathlib
import Aesop
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Matrix

/--
Command:
python afl/load_data.py lean.jsonl -n 1 -p main_prompt.md
-/

theorem problem_67761 {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (A Sigma : Matrix n n ℝ)
    (hA_symm : Aᵀ = A) (hSigma_symm : Sigmaᵀ = Sigma)
    (h_comm : A * Sigma = Sigma * A) :
    ((1 - (2 * t) • (A * Sigma))⁻¹ * Sigma)ᵀ =
    ((1 - (2 * t) • (A * Sigma))⁻¹ * Sigma) := by
  set M : Matrix n n ℝ := 1 - (2 * t) • (A * Sigma)
  have hM_symm : Mᵀ = M := by
    calc Mᵀ
        = (1 - (2 * t) • (A * Sigma))ᵀ := rfl
      _ = 1ᵀ - ((2 * t) • (A * Sigma))ᵀ := by rw [Matrix.transpose_sub]
      _ = 1 - (2 * t) • (A * Sigma)ᵀ := by rw [Matrix.transpose_one, Matrix.transpose_smul]
      _ = 1 - (2 * t) • (Sigmaᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
      _ = 1 - (2 * t) • (Sigma * A) := by rw [hA_symm, hSigma_symm]
      _ = 1 - (2 * t) • (A * Sigma) := by rw [← h_comm]
      _ = M := rfl
  have hM_comm : M * Sigma = Sigma * M := by
    calc M * Sigma
        = (1 - (2 * t) • (A * Sigma)) * Sigma := rfl
      _ = 1 * Sigma - ((2 * t) • (A * Sigma)) * Sigma := by rw [sub_mul]
      _ = Sigma - (2 * t) • ((A * Sigma) * Sigma) := by rw [one_mul, smul_mul_assoc]
      _ = Sigma - (2 * t) • ((Sigma * A) * Sigma) := by rw [h_comm]
      _ = Sigma - (2 * t) • (Sigma * (A * Sigma)) := by rw [mul_assoc]
      _ = Sigma * 1 - Sigma * ((2 * t) • (A * Sigma)) := by rw [mul_one, mul_smul_comm]
      _ = Sigma * (1 - (2 * t) • (A * Sigma)) := by rw [← mul_sub]
      _ = Sigma * M := rfl
  by_cases hM : IsUnit M.det
  · have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
    have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
    have hM_inv_symm : (M⁻¹)ᵀ = M⁻¹ := by
      have h1 : (M⁻¹)ᵀ * M = 1 := by
        calc (M⁻¹)ᵀ * M
            = (M⁻¹)ᵀ * Mᵀ := by rw [hM_symm]
          _ = (M * M⁻¹)ᵀ := by rw [Matrix.transpose_mul]
          _ = 1ᵀ := by rw [hM_mul]
          _ = 1 := Matrix.transpose_one
      calc (M⁻¹)ᵀ
          = (M⁻¹)ᵀ * 1 := by rw [mul_one]
        _ = (M⁻¹)ᵀ * (M * M⁻¹) := by rw [hM_mul]
        _ = ((M⁻¹)ᵀ * M) * M⁻¹ := by rw [mul_assoc]
        _ = 1 * M⁻¹ := by rw [h1]
        _ = M⁻¹ := by rw [one_mul]
    have hM_inv_comm : Sigma * M⁻¹ = M⁻¹ * Sigma := by
      calc Sigma * M⁻¹
          = 1 * (Sigma * M⁻¹) := by rw [one_mul]
        _ = (M⁻¹ * M) * (Sigma * M⁻¹) := by rw [hM_inv_mul]
        _ = M⁻¹ * (M * (Sigma * M⁻¹)) := by rw [mul_assoc]
        _ = M⁻¹ * ((M * Sigma) * M⁻¹) := by rw [mul_assoc M Sigma M⁻¹]
        _ = M⁻¹ * ((Sigma * M) * M⁻¹) := by rw [hM_comm]
        _ = M⁻¹ * (Sigma * (M * M⁻¹)) := by rw [mul_assoc]
        _ = M⁻¹ * (Sigma * 1) := by rw [hM_mul]
        _ = M⁻¹ * Sigma := by rw [mul_one]
    calc (M⁻¹ * Sigma)ᵀ
        = Sigmaᵀ * (M⁻¹)ᵀ := by rw [Matrix.transpose_mul]
      _ = Sigma * M⁻¹ := by rw [hSigma_symm, hM_inv_symm]
      _ = M⁻¹ * Sigma := hM_inv_comm
  · have hM_inv_zero : M⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_apply_not_isUnit]
      exact hM
    rw [hM_inv_zero, zero_mul, Matrix.transpose_zero]
