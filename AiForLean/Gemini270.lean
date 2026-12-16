import Mathlib
import Aesop
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Matrix

/--
Command:
python afl/load_data.py lean.jsonl -n 270 -p main_prompt.md
--/

theorem problem_470591 {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hdet : IsUnit (Matrix.det A)) :
    IsUnit A := by
  rcases hdet with ⟨u, hu⟩
  let B : Matrix (Fin n) (Fin n) R := u.inv • A.adjugate
  have hAB : A * B = 1 := by
    calc
      A * B = A * (u.inv • A.adjugate) := rfl
      _ = u.inv • (A * A.adjugate) := mul_smul_comm u.inv A A.adjugate
      _ = u.inv • (A.det • 1) := by rw [Matrix.mul_adjugate]
      _ = (u.inv * A.det) • 1 := smul_smul u.inv A.det 1
      _ = (u.inv * u.val) • 1 := by rw [← hu]
      _ = (1 : R) • (1 : Matrix (Fin n) (Fin n) R) := by rw [u.inv_val]
      _ = 1 := one_smul R 1
  have hBA : B * A = 1 := by
    calc
      B * A = (u.inv • A.adjugate) * A := rfl
      _ = u.inv • (A.adjugate * A) := smul_mul_assoc u.inv A.adjugate A
      _ = u.inv • (A.det • 1) := by rw [Matrix.adjugate_mul]
      _ = (u.inv * A.det) • 1 := smul_smul u.inv A.det 1
      _ = (u.inv * u.val) • 1 := by rw [← hu]
      _ = (1 : R) • (1 : Matrix (Fin n) (Fin n) R) := by rw [u.inv_val]
      _ = 1 := one_smul R 1
  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩
