import Mathlib
import Aesop
import Mathlib.Data.Matrix.Basic
-- import Mathlib.Data.Matrix.Notation
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Matrix

def commutant {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
  (A : Matrix n n R) : Set (Matrix n n R) :=
  { B | A * B = B * A }
theorem problem_541040 {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
  (A : Matrix n n R) {B C : Matrix n n R}
  (hB : B ∈ commutant A) (hC : C ∈ commutant A) :
  B * C ∈ commutant A := by
  have hB' : A * B = B * A := hB
  have hC' : A * C = C * A := hC
  show A * (B * C) = (B * C) * A
  calc
    A * (B * C) = (A * B) * C := (_root_.mul_assoc A B C).symm
    _ = (B * A) * C := by rw [hB']
    _ = B * (A * C) := _root_.mul_assoc B A C
    _ = B * (C * A) := by rw [hC']
    _ = (B * C) * A := (_root_.mul_assoc B C A).symm
