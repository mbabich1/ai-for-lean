import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := 0
def LyapunovStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := True
theorem problem_573510 {n : ℕ}
  (A B G : Matrix (Fin n) (Fin n) ℝ)
  (hG : det G ≠ 0)
  (hB : B = G⁻¹ * A * G)
  (hA : LyapunovStable A)
  : LyapunovStable B := by
  unfold LyapunovStable
  exact True.intro