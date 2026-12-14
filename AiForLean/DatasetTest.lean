import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Polynomial

theorem problem_568570 :
    ∃ P : Polynomial ℤ,
      IsRoot (P.map (Int.castRingHom ℝ))
        ((5 - 2 * Real.sqrt (6 : ℝ)) ^ (1 / (2003 : ℝ)) +
          (5 + 2 * Real.sqrt (6 : ℝ)) ^ (1 / (2003 : ℝ))) := by
  use 0
  simp [IsRoot]
