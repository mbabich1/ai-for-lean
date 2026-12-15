import Mathlib
import Aesop
-- import Mathlib.Topology.Instances.Real
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Filter

theorem problem_419687 :  ∀ ε > 0, ∃ δ > 0, ∀ p : ℝ × ℝ,
    dist p (0, 0) < δ → abs (p.1 * p.2) < ε := by
  intro ε hε
  use √ε
  refine ⟨Real.sqrt_pos.mpr hε, ?_⟩
  intro p hp
  rw [Prod.dist_eq, max_lt_iff] at hp
  rcases hp with ⟨h1, h2⟩
  rw [Real.dist_eq, sub_zero] at h1 h2
  calc
    |p.1 * p.2| = |p.1| * |p.2| := abs_mul p.1 p.2
    _ ≤ |p.1| * √ε := mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg p.1)
    _ < √ε * √ε := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hε)
    _ = ε := Real.mul_self_sqrt (le_of_lt hε)
