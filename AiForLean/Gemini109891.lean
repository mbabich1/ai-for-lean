import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Filter

theorem problem_539298 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : E} {x_seq : ℕ → E}
    (h_norm : ∀ n, ‖x_seq n‖ ≤ (1 : ℝ))
    (h_weak : ∀ phi : E →L[ℝ] ℝ,
        Tendsto (fun n => phi (x_seq n)) atTop (𝓝 (phi x))) :
    ‖x‖ ≤ (1 : ℝ) := by
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    norm_num
  · obtain ⟨phi, hphi_norm, hphi_x⟩ := exists_dual_vector ℝ x hx
    have hphi_x' : phi x = ‖x‖ := by
      simpa using hphi_x
    have h_bound : ∀ n, phi (x_seq n) ≤ (1 : ℝ) := by
      intro n
      have h1 : phi (x_seq n) ≤ ‖phi (x_seq n)‖ := le_abs_self (phi (x_seq n))
      have h2 : ‖phi (x_seq n)‖ ≤ ‖phi‖ * ‖x_seq n‖ := phi.le_opNorm (x_seq n)
      have h3 : ‖phi‖ * ‖x_seq n‖ ≤ (1 : ℝ) := by
        rw [hphi_norm, one_mul]
        exact h_norm n
      linarith
    have h_tendsto_le : phi x ≤ (1 : ℝ) := by
      exact le_of_tendsto (h_weak phi) (eventually_atTop.mpr ⟨0, fun n _ => h_bound n⟩)
    linarith