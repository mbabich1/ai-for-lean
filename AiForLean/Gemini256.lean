import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open MeasureTheory
open Filter
open scoped MeasureTheory

noncomputable def f (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Icc ((n : ℝ) - 1) n) (fun _ => (1 : ℝ))
theorem problem_542101 :
  (∀ n : ℕ, ∫ x, f n x ∂volume = (1 : ℝ)) ∧
    ¬ Tendsto (fun n : ℕ => ∫ x, f n x ∂volume) atTop (𝓝 0) := by
  have h_int : ∀ n : ℕ, ∫ x, f n x ∂volume = (1 : ℝ) := by
    intro n
    unfold f
    have h_le : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
    rw [integral_indicator measurableSet_Icc]
    rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le h_le]
    rw [intervalIntegral.integral_const]
    rw [smul_eq_mul]
    ring
  refine ⟨h_int, ?_⟩
  intro h_tendsto
  rw [Metric.tendsto_atTop] at h_tendsto
  obtain ⟨N, hN⟩ := h_tendsto (1 / 2 : ℝ) (by norm_num)
  have h_dist : dist (∫ x, f N x ∂volume) 0 < 1 / 2 := hN N (le_refl N)
  rw [h_int N, Real.dist_eq] at h_dist
  norm_num at h_dist