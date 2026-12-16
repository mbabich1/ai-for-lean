import Mathlib
import Aesop
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open MeasureTheory
open Set
open scoped Interval

theorem problem_26133 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
  (hf : ContinuousOn f (Icc a b)) :
  ∫ x in a..b, f x = (b - a) * ∫ t in (0 : ℝ)..1, f (a + (b - a) * t) := by
  by_cases hba : b - a = 0
  · have hab_eq : a = b := by linarith
    rw [hab_eq]
    simp
  · -- Step 1 (Apostol Theorem 1.18: invariance under translation):
    -- ∫ x in a..b, f x = ∫ y in 0..(b - a), f (a + y)
    have h_trans : ∫ x in a..b, f x = ∫ y in (0 : ℝ)..(b - a), f (a + y) := by
      rw [intervalIntegral.integral_comp_add_left]
      have h1 : a + (0 : ℝ) = a := by ring
      have h2 : a + (b - a) = b := by ring
      rw [h1, h2]
    -- Step 2 (Apostol Theorem 1.19: expansion/contraction of the interval):
    -- ∫ t in 0..1, g ((b - a) * t) = (b - a)⁻¹ * ∫ y in 0..(b - a), g y
    let g : ℝ → ℝ := fun y => f (a + y)
    have h_scale : ∫ t in (0 : ℝ)..1, g ((b - a) * t) =
        (b - a)⁻¹ * ∫ y in (0 : ℝ)..(b - a), g y := by
      rw [intervalIntegral.integral_comp_mul_left]
      · simp only [smul_eq_mul]
        have h1 : (b - a) * (0 : ℝ) = 0 := by ring
        have h2 : (b - a) * (1 : ℝ) = b - a := by ring
        rw [h1, h2]
      · exact hba
    -- Combine the two steps
    rw [h_trans]
    change ∫ y in (0 : ℝ)..(b - a), g y = (b - a) * ∫ t in (0 : ℝ)..1, g ((b - a) * t)
    rw [h_scale, ← mul_assoc]
    have hmul : (b - a) * (b - a)⁻¹ = 1 := by simp [hba]
    rw [hmul, one_mul]
