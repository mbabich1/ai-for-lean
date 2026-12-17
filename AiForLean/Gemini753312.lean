import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

theorem problem_73306 (x₀ y₀ : ℝ) (ε : ℝ) (hε : ε > 0) :
  ∃ δ > (0 : ℝ), ∀ x y : ℝ,
    max (|x - x₀|) (|y - y₀|) < δ → |x * y - x₀ * y₀| < ε := by
  have hD : 0 < 1 + |x₀| + |y₀| := by
    linarith [abs_nonneg x₀, abs_nonneg y₀]
  let δ : ℝ := min 1 (ε / (1 + |x₀| + |y₀|))
  refine ⟨δ, ?_, ?_⟩
  · exact lt_min zero_lt_one (div_pos hε hD)
  · intro x y hmax
    have hx : |x - x₀| < δ := lt_of_le_of_lt (le_max_left _ _) hmax
    have hy : |y - y₀| < δ := lt_of_le_of_lt (le_max_right _ _) hmax
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : δ ≤ ε / (1 + |x₀| + |y₀|) := min_le_right _ _
    have h_eq : x * y - x₀ * y₀ =
        (x - x₀) * (y - y₀) + x₀ * (y - y₀) + y₀ * (x - x₀) := by
      ring
    have h_tri : |x * y - x₀ * y₀| ≤
        |x - x₀| * |y - y₀| + |x₀| * |y - y₀| + |y₀| * |x - x₀| := by
      rw [h_eq]
      have h_t1 := abs_add_le ((x - x₀) * (y - y₀) + x₀ * (y - y₀)) (y₀ * (x - x₀))
      have h_t2 := abs_add_le ((x - x₀) * (y - y₀)) (x₀ * (y - y₀))
      simp only [abs_mul] at h_t1 h_t2
      linarith
    have h1 : |x - x₀| * |y - y₀| < δ := by
      have hy1 : |y - y₀| ≤ 1 := le_trans (le_of_lt hy) hδ1
      calc |x - x₀| * |y - y₀|
          ≤ |x - x₀| * 1 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg _)
        _ = |x - x₀| := mul_one _
        _ < δ := hx
    have h2 : |x₀| * |y - y₀| ≤ |x₀| * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hy) (abs_nonneg x₀)
    have h3 : |y₀| * |x - x₀| ≤ |y₀| * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hx) (abs_nonneg y₀)
    have h4 : (1 + |x₀| + |y₀|) * δ ≤ ε := by
      have h_mul : (1 + |x₀| + |y₀|) * δ ≤
          (1 + |x₀| + |y₀|) * (ε / (1 + |x₀| + |y₀|)) :=
        mul_le_mul_of_nonneg_left hδε (le_of_lt hD)
      have h_cancel : (1 + |x₀| + |y₀|) * (ε / (1 + |x₀| + |y₀|)) = ε := by
        have hD_ne : 1 + |x₀| + |y₀| ≠ 0 := ne_of_gt hD
        field_simp [hD_ne] <;> ring
      linarith
    have h4' : δ + |x₀| * δ + |y₀| * δ ≤ ε := by
      linarith [show (1 + |x₀| + |y₀|) * δ = δ + |x₀| * δ + |y₀| * δ by ring]
    linarith