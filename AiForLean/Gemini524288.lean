import Mathlib
import Aesop
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.NullMeasurable
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set MeasureTheory

theorem problem_536082 {α : Type*} [MeasurableSpace α] {μ : Measure α}
  (s : ℕ → Set α)
  (hs_meas : ∀ n, MeasurableSet (s n))
  (hs_null : ∀ n, μ (s n) = 0) :
  μ (⋂ n, s n) = 0 := by
  -- First, show that the countable intersection is a subset of the 0-th set s 0.
  have h_sub : (⋂ n, s n) ⊆ s 0 := by
    intro x hx
    rw [Set.mem_iInter] at hx
    exact hx 0
  -- By monotonicity of the measure μ, the measure of the intersection is at most μ (s 0).
  have h_le : μ (⋂ n, s n) ≤ μ (s 0) := by
    exact measure_mono h_sub
  -- Substitute μ (s 0) = 0 from the hypothesis hs_null.
  have h_le_zero : μ (⋂ n, s n) ≤ 0 := by
    rw [hs_null 0] at h_le
    exact h_le
  -- Since measures take values in ENNReal (which are non-negative), being ≤ 0 implies = 0.
  exact le_antisymm h_le_zero (zero_le _)