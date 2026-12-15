import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

theorem problem_245409 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h_sum : a + b + c = 3) :
    27 + 6 * a * b * c ≥
      9 * (a * b + b * c + c * a) + (a * b * (a + b) + b * c * (b + c) + c * a * (c + a)) := by
  have schur_ordered : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ z → y ≤ x → z ≤ y →
      0 ≤ x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) := by
    intro x y z hx hz hxy hyz
    have h_eq :
        x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) =
        (x - y) ^ 2 * (x + y - z) + z * (x - z) * (y - z) := by
      ring
    rw [h_eq]
    have h1 : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    have h2 : 0 ≤ x + y - z := by linarith
    have h3 : 0 ≤ x - z := by linarith
    have h4 : 0 ≤ y - z := by linarith
    exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg (mul_nonneg hz h3) h4)
  have h_schur :
      0 ≤ a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by
    have ha0 : 0 ≤ a := le_of_lt ha
    have hb0 : 0 ≤ b := le_of_lt hb
    have hc0 : 0 ≤ c := le_of_lt hc
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · have h := schur_ordered hc0 ha0 hbc hab
        have heq : a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
            c * (c - b) * (c - a) + b * (b - a) * (b - c) + a * (a - c) * (a - b) := by ring
        rw [heq]
        exact h
      · rcases le_total a c with hac | hca
        · have h := schur_ordered hb0 ha0 hcb hac
          have heq : a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
              b * (b - c) * (b - a) + c * (c - a) * (c - b) + a * (a - b) * (a - c) := by ring
          rw [heq]
          exact h
        · have h := schur_ordered hb0 hc0 hab hca
          have heq : a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
              b * (b - a) * (b - c) + a * (a - c) * (a - b) + c * (c - b) * (c - a) := by ring
          rw [heq]
          exact h
    · rcases le_total a c with hac | hca
      · have h := schur_ordered hc0 hb0 hac hba
        have heq : a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
            c * (c - a) * (c - b) + a * (a - b) * (a - c) + b * (b - c) * (b - a) := by ring
        rw [heq]
        exact h
      · rcases le_total b c with hbc | hcb
        · have h := schur_ordered ha0 hb0 hca hbc
          have heq : a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
              a * (a - c) * (a - b) + c * (c - b) * (c - a) + b * (b - a) * (b - c) := by ring
          rw [heq]
          exact h
        · exact schur_ordered ha0 hc0 hba hcb
  have h27 : (27 : ℝ) = (a + b + c) ^ 3 := by
    rw [h_sum]
    norm_num
  have h9 : (9 : ℝ) = 3 * (a + b + c) := by
    rw [h_sum]
    norm_num
  have h_id :
      (27 + 6 * a * b * c) -
        (9 * (a * b + b * c + c * a) + (a * b * (a + b) + b * c * (b + c) + c * a * (c + a))) =
      a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by
    rw [h27, h9]
    ring
  linarith