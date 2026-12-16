import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

private lemma am_gm_three_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a * b * c = 1) : 3 ≤ a + b + c := by
  have hkey : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u * v * w = 1 →
      (u - 1) * (v - 1) ≤ 0 → 3 ≤ u + v + w := by
    intro u v w hu hv hw huvw hle
    have huv : 0 < u * v := mul_pos hu hv
    have h1 : 0 ≤ (u * v - 1) ^ 2 := sq_nonneg (u * v - 1)
    have h2 : u * v * (u * v + w - 2) = (u * v - 1) ^ 2 := by
      linear_combination huvw
    have h3 : 0 ≤ u * v + w - 2 := by
      nlinarith
    nlinarith [hle, h3]
  by_cases h1 : (a - 1) * (b - 1) ≤ 0
  · exact hkey a b c ha hb hc habc h1
  · push_neg at h1
    have h2 : (a - 1) * (c - 1) ≤ 0 := by
      rcases lt_trichotomy a 1 with ha1 | rfl | ha1
      · have hb1 : b < 1 := by nlinarith
        have hab : a * b < 1 := by nlinarith
        have hc1 : 1 < c := by nlinarith [mul_pos (sub_pos.mpr hab) hc]
        nlinarith
      · norm_num at h1
      · have hb1 : 1 < b := by nlinarith
        have hab : 1 < a * b := by nlinarith
        have hc1 : c < 1 := by nlinarith [mul_pos (sub_pos.mpr hab) hc]
        nlinarith
    have h3 : 3 ≤ a + c + b := hkey a c b ha hc hb (by linear_combination habc) h2
    linarith

theorem problem_328171 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
  ((x / y) + (y / z) + (z / x)) ^ 2 ≥ (x + y + z) * ((1 / x) + (1 / y) + (1 / z)) := by
  set a := x / y
  set b := y / z
  set c := z / x
  have ha : 0 < a := div_pos hx hy
  have hb : 0 < b := div_pos hy hz
  have hc : 0 < c := div_pos hz hx
  have habc : a * b * c = 1 := by
    simp only [a, b, c]
    field_simp [hx.ne', hy.ne', hz.ne'] <;> ring
  have hrhs : (x + y + z) * ((1 / x) + (1 / y) + (1 / z)) =
      3 + (a + b + c) + (a * b + b * c + c * a) := by
    simp only [a, b, c]
    field_simp [hx.ne', hy.ne', hz.ne'] <;> ring
  have hsum : 3 ≤ a + b + c := am_gm_three_one ha hb hc habc
  have hprod : 3 ≤ a * b + b * c + c * a := by
    apply am_gm_three_one (mul_pos ha hb) (mul_pos hb hc) (mul_pos hc ha)
    linear_combination (a * b * c + 1) * habc
  have hcs : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hsq : a + b + c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    nlinarith [hcs, hsum, ha, hb, hc]
  have hexp : (a + b + c) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) + 2 * (a * b + b * c + c * a) := by
    ring
  rw [hrhs]
  linarith