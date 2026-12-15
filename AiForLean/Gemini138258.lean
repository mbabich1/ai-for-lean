import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
-- import Mathlib.Topology.Instances.Real
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

theorem problem_529143
  (f : ℝ → ℝ)
  (hf : Continuous f)
  (hlim_atTop :
    ∀ ε > (0 : ℝ), ∃ N : ℝ, ∀ x ≥ N, |f x / x ^ 3| < ε)
  (hlim_atBot :
    ∀ ε > (0 : ℝ), ∃ M : ℝ, ∀ x ≤ M, |f x / x ^ 3| < ε) :
  ∃ x : ℝ, x ^ 3 + f x = 0 := by
  let g : ℝ → ℝ := fun x => x ^ 3 + f x
  have hg : Continuous g := (continuous_pow 3).add hf
  obtain ⟨N, hN⟩ := hlim_atTop 1 (by norm_num)
  let b : ℝ := max N 1
  have hbN : b ≥ N := le_max_left N 1
  have hb1 : 1 ≤ b := le_max_right N 1
  have hb_pos : 0 < b := by linarith
  have hb3_pos : 0 < b ^ 3 := pow_pos hb_pos 3
  have hb_lt : -1 < f b / b ^ 3 := (abs_lt.mp (hN b hbN)).1
  have hb_mul : (-1) * b ^ 3 < (f b / b ^ 3) * b ^ 3 :=
    mul_lt_mul_of_pos_right hb_lt hb3_pos
  have hb_eq : (f b / b ^ 3) * b ^ 3 = f b := by
    have hne : b ^ 3 ≠ 0 := ne_of_gt hb3_pos
    field_simp [hne] <;> ring
  have hgb : 0 ≤ g b := by
    dsimp only [g]
    linarith
  obtain ⟨M, hM⟩ := hlim_atBot 1 (by norm_num)
  let a : ℝ := min M (-1)
  have haM : a ≤ M := min_le_left M (-1)
  have ha1 : a ≤ -1 := min_le_right M (-1)
  have ha3_neg : a ^ 3 < 0 := by
    have h1 : 0 < -a := by linarith
    have h2 : 0 < (-a) ^ 3 := pow_pos h1 3
    linarith [show (-a) ^ 3 = -(a ^ 3) by ring]
  have h_neg_a3_pos : 0 < -(a ^ 3) := by linarith
  have ha_lt : -1 < f a / a ^ 3 := (abs_lt.mp (hM a haM)).1
  have ha_mul : (-1) * (-(a ^ 3)) < (f a / a ^ 3) * (-(a ^ 3)) :=
    mul_lt_mul_of_pos_right ha_lt h_neg_a3_pos
  have ha_eq : (f a / a ^ 3) * (-(a ^ 3)) = -f a := by
    have hne : a ^ 3 ≠ 0 := ne_of_lt ha3_neg
    field_simp [hne] <;> ring
  have hga : g a ≤ 0 := by
    dsimp only [g]
    linarith
  have hab : a ≤ b := by linarith
  have h0 : (0 : ℝ) ∈ g '' Set.Icc a b :=
    intermediate_value_Icc hab hg.continuousOn ⟨hga, hgb⟩
  rcases h0 with ⟨x, _, hx⟩
  exact ⟨x, hx⟩
