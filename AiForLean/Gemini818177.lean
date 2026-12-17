import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

theorem problem_176383 :
  |Real.log 2 -
    2 *
      ((1 / (3 : ℝ)) +
        (1 / ((3 : ℝ) * (3 : ℝ) ^ 3)) +
        (1 / ((5 : ℝ) * (3 : ℝ) ^ 5)))|
    < 1 / ((7 : ℝ) * (2 : ℝ) ^ 2 * (3 : ℝ) ^ 5) := by
  let g : ℝ → ℝ := fun x =>
    Real.log (1 + x) - Real.log (1 - x) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
  let g' : ℝ → ℝ := fun x => 2 * x ^ 6 / (1 - x ^ 2)
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have h2 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have h3 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have d1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1).congr_deriv (by ring)
    have d2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h2).congr_deriv (by ring)
    have d3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      have hsub : (3 - 1 : ℕ) = 2 := rfl
      rw [hsub] at h
      exact h.congr_deriv (by push_cast; ring)
    have d5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
      have h := (hasDerivAt_pow 5 x).div_const (5 : ℝ)
      have hsub : (5 - 1 : ℕ) = 4 := rfl
      rw [hsub] at h
      exact h.congr_deriv (by push_cast; ring)
    have d_poly : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
        (2 * (1 + x ^ 2 + x ^ 4)) x :=
      (((hasDerivAt_id x).add d3).add d5).const_mul 2
    refine ((d1.sub d2).sub d_poly).congr_deriv ?_
    dsimp only [g']
    field_simp [h1, h2, h3]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 3)) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hc0, hc1⟩, hceq⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1 / 3)
    hg_cont (fun x hx => hg_deriv x (Set.Ioo_subset_Icc_self hx))
  have hgc_pos : 0 < g' c := by
    dsimp only [g']
    apply div_pos
    · positivity
    · nlinarith
  have hg_zero : g 0 = 0 := by
    dsimp only [g]
    simp
  have hg_pos : 0 < g (1 / 3) := by
    rw [hg_zero] at hceq
    linarith
  let h : ℝ → ℝ := fun x => (9 / 28 : ℝ) * x ^ 7 - g x
  let h' : ℝ → ℝ := fun x => x ^ 6 * (1 - 9 * x ^ 2) / (4 * (1 - x ^ 2))
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt h (h' x) x := by
    intro x hx
    have h3 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have d7 : HasDerivAt (fun y : ℝ => (9 / 28 : ℝ) * y ^ 7) ((9 / 4 : ℝ) * x ^ 6) x := by
      have hd := (hasDerivAt_pow 7 x).const_mul (9 / 28 : ℝ)
      have hsub : (7 - 1 : ℕ) = 6 := rfl
      rw [hsub] at hd
      exact hd.congr_deriv (by push_cast; ring)
    refine (d7.sub (hg_deriv x hx)).congr_deriv ?_
    dsimp only [h', g']
    field_simp [h3]
    ring
  have hh_cont : ContinuousOn h (Set.Icc 0 (1 / 3)) :=
    fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨d, ⟨hd0, hd1⟩, hdeq⟩ := exists_hasDerivAt_eq_slope h h' (by norm_num : (0 : ℝ) < 1 / 3)
    hh_cont (fun x hx => hh_deriv x (Set.Ioo_subset_Icc_self hx))
  have hhd_pos : 0 < h' d := by
    dsimp only [h']
    apply div_pos
    · apply mul_pos
      · positivity
      · nlinarith
    · nlinarith
  have hh_zero : h 0 = 0 := by
    dsimp only [h, g]
    simp
  have hh_pos : 0 < h (1 / 3) := by
    rw [hh_zero] at hdeq
    linarith
  have hlog : Real.log (1 + 1 / 3 : ℝ) - Real.log (1 - 1 / 3 : ℝ) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hg_val : g (1 / 3) = Real.log 2 -
      2 * ((1 / (3 : ℝ)) + (1 / ((3 : ℝ) * (3 : ℝ) ^ 3)) + (1 / ((5 : ℝ) * (3 : ℝ) ^ 5))) := by
    dsimp only [g]
    rw [hlog]
    ring
  have hh_val : h (1 / 3) = 1 / ((7 : ℝ) * (2 : ℝ) ^ 2 * (3 : ℝ) ^ 5) - g (1 / 3) := by
    dsimp only [h]
    ring
  rw [← hg_val, abs_of_pos hg_pos]
  linarith [hh_pos, hh_val]