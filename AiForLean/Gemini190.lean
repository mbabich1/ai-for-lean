import Mathlib
import Aesop
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Instances.Complex
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Complex

/--
Command:
python afl/load_data.py lean.jsonl -n 190 -p main_prompt.md
--/

theorem problem_296145 :
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z : ℂ,
    0 < Complex.abs z → Complex.abs z < δ → Complex.abs ((star z) ^ 2) < ε := by
  intro ε hε
  refine ⟨Real.sqrt ε / 2, div_pos (Real.sqrt_pos.mpr hε) zero_lt_two, fun z _ hzδ => ?_⟩
  have habs_z : Complex.abs z = Real.sqrt (z.re * z.re + z.im * z.im) := by
    simp [Complex.abs, Complex.normSq]
  have hx : |z.re| ≤ Complex.abs z := by
    rw [habs_z]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith
  have hy : |z.im| ≤ Complex.abs z := by
    rw [habs_z]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith
  set w : ℂ := (star z) ^ 2
  have hw_re : w.re = z.re ^ 2 - z.im ^ 2 := by
    simp [w, sq, Complex.mul_re]
    ring
  have hw_im : w.im = -2 * z.re * z.im := by
    simp [w, sq, Complex.mul_im]
    ring
  have habs_w_le : Complex.abs w ≤ |w.re| + |w.im| := by
    have habs_w : Complex.abs w = Real.sqrt (w.re * w.re + w.im * w.im) := by
      simp [Complex.abs, Complex.normSq]
    rw [habs_w, Real.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    nlinarith [sq_abs w.re, sq_abs w.im, abs_nonneg w.re, abs_nonneg w.im]
  have hre_bound : |w.re| ≤ |z.re| ^ 2 + |z.im| ^ 2 := by
    rw [hw_re]
    calc
      |z.re ^ 2 - z.im ^ 2| ≤ |z.re ^ 2| + |z.im ^ 2| := abs_sub _ _
      _ = |z.re| ^ 2 + |z.im| ^ 2 := by rw [abs_pow, abs_pow]
  have him_bound : |w.im| ≤ 2 * |z.re| * |z.im| := by
    rw [hw_im]
    have h1 : |-2 * z.re * z.im| = |-2| * |z.re| * |z.im| := by
      rw [abs_mul, abs_mul]
    rw [h1]
    norm_num
  have hbound_xy : Complex.abs w ≤ |z.re| ^ 2 + |z.im| ^ 2 + 2 * |z.re| * |z.im| := by
    linarith
  have hbound_z : |z.re| ^ 2 + |z.im| ^ 2 + 2 * |z.re| * |z.im| ≤ 4 * (Complex.abs z) ^ 2 := by
    nlinarith [abs_nonneg z.re, abs_nonneg z.im, Complex.abs.nonneg z]
  have hz_sq : (Complex.abs z) ^ 2 < ε / 4 := by
    have h1 : (Complex.abs z) ^ 2 < (Real.sqrt ε / 2) ^ 2 := by
      nlinarith [Complex.abs.nonneg z]
    have h2 : (Real.sqrt ε / 2) ^ 2 = ε / 4 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hε)]
      norm_num
    linarith
  linarith
