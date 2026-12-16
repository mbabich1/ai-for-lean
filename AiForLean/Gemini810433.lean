import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open MeasureTheory

theorem problem_410402 :
    (∫ t in (0 : ℝ)..(1 : ℝ), Real.sqrt ((1 + t ^ 2) ^ 7)) < (7 / 2 : ℝ) := by
  let g : ℝ → ℝ := fun t =>
    1 + 7 / 2 * t ^ 2 + 9 / 2 * t ^ 4 + 5 / 2 * t ^ 6 + 1 / 2 * t ^ 8
  let F : ℝ → ℝ := fun t =>
    t + 7 / 6 * t ^ 3 + 9 / 10 * t ^ 5 + 5 / 14 * t ^ 7 + 1 / 18 * t ^ 9
  have hf_cont : Continuous (fun t : ℝ => Real.sqrt ((1 + t ^ 2) ^ 7)) :=
    Real.continuous_sqrt.comp ((continuous_const.add (continuous_id.pow 2)).pow 7)
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact ((((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul (continuous_id.pow 4))).add
      (continuous_const.mul (continuous_id.pow 6))).add
      (continuous_const.mul (continuous_id.pow 8)))
  have hf_int : IntervalIntegrable (fun t : ℝ => Real.sqrt ((1 + t ^ 2) ^ 7)) volume 0 1 :=
    hf_cont.intervalIntegrable 0 1
  have hg_int : IntervalIntegrable g volume 0 1 :=
    hg_cont.intervalIntegrable 0 1
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt ((1 + t ^ 2) ^ 7) ≤ g t := by
    intro t _
    have hg_nonneg : 0 ≤ g t := by
      dsimp only [g]
      positivity
    have hsq : (1 + t ^ 2) ^ 7 ≤ (g t) ^ 2 := by
      have hdiff : (g t) ^ 2 - (1 + t ^ 2) ^ 7 = (1 + t ^ 2) ^ 6 * (t ^ 4 / 4) := by
        dsimp only [g]
        ring
      have hdiff_nonneg : 0 ≤ (1 + t ^ 2) ^ 6 * (t ^ 4 / 4) := by positivity
      linarith
    calc
      Real.sqrt ((1 + t ^ 2) ^ 7) ≤ Real.sqrt ((g t) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = g t := Real.sqrt_sq hg_nonneg
  have hint_le : (∫ t in (0 : ℝ)..(1 : ℝ), Real.sqrt ((1 + t ^ 2) ^ 7)) ≤
      ∫ t in (0 : ℝ)..(1 : ℝ), g t :=
    intervalIntegral.integral_mono_on (by norm_num) hf_int hg_int hle
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h3 : HasDerivAt (fun t : ℝ => (7 / 6 : ℝ) * t ^ 3) ((7 / 6 : ℝ) * ((3 : ℕ) * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul (7 / 6 : ℝ)
    have h5 : HasDerivAt (fun t : ℝ => (9 / 10 : ℝ) * t ^ 5) ((9 / 10 : ℝ) * ((5 : ℕ) * x ^ 4)) x :=
      (hasDerivAt_pow 5 x).const_mul (9 / 10 : ℝ)
    have h7 : HasDerivAt (fun t : ℝ => (5 / 14 : ℝ) * t ^ 7) ((5 / 14 : ℝ) * ((7 : ℕ) * x ^ 6)) x :=
      (hasDerivAt_pow 7 x).const_mul (5 / 14 : ℝ)
    have h9 : HasDerivAt (fun t : ℝ => (1 / 18 : ℝ) * t ^ 9) ((1 / 18 : ℝ) * ((9 : ℕ) * x ^ 8)) x :=
      (hasDerivAt_pow 9 x).const_mul (1 / 18 : ℝ)
    have hsum := (((h1.add h3).add h5).add h7).add h9
    have heq :
        (1 : ℝ) + (7 / 6 : ℝ) * ((3 : ℕ) * x ^ 2) + (9 / 10 : ℝ) * ((5 : ℕ) * x ^ 4) +
          (5 / 14 : ℝ) * ((7 : ℕ) * x ^ 6) + (1 / 18 : ℝ) * ((9 : ℕ) * x ^ 8) = g x := by
      dsimp only [g]
      push_cast
      ring
    rw [heq] at hsum
    exact hsum
  have hint_eq : (∫ t in (0 : ℝ)..(1 : ℝ), g t) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_int
  have hval : F 1 - F 0 < (7 / 2 : ℝ) := by
    dsimp only [F]
    norm_num
  linarith
