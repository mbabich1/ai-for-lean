import Mathlib
import Aesop
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set
open scoped Real

theorem problem_269946 :
  ConvexOn ℝ (Set.univ) (fun x : ℝ × ℝ =>
    2 * x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2 - 3 * x.1 + Real.exp (2 * x.1 + x.2)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  dsimp only
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  dsimp only
  -- Part 1: Convexity of the quadratic and linear part
  -- 2x₁² - x₁x₂ + x₂² - 3x₁
  have h_quad :
      2 * (a * x1 + b * y1) ^ 2 - (a * x1 + b * y1) * (a * x2 + b * y2) +
        (a * x2 + b * y2) ^ 2 - 3 * (a * x1 + b * y1) ≤
      a * (2 * x1 ^ 2 - x1 * x2 + x2 ^ 2 - 3 * x1) +
        b * (2 * y1 ^ 2 - y1 * y2 + y2 ^ 2 - 3 * y1) := by
    have h_id :
        a * (2 * x1 ^ 2 - x1 * x2 + x2 ^ 2 - 3 * x1) +
          b * (2 * y1 ^ 2 - y1 * y2 + y2 ^ 2 - 3 * y1) -
          (2 * (a * x1 + b * y1) ^ 2 - (a * x1 + b * y1) * (a * x2 + b * y2) +
            (a * x2 + b * y2) ^ 2 - 3 * (a * x1 + b * y1)) =
        a * b * (7 / 4 * (x1 - y1) ^ 2 + ((x2 - y2) - 1 / 2 * (x1 - y1)) ^ 2) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    have h_ab : 0 ≤ a * b := mul_nonneg ha hb
    have h_sq1 : 0 ≤ (x1 - y1) ^ 2 := sq_nonneg (x1 - y1)
    have h_sq2 : 0 ≤ ((x2 - y2) - 1 / 2 * (x1 - y1)) ^ 2 :=
      sq_nonneg ((x2 - y2) - 1 / 2 * (x1 - y1))
    have h_qf : 0 ≤ 7 / 4 * (x1 - y1) ^ 2 + ((x2 - y2) - 1 / 2 * (x1 - y1)) ^ 2 := by
      linarith
    have h_nonneg :
        0 ≤ a * b * (7 / 4 * (x1 - y1) ^ 2 + ((x2 - y2) - 1 / 2 * (x1 - y1)) ^ 2) :=
      mul_nonneg h_ab h_qf
    linarith
  -- Part 2: Convexity of the exponential part exp(2x₁ + x₂)
  have h_exp :
      Real.exp (2 * (a * x1 + b * y1) + (a * x2 + b * y2)) ≤
      a * Real.exp (2 * x1 + x2) + b * Real.exp (2 * y1 + y2) := by
    set u : ℝ := 2 * x1 + x2
    set v : ℝ := 2 * y1 + y2
    set w : ℝ := a * u + b * v
    have hw : 2 * (a * x1 + b * y1) + (a * x2 + b * y2) = w := by
      dsimp [u, v, w]
      ring
    rw [hw]
    have h1 : (u - w) + 1 ≤ Real.exp (u - w) := Real.add_one_le_exp (u - w)
    have h2 : (v - w) + 1 ≤ Real.exp (v - w) := Real.add_one_le_exp (v - w)
    have h3 : a * ((u - w) + 1) ≤ a * Real.exp (u - w) :=
      mul_le_mul_of_nonneg_left h1 ha
    have h4 : b * ((v - w) + 1) ≤ b * Real.exp (v - w) :=
      mul_le_mul_of_nonneg_left h2 hb
    have h_comb : a * ((u - w) + 1) + b * ((v - w) + 1) = 1 := by
      have h_eq : a * ((u - w) + 1) + b * ((v - w) + 1) =
          (a * u + b * v) - (a + b) * w + (a + b) := by ring
      rw [h_eq, hab]
      dsimp [w]
      ring
    have h5 : 1 ≤ a * Real.exp (u - w) + b * Real.exp (v - w) := by
      linarith
    have hw_nonneg : 0 ≤ Real.exp w := le_of_lt (Real.exp_pos w)
    have h6 : Real.exp w * 1 ≤ Real.exp w * (a * Real.exp (u - w) + b * Real.exp (v - w)) :=
      mul_le_mul_of_nonneg_left h5 hw_nonneg
    have hu_exp : Real.exp w * Real.exp (u - w) = Real.exp u := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hv_exp : Real.exp w * Real.exp (v - w) = Real.exp v := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h_rhs :
        Real.exp w * (a * Real.exp (u - w) + b * Real.exp (v - w)) =
        a * Real.exp u + b * Real.exp v := by
      calc
        Real.exp w * (a * Real.exp (u - w) + b * Real.exp (v - w))
            = a * (Real.exp w * Real.exp (u - w)) + b * (Real.exp w * Real.exp (v - w)) := by ring
        _ = a * Real.exp u + b * Real.exp v := by rw [hu_exp, hv_exp]
    linarith
  -- Combine both inequalities
  have h_split :
      a * (2 * x1 ^ 2 - x1 * x2 + x2 ^ 2 - 3 * x1 + Real.exp (2 * x1 + x2)) +
        b * (2 * y1 ^ 2 - y1 * y2 + y2 ^ 2 - 3 * y1 + Real.exp (2 * y1 + y2)) =
      (a * (2 * x1 ^ 2 - x1 * x2 + x2 ^ 2 - 3 * x1) +
        b * (2 * y1 ^ 2 - y1 * y2 + y2 ^ 2 - 3 * y1)) +
      (a * Real.exp (2 * x1 + x2) + b * Real.exp (2 * y1 + y2)) := by
    ring
  linarith