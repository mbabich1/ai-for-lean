import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

theorem problem_2531 (x : ℝ) (hx0 : cos x ≠ 0) (hx1 : cos x ≠ -1) :
  deriv (fun t => tan t / (1 + (1 / cos t))) x = 1 / (1 + cos x) := by
  have h1 : 1 + cos x ≠ 0 := by
    intro h
    apply hx1
    linarith
  have h_ne0 : ∀ᶠ t in 𝓝 x, cos t ≠ 0 :=
    continuous_cos.continuousAt.eventually_ne hx0
  have h_ne1 : ∀ᶠ t in 𝓝 x, cos t ≠ -1 :=
    continuous_cos.continuousAt.eventually_ne hx1
  have h_eq : (fun t => tan t / (1 + (1 / cos t))) =ᶠ[𝓝 x] (fun t => sin t / (1 + cos t)) := by
    filter_upwards [h_ne0, h_ne1] with t ht0 ht1
    have ht1' : 1 + cos t ≠ 0 := by
      intro h
      apply ht1
      linarith
    have hdenom : 1 + 1 / cos t = (1 + cos t) / cos t := by
      rw [add_comm 1 (cos t), add_div, div_self ht0]
    have h_div_ne : (1 + cos t) / cos t ≠ 0 := div_ne_zero ht1' ht0
    rw [Real.tan_eq_sin_div_cos, hdenom, div_eq_div_iff h_div_ne ht1']
    ring
  rw [h_eq.deriv_eq]
  have h_sin : HasDerivAt sin (cos x) x := Real.hasDerivAt_sin x
  have h_cos : HasDerivAt cos (-sin x) x := Real.hasDerivAt_cos x
  have h_quot : HasDerivAt (fun t => sin t / (1 + cos t))
      ((cos x * (1 + cos x) - sin x * -sin x) / (1 + cos x) ^ 2) x :=
    h_sin.div (h_cos.const_add 1) h1
  rw [h_quot.deriv]
  have h_num : cos x * (1 + cos x) - sin x * -sin x = 1 + cos x := by
    calc
      cos x * (1 + cos x) - sin x * -sin x = cos x + (sin x ^ 2 + cos x ^ 2) := by ring
      _ = cos x + 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = 1 + cos x := by ring
  rw [h_num, div_eq_div_iff (pow_ne_zero 2 h1) h1]
  ring