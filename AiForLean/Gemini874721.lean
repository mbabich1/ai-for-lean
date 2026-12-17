import Mathlib
import Aesop
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set

theorem problem_324308
  {f : ℝ → ℝ}
  (hcont : ContinuousOn f (Icc (0 : ℝ) 6))
  (hdiff : DifferentiableOn ℝ f (Ioo (0 : ℝ) 6))
  (hsym  : ∀ x : ℝ, f x = f (6 - x)) :
  (∃ c ∈ Ioo (0 : ℝ) 6, deriv f c = 0) ∧
  (∀ x ∈ Ioo (0 : ℝ) 3, ∃ c ∈ Ioo x (6 - x), deriv f c = 0) := by
  constructor
  · -- Part 1: Apply Rolle's theorem on the interval [0, 6]
    have h06 : (0 : ℝ) < 6 := by norm_num
    have hf06 : f 0 = f 6 := by
      have h := hsym 0
      rw [sub_zero] at h
      exact h
    have hderiv06 : ∀ t ∈ Ioo (0 : ℝ) 6, HasDerivAt f (deriv f t) t := by
      intro t ht
      exact (hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    exact exists_hasDerivAt_eq_zero h06 hcont hf06 hderiv06
  · -- Part 2: Apply Rolle's theorem on each symmetric subinterval [x, 6 - x] for x ∈ (0, 3)
    intro x hx
    have hlt : x < 6 - x := by linarith [hx.2]
    have hsub_icc : Icc x (6 - x) ⊆ Icc (0 : ℝ) 6 := by
      intro t ht
      exact ⟨by linarith [hx.1, ht.1], by linarith [hx.1, ht.2]⟩
    have hcont_sub : ContinuousOn f (Icc x (6 - x)) := hcont.mono hsub_icc
    have hfeq : f x = f (6 - x) := hsym x
    have hderiv_sub : ∀ t ∈ Ioo x (6 - x), HasDerivAt f (deriv f t) t := by
      intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) 6 := ⟨by linarith [hx.1, ht.1], by linarith [hx.1, ht.2]⟩
      exact (hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht')).hasDerivAt
    exact exists_hasDerivAt_eq_zero hlt hcont_sub hfeq hderiv_sub