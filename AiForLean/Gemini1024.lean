import Mathlib
import Aesop
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

/-- Cauchy-Schwarz inequality in the inner product space of continuous functions on `[a, b]`
with the `L^2` inner product. -/
private lemma cauchy_schwarz_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hfi : IntervalIntegrable (fun x => (f x) ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [hu]
    exact hf.pow 2
  have hgi : IntervalIntegrable (fun x => (g x) ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [hu]
    exact hg.pow 2
  have hfgi : IntervalIntegrable (fun x => f x * g x) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [hu]
    exact hf.mul hg
  set A := ∫ x in a..b, (f x) ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, (g x) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnonneg : 0 ≤ ∫ x in a..b, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        (fun x => (t ^ 2 * (f x) ^ 2 - (2 * t) * (f x * g x)) + (g x) ^ 2) := by
      funext x
      ring
    rw [hexp] at hnonneg
    have h1 : IntervalIntegrable (fun x => t ^ 2 * (f x) ^ 2) MeasureTheory.volume a b :=
      hfi.const_mul (t ^ 2)
    have h2 : IntervalIntegrable (fun x => (2 * t) * (f x * g x)) MeasureTheory.volume a b :=
      hfgi.const_mul (2 * t)
    rw [intervalIntegral.integral_add (h1.sub h2) hgi,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hnonneg
    linarith
  have hA : 0 ≤ A :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h2B : (2 : ℝ) * B ≠ 0 := mul_ne_zero two_ne_zero hBne
      have h := hquad ((C + 1) / (2 * B))
      rw [← hA0] at h
      have hcalc : ((C + 1) / (2 * B)) ^ 2 * 0 - 2 * ((C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [h2B]
        ring
      linarith
    rw [hB0, ← hA0]
    norm_num
  · have h := hquad (B / A)
    have hA_ne : A ≠ 0 := ne_of_gt hApos
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_ne]
      ring
    rw [hcalc] at h
    have hmul : 0 ≤ (C - B ^ 2 / A) * A := mul_nonneg h hApos.le
    have hsimpl : (C - B ^ 2 / A) * A = A * C - B ^ 2 := by
      field_simp [hA_ne]
      ring
    linarith

theorem problem_574740 :
  (∫ x in (Real.pi / 2)..Real.pi, Real.sin x / x) ≤ (1 / 2 : ℝ) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hab : Real.pi / 2 ≤ Real.pi := by linarith
  have hu : Set.uIcc (Real.pi / 2) Real.pi = Set.Icc (Real.pi / 2) Real.pi :=
    Set.uIcc_of_le hab
  have hf : ContinuousOn Real.sin (Set.Icc (Real.pi / 2) Real.pi) :=
    Real.continuous_sin.continuousOn
  have hg : ContinuousOn (fun x : ℝ => 1 / x) (Set.Icc (Real.pi / 2) Real.pi) :=
    continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (by linarith [hx.1]))
  have hcs := cauchy_schwarz_intervalIntegral hab hf hg
  have hmul_eq : (fun x : ℝ => Real.sin x / x) = (fun x : ℝ => Real.sin x * (1 / x)) := by
    funext x
    rw [div_eq_mul_inv, one_div]
  rw [← hmul_eq] at hcs
  have hint_sin : (∫ x in (Real.pi / 2)..Real.pi, (Real.sin x) ^ 2) = Real.pi / 4 := by
    have hderiv : ∀ x ∈ Set.uIcc (Real.pi / 2) Real.pi,
        HasDerivAt (fun t => t / 2 - Real.sin (2 * t) / 4) ((Real.sin x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x :=
        (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4)
          (Real.cos (2 * x) * (2 * 1) / 4) x :=
        (((hasDerivAt_id x).const_mul 2).sin).div_const 4
      have hsub := h1.sub h2
      have heq : 1 / 2 - Real.cos (2 * x) * (2 * 1) / 4 = (Real.sin x) ^ 2 := by
        linarith [Real.cos_two_mul x, Real.sin_sq_add_cos_sq x]
      rwa [heq] at hsub
    have hint : IntervalIntegrable (fun x => (Real.sin x) ^ 2) MeasureTheory.volume (Real.pi / 2) Real.pi :=
      (Real.continuous_sin.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    have hsin2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
      have : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [this, Real.sin_pi]
    rw [hsin1, hsin2]
    ring
  have hint_inv : (∫ x in (Real.pi / 2)..Real.pi, (1 / x) ^ 2) = 1 / Real.pi := by
    have hderiv : ∀ x ∈ Set.uIcc (Real.pi / 2) Real.pi,
        HasDerivAt (fun t : ℝ => -t⁻¹) ((1 / x) ^ 2) x := by
      intro x hx
      rw [hu] at hx
      have hx_ne : x ≠ 0 := ne_of_gt (by linarith [hx.1])
      have h1 : HasDerivAt (fun t : ℝ => -t⁻¹) (-(-(x ^ 2)⁻¹)) x :=
        (hasDerivAt_inv hx_ne).neg
      have heq : -(-(x ^ 2)⁻¹) = (1 / x) ^ 2 := by
        rw [neg_neg, one_div, inv_pow]
      rwa [heq] at h1
    have hint : IntervalIntegrable (fun x : ℝ => (1 / x) ^ 2) MeasureTheory.volume (Real.pi / 2) Real.pi := by
      apply ContinuousOn.intervalIntegrable
      rw [hu]
      exact hg.pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  rw [hint_sin, hint_inv] at hcs
  have hprod : Real.pi / 4 * (1 / Real.pi) = (1 / 2 : ℝ) ^ 2 := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  rw [hprod] at hcs
  nlinarith
