import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real Set
open scoped BigOperators

namespace Problem294590
noncomputable def f (d ω : ℝ) : ℝ :=
  ((1 - d) / (1 + d)) *
    (1 + 2 * ∑' (n : ℕ), (d ^ (n + 1)) * Real.cos (2 * π * (n + 1) * ω))

private lemma f_eq {d ω : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    f d ω = (1 - d) ^ 2 / (1 - 2 * d * Real.cos (2 * π * ω) + d ^ 2) := by
  set θ : ℝ := 2 * π * ω
  set z : ℂ := (d : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  set D : ℝ := 1 - 2 * d * Real.cos θ + d ^ 2
  have hD : 0 < D := by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : 0 < (1 - d) ^ 2 := sq_pos_of_pos (by linarith [hd.2])
    dsimp only [D]
    nlinarith [hd.1, hcos]
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hz_re : z.re = d * Real.cos θ := by
    simp [z, hexp]
  have hz_im : z.im = d * Real.sin θ := by
    simp [z, hexp]
  have hz_pow_re : ∀ n : ℕ, (z ^ (n + 1)).re = d ^ (n + 1) * Real.cos (2 * π * (n + 1) * ω) := by
    intro n
    have h1 : z ^ (n + 1) = ((d ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp (((2 * π * (n + 1) * ω : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 1
      congr 1
      dsimp only [θ]
      push_cast
      ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hz_norm : ‖z‖ < 1 := by
    have hnorm : ‖z‖ = d := by
      simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos hd.1]
    rw [hnorm]
    exact hd.2
  have h1z : (1 : ℂ) - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1, norm_one] at hz_norm
    exact lt_irrefl 1 hz_norm
  have hsum_z : HasSum (fun n : ℕ => z ^ (n + 1)) (z * (1 - z)⁻¹) := by
    have hgeom : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hz_norm
    simpa only [pow_succ'] using hgeom.mul_left z
  have hsum_re : HasSum (fun n : ℕ => d ^ (n + 1) * Real.cos (2 * π * (n + 1) * ω))
      (z * (1 - z)⁻¹).re := by
    have h := Complex.reCLM.hasSum hsum_z
    simpa only [Complex.reCLM_apply, hz_pow_re] using h
  have htsum : ∑' (n : ℕ), d ^ (n + 1) * Real.cos (2 * π * (n + 1) * ω) = (z * (1 - z)⁻¹).re :=
    hsum_re.tsum_eq
  have h12 : (1 : ℂ) + 2 * (z * (1 - z)⁻¹) = (1 + z) * (1 - z)⁻¹ := by
    field_simp [h1z]
    ring
  let w : ℂ := ⟨(1 - d ^ 2) / D, (2 * d * Real.sin θ) / D⟩
  have hmul : (1 - z) * w = 1 + z := by
    apply Complex.ext
    · simp only [w, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.add_re, hz_re, hz_im, zero_sub]
      field_simp [hD.ne']
      dsimp only [D]
      linear_combination 2 * d ^ 2 * Real.sin_sq_add_cos_sq θ
    · simp only [w, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.add_im, hz_re, hz_im, zero_sub, zero_add]
      field_simp [hD.ne']
      dsimp only [D]
      ring
  have hw : (1 + z) * (1 - z)⁻¹ = w := by
    calc (1 + z) * (1 - z)⁻¹ = (1 - z) * w * (1 - z)⁻¹ := by rw [hmul]
      _ = w * ((1 - z) * (1 - z)⁻¹) := by ring
      _ = w := by simp [h1z]
  have hre : 1 + 2 * (z * (1 - z)⁻¹).re = (1 - d ^ 2) / D := by
    have h := congr_arg Complex.re (h12.trans hw)
    simpa [w] using h
  unfold f
  rw [htsum, hre]
  have h1d : (1 : ℝ) + d ≠ 0 := by linarith [hd.1]
  field_simp [h1d, hD.ne']
  ring

theorem problem_294590
  {d₁ d₂ ω : ℝ}
  (hd₁ : d₁ ∈ Ioo (0 : ℝ) 1)
  (hd₂ : d₂ ∈ Ioo (0 : ℝ) 1)
  (horder : d₁ ≥ d₂) :
  f d₁ ω ≤ f d₂ ω := by
  rw [f_eq hd₁, f_eq hd₂]
  set c : ℝ := Real.cos (2 * π * ω)
  set D₁ : ℝ := 1 - 2 * d₁ * c + d₁ ^ 2
  set D₂ : ℝ := 1 - 2 * d₂ * c + d₂ ^ 2
  have hc : c ≤ 1 := Real.cos_le_one (2 * π * ω)
  have hD₁ : 0 < D₁ := by
    have hsq : 0 < (1 - d₁) ^ 2 := sq_pos_of_pos (by linarith [hd₁.2])
    dsimp only [D₁]
    nlinarith [hd₁.1, hc]
  have hD₂ : 0 < D₂ := by
    have hsq : 0 < (1 - d₂) ^ 2 := sq_pos_of_pos (by linarith [hd₂.2])
    dsimp only [D₂]
    nlinarith [hd₂.1, hc]
  refine le_of_mul_le_mul_right ?_ (mul_pos hD₁ hD₂)
  have h1 : (1 - d₁) ^ 2 / D₁ * (D₁ * D₂) = (1 - d₁) ^ 2 * D₂ := by
    field_simp [hD₁.ne']
  have h2 : (1 - d₂) ^ 2 / D₂ * (D₁ * D₂) = (1 - d₂) ^ 2 * D₁ := by
    field_simp [hD₂.ne']
  rw [h1, h2]
  have hprod : 0 ≤ 2 * (1 - c) * (d₁ - d₂) * (1 - d₁ * d₂) := by
    have h1c : 0 ≤ 1 - c := by linarith
    have hd12 : 0 ≤ d₁ - d₂ := by linarith
    have h1d12 : 0 ≤ 1 - d₁ * d₂ := by nlinarith [hd₁.1, hd₁.2, hd₂.1, hd₂.2]
    positivity
  have hdiff : (1 - d₂) ^ 2 * D₁ - (1 - d₁) ^ 2 * D₂ =
      2 * (1 - c) * (d₁ - d₂) * (1 - d₁ * d₂) := by
    dsimp only [D₁, D₂]
    ring
  linarith