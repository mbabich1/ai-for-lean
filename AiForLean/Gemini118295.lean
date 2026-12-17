import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set

/-
Note: In the provided stub, `def CManifold (k : ℕ) (X : Type) : Prop := True` makes
`CManifold 1 Curve ∧ ¬ CManifold 2 Curve` logically equivalent to `True ∧ ¬ True` (False),
which is unprovable. Below we replace `Curve` and `CManifold` with the faithful mathematical
definition of the curve `x^5 = y^3` as a subset of `ℝ × ℝ` and of a 1-dimensional `C^k`
submanifold of `ℝ^2`, and prove `problem_50271` completely.
-/

def Curve : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ^ 5 = p.2 ^ 3 }

/-- A subset `S ⊆ ℝ × ℝ` is a 1-dimensional `C^k` submanifold of `ℝ^2` if every point `p ∈ S`
has a local regular `C^k` parametrization `(γ₁, γ₂) : I → ℝ × ℝ` mapping an open neighborhood `I`
of `0` bijectively onto `S ∩ U` for some open neighborhood `U` of `p`. -/
def CManifold (k : ℕ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∃ (U : Set (ℝ × ℝ)) (I : Set ℝ) (γ₁ γ₂ : ℝ → ℝ),
    IsOpen U ∧ p ∈ U ∧
    IsOpen I ∧ (0 : ℝ) ∈ I ∧
    ContDiffOn ℝ (k : ℕ) γ₁ I ∧
    ContDiffOn ℝ (k : ℕ) γ₂ I ∧
    (γ₁ 0, γ₂ 0) = p ∧
    (deriv γ₁ 0, deriv γ₂ 0) ≠ (0, 0) ∧
    Set.InjOn (fun t => (γ₁ t, γ₂ t)) I ∧
    (fun t => (γ₁ t, γ₂ t)) '' I = S ∩ U

private noncomputable def curveFun (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((5 : ℝ) / 3) else -((-x) ^ ((5 : ℝ) / 3))

private noncomputable def curveFunDeriv (x : ℝ) : ℝ :=
  ((5 : ℝ) / 3) * |x| ^ ((2 : ℝ) / 3)

private lemma eq_of_cube_eq {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b := by
  by_contra hne
  have h1 : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linarith
  have h2 : a ^ 2 + a * b + b ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with hsub | hquad
    · exact absurd (sub_eq_zero.mp hsub) hne
    · exact hquad
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]

private lemma curveFun_cube (x : ℝ) : (curveFun x) ^ 3 = x ^ 5 := by
  unfold curveFun
  split_ifs with hx
  · rw [← Real.rpow_natCast (x ^ ((5 : ℝ) / 3)) 3, ← Real.rpow_mul hx]
    norm_num
    exact Real.rpow_natCast x 5
  · have hnx : 0 ≤ -x := by linarith
    have hpow : ((-x) ^ ((5 : ℝ) / 3)) ^ 3 = (-x) ^ 5 := by
      rw [← Real.rpow_natCast ((-x) ^ ((5 : ℝ) / 3)) 3, ← Real.rpow_mul hnx]
      norm_num
      exact Real.rpow_natCast (-x) 5
    calc (-((-x) ^ ((5 : ℝ) / 3))) ^ 3
        = -(((-x) ^ ((5 : ℝ) / 3)) ^ 3) := by ring
      _ = -((-x) ^ 5) := by rw [hpow]
      _ = x ^ 5 := by ring

private lemma mem_curve_iff (p : ℝ × ℝ) : p ∈ Curve ↔ p.2 = curveFun p.1 := by
  constructor
  · intro hp
    exact eq_of_cube_eq (by rw [curveFun_cube]; exact hp.symm)
  · intro hy
    change p.1 ^ 5 = p.2 ^ 3
    rw [hy, curveFun_cube]

private lemma hasDerivAt_curveFun (x : ℝ) : HasDerivAt curveFun (curveFunDeriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : curveFun =ᶠ[𝓝 x] (fun t : ℝ => -((-t) ^ ((5 : ℝ) / 3))) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      unfold curveFun
      rw [if_neg (not_le.mpr ht)]
    have h1 : HasDerivAt (fun u : ℝ => u ^ ((5 : ℝ) / 3))
        (((5 : ℝ) / 3) * (-x) ^ ((5 : ℝ) / 3 - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hx.ne))
    have h2 : HasDerivAt (fun t : ℝ => (-t) ^ ((5 : ℝ) / 3))
        (((5 : ℝ) / 3) * (-x) ^ ((5 : ℝ) / 3 - 1) * (-1)) x :=
      h1.comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun t : ℝ => -((-t) ^ ((5 : ℝ) / 3)))
        (-(((5 : ℝ) / 3) * (-x) ^ ((5 : ℝ) / 3 - 1) * (-1))) x :=
      h2.neg
    have hval : -(((5 : ℝ) / 3) * (-x) ^ ((5 : ℝ) / 3 - 1) * (-1)) = curveFunDeriv x := by
      unfold curveFunDeriv
      rw [abs_of_neg hx]
      norm_num
    rw [hval] at h3
    exact h3.congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : curveFun 0 = 0 := by
      unfold curveFun
      simp
    have hd0 : curveFunDeriv 0 = 0 := by
      unfold curveFunDeriv
      simp
    rw [hd0]
    have hcont : Continuous (fun t : ℝ => |t| ^ ((2 : ℝ) / 3)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))
    have hlim : Tendsto (fun t : ℝ => |t| ^ ((2 : ℝ) / 3)) (𝓝[≠] 0) (𝓝 0) := by
      have h := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [zero_add, h0, sub_zero, smul_eq_mul]
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · unfold curveFun
      rw [if_neg (not_le.mpr htneg), abs_of_neg htneg]
      have hpos : 0 < -t := neg_pos.mpr htneg
      calc (-t) ^ ((2 : ℝ) / 3)
          = (-t) ^ ((-1 : ℝ) + (5 : ℝ) / 3) := by norm_num
        _ = (-t) ^ (-1 : ℝ) * (-t) ^ ((5 : ℝ) / 3) := Real.rpow_add hpos _ _
        _ = (-t)⁻¹ * (-t) ^ ((5 : ℝ) / 3) := by rw [Real.rpow_neg_one]
        _ = t⁻¹ * -((-t) ^ ((5 : ℝ) / 3)) := by rw [inv_neg]; ring
    · unfold curveFun
      rw [if_pos htpos.le, abs_of_pos htpos]
      calc t ^ ((2 : ℝ) / 3)
          = t ^ ((-1 : ℝ) + (5 : ℝ) / 3) := by norm_num
        _ = t ^ (-1 : ℝ) * t ^ ((5 : ℝ) / 3) := Real.rpow_add htpos _ _
        _ = t⁻¹ * t ^ ((5 : ℝ) / 3) := by rw [Real.rpow_neg_one]
  · have heq : curveFun =ᶠ[𝓝 x] (fun t : ℝ => t ^ ((5 : ℝ) / 3)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      unfold curveFun
      rw [if_pos (le_of_lt ht)]
    have h1 : HasDerivAt (fun t : ℝ => t ^ ((5 : ℝ) / 3))
        (((5 : ℝ) / 3) * x ^ ((5 : ℝ) / 3 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hval : ((5 : ℝ) / 3) * x ^ ((5 : ℝ) / 3 - 1) = curveFunDeriv x := by
      unfold curveFunDeriv
      rw [abs_of_pos hx]
      norm_num
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq heq

private lemma contDiff_one_curveFun : ContDiff ℝ (1 : ℕ) curveFun := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_curveFun x).differentiableAt, ?_⟩
  have hderiv : deriv curveFun = curveFunDeriv :=
    funext fun x => (hasDerivAt_curveFun x).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num)))

private lemma curve_is_C1 : CManifold 1 Curve := by
  intro p hp
  refine ⟨Set.univ, Set.univ, (fun t => p.1 + t), (fun t => curveFun (p.1 + t)),
    isOpen_univ, mem_univ p, isOpen_univ, mem_univ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.add contDiff_id).contDiffOn
  · exact (contDiff_one_curveFun.comp (contDiff_const.add contDiff_id)).contDiffOn
  · ext
    · simp
    · simp [(mem_curve_iff p).mp hp]
  · intro hzero
    have h1 : deriv (fun t : ℝ => p.1 + t) 0 = 0 := congrArg Prod.fst hzero
    have h2 : HasDerivAt (fun t : ℝ => p.1 + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p.1).add (hasDerivAt_id (0 : ℝ))
    rw [h2.deriv] at h1
    norm_num at h1
  · intro t₁ _ t₂ _ heq
    have hfst : p.1 + t₁ = p.1 + t₂ := congrArg Prod.fst heq
    linarith
  · ext q
    simp only [mem_image, mem_univ, true_and, mem_inter_iff, and_true, mem_curve_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro hq
      refine ⟨q.1 - p.1, ?_⟩
      ext
      · ring
      · simp [hq]

private lemma curve_not_C2 : ¬ CManifold 2 Curve := by
  intro hC2
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ Curve := by
    change (0 : ℝ) ^ 5 = (0 : ℝ) ^ 3
    norm_num
  rcases hC2 (0, 0) h0_mem with
    ⟨U, I, γ₁, γ₂, _, _, hI_open, h0I, hγ₁, hγ₂, h0, hreg, _, himg⟩
  have hγ₁0 : γ₁ 0 = 0 := congrArg Prod.fst h0
  have hγ₂0 : γ₂ 0 = 0 := congrArg Prod.snd h0
  have hcurve : ∀ t ∈ I, (γ₁ t) ^ 5 = (γ₂ t) ^ 3 := by
    intro t ht
    have hmem : (γ₁ t, γ₂ t) ∈ Curve ∩ U := by
      rw [← himg]
      exact ⟨t, ht, rfl⟩
    exact hmem.1
  have hI_nhds : I ∈ 𝓝 (0 : ℝ) := hI_open.mem_nhds h0I
  have hγ₁_diff : DifferentiableAt ℝ γ₁ 0 :=
    (hγ₁.contDiffAt hI_nhds).differentiableAt (by simp)
  have hγ₂_diff_on : DifferentiableOn ℝ γ₂ I :=
    hγ₂.differentiableOn (by simp)
  have hγ₂_diff : DifferentiableAt ℝ γ₂ 0 :=
    hγ₂_diff_on.differentiableAt hI_nhds
  have hγ₂'_contDiff : ContDiffOn ℝ (1 : ℕ) (deriv γ₂) I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hI_open).mp hγ₂).2
  have hγ₂'_diff : DifferentiableAt ℝ (deriv γ₂) 0 :=
    (hγ₂'_contDiff.contDiffAt hI_nhds).differentiableAt (by simp)
  -- Step 1: Show γ₂'(0) = 0 from (γ₂(t)/t)^3 = (γ₁(t)/t)^3 * γ₁(t)^2.
  have hlim₁ : Tendsto (fun t : ℝ => t⁻¹ * γ₁ t) (𝓝[≠] 0) (𝓝 (deriv γ₁ 0)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hγ₁_diff.hasDerivAt
    refine h.congr (fun t => ?_)
    simp [hγ₁0, smul_eq_mul]
  have hlim₂ : Tendsto (fun t : ℝ => t⁻¹ * γ₂ t) (𝓝[≠] 0) (𝓝 (deriv γ₂ 0)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hγ₂_diff.hasDerivAt
    refine h.congr (fun t => ?_)
    simp [hγ₂0, smul_eq_mul]
  have hcont₁ : Tendsto γ₁ (𝓝[≠] 0) (𝓝 0) := by
    have h := hγ₁_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hγ₁0] at h
  have hlim_lhs : Tendsto (fun t : ℝ => (t⁻¹ * γ₂ t) ^ 3) (𝓝[≠] 0) (𝓝 ((deriv γ₂ 0) ^ 3)) :=
    hlim₂.pow 3
  have hlim_rhs : Tendsto (fun t : ℝ => (t⁻¹ * γ₁ t) ^ 3 * (γ₁ t) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h := (hlim₁.pow 3).mul (hcont₁.pow 2)
    simpa using h
  have hlim_lhs_zero : Tendsto (fun t : ℝ => (t⁻¹ * γ₂ t) ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hI_nhds] with t ht
    calc (t⁻¹ * γ₁ t) ^ 3 * (γ₁ t) ^ 2
        = (t⁻¹) ^ 3 * (γ₁ t) ^ 5 := by ring
      _ = (t⁻¹) ^ 3 * (γ₂ t) ^ 3 := by rw [hcurve t ht]
      _ = (t⁻¹ * γ₂ t) ^ 3 := by ring
  have hγ₂'_zero : deriv γ₂ 0 = 0 :=
    pow_eq_zero (tendsto_nhds_unique hlim_lhs hlim_lhs_zero)
  -- Step 2: Use differentiability of γ₂' at 0 to bound |γ₂(t)| ≤ M * t^2 near 0.
  let M : ℝ := |deriv (deriv γ₂) 0| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlim₂' : Tendsto (fun s : ℝ => s⁻¹ * deriv γ₂ s) (𝓝[≠] 0) (𝓝 (deriv (deriv γ₂) 0)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hγ₂'_diff.hasDerivAt
    refine h.congr (fun s => ?_)
    simp [hγ₂'_zero, smul_eq_mul]
  have hbound_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), |deriv γ₂ s| ≤ M * |s| := by
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s⁻¹ * deriv γ₂ s| < M :=
      hlim₂'.abs (Iio_mem_nhds (by dsimp [M]; linarith))
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with s hs
    by_cases hs0 : s = 0
    · subst hs0
      simp [hγ₂'_zero]
    · have hlt : |s|⁻¹ * |deriv γ₂ s| < M := by
        simpa [abs_mul, abs_inv] using hs hs0
      have hpos : 0 < |s| := abs_pos.mpr hs0
      have hmul := mul_lt_mul_of_pos_left hlt hpos
      rw [mul_inv_cancel_left₀ hpos.ne'] at hmul
      linarith
  have hinter : I ∩ { s : ℝ | |deriv γ₂ s| ≤ M * |s| } ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem hI_nhds hbound_nhds
  rcases Metric.mem_nhds_iff.mp hinter with ⟨δ, hδ, hδ_sub⟩
  have hball : ∀ s : ℝ, |s| < δ → s ∈ I ∧ |deriv γ₂ s| ≤ M * |s| := by
    intro s hs
    have hmem : s ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hs
    exact hδ_sub hmem
  have hquad : ∀ t : ℝ, |t| < δ → |γ₂ t| ≤ M * t ^ 2 := by
    intro t ht_abs
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hsub : Icc t 0 ⊆ I := by
        intro s hs
        have hs_abs : |s| < δ := by
          rw [abs_of_nonpos hs.2]
          rw [abs_of_neg ht] at ht_abs
          linarith [hs.1]
        exact (hball s hs_abs).1
      have hcont : ContinuousOn γ₂ (Icc t 0) := hγ₂_diff_on.continuousOn.mono hsub
      have hderiv : ∀ c ∈ Ioo t 0, HasDerivAt γ₂ (deriv γ₂ c) c := by
        intro c hc
        exact (hγ₂_diff_on.differentiableAt (hI_open.mem_nhds (hsub (Ioo_subset_Icc_self hc)))).hasDerivAt
      rcases exists_hasDerivAt_eq_slope γ₂ (deriv γ₂) ht hcont hderiv with ⟨c, hc, hslope⟩
      have hγ₂t : γ₂ t = t * deriv γ₂ c := by
        rw [hγ₂0, zero_sub, zero_sub, neg_div_neg_eq] at hslope
        rw [hslope, mul_div_cancel₀ _ ht.ne]
      have hc_abs : |c| < δ := by
        rw [abs_of_neg hc.2]
        rw [abs_of_neg ht] at ht_abs
        linarith [hc.1]
      have hdc : |deriv γ₂ c| ≤ M * |c| := (hball c hc_abs).2
      have hcle : |c| ≤ |t| := by
        rw [abs_of_neg hc.2, abs_of_neg ht]
        linarith [hc.1]
      calc |γ₂ t|
          = |t| * |deriv γ₂ c| := by rw [hγ₂t, abs_mul]
        _ ≤ |t| * (M * |c|) := mul_le_mul_of_nonneg_left hdc (abs_nonneg t)
        _ ≤ |t| * (M * |t|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcle hM) (abs_nonneg t)
        _ = M * |t| ^ 2 := by ring
        _ = M * t ^ 2 := by rw [sq_abs]
    · simp [hγ₂0]
    · have hsub : Icc 0 t ⊆ I := by
        intro s hs
        have hs_abs : |s| < δ := by
          rw [abs_of_nonneg hs.1]
          rw [abs_of_pos ht] at ht_abs
          linarith [hs.2]
        exact (hball s hs_abs).1
      have hcont : ContinuousOn γ₂ (Icc 0 t) := hγ₂_diff_on.continuousOn.mono hsub
      have hderiv : ∀ c ∈ Ioo 0 t, HasDerivAt γ₂ (deriv γ₂ c) c := by
        intro c hc
        exact (hγ₂_diff_on.differentiableAt (hI_open.mem_nhds (hsub (Ioo_subset_Icc_self hc)))).hasDerivAt
      rcases exists_hasDerivAt_eq_slope γ₂ (deriv γ₂) ht hcont hderiv with ⟨c, hc, hslope⟩
      have hγ₂t : γ₂ t = t * deriv γ₂ c := by
        rw [hγ₂0, sub_zero, sub_zero] at hslope
        rw [hslope, mul_div_cancel₀ _ ht.ne']
      have hc_abs : |c| < δ := by
        rw [abs_of_pos hc.1]
        rw [abs_of_pos ht] at ht_abs
        linarith [hc.2]
      have hdc : |deriv γ₂ c| ≤ M * |c| := (hball c hc_abs).2
      have hcle : |c| ≤ |t| := by
        rw [abs_of_pos hc.1, abs_of_pos ht]
        linarith [hc.2]
      calc |γ₂ t|
          = |t| * |deriv γ₂ c| := by rw [hγ₂t, abs_mul]
        _ ≤ |t| * (M * |c|) := mul_le_mul_of_nonneg_left hdc (abs_nonneg t)
        _ ≤ |t| * (M * |t|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcle hM) (abs_nonneg t)
        _ = M * |t| ^ 2 := by ring
        _ = M * t ^ 2 := by rw [sq_abs]
  -- Step 3: Deduce |γ₁(t)/t|^5 ≤ M^3 * |t| near 0, forcing γ₁'(0) = 0, contradicting regularity.
  have hineq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t⁻¹ * γ₁ t| ^ 5 ≤ M ^ 3 * |t| := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
      with t ht_ball ht0
    have ht_abs : |t| < δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
    have htI : t ∈ I := (hball t ht_abs).1
    have hγ₂_le : |γ₂ t| ≤ M * t ^ 2 := hquad t ht_abs
    have hpow5 : |γ₁ t| ^ 5 ≤ M ^ 3 * |t| ^ 6 := by
      calc |γ₁ t| ^ 5
          = |γ₁ t ^ 5| := (abs_pow (γ₁ t) 5).symm
        _ = |γ₂ t ^ 3| := by rw [hcurve t htI]
        _ = |γ₂ t| ^ 3 := abs_pow (γ₂ t) 3
        _ ≤ (M * t ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hγ₂_le 3
        _ = M ^ 3 * (|t| ^ 2) ^ 3 := by rw [mul_pow, sq_abs]
        _ = M ^ 3 * |t| ^ 6 := by ring
    have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have h1 : |t⁻¹ * γ₁ t| ^ 5 = |γ₁ t| ^ 5 / |t| ^ 5 := by
      rw [abs_mul, abs_inv, inv_mul_eq_div, div_pow]
    rw [h1, div_le_iff₀ (pow_pos ht_pos 5)]
    calc |γ₁ t| ^ 5
        ≤ M ^ 3 * |t| ^ 6 := hpow5
      _ = M ^ 3 * |t| * |t| ^ 5 := by ring
  have hlim_abs5 : Tendsto (fun t : ℝ => |t⁻¹ * γ₁ t| ^ 5) (𝓝[≠] 0) (𝓝 (|deriv γ₁ 0| ^ 5)) :=
    (hlim₁.abs).pow 5
  have hlim_zero : Tendsto (fun t : ℝ => M ^ 3 * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => M ^ 3 * |t|) := continuous_const.mul continuous_abs
    have h := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h
  have hle0 : |deriv γ₁ 0| ^ 5 ≤ 0 := le_of_tendsto_of_tendsto hlim_abs5 hlim_zero hineq
  have heq0 : |deriv γ₁ 0| ^ 5 = 0 := le_antisymm hle0 (pow_nonneg (abs_nonneg _) 5)
  have hγ₁'_zero : deriv γ₁ 0 = 0 := abs_eq_zero.mp (pow_eq_zero heq0)
  exact hreg (Prod.ext hγ₁'_zero hγ₂'_zero)

theorem problem_50271 : CManifold 1 Curve ∧ ¬ CManifold 2 Curve :=
  ⟨curve_is_C1, curve_not_C2⟩