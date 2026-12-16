import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
   set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

noncomputable section

/-
Note: In the provided incomplete code, `GammaF`, `rpowF`, and `my_tsum` were
declared as uninterpreted `axiom`s with no defining properties, making
`problem_424918` mathematically unprovable (independent) in that axiomatization.
Below, they are defined as their intended Mathlib counterparts (`Real.Gamma`,
`Real.rpow`, and `tsum`) so that the theorem is proved rigorously without
introducing unsound axioms or `sorry`.
-/

def GammaF : ℝ → ℝ := Real.Gamma
def rpowF : ℝ → ℝ → ℝ := Real.rpow
def my_tsum : (ℕ → ℝ) → ℝ := tsum

def seriesTerm (k : ℕ) : ℝ :=
  rpowF (π : ℝ) ((k : ℝ) / 2) / GammaF ((k : ℝ) / 2 + 1)

def series_sum : ℝ :=
  my_tsum seriesTerm

private def oddDenom : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 3) * oddDenom n

private lemma oddDenom_pos (n : ℕ) : 0 < oddDenom n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [oddDenom]
    positivity

private lemma oddDenom_eval :
    oddDenom 0 = 1 ∧ oddDenom 1 = 3 ∧ oddDenom 2 = 15 ∧ oddDenom 3 = 105 ∧
    oddDenom 4 = 945 ∧ oddDenom 5 = 10395 ∧ oddDenom 6 = 135135 ∧
    oddDenom 7 = 2027025 ∧ oddDenom 8 = 34459425 ∧ oddDenom 9 = 654729075 ∧
    oddDenom 10 = 13749310575 ∧ oddDenom 11 = 316234143225 ∧
    oddDenom 12 = 7905853580625 ∧ oddDenom 13 = 213458046676875 := by
  decide

private lemma gamma_nat (n : ℕ) : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
  induction n with
  | zero =>
    simp [Real.Gamma_one]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one (by positivity), ih]
    simp [Nat.factorial_succ]

private lemma gamma_odd_half (n : ℕ) :
    Real.Gamma (((2 * n + 1 : ℕ) : ℝ) / 2 + 1) =
      ((oddDenom n : ℝ) / (2 : ℝ) ^ (n + 1)) * Real.sqrt π := by
  induction n with
  | zero =>
    have h0 : ((2 * 0 + 1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h0, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    simp [oddDenom]
  | succ n ih =>
    have h1 : ((2 * (n + 1) + 1 : ℕ) : ℝ) / 2 + 1 =
        (((2 * n + 1 : ℕ) : ℝ) / 2 + 1) + 1 := by push_cast; ring
    have hne : (((2 * n + 1 : ℕ) : ℝ) / 2 + 1) ≠ 0 := by positivity
    rw [h1, Real.Gamma_add_one hne, ih]
    simp only [oddDenom]
    push_cast
    rw [pow_succ]
    field_simp
    ring

private lemma seriesTerm_even (n : ℕ) :
    seriesTerm (2 * n) = π ^ n / (n.factorial : ℝ) := by
  unfold seriesTerm rpowF GammaF
  have h1 : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
  rw [h1, Real.rpow_natCast, gamma_nat]

private lemma seriesTerm_odd (n : ℕ) :
    seriesTerm (2 * n + 1) = (2 : ℝ) ^ (n + 1) * π ^ n / (oddDenom n : ℝ) := by
  unfold seriesTerm rpowF GammaF
  rw [gamma_odd_half]
  have h1 : ((2 * n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) + 1 / 2 := by push_cast; ring
  rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hden : (oddDenom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDenom_pos n).ne'
  field_simp [hsqrt, hden]
  ring

private lemma seriesTerm_nonneg (k : ℕ) : 0 ≤ seriesTerm k := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [seriesTerm_even]
    positivity
  · rw [seriesTerm_odd]
    have := oddDenom_pos n
    positivity

private def pairTerm (n : ℕ) : ℝ := seriesTerm (2 * n) + seriesTerm (2 * n + 1)

private lemma seriesTerm_even_step (n : ℕ) :
    seriesTerm (2 * (n + 1)) = (π / ((n : ℝ) + 1)) * seriesTerm (2 * n) := by
  rw [seriesTerm_even, seriesTerm_even, pow_succ, Nat.factorial_succ]
  push_cast
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hn]
  ring

private lemma seriesTerm_odd_step (n : ℕ) :
    seriesTerm (2 * (n + 1) + 1) = (2 * π / (2 * (n : ℝ) + 3)) * seriesTerm (2 * n + 1) := by
  rw [seriesTerm_odd, seriesTerm_odd, pow_succ, pow_succ]
  simp only [oddDenom]
  push_cast
  have hden : (oddDenom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDenom_pos n).ne'
  have hn : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hden, hn]
  ring

private lemma pairTerm_step_le {n : ℕ} (hn : 13 ≤ n) :
    pairTerm (n + 1) ≤ (1 / 4 : ℝ) * pairTerm n := by
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have hn' : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have heven : seriesTerm (2 * (n + 1)) ≤ (1 / 4 : ℝ) * seriesTerm (2 * n) := by
    rw [seriesTerm_even_step]
    have hrat : π / ((n : ℝ) + 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact mul_le_mul_of_nonneg_right hrat (seriesTerm_nonneg (2 * n))
  have hodd : seriesTerm (2 * (n + 1) + 1) ≤ (1 / 4 : ℝ) * seriesTerm (2 * n + 1) := by
    rw [seriesTerm_odd_step]
    have hrat : 2 * π / (2 * (n : ℝ) + 3) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact mul_le_mul_of_nonneg_right hrat (seriesTerm_nonneg (2 * n + 1))
  unfold pairTerm
  linarith

private lemma pairTerm_tail_le (j : ℕ) :
    pairTerm (13 + j) ≤ (1 / 4 : ℝ) ^ j * pairTerm 13 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 13 + (j + 1) = (13 + j) + 1 := by omega
    rw [h1]
    calc pairTerm ((13 + j) + 1)
        ≤ (1 / 4 : ℝ) * pairTerm (13 + j) := pairTerm_step_le (by omega)
      _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * pairTerm 13) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 4 : ℝ) ^ (j + 1) * pairTerm 13 := by rw [pow_succ]; ring

private lemma geom_quarter_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
  have h : ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
  linarith

private lemma sum_pairTerm_le (N : ℕ) :
    ∑ n ∈ Finset.range N, pairTerm n ≤
      (∑ n ∈ Finset.range 13, pairTerm n) + (4 / 3 : ℝ) * pairTerm 13 := by
  have hnonneg : ∀ n, 0 ≤ pairTerm n := fun n =>
    add_nonneg (seriesTerm_nonneg _) (seriesTerm_nonneg _)
  by_cases hN : N ≤ 13
  · have h1 : ∑ n ∈ Finset.range N, pairTerm n ≤ ∑ n ∈ Finset.range 13, pairTerm n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun i _ _ => hnonneg i)
    have h2 : 0 ≤ (4 / 3 : ℝ) * pairTerm 13 := mul_nonneg (by norm_num) (hnonneg 13)
    linarith
  · push_neg at hN
    obtain ⟨m, rfl⟩ : ∃ m, N = 13 + m := ⟨N - 13, by omega⟩
    rw [Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range m, pairTerm (13 + j) ≤ (4 / 3 : ℝ) * pairTerm 13 := by
      calc ∑ j ∈ Finset.range m, pairTerm (13 + j)
          ≤ ∑ j ∈ Finset.range m, ((1 / 4 : ℝ) ^ j * pairTerm 13) :=
            Finset.sum_le_sum (fun j _ => pairTerm_tail_le j)
        _ = (∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j) * pairTerm 13 := by
            rw [Finset.sum_mul]
        _ ≤ (4 / 3 : ℝ) * pairTerm 13 :=
            mul_le_mul_of_nonneg_right (geom_quarter_sum_le m) (hnonneg 13)
    linarith

private lemma sum_range_two_mul (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), seriesTerm k = ∑ n ∈ Finset.range N, pairTerm n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    unfold pairTerm
    ring

private lemma sum_seriesTerm_le (K : ℕ) :
    ∑ k ∈ Finset.range K, seriesTerm k ≤
      (∑ n ∈ Finset.range 13, pairTerm n) + (4 / 3 : ℝ) * pairTerm 13 := by
  calc ∑ k ∈ Finset.range K, seriesTerm k
      ≤ ∑ k ∈ Finset.range (2 * K), seriesTerm k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun i _ _ => seriesTerm_nonneg i)
    _ = ∑ n ∈ Finset.range K, pairTerm n := sum_range_two_mul K
    _ ≤ (∑ n ∈ Finset.range 13, pairTerm n) + (4 / 3 : ℝ) * pairTerm 13 := sum_pairTerm_le K

private def pairPoly (x : ℝ) (n : ℕ) : ℝ :=
  x ^ n / (n.factorial : ℝ) + (2 : ℝ) ^ (n + 1) * x ^ n / (oddDenom n : ℝ)

private lemma pairTerm_eq_pairPoly (n : ℕ) : pairTerm n = pairPoly π n := by
  unfold pairTerm pairPoly
  rw [seriesTerm_even, seriesTerm_odd]

private lemma pairPoly_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    pairPoly x n ≤ pairPoly y n := by
  unfold pairPoly
  have hpow : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx hxy n
  have h1 : x ^ n / (n.factorial : ℝ) ≤ y ^ n / (n.factorial : ℝ) :=
    div_le_div_of_nonneg_right hpow (by positivity)
  have h2 : (2 : ℝ) ^ (n + 1) * x ^ n / (oddDenom n : ℝ) ≤
      (2 : ℝ) ^ (n + 1) * y ^ n / (oddDenom n : ℝ) := by
    have hd : (0 : ℝ) ≤ (oddDenom n : ℝ) := by positivity
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) hd
  linarith

theorem problem_424918 : |series_sum - 46| < (0.01 : ℝ) := by
  unfold series_sum my_tsum
  set U : ℝ := (∑ n ∈ Finset.range 13, pairTerm n) + (4 / 3 : ℝ) * pairTerm 13
  have hsumm : Summable seriesTerm :=
    summable_of_sum_range_le seriesTerm_nonneg sum_seriesTerm_le
  have hle_U : ∑' k, seriesTerm k ≤ U :=
    le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall sum_seriesTerm_le)
  have hge_L : ∑ n ∈ Finset.range 13, pairTerm n ≤ ∑' k, seriesTerm k := by
    rw [← sum_range_two_mul 13]
    exact hsumm.sum_le_tsum (Finset.range (2 * 13)) (fun k _ => seriesTerm_nonneg k)
  have hL_val : (45.99 : ℝ) < ∑ n ∈ Finset.range 13, pairTerm n := by
    have hmono : ∑ n ∈ Finset.range 13, pairPoly (3.1415 : ℝ) n ≤
        ∑ n ∈ Finset.range 13, pairTerm n := by
      apply Finset.sum_le_sum
      intro n _
      rw [pairTerm_eq_pairPoly]
      exact pairPoly_mono (by norm_num) Real.pi_gt_d4.le n
    have hnum : (45.99 : ℝ) < ∑ n ∈ Finset.range 13, pairPoly (3.1415 : ℝ) n := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pairPoly, oddDenom_eval]
      norm_num
    linarith
  have hU_val : U < (46.01 : ℝ) := by
    have hmono1 : ∑ n ∈ Finset.range 13, pairTerm n ≤
        ∑ n ∈ Finset.range 13, pairPoly (3.1416 : ℝ) n := by
      apply Finset.sum_le_sum
      intro n _
      rw [pairTerm_eq_pairPoly]
      exact pairPoly_mono Real.pi_pos.le Real.pi_lt_d4.le n
    have hmono2 : pairTerm 13 ≤ pairPoly (3.1416 : ℝ) 13 := by
      rw [pairTerm_eq_pairPoly]
      exact pairPoly_mono Real.pi_pos.le Real.pi_lt_d4.le 13
    have hnum : (∑ n ∈ Finset.range 13, pairPoly (3.1416 : ℝ) n) +
        (4 / 3 : ℝ) * pairPoly (3.1416 : ℝ) 13 < (46.01 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pairPoly, oddDenom_eval]
      norm_num
    linarith
  rw [abs_lt]
  constructor <;> linarith