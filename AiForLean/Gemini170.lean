import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

/--
Command:
python afl/load_data.py lean.jsonl -n 170 -p main_prompt.md
--/

theorem problem_477497
  (x y : ℕ → ℝ)
  (hx0 : x 0 = 1) (hx1999 : x 1999 = 1)
  (hy0 : y 0 = 1) (hy1999 : y 1999 = 1)
  (hxpos : ∀ i, i ≤ 1999 → 0 < x i)
  (hypos : ∀ i, i ≤ 1999 → 0 < y i)
  (hxrec :
    ∀ i, 1 ≤ i → i ≤ 1998 →
      x i = 2 * ((x (i - 1) * x (i + 1)) ^ (1/4 : ℝ)))
  (hyrec :
    ∀ i, 1 ≤ i → i ≤ 1998 →
      y i = 2 * ((y (i - 1) * y (i + 1)) ^ (1/4 : ℝ))) :
  ∀ i, i ≤ 1999 → x i = y i := by
  have hxlog : ∀ i, 1 ≤ i → i ≤ 1998 →
      Real.log (x i) = Real.log 2 + (1 / 4 : ℝ) * (Real.log (x (i - 1)) + Real.log (x (i + 1))) := by
    intro i hi1 hi2
    have h1 : 0 < x (i - 1) := hxpos (i - 1) (by omega)
    have h2 : 0 < x (i + 1) := hxpos (i + 1) (by omega)
    have hprod : 0 < x (i - 1) * x (i + 1) := mul_pos h1 h2
    have hpow : 0 < (x (i - 1) * x (i + 1)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hprod (1 / 4 : ℝ)
    have hrec := congr_arg Real.log (hxrec i hi1 hi2)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpow.ne',
        Real.log_rpow hprod (1 / 4 : ℝ),
        Real.log_mul h1.ne' h2.ne'] at hrec
    exact hrec
  have hylog : ∀ i, 1 ≤ i → i ≤ 1998 →
      Real.log (y i) = Real.log 2 + (1 / 4 : ℝ) * (Real.log (y (i - 1)) + Real.log (y (i + 1))) := by
    intro i hi1 hi2
    have h1 : 0 < y (i - 1) := hypos (i - 1) (by omega)
    have h2 : 0 < y (i + 1) := hypos (i + 1) (by omega)
    have hprod : 0 < y (i - 1) * y (i + 1) := mul_pos h1 h2
    have hpow : 0 < (y (i - 1) * y (i + 1)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hprod (1 / 4 : ℝ)
    have hrec := congr_arg Real.log (hyrec i hi1 hi2)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpow.ne',
        Real.log_rpow hprod (1 / 4 : ℝ),
        Real.log_mul h1.ne' h2.ne'] at hrec
    exact hrec
  let d : ℕ → ℝ := fun i => Real.log (x i) - Real.log (y i)
  have hd0 : d 0 = 0 := by
    simp [d, hx0, hy0]
  have hd1999 : d 1999 = 0 := by
    simp [d, hx1999, hy1999]
  have hd_rec : ∀ i, 1 ≤ i → i ≤ 1998 → 4 * d i = d (i - 1) + d (i + 1) := by
    intro i hi1 hi2
    have hx := hxlog i hi1 hi2
    have hy := hylog i hi1 hi2
    dsimp [d]
    linarith
  let cp : ℕ → ℝ × ℝ := Nat.rec (0, 1) (fun _ p => (p.2, 4 * p.2 - p.1))
  let c : ℕ → ℝ := fun n => (cp n).1
  have hc0 : c 0 = 0 := rfl
  have hc1 : c 1 = 1 := rfl
  have hc2 : ∀ n, c (n + 2) = 4 * c (n + 1) - c n := fun _ => rfl
  have hc_mono : ∀ n, 0 ≤ c n ∧ c n < c (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hc0, hc1]
      norm_num
    | succ k ih =>
      obtain ⟨hk0, hk1⟩ := ih
      refine ⟨by linarith, ?_⟩
      rw [hc2]
      linarith
  have hc_pos : ∀ n, 1 ≤ n → 0 < c n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm]
    obtain ⟨hm0, hm1⟩ := hc_mono m
    linarith
  have hd_eq : ∀ i, i ≤ 1999 → d i = c i * d 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases i with _ | _ | k
      · rw [hd0, hc0, zero_mul]
      · rw [hc1, one_mul]
      · have hk1 : 1 ≤ k + 1 := by omega
        have hk2 : k + 1 ≤ 1998 := by omega
        have hrec := hd_rec (k + 1) hk1 hk2
        have hidx1 : k + 1 - 1 = k := by omega
        have hidx2 : k + 1 + 1 = k + 2 := by omega
        rw [hidx1, hidx2] at hrec
        have ih1 : d k = c k * d 1 := ih k (by omega) (by omega)
        have ih2 : d (k + 1) = c (k + 1) * d 1 := ih (k + 1) (by omega) (by omega)
        rw [ih1, ih2] at hrec
        rw [hc2]
        linear_combination -hrec
  have hd1999_eq : d 1999 = c 1999 * d 1 := hd_eq 1999 (le_refl 1999)
  rw [hd1999] at hd1999_eq
  have hc1999_ne : c 1999 ≠ 0 := (hc_pos 1999 (by norm_num)).ne'
  have hd1 : d 1 = 0 := (mul_eq_zero.mp hd1999_eq.symm).resolve_left hc1999_ne
  intro i hi
  have hdi : d i = 0 := by
    rw [hd_eq i hi, hd1, mul_zero]
  have hlog : Real.log (x i) = Real.log (y i) := sub_eq_zero.mp hdi
  calc
    x i = Real.exp (Real.log (x i)) := (Real.exp_log (hxpos i hi)).symm
    _ = Real.exp (Real.log (y i)) := by rw [hlog]
    _ = y i := Real.exp_log (hypos i hi)
