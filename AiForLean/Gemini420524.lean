import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Finset

theorem problem_313741
  {n : ℕ}
  {Y : Fin n → ℝ}
  {D : Fin n → ℝ}
  {p : ℝ}
  (hD_binary : ∀ i : Fin n, D i = 0 ∨ D i = 1)
  (hp_range : 0 < p ∧ p < 1)
  (hp_eq : p = (Finset.univ.sum (fun i => D i)) / (n : ℝ))
  (h_nt_pos : (Finset.univ.sum (fun i => D i)) ≠ 0)
  (h_nc_pos : (Finset.univ.sum (fun i => (1 - D i))) ≠ 0)
  :
  (1 / (n : ℝ)) *
    (Finset.univ.sum (fun i => Y i * (D i / p - (1 - D i) / (1 - p)))) =
    (1 / (Finset.univ.sum (fun i => D i))) *
      (Finset.univ.sum (fun i => Y i * D i)) -
      (1 / (Finset.univ.sum (fun i => (1 - D i)))) *
        (Finset.univ.sum (fun i => Y i * (1 - D i))) := by
  have hn_ne : (n : ℝ) ≠ 0 := by
    intro h
    rw [h, div_zero] at hp_eq
    linarith [hp_range.1]
  have h_np : (n : ℝ) * p = Finset.univ.sum (fun i : Fin n => D i) := by
    rw [hp_eq]
    field_simp [hn_ne] <;> ring
  have h_nc_eq : Finset.univ.sum (fun i : Fin n => (1 - D i)) =
      (n : ℝ) - Finset.univ.sum (fun i : Fin n => D i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
  have h_n1p : (n : ℝ) * (1 - p) = Finset.univ.sum (fun i : Fin n => (1 - D i)) := by
    rw [h_nc_eq, mul_sub, mul_one, h_np]
  have h_sum_split :
      Finset.univ.sum (fun i : Fin n => Y i * (D i / p - (1 - D i) / (1 - p))) =
      (1 / p) * Finset.univ.sum (fun i : Fin n => Y i * D i) -
      (1 / (1 - p)) * Finset.univ.sum (fun i : Fin n => Y i * (1 - D i)) := by
    have h_term : ∀ i : Fin n,
        Y i * (D i / p - (1 - D i) / (1 - p)) =
        (1 / p) * (Y i * D i) - (1 / (1 - p)) * (Y i * (1 - D i)) := by
      intro i
      ring
    simp_rw [h_term]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h_coeff_t : (1 / (n : ℝ)) * (1 / p) =
      1 / (Finset.univ.sum (fun i : Fin n => D i)) := by
    rw [div_mul_div_comm, one_mul, h_np]
  have h_coeff_c : (1 / (n : ℝ)) * (1 / (1 - p)) =
      1 / (Finset.univ.sum (fun i : Fin n => (1 - D i))) := by
    rw [div_mul_div_comm, one_mul, h_n1p]
  rw [h_sum_split, mul_sub, ← mul_assoc, ← mul_assoc, h_coeff_t, h_coeff_c]