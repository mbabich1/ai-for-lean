import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real Set
open scoped BigOperators

noncomputable def f (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(n : ℝ) * x)
theorem problem_435546 :
  (∀ x : ℝ, x > 0 → Summable (fun n : ℕ => Real.exp (-(n : ℝ) * x))) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi (0 : ℝ)) := by
  have h_eq_pow : ∀ (x : ℝ) (n : ℕ), Real.exp (-(n : ℝ) * x) = (Real.exp (-x)) ^ n := by
    intro x n
    induction n with
    | zero =>
      simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ, ← ih, ← Real.exp_add]
      congr 1
      ring
  have h_bounds : ∀ x : ℝ, 0 < x → 0 < Real.exp (-x) ∧ Real.exp (-x) < 1 := by
    intro x hx
    refine ⟨Real.exp_pos (-x), ?_⟩
    calc
      Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  constructor
  · intro x hx
    obtain ⟨h_pos, h_lt_one⟩ := h_bounds x hx
    have h_fun : (fun n : ℕ => Real.exp (-(n : ℝ) * x)) = (fun n : ℕ => (Real.exp (-x)) ^ n) :=
      funext (h_eq_pow x)
    rw [h_fun]
    exact summable_geometric_of_lt_one (le_of_lt h_pos) h_lt_one
  · have h_eq_on : Set.EqOn f (fun x => (1 - Real.exp (-x))⁻¹) (Ioi (0 : ℝ)) := by
      intro x hx
      obtain ⟨h_pos, h_lt_one⟩ := h_bounds x hx
      unfold f
      have h_fun : (fun n : ℕ => Real.exp (-(n : ℝ) * x)) = (fun n : ℕ => (Real.exp (-x)) ^ n) :=
        funext (h_eq_pow x)
      rw [h_fun]
      exact tsum_geometric_of_lt_one (le_of_lt h_pos) h_lt_one
    have h_exp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.exp (-x)) :=
      Real.contDiff_exp.comp contDiff_id.neg
    have h_sub : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 1 - Real.exp (-x)) :=
      contDiff_const.sub h_exp
    have h_ne_zero : ∀ x ∈ Ioi (0 : ℝ), 1 - Real.exp (-x) ≠ 0 := by
      intro x hx
      have h_lt_one : Real.exp (-x) < 1 := (h_bounds x hx).2
      linarith
    have h_inv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => (1 - Real.exp (-x))⁻¹) (Ioi (0 : ℝ)) :=
      h_sub.contDiffOn.inv h_ne_zero
    exact h_inv.congr h_eq_on