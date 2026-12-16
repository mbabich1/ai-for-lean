import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

noncomputable def Par (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, 2 ^ k = n then Nat.find h else 0

theorem problem_122663 (N : ℕ) : Par (2 ^ N) = N := by
  have h_exists : ∃ k : ℕ, 2 ^ k = 2 ^ N := ⟨N, rfl⟩
  unfold Par
  rw [dif_pos h_exists]
  have h_pos : ∀ n : ℕ, 0 < 2 ^ n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.pow_zero]
      omega
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  have h_inj : ∀ a b : ℕ, 2 ^ a = 2 ^ b → a = b := by
    intro a
    induction a with
    | zero =>
      intro b hab
      cases b with
      | zero => rfl
      | succ b' =>
        rw [Nat.pow_zero, Nat.pow_succ] at hab
        have hb' := h_pos b'
        omega
    | succ a' ih =>
      intro b hab
      cases b with
      | zero =>
        rw [Nat.pow_succ, Nat.pow_zero] at hab
        have ha' := h_pos a'
        omega
      | succ b' =>
        rw [Nat.pow_succ, Nat.pow_succ] at hab
        have h_eq : 2 ^ a' = 2 ^ b' := by omega
        have h_ab : a' = b' := ih b' h_eq
        rw [h_ab]
  apply h_inj
  exact Nat.find_spec h_exists