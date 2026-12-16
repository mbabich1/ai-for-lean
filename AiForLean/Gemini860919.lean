import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def IsInt (q : ℚ) : Prop := ∃ z : ℤ, q = (z : ℚ)
theorem problem_273480 (k : ℕ) (hk : 0 < k) :
  IsInt ((k : ℚ) ^ 7 / 7
         + (k : ℚ) ^ 5 / 5
         + (2 * (k : ℚ) ^ 3) / 3
         - (k : ℚ) / 105) := by
  have h_fermat3 : ∀ n : ℕ, (3 : ℤ) ∣ (n : ℤ) ^ 3 - (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      push_cast
      have h_eq : ((m : ℤ) + 1) ^ 3 - ((m : ℤ) + 1) =
          ((m : ℤ) ^ 3 - (m : ℤ)) + 3 * ((m : ℤ) ^ 2 + (m : ℤ)) := by
        ring
      rw [h_eq]
      exact dvd_add ih (dvd_mul_right 3 _)

  have h_fermat5 : ∀ n : ℕ, (5 : ℤ) ∣ (n : ℤ) ^ 5 - (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      push_cast
      have h_eq : ((m : ℤ) + 1) ^ 5 - ((m : ℤ) + 1) =
          ((m : ℤ) ^ 5 - (m : ℤ)) + 5 * ((m : ℤ) ^ 4 + 2 * (m : ℤ) ^ 3 + 2 * (m : ℤ) ^ 2 + (m : ℤ)) := by
        ring
      rw [h_eq]
      exact dvd_add ih (dvd_mul_right 5 _)

  have h_fermat7 : ∀ n : ℕ, (7 : ℤ) ∣ (n : ℤ) ^ 7 - (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      push_cast
      have h_eq : ((m : ℤ) + 1) ^ 7 - ((m : ℤ) + 1) =
          ((m : ℤ) ^ 7 - (m : ℤ)) + 7 * ((m : ℤ) ^ 6 + 3 * (m : ℤ) ^ 5 + 5 * (m : ℤ) ^ 4 + 5 * (m : ℤ) ^ 3 + 3 * (m : ℤ) ^ 2 + (m : ℤ)) := by
        ring
      rw [h_eq]
      exact dvd_add ih (dvd_mul_right 7 _)

  set N : ℤ := 15 * (k : ℤ) ^ 7 + 21 * (k : ℤ) ^ 5 + 70 * (k : ℤ) ^ 3 - (k : ℤ)

  have h3 : (3 : ℤ) ∣ N := by
    have h_eq : N = 3 * (5 * (k : ℤ) ^ 7 + 7 * (k : ℤ) ^ 5 + 23 * (k : ℤ) ^ 3) + ((k : ℤ) ^ 3 - (k : ℤ)) := by
      dsimp [N]
      ring
    rw [h_eq]
    exact dvd_add (dvd_mul_right 3 _) (h_fermat3 k)

  have h5 : (5 : ℤ) ∣ N := by
    have h_eq : N = 5 * (3 * (k : ℤ) ^ 7 + 4 * (k : ℤ) ^ 5 + 14 * (k : ℤ) ^ 3) + ((k : ℤ) ^ 5 - (k : ℤ)) := by
      dsimp [N]
      ring
    rw [h_eq]
    exact dvd_add (dvd_mul_right 5 _) (h_fermat5 k)

  have h7 : (7 : ℤ) ∣ N := by
    have h_eq : N = 7 * (2 * (k : ℤ) ^ 7 + 3 * (k : ℤ) ^ 5 + 10 * (k : ℤ) ^ 3) + ((k : ℤ) ^ 7 - (k : ℤ)) := by
      dsimp [N]
      ring
    rw [h_eq]
    exact dvd_add (dvd_mul_right 7 _) (h_fermat7 k)

  rcases h3 with ⟨a, ha⟩
  rcases h5 with ⟨b, hb⟩
  rcases h7 with ⟨c, hc⟩
  let z : ℤ := -a + b + c
  have hz : N = 105 * z := by
    dsimp [z]
    linarith [ha, hb, hc]

  refine ⟨z, ?_⟩
  have hcast := congrArg (fun x : ℤ => (x : ℚ)) hz
  dsimp [N] at hcast
  push_cast at hcast
  calc
    (k : ℚ) ^ 7 / 7 + (k : ℚ) ^ 5 / 5 + (2 * (k : ℚ) ^ 3) / 3 - (k : ℚ) / 105
      = (15 * (k : ℚ) ^ 7 + 21 * (k : ℚ) ^ 5 + 70 * (k : ℚ) ^ 3 - (k : ℚ)) / 105 := by ring
    _ = (105 * (z : ℚ)) / 105 := by rw [hcast]
    _ = (z : ℚ) := by ring