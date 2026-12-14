import Mathlib
import Aesop
import Mathlib.Data.Nat.ModEq
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/--
Command:
python afl/load_data.py lean.jsonl -n 4 -p main_prompt.md
--/

theorem problem_158563 :
  (11 ^ 41 ≡ 11 [MOD 451]) ∧
  (11 ^ 41 ≡ 11 [MOD 41]) ∧
  (11 ^ 41 ≡ 11 [MOD 11]) := by
  -- Step 1: Show 11 ^ 41 ≡ 11 [MOD 41] by repeated squaring to obtain 11 ^ 40 ≡ 1 [MOD 41]
  have h2 : 11 ^ 2 ≡ 39 [MOD 41] := by
    rw [Nat.ModEq]
    norm_num
  have h4 : 11 ^ 4 ≡ 4 [MOD 41] := by
    have h4a : (11 ^ 2) ^ 2 ≡ 39 ^ 2 [MOD 41] := Nat.ModEq.pow 2 h2
    have h4b : 39 ^ 2 ≡ 4 [MOD 41] := by
      rw [Nat.ModEq]
      norm_num
    have h4c : 11 ^ 4 = (11 ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4c]
    exact Nat.ModEq.trans h4a h4b
  have h8 : 11 ^ 8 ≡ 16 [MOD 41] := by
    have h8a : (11 ^ 4) ^ 2 ≡ 4 ^ 2 [MOD 41] := Nat.ModEq.pow 2 h4
    have h8b : 4 ^ 2 ≡ 16 [MOD 41] := by
      rw [Nat.ModEq]
      norm_num
    have h8c : 11 ^ 8 = (11 ^ 4) ^ 2 := by rw [← pow_mul]
    rw [h8c]
    exact Nat.ModEq.trans h8a h8b
  have h16 : 11 ^ 16 ≡ 10 [MOD 41] := by
    have h16a : (11 ^ 8) ^ 2 ≡ 16 ^ 2 [MOD 41] := Nat.ModEq.pow 2 h8
    have h16b : 16 ^ 2 ≡ 10 [MOD 41] := by
      rw [Nat.ModEq]
      norm_num
    have h16c : 11 ^ 16 = (11 ^ 8) ^ 2 := by rw [← pow_mul]
    rw [h16c]
    exact Nat.ModEq.trans h16a h16b
  have h32 : 11 ^ 32 ≡ 18 [MOD 41] := by
    have h32a : (11 ^ 16) ^ 2 ≡ 10 ^ 2 [MOD 41] := Nat.ModEq.pow 2 h16
    have h32b : 10 ^ 2 ≡ 18 [MOD 41] := by
      rw [Nat.ModEq]
      norm_num
    have h32c : 11 ^ 32 = (11 ^ 16) ^ 2 := by rw [← pow_mul]
    rw [h32c]
    exact Nat.ModEq.trans h32a h32b
  have h40 : 11 ^ 40 ≡ 1 [MOD 41] := by
    have h40a : 11 ^ 32 * 11 ^ 8 ≡ 18 * 16 [MOD 41] := Nat.ModEq.mul h32 h8
    have h40b : 18 * 16 ≡ 1 [MOD 41] := by
      rw [Nat.ModEq]
      norm_num
    have h40c : 11 ^ 40 = 11 ^ 32 * 11 ^ 8 := by rw [← pow_add]
    rw [h40c]
    exact Nat.ModEq.trans h40a h40b
  have h41 : 11 ^ 41 ≡ 11 [MOD 41] := by
    have h41a : 11 ^ 40 * 11 ≡ 1 * 11 [MOD 41] := Nat.ModEq.mul h40 (Nat.ModEq.refl 11)
    have h41b : 11 ^ 41 = 11 ^ 40 * 11 := pow_succ 11 40
    rw [h41b]
    simpa using h41a

  -- Step 2: Show 11 ^ 41 ≡ 11 [MOD 11] since 11 ≡ 0 [MOD 11]
  have h11_zero : 11 ≡ 0 [MOD 11] := by
    rw [Nat.ModEq]
    norm_num
  have h11 : 11 ^ 41 ≡ 11 [MOD 11] := by
    have h11_pow : 11 ^ 41 ≡ 0 ^ 41 [MOD 11] := Nat.ModEq.pow 41 h11_zero
    have h0 : 0 ^ 41 = 0 := by norm_num
    rw [h0] at h11_pow
    exact Nat.ModEq.trans h11_pow (Nat.ModEq.symm h11_zero)

  -- Step 3: Combine congruences modulo 41 and 11 since gcd(41, 11) = 1 and 41 * 11 = 451
  have hcop : Nat.Coprime 41 11 := by norm_num
  have h451 : 11 ^ 41 ≡ 11 [MOD 451] := by
    have hmul : 11 ^ 41 ≡ 11 [MOD 41 * 11] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h41, h11⟩
    have h451_eq : 41 * 11 = 451 := by norm_num
    rw [h451_eq] at hmul
    exact hmul

  exact ⟨h451, h41, h11⟩
