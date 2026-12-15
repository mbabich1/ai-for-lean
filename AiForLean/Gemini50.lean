import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Nat

/--
Command:
python afl/load_data.py lean.jsonl -n 50 -p main_prompt.md
-/

theorem problem_284239 (a b c : Nat) :
  Nat.gcd (c * a) (c * b) = c * Nat.gcd a b := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
    apply Nat.dvd_antisymm
    · have hc_dvd : c ∣ Nat.gcd (c * a) (c * b) :=
        Nat.dvd_gcd (Nat.dvd_mul_right c a) (Nat.dvd_mul_right c b)
      rcases hc_dvd with ⟨k, hk⟩
      have hka : k ∣ a := by
        have h1 : c * k ∣ c * a := by
          rw [← hk]
          exact Nat.gcd_dvd_left (c * a) (c * b)
        rcases h1 with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hc_pos
        calc
          c * a = c * k * m := hm
          _ = c * (k * m) := Nat.mul_assoc c k m
      have hkb : k ∣ b := by
        have h2 : c * k ∣ c * b := by
          rw [← hk]
          exact Nat.gcd_dvd_right (c * a) (c * b)
        rcases h2 with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hc_pos
        calc
          c * b = c * k * n := hn
          _ = c * (k * n) := Nat.mul_assoc c k n
      have hkgcd : k ∣ Nat.gcd a b := Nat.dvd_gcd hka hkb
      rw [hk]
      exact Nat.mul_dvd_mul_left c hkgcd
    · apply Nat.dvd_gcd
      · exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_left a b)
      · exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_right a b)
