import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

theorem problem_444174 (n m : ℕ) :
  {z : ℤ | (∃ a : ℤ, z = a * (n : ℤ)) ∧ (∃ b : ℤ, z = b * (m : ℤ))} =
    {z : ℤ | ∃ c : ℤ, z = c * (Nat.lcm n m : ℤ)} := by
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hn : n ∣ z.natAbs := by
      refine ⟨a.natAbs, ?_⟩
      have h1 : (n : ℤ).natAbs = n := by simp
      rw [ha, Int.natAbs_mul, h1, mul_comm]
    have hm : m ∣ z.natAbs := by
      refine ⟨b.natAbs, ?_⟩
      have h1 : (m : ℤ).natAbs = m := by simp
      rw [hb, Int.natAbs_mul, h1, mul_comm]
    have hlcm : Nat.lcm n m ∣ z.natAbs := Nat.lcm_dvd hn hm
    rcases hlcm with ⟨k, hk⟩
    have hk' : (z.natAbs : ℤ) = (Nat.lcm n m : ℤ) * (k : ℤ) := by
      exact_mod_cast hk
    rcases Int.natAbs_eq z with hpos | hneg
    · refine ⟨(k : ℤ), ?_⟩
      rw [hpos, hk']
      ring
    · refine ⟨-(k : ℤ), ?_⟩
      rw [hneg, hk']
      ring
  · rintro ⟨c, hc⟩
    rcases Nat.dvd_lcm_left n m with ⟨kn, hkn⟩
    rcases Nat.dvd_lcm_right n m with ⟨km, hkm⟩
    constructor
    · refine ⟨c * (kn : ℤ), ?_⟩
      have hkn' : (Nat.lcm n m : ℤ) = (n : ℤ) * (kn : ℤ) := by
        exact_mod_cast hkn
      rw [hc, hkn']
      ring
    · refine ⟨c * (km : ℤ), ?_⟩
      have hkm' : (Nat.lcm n m : ℤ) = (m : ℤ) * (km : ℤ) := by
        exact_mod_cast hkm
      rw [hc, hkm']
      ring