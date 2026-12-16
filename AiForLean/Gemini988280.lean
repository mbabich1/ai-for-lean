import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def int_gcd (b c : ℤ) : ℤ :=
  (Nat.gcd b.natAbs c.natAbs : ℤ)
theorem problem_246253 (a b c : ℤ) (ha : a ≠ 0) (hab : a ∣ b) (hac : a ∣ c) :
  a ∣ int_gcd b c := by
  have hbezout : ∀ m n : ℕ, ∃ x y : ℤ, (Nat.gcd m n : ℤ) = (m : ℤ) * x + (n : ℤ) * y := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih n
    by_cases hm : m = 0
    · subst hm
      refine ⟨0, 1, ?_⟩
      simp
    · have hlt : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm)
      obtain ⟨x', y', hxy'⟩ := ih (n % m) hlt m
      have hdiv : ((n % m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) * ((n / m : ℕ) : ℤ) := by
        have h : m * (n / m) + n % m = n := Nat.div_add_mod n m
        zify at h
        linarith
      refine ⟨y' - ((n / m : ℕ) : ℤ) * x', x', ?_⟩
      rw [Nat.gcd_rec, hxy', hdiv]
      ring
  have hdvd_natAbs : ∀ z : ℤ, a ∣ z → a ∣ (z.natAbs : ℤ) := by
    intro z hz
    obtain ⟨k, hk⟩ := hz
    rcases Int.natAbs_eq z with h | h
    · refine ⟨k, ?_⟩
      rw [← h, hk]
    · refine ⟨-k, ?_⟩
      have h' : (z.natAbs : ℤ) = -z := by linarith
      rw [h', hk]
      ring
  obtain ⟨kb, hkb⟩ := hdvd_natAbs b hab
  obtain ⟨kc, hkc⟩ := hdvd_natAbs c hac
  obtain ⟨x, y, hxy⟩ := hbezout b.natAbs c.natAbs
  unfold int_gcd
  refine ⟨kb * x + kc * y, ?_⟩
  rw [hxy, hkb, hkc]
  ring