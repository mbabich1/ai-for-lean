import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/--
Command:
python afl/load_data.py lean.jsonl -n 80 -p main_prompt.md
-/

def intGCD (a b : ℤ) : ℤ :=
  Nat.gcd a.natAbs b.natAbs
theorem problem_542227 {a b x y : ℤ}
  (h_gcd : intGCD a b = 1)
  (h_eq  : a * x = b * y) :
  a ∣ y := by
  have bezout_nat : ∀ m n : ℕ, ∃ u v : ℤ, (m : ℤ) * u + (n : ℤ) * v = (Nat.gcd m n : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih n
    by_cases hm : m = 0
    · subst hm
      refine ⟨0, 1, ?_⟩
      simp
    · have h_lt : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm)
      obtain ⟨u', v', huv'⟩ := ih (n % m) h_lt m
      have h_gcd_eq : Nat.gcd m n = Nat.gcd (n % m) m := Nat.gcd_rec m n
      have h_div_mod : (n : ℤ) = (m : ℤ) * ((n / m : ℕ) : ℤ) + ((n % m : ℕ) : ℤ) := by
        have h := congrArg (fun k : ℕ => (k : ℤ)) (Nat.div_add_mod n m)
        push_cast at h
        exact h.symm
      refine ⟨v' - u' * ((n / m : ℕ) : ℤ), u', ?_⟩
      rw [h_gcd_eq, ← huv', h_div_mod]
      ring
  have natAbs_eq_mul : ∀ z : ℤ, ∃ s : ℤ, (z.natAbs : ℤ) = z * s := by
    intro z
    cases z with
    | ofNat n =>
      exact ⟨1, by simp⟩
    | negSucc n =>
      refine ⟨-1, ?_⟩
      change ((n + 1 : ℕ) : ℤ) = Int.negSucc n * -1
      rw [Int.negSucc_eq]
      push_cast
      ring
  obtain ⟨u₀, v₀, huv₀⟩ := bezout_nat a.natAbs b.natAbs
  have h_gcd' : (Nat.gcd a.natAbs b.natAbs : ℤ) = 1 := h_gcd
  obtain ⟨sa, hsa⟩ := natAbs_eq_mul a
  obtain ⟨sb, hsb⟩ := natAbs_eq_mul b
  have h_bezout : a * (sa * u₀) + b * (sb * v₀) = 1 := by
    calc a * (sa * u₀) + b * (sb * v₀)
      _ = (a * sa) * u₀ + (b * sb) * v₀ := by ring
      _ = (a.natAbs : ℤ) * u₀ + (b.natAbs : ℤ) * v₀ := by rw [← hsa, ← hsb]
      _ = (Nat.gcd a.natAbs b.natAbs : ℤ) := huv₀
      _ = 1 := h_gcd'
  refine ⟨y * (sa * u₀) + x * (sb * v₀), ?_⟩
  calc y
    _ = y * 1 := by ring
    _ = y * (a * (sa * u₀) + b * (sb * v₀)) := by rw [h_bezout]
    _ = a * (y * (sa * u₀)) + (b * y) * (sb * v₀) := by ring
    _ = a * (y * (sa * u₀)) + (a * x) * (sb * v₀) := by rw [← h_eq]
    _ = a * (y * (sa * u₀) + x * (sb * v₀)) := by ring
