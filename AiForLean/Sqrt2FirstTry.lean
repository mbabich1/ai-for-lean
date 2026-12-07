import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/--
Generate one Lean program that proves the following theorem in a
non-trivial way. That is, do not directly use a rule available that
proves it in one line because this is a test of the ability to reason
mathematically from more basic theorems.


The square root of 2 is irrational.

(Generated code below)

Helper Lemma 1: Parity of squares.
If `n^2` is even, then `n` itself must be even.
Proof by contrapositive: if `n` is odd (`n = 2*k + 1`), then `n^2` is odd.
-/
lemma even_of_sq_even {n : ℕ} (h : 2 ∣ n ^ 2) : 2 ∣ n := by
  -- Use Euclidean division by 2 to split into cases: remainder 0 (even) or 1 (odd)
  rcases Nat.mod_two_eq_zero_or_one n with h_even | h_odd
  · -- Case 1: n % 2 = 0, so 2 divides n directly
    exact Nat.dvd_of_mod_eq_zero h_even
  · -- Case 2: n % 2 = 1, derive a contradiction
    exfalso
    -- Express n as 2 * (n / 2) + 1
    have hn : n = 2 * (n / 2) + 1 := by
      have := Nat.div_add_mod n 2
      omega
    -- Obtain k such that n^2 = 2 * k
    obtain ⟨k, hk⟩ := h
    -- Substitute n = 2 * q + 1 into n^2 = 2 * k to get 4*q^2 + 4*q + 1 = 2*k, which is impossible
    rw [hn] at hk
    ring_nf at hk
    omega

/--
Helper Lemma 2: Cancellation of a factor of 2 in the equation `a^2 = 2 * b^2`.
If `a^2 = 2 * b^2` and `a` is even, then `b` must also be even.
-/
lemma even_b_of_sq_eq_two_mul_sq {a b : ℕ} (h_eq : a ^ 2 = 2 * b ^ 2) (ha : 2 ∣ a) : 2 ∣ b := by
  obtain ⟨k, rfl⟩ := ha
  -- Substitute a = 2 * k into (2 * k)^2 = 2 * b^2, yielding 4 * k^2 = 2 * b^2
  have h_simplified : b ^ 2 = 2 * k ^ 2 := by
    ring_nf at h_eq
    linarith
  -- Since b^2 = 2 * k^2, 2 divides b^2
  have hb_sq : 2 ∣ b ^ 2 := ⟨k ^ 2, h_simplified⟩
  -- Apply Helper Lemma 1 to conclude 2 divides b
  exact even_of_sq_even hb_sq

/--
Main Theorem: The square root of 2 is irrational.
Formulated as: There do not exist coprime natural numbers `a` and `b`
such that `a^2 = 2 * b^2`.
-/
theorem sqrt_two_irrational : ¬ ∃ a b : ℕ, Nat.Coprime a b ∧ a ^ 2 = 2 * b ^ 2 := by
  -- Assume for contradiction that such coprime a and b exist
  rintro ⟨a, b, h_coprime, h_eq⟩

  -- Step 1: Show that 2 divides a^2, hence 2 divides a
  have ha_sq : 2 ∣ a ^ 2 := ⟨b ^ 2, h_eq⟩
  have ha : 2 ∣ a := even_of_sq_even ha_sq

  -- Step 2: Using a^2 = 2 * b^2 and 2 ∣ a, show that 2 divides b
  have hb : 2 ∣ b := even_b_of_sq_eq_two_mul_sq h_eq ha

  -- Step 3: Since 2 divides both a and b, 2 must divide gcd(a, b)
  have h_dvd_gcd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ha hb

  -- Step 4: Because a and b are coprime, gcd(a, b) = 1, meaning 2 ∣ 1 (impossible)
  rw [Nat.Coprime] at h_coprime
  rw [h_coprime] at h_dvd_gcd
  norm_num at h_dvd_gcd
