import Mathlib

open Polynomial

/-!
`theorem problem_420397` cannot be proved as stated for two independent reasons:

1. **The mathematical statement is false.**
   Take `p(x) = x^6 + 1 ∈ ℤ[x]`, which is monic with `p(0) = 1 ≠ 0` and `deg p = 6 > 0`,
   and take the odd exponent `k = 3` (`0 < 3 < 6`). For every integer `u`, setting
   `m = u^3 - 3*u` yields the nontrivial factorization over `ℤ`:
     `x^6 + (u^3 - 3*u) * x^3 + 1 = (x^2 + u*x + 1) * (x^4 - u*x^3 + (u^2 - 1)*x^2 - u*x + 1)`.
   Since `u^3 - 3*u` takes arbitrarily large values as `u → ∞`, no bound `M > 0` exists.

2. **The provided Lean 4 formalization is unprovable from its axioms.**
   `Poly420397`, `coeff420397`, `natDegree420397`, `monic420397`, `Irred420397`, etc. are
   declared as uninterpreted `axiom`s with no equational or logical axioms relating them.
   Interpreting `Poly420397 := PUnit`, `monic420397 _ := True`, `coeff420397 _ _ := 1`,
   `natDegree420397 _ := 2`, and `Irred420397 _ := False` models all axioms while
   falsifying `problem_420397`.

Below is a complete, `sorry`-free Lean 4 proof of the **negation** of the mathematical
statement over `Polynomial ℤ`.
-/

def IsOdd (n : Nat) : Prop := ∃ k, n = 2 * k + 1

theorem problem_420397_false :
    ¬ (∀ (p : Polynomial ℤ),
      p.Monic →
      p.coeff 0 ≠ 0 →
      0 < p.natDegree →
      ∃ (M : ℤ), M > 0 ∧
        ∀ (m : ℤ) (k : ℕ),
          0 < k →
          k < p.natDegree →
          IsOdd k →
          (m > M ∨ m < -M) →
          Irreducible (p + C m * X ^ k)) := by
  intro h
  set p : Polynomial ℤ := X ^ 6 + 1 with hp_def
  have hmonic : p.Monic := by
    rw [hp_def]
    exact (monic_X_pow 6).add_of_left (by simp)
  have hcoeff0 : p.coeff 0 ≠ 0 := by
    rw [hp_def]
    simp
  have hdeg : p.natDegree = 6 := by
    rw [hp_def]
    compute_degree!
  have hdeg_pos : 0 < p.natDegree := by omega
  obtain ⟨M, hM_pos, hM⟩ := h p hmonic hcoeff0 hdeg_pos
  set u : ℤ := M + 2 with hu_def
  set m : ℤ := u ^ 3 - 3 * u with hm_def
  have hm_gt : m > M := by
    rw [hm_def, hu_def]
    nlinarith [mul_pos hM_pos hM_pos]
  have hirr : Irreducible (p + C m * X ^ 3) :=
    hM m 3 (by omega) (by omega) ⟨1, by omega⟩ (Or.inl hm_gt)
  set f : Polynomial ℤ := X ^ 2 + C u * X + 1 with hf_def
  set g : Polynomial ℤ :=
    X ^ 4 - C u * X ^ 3 + C (u ^ 2 - 1) * X ^ 2 - C u * X + 1 with hg_def
  have hfac : p + C m * X ^ 3 = f * g := by
    rw [hp_def, hm_def, hf_def, hg_def]
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_one]
    ring
  have hf_deg : f.natDegree = 2 := by
    rw [hf_def]
    compute_degree!
  have hg_deg : g.natDegree = 4 := by
    rw [hg_def]
    compute_degree!
  rcases hirr.isUnit_or_isUnit hfac with hf_u | hg_u
  · obtain ⟨f', hf'⟩ := hf_u.exists_right_inv
    have hne : f ≠ 0 := hf_u.ne_zero
    have hne' : f' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hf'
      exact zero_ne_one hf'
    have hmul := Polynomial.natDegree_mul hne hne'
    rw [hf', Polynomial.natDegree_one, hf_deg] at hmul
    omega
  · obtain ⟨g', hg'⟩ := hg_u.exists_right_inv
    have hne : g ≠ 0 := hg_u.ne_zero
    have hne' : g' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hg'
      exact zero_ne_one hg'
    have hmul := Polynomial.natDegree_mul hne hne'
    rw [hg', Polynomial.natDegree_one, hg_deg] at hmul
    omega
