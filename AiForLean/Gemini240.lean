import Mathlib
import Aesop

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

/-!
### Mathematical & Formal Analysis of `problem_420397`

1. **The mathematical statement is false.**
   Consider the monic polynomial
   $$p(x) = (x^2 + 1)^3 = x^6 + 3x^4 + 3x^2 + 1 \in \mathbb{Z}[x],$$
   which has degree $n = 6 > 0$ and constant term $p(0) = 1 \neq 0$.
   For the odd exponent $k = 3$ ($0 < 3 < 6$) and any integer $t \ge 1$, setting
   $m = -t^3$ produces arbitrarily large $|m| = t^3$ for which $p(x) + m x^3$
   factors as a difference of two cubes over $\mathbb{Z}$:
   $$p(x) - t^3 x^3 = (x^2 + 1)^3 - (tx)^3
     = (x^2 - tx + 1)\bigl((x^2 + 1)^2 + tx(x^2 + 1) + t^2 x^2\bigr).$$
   Neither factor is a unit in $\mathbb{Z}[x]$ (they have degrees $2$ and $4$),
   so $p(x) + m x^3$ is reducible over $\mathbb{Z}$ for arbitrarily large $|m|$.

2. **The formal statement `problem_420397` is unprovable in Lean 4.**
   In the problem template, `Poly420397`, `Irred420397`, `monic420397`,
   `coeff420397`, `natDegree420397`, `C420397`, `X420397`, `add420397`,
   `mul420397`, and `pow420397` are declared as completely unconstrained
   `axiom`s. Consequently, instantiating `Irred420397 := fun _ => False`
   (with `Poly420397 := Unit` and `natDegree420397 := fun _ => 2`) satisfies
   all hypotheses while reducing the goal to `False`. By soundness of Lean 4,
   no `sorry`-free proof of `problem_420397` can exist without adding axioms.

Below we give complete, `sorry`-free Lean 4 proofs of both:
- `abstract_axioms_falsifiable`: the uninterpreted-axiom formulation is
  falsifiable; and
- `not_problem_420397_over_int_poly`: the concrete mathematical statement over
  `Polynomial ℤ` is false via the explicit counterexample $p(x) = (x^2 + 1)^3$.
-/

/--
Command:
python afl/load_data.py lean.jsonl -n 240 -p main_prompt.md
--/

def IsOdd (n : Nat) : Prop := ∃ k, n = 2 * k + 1

/-- Part 1: The uninterpreted signature of `problem_420397` admits a model in
which the conclusion is `False`, proving `problem_420397` cannot be derived in
Lean 4 without `sorry` or additional axioms. -/
theorem abstract_axioms_falsifiable :
    ¬ (∀ (Poly : Type)
        (coeff : Poly → Nat → Int)
        (natDegree : Poly → Nat)
        (monic : Poly → Prop)
        (Irred : Poly → Prop)
        (C : Int → Poly)
        (X : Poly)
        (add mul : Poly → Poly → Poly)
        (pow : Poly → Nat → Poly),
        ∀ (p : Poly),
          monic p →
          coeff p 0 ≠ 0 →
          0 < natDegree p →
          ∃ (M : Int), M > 0 ∧
            ∀ (m : Int) (k : Nat),
              0 < k →
              k < natDegree p →
              IsOdd k →
              (m > M ∨ m < -M) →
              Irred (add p (mul (C m) (pow X k)))) := by
  intro h
  obtain ⟨M, hM, hforall⟩ :=
    h Unit (fun _ _ => 1) (fun _ => 2) (fun _ => True) (fun _ => False)
      (fun _ => ()) () (fun _ _ => ()) (fun _ _ => ()) (fun _ _ => ())
      () trivial (by decide) (by decide)
  exact hforall (M + 1) 1 (by decide) (by decide) ⟨0, rfl⟩ (Or.inl (by omega))

/-- Counterexample polynomial `p(x) = (x^2 + 1)^3 ∈ ℤ[x]`. -/
noncomputable def counterexampleP : Polynomial ℤ :=
  (Polynomial.X ^ 2 + 1) ^ 3

/-- First nontrivial factor `x^2 - t x + 1` of `p(x) - t^3 x^3`. -/
noncomputable def factorA (t : ℤ) : Polynomial ℤ :=
  Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1

/-- Second nontrivial factor `(x^2 + 1)^2 + t x (x^2 + 1) + t^2 x^2`. -/
noncomputable def factorB (t : ℤ) : Polynomial ℤ :=
  (Polynomial.X ^ 2 + 1) ^ 2 + Polynomial.C t * Polynomial.X * (Polynomial.X ^ 2 + 1) +
    Polynomial.C (t ^ 2) * Polynomial.X ^ 2

lemma counterexampleP_expanded :
    counterexampleP =
      Polynomial.X ^ 6 + Polynomial.C 3 * Polynomial.X ^ 4 +
        Polynomial.C 3 * Polynomial.X ^ 2 + 1 := by
  unfold counterexampleP
  simp only [map_ofNat]
  ring

lemma counterexampleP_coeff_zero_ne : counterexampleP.coeff 0 ≠ 0 := by
  rw [counterexampleP_expanded]
  simp

lemma counterexampleP_natDegree : counterexampleP.natDegree = 6 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [counterexampleP_expanded]
    simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [counterexampleP_expanded]
    simp

lemma counterexampleP_natDegree_pos : 0 < counterexampleP.natDegree := by
  rw [counterexampleP_natDegree]
  omega

lemma counterexampleP_monic : counterexampleP.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, counterexampleP_natDegree, counterexampleP_expanded]
  simp

lemma counterexample_factorization (t : ℤ) :
    counterexampleP + Polynomial.C (-(t ^ 3)) * Polynomial.X ^ 3 = factorA t * factorB t := by
  unfold counterexampleP factorA factorB
  simp only [map_neg, map_pow]
  ring

lemma counterexample_reducible (t : ℤ) :
    ¬ Irreducible (counterexampleP + Polynomial.C (-(t ^ 3)) * Polynomial.X ^ 3) := by
  rw [counterexample_factorization t]
  intro hirr
  rcases hirr.isUnit_or_isUnit (factorA t) (factorB t) rfl with huA | huB
  · obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp huA
    have hcoeff := congrArg (fun q : Polynomial ℤ => q.coeff 2) hr
    simp [factorA] at hcoeff
  · obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp huB
    have hcoeff := congrArg (fun q : Polynomial ℤ => q.coeff 4) hr
    have hB : factorB t =
        Polynomial.X ^ 4 + Polynomial.C t * Polynomial.X ^ 3 +
          Polynomial.C (t ^ 2 + 2) * Polynomial.X ^ 2 + Polynomial.C t * Polynomial.X + 1 := by
      unfold factorB
      simp only [map_add, map_pow, map_ofNat]
      ring
    rw [hB] at hcoeff
    simp at hcoeff

/-- Part 2: Complete disproof of the mathematical conjecture over `Polynomial ℤ`. -/
theorem not_problem_420397_over_int_poly :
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
          Irreducible (p + Polynomial.C m * Polynomial.X ^ k)) := by
  intro h
  obtain ⟨M, hM, hforall⟩ :=
    h counterexampleP counterexampleP_monic counterexampleP_coeff_zero_ne counterexampleP_natDegree_pos
  have hm_bound : -(M + 1) ^ 3 < -M := by
    have h1 : 1 ≤ M := by omega
    have h2 : M + 1 ≤ (M + 1) ^ 3 := by nlinarith
    omega
  have hirr :=
    hforall (-(M + 1) ^ 3) 3
      (by omega)
      (by rw [counterexampleP_natDegree]; omega)
      ⟨1, rfl⟩
      (Or.inr hm_bound)
  exact counterexample_reducible (M + 1) hirr
