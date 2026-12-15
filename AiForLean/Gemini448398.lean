/-
Note: The theorem `problem_303987` as stated in the prompt is mathematically false
and therefore unprovable in Lean 4 without strengthening the hypothesis on `phi`.

Specifically, `phi` is given only as a ring isomorphism (`≃+*`), rather than an
`R`-algebra isomorphism (`≃ₐ[R]`), so `phi` is not required to fix constants from `R`.

Counterexample:
  - Let `R = ℂ` (a commutative ring and an integral domain).
  - Let `f = X * (X - C Complex.I) ∈ ℂ[X]` (monic).
  - Let `ψ : ℂ[X] ⧸ Ideal.span {f} ≃+* ℂ × ℂ` be the evaluation isomorphism
    `p ↦ (p(0), p(i))`.
  - Compose `ψ` with coordinatewise complex conjugation `(z, w) ↦ (conj z, conj w)`,
    which is a ring automorphism of `ℂ × ℂ`, to obtain a ring isomorphism
    `phi : ℂ[X] ⧸ Ideal.span {f} ≃+* ℂ × ℂ`.
  - Then `phi (mk X) = (conj 0, conj i) = (0, -i)`, so `a = 0` and `b = -i`.
  - However, `f(-i) = (-i) * (-i - i) = -2 ≠ 0`.

Below is a complete Lean 4 proof of the corrected statement, where `phi` is an
`R`-algebra isomorphism (`≃ₐ[R]`), which matches the intended mathematical problem.
-/

import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Polynomial Ideal

theorem problem_303987
  {R : Type*} [CommRing R] [IsDomain R]
  (f : R[X]) (hf : Polynomial.Monic f)
  (phi : (R[X] ⧸ Ideal.span ({f} : Set R[X])) ≃ₐ[R] (R × R))
  (a b : R) (hphi :
    phi (Ideal.Quotient.mk (Ideal.span ({f} : Set R[X])) Polynomial.X) = (a, b)) :
    Polynomial.eval a f = 0 ∧ Polynomial.eval b f = 0 := by
  let I : Ideal R[X] := Ideal.span ({f} : Set R[X])
  have h_eval : ∀ p : R[X],
      phi (Ideal.Quotient.mk I p) = (Polynomial.eval a p, Polynomial.eval b p) := by
    intro p
    refine Polynomial.induction_on p ?_ ?_ ?_
    · intro r
      have h_alg : Ideal.Quotient.mk I (Polynomial.C r) = algebraMap R (R[X] ⧸ I) r := rfl
      rw [h_alg, phi.commutes]
      ext <;> simp [Polynomial.eval_C]
    · intro p q ihp ihq
      rw [map_add, map_add, ihp, ihq,
        Polynomial.eval_add, Polynomial.eval_add, Prod.mk_add_mk]
    · intro n r ih
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, ih, hphi,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_X,
        Prod.mk_mul_mk]
  have hf_mem : f ∈ I := Ideal.subset_span (Set.mem_singleton f)
  have hf_zero : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem
  have h_eq : (Polynomial.eval a f, Polynomial.eval b f) = (0, 0) := by
    rw [← h_eval f, hf_zero, map_zero]
    rfl
  exact Prod.mk.inj h_eq