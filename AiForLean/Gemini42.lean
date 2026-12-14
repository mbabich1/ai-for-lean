import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

noncomputable section

namespace GF16Construction

open Polynomial

/-- python afl/load_data.py lean.jsonl -n 42 -p main_prompt.md --/

/-- The irreducible polynomial `P(X) = X^4 + X + 1` over `GF(2) = ZMod 2`
defining the field extension `GF(16) ≅ GF(2)[X] / (X^4 + X + 1)`. -/
def gf16Poly : Polynomial (ZMod 2) := X ^ 4 + X + 1

private lemma deg_X_add_one_lt :
    (X + 1 : Polynomial (ZMod 2)).degree < (X ^ 4 : Polynomial (ZMod 2)).degree := by
  rw [degree_X_pow]
  calc (X + 1 : Polynomial (ZMod 2)).degree
    _ ≤ max (X : Polynomial (ZMod 2)).degree (1 : Polynomial (ZMod 2)).degree := degree_add_le _ _
    _ = max 1 0 := by rw [degree_X, degree_one]
    _ < (4 : ℕ) := by decide

lemma gf16Poly_monic : gf16Poly.Monic := by
  rw [gf16Poly, add_assoc]
  exact (monic_X_pow 4).add_of_left deg_X_add_one_lt

lemma gf16Poly_degree : gf16Poly.degree = (4 : ℕ) := by
  rw [gf16Poly, add_assoc, degree_add_eq_left_of_degree_lt deg_X_add_one_lt, degree_X_pow]

lemma gf16Poly_natDegree : gf16Poly.natDegree = 4 :=
  natDegree_eq_of_degree_eq_some gf16Poly_degree

lemma gf16Poly_ne_zero : gf16Poly ≠ 0 :=
  gf16Poly_monic.ne_zero

private lemma eq_one_of_ne_zero_zmod2 {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

private lemma eq_linear_of_natDegree_one {q : Polynomial (ZMod 2)} (hq : q.natDegree = 1) :
    q = C (q.coeff 0) + C (q.coeff 1) * X := by
  ext n
  rcases n with _ | _ | n
  · simp [coeff_C, coeff_X]
  · simp [coeff_C, coeff_X]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
    simp [coeff_C, coeff_X]

private lemma eq_quadratic_of_natDegree_two {q : Polynomial (ZMod 2)} (hq : q.natDegree = 2) :
    q = C (q.coeff 0) + C (q.coeff 1) * X + C (q.coeff 2) * X ^ 2 := by
  ext n
  rcases n with _ | _ | _ | n
  · simp [coeff_C, coeff_X, coeff_X_pow]
  · simp [coeff_C, coeff_X, coeff_X_pow]
  · simp [coeff_C, coeff_X, coeff_X_pow]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 3)]
    simp [coeff_C, coeff_X, coeff_X_pow]

private lemma gf16Poly_eval_ne_zero (x : ZMod 2) : gf16Poly.eval x ≠ 0 := by
  fin_cases x <;> simp [gf16Poly] <;> decide

private lemma no_linear_factor {q r : Polynomial (ZMod 2)}
    (hqr : gf16Poly = q * r) (hq : q.natDegree = 1) : False := by
  have hq0 : q ≠ 0 := by
    intro h; rw [h, zero_mul] at hqr; exact gf16Poly_ne_zero hqr
  have hlc : q.coeff 1 = 1 := by
    apply eq_one_of_ne_zero_zmod2
    rw [← hq]
    exact leadingCoeff_ne_zero.mpr hq0
  have hq_eq : q = C (q.coeff 0) + X := by
    rw [eq_linear_of_natDegree_one hq, hlc, map_one, one_mul]
  have hroot : q.eval (q.coeff 0) = 0 := by
    rw [hq_eq]
    simp only [eval_add, eval_C, eval_X]
    generalize q.coeff 0 = c
    fin_cases c <;> decide
  have hP0 : gf16Poly.eval (q.coeff 0) = 0 := by
    rw [hqr, eval_mul, hroot, zero_mul]
  exact gf16Poly_eval_ne_zero (q.coeff 0) hP0

private lemma quadratic_factor_eq {q r : Polynomial (ZMod 2)}
    (hqr : gf16Poly = q * r) (hq : q.natDegree = 2) :
    q = 1 + X + X ^ 2 := by
  have hq0 : q ≠ 0 := by
    intro h; rw [h, zero_mul] at hqr; exact gf16Poly_ne_zero hqr
  have hc2 : q.coeff 2 = 1 := by
    apply eq_one_of_ne_zero_zmod2
    rw [← hq]
    exact leadingCoeff_ne_zero.mpr hq0
  have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X + X ^ 2 := by
    rw [eq_quadratic_of_natDegree_two hq, hc2, map_one, one_mul]
  have hc0 : q.coeff 0 = 1 := by
    apply eq_one_of_ne_zero_zmod2
    intro h0
    have hroot : q.eval 0 = 0 := by
      rw [hq_eq, h0]; simp
    have hP0 : gf16Poly.eval 0 = 0 := by
      rw [hqr, eval_mul, hroot, zero_mul]
    exact gf16Poly_eval_ne_zero 0 hP0
  have hc1 : q.coeff 1 = 1 := by
    apply eq_one_of_ne_zero_zmod2
    intro h1
    have hroot : q.eval 1 = 0 := by
      rw [hq_eq, hc0, h1]
      simp only [map_one, map_zero, zero_mul, add_zero, eval_add, eval_one, eval_pow, eval_X,
        one_pow]
      decide
    have hP1 : gf16Poly.eval 1 = 0 := by
      rw [hqr, eval_mul, hroot, zero_mul]
    exact gf16Poly_eval_ne_zero 1 hP1
  rw [hq_eq, hc0, hc1, map_one, one_mul]

/-- `X^4 + X + 1` is irreducible over `ZMod 2`. -/
lemma gf16Poly_irreducible : Irreducible gf16Poly := by
  refine ⟨?_, ?_⟩
  · intro h
    rw [Polynomial.isUnit_iff] at h
    rcases h with ⟨r, _, hr⟩
    have h0 : gf16Poly.natDegree = 0 := by
      rw [← hr, natDegree_C]
    rw [gf16Poly_natDegree] at h0
    exact absurd h0 (by decide)
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_mul] at hab; exact gf16Poly_ne_zero hab
    have hb0 : b ≠ 0 := by
      intro h; rw [h, mul_zero] at hab; exact gf16Poly_ne_zero hab
    have hdeg : a.natDegree + b.natDegree = 4 := by
      rw [← natDegree_mul ha0 hb0, ← hab, gf16Poly_natDegree]
    have isUnit_of_deg0 : ∀ q : Polynomial (ZMod 2), q ≠ 0 → q.natDegree = 0 → IsUnit q := by
      intro q hq0 hqd
      rw [Polynomial.isUnit_iff]
      refine ⟨q.coeff 0, ?_, (eq_C_of_natDegree_eq_zero hqd).symm⟩
      rw [isUnit_iff_ne_zero]
      intro hc
      apply hq0
      rw [eq_C_of_natDegree_eq_zero hqd, hc, map_zero]
    by_cases ha : a.natDegree = 0
    · exact Or.inl (isUnit_of_deg0 a ha0 ha)
    by_cases hb : b.natDegree = 0
    · exact Or.inr (isUnit_of_deg0 b hb0 hb)
    by_cases ha1 : a.natDegree = 1
    · exact False.elim (no_linear_factor hab ha1)
    by_cases hb1 : b.natDegree = 1
    · exact False.elim (no_linear_factor (by rw [hab, mul_comm]) hb1)
    have ha2 : a.natDegree = 2 := by omega
    have hb2 : b.natDegree = 2 := by omega
    have ha_eq : a = 1 + X + X ^ 2 := quadratic_factor_eq hab ha2
    have hb_eq : b = 1 + X + X ^ 2 := quadratic_factor_eq (by rw [hab, mul_comm]) hb2
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← map_ofNat C 2]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    have hmul : (1 + X + X ^ 2 : Polynomial (ZMod 2)) * (1 + X + X ^ 2) = 1 + X ^ 2 + X ^ 4 := by
      calc (1 + X + X ^ 2 : Polynomial (ZMod 2)) * (1 + X + X ^ 2)
        _ = 1 + X ^ 2 + X ^ 4 + 2 * (X + X ^ 2 + X ^ 3) := by ring
        _ = 1 + X ^ 2 + X ^ 4 := by rw [h2, zero_mul, add_zero]
    rw [ha_eq, hb_eq, hmul] at hab
    have hc1 := congr_arg (fun p => p.coeff 1) hab
    simp [gf16Poly, coeff_X, coeff_X_pow, coeff_one] at hc1

abbrev GF16Ideal : Ideal (Polynomial (ZMod 2)) := Ideal.span {gf16Poly}
abbrev GF16Quot := Polynomial (ZMod 2) ⧸ GF16Ideal

instance : GF16Ideal.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible gf16Poly_irreducible

instance : Field GF16Quot :=
  Ideal.Quotient.field GF16Ideal

/-- Represent a 4-bit coefficient vector as a degree < 4 polynomial over `ZMod 2`. -/
def toPoly (v : Fin 4 → ZMod 2) : Polynomial (ZMod 2) :=
  C (v 0) + C (v 1) * X + C (v 2) * X ^ 2 + C (v 3) * X ^ 3

private lemma degree_C_mul_X_pow_le (c : ZMod 2) (n : ℕ) :
    (C c * X ^ n : Polynomial (ZMod 2)).degree ≤ (n : ℕ) := by
  calc (C c * X ^ n : Polynomial (ZMod 2)).degree
    _ ≤ (C c).degree + (X ^ n).degree := degree_mul_le _ _
    _ ≤ 0 + (n : WithBot ℕ) := add_le_add degree_C_le (le_of_eq (degree_X_pow n))
    _ = (n : ℕ) := zero_add _

private lemma degree_toPoly_lt (v : Fin 4 → ZMod 2) :
    (toPoly v).degree < gf16Poly.degree := by
  rw [gf16Poly_degree]
  have h0 : (C (v 0) : Polynomial (ZMod 2)).degree ≤ (3 : ℕ) :=
    le_trans degree_C_le (by decide)
  have h1 : (C (v 1) * X : Polynomial (ZMod 2)).degree ≤ (3 : ℕ) := by
    calc (C (v 1) * X : Polynomial (ZMod 2)).degree
      _ ≤ (C (v 1)).degree + X.degree := degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + 1 := add_le_add degree_C_le (le_of_eq degree_X)
      _ ≤ (3 : ℕ) := by decide
  have h2 : (C (v 2) * X ^ 2 : Polynomial (ZMod 2)).degree ≤ (3 : ℕ) :=
    le_trans (degree_C_mul_X_pow_le (v 2) 2) (by decide)
  have h3 : (C (v 3) * X ^ 3 : Polynomial (ZMod 2)).degree ≤ (3 : ℕ) :=
    degree_C_mul_X_pow_le (v 3) 3
  have hle : (toPoly v).degree ≤ (3 : ℕ) := by
    unfold toPoly
    exact le_trans (degree_add_le _ _) (max_le
      (le_trans (degree_add_le _ _) (max_le
        (le_trans (degree_add_le _ _) (max_le h0 h1)) h2)) h3)
  exact lt_of_le_of_lt hle (by decide)

private lemma coeff_toPoly (v : Fin 4 → ZMod 2) (i : Fin 4) :
    (toPoly v).coeff i = v i := by
  fin_cases i <;> simp [toPoly, coeff_C, coeff_X, coeff_X_pow]

private lemma toPoly_coeff_eq {p : Polynomial (ZMod 2)} (hp : p.degree < gf16Poly.degree) :
    toPoly (fun i : Fin 4 => p.coeff i) = p := by
  ext n
  by_cases hn : n < 4
  · exact coeff_toPoly (fun i : Fin 4 => p.coeff i) ⟨n, hn⟩
  · have h4n : ((4 : ℕ) : WithBot ℕ) ≤ (n : ℕ) :=
      WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)
    have hlt : p.degree < (n : ℕ) := by
      rw [gf16Poly_degree] at hp
      exact lt_of_lt_of_le hp h4n
    have htd : (toPoly (fun i : Fin 4 => p.coeff i)).degree < (n : ℕ) := by
      have h := degree_toPoly_lt (fun i : Fin 4 => p.coeff i)
      rw [gf16Poly_degree] at h
      exact lt_of_lt_of_le h h4n
    rw [coeff_eq_zero_of_degree_lt htd, coeff_eq_zero_of_degree_lt hlt]

private lemma eq_zero_of_mul_gf16Poly_degree_lt {m : Polynomial (ZMod 2)}
    (h : (gf16Poly * m).degree < gf16Poly.degree) : m = 0 := by
  by_contra hm
  rw [degree_mul, gf16Poly_degree, degree_eq_natDegree hm] at h
  rw [← WithBot.coe_add, WithBot.coe_lt_coe] at h
  omega

private lemma modByMonic_eq_of_sub_mem {p q : Polynomial (ZMod 2)}
    (h : p - q ∈ GF16Ideal) : p %ₘ gf16Poly = q %ₘ gf16Poly := by
  rw [GF16Ideal, Ideal.mem_span_singleton] at h
  rcases h with ⟨k, hk⟩
  have hp := modByMonic_add_div p gf16Poly_monic
  have hq := modByMonic_add_div q gf16Poly_monic
  have hdiff : p %ₘ gf16Poly - q %ₘ gf16Poly =
      gf16Poly * (k - (p /ₘ gf16Poly - q /ₘ gf16Poly)) := by
    calc p %ₘ gf16Poly - q %ₘ gf16Poly
      _ = (p - gf16Poly * (p /ₘ gf16Poly)) - (q - gf16Poly * (q /ₘ gf16Poly)) := by
          rw [← hp, ← hq]; ring
      _ = (p - q) - gf16Poly * (p /ₘ gf16Poly - q /ₘ gf16Poly) := by ring
      _ = gf16Poly * (k - (p /ₘ gf16Poly - q /ₘ gf16Poly)) := by rw [hk]; ring
  have hdeg : (gf16Poly * (k - (p /ₘ gf16Poly - q /ₘ gf16Poly))).degree < gf16Poly.degree := by
    rw [← hdiff]
    exact lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (degree_modByMonic_lt p gf16Poly_monic) (degree_modByMonic_lt q gf16Poly_monic))
  have hm0 := eq_zero_of_mul_gf16Poly_degree_lt hdeg
  rw [hm0, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma modByMonic_toPoly (v : Fin 4 → ZMod 2) :
    toPoly v %ₘ gf16Poly = toPoly v := by
  have h := modByMonic_add_div (toPoly v) gf16Poly_monic
  have hdiff : gf16Poly * (toPoly v /ₘ gf16Poly) = toPoly v - toPoly v %ₘ gf16Poly := by
    rw [← h]; ring
  have hdeg : (gf16Poly * (toPoly v /ₘ gf16Poly)).degree < gf16Poly.degree := by
    rw [hdiff]
    exact lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (degree_toPoly_lt v) (degree_modByMonic_lt (toPoly v) gf16Poly_monic))
  have hq0 := eq_zero_of_mul_gf16Poly_degree_lt hdeg
  rw [hq0, mul_zero, add_zero] at h
  exact h

lemma mk_modByMonic (p : Polynomial (ZMod 2)) :
    Ideal.Quotient.mk GF16Ideal (p %ₘ gf16Poly) = Ideal.Quotient.mk GF16Ideal p := by
  rw [Ideal.Quotient.eq, GF16Ideal, Ideal.mem_span_singleton]
  refine ⟨-(p /ₘ gf16Poly), ?_⟩
  have h := modByMonic_add_div p gf16Poly_monic
  rw [← h]; ring

/-- Extract the canonical degree < 4 polynomial coefficients from an element of `GF16Quot`. -/
def fromQuot : GF16Quot → (Fin 4 → ZMod 2) :=
  Quotient.lift (fun p => fun i : Fin 4 => (p %ₘ gf16Poly).coeff i) <| by
    intro p q h
    have heq : Ideal.Quotient.mk GF16Ideal p = Ideal.Quotient.mk GF16Ideal q :=
      Quotient.sound h
    have hmem : p - q ∈ GF16Ideal := Ideal.Quotient.eq.mp heq
    have hmod : p %ₘ gf16Poly = q %ₘ gf16Poly := modByMonic_eq_of_sub_mem hmem
    funext i
    rw [hmod]

/-- Equivalence between 4-bit vectors over `ZMod 2` and `GF(2)[X] / (X^4 + X + 1)`. -/
def gf16Equiv : (Fin 4 → ZMod 2) ≃ GF16Quot where
  toFun v := Ideal.Quotient.mk GF16Ideal (toPoly v)
  invFun := fromQuot
  left_inv v := by
    change (fun i : Fin 4 => (toPoly v %ₘ gf16Poly).coeff i) = v
    funext i
    rw [modByMonic_toPoly, coeff_toPoly]
  right_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk GF16Ideal (toPoly (fun i : Fin 4 => (p %ₘ gf16Poly).coeff i)) =
      Ideal.Quotient.mk GF16Ideal p
    rw [toPoly_coeff_eq (degree_modByMonic_lt p gf16Poly_monic), mk_modByMonic]

lemma mk_toPoly_fromQuot (x : GF16Quot) :
    Ideal.Quotient.mk GF16Ideal (toPoly (fromQuot x)) = x :=
  gf16Equiv.apply_symm_apply x

instance : Fintype GF16Quot :=
  Fintype.ofEquiv (Fin 4 → ZMod 2) gf16Equiv

lemma card_GF16Quot : Fintype.card GF16Quot = 16 := by
  rw [Fintype.card_congr gf16Equiv.symm, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

end GF16Construction

universe u
variable {GF16 : Type u} [Field GF16] [Fintype GF16]

/-- Multiply two elements of `GF(16)` via the polynomial representation in `GF(2)[X] / (X^4 + X + 1)`:
1. Map `a` and `b` to their degree < 4 polynomial representatives `pa, pb ∈ GF(2)[X]`.
2. Multiply `pa * pb` as polynomials over `GF(2)`.
3. Reduce the product modulo the irreducible polynomial `X^4 + X + 1`.
4. Map the reduced polynomial back to `GF16`. -/
def mulViaPoly (a b : GF16) : GF16 :=
  if h : Fintype.card GF16 = 16 then
    let φ : GF16 ≃+* GF16Construction.GF16Quot :=
      FiniteField.equivOfCardEq (h.trans GF16Construction.card_GF16Quot.symm)
    let pa : Polynomial (ZMod 2) := GF16Construction.toPoly (GF16Construction.fromQuot (φ a))
    let pb : Polynomial (ZMod 2) := GF16Construction.toPoly (GF16Construction.fromQuot (φ b))
    let prodMod : Polynomial (ZMod 2) := (pa * pb) %ₘ GF16Construction.gf16Poly
    φ.symm (Ideal.Quotient.mk GF16Construction.GF16Ideal prodMod)
  else
    a * b

theorem problem_548855 (a b : GF16) (hcard : Fintype.card GF16 = 16) :
    mulViaPoly a b = a * b := by
  unfold mulViaPoly
  rw [dif_pos hcard]
  dsimp only
  rw [GF16Construction.mk_modByMonic, map_mul,
    GF16Construction.mk_toPoly_fromQuot, GF16Construction.mk_toPoly_fromQuot,
    ← map_mul, RingEquiv.symm_apply_apply]

end
