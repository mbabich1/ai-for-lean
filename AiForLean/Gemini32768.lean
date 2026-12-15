import Mathlib
import Aesop

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat
open scoped Nat
open Nat
open Finset

def half (p : ℕ) : ℕ :=
  (p - 1) / 2

def indexPairs (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (half p)).product (Finset.Icc 1 (half p))

def expr (i j : ℕ) : ℤ :=
  ((i : ℤ) ^ 2) - 6 * (i : ℤ) * (j : ℤ) + ((j : ℤ) ^ 2)

def product_conj (p : ℕ) : ZMod p :=
  ((indexPairs p).filter
      (fun ij => (expr ij.1 ij.2 : ZMod p) ≠ 0)).prod
    (fun ij => (expr ij.1 ij.2 : ZMod p))

private lemma expr_eq_two_sub_sq (i j : ℕ) :
    expr i j = 2 * ((i : ℤ) - (j : ℤ)) ^ 2 - ((i : ℤ) + (j : ℤ)) ^ 2 := by
  unfold expr
  ring

private lemma expr_symm (i j : ℕ) : expr i j = expr j i := by
  unfold expr
  ring

private lemma half_even (p : ℕ) (hp_mod8 : p ≡ 1 [MOD 8]) : Even (half p) := by
  unfold half
  have h8 : 8 ∣ p - 1 := by
    have h1 : 1 ≤ p := by
      have := hp_mod8
      omega
    have : p % 8 = 1 := hp_mod8
    omega
  rcases h8 with ⟨k, hk⟩
  refine ⟨2 * k, ?_⟩
  omega

private lemma diag_prod (p : ℕ) [Fact p.Prime] (hp_mod8 : p ≡ 1 [MOD 8]) :
    ((Finset.Icc 1 (half p)).prod (fun i => (expr i i : ZMod p))) = (-1 : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    have : p % 8 = 1 := hp_mod8
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have : p % 8 = 1 := hp_mod8
    omega
  have hexpr_diag : ∀ i : ℕ, (expr i i : ZMod p) = (-4 : ZMod p) * ((i : ZMod p) ^ 2) := by
    intro i
    unfold expr
    push_cast
    ring
  simp_rw [hexpr_diag, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  have hcard : half p + 1 - 1 = half p := by omega
  rw [hcard]
  have heven : Even (half p) := half_even p hp_mod8
  have hneg4 : ((-4 : ZMod p) ^ (half p)) = 1 := by
    rcases heven with ⟨m, hm⟩
    have hpow : ((-4 : ZMod p) ^ (m + m)) = ((2 : ZMod p) ^ (p - 1)) ^ 2 := by
      have hp1 : p - 1 = 4 * m := by
        unfold half at hm
        have : p % 8 = 1 := hp_mod8
        omega
      rw [hp1]
      ring
    rw [hm, hpow, ZMod.pow_card_sub_one_eq_one h2_ne, one_pow]
  rw [hneg4, one_mul]
  have hfac : ((Finset.Icc 1 (half p)).prod (fun i => (i : ZMod p) ^ 2)) =
      (((half p)! : ZMod p) ^ 2) := by
    rw [Finset.prod_pow]
    congr 1
    rw [← Nat.cast_prod]
    congr 1
    exact Finset.prod_Icc_id_eq_factorial (half p)
  rw [hfac]
  -- By Wilson's theorem, ((p-1)/2)!^2 ≡ (-1)^((p-1)/2 + 1) ≡ -1 (mod p) for p ≡ 1 (mod 4)
  have hwilson : ((p - 1)! : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hprod_split : ((p - 1)! : ZMod p) = (-1 : ZMod p) ^ (half p) * (((half p)! : ZMod p) ^ 2) := by
    have h2h : 2 * half p = p - 1 := by
      unfold half
      have : p % 8 = 1 := hp_mod8
      omega
    have h1 : ((Finset.Icc 1 (p - 1)).prod (fun i => (i : ZMod p))) = ((p - 1)! : ZMod p) := by
      rw [← Nat.cast_prod, Finset.prod_Icc_id_eq_factorial]
    rw [← h1]
    have hIcc : Finset.Icc 1 (p - 1) =
        Finset.Icc 1 (half p) ∪ Finset.Icc (half p + 1) (p - 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (half p)) (Finset.Icc (half p + 1) (p - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hIcc, Finset.prod_union hdisj]
    have hleft : (Finset.Icc 1 (half p)).prod (fun i => (i : ZMod p)) = ((half p)! : ZMod p) := by
      rw [← Nat.cast_prod, Finset.prod_Icc_id_eq_factorial]
    have hright : (Finset.Icc (half p + 1) (p - 1)).prod (fun i => (i : ZMod p)) =
        (-1 : ZMod p) ^ (half p) * ((half p)! : ZMod p) := by
      have hbij : (Finset.Icc (half p + 1) (p - 1)).prod (fun i => (i : ZMod p)) =
          (Finset.Icc 1 (half p)).prod (fun i => (-(i : ZMod p))) := by
        refine Finset.prod_bij (fun i _ => p - i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_Icc] at hi₁ hi₂
          omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          refine ⟨p - j, ?_, ?_⟩
          · simp only [Finset.mem_Icc]
            omega
          · omega
        · intro i hi
          simp only [Finset.mem_Icc] at hi
          have hle : i ≤ p := by omega
          rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
      rw [hbij]
      simp_rw [neg_eq_neg_one_mul, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      rw [hcard, hleft]
    rw [hleft, hright]
    ring
  rw [hwilson] at hprod_split
  have hneg1 : (-1 : ZMod p) ^ (half p) = 1 := Even.neg_one_pow heven
  rw [hneg1, one_mul] at hprod_split
  exact hprod_split.symm

private def T_prod (p : ℕ) : ZMod p :=
  ((Finset.Icc 1 (half p)).product (Finset.Icc 1 (half p))).filter
      (fun vu => vu.1 < vu.2 ∧ ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0)
    |>.prod (fun vu => ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p))

private lemma product_conj_eq_neg_T_sq
    (p : ℕ) [Fact p.Prime] (hp_mod8 : p ≡ 1 [MOD 8]) :
    product_conj p = -(T_prod p) ^ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt2 : 2 < p := by
    have : p % 8 = 1 := hp_mod8
    omega
  have hdiag_ne : ∀ i ∈ Finset.Icc 1 (half p), (expr i i : ZMod p) ≠ 0 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have h4 : (expr i i : ZMod p) = (-4 : ZMod p) * ((i : ZMod p) ^ 2) := by
      unfold expr; push_cast; ring
    rw [h4]
    refine mul_ne_zero ?_ (pow_ne_zero 2 ?_)
    · intro h
      have h4' : (4 : ZMod p) = 0 := by linear_combination -h
      have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h4'
      have : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      have : p % 8 = 1 := hp_mod8
      omega
    · intro h
      have hdvd : p ∣ i := (ZMod.natCast_eq_zero_iff i p).mp h
      have : p ≤ i := Nat.le_of_dvd (by omega) hdvd
      unfold half at hi
      omega
  -- Split indexPairs into diagonal (i = j), upper triangle (j < i), and lower triangle (i < j)
  let S := (indexPairs p).filter (fun ij => (expr ij.1 ij.2 : ZMod p) ≠ 0)
  let S_diag := S.filter (fun ij => ij.1 = ij.2)
  let S_gt := S.filter (fun ij => ij.2 < ij.1)
  let S_lt := S.filter (fun ij => ij.1 < ij.2)
  have hS_eq : S = S_diag ∪ (S_gt ∪ S_lt) := by
    ext ij
    simp only [S, S_diag, S_gt, S_lt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy ij.1 ij.2 with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨h, hlt⟩)
      · exact Or.inl ⟨h, heq⟩
      · exact Or.inr (Or.inl ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint S_diag (S_gt ∪ S_lt) := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    simp only [S_diag, S_gt, S_lt, Finset.mem_filter, Finset.mem_union] at h1 h2
    rcases h2 with ⟨_, hgt⟩ | ⟨_, hlt⟩ <;> omega
  have hdisj2 : Disjoint S_gt S_lt := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    simp only [S_gt, S_lt, Finset.mem_filter] at h1 h2
    omega
  have hprod_S : product_conj p =
      (S_diag.prod (fun ij => (expr ij.1 ij.2 : ZMod p))) *
      (S_gt.prod (fun ij => (expr ij.1 ij.2 : ZMod p))) *
      (S_lt.prod (fun ij => (expr ij.1 ij.2 : ZMod p))) := by
    unfold product_conj
    change S.prod (fun ij => (expr ij.1 ij.2 : ZMod p)) = _
    rw [hS_eq, Finset.prod_union hdisj1, Finset.prod_union hdisj2, mul_assoc]
  have hdiag_eq : S_diag.prod (fun ij => (expr ij.1 ij.2 : ZMod p)) = -1 := by
    rw [← diag_prod p hp_mod8]
    refine Finset.prod_bij (fun ij _ => ij.1) ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [S_diag, S, indexPairs, Finset.mem_filter, Finset.mem_product] at hij
      exact hij.1.1.1
    · intro ij₁ h₁ ij₂ h₂ heq
      simp only [S_diag, Finset.mem_filter] at h₁ h₂
      ext
      · exact heq
      · rw [← h₁.2, ← h₂.2, heq]
    · intro i hi
      refine ⟨(i, i), ?_, rfl⟩
      simp only [S_diag, S, indexPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hi, hi⟩, hdiag_ne i hi⟩, rfl⟩
    · intro ij hij
      simp only [S_diag, Finset.mem_filter] at hij
      rw [hij.2]
  have hsymm_eq : S_lt.prod (fun ij => (expr ij.1 ij.2 : ZMod p)) =
      S_gt.prod (fun ij => (expr ij.1 ij.2 : ZMod p)) := by
    refine Finset.prod_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [S_lt, S_gt, S, indexPairs, Finset.mem_filter, Finset.mem_product] at hij ⊢
      refine ⟨⟨⟨hij.1.1.2, hij.1.1.1⟩, ?_⟩, hij.2⟩
      rw [expr_symm]
      exact hij.1.2
    · intro ij₁ _ ij₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ij hij
      refine ⟨(ij.2, ij.1), ?_, Prod.ext rfl rfl⟩
      simp only [S_lt, S_gt, S, indexPairs, Finset.mem_filter, Finset.mem_product] at hij ⊢
      refine ⟨⟨⟨hij.1.1.2, hij.1.1.1⟩, ?_⟩, hij.2⟩
      rw [expr_symm]
      exact hij.1.2
    · intro ij _
      rw [expr_symm]
  rw [hprod_S, hdiag_eq, hsymm_eq, neg_one_mul, ← sq]
  congr 1
  -- Change of variables v = i - j, u = i + j shows (∏_{j < i} expr i j)^2 = (T_prod p)^2
  let R := S_gt.prod (fun ij => (expr ij.1 ij.2 : ZMod p))
  change R ^ 2 = (T_prod p) ^ 2
  -- Bijection (i, j) ↦ (i - j, i + j) maps S_gt to A = {(v, u) | 1 ≤ v < h, v+2 ≤ u ≤ 2h-v, u ≡ v [MOD 2], 2v^2-u^2 ≠ 0}
  let A := ((Finset.Icc 1 (half p - 1)).product (Finset.Icc 1 (p - 1))).filter
    (fun vu => vu.1 + 2 ≤ vu.2 ∧ vu.2 ≤ 2 * half p - vu.1 ∧ vu.2 % 2 = vu.1 % 2 ∧
      ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0)
  let B := ((Finset.Icc 1 (half p - 1)).product (Finset.Icc 1 (p - 1))).filter
    (fun vu => vu.1 + 1 ≤ vu.2 ∧ vu.2 ≤ p - 1 - vu.1 ∧ vu.2 % 2 ≠ vu.1 % 2 ∧
      ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0)
  have hR_eq_A : R = A.prod (fun vu => ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p)) := by
    refine Finset.prod_bij (fun ij _ => (ij.1 - ij.2, ij.1 + ij.2)) ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [S_gt, S, indexPairs, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hij ⊢
      rcases hij with ⟨⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hne⟩, hlt⟩
      have h2h : 2 * half p = p - 1 := by
        unfold half; have : p % 8 = 1 := hp_mod8; omega
      have hcast : ((2 * ((ij.1 - ij.2 : ℕ) : ℤ) ^ 2 - ((ij.1 + ij.2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) =
          (expr ij.1 ij.2 : ZMod p) := by
        rw [expr_eq_two_sub_sq, Nat.cast_sub (le_of_lt hlt), Nat.cast_add]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega, ?_⟩
      rw [hcast]
      exact hne
    · intro ij₁ h₁ ij₂ h₂ heq
      simp only [S_gt, Finset.mem_filter] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro vu hvu
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hvu
      rcases hvu with ⟨⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩⟩, hge, hle, hpar, hne⟩
      refine ⟨((vu.2 + vu.1) / 2, (vu.2 - vu.1) / 2), ?_, ?_⟩
      · simp only [S_gt, S, indexPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hi : (vu.2 + vu.1) / 2 - (vu.2 - vu.1) / 2 = vu.1 := by omega
        have hj : (vu.2 + vu.1) / 2 + (vu.2 - vu.1) / 2 = vu.2 := by omega
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, by omega⟩
        rw [expr_eq_two_sub_sq]
        have hsub : (((vu.2 + vu.1) / 2 : ℕ) : ℤ) - (((vu.2 - vu.1) / 2 : ℕ) : ℤ) = (vu.1 : ℤ) := by omega
        have hadd : (((vu.2 + vu.1) / 2 : ℕ) : ℤ) + (((vu.2 - vu.1) / 2 : ℕ) : ℤ) = (vu.2 : ℤ) := by omega
        rw [hsub, hadd]
        exact hne
      · ext <;> omega
    · intro ij hij
      simp only [S_gt, Finset.mem_filter] at hij
      rw [expr_eq_two_sub_sq, Nat.cast_sub (le_of_lt hij.2), Nat.cast_add]
  have hA_eq_B : A.prod (fun vu => ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p)) =
      B.prod (fun vu => ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p)) := by
    have h2h : 2 * half p = p - 1 := by
      unfold half; have : p % 8 = 1 := hp_mod8; omega
    have hp_odd : p % 2 = 1 := by
      have : p % 8 = 1 := hp_mod8; omega
    refine Finset.prod_bij (fun vu _ => (vu.1, p - vu.2)) ?_ ?_ ?_ ?_
    · intro vu hvu
      simp only [A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hvu ⊢
      rcases hvu with ⟨⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩⟩, hge, hle, hpar, hne⟩
      have hcast : ((2 * (vu.1 : ℤ) ^ 2 - ((p - vu.2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) =
          ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p) := by
        rw [Nat.cast_sub (by omega : vu.2 ≤ p)]
        push_cast
        rw [ZMod.natCast_self]
        ring
      refine ⟨⟨⟨hv1, hv2⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega, ?_⟩
      rw [hcast]
      exact hne
    · intro vu₁ h₁ vu₂ h₂ heq
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro vu hvu
      simp only [A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hvu ⊢
      rcases hvu with ⟨⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩⟩, hge, hle, hpar, hne⟩
      refine ⟨(vu.1, p - vu.2), ?_, ?_⟩
      · have hcast : ((2 * (vu.1 : ℤ) ^ 2 - ((p - vu.2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) =
            ((2 * (vu.1 : ℤ) ^ 2 - (vu.2 : ℤ) ^ 2 : ℤ) : ZMod p) := by
          rw [Nat.cast_sub (by omega : vu.2 ≤ p)]
          push_cast
          rw [ZMod.natCast_self]
          ring
        refine ⟨⟨⟨hv1, hv2⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega, ?_⟩
        rw [hcast]
        exact hne
      · ext <;> omega
    · intro vu hvu
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hvu
      rw [Nat.cast_sub (by omega : vu.2 ≤ p)]
      push_cast
      rw [ZMod.natCast_self]
      ring
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro vu h1 h2
    simp only [A, B, Finset.mem_filter] at h1 h2
    exact h2.2.2.1 h1.2.2.1
  let C := ((Finset.Icc 1 (half p - 1)).product (Finset.Icc 1 (p - 1))).filter
    (fun vu => vu.1 + 1 ≤ vu.2 ∧ vu.2 ≤ p - 1