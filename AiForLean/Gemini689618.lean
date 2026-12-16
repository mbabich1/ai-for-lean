import Mathlib
import Aesop
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Nat
open ZMod

theorem problem_3499 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
  (Fintype.card
      {x : (ZMod p)ˣ //
        (¬ ∃ y : (ZMod p)ˣ, y ^ 2 = x) ∧ (orderOf x ≠ p - 1)}) =
    (p - 1) / 2 - Nat.totient (p - 1) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h | h
    · exact absurd h hp
    · exact h
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have h2dvd : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g :=
    IsCyclic.exists_generator
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard_units]
  have hpow_dvd : ∀ a b : ℕ, g ^ a = g ^ b → a ≤ b → p - 1 ∣ b - a := by
    intro a b hab hle
    have h1 : g ^ (b - a) = 1 := by
      have h2 : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, hab, mul_one]
      exact mul_left_cancel h2
    rw [← hord_g]
    exact orderOf_dvd_of_pow_eq_one h1
  let f : Fin (p - 1) → (ZMod p)ˣ := fun k => g ^ (k : ℕ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    rcases le_total (a : ℕ) (b : ℕ) with hle | hle
    · have hd := hpow_dvd a b hab hle
      have h0 : (b : ℕ) - (a : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      exact Fin.ext (by omega)
    · have hd := hpow_dvd b a hab.symm hle
      have h0 : (a : ℕ) - (b : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      exact Fin.ext (by omega)
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf_inj, by rw [Fintype.card_fin, hcard_units]⟩
  let S : Finset (ZMod p)ˣ := Finset.univ.filter (fun x => ¬ ∃ y : (ZMod p)ˣ, y ^ 2 = x)
  let P : Finset (ZMod p)ˣ := Finset.univ.filter (fun x => orderOf x = p - 1)
  have hlhs :
      Fintype.card {x : (ZMod p)ˣ // (¬ ∃ y : (ZMod p)ˣ, y ^ 2 = x) ∧ orderOf x ≠ p - 1} =
        (S \ P).card := by
    apply Fintype.card_of_subtype (S \ P)
    intro x
    simp [S, P]
  have hPS : P ⊆ S := by
    intro x hx
    simp only [P, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rintro ⟨y, rfl⟩
    have hpow : (y ^ 2) ^ ((p - 1) / 2) = 1 := by
      rw [← pow_mul]
      have hmul : 2 * ((p - 1) / 2) = p - 1 := by omega
      rw [hmul, ← hcard_units]
      exact pow_card_eq_one
    have hdvd : orderOf (y ^ 2) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hpow
    rw [hx] at hdvd
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcard_sdiff : (S \ P).card = S.card - P.card := by
    have hdisj : Disjoint (S \ P) P := Finset.sdiff_disjoint
    have hunion : (S \ P) ∪ P = S := Finset.sdiff_union_of_subset hPS
    have hsum : (S \ P).card + P.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hqr_iff : ∀ k : Fin (p - 1), (∃ y : (ZMod p)ˣ, y ^ 2 = f k) ↔ (k : ℕ) % 2 = 0 := by
    intro k
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨m, rfl⟩ := hf_bij.2 y
      have hpow : g ^ ((m : ℕ) * 2) = g ^ (k : ℕ) := by
        simpa [f, pow_mul] using hy
      rcases le_total ((m : ℕ) * 2) (k : ℕ) with hle | hle
      · have hd := dvd_trans h2dvd (hpow_dvd ((m : ℕ) * 2) (k : ℕ) hpow hle)
        rcases hd with ⟨q, hq⟩
        omega
      · have hd := dvd_trans h2dvd (hpow_dvd (k : ℕ) ((m : ℕ) * 2) hpow.symm hle)
        rcases hd with ⟨q, hq⟩
        omega
    · intro hk
      refine ⟨g ^ ((k : ℕ) / 2), ?_⟩
      change (g ^ ((k : ℕ) / 2)) ^ 2 = g ^ (k : ℕ)
      rw [← pow_mul]
      congr 1
      omega
  have hS : S.card = (p - 1) / 2 := by
    have hfin : (p - 1) / 2 = (Finset.univ : Finset (Fin ((p - 1) / 2))).card := by simp
    rw [hfin]
    symm
    apply Finset.card_bij
      (fun (i : Fin ((p - 1) / 2)) _ => f ⟨2 * i.val + 1, by have := i.isLt; omega⟩)
    · intro i _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hqr_iff]
      dsimp
      omega
    · intro i _ j _ h
      have hij := hf_inj h
      have hval := congrArg Fin.val hij
      dsimp at hval
      exact Fin.ext (by omega)
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨k, rfl⟩ := hf_bij.2 x
      rw [hqr_iff] at hx
      have hk_lt := k.isLt
      refine ⟨⟨(k : ℕ) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      congr 1
      apply Fin.ext
      dsimp
      omega
  have hord_iff : ∀ k : Fin (p - 1), orderOf (f k) = p - 1 ↔ (p - 1).Coprime (k : ℕ) := by
    intro k
    have hg_pow : g ^ (p - 1) = 1 := by
      rw [← hord_g]
      exact pow_orderOf_eq_one g
    constructor
    · intro h
      have hd1 : Nat.gcd (p - 1) (k : ℕ) ∣ p - 1 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (p - 1) (k : ℕ) ∣ (k : ℕ) := Nat.gcd_dvd_right _ _
      rcases hd1 with ⟨m, hm⟩
      rcases hd2 with ⟨k', hk'⟩
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm
        omega
      have hpow : (f k) ^ m = 1 := by
        change (g ^ (k : ℕ)) ^ m = 1
        rw [← pow_mul, hk',
          show Nat.gcd (p - 1) (k : ℕ) * k' * m = (Nat.gcd (p - 1) (k : ℕ) * m) * k' by ring,
          ← hm, pow_mul, hg_pow, one_pow]
      have hdvd : p - 1 ∣ m := by
        rw [← h]
        exact orderOf_dvd_of_pow_eq_one hpow
      have hle : p - 1 ≤ m := Nat.le_of_dvd hm_pos hdvd
      have hd_pos : 0 < Nat.gcd (p - 1) (k : ℕ) := Nat.gcd_pos_of_pos_left (k : ℕ) (by omega)
      have hd_le : Nat.gcd (p - 1) (k : ℕ) ≤ 1 := by
        have hmul : Nat.gcd (p - 1) (k : ℕ) * m ≤ 1 * m := by
          rw [← hm, one_mul]
          exact hle
        exact Nat.le_of_mul_le_mul_right hmul hm_pos
      exact Nat.le_antisymm hd_le hd_pos
    · intro hcop
      have hdvd1 : orderOf (f k) ∣ p - 1 := by
        apply orderOf_dvd_of_pow_eq_one
        change (g ^ (k : ℕ)) ^ (p - 1) = 1
        rw [← pow_mul, mul_comm, pow_mul, hg_pow, one_pow]
      have hdvd2 : p - 1 ∣ orderOf (f k) := by
        have h1 : p - 1 ∣ (k : ℕ) * orderOf (f k) := by
          rw [← hord_g]
          apply orderOf_dvd_of_pow_eq_one
          rw [pow_mul]
          exact pow_orderOf_eq_one (f k)
        exact hcop.dvd_of_dvd_mul_left h1
      exact Nat.dvd_antisymm hdvd1 hdvd2
  have hP : P.card = Nat.totient (p - 1) := by
    rw [Nat.totient]
    symm
    apply Finset.card_bij
      (fun (n : ℕ) (hn : n ∈ (Finset.range (p - 1)).filter (p - 1).Coprime) =>
        f ⟨n, Finset.mem_range.mp (Finset.mem_filter.mp hn).1⟩)
    · intro n hn
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hord_iff]
      exact (Finset.mem_filter.mp hn).2
    · intro a ha b hb h
      have hab := hf_inj h
      exact congrArg Fin.val hab
    · intro x hx
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨k, rfl⟩ := hf_bij.2 x
      rw [hord_iff] at hx
      refine ⟨(k : ℕ), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨k.isLt, hx⟩
  rw [hlhs, hcard_sdiff, hS, hP]