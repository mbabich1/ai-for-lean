import Mathlib
import Aesop
import Mathlib.Data.Finset.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Finset

theorem problem_417850 (C : Finset ℕ)
    (hCsub : C ⊆ Finset.range 103)
    (hCcard : C.card = 10) :
  ∃ A B : Finset ℕ,
    A ⊆ C ∧ B ⊆ C ∧
    A.Nonempty ∧ B.Nonempty ∧
    A ≠ B ∧
    A.sum id = B.sum id := by
  let S : Finset (Finset ℕ) := C.powerset.erase ∅
  let T : Finset ℕ := Finset.range 1021
  have hEmpty : (∅ : Finset ℕ) ∈ C.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset C)
  have hScard : S.card = 1023 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hEmpty, Finset.card_powerset, hCcard]
    norm_num
  have hTcard : T.card = 1021 := Finset.card_range 1021
  have hcard : T.card < S.card := by
    rw [hTcard, hScard]
    norm_num
  have hmaps : ∀ A ∈ S, A.sum id ∈ T := by
    intro A hA
    dsimp [S, T] at hA ⊢
    rw [Finset.mem_erase, Finset.mem_powerset] at hA
    rw [Finset.mem_range]
    have hsum_le : A.sum id ≤ A.sum (fun _ : ℕ => (102 : ℕ)) := by
      apply Finset.sum_le_sum
      intro x hx
      have hxC : x ∈ C := hA.2 hx
      have hxRange : x ∈ Finset.range 103 := hCsub hxC
      rw [Finset.mem_range] at hxRange
      dsimp [id]
      omega
    have hsum_const : A.sum (fun _ : ℕ => (102 : ℕ)) = A.card * 102 := by
      rw [Finset.sum_const, smul_eq_mul]
    have hAcard : A.card ≤ C.card := Finset.card_le_card hA.2
    omega
  obtain ⟨A, hAS, B, hBS, hABne, hABsum⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  dsimp [S] at hAS hBS
  rw [Finset.mem_erase, Finset.mem_powerset] at hAS hBS
  exact ⟨A, B, hAS.2, hBS.2,
    Finset.nonempty_iff_ne_empty.mpr hAS.1,
    Finset.nonempty_iff_ne_empty.mpr hBS.1,
    hABne, hABsum⟩