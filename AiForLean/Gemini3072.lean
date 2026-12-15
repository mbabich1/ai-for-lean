import Mathlib
import Aesop
import Init.Data.Nat.Basic
import Init.Data.List.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Nat

def IsTwoDigit (n : Nat) : Prop :=
  10 ≤ n ∧ n ≤ 99
def IsRepeatedDigit (n : Nat) : Prop :=
  ∃ a : Nat, 1 ≤ a ∧ a ≤ 9 ∧ n = 11 * a
inductive Nodup : List Nat → Prop
| nil  : Nodup []
| cons {a : Nat} {l : List Nat} :
    (¬ a ∈ l) →
    Nodup l →
    Nodup (a :: l)

private lemma nodup_getElem_ne : ∀ {l : List Nat} (_ : Nodup l) {i j : Fin l.length},
    i ≠ j → l[i.val]'i.isLt ≠ l[j.val]'j.isLt
  | [], .nil, i, _, _ => Fin.elim0 i
  | _ :: _, .cons _ _, ⟨0, _⟩, ⟨0, _⟩, hne => absurd rfl hne
  | _ :: t, .cons ha _, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => by
      intro heq
      have hmem : t[j]'(Nat.lt_of_succ_lt_succ hj) ∈ t := List.getElem_mem _
      exact ha (heq.symm ▸ hmem)
  | _ :: t, .cons ha _, ⟨i + 1, hi⟩, ⟨0, _⟩, _ => by
      intro heq
      have hmem : t[i]'(Nat.lt_of_succ_lt_succ hi) ∈ t := List.getElem_mem _
      exact ha (heq ▸ hmem)
  | _ :: t, .cons _ ht, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hne => by
      have hne' : (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin t.length) ≠
          ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
        intro h
        apply hne
        cases h
        rfl
      exact nodup_getElem_ne ht hne'

theorem problem_543974
  (l : List Nat)
  (hl_len    : l.length = 12)
  (hl_nodup  : Nodup l)
  (hl_range  : ∀ n, n ∈ l → IsTwoDigit n) :
  ∃ i, i ∈ l ∧ ∃ j, j ∈ l ∧ i < j ∧ IsRepeatedDigit (j - i) := by
  let f : Fin l.length → Fin 11 := fun k => ⟨(l[k.val]'k.isLt) % 11, Nat.mod_lt _ (by decide)⟩
  have hcard : Fintype.card (Fin 11) < Fintype.card (Fin l.length) := by
    simp [hl_len]
  obtain ⟨k1, k2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hx_mem : l[k1.val]'k1.isLt ∈ l := List.getElem_mem k1.isLt
  have hy_mem : l[k2.val]'k2.isLt ∈ l := List.getElem_mem k2.isLt
  have hxy_ne : l[k1.val]'k1.isLt ≠ l[k2.val]'k2.isLt := nodup_getElem_ne hl_nodup hne
  have hmod : (l[k1.val]'k1.isLt) % 11 = (l[k2.val]'k2.isLt) % 11 := congrArg Fin.val heq
  have hgoal : ∀ a b, a ∈ l → b ∈ l → a < b → a % 11 = b % 11 →
      ∃ i, i ∈ l ∧ ∃ j, j ∈ l ∧ i < j ∧ IsRepeatedDigit (j - i) := by
    intro a b ha hb hab hmod_ab
    refine ⟨a, ha, b, hb, hab, ?_⟩
    have ha_range := hl_range a ha
    have hb_range := hl_range b hb
    unfold IsTwoDigit at ha_range hb_range
    unfold IsRepeatedDigit
    refine ⟨(b - a) / 11, ?_, ?_, ?_⟩ <;> omega
  rcases Nat.lt_or_gt_of_ne hxy_ne with hlt | hgt
  · exact hgoal _ _ hx_mem hy_mem hlt hmod
  · exact hgoal _ _ hy_mem hx_mem hgt hmod.symm