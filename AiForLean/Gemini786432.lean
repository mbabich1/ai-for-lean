import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def sum_range (n : Nat) (f : Nat → Int) : Int :=
  Nat.recOn n
    0
    (fun i ih => ih + f (i + 1))

theorem problem_384437 (X Y n : Nat) (hXY : X > Y) (hn : 0 < n) :
  ∃ a b : Nat → Nat,
    (X : Int) ^ (n + 1) =
      sum_range n (fun i => (a i : Int) * (X : Int) ^ i - (b i : Int) * (Y : Int) ^ i) := by
  have sum_range_eq_zero : ∀ (m : Nat) (f : Nat → Int),
      (∀ i, 1 ≤ i → i ≤ m → f i = 0) → sum_range m f = 0 := by
    intro m f hf
    induction m with
    | zero => rfl
    | succ m ih =>
      change sum_range m f + f (m + 1) = 0
      rw [ih (fun i hi1 hi2 => hf i hi1 (Nat.le_succ_of_le hi2))]
      rw [hf (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_refl (m + 1))]
      exact Int.zero_add 0
  cases n with
  | zero =>
    exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    refine ⟨fun i => if i = k + 1 then X else 0, fun _ => 0, ?_⟩
    let f : Nat → Int :=
      fun i => ((if i = k + 1 then X else 0 : Nat) : Int) * (X : Int) ^ i - ((0 : Nat) : Int) * (Y : Int) ^ i
    change (X : Int) ^ (k + 1 + 1) = sum_range k f + f (k + 1)
    have hzero : sum_range k f = 0 := by
      apply sum_range_eq_zero
      intro i _ hik
      have hne : i ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hik)
      dsimp only [f]
      rw [if_neg hne]
      simp
    rw [hzero, Int.zero_add]
    dsimp only [f]
    rw [if_pos rfl]
    rw [Nat.cast_zero, Int.zero_mul, Int.sub_zero]
    ring