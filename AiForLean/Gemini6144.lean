import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def choose' : Nat → Nat → Nat
| _, 0 => 1
| 0, Nat.succ _ => 0
| Nat.succ n, Nat.succ k => choose' n k + choose' n (Nat.succ k)
def sum_range (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc k => acc + f k) 0

private lemma sum_range_zero (f : Nat → Nat) : sum_range 0 f = f 0 := by
  simp [sum_range]

private lemma sum_range_succ (n : Nat) (f : Nat → Nat) :
    sum_range (n + 1) f = sum_range n f + f (n + 1) := by
  simp [sum_range, List.range_succ]

private lemma sum_range_add (n : Nat) (f g : Nat → Nat) :
    sum_range n (fun k => f k + g k) = sum_range n f + sum_range n g := by
  induction n with
  | zero => simp [sum_range_zero]
  | succ n ih =>
    simp [sum_range_succ, ih]
    omega

private lemma sum_range_mul_left (n : Nat) (c : Nat) (f : Nat → Nat) :
    sum_range n (fun k => c * f k) = c * sum_range n f := by
  induction n with
  | zero => simp [sum_range_zero]
  | succ n ih =>
    simp [sum_range_succ, ih, Nat.mul_add]

private lemma sum_range_shift (n : Nat) (f : Nat → Nat) :
    sum_range (n + 1) f = f 0 + sum_range n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sum_range_succ, sum_range_zero]
  | succ n ih =>
    simp [sum_range_succ, ih, Nat.add_assoc]

private lemma choose'_eq_zero_of_lt {n k : Nat} (h : n < k) : choose' n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp [choose', ih (by omega), ih (by omega)]

private lemma sum_pow_mul_choose' (a n : Nat) :
    sum_range n (fun k => a ^ k * choose' n k) = (a + 1) ^ n := by
  induction n with
  | zero => simp [sum_range_zero, choose']
  | succ n ih =>
    rw [sum_range_shift]
    have h0 : a ^ 0 * choose' (n + 1) 0 = 1 := by simp [choose']
    rw [h0]
    have h1 :
        sum_range n (fun k => a ^ (k + 1) * choose' (n + 1) (k + 1)) =
        sum_range n (fun k => a * (a ^ k * choose' n k)) +
        sum_range n (fun k => a ^ (k + 1) * choose' n (k + 1)) := by
      rw [← sum_range_add]
      congr 1
      funext k
      simp [choose', Nat.mul_add]
      ring
    rw [h1, sum_range_mul_left, ih]
    have h2 :
        1 + sum_range n (fun k => a ^ (k + 1) * choose' n (k + 1)) = (a + 1) ^ n := by
      have hs := sum_range_shift n (fun k => a ^ k * choose' n k)
      have hz : a ^ 0 * choose' n 0 = 1 := by simp [choose']
      rw [hz] at hs
      rw [← hs, sum_range_succ, ih, choose'_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    calc
      1 + (a * (a + 1) ^ n + sum_range n (fun k => a ^ (k + 1) * choose' n (k + 1)))
          = a * (a + 1) ^ n + (1 + sum_range n (fun k => a ^ (k + 1) * choose' n (k + 1))) := by
            ring
      _ = a * (a + 1) ^ n + (a + 1) ^ n := by rw [h2]
      _ = (a + 1) ^ (n + 1) := by ring

theorem problem_443545 (n : Nat) :
    sum_range n (fun k => (3 ^ k - 1) * choose' n k) = 4 ^ n - 2 ^ n := by
  have hsum :
      sum_range n (fun k => (3 ^ k - 1) * choose' n k) +
      sum_range n (fun k => 1 ^ k * choose' n k) =
      sum_range n (fun k => 3 ^ k * choose' n k) := by
    rw [← sum_range_add]
    congr 1
    funext k
    have hle : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hsub : 3 ^ k - 1 + 1 = 3 ^ k := Nat.sub_add_cancel hle
    calc
      (3 ^ k - 1) * choose' n k + 1 ^ k * choose' n k
          = (3 ^ k - 1 + 1) * choose' n k := by simp [Nat.add_mul]
      _ = 3 ^ k * choose' n k := by rw [hsub]
  rw [sum_pow_mul_choose' 1 n, sum_pow_mul_choose' 3 n] at hsum
  norm_num at hsum
  omega
