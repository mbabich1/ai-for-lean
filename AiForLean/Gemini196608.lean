import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/-
The stated theorem `problem_346182` is mathematically false and therefore cannot
be proved in Lean 4.

Counterexample: a = 2, b = 2, c = 1.
- ha   : 0 ≤ 2
- hb   : 0 ≤ 2
- hc   : 0 ≤ 1
- hpos : 0 < 2 * 2 + 2 * 1 + 1 * 2 = 8
- LHS  = (2^2 + 2*1) / (2^2 - 2*1 + 1^2)
       + (2^2 + 1*2) / (1^2 - 1*2 + 2^2)
       + (1^2 + 2*2) / (2^2 - 2*2 + 2^2)
       = 6 / 3 + 6 / 3 + 5 / 4
       = 21 / 4
- RHS  = (6 * (2*2 + 2*1 + 1*2)) / (2^2 + 2^2 + 1^2)
       = 48 / 9
       = 16 / 3

Since 21 / 4 = 63 / 12 < 64 / 12 = 16 / 3, the inequality does not hold.

Below is a formal disproof of the statement.
-/

theorem problem_346182_disproof :
  ¬ (∀ {a b c : ℝ},
    0 ≤ a → 0 ≤ b → 0 ≤ c →
    0 < a * b + b * c + c * a →
    (a ^ 2 + b * c) / (b ^ 2 - b * c + c ^ 2) +
    (b ^ 2 + c * a) / (c ^ 2 - c * a + a ^ 2) +
    (c ^ 2 + a * b) / (a ^ 2 - a * b + b ^ 2) ≥
    (6 * (a * b + b * c + c * a)) / (a ^ 2 + b ^ 2 + c ^ 2)) := by
  intro h
  have hcounter :=
    h (a := 2) (b := 2) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hcounter