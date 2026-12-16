import Mathlib
import Aesop
-- import Mathlib.Data.Real.Irrational
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

/--
Command:
python afl/load_data.py lean.jsonl -n 210 -p main_prompt.md
--/

namespace Geometry
noncomputable def bisectorLengthB (a b c : ℝ) : ℝ :=
  Real.sqrt (a * c * (1 - b ^ 2 / (a + c) ^ 2))
noncomputable def bisectorLengthC (a b c : ℝ) : ℝ :=
  Real.sqrt (a * b * (1 - c ^ 2 / (a + b) ^ 2))
noncomputable def circumradius (a : ℝ) : ℝ :=
  a / 2
noncomputable def inradius (a b c : ℝ) : ℝ :=
  (b + c - a) / 2
theorem problem_195553 {a b c : ℝ}
  (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
  (hyp : a ^ 2 = b ^ 2 + c ^ 2) :
  Irrational ((bisectorLengthB a b c * bisectorLengthC a b c) /
    (circumradius a * inradius a b c)) := by
  have hab : 0 < a + b := by linarith
  have hac : 0 < a + c := by linarith
  have habc : 0 < a + b + c := by linarith
  have hbc_sub_a : 0 < b + c - a := by
    by_contra h
    push_neg at h
    have h1 : (b + c) ^ 2 ≤ a ^ 2 := by nlinarith
    have h2 : 0 < b * c := mul_pos hb hc
    linarith [show (b + c) ^ 2 = b ^ 2 + 2 * (b * c) + c ^ 2 by ring]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hab_ne : a + b ≠ 0 := ne_of_gt hab
  have hac_ne : a + c ≠ 0 := ne_of_gt hac
  have habc_ne : a + b + c ≠ 0 := ne_of_gt habc
  have hbc_sub_a_ne : b + c - a ≠ 0 := ne_of_gt hbc_sub_a
  have hB_arg : a * c * (1 - b ^ 2 / (a + c) ^ 2) = 2 * a * c ^ 2 / (a + c) := by
    have h1 : a * c * (1 - b ^ 2 / (a + c) ^ 2) =
        (a * c * ((a + c) ^ 2 - b ^ 2)) / (a + c) ^ 2 := by
      field_simp [hac_ne]
    have h2 : a * c * ((a + c) ^ 2 - b ^ 2) = 2 * a * c ^ 2 * (a + c) := by
      linear_combination a * c * hyp
    rw [h1, h2]
    field_simp [hac_ne]
    ring
  have hC_arg : a * b * (1 - c ^ 2 / (a + b) ^ 2) = 2 * a * b ^ 2 / (a + b) := by
    have h1 : a * b * (1 - c ^ 2 / (a + b) ^ 2) =
        (a * b * ((a + b) ^ 2 - c ^ 2)) / (a + b) ^ 2 := by
      field_simp [hab_ne]
    have h2 : a * b * ((a + b) ^ 2 - c ^ 2) = 2 * a * b ^ 2 * (a + b) := by
      linear_combination a * b * hyp
    rw [h1, h2]
    field_simp [hab_ne]
    ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (2 * a * c ^ 2 / (a + c)) * (2 * a * b ^ 2 / (a + b)) =
      (2 * Real.sqrt 2 * a * b * c / (a + b + c)) ^ 2 := by
    have h1 : 2 * ((a + b) * (a + c)) = (a + b + c) ^ 2 := by
      linear_combination hyp
    have h2 : (2 * a * c ^ 2 / (a + c)) * (2 * a * b ^ 2 / (a + b)) =
        8 * a ^ 2 * b ^ 2 * c ^ 2 / (2 * ((a + b) * (a + c))) := by
      field_simp [hab_ne, hac_ne]
      ring
    rw [h2, h1]
    field_simp [habc_ne]
    calc
      8 * a ^ 2 * b ^ 2 * c ^ 2 = 4 * 2 * a ^ 2 * b ^ 2 * c ^ 2 := by ring
      _ = 4 * Real.sqrt 2 ^ 2 * a ^ 2 * b ^ 2 * c ^ 2 := by rw [hsq2]
      _ = (2 * Real.sqrt 2 * a * b * c) ^ 2 := by ring
  have hnum : bisectorLengthB a b c * bisectorLengthC a b c =
      2 * Real.sqrt 2 * a * b * c / (a + b + c) := by
    unfold bisectorLengthB bisectorLengthC
    rw [hB_arg, hC_arg]
    rw [← Real.sqrt_mul (by positivity)]
    rw [hprod]
    exact Real.sqrt_sq (by positivity)
  have hval : (bisectorLengthB a b c * bisectorLengthC a b c) /
      (circumradius a * inradius a b c) = 4 * Real.sqrt 2 := by
    rw [hnum]
    unfold circumradius inradius
    have h1 : (a + b + c) * (b + c - a) = 2 * b * c := by
      linear_combination -hyp
    have h2 : (2 * Real.sqrt 2 * a * b * c / (a + b + c)) /
        (a / 2 * ((b + c - a) / 2)) =
        (8 * Real.sqrt 2 * a * b * c) / (a * ((a + b + c) * (b + c - a))) := by
      field_simp [ha_ne, habc_ne, hbc_sub_a_ne]
      ring
    rw [h2, h1]
    field_simp [ha_ne, hb_ne, hc_ne]
    ring
  rw [hval]
  rintro ⟨q, hq⟩
  apply irrational_sqrt_two
  refine ⟨q / 4, ?_⟩
  push_cast
  linarith
