import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

theorem problem_310876
  (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) :
  ( Real.sqrt a / (Real.sqrt a + b ^ 2 + c ^ 2) +
    Real.sqrt b / (Real.sqrt b + c ^ 2 + a ^ 2) +
    Real.sqrt c / (Real.sqrt c + a ^ 2 + b ^ 2) ) ≤ 1 ∧
  1 ≤ ( Real.sqrt a / (Real.sqrt a + 2 * b * c) +
        Real.sqrt b / (Real.sqrt b + 2 * c * a) +
        Real.sqrt c / (Real.sqrt c + 2 * a * b) ) := by
  set x := Real.sqrt a
  set y := Real.sqrt b
  set z := Real.sqrt c
  have hx : 0 < x := Real.sqrt_pos.mpr ha
  have hy : 0 < y := Real.sqrt_pos.mpr hb
  have hz : 0 < z := Real.sqrt_pos.mpr hc
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha.le
  have hy2 : y ^ 2 = b := Real.sq_sqrt hb.le
  have hz2 : z ^ 2 = c := Real.sq_sqrt hc.le
  have hxyz_sq : (x * y * z) ^ 2 = 1 := by
    calc (x * y * z) ^ 2 = x ^ 2 * y ^ 2 * z ^ 2 := by ring
      _ = a * b * c := by rw [hx2, hy2, hz2]
      _ = 1 := habc
  have hxyz : x * y * z = 1 := by
    have hpos : 0 < x * y * z := by positivity
    have hfac : (x * y * z - 1) * (x * y * z + 1) = 0 := by
      calc (x * y * z - 1) * (x * y * z + 1) = (x * y * z) ^ 2 - 1 := by ring
        _ = 0 := by linarith [hxyz_sq]
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  constructor
  · have ha2 : a ^ 2 = x ^ 4 := by rw [← hx2]; ring
    have hb2 : b ^ 2 = y ^ 4 := by rw [← hy2]; ring
    have hc2 : c ^ 2 = z ^ 4 := by rw [← hz2]; ring
    rw [ha2, hb2, hc2]
    have h_le : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u * v * w = 1 →
        u / (u + v ^ 4 + w ^ 4) ≤ u ^ 2 / (u ^ 2 + v ^ 2 + w ^ 2) := by
      intro u v w hu hv hw huvw
      have hd1 : u + v ^ 4 + w ^ 4 ≠ 0 := by positivity
      have hd2 : u ^ 2 + v ^ 2 + w ^ 2 ≠ 0 := by positivity
      have hdiff_eq : u ^ 2 / (u ^ 2 + v ^ 2 + w ^ 2) - u / (u + v ^ 4 + w ^ 4) =
          (u ^ 2 * (u + v ^ 4 + w ^ 4) - u * (u ^ 2 + v ^ 2 + w ^ 2)) /
          ((u ^ 2 + v ^ 2 + w ^ 2) * (u + v ^ 4 + w ^ 4)) := by
        field_simp [hd1, hd2] <;> ring
      have hdiff : u ^ 2 * (u + v ^ 4 + w ^ 4) - u * (u ^ 2 + v ^ 2 + w ^ 2) =
          u ^ 2 * (v - w) ^ 2 * (v ^ 2 + v * w + w ^ 2) := by
        calc u ^ 2 * (u + v ^ 4 + w ^ 4) - u * (u ^ 2 + v ^ 2 + w ^ 2)
            = u ^ 2 * (u + v ^ 4 + w ^ 4) - u * (u ^ 2 + (u * v * w) * (v ^ 2 + w ^ 2)) := by
                rw [huvw, one_mul]
          _ = u ^ 2 * (v - w) ^ 2 * (v ^ 2 + v * w + w ^ 2) := by ring
      have hnonneg : 0 ≤ u ^ 2 / (u ^ 2 + v ^ 2 + w ^ 2) - u / (u + v ^ 4 + w ^ 4) := by
        rw [hdiff_eq, hdiff]
        positivity
      linarith
    have h1 := h_le x y z hx hy hz hxyz
    have h2 := h_le y z x hy hz hx (by rw [← hxyz]; ring)
    have h3 := h_le z x y hz hx hy (by rw [← hxyz]; ring)
    have hsum_eq : x ^ 2 / (x ^ 2 + y ^ 2 + z ^ 2) +
                   y ^ 2 / (y ^ 2 + z ^ 2 + x ^ 2) +
                   z ^ 2 / (z ^ 2 + x ^ 2 + y ^ 2) = 1 := by
      have hden : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := by positivity
      have hden2 : y ^ 2 + z ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by ring
      have hden3 : z ^ 2 + x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by ring
      rw [hden2, hden3]
      field_simp [hden] <;> ring
    linarith
  · rw [← hx2, ← hy2, ← hz2]
    have hterm : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u * v * w = 1 →
        u / (u + 2 * v ^ 2 * w ^ 2) = u ^ 3 / (u ^ 3 + 2) := by
      intro u v w hu hv hw huvw
      have hd1 : u + 2 * v ^ 2 * w ^ 2 ≠ 0 := by positivity
      have hd2 : u ^ 3 + 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2]
      calc u * (u ^ 3 + 2) = u ^ 4 + 2 * u * (u * v * w) ^ 2 := by rw [huvw]; ring
        _ = u ^ 3 * (u + 2 * v ^ 2 * w ^ 2) := by ring
    have ht1 := hterm x y z hx hy hz hxyz
    have ht2 := hterm y z x hy hz hx (by rw [← hxyz]; ring)
    have ht3 := hterm z x y hz hx hy (by rw [← hxyz]; ring)
    rw [ht1, ht2, ht3]
    have hd1 : x ^ 3 + 2 ≠ 0 := by positivity
    have hd2 : y ^ 3 + 2 ≠ 0 := by positivity
    have hd3 : z ^ 3 + 2 ≠ 0 := by positivity
    have hdiff_eq : x ^ 3 / (x ^ 3 + 2) + y ^ 3 / (y ^ 3 + 2) + z ^ 3 / (z ^ 3 + 2) - 1 =
        (x ^ 3 * (y ^ 3 + 2) * (z ^ 3 + 2) +
         y ^ 3 * (z ^ 3 + 2) * (x ^ 3 + 2) +
         z ^ 3 * (x ^ 3 + 2) * (y ^ 3 + 2) -
         (x ^ 3 + 2) * (y ^ 3 + 2) * (z ^ 3 + 2)) /
        ((x ^ 3 + 2) * (y ^ 3 + 2) * (z ^ 3 + 2)) := by
      field_simp [hd1, hd2, hd3] <;> ring
    have hnum : x ^ 3 * (y ^ 3 + 2) * (z ^ 3 + 2) +
                y ^ 3 * (z ^ 3 + 2) * (x ^ 3 + 2) +
                z ^ 3 * (x ^ 3 + 2) * (y ^ 3 + 2) -
                (x ^ 3 + 2) * (y ^ 3 + 2) * (z ^ 3 + 2) =
                (x * y + y * z + z * x) *
                  ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2) := by
      calc x ^ 3 * (y ^ 3 + 2) * (z ^ 3 + 2) +
           y ^ 3 * (z ^ 3 + 2) * (x ^ 3 + 2) +
           z ^ 3 * (x ^ 3 + 2) * (y ^ 3 + 2) -
           (x ^ 3 + 2) * (y ^ 3 + 2) * (z ^ 3 + 2)
          = 2 * (x * y * z) ^ 3 + 2 * (x ^ 3 * y ^ 3 + y ^ 3 * z ^ 3 + z ^ 3 * x ^ 3) - 8 := by ring
        _ = 2 * 1 ^ 3 + 2 * (x ^ 3 * y ^ 3 + y ^ 3 * z ^ 3 + z ^ 3 * x ^ 3) - 8 := by rw [hxyz]
        _ = 2 * (x ^ 3 * y ^ 3 + y ^ 3 * z ^ 3 + z ^ 3 * x ^ 3) - 6 * (x * y * z) ^ 2 := by
              rw [hxyz]; ring
        _ = (x * y + y * z + z * x) *
              ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2) := by ring
    have hnonneg : 0 ≤ x ^ 3 / (x ^ 3 + 2) + y ^ 3 / (y ^ 3 + 2) + z ^ 3 / (z ^ 3 + 2) - 1 := by
      rw [hdiff_eq, hnum]
      positivity
    linarith