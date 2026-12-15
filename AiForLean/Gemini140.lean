import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Real

/--
Command:
python afl/load_data.py lean.jsonl -n 140 -p main_prompt.md
--/

theorem problem_70066 (s : ℝ) (hs : 0 < s ∧ s < (4 / 27)) :
  ∃ a b : ℝ,
    (0 < a ∧ a < 1) ∧
    (0 < b ∧ b < 1) ∧
    a < b ∧
    a * (1 - a) ^ 2 = s ∧
    b * (1 - b) ^ 2 = s ∧
    (∀ x : ℝ, 0 < x → x < 1 → x * (1 - x) ^ 2 = s → (x = a ∨ x = b)) ∧
    ((1 - a) ^ 2 + 2 * a ^ 2 < (1 - b) ^ 2 + 2 * b ^ 2) := by
  let f : ℝ → ℝ := fun x => x * (1 - x) ^ 2
  have hf_cont : Continuous f :=
    continuous_id.mul ((continuous_const.sub continuous_id).pow 2)
  have h_iv1 : s ∈ f '' Set.Icc (0 : ℝ) (1 / 3) := by
    apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) hf_cont.continuousOn
    refine ⟨?_, ?_⟩
    · dsimp [f]; norm_num; linarith [hs.1]
    · dsimp [f]; norm_num; linarith [hs.2]
  have h_iv2 : s ∈ f '' Set.Icc ((1 : ℝ) / 3) 1 := by
    apply intermediate_value_Icc' (by norm_num : (1 : ℝ) / 3 ≤ 1) hf_cont.continuousOn
    refine ⟨?_, ?_⟩
    · dsimp [f]; norm_num; linarith [hs.1]
    · dsimp [f]; norm_num; linarith [hs.2]
  rcases h_iv1 with ⟨a, ⟨ha0, ha1⟩, hfa⟩
  rcases h_iv2 with ⟨b, ⟨hb0, hb1⟩, hfb⟩
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha0 with rfl | h
    · dsimp [f] at hfa; norm_num at hfa; linarith [hs.1]
    · exact h
  have ha_lt : a < 1 / 3 := by
    rcases eq_or_lt_of_le ha1 with rfl | h
    · dsimp [f] at hfa; norm_num at hfa; linarith [hs.2]
    · exact h
  have hb_gt : 1 / 3 < b := by
    rcases eq_or_lt_of_le hb0 with rfl | h
    · dsimp [f] at hfb; norm_num at hfb; linarith [hs.2]
    · exact h
  have hb_lt : b < 1 := by
    rcases eq_or_lt_of_le hb1 with rfl | h
    · dsimp [f] at hfb; norm_num at hfb; linarith [hs.1]
    · exact h
  have h_inc : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 / 3 → f x < f y := by
    intro x y hx hxy hy
    set u := x - 1 / 3
    set v := y - 1 / 3
    have h_id : f y - f x = (v - u) * (v ^ 2 + u * v + u ^ 2 - v - u) := by
      dsimp [f, u, v]; ring
    have h_uv : 0 ≤ u * v := by
      have : u * v = (-u) * (-v) := by ring
      rw [this]
      exact mul_nonneg (by linarith) (by linarith)
    have h_q : 0 < v ^ 2 + u * v + u ^ 2 - v - u := by
      have h1 : 0 ≤ u ^ 2 := sq_nonneg u
      have h2 : 0 ≤ v ^ 2 := sq_nonneg v
      linarith
    have h_pos : 0 < f y - f x := by
      rw [h_id]
      exact mul_pos (by linarith) h_q
    linarith
  have h_dec : ∀ x y : ℝ, 1 / 3 ≤ x → x < y → y ≤ 1 → f y < f x := by
    intro x y hx hxy hy
    set u := x - 1 / 3
    set v := y - 1 / 3
    have h_id : f x - f y = (v - u) * (u * (2 / 3 - u) + v * (2 / 3 - v) +
        (1 / 2) * u * (2 / 3 - v) + (1 / 2) * v * (2 / 3 - u)) := by
      dsimp [f, u, v]; ring
    have h1 : 0 ≤ u * (2 / 3 - u) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ v * (2 / 3 - v) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (1 / 2) * u * (2 / 3 - v) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have h4 : 0 < (1 / 2) * v * (2 / 3 - u) :=
      mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    have h_pos : 0 < f x - f y := by
      rw [h_id]
      exact mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨a, b, ⟨ha_pos, by linarith⟩, ⟨by linarith, hb_lt⟩, by linarith, hfa, hfb, ?_, ?_⟩
  · intro x hx0 hx1 hfx
    rcases lt_trichotomy x (1 / 3) with hx_lt | rfl | hx_gt
    · rcases lt_trichotomy x a with hxa | rfl | hax
      · have := h_inc x a (by linarith) hxa (by linarith)
        dsimp [f] at this hfa; linarith
      · exact Or.inl rfl
      · have := h_inc a x (by linarith) hax (by linarith)
        dsimp [f] at this hfa; linarith
    · norm_num at hfx; linarith [hs.2]
    · rcases lt_trichotomy x b with hxb | rfl | hbx
      · have := h_dec x b (by linarith) hxb (by linarith)
        dsimp [f] at this hfb; linarith
      · exact Or.inr rfl
      · have := h_dec b x (by linarith) hbx (by linarith)
        dsimp [f] at this hfb; linarith
  · have h_sym : f (2 / 3 - a) - f a = 2 * (1 / 3 - a) ^ 3 := by
      dsimp [f]; ring
    have h_t : 0 < 1 / 3 - a := by linarith
    have h_cube : 0 < 2 * (1 / 3 - a) ^ 3 := mul_pos (by norm_num) (pow_pos h_t 3)
    have h_f_lt : f b < f (2 / 3 - a) := by linarith
    have h_sum : 2 / 3 < a + b := by
      by_contra h_le
      push_neg at h_le
      rcases eq_or_lt_of_le (show b ≤ 2 / 3 - a by linarith) with h_eq | h_lt
      · rw [h_eq] at h_f_lt; linarith
      · have := h_dec b (2 / 3 - a) (by linarith) h_lt (by linarith)
        linarith
    have h_ineq_id : ((1 - b) ^ 2 + 2 * b ^ 2) - ((1 - a) ^ 2 + 2 * a ^ 2) =
        (b - a) * (3 * (a + b) - 2) := by
      ring
    have h_pos : 0 < (b - a) * (3 * (a + b) - 2) :=
      mul_pos (by linarith) (by linarith)
    linarith
