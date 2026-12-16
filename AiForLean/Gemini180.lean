import Mathlib
import Aesop
-- import Mathlib.Topology.Instances.Real
import Mathlib.Order.Filter.Basic
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Filter

/--
Command:
python afl/load_data.py lean.jsonl -n 180 -p main_prompt.md
--/

theorem problem_157081 {α : Type*} [TopologicalSpace α] {a : α}
  {f g : α → ℝ} {k : ℝ}
  (hf : Tendsto f (𝓝 a) (𝓝 k))
  (hg : Tendsto g (𝓝 a) (𝓝 0))
  (hk : k ≠ 0)
  (hg_ne : ∀ᶠ x in 𝓝 a, g x ≠ 0) :
  Tendsto (fun x => |f x / g x|) (𝓝 a) atTop := by
  rw [tendsto_atTop]
  intro b
  set M : ℝ := max b 1
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ M := le_max_right b 1
    linarith
  have hbM : b ≤ M := le_max_left b 1
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hf_ev : ∀ᶠ x in 𝓝 a, dist (f x) k < |k| / 2 :=
    (Metric.tendsto_nhds.mp hf) (|k| / 2) (half_pos hk_pos)
  have heps2 : 0 < |k| / (2 * M) := by positivity
  have hg_ev : ∀ᶠ x in 𝓝 a, dist (g x) 0 < |k| / (2 * M) :=
    (Metric.tendsto_nhds.mp hg) (|k| / (2 * M)) heps2
  filter_upwards [hf_ev, hg_ev, hg_ne] with x hfx hgx hgx_ne
  rw [Real.dist_eq] at hfx
  rw [Real.dist_eq, sub_zero] at hgx
  have hf_lower : |k| / 2 ≤ |f x| := by
    rcases abs_lt.mp hfx with ⟨hfx1, hfx2⟩
    rcases le_total 0 k with hk0 | hk0
    · rw [abs_of_nonneg hk0] at hfx1 ⊢
      have := le_abs_self (f x)
      linarith
    · rw [abs_of_neg (lt_of_le_of_ne hk0 hk)] at hfx2 ⊢
      have := neg_le_abs (f x)
      linarith
  have hgx_pos : 0 < |g x| := abs_pos.mpr hgx_ne
  have h2M_pos : 0 < 2 * M := by linarith
  have hg_mul : |g x| * (2 * M) < |k| := (lt_div_iff₀ h2M_pos).mp hgx
  have hg_mul' : 2 * (M * |g x|) < |k| := by
    calc
      2 * (M * |g x|) = |g x| * (2 * M) := by ring
      _ < |k| := hg_mul
  have hM_mul : M * |g x| ≤ |f x| := by linarith
  have h_quot : M ≤ |f x| / |g x| := (le_div_iff₀ hgx_pos).mpr hM_mul
  rw [abs_div]
  exact le_trans hbM h_quot
