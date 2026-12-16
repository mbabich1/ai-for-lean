import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open MeasureTheory

theorem problem_285897 {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
  (hf : Measurable f) (hg : Measurable g) :
  Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f (p.1 - p.2) * g p.2) := by
  have h_fst : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1) :=
    continuous_fst
  have h_snd_cont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2) :=
    continuous_snd
  have h_sub_cont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 - p.2) :=
    h_fst.sub h_snd_cont
  have h_sub : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 - p.2) :=
    h_sub_cont.measurable
  have h_f_comp : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f (p.1 - p.2)) :=
    hf.comp h_sub
  have h_snd : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2) :=
    h_snd_cont.measurable
  have h_g_comp : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => g p.2) :=
    hg.comp h_snd
  exact h_f_comp.mul h_g_comp