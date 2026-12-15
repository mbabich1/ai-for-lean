import Mathlib
import Aesop
import Mathlib.Analysis.Complex.Arg
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Complex

/--
Command:
python afl/load_data.py lean.jsonl -n 120 -p main_prompt.md
--/

theorem problem_277771 : Complex.arg (-2 : ℂ) = Real.pi := by
  have hcos : Complex.cos (Real.pi : ℂ) = -1 := by
    rw [← Complex.ofReal_cos, Real.cos_pi]
    norm_num
  have hsin : Complex.sin (Real.pi : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, Real.sin_pi]
    norm_num
  have hpolar :
      (-2 : ℂ) = ((2 : ℝ) : ℂ) * (Complex.cos (Real.pi : ℂ) + Complex.sin (Real.pi : ℂ) * Complex.I) := by
    rw [hcos, hsin]
    push_cast
    ring
  rw [hpolar]
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  rw [Complex.arg_real_mul _ h2_pos]
  have hpi_mem : Real.pi ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor
    · linarith [Real.pi_pos]
    · exact le_refl Real.pi
  exact Complex.arg_cos_add_sin_mul_I hpi_mem
