import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finset.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set

/--
Command:
python afl/load_data.py lean.jsonl -n 160 -p main_prompt.md
--/

def parabola (a b c : ℝ) : Set (ℝ × ℝ) :=
  { p | p.2 = a * p.1 ^ 2 + b * p.1 + c }
theorem problem_58413 :
  ¬ ∃ (S : Finset (ℝ × ℝ × ℝ)),
      (⋃ s ∈ (S : Set (ℝ × ℝ × ℝ)),
          parabola s.1 s.2.1 s.2.2) = (Set.univ : Set (ℝ × ℝ)) := by
  rintro ⟨S, hS⟩
  let y : ℝ := S.sum (fun t => |t.2.2|) + 1
  have hmem : ((0 : ℝ), y) ∈ ⋃ s ∈ (S : Set (ℝ × ℝ × ℝ)), parabola s.1 s.2.1 s.2.2 := by
    rw [hS]
    exact Set.mem_univ (0, y)
  simp only [Set.mem_iUnion, Finset.mem_coe] at hmem
  rcases hmem with ⟨s, hs, hp⟩
  have hy : y = s.2.2 := by
    change y = s.1 * (0 : ℝ) ^ 2 + s.2.1 * 0 + s.2.2 at hp
    calc
      y = s.1 * (0 : ℝ) ^ 2 + s.2.1 * 0 + s.2.2 := hp
      _ = s.2.2 := by ring
  have hle1 : s.2.2 ≤ |s.2.2| := le_abs_self s.2.2
  have hle2 : |s.2.2| ≤ S.sum (fun t => |t.2.2|) :=
    Finset.single_le_sum (fun t _ => abs_nonneg t.2.2) hs
  have hlt : S.sum (fun t => |t.2.2|) < y := by
    dsimp [y]
    linarith
  linarith
