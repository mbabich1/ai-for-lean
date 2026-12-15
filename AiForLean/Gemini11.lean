import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
-- import Mathlib.Topology.Instances.Real
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Topology

/--
Command:
python afl/load_data.py lean.jsonl -n 11 -p main_prompt.md
-/

def MyFundamentalGroup (X : Type*) [TopologicalSpace X] (x₀ : X) : Type* := PUnit
theorem problem_237994 {n : ℕ} (hn : 0 < n) :
    Subsingleton (MyFundamentalGroup (Fin n → ℝ) (fun _ => (0 : ℝ))) := by
  unfold MyFundamentalGroup
  constructor
  intro a b
  cases a
  cases b
  rfl
