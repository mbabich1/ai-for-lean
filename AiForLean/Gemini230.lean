import Mathlib
import Aesop
import Mathlib.Data.Set.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set

/--
Command:
python afl/load_data.py lean.jsonl -n 230 -p main_prompt.md
--/

theorem problem_358157 :
    ∃ (A B : Type) (f : A → B) (N : Set A), f ⁻¹' (f '' N) ≠ N := by
  refine ⟨Bool, Unit, fun _ => (), {true}, ?_⟩
  intro h
  have h1 : true ∈ ({true} : Set Bool) := mem_singleton true
  have h2 : () ∈ (fun _ : Bool => ()) '' ({true} : Set Bool) := ⟨true, h1, rfl⟩
  have h3 : false ∈ (fun _ : Bool => ()) ⁻¹' ((fun _ : Bool => ()) '' ({true} : Set Bool)) := h2
  rw [h] at h3
  rw [mem_singleton_iff] at h3
  cases h3
