import Mathlib
import Aesop
import Mathlib.Topology.Basic
import Mathlib.Data.Set.Lattice
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set

theorem problem_11599 {ι : Type*} {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
  (K : ∀ i, Set (X i))
  (hK : ∀ i, IsClosed (K i)) :
  IsClosed (Set.univ.pi K) := by
  -- Express the complement of the product as the union of preimages of complements
  have h_compl : (Set.univ.pi K)ᶜ = ⋃ i : ι, (fun f : ∀ j, X j => f i) ⁻¹' (K i)ᶜ := by
    ext f
    constructor
    · intro hf
      rw [Set.mem_iUnion]
      by_contra h
      apply hf
      intro i _
      by_contra hni
      exact h ⟨i, hni⟩
    · intro hf hmem
      rw [Set.mem_iUnion] at hf
      rcases hf with ⟨i, hi⟩
      exact hi (hmem i (Set.mem_univ i))
  -- Each coordinate projection is continuous in the product topology
  have h_cont : ∀ i : ι, Continuous (fun f : ∀ j, X j => f i) :=
    fun i => continuous_apply i
  -- Since each K i is closed, its complement is open
  have h_open_compl : ∀ i : ι, IsOpen (K i)ᶜ :=
    fun i => (hK i).isOpen_compl
  -- The preimage of each open complement under the continuous projection is open
  have h_open_pre : ∀ i : ι, IsOpen ((fun f : ∀ j, X j => f i) ⁻¹' (K i)ᶜ) :=
    fun i => (h_open_compl i).preimage (h_cont i)
  -- The complement is an arbitrary union of open sets, hence open, so the product is closed
  rw [← isOpen_compl_iff, h_compl]
  exact isOpen_iUnion h_open_pre