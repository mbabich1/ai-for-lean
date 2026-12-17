import Mathlib
import Aesop
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open SimpleGraph

/-
Note: The original theorem statement is unprovable as written because `paths : ℕ`
is an unconstrained parameter not linked to `G` (e.g., `V = Empty`, `G = ⊥`,
and `paths = 1` satisfies `h : 1 > 0` while the conclusion is `False`).

Below is the corrected statement with the missing hypothesis `hpaths` stating
that `paths` equals the number of paths of length 2 in `G` (each represented by
its center vertex `p.1` and its 2-element set of endpoints `p.2`), together with
a complete proof via the Pigeonhole Principle.
-/

theorem problem_532158 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (paths : ℕ)
    (hpaths : paths = Nat.card {p : V × Finset V // p.2.card = 2 ∧ ∀ x ∈ p.2, G.Adj p.1 x})
    (h : paths > (Fintype.card V) * ((Fintype.card V) - 1) / 2) :
    ∃ a b c d : V,
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧
      a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  classical
  let P := {p : V × Finset V // p.2.card = 2 ∧ ∀ x ∈ p.2, G.Adj p.1 x}
  let Q := ↥((Finset.univ : Finset V).powersetCard 2)
  let f : P → Q := fun p =>
    ⟨p.1.2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.2.1⟩⟩
  have hcardQ : Fintype.card Q = (Fintype.card V) * ((Fintype.card V) - 1) / 2 := by
    dsimp only [Q]
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Nat.choose_two_right]
  have hcardP : Fintype.card P = paths := by
    rw [hpaths]
    exact (Nat.card_eq_fintype_card (α := P)).symm
  have hlt : Fintype.card Q < Fintype.card P := by
    rw [hcardQ, hcardP]
    exact h
  obtain ⟨p₁, p₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hs : p₁.1.2 = p₂.1.2 := congrArg Subtype.val heq
  have hbd : p₁.1.1 ≠ p₂.1.1 := by
    intro h1
    apply hne
    apply Subtype.ext
    exact Prod.ext h1 hs
  obtain ⟨a, c, hac, hs_eq⟩ := Finset.card_eq_two.mp p₁.2.1
  have ha1 : a ∈ p₁.1.2 := by
    rw [hs_eq]
    simp
  have hc1 : c ∈ p₁.1.2 := by
    rw [hs_eq]
    simp
  have ha2 : a ∈ p₂.1.2 := by
    rw [← hs]
    exact ha1
  have hc2 : c ∈ p₂.1.2 := by
    rw [← hs]
    exact hc1
  have hba : G.Adj p₁.1.1 a := p₁.2.2 a ha1
  have hbc : G.Adj p₁.1.1 c := p₁.2.2 c hc1
  have hda : G.Adj p₂.1.1 a := p₂.2.2 a ha2
  have hdc : G.Adj p₂.1.1 c := p₂.2.2 c hc2
  refine ⟨a, p₁.1.1, c, p₂.1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact G.ne_of_adj hba.symm
  · exact G.ne_of_adj hbc
  · exact G.ne_of_adj hdc.symm
  · exact G.ne_of_adj hda
  · exact hac
  · exact hbd
  · exact hba.symm
  · exact hbc
  · exact hdc.symm
  · exact hda