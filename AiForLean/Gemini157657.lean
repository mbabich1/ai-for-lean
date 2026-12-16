import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
-- import Mathlib.FieldTheory.Adjoin
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Algebra

theorem problem_567780 (p q : ℕ) :
  Algebra.adjoin ℚ ({Real.sqrt (p : ℝ), Real.sqrt (q : ℝ)} : Set ℝ) =
    Algebra.adjoin ℚ ({Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ)} : Set ℝ) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    set S := Algebra.adjoin ℚ ({Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ)} : Set ℝ)
    set α : ℝ := Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ)
    have hα : α ∈ S := Algebra.subset_adjoin (Set.mem_singleton α)
    have hmem_both : Real.sqrt (p : ℝ) ∈ S ∧ Real.sqrt (q : ℝ) ∈ S := by
      by_cases hpq : p = q
      · have h2 : ((2 : ℚ)⁻¹) • α ∈ S := Subalgebra.smul_mem S hα (2 : ℚ)⁻¹
        have heq : ((2 : ℚ)⁻¹) • α = Real.sqrt (p : ℝ) := by
          simp only [α, hpq, Rat.smul_def]
          push_cast
          ring
        rw [heq] at h2
        exact ⟨h2, hpq ▸ h2⟩
      · let c₁ : ℚ := (p : ℚ) + 3 * (q : ℚ)
        let c₂ : ℚ := (2 * ((p : ℚ) - (q : ℚ)))⁻¹
        have h1 : α ^ 3 ∈ S := pow_mem hα 3
        have h2 : c₁ • α ∈ S := Subalgebra.smul_mem S hα c₁
        have h3 : α ^ 3 - c₁ • α ∈ S := sub_mem h1 h2
        have h4 : c₂ • (α ^ 3 - c₁ • α) ∈ S := Subalgebra.smul_mem S h3 c₂
        have hsq_p : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
        have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
        have hpq_real : (p : ℝ) - (q : ℝ) ≠ 0 := by
          intro h
          exact hpq (Nat.cast_injective (sub_eq_zero.mp h))
        have h2pq : (2 : ℝ) * ((p : ℝ) - (q : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hpq_real
        have hq_eq : c₂ • (α ^ 3 - c₁ • α) = Real.sqrt (q : ℝ) := by
          simp only [c₁, c₂, α, Rat.smul_def]
          push_cast
          have hpoly : (Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ)) ^ 3 -
              ((p : ℝ) + 3 * (q : ℝ)) * (Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ)) =
              2 * ((p : ℝ) - (q : ℝ)) * Real.sqrt (q : ℝ) := by
            calc (Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ)) ^ 3 -
                  ((p : ℝ) + 3 * (q : ℝ)) * (Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ))
                = Real.sqrt (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) +
                  3 * Real.sqrt (p : ℝ) ^ 2 * Real.sqrt (q : ℝ) +
                  3 * Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ) ^ 2 +
                  Real.sqrt (q : ℝ) ^ 2 * Real.sqrt (q : ℝ) -
                  ((p : ℝ) + 3 * (q : ℝ)) * (Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ)) := by ring
              _ = (p : ℝ) * Real.sqrt (p : ℝ) + 3 * (p : ℝ) * Real.sqrt (q : ℝ) +
                  3 * Real.sqrt (p : ℝ) * (q : ℝ) + (q : ℝ) * Real.sqrt (q : ℝ) -
                  ((p : ℝ) + 3 * (q : ℝ)) * (Real.sqrt (p : ℝ) + Real.sqrt (q : ℝ)) := by
                    rw [hsq_p, hsq_q]
              _ = 2 * ((p : ℝ) - (q : ℝ)) * Real.sqrt (q : ℝ) := by ring
          rw [hpoly]
          field_simp [h2pq] <;> ring
        have hq : Real.sqrt (q : ℝ) ∈ S := hq_eq ▸ h4
        have hp_eq : α - Real.sqrt (q : ℝ) = Real.sqrt (p : ℝ) := by
          dsimp only [α]
          ring
        have hp : Real.sqrt (p : ℝ) ∈ S := hp_eq ▸ sub_mem hα hq
        exact ⟨hp, hq⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hmem_both.1
    · exact hmem_both.2
  · apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rw [hx]
    have hp : Real.sqrt (p : ℝ) ∈ Algebra.adjoin ℚ ({Real.sqrt (p : ℝ), Real.sqrt (q : ℝ)} : Set ℝ) :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    have hq : Real.sqrt (q : ℝ) ∈ Algebra.adjoin ℚ ({Real.sqrt (p : ℝ), Real.sqrt (q : ℝ)} : Set ℝ) :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact add_mem hp hq
