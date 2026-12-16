import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

def f (x r : ℝ) : ℝ := x * r + 2 * x ^ 2
def dfdx (x r : ℝ) : ℝ := r + 4 * x
def TranscriticalBifurcation (f dfdx : ℝ → ℝ → ℝ) : Prop :=
  ∃ (γ₁ γ₂ : ℝ → ℝ),
    (∀ r : ℝ, f (γ₁ r) r = 0) ∧
    (∀ r : ℝ, f (γ₂ r) r = 0) ∧
    γ₁ 0 = 0 ∧ γ₂ 0 = 0 ∧
    (∀ r : ℝ, r < 0 → dfdx (γ₁ r) r < 0 ∧ dfdx (γ₂ r) r > 0) ∧
    (∀ r : ℝ, r > 0 → dfdx (γ₁ r) r > 0 ∧ dfdx (γ₂ r) r < 0)
theorem problem_7151 : TranscriticalBifurcation f dfdx := by
  unfold TranscriticalBifurcation
  -- Choose the two equilibrium branches γ₁(r) = 0 and γ₂(r) = -r / 2
  use (fun _ => (0 : ℝ)), (fun r => -r / 2)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Verify f(γ₁(r), r) = 0 for all r
    intro r
    unfold f
    calc
      0 * r + 2 * (0 : ℝ) ^ 2 = 0 + 2 * 0 := by ring
      _ = 0 := by ring
  · -- Verify f(γ₂(r), r) = 0 for all r
    intro r
    unfold f
    calc
      (-r / 2) * r + 2 * (-r / 2) ^ 2 = -(r ^ 2 / 2) + r ^ 2 / 2 := by ring
      _ = 0 := by ring
  · -- Verify γ₁(0) = 0
    rfl
  · -- Verify γ₂(0) = 0
    norm_num
  · -- Verify stability exchange for r < 0: dfdx(γ₁(r), r) < 0 and dfdx(γ₂(r), r) > 0
    intro r hr
    constructor
    · unfold dfdx
      have h1 : r + 4 * (0 : ℝ) = r := by ring
      rw [h1]
      exact hr
    · unfold dfdx
      have h2 : r + 4 * (-r / 2) = -r := by ring
      rw [h2]
      exact neg_pos.mpr hr
  · -- Verify stability exchange for r > 0: dfdx(γ₁(r), r) > 0 and dfdx(γ₂(r), r) < 0
    intro r hr
    constructor
    · unfold dfdx
      have h1 : r + 4 * (0 : ℝ) = r := by ring
      rw [h1]
      exact hr
    · unfold dfdx
      have h2 : r + 4 * (-r / 2) = -r := by ring
      rw [h2]
      exact neg_lt_zero.mpr hr