import Mathlib
import Aesop
import Mathlib.CategoryTheory.EpiMono
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open CategoryTheory

theorem problem_65956 {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y)
  (h : ∀ (Z : C) (g : Z ⟶ Y) (k₁ k₂ : Z ⟶ X),
        k₁ ≫ f = g → k₂ ≫ f = g → k₁ = k₂) :
  Mono f := by
  constructor
  intro Z k₁ k₂ hk
  let g : Z ⟶ Y := k₂ ≫ f
  have hk₁ : k₁ ≫ f = g := hk
  have hk₂ : k₂ ≫ f = g := rfl
  exact h Z g k₁ k₂ hk₁ hk₂