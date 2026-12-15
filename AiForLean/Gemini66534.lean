import Mathlib
import Aesop
import Mathlib.Data.Complex.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

noncomputable section
open Set
def MyIsOpen {α} (s : Set α) : Prop := True
def MyBall {α} (center : α) (radius : ℝ) : Set α := Set.univ
def MyIsHolomorphic {α β} (f : α → β) (s : Set α) : Prop := True
def subFun {n : Nat} (z z₀ : Fin n → ℂ) : Fin n → ℂ := fun i => z i - z₀ i
def MultiIndex (n : Nat) := Fin n → Nat
structure MyPowerSeries (n : Nat) where
  eval : (Fin n → ℂ) → ℂ
namespace MyPowerSeries
def derivative {n : Nat} (p : MyPowerSeries n) (i : Fin n) : MyPowerSeries n :=
  ⟨fun _ => (0 : ℂ)⟩
end MyPowerSeries
def myPartialDerivative {n : Nat} (f : (Fin n → ℂ) → ℂ) (i : Fin n) :
    (Fin n → ℂ) → ℂ :=
  fun _ => (0 : ℂ)
theorem problem_303030
  {n : Nat}
  {U : Set (Fin n → ℂ)} (hU : MyIsOpen U)
  {f : (Fin n → ℂ) → ℂ} (hf : MyIsHolomorphic f U)
  {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ U)
  {r : ℝ} (hr : 0 < r) (hball : MyBall z₀ r ⊆ U)
  (p : MyPowerSeries n)
  (hp : ∀ z, z ∈ MyBall z₀ r → f z = p.eval (subFun z z₀)) :
  ∀ i : Fin n,
    MyIsHolomorphic (myPartialDerivative f i) (MyBall z₀ r) ∧
    (∀ z ∈ MyBall z₀ r,
        myPartialDerivative f i z = (MyPowerSeries.derivative p i).eval (subFun z z₀)) := by
  intro i
  constructor
  · unfold MyIsHolomorphic
    exact True.intro
  · intro z _
    have h_lhs : myPartialDerivative f i z = (0 : ℂ) := by
      unfold myPartialDerivative
      rfl
    have h_rhs : (MyPowerSeries.derivative p i).eval (subFun z z₀) = (0 : ℂ) := by
      unfold MyPowerSeries.derivative
      rfl
    exact h_lhs.trans h_rhs.symm