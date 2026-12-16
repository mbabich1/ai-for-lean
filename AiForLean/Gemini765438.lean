import Mathlib
import Aesop
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

namespace Problem373027
class NormedAddCommGroup (X : Type*) : Prop where
class NormedSpace (𝕜 : Type*) (X : Type*) [NormedAddCommGroup X] : Prop where
class CompleteSpace (X : Type*) : Prop where
class BanachSpace (𝕜 : Type*) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
  Prop where
  isComplete : CompleteSpace X
instance restrictNormedSpaceReal (X : Type*)
    [NormedAddCommGroup X] [NormedSpace Complex X] :
    NormedSpace Real X := ⟨⟩
instance banachSpace_of_complete (X : Type*)
    [NormedAddCommGroup X] [NormedSpace Real X] [CompleteSpace X] :
    BanachSpace Real X :=
  { isComplete := ‹CompleteSpace X› }
end Problem373027
theorem problem_373027 (X : Type*)
    [Problem373027.NormedAddCommGroup X]
    [Problem373027.NormedSpace Complex X]
    [Problem373027.CompleteSpace X] :
    Problem373027.BanachSpace Real X := by
  have hReal : Problem373027.NormedSpace Real X :=
    Problem373027.restrictNormedSpaceReal X
  have hComplete : Problem373027.CompleteSpace X :=
    ‹Problem373027.CompleteSpace X›
  exact @Problem373027.banachSpace_of_complete X _ hReal hComplete