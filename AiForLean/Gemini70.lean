import Mathlib
import Aesop
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/--
Command:
python afl/load_data.py lean.jsonl -n 70 -p main_prompt.md
-/

abbrev WhiteBall (n : ℕ) := Fin n
abbrev BlackBall (n : ℕ) := Fin n
abbrev WhiteSeq (n k : ℕ) := Fin k → WhiteBall n
abbrev BlackSeq (n k : ℕ) := Fin k → BlackBall n
abbrev PositionSelection (k : ℕ) := Fin (Nat.choose (2 * k) k)
theorem problem_515130 (n k : ℕ) :
    Fintype.card (PositionSelection k × WhiteSeq n k × BlackSeq n k) =
      Nat.choose (2 * k) k * n ^ k * n ^ k := by
  have h_pos : Fintype.card (PositionSelection k) = Nat.choose (2 * k) k := by
    exact Fintype.card_fin (Nat.choose (2 * k) k)
  have h_white_ball : Fintype.card (WhiteBall n) = n := by
    exact Fintype.card_fin n
  have h_black_ball : Fintype.card (BlackBall n) = n := by
    exact Fintype.card_fin n
  have h_white_seq : Fintype.card (WhiteSeq n k) = n ^ k := by
    calc
      Fintype.card (WhiteSeq n k)
          = Fintype.card (Fin k → WhiteBall n) := rfl
      _ = Fintype.card (WhiteBall n) ^ Fintype.card (Fin k) := by rw [Fintype.card_fun]
      _ = n ^ k := by rw [h_white_ball, Fintype.card_fin]
  have h_black_seq : Fintype.card (BlackSeq n k) = n ^ k := by
    calc
      Fintype.card (BlackSeq n k)
          = Fintype.card (Fin k → BlackBall n) := rfl
      _ = Fintype.card (BlackBall n) ^ Fintype.card (Fin k) := by rw [Fintype.card_fun]
      _ = n ^ k := by rw [h_black_ball, Fintype.card_fin]
  have h_seqs : Fintype.card (WhiteSeq n k × BlackSeq n k) = n ^ k * n ^ k := by
    calc
      Fintype.card (WhiteSeq n k × BlackSeq n k)
          = Fintype.card (WhiteSeq n k) * Fintype.card (BlackSeq n k) := by
            rw [Fintype.card_prod]
      _ = n ^ k * n ^ k := by rw [h_white_seq, h_black_seq]
  calc
    Fintype.card (PositionSelection k × WhiteSeq n k × BlackSeq n k)
        = Fintype.card (PositionSelection k) * Fintype.card (WhiteSeq n k × BlackSeq n k) := by
          rw [Fintype.card_prod]
    _ = Nat.choose (2 * k) k * (n ^ k * n ^ k) := by rw [h_pos, h_seqs]
    _ = Nat.choose (2 * k) k * n ^ k * n ^ k := (Nat.mul_assoc _ _ _).symm
