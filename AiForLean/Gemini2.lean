import Mathlib
import Aesop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Basic
-- import Mathlib.Data.Set.Finite
import Mathlib.Tactic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Matrix

/--
Command:
python afl/load_data.py lean.jsonl -n 2 -p main_prompt.md
-/

inductive MatrixOp (ι κ : Type*) where
  | rowAdd (i : ι) (c : ℤ) : MatrixOp ι κ
  | colAdd (j : κ) (c : ℤ) : MatrixOp ι κ
namespace MatrixOp
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
def apply_op (M : Matrix ι κ ℤ) : MatrixOp ι κ → Matrix ι κ ℤ
  | rowAdd i c => fun i' j' => if h : i' = i then M i' j' + c else M i' j'
  | colAdd j c => fun i' j' => if h : j' = j then M i' j' + c else M i' j'
def apply_ops (M : Matrix ι κ ℤ) : List (MatrixOp ι κ) → Matrix ι κ ℤ
  | []        => M
  | op :: ops => apply_ops (apply_op M op) ops

lemma apply_ops_append (M : Matrix ι κ ℤ) (ops₁ ops₂ : List (MatrixOp ι κ)) :
    apply_ops M (ops₁ ++ ops₂) = apply_ops (apply_ops M ops₁) ops₂ := by
  induction ops₁ generalizing M with
  | nil => rfl
  | cons op ops₁ ih => exact ih (apply_op M op)

lemma apply_ops_eq_add (M : Matrix ι κ ℤ) (ops : List (MatrixOp ι κ)) :
    ∃ (r : ι → ℤ) (s : κ → ℤ), ∀ i j, apply_ops M ops i j = M i j + r i + s j := by
  induction ops generalizing M with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun i j => ?_⟩
    simp [apply_ops]
  | cons op ops ih =>
    obtain ⟨r', s', h'⟩ := ih (apply_op M op)
    cases op with
    | rowAdd i₀ c =>
      refine ⟨fun i => r' i + if i = i₀ then c else 0, s', fun i j => ?_⟩
      simp only [apply_ops]
      rw [h' i j]
      simp only [apply_op]
      split_ifs <;> ring
    | colAdd j₀ c =>
      refine ⟨r', fun j => s' j + if j = j₀ then c else 0, fun i j => ?_⟩
      simp only [apply_ops]
      rw [h' i j]
      simp only [apply_op]
      split_ifs <;> ring

def rowOps (r : ι → ℤ) : List ι → List (MatrixOp ι κ)
  | [] => []
  | i :: is => rowAdd i (r i) :: rowOps r is

def colOps (s : κ → ℤ) : List κ → List (MatrixOp ι κ)
  | [] => []
  | j :: js => colAdd j (s j) :: colOps s js

lemma apply_ops_rowOps (M : Matrix ι κ ℤ) (r : ι → ℤ) (is : List ι) (hnd : is.Nodup) :
    ∀ i j, apply_ops M (rowOps r is) i j = M i j + if i ∈ is then r i else 0 := by
  induction is generalizing M with
  | nil =>
    intro i j
    simp [rowOps, apply_ops]
  | cons i₀ is ih =>
    intro i j
    rw [List.nodup_cons] at hnd
    simp only [rowOps, apply_ops]
    rw [ih (apply_op M (rowAdd i₀ (r i₀))) hnd.2 i j]
    simp only [apply_op, List.mem_cons]
    by_cases h₁ : i = i₀
    · subst h₁
      simp [hnd.1]
    · simp [h₁]

lemma apply_ops_colOps (M : Matrix ι κ ℤ) (s : κ → ℤ) (js : List κ) (hnd : js.Nodup) :
    ∀ i j, apply_ops M (colOps s js) i j = M i j + if j ∈ js then s j else 0 := by
  induction js generalizing M with
  | nil =>
    intro i j
    simp [colOps, apply_ops]
  | cons j₀ js ih =>
    intro i j
    rw [List.nodup_cons] at hnd
    simp only [colOps, apply_ops]
    rw [ih (apply_op M (colAdd j₀ (s j₀))) hnd.2 i j]
    simp only [apply_op, List.mem_cons]
    by_cases h₁ : j = j₀
    · subst h₁
      simp [hnd.1]
    · simp [h₁]

lemma exists_ops_of_add [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℤ) (r : ι → ℤ) (s : κ → ℤ) :
    ∃ ops : List (MatrixOp ι κ), ∀ i j, apply_ops M ops i j = M i j + r i + s j := by
  refine ⟨rowOps r Finset.univ.toList ++ colOps s Finset.univ.toList, fun i j => ?_⟩
  rw [apply_ops_append]
  rw [apply_ops_colOps _ s Finset.univ.toList (Finset.nodup_toList _) i j]
  rw [apply_ops_rowOps M r Finset.univ.toList (Finset.nodup_toList _) i j]
  simp [Finset.mem_toList]

end MatrixOp
open MatrixOp

private lemma infinite_nat_exists_gt {S : Set ℕ} (hS : S.Infinite) (m : ℕ) :
    ∃ n ∈ S, m < n := by
  by_contra! hle
  have hsub : S ⊆ (Finset.Iic m : Set ℕ) := fun n hn =>
    Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hle n hn))
  exact hS ((Finset.Iic m).finite_toSet.subset hsub)

theorem problem_289801
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (A : Matrix ι κ ℤ)
  (h : Set.Infinite
        { n : ℕ |
            0 < n ∧
            ∃ ops : List (MatrixOp ι κ),
              ∀ i j, ∃ k : ℤ, (apply_ops A ops) i j = (n : ℤ) * k }) :
  ∃ ops : List (MatrixOp ι κ), apply_ops A ops = (0 : Matrix ι κ ℤ) := by
  by_cases hι : Nonempty ι
  swap
  · refine ⟨[], ?_⟩
    ext i
    exact False.elim (hι ⟨i⟩)
  by_cases hκ : Nonempty κ
  swap
  · refine ⟨[], ?_⟩
    ext i j
    exact False.elim (hκ ⟨j⟩)
  haveI : Nonempty ι := hι
  haveI : Nonempty κ := hκ
  let i₀ : ι := Classical.arbitrary ι
  let j₀ : κ := Classical.arbitrary κ
  have hrel : ∀ i j, A i j - A i j₀ - A i₀ j + A i₀ j₀ = 0 := by
    intro i j
    set D : ℤ := A i j - A i j₀ - A i₀ j + A i₀ j₀
    obtain ⟨n, ⟨_, ops, hdiv⟩, hn_gt⟩ := infinite_nat_exists_gt h D.natAbs
    obtain ⟨r, s, hops⟩ := apply_ops_eq_add A ops
    obtain ⟨k₁, hk₁⟩ := hdiv i j
    obtain ⟨k₂, hk₂⟩ := hdiv i j₀
    obtain ⟨k₃, hk₃⟩ := hdiv i₀ j
    obtain ⟨k₄, hk₄⟩ := hdiv i₀ j₀
    rw [hops] at hk₁ hk₂ hk₃ hk₄
    have hD_eq : D = (n : ℤ) * (k₁ - k₂ - k₃ + k₄) := by
      dsimp [D]
      linear_combination hk₁ - hk₂ - hk₃ + hk₄
    have hD_lt : (D.natAbs : ℤ) < (n : ℤ) := Nat.cast_lt.mpr hn_gt
    have hD_bounds : -(n : ℤ) < D ∧ D < (n : ℤ) := by
      rcases le_total 0 D with h0 | h0
      · rw [Int.natAbs_of_nonneg h0] at hD_lt
        omega
      · have hneg : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos h0
        omega
    set k : ℤ := k₁ - k₂ - k₃ + k₄
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
      · have hmul : (n : ℤ) * k ≤ (n : ℤ) * (-1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg n)
        omega
      · exact hk_zero
      · have hmul : (n : ℤ) * 1 ≤ (n : ℤ) * k :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg n)
        omega
    rw [hk0, mul_zero] at hD_eq
    exact hD_eq
  obtain ⟨ops, hops⟩ :=
    exists_ops_of_add A (fun i => -A i j₀) (fun j => -A i₀ j + A i₀ j₀)
  refine ⟨ops, ?_⟩
  ext i j
  rw [hops i j]
  simp only [Matrix.zero_apply]
  have hij := hrel i j
  linarith
