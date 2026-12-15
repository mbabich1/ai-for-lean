import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix

section RankMulNonsingular

variable {K : Type*} [Field K] {m n : ℕ}

/-- Matrix-vector multiplication is associative with respect to matrix multiplication:
`(M * N) *ᵥ v = M *ᵥ (N *ᵥ v)`. -/
private lemma mulVec_mul_assoc (M : Matrix (Fin m) (Fin n) K) (N : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) : (M * N).mulVec v = M.mulVec (N.mulVec v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Multiplying a vector on the left by the identity matrix leaves it unchanged. -/
private lemma one_mulVec (v : Fin n → K) :
    (1 : Matrix (Fin n) (Fin n) K).mulVec v = v := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Right-multiplication by a nonsingular `n × n` matrix `A` preserves the column space
(range of `mulVecLin`) of `Bᵀ`.
Note: `B` is indexed as an `n × m` matrix so that `Bᵀ` is `m × n` and the product `Bᵀ * A`
is well-typed for an `n × n` matrix `A`. -/
private lemma range_transpose_mul_eq (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hA : A.det ≠ 0) :
    LinearMap.range (Bᵀ * A).mulVecLin = LinearMap.range Bᵀ.mulVecLin := by
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨A.mulVec x, ?_⟩
    exact (mulVec_mul_assoc Bᵀ A x).symm
  · rintro ⟨z, rfl⟩
    refine ⟨A⁻¹.mulVec z, ?_⟩
    calc
      (Bᵀ * A).mulVec (A⁻¹.mulVec z)
          = Bᵀ.mulVec (A.mulVec (A⁻¹.mulVec z)) := mulVec_mul_assoc Bᵀ A (A⁻¹.mulVec z)
      _   = Bᵀ.mulVec ((A * A⁻¹).mulVec z) := by rw [← mulVec_mul_assoc A A⁻¹ z]
      _   = Bᵀ.mulVec ((1 : Matrix (Fin n) (Fin n) K).mulVec z) := by
              rw [Matrix.mul_nonsing_inv A hA_unit]
      _   = Bᵀ.mulVec z := by rw [one_mulVec z]

/-- If `A` is a nonsingular `n × n` matrix, then `rank (Bᵀ * A) = rank (Bᵀ)`. -/
theorem rank_transpose_mul_eq_rank_transpose (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (hA : A.det ≠ 0) :
    (Bᵀ * A).rank = Bᵀ.rank := by
  unfold Matrix.rank
  rw [range_transpose_mul_eq A B hA]

end RankMulNonsingular