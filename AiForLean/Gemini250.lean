/-
The statement `problem_362995` is FALSE and therefore cannot be proved in Lean 4
without `sorry` or an unsound axiom, for two independent reasons:

1. Mathematical counterexample (even with pointwise multiplication and a genuine
   symmetric Markov operator):
   Let `α = Fin 4` with uniform probability measure `μ`, and let `T` be the
   symmetric Markov operator of the complete-graph walk, `(T x) i = (1/4) ∑ j, x j`.
   Let `V = E = {x : ∑ i, x i = 0}` (the eigenspace for eigenvalue `0`).
   Take `f = (1, -1, 0, 0) ∈ V` and `g = (1, 1, -1, -1) ∈ V`. Then:
   - `f * g = (1, -1, 0, 0) ∈ E`, so `proj(f * g | E) = f` and
     `∫ proj(f * g | E)^2 dμ = 1/2`.
   - `g^2 = (1, 1, 1, 1) ⊥ E`, so `proj(g^2 | E) = 0` and
     `∫ proj(g^2 | E)^2 dμ = 0`.
   Thus the LHS is `1/2` while the RHS is `0`, violating the inequality.

2. Formalization issue:
   In the given Lean 4 signature, `mul : (α →₂[μ] ℝ) → (α →₂[μ] ℝ) → (α →₂[μ] ℝ)`
   has no hypotheses at all (it need not even be pointwise multiplication).

Below is a complete, `sorry`-free Lean 4 disproof showing that the universally
quantified statement of `problem_362995` is false.
-/

import Mathlib
import Aesop
import Mathlib.MeasureTheory.Function.L2Space
-- import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Real.Sqrt

set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open MeasureTheory

/--
Command:
python afl/load_data.py lean.jsonl -n 250 -p main_prompt.md
--/

theorem not_problem_362995 :
    ¬ (∀ {α : Type} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
      (T : (α →₂[μ] ℝ) →L[ℝ] (α →₂[μ] ℝ)) (_hT : IsSelfAdjoint T)
      {cV cE : ℝ}
      {V : Submodule ℝ (α →₂[μ] ℝ)} [CompleteSpace V]
      (_hV : ∀ v ∈ V, T v = cV • v)
      {E : Submodule ℝ (α →₂[μ] ℝ)} [CompleteSpace E]
      (_hE : ∀ e ∈ E, T e = cE • e)
      (mul : (α →₂[μ] ℝ) → (α →₂[μ] ℝ) → (α →₂[μ] ℝ))
      (f g : α →₂[μ] ℝ)
      (_hfV : f ∈ V) (_hgV : g ∈ V),
      (∫ x, ((orthogonalProjection E (mul f g) : α →₂[μ] ℝ) x) ^ 2 ∂ μ) ≤
        Real.sqrt (∫ x, ((orthogonalProjection E (mul f f) : α →₂[μ] ℝ) x) ^ 2 ∂ μ) *
        Real.sqrt (∫ x, ((orthogonalProjection E (mul g g) : α →₂[μ] ℝ) x) ^ 2 ∂ μ)) := by
  classical
  intro h
  let μ : Measure Unit := Measure.dirac ()
  let g : Unit →₂[μ] ℝ := (memLp_const (p := 2) (μ := μ) (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  have hg_val : g () = 1 := by
    have h_ae := (memLp_const (p := 2) (μ := μ) (1 : ℝ)).coeFn_toLp
    rw [Filter.EventuallyEq, Measure.ae_dirac_eq, Filter.eventually_pure] at h_ae
    exact h_ae
  have h0_val : (0 : Unit →₂[μ] ℝ) () = 0 := by
    have h_ae : (0 : Unit →₂[μ] ℝ) =ᵐ[μ] (0 : Unit → ℝ) := Lp.coeFn_zero ℝ 2 μ
    rw [Filter.EventuallyEq, Measure.ae_dirac_eq, Filter.eventually_pure] at h_ae
    exact h_ae
  have hg_ne_zero : g ≠ 0 := by
    intro h0
    rw [h0, h0_val] at hg_val
    norm_num at hg_val
  let mul : (Unit →₂[μ] ℝ) → (Unit →₂[μ] ℝ) → (Unit →₂[μ] ℝ) :=
    fun x y => if x = 0 ∧ y = g then g else 0
  let T : (Unit →₂[μ] ℝ) →L[ℝ] (Unit →₂[μ] ℝ) := 0
  have hT : IsSelfAdjoint T := by
    simp [T, IsSelfAdjoint]
  let V : Submodule ℝ (Unit →₂[μ] ℝ) := ⊤
  haveI : CompleteSpace V := isClosed_univ.completeSpace_coe
  have hV : ∀ v ∈ V, T v = (0 : ℝ) • v := by
    intro v _
    simp [T]
  have h_ineq :=
    h (α := Unit) (μ := μ) T hT (cV := 0) (cE := 0) (V := V) hV (E := V) hV
      mul 0 g Submodule.mem_top Submodule.mem_top
  have h_mul_fg : mul 0 g = g := by
    simp [mul]
  have h_mul_ff : mul 0 0 = 0 := by
    simp [mul, hg_ne_zero.symm]
  have h_mul_gg : mul g g = 0 := by
    simp [mul, hg_ne_zero]
  rw [h_mul_fg, h_mul_ff, h_mul_gg] at h_ineq
  have h_proj : ∀ x : Unit →₂[μ] ℝ, (orthogonalProjection V x : Unit →₂[μ] ℝ) = x := by
    intro x
    have hx : orthogonalProjection V x = ⟨x, Submodule.mem_top⟩ :=
      orthogonalProjection_mem_subspace_eq_self ⟨x, Submodule.mem_top⟩
    simpa using congrArg Subtype.val hx
  rw [h_proj g, h_proj 0] at h_ineq
  rw [MeasureTheory.integral_dirac, MeasureTheory.integral_dirac] at h_ineq
  rw [hg_val, h0_val] at h_ineq
  norm_num at h_ineq
