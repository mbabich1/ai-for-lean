import Mathlib
import Aesop
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set

universe u
variable {V : Type u} [AddCommGroup V]
def BilinForm (V : Type u) := V → V → ℝ
def IsSymmetric {V : Type u} (phi : BilinForm V) : Prop :=
  ∀ x y, phi x y = phi y x
def IsSemipositive {V : Type u} (phi : BilinForm V) : Prop :=
  ∀ x, (0 : ℝ) ≤ phi x x
def IsIndefinite {V : Type u} (phi : BilinForm V) : Prop :=
  ∃ x, phi x x > 0 ∧ ∃ y, phi y y < 0
def orthogonalSet (phi : BilinForm V) (W : Set V) : Set V :=
  { x | ∀ w ∈ W, phi x w = 0 }

/-
  NOTE ON THE ORIGINAL FORMALIZATION:
  `problem_219345` as stated in the prompt is mathematically false (and therefore
  unprovable in Lean 4 without `sorry`) because:
  1. `BilinForm V` is defined only as an arbitrary function `V → V → ℝ`, without
     any bilinearity hypothesis.
  2. `V` is only assumed to be an `AddCommGroup V`, without a real vector space
     structure `[Module ℝ V]`.

  Below we first prove explicit counterexamples showing that BOTH conjuncts of the
  original statement are false as written. We then add the missing hypotheses
  (`[Module ℝ V]` and `IsBilinear phi`, with `W : Submodule ℝ V`) and give a
  complete, `sorry`-free proof of the intended mathematical theorem
  (`problem_219345_corrected`).
-/

/-- Counterexample to the first conjunct of the original statement:
    without bilinearity, a symmetric semipositive `phi : ℤ → ℤ → ℝ` can satisfy
    `phi x x = 0` without `phi x w = 0` for all `w ∈ W`. -/
theorem counterexample_semipositive :
    ∃ (phi : BilinForm ℤ), IsSymmetric phi ∧ IsSemipositive phi ∧
      ∃ (W : Set ℤ), (W ∩ orthogonalSet phi W) ≠ { x | x ∈ W ∧ phi x x = 0 } := by
  let phi : BilinForm ℤ := fun x y => if x = y then 0 else 1
  refine ⟨phi, ?_, ?_, Set.univ, ?_⟩
  · intro x y
    by_cases h : x = y
    · subst h; rfl
    · simp [phi, h, Ne.symm h]
  · intro x
    simp [phi]
  · intro h
    have h0 : (0 : ℤ) ∈ { x | x ∈ (Set.univ : Set ℤ) ∧ phi x x = 0 } := by
      simp [phi]
    rw [← h] at h0
    have h01 : phi 0 1 = 0 := h0.2 1 (Set.mem_univ 1)
    norm_num [phi] at h01

/-- Counterexample to the second conjunct of the original statement:
    without bilinearity (and real scaling), an indefinite symmetric `phi : ℤ → ℤ → ℝ`
    can satisfy `W ∩ orthogonalSet phi W = { x ∈ W | phi x x = 0 }` for every `W`. -/
theorem counterexample_indefinite :
    ∃ (phi : BilinForm ℤ), IsSymmetric phi ∧ IsIndefinite phi ∧
      ∀ (W : Set ℤ), (W ∩ orthogonalSet phi W) = { x | x ∈ W ∧ phi x x = 0 } := by
  let phi : BilinForm ℤ := fun x y =>
    if x = 0 ∧ y = 0 then 1 else if x = 1 ∧ y = 1 then -1 else 0
  refine ⟨phi, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [phi]
    rw [and_comm (a := x = 0), and_comm (a := x = 1)]
  · refine ⟨0, ?_, 1, ?_⟩
    · norm_num [phi]
    · norm_num [phi]
  · intro W
    ext x
    constructor
    · rintro ⟨hxW, hxO⟩
      exact ⟨hxW, hxO x hxW⟩
    · rintro ⟨hxW, hx0⟩
      refine ⟨hxW, fun w _ => ?_⟩
      have hx_ne0 : x ≠ 0 := by
        intro h
        subst h
        norm_num [phi] at hx0
      have hx_ne1 : x ≠ 1 := by
        intro h
        subst h
        norm_num [phi] at hx0
      simp [phi, hx_ne0, hx_ne1]

/-- Bilinearity of a real-valued form on a real vector space `V`. -/
def IsBilinear {V : Type u} [AddCommGroup V] [Module ℝ V] (phi : BilinForm V) : Prop :=
  (∀ x y z, phi (x + y) z = phi x z + phi y z) ∧
  (∀ (a : ℝ) x y, phi (a • x) y = a * phi x y) ∧
  (∀ x y z, phi x (y + z) = phi x y + phi x z) ∧
  (∀ (a : ℝ) x y, phi x (a • y) = a * phi x y)

private lemma phi_add_smul_self
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    (phi : BilinForm V) (hbilin : IsBilinear phi) (hsymm : IsSymmetric phi)
    (x y : V) (t : ℝ) :
    phi (x + t • y) (x + t • y) = phi x x + 2 * t * phi x y + t ^ 2 * phi y y := by
  rcases hbilin with ⟨haddL, hsmulL, haddR, hsmulR⟩
  rw [haddL, haddR, haddR, hsmulL, hsmulL, hsmulR, hsmulR, hsymm y x]
  ring

/-- Corrected formalization of `problem_219345` over a real vector space `V` with
    a symmetric bilinear form `phi` and subspaces `W : Submodule ℝ V`. -/
theorem problem_219345_corrected
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    (phi : BilinForm V) (hphi_bilin : IsBilinear phi) (hphi_symm : IsSymmetric phi) :
    (IsSemipositive phi → ∀ (W : Submodule ℝ V),
      ((W : Set V) ∩ orthogonalSet phi (W : Set V)) =
        { x | x ∈ (W : Set V) ∧ phi x x = 0 }) ∧
    (IsIndefinite phi → ∃ (W : Submodule ℝ V),
      ((W : Set V) ∩ orthogonalSet phi (W : Set V)) ≠
        { x | x ∈ (W : Set V) ∧ phi x x = 0 }) := by
  constructor
  · intro hsemi W
    ext x
    constructor
    · rintro ⟨hxW, hxO⟩
      exact ⟨hxW, hxO x hxW⟩
    · rintro ⟨hxW, hx0⟩
      refine ⟨hxW, fun w _ => ?_⟩
      set b : ℝ := phi x w
      set d : ℝ := phi w w
      have hd : 0 ≤ d := hsemi w
      have hc : 0 < d + 1 := by linarith
      set t : ℝ := -b / (d + 1)
      have hquad : 0 ≤ phi (x + t • w) (x + t • w) := hsemi (x + t • w)
      rw [phi_add_smul_self phi hphi_bilin hphi_symm x w t, hx0] at hquad
      have hquad' : 0 ≤ 2 * t * b + t ^ 2 * d := by
        simpa [b, d] using hquad
      have hmul : 0 ≤ (d + 1) ^ 2 * (2 * t * b + t ^ 2 * d) :=
        mul_nonneg (sq_nonneg (d + 1)) hquad'
      have hsimp :
          (d + 1) ^ 2 * (2 * t * b + t ^ 2 * d) = -(b ^ 2 * d + 2 * b ^ 2) := by
        have hc_ne : d + 1 ≠ 0 := ne_of_gt hc
        dsimp only [t]
        field_simp [hc_ne]
        ring
      rw [hsimp] at hmul
      have hbd : 0 ≤ b ^ 2 * d := mul_nonneg (sq_nonneg b) hd
      have hb2_le : b ^ 2 ≤ 0 := by linarith
      have hb2_eq : b ^ 2 = 0 := le_antisymm hb2_le (sq_nonneg b)
      exact pow_eq_zero hb2_eq
  · rintro ⟨x, hx_pos, y, hy_neg⟩
    refine ⟨⊤, ?_⟩
    intro heq
    set a : ℝ := phi y y
    set b : ℝ := phi x y
    set c : ℝ := phi x x
    have ha_neg : a < 0 := hy_neg
    have ha_ne : a ≠ 0 := ne_of_lt ha_neg
    have hc_pos : 0 < c := hx_pos
    set D : ℝ := b ^ 2 - a * c
    have hD_pos : 0 < D := by
      have hac : a * c < 0 := mul_neg_of_neg_of_pos ha_neg hc_pos
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      dsimp only [D]
      linarith
    have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
    set t : ℝ := (-b + Real.sqrt D) / a
    set u : V := x + t • y
    have hta : t * a = -b + Real.sqrt D := div_mul_cancel₀ (-b + Real.sqrt D) ha_ne
    have hu_self : phi u u = 0 := by
      rw [phi_add_smul_self phi hphi_bilin hphi_symm x y t]
      change c + 2 * t * b + t ^ 2 * a = 0
      have h1 : a * (c + 2 * t * b + t ^ 2 * a) = 0 := by
        calc
          a * (c + 2 * t * b + t ^ 2 * a)
              = a * c + 2 * (t * a) * b + (t * a) ^ 2 := by ring
          _ = a * c + 2 * (-b + Real.sqrt D) * b + (-b + Real.sqrt D) ^ 2 := by rw [hta]
          _ = a * c - b ^ 2 + Real.sqrt D ^ 2 := by ring
          _ = a * c - b ^ 2 + (b ^ 2 - a * c) := by rw [hsqrt_sq]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h1).resolve_left ha_ne
    have hu_mem : u ∈ { v | v ∈ ((⊤ : Submodule ℝ V) : Set V) ∧ phi v v = 0 } :=
      ⟨Submodule.mem_top, hu_self⟩
    rw [← heq] at hu_mem
    have huy_zero : phi u y = 0 := hu_mem.2 y Submodule.mem_top
    have huy_val : phi u y = Real.sqrt D := by
      rcases hphi_bilin with ⟨haddL, hsmulL, _, _⟩
      dsimp only [u]
      rw [haddL, hsmulL]
      change b + t * a = Real.sqrt D
      rw [hta]
      ring
    linarith