Three main issues cause this file to fail elaboration in Lean 4:

1. **Name collisions with `Mathlib.Tactic` across all five namespaces:** `import Mathlib.Tactic` (which is needed for `Zero` and `One`) brings root-level Mathlib lemmas such as `add_assoc`, `add_comm`, `mul_assoc`, `mul_comm`, `left_distrib`, `right_distrib`, `one_mul`, `add_left_cancel`, `add_zero`, `zero_add`, `neg_zero`, `neg_neg`, `sub_eq_add_neg`, `add_neg_cancel`, `mul_neg`, and `mul_zero` into scope. Running `open CommRing`, `open FieldOps`, `open RingWithNeg`, `open CommRingNeg`, and `open DiffRing` causes unqualified `rw [...]` calls to either trigger ambiguity errors or resolve to Mathlib's lemmas (which then fail typeclass synthesis on your custom classes).
2. **Stuck typeclass inheritance in `InnerProductSpace`:** Declaring `class InnerProductSpace (R : Type) (V : Type) [RingWithNeg R] extends Add V, Neg V, Sub V` creates parent instances like `InnerProductSpace.toAdd : [InnerProductSpace R V] → Add V`. Because `R` does not appear in `Add V`, `Neg V`, `Sub V`, or `sub_eq_add_neg`, Lean gets stuck trying to synthesize `InnerProductSpace ?R V` whenever elaborating `u + v`, `-v`, `u - v`, or `rw [sub_eq_add_neg]`. Separating vector operations into a single-parameter class `VecOps (V : Type)` removes the stuck metavariable.
3. **Uninferrable scalar parameter `R` in `InnerProductProof`:** In `Orthogonal`, `inner_add_right`, `inner_neg_right`, and `pythagoras_inner_product`, `R` is implicit (`{R : Type}`) but never appears in the arguments or return type (`Prop` or an unconstrained `=` goal). Lean cannot infer `?R` from `u : V` and `v : V`, so typeclass search stalls on `InnerProductSpace ?R V`. Making `R` explicit in those signatures (and passing `(R := R)` to `InnerProductSpace.inner*`) resolves this.

In `ComplexModulusProof`, removing the `let z` from the theorem statement of `complex_norm_sq_eq` also ensures `rw [h_hyp, complex_norm_sq_eq]` matches cleanly without relying on `let`-reduction during rewriting.

### Corrected Code

```lean
import Mathlib.Tactic

/-!
Module that contains basic arithmetic
-/

namespace AreaDissectionProof

class CommRing (R : Type) extends Add R, Mul R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  one_mul : ∀ a : R, 1 * a = a
  add_left_cancel : ∀ a b c : R, a + b = a + c → b = c

/-- Geometric decomposition of an (a + b) square into 4 right triangles
    (2 rectangles of area a * b) and an inner square of side c. -/
structure SquareDissection (R : Type) [CommRing R] where
  a : R
  b : R
  c : R
  area_conservation : (a + b) * (a + b) = (1 + 1) * (a * b) + c * c

/-- Expands (a + b)^2 into 2ab + (a^2 + b^2) using basic ring axioms. -/
theorem expand_square_rearranged {R : Type} [CommRing R] (a b : R) :
    (a + b) * (a + b) = (1 + 1) * (a * b) + (a * a + b * b) := by
  calc
    (a + b) * (a + b)
        = (a + b) * a + (a + b) * b := by rw [CommRing.left_distrib]
    _   = (a * a + b * a) + (a * b + b * b) := by
            rw [CommRing.right_distrib, CommRing.right_distrib]
    _   = (a * a + a * b) + (a * b + b * b) := by rw [CommRing.mul_comm b a]
    _   = a * a + (a * b + (a * b + b * b)) := by rw [CommRing.add_assoc]
    _   = a * a + ((a * b + a * b) + b * b) := by rw [← CommRing.add_assoc (a * b)]
    _   = (a * a + (a * b + a * b)) + b * b := by rw [← CommRing.add_assoc]
    _   = ((a * b + a * b) + a * a) + b * b := by rw [CommRing.add_comm (a * a)]
    _   = (a * b + a * b) + (a * a + b * b) := by rw [CommRing.add_assoc]
    _   = (1 * (a * b) + 1 * (a * b)) + (a * a + b * b) := by rw [CommRing.one_mul]
    _   = (1 + 1) * (a * b) + (a * a + b * b) := by rw [← CommRing.right_distrib]

/-- Pythagorean Theorem via geometric area conservation and additive cancellation. -/
theorem pythagoras_by_dissection {R : Type} [CommRing R] (D : SquareDissection R) :
    D.a * D.a + D.b * D.b = D.c * D.c := by
  have h_eq : (1 + 1) * (D.a * D.b) + (D.a * D.a + D.b * D.b) =
              (1 + 1) * (D.a * D.b) + D.c * D.c := by
    rw [← expand_square_rearranged D.a D.b]
    exact D.area_conservation
  exact CommRing.add_left_cancel _ _ _ h_eq

end AreaDissectionProof

namespace SimilarTrianglesProof

class FieldOps (R : Type) extends Add R, Mul R, Div R, Zero R where
  add_comm : ∀ a b : R, a + b = b + a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  div_mul_cancel : ∀ a b : R, b ≠ 0 → (a / b) * b = a

/-- Right triangle split by the altitude to hypotenuse c into projections d and e. -/
structure AltitudeDecomposition (R : Type) [FieldOps R] where
  a : R
  b : R
  c : R
  d : R
  e : R
  ha_nonzero : a ≠ 0
  hb_nonzero : b ≠ 0
  hc_nonzero : c ≠ 0
  hypotenuse_split : d + e = c
  sim_left : a / c = d / a
  sim_right : b / c = e / b

/-- Derives the geometric mean relation a^2 = c * d from a / c = d / a. -/
theorem leg_sq_eq_proj_left {R : Type} [FieldOps R] (T : AltitudeDecomposition R) :
    T.a * T.a = T.c * T.d := by
  have h1 : (T.a / T.c) * (T.c * T.a) = (T.d / T.a) * (T.c * T.a) := by
    rw [T.sim_left]
  calc
    T.a * T.a
        = ((T.a / T.c) * T.c) * T.a := by rw [FieldOps.div_mul_cancel T.a T.c T.hc_nonzero]
    _   = (T.a / T.c) * (T.c * T.a) := by rw [FieldOps.mul_assoc]
    _   = (T.d / T.a) * (T.c * T.a) := h1
    _   = (T.d / T.a) * (T.a * T.c) := by rw [FieldOps.mul_comm T.c T.a]
    _   = ((T.d / T.a) * T.a) * T.c := by rw [← FieldOps.mul_assoc]
    _   = T.d * T.c := by rw [FieldOps.div_mul_cancel T.d T.a T.ha_nonzero]
    _   = T.c * T.d := by rw [FieldOps.mul_comm]

/-- Derives the geometric mean relation b^2 = c * e from b / c = e / b. -/
theorem leg_sq_eq_proj_right {R : Type} [FieldOps R] (T : AltitudeDecomposition R) :
    T.b * T.b = T.c * T.e := by
  have h1 : (T.b / T.c) * (T.c * T.b) = (T.e / T.b) * (T.c * T.b) := by
    rw [T.sim_right]
  calc
    T.b * T.b
        = ((T.b / T.c) * T.c) * T.b := by rw [FieldOps.div_mul_cancel T.b T.c T.hc_nonzero]
    _   = (T.b / T.c) * (T.c * T.b) := by rw [FieldOps.mul_assoc]
    _   = (T.e / T.b) * (T.c * T.b) := h1
    _   = (T.e / T.b) * (T.b * T.c) := by rw [FieldOps.mul_comm T.c T.b]
    _   = ((T.e / T.b) * T.b) * T.c := by rw [← FieldOps.mul_assoc]
    _   = T.e * T.c := by rw [FieldOps.div_mul_cancel T.e T.b T.hb_nonzero]
    _   = T.c * T.e := by rw [FieldOps.mul_comm]

/-- Pythagorean Theorem via triangle similarity and factoring the hypotenuse. -/
theorem pythagoras_by_similarity {R : Type} [FieldOps R] (T : AltitudeDecomposition R) :
    T.a * T.a + T.b * T.b = T.c * T.c := by
  calc
    T.a * T.a + T.b * T.b
        = T.c * T.d + T.c * T.e := by rw [leg_sq_eq_proj_left T, leg_sq_eq_proj_right T]
    _   = T.c * (T.d + T.e) := by rw [← FieldOps.left_distrib]
    _   = T.c * T.c := by rw [T.hypotenuse_split]

end SimilarTrianglesProof

namespace InnerProductProof

class RingWithNeg (R : Type) extends Add R, Neg R, Zero R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_zero : ∀ a : R, a + 0 = a
  zero_add : ∀ a : R, 0 + a = a
  neg_zero : -(0 : R) = 0
  neg_neg : ∀ a : R, -(-a) = a

class VecOps (V : Type) extends Add V, Neg V, Sub V where
  sub_eq_add_neg : ∀ u v : V, u - v = u + (-v)

class InnerProductSpace (R : Type) (V : Type) [RingWithNeg R] [VecOps V] where
  inner : V → V → R
  inner_symm : ∀ u v : V, inner u v = inner v u
  inner_add_left : ∀ u v w : V, inner (u + v) w = inner u w + inner v w
  inner_neg_left : ∀ u v : V, inner (-u) v = -(inner u v)

def normSq (R : Type) {V : Type} [RingWithNeg R] [VecOps V] [InnerProductSpace R V] (v : V) : R :=
  InnerProductSpace.inner (R := R) v v

def Orthogonal (R : Type) {V : Type} [RingWithNeg R] [VecOps V] [InnerProductSpace R V]
    (u v : V) : Prop :=
  InnerProductSpace.inner (R := R) u v = 0

/-- Right-additivity derived from inner-product symmetry and left-additivity. -/
theorem inner_add_right (R : Type) {V : Type} [RingWithNeg R] [VecOps V] [InnerProductSpace R V]
    (u v w : V) :
    InnerProductSpace.inner (R := R) u (v + w) =
      InnerProductSpace.inner (R := R) u v + InnerProductSpace.inner (R := R) u w := by
  calc
    InnerProductSpace.inner (R := R) u (v + w)
        = InnerProductSpace.inner (R := R) (v + w) u :=
            InnerProductSpace.inner_symm (R := R) u (v + w)
    _   = InnerProductSpace.inner (R := R) v u + InnerProductSpace.inner (R := R) w u :=
            InnerProductSpace.inner_add_left (R := R) v w u
    _   = InnerProductSpace.inner (R := R) u v + InnerProductSpace.inner (R := R) u w := by
            rw [InnerProductSpace.inner_symm (R := R) v u,
                InnerProductSpace.inner_symm (R := R) w u]

/-- Right-negation derived from inner-product symmetry and left-negation. -/
theorem inner_neg_right (R : Type) {V : Type} [RingWithNeg R] [VecOps V] [InnerProductSpace R V]
    (u v : V) :
    InnerProductSpace.inner (R := R) u (-v) = -(InnerProductSpace.inner (R := R) u v) := by
  calc
    InnerProductSpace.inner (R := R) u (-v)
        = InnerProductSpace.inner (R := R) (-v) u :=
            InnerProductSpace.inner_symm (R := R) u (-v)
    _   = -(InnerProductSpace.inner (R := R) v u) :=
            InnerProductSpace.inner_neg_left (R := R) v u
    _   = -(InnerProductSpace.inner (R := R) u v) := by
            rw [InnerProductSpace.inner_symm (R := R) v u]

/-- Pythagorean Theorem for orthogonal vectors u and v with hypotenuse u - v. -/
theorem pythagoras_inner_product (R : Type) {V : Type} [RingWithNeg R] [VecOps V]
    [InnerProductSpace R V] (u v : V) (h_orth : Orthogonal R u v) :
    normSq R (u - v) = normSq R u + normSq R v := by
  have h_uv : InnerProductSpace.inner (R := R) u v = 0 := h_orth
  have h_vu : InnerProductSpace.inner (R := R) v u = 0 := by
    rw [InnerProductSpace.inner_symm (R := R) v u]
    exact h_uv
  calc
    normSq R (u - v)
        = InnerProductSpace.inner (R := R) (u - v) (u - v) := rfl
    _   = InnerProductSpace.inner (R := R) (u + (-v)) (u + (-v)) := by
            rw [VecOps.sub_eq_add_neg]
    _   = InnerProductSpace.inner (R := R) u (u + (-v)) +
          InnerProductSpace.inner (R := R) (-v) (u + (-v)) := by
            rw [InnerProductSpace.inner_add_left (R := R) u (-v) (u + (-v))]
    _   = (InnerProductSpace.inner (R := R) u u + InnerProductSpace.inner (R := R) u (-v)) +
          (InnerProductSpace.inner (R := R) (-v) u + InnerProductSpace.inner (R := R) (-v) (-v)) := by
            rw [inner_add_right R u u (-v), inner_add_right R (-v) u (-v)]
    _   = (InnerProductSpace.inner (R := R) u u + -(InnerProductSpace.inner (R := R) u v)) +
          (-(InnerProductSpace.inner (R := R) v u) + -(InnerProductSpace.inner (R := R) v (-v))) := by
            rw [inner_neg_right R u v,
                InnerProductSpace.inner_neg_left (R := R) v u,
                InnerProductSpace.inner_neg_left (R := R) v (-v)]
    _   = (InnerProductSpace.inner (R := R) u u + -(InnerProductSpace.inner (R := R) u v)) +
          (-(InnerProductSpace.inner (R := R) v u) + -(-(InnerProductSpace.inner (R := R) v v))) := by
            rw [inner_neg_right R v v]
    _   = (InnerProductSpace.inner (R := R) u u + -0) +
          (-0 + -(-(InnerProductSpace.inner (R := R) v v))) := by
            rw [h_uv, h_vu]
    _   = (InnerProductSpace.inner (R := R) u u + 0) +
          (0 + InnerProductSpace.inner (R := R) v v) := by
            rw [RingWithNeg.neg_zero, RingWithNeg.neg_neg]
    _   = InnerProductSpace.inner (R := R) u u + InnerProductSpace.inner (R := R) v v := by
            rw [RingWithNeg.add_zero, RingWithNeg.zero_add]
    _   = normSq R u + normSq R v := rfl

end InnerProductProof

namespace ComplexModulusProof

class CommRingNeg (R : Type) extends Add R, Sub R, Mul R, Neg R, Zero R where
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  add_comm : ∀ a b : R, a + b = b + a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  mul_comm : ∀ a b : R, a * b = b * a
  mul_neg : ∀ a b : R, a * (-b) = -(a * b)
  neg_neg : ∀ a : R, -(-a) = a

structure Complex (R : Type) where
  re : R
  im : R

def Complex.mul {R : Type} [CommRingNeg R] (z w : Complex R) : Complex R :=
  { re := z.re * w.re - z.im * w.im
    im := z.re * w.im + z.im * w.re }

def Complex.conj {R : Type} [CommRingNeg R] (z : Complex R) : Complex R :=
  { re := z.re
    im := -z.im }

/-- Proves that (a + bi)(a - bi) = (a^2 + b^2) + 0i directly from complex multiplication. -/
theorem complex_norm_sq_eq {R : Type} [CommRingNeg R] (a b : R) :
    Complex.mul { re := a, im := b } (Complex.conj { re := a, im := b }) =
      { re := a * a + b * b, im := 0 } := by
  let z : Complex R := { re := a, im := b }
  have h_re : (Complex.mul z (Complex.conj z)).re = a * a + b * b := by
    calc
      (Complex.mul z (Complex.conj z)).re
          = a * a - b * (-b) := rfl
      _   = a * a + -(b * (-b)) := by rw [CommRingNeg.sub_eq_add_neg]
      _   = a * a + -(-(b * b)) := by rw [CommRingNeg.mul_neg]
      _   = a * a + b * b := by rw [CommRingNeg.neg_neg]
  have h_im : (Complex.mul z (Complex.conj z)).im = 0 := by
    calc
      (Complex.mul z (Complex.conj z)).im
          = a * (-b) + b * a := rfl
      _   = -(a * b) + a * b := by rw [CommRingNeg.mul_neg, CommRingNeg.mul_comm b a]
      _   = a * b + -(a * b) := by rw [CommRingNeg.add_comm]
      _   = 0 := by rw [CommRingNeg.add_neg_cancel]
  change Complex.mk (Complex.mul z (Complex.conj z)).re (Complex.mul z (Complex.conj z)).im =
         Complex.mk (a * a + b * b) 0
  rw [h_re, h_im]

/-- Pythagorean Theorem where hypotenuse squared c^2 equals |a + bi|^2. -/
theorem pythagoras_complex {R : Type} [CommRingNeg R] (a b c : R)
    (h_hyp : c * c = (Complex.mul { re := a, im := b } (Complex.conj { re := a, im := b })).re) :
    a * a + b * b = c * c := by
  rw [h_hyp, complex_norm_sq_eq]

end ComplexModulusProof

namespace DifferentialInvariantProof

class DiffRing (R : Type) extends Add R, Mul R, Zero R, One R where
  add_assoc : ∀ x y z : R, (x + y) + z = x + (y + z)
  add_comm : ∀ x y : R, x + y = y + x
  add_zero : ∀ x : R, x + 0 = x
  mul_comm : ∀ x y : R, x * y = y * x
  mul_zero : ∀ x : R, x * 0 = 0
  one_mul : ∀ x : R, 1 * x = x
  left_distrib : ∀ x y z : R, x * (y + z) = x * y + x * z
  right_distrib : ∀ x y z : R, (x + y) * z = x * z + y * z
  deriv : (R → R) → (R → R)
  deriv_add : ∀ (f g : R → R) (t : R),
    deriv (fun s => f s + g s) t = deriv f t + deriv g t
  deriv_mul : ∀ (f g : R → R) (t : R),
    deriv (fun s => f s * g s) t = f t * deriv g t + deriv f t * g t
  const_of_deriv_zero : ∀ (f : R → R),
    (∀ t : R, deriv f t = 0) → f 1 = f 0

/-- Smooth trajectory from (c, 0) to (a, b) with velocity perpendicular to position. -/
structure OrthogonalTrajectory (R : Type) [DiffRing R] where
  a : R
  b : R
  c : R
  x : R → R
  y : R → R
  start_x : x 0 = c
  start_y : y 0 = 0
  end_x : x 1 = a
  end_y : y 1 = b
  velocity_orthogonal : ∀ t : R, x t * DiffRing.deriv x t + y t * DiffRing.deriv y t = 0

/-- Derives (f^2)'(t) = 2 * f(t) * f'(t) from the Leibniz product rule. -/
theorem deriv_sq {R : Type} [DiffRing R] (f : R → R) (t : R) :
    DiffRing.deriv (fun s => f s * f s) t = (1 + 1) * (f t * DiffRing.deriv f t) := by
  calc
    DiffRing.deriv (fun s => f s * f s) t
        = f t * DiffRing.deriv f t + DiffRing.deriv f t * f t := DiffRing.deriv_mul f f t
    _   = f t * DiffRing.deriv f t + f t * DiffRing.deriv f t := by
            rw [DiffRing.mul_comm (DiffRing.deriv f t) (f t)]
    _   = 1 * (f t * DiffRing.deriv f t) + 1 * (f t * DiffRing.deriv f t) := by
            rw [DiffRing.one_mul]
    _   = (1 + 1) * (f t * DiffRing.deriv f t) := by
            rw [← DiffRing.right_distrib]

/-- Pythagorean Theorem via conservation of x(t)^2 + y(t)^2 along a rotational path. -/
theorem pythagoras_by_calculus {R : Type} [DiffRing R] (T : OrthogonalTrajectory R) :
    T.a * T.a + T.b * T.b = T.c * T.c := by
  let rSq : R → R := fun t => T.x t * T.x t + T.y t * T.y t
  have h_deriv_zero : ∀ t : R, DiffRing.deriv rSq t = 0 := by
    intro t
    calc
      DiffRing.deriv rSq t
          = DiffRing.deriv (fun s => T.x s * T.x s) t +
            DiffRing.deriv (fun s => T.y s * T.y s) t :=
              DiffRing.deriv_add (fun s => T.x s * T.x s) (fun s => T.y s * T.y s) t
      _   = (1 + 1) * (T.x t * DiffRing.deriv T.x t) +
            (1 + 1) * (T.y t * DiffRing.deriv T.y t) := by
              rw [deriv_sq T.x t, deriv_sq T.y t]
      _   = (1 + 1) * (T.x t * DiffRing.deriv T.x t + T.y t * DiffRing.deriv T.y t) := by
              rw [← DiffRing.left_distrib]
      _   = (1 + 1) * 0 := by rw [T.velocity_orthogonal t]
      _   = 0 := by rw [DiffRing.mul_zero]
  have h_const : rSq 1 = rSq 0 := DiffRing.const_of_deriv_zero rSq h_deriv_zero
  calc
    T.a * T.a + T.b * T.b
        = T.x 1 * T.x 1 + T.y 1 * T.y 1 := by rw [T.end_x, T.end_y]
    _   = rSq 1 := rfl
    _   = rSq 0 := h_const
    _   = T.x 0 * T.x 0 + T.y 0 * T.y 0 := rfl
    _   = T.c * T.c + 0 * 0 := by rw [T.start_x, T.start_y]
    _   = T.c * T.c + 0 := by rw [DiffRing.mul_zero]
    _   = T.c * T.c := by rw [DiffRing.add_zero]

end DifferentialInvariantProof

```