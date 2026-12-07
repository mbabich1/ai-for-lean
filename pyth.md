Each Lean 4 program below is completely self-contained—defining its own algebraic or geometric axioms from scratch without relying on `Mathlib` automation (`ring`, `linarith`, or pre-built Euclidean geometry theorems)—and proves $a^2 + b^2 = c^2$ from a distinct branch of mathematics.

---

## 1. Area Dissection (Bhāskara / *Zhoubi Suanjing* Proof)

**Mathematical approach:** Place four congruent right triangles with legs $a, b$ and hypotenuse $c$ inside a large square of side $a + b$. The outer square's area $(a + b)^2$ equals the combined area of the four triangles (two $a \times b$ rectangles, area $2ab$) plus the central tilted square of side $c$ (area $c^2$). Expanding $(a + b)^2$ via ring distributivity and cancelling $2ab$ leaves $a^2 + b^2 = c^2$.

```lean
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

open CommRing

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
        = (a + b) * a + (a + b) * b := by rw [left_distrib]
    _   = (a * a + b * a) + (a * b + b * b) := by rw [right_distrib, right_distrib]
    _   = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _   = a * a + (a * b + (a * b + b * b)) := by rw [add_assoc]
    _   = a * a + ((a * b + a * b) + b * b) := by rw [← add_assoc (a * b)]
    _   = (a * a + (a * b + a * b)) + b * b := by rw [← add_assoc]
    _   = ((a * b + a * b) + a * a) + b * b := by rw [add_comm (a * a)]
    _   = (a * b + a * b) + (a * a + b * b) := by rw [add_assoc]
    _   = (1 * (a * b) + 1 * (a * b)) + (a * a + b * b) := by rw [one_mul]
    _   = (1 + 1) * (a * b) + (a * a + b * b) := by rw [← right_distrib]

/-- Pythagorean Theorem via geometric area conservation and additive cancellation. -/
theorem pythagoras_by_dissection {R : Type} [CommRing R] (D : SquareDissection R) :
    D.a * D.a + D.b * D.b = D.c * D.c := by
  have h_eq : (1 + 1) * (D.a * D.b) + (D.a * D.a + D.b * D.b) =
              (1 + 1) * (D.a * D.b) + D.c * D.c := by
    rw [← expand_square_rearranged D.a D.b]
    exact D.area_conservation
  exact add_left_cancel _ _ _ h_eq

end AreaDissectionProof

```

---

## 2. Similar Triangles (Altitude-to-Hypotenuse Proof)

**Mathematical approach:** Drop an altitude from the right angle to the hypotenuse $c$, dividing $c$ into two segments $d$ and $e$ ($d + e = c$) and forming two smaller right triangles similar to the original. Similarity yields the side-length proportions $\frac{a}{c} = \frac{d}{a}$ and $\frac{b}{c} = \frac{e}{b}$. Cross-multiplying produces $a^2 = cd$ and $b^2 = ce$, which sum to $c(d + e) = c^2$.

```lean
namespace SimilarTrianglesProof

class FieldOps (R : Type) extends Add R, Mul R, Div R, Zero R where
  add_comm : ∀ a b : R, a + b = b + a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  div_mul_cancel : ∀ a b : R, b ≠ 0 → (a / b) * b = a

open FieldOps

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
        = ((T.a / T.c) * T.c) * T.a := by rw [div_mul_cancel T.a T.c T.hc_nonzero]
    _   = (T.a / T.c) * (T.c * T.a) := by rw [mul_assoc]
    _   = (T.d / T.a) * (T.c * T.a) := h1
    _   = (T.d / T.a) * (T.a * T.c) := by rw [mul_comm T.c T.a]
    _   = ((T.d / T.a) * T.a) * T.c := by rw [← mul_assoc]
    _   = T.d * T.c := by rw [div_mul_cancel T.d T.a T.ha_nonzero]
    _   = T.c * T.d := by rw [mul_comm]

/-- Derives the geometric mean relation b^2 = c * e from b / c = e / b. -/
theorem leg_sq_eq_proj_right {R : Type} [FieldOps R] (T : AltitudeDecomposition R) :
    T.b * T.b = T.c * T.e := by
  have h1 : (T.b / T.c) * (T.c * T.b) = (T.e / T.b) * (T.c * T.b) := by
    rw [T.sim_right]
  calc
    T.b * T.b
        = ((T.b / T.c) * T.c) * T.b := by rw [div_mul_cancel T.b T.c T.hc_nonzero]
    _   = (T.b / T.c) * (T.c * T.b) := by rw [mul_assoc]
    _   = (T.e / T.b) * (T.c * T.b) := h1
    _   = (T.e / T.b) * (T.b * T.c) := by rw [mul_comm T.c T.b]
    _   = ((T.e / T.b) * T.b) * T.c := by rw [← mul_assoc]
    _   = T.e * T.c := by rw [div_mul_cancel T.e T.b T.hb_nonzero]
    _   = T.c * T.e := by rw [mul_comm]

/-- Pythagorean Theorem via triangle similarity and factoring the hypotenuse. -/
theorem pythagoras_by_similarity {R : Type} [FieldOps R] (T : AltitudeDecomposition R) :
    T.a * T.a + T.b * T.b = T.c * T.c := by
  calc
    T.a * T.a + T.b * T.b
        = T.c * T.d + T.c * T.e := by rw [leg_sq_eq_proj_left T, leg_sq_eq_proj_right T]
    _   = T.c * (T.d + T.e) := by rw [← left_distrib]
    _   = T.c * T.c := by rw [T.hypotenuse_split]

end SimilarTrianglesProof

```

---

## 3. Abstract Inner Product Space (Vector Orthogonality)

**Mathematical approach:** Represent the two legs as orthogonal vectors $\mathbf{u}$ and $\mathbf{v}$ ($\langle \mathbf{u}, \mathbf{v} \rangle = 0$) in a coordinate-free inner product space, with the hypotenuse represented by $\mathbf{u} - \mathbf{v}$. Using symmetry and bilinearity of the inner product, expand $\Vert{}\mathbf{u} - \mathbf{v}\Vert{}^2 = \langle \mathbf{u} - \mathbf{v}, \mathbf{u} - \mathbf{v} \rangle$ so the cross terms vanish.

```lean
namespace InnerProductProof

class RingWithNeg (R : Type) extends Add R, Neg R, Zero R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_zero : ∀ a : R, a + 0 = a
  zero_add : ∀ a : R, 0 + a = a
  neg_zero : -(0 : R) = 0
  neg_neg : ∀ a : R, -(-a) = a

class InnerProductSpace (R : Type) (V : Type) [RingWithNeg R]
    extends Add V, Neg V, Sub V where
  sub_eq_add_neg : ∀ u v : V, u - v = u + (-v)
  inner : V → V → R
  inner_symm : ∀ u v : V, inner u v = inner v u
  inner_add_left : ∀ u v w : V, inner (u + v) w = inner u w + inner v w
  inner_neg_left : ∀ u v : V, inner (-u) v = -(inner u v)

open RingWithNeg InnerProductSpace

def normSq {R V : Type} [RingWithNeg R] [InnerProductSpace R V] (v : V) : R :=
  inner v v

def Orthogonal {R V : Type} [RingWithNeg R] [InnerProductSpace R V] (u v : V) : Prop :=
  inner u v = 0

/-- Right-additivity derived from inner-product symmetry and left-additivity. -/
theorem inner_add_right {R V : Type} [RingWithNeg R] [InnerProductSpace R V]
    (u v w : V) : inner u (v + w) = inner u v + inner u w := by
  calc
    inner u (v + w) = inner (v + w) u := inner_symm u (v + w)
    _ = inner v u + inner w u := inner_add_left v w u
    _ = inner u v + inner u w := by rw [inner_symm v u, inner_symm w u]

/-- Right-negation derived from inner-product symmetry and left-negation. -/
theorem inner_neg_right {R V : Type} [RingWithNeg R] [InnerProductSpace R V]
    (u v : V) : inner u (-v) = -(inner u v) := by
  calc
    inner u (-v) = inner (-v) u := inner_symm u (-v)
    _ = -(inner v u) := inner_neg_left v u
    _ = -(inner u v) := by rw [inner_symm v u]

/-- Pythagorean Theorem for orthogonal vectors u and v with hypotenuse u - v. -/
theorem pythagoras_inner_product {R V : Type} [RingWithNeg R] [InnerProductSpace R V]
    (u v : V) (h_orth : Orthogonal u v) :
    normSq (u - v) = normSq u + normSq v := by
  have h_vu : inner v u = 0 := by
    rw [inner_symm]
    exact h_orth
  calc
    normSq (u - v)
        = inner (u - v) (u - v) := rfl
    _   = inner (u + (-v)) (u + (-v)) := by rw [sub_eq_add_neg]
    _   = inner u (u + (-v)) + inner (-v) (u + (-v)) := by rw [inner_add_left]
    _   = (inner u u + inner u (-v)) + (inner (-v) u + inner (-v) (-v)) := by
            rw [inner_add_right u u (-v), inner_add_right (-v) u (-v)]
    _   = (inner u u + -(inner u v)) + (-(inner v u) + -(inner v (-v))) := by
            rw [inner_neg_right u v, inner_neg_left v u, inner_neg_left v (-v)]
    _   = (inner u u + -(inner u v)) + (-(inner v u) + -(-(inner v v))) := by
            rw [inner_neg_right v v]
    _   = (inner u u + -0) + (-0 + -(-(inner v v))) := by
            rw [h_orth, h_vu]
    _   = (inner u u + 0) + (0 + inner v v) := by
            rw [neg_zero, neg_neg]
    _   = inner u u + inner v v := by
            rw [add_zero, zero_add]
    _   = normSq u + normSq v := rfl

end InnerProductProof

```

---

## 4. Complex Plane Algebra (Modulus–Conjugate Factorization)

**Mathematical approach:** Embed the right triangle with legs $a, b$ into the complex plane as $z = a + bi$. The squared length of the hypotenuse is the squared modulus $\vert{}z\vert{}^2 = \operatorname{Re}(z \cdot \bar{z})$. Expanding $(a + bi)(a - bi)$ directly from the definition of complex multiplication cancels the imaginary cross terms and evaluates $-b(-b) = +b^2$.

```lean
namespace ComplexModulusProof

class CommRingNeg (R : Type) extends Add R, Sub R, Mul R, Neg R, Zero R where
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  add_comm : ∀ a b : R, a + b = b + a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  mul_comm : ∀ a b : R, a * b = b * a
  mul_neg : ∀ a b : R, a * (-b) = -(a * b)
  neg_neg : ∀ a : R, -(-a) = a

open CommRingNeg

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
    let z : Complex R := { re := a, im := b }
    Complex.mul z (Complex.conj z) = { re := a * a + b * b, im := 0 } := by
  intro z
  have h_re : (Complex.mul z (Complex.conj z)).re = a * a + b * b := by
    calc
      (Complex.mul z (Complex.conj z)).re
          = a * a - b * (-b) := rfl
      _   = a * a + -(b * (-b)) := by rw [sub_eq_add_neg]
      _   = a * a + -(-(b * b)) := by rw [mul_neg]
      _   = a * a + b * b := by rw [neg_neg]
  have h_im : (Complex.mul z (Complex.conj z)).im = 0 := by
    calc
      (Complex.mul z (Complex.conj z)).im
          = a * (-b) + b * a := rfl
      _   = -(a * b) + a * b := by rw [mul_neg, mul_comm b a]
      _   = a * b + -(a * b) := by rw [add_comm]
      _   = 0 := by rw [add_neg_cancel]
  cases h_prod : Complex.mul z (Complex.conj z) with
  | mk r i =>
    simp only [h_prod] at h_re h_im
    rw [h_re, h_im]

/-- Pythagorean Theorem where hypotenuse squared c^2 equals |a + bi|^2. -/
theorem pythagoras_complex {R : Type} [CommRingNeg R] (a b c : R)
    (h_hyp : c * c = (Complex.mul { re := a, im := b } (Complex.conj { re := a, im := b })).re) :
    a * a + b * b = c * c := by
  rw [h_hyp, complex_norm_sq_eq]

end ComplexModulusProof

```

---

## 5. Differential Calculus (Zero-Derivative Rotational Invariant)

**Mathematical approach:** Model a rigid segment of length $c$ rotating smoothly along a trajectory $(x(t), y(t))$ from $(c, 0)$ at $t = 0$ to $(a, b)$ at $t = 1$. Because rotational velocity $(x'(t), y'(t))$ is always perpendicular to the radius vector $(x(t), y(t))$, we have $x(t)x'(t) + y(t)y'(t) = 0$. Applying the sum and Leibniz product rules shows that the derivative of $r^2(t) = x(t)^2 + y(t)^2$ vanishes identically, forcing $r^2(1) = r^2(0)$.

```lean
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

open DiffRing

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
  velocity_orthogonal : ∀ t : R, x t * deriv x t + y t * deriv y t = 0

/-- Derives (f^2)'(t) = 2 * f(t) * f'(t) from the Leibniz product rule. -/
theorem deriv_sq {R : Type} [DiffRing R] (f : R → R) (t : R) :
    deriv (fun s => f s * f s) t = (1 + 1) * (f t * deriv f t) := by
  calc
    deriv (fun s => f s * f s) t
        = f t * deriv f t + deriv f t * f t := deriv_mul f f t
    _   = f t * deriv f t + f t * deriv f t := by rw [mul_comm (deriv f t) (f t)]
    _   = 1 * (f t * deriv f t) + 1 * (f t * deriv f t) := by rw [one_mul]
    _   = (1 + 1) * (f t * deriv f t) := by rw [← right_distrib]

/-- Pythagorean Theorem via conservation of x(t)^2 + y(t)^2 along a rotational path. -/
theorem pythagoras_by_calculus {R : Type} [DiffRing R] (T : OrthogonalTrajectory R) :
    T.a * T.a + T.b * T.b = T.c * T.c := by
  let rSq : R → R := fun t => T.x t * T.x t + T.y t * T.y t
  have h_deriv_zero : ∀ t : R, deriv rSq t = 0 := by
    intro t
    calc
      deriv rSq t
          = deriv (fun s => T.x s * T.x s) t + deriv (fun s => T.y s * T.y s) t :=
              deriv_add (fun s => T.x s * T.x s) (fun s => T.y s * T.y s) t
      _   = (1 + 1) * (T.x t * deriv T.x t) + (1 + 1) * (T.y t * deriv T.y t) := by
              rw [deriv_sq T.x t, deriv_sq T.y t]
      _   = (1 + 1) * (T.x t * deriv T.x t + T.y t * deriv T.y t) := by
              rw [← left_distrib]
      _   = (1 + 1) * 0 := by rw [T.velocity_orthogonal t]
      _   = 0 := by rw [mul_zero]
  have h_const : rSq 1 = rSq 0 := const_of_deriv_zero rSq h_deriv_zero
  calc
    T.a * T.a + T.b * T.b
        = T.x 1 * T.x 1 + T.y 1 * T.y 1 := by rw [T.end_x, T.end_y]
    _   = rSq 1 := rfl
    _   = rSq 0 := h_const
    _   = T.x 0 * T.x 0 + T.y 0 * T.y 0 := rfl
    _   = T.c * T.c + 0 * 0 := by rw [T.start_x, T.start_y]
    _   = T.c * T.c + 0 := by rw [mul_zero]
    _   = T.c * T.c := by rw [add_zero]

end DifferentialInvariantProof

```
