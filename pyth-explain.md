This Lean 4 file formalizes **five distinct proofs of the Pythagorean Theorem** ($a^2 + b^2 = c^2$), each isolated in its own `namespace` and derived from first principles without relying on Mathlib's automation tactics (`ring`, `linarith`, `field_simp`).

### Overall Design Pattern

Despite `import Mathlib` at the top, none of Mathlib's algebraic hierarchies are actually used. Instead, every namespace follows a three-part minimalist architecture:

1. **Bespoke Algebraic Typeclasses:** Rather than assuming a full ring, field, or Hilbert space, each proof defines a custom `class` (`CommRing`, `FieldOps`, `RingWithNeg`, `CommRingNeg`, `DiffRing`) containing *only* the exact operations and axioms required for that proof. (For example, `AreaDissectionProof` avoids subtraction entirely by using `add_left_cancel`, and represents `2` as `1 + 1`.)
2. **Axiomatized Geometric Setup (`structure`):** Because Euclidean geometry is not constructed from scratch in this file, each proof encodes its geometric starting assumptions as fields in a `structure` (or hypotheses) and proves that $a^2 + b^2 = c^2$ follows purely algebraically.
3. **Explicit Equational Reasoning (`calc` + `rw`):** Every theorem uses step-by-step `calc` chains with single-rule rewrites (`rw`) and definitional equality (`rfl`), making each algebraic step transparent and machine-checked.

| Namespace | Proof Strategy | Custom Typeclass | Geometric Premise | Algebraic Mechanism |
| --- | --- | --- | --- | --- |
| `AreaDissectionProof` | Square rearrangement | `CommRing` | $(a + b)^2 = 2ab + c^2$ | Expand $(a+b)^2$ and left-cancel $2ab$ |
| `SimilarTrianglesProof` | Altitude similarity | `FieldOps` | $d + e = c$, $\frac{a}{c} = \frac{d}{a}$, $\frac{b}{c} = \frac{e}{b}$ | Clear denominators to get $a^2 + b^2 = c(d+e)$ |
| `InnerProductProof` | Orthogonal vectors | `RingWithNeg`, `InnerProductSpace` | $\langle u, v \rangle = 0$ | Expand $\langle u - v, u - v \rangle$ via bilinearity |
| `ComplexModulusProof` | Complex conjugate norm | `CommRingNeg` | $c^2 = \operatorname{Re}(z\bar{z})$ for $z = a + bi$ | Compute $(a+bi)(a-bi)$ directly |
| `DifferentialInvariantProof` | Rotational invariance | `DiffRing` | Path $(c,0) \to (a,b)$ with $xx' + yy' = 0$ | Show $\frac{d}{dt}(x^2 + y^2) = 0$, so $r^2(1) = r^2(0)$ |

---

### How Each Proof Works

#### 1. `AreaDissectionProof` (Visual Square Dissection)

* **Mathematical Idea:** Four right triangles with legs $a, b$ and hypotenuse $c$ arranged inside a square of side $a + b$ leave an inner tilted square of side $c$. Equating the outer square's area to the sum of its parts gives $(a + b)^2 = 2ab + c^2$.
* **Implementation:**
* `SquareDissection` stores `a`, `b`, `c`, and the field `area_conservation : (a + b) * (a + b) = (1 + 1) * (a * b) + c * c`.
* `expand_square_rearranged` manually applies `left_distrib`, `right_distrib`, `mul_comm`, and `add_assoc` to rewrite `(a + b) * (a + b)` into `(1 + 1) * (a * b) + (a * a + b * b)`.
* `pythagoras_by_dissection` equates both expressions for `(a + b) * (a + b)` and invokes `add_left_cancel` to strip `(1 + 1) * (a * b)` from both sides.



#### 2. `SimilarTrianglesProof` (Altitude to the Hypotenuse)

* **Mathematical Idea:** Dropping an altitude to hypotenuse $c$ splits it into segments $d$ and $e$ ($d + e = c$) and forms two smaller right triangles similar to the original, giving ratios $\frac{a}{c} = \frac{d}{a}$ and $\frac{b}{c} = \frac{e}{b}$.
* **Implementation:**
* `FieldOps` introduces division along with `div_mul_cancel : b ≠ 0 → (a / b) * b = a`.
* `AltitudeDecomposition` records the side lengths, non-zero proofs (`ha_nonzero`, `hb_nonzero`, `hc_nonzero`), `hypotenuse_split : d + e = c`, and the similarity ratios `sim_left` and `sim_right`.
* `leg_sq_eq_proj_left` and `leg_sq_eq_proj_right` multiply the ratio equations by `c * a` and `c * b` respectively, canceling divisions to derive `a * a = c * d` and `b * b = c * e`.
* `pythagoras_by_similarity` adds those two identities, factors out `c` via `← left_distrib`, and substitutes `d + e = c`.



#### 3. `InnerProductProof` (Vector Orthogonality)

* **Mathematical Idea:** For orthogonal vectors $u$ and $v$ ($\langle u, v \rangle = 0$), the squared norm of the hypotenuse vector $u - v$ expands to $\Vert{}u - v\Vert{}^2 = \Vert{}u\Vert{}^2 - \langle u, v \rangle - \langle v, u \rangle + \Vert{}v\Vert{}^2 = \Vert{}u\Vert{}^2 + \Vert{}v\Vert{}^2$.
* **Implementation:**
* `InnerProductSpace` axiomatizes symmetry (`inner_symm`), left-additivity (`inner_add_left`), and left-negation (`inner_neg_left`). Helper theorems `inner_add_right` and `inner_neg_right` derive right-linearity by flipping arguments with `inner_symm`.
* `pythagoras_inner_product` rewrites `u - v` as `u + (-v)`, expands `inner (u + (-v)) (u + (-v))` into four terms, eliminates the cross terms using `h_orth : inner u v = 0` and `h_vu : inner v u = 0`, and resolves `-(-(inner v v))` to `inner v v` via `neg_neg`.



#### 4. `ComplexModulusProof` (Complex Conjugate Product)

* **Mathematical Idea:** Encoding legs $a$ and $b$ as $z = a + bi$, multiplying by the conjugate $\bar{z} = a - bi$ yields $(a + bi)(a - bi) = (a^2 + b^2) + 0i$.
* **Implementation:**
* Defines a custom `Complex R` record (`re`, `im`) along with `Complex.mul` and `Complex.conj`.
* `complex_norm_sq_eq` proves separately that `(z * conj z).re = a * a + b * b` and `(z * conj z).im = 0`, then uses `cases h_prod : Complex.mul z (Complex.conj z)` to reconstruct the equality of the full complex record.
* `pythagoras_complex` takes the hypothesis `c * c = (z * conj z).re` and rewrites it directly with `complex_norm_sq_eq`.



#### 5. `DifferentialInvariantProof` (Calculus / Conservation Along a Circle)

* **Mathematical Idea:** As a point moves smoothly along a circular arc from $(c, 0)$ at $t = 0$ to $(a, b)$ at $t = 1$, its velocity is always perpendicular to its position vector ($x(t)x'(t) + y(t)y'(t) = 0$). Therefore, the derivative of squared distance $r^2(t) = x(t)^2 + y(t)^2$ vanishes everywhere, keeping $r^2$ constant from $t = 0$ to $t = 1$.
* **Implementation:**
* `DiffRing` axiomatizes an abstract derivative operator `deriv : (R → R) → (R → R)` with linearity (`deriv_add`), the product rule (`deriv_mul`), and a zero-derivative constancy axiom (`const_of_deriv_zero : (∀ t, deriv f t = 0) → f 1 = f 0`).
* `deriv_sq` uses `deriv_mul` to prove `(f^2)'(t) = (1 + 1) * (f t * deriv f t)`.
* `pythagoras_by_calculus` defines `rSq t := x t * x t + y t * y t`, shows `deriv rSq t = 0` using `velocity_orthogonal`, applies `const_of_deriv_zero` to obtain `rSq 1 = rSq 0`, and evaluates both endpoints to conclude `a * a + b * b = c * c`.
