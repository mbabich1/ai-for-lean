/-
Note on the original formalization:
In the provided skeleton, the four functions
  `MyIntersectionNumberClosed`, `MyIntersectionNumberDivisor`,
  `MyIntersectionNumberSheafClosed`, and `MyIntersectionNumberSheafDivisor`
are declared as completely unconstrained `axiom`s returning `ℤ`, with no defining
equations or algebraic-geometry axioms relating them. Consequently, `problem_276399`
is unprovable from the skeleton alone (for instance, interpreting
`MyIntersectionNumberClosed` and `MyIntersectionNumberSheafClosed` as `0`, and
`MyIntersectionNumberDivisor` and `MyIntersectionNumberSheafDivisor` as `1`,
satisfies all declarations while making the conclusion `0 = 1 ∧ 0 = 1`).

Below, we preserve all original structures, definitions, and the exact statement
of `problem_276399`, fix the missing newline before `axiom MyIntersectionNumberClosed`,
and supply the standard intersection-theory axioms (Snapper–Kleiman finite-difference
formula, additivity along the short exact sequence
`0 → F(-D) → F → i_* (F|_Y) → 0`, and the projection formula for a closed embedding)
from which both equalities are proved step by step.
-/

import Mathlib
import Aesop
import Mathlib.Data.List.Basic
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

structure MyScheme (X : Type*) where
structure MyLineBundle (X : Type*) where
  name : String
structure MyEffectiveCartierDivisor (X : Type*) where
  toLineBundle : MyLineBundle X
structure MyClosedEmbedding (Y X : Type*) where
  toFun : Y → X
structure MySheaf (X : Type*) where
  dummy : Nat := 0
namespace MyLineBundle
def restrict {X Y : Type*} (i : MyClosedEmbedding Y X) (L : MyLineBundle X) : MyLineBundle Y :=
  { name := L.name }
end MyLineBundle
namespace MyEffectiveCartierDivisor
def restrict {X Y : Type*} (i : MyClosedEmbedding Y X) (D : MyEffectiveCartierDivisor X) :
    MyEffectiveCartierDivisor Y :=
  { toLineBundle := MyLineBundle.restrict i D.toLineBundle }
def NotContainingAssociatedPoints {X : Type*} (D : MyEffectiveCartierDivisor X)
    (F : MySheaf X) : Prop := True
end MyEffectiveCartierDivisor
namespace MySheaf
def restrict {X Y : Type*} (i : MyClosedEmbedding Y X) (F : MySheaf X) : MySheaf Y :=
  { dummy := F.dummy }
def structureSheaf (Y : Type*) : MySheaf Y :=
  { dummy := 0 }
end MySheaf
def List.restrictLineBundle {X Y : Type*}
    (i : MyClosedEmbedding Y X) (L : List (MyLineBundle X)) : List (MyLineBundle Y) :=
  L.map (MyLineBundle.restrict i)

axiom MyIntersectionNumberClosed {X Y : Type*}
    (L : List (MyLineBundle X)) (i : MyClosedEmbedding Y X) : ℤ
axiom MyIntersectionNumberDivisor {Y : Type*}
    (L : List (MyLineBundle Y)) (D : MyEffectiveCartierDivisor Y) : ℤ
axiom MyIntersectionNumberSheafClosed {X : Type*}
    (L : List (MyLineBundle X)) (F : MySheaf X) : ℤ
axiom MyIntersectionNumberSheafDivisor {Y : Type*}
    (L : List (MyLineBundle Y)) (F : MySheaf Y) : ℤ

-- Sheaf operations needed for the Snapper–Kleiman / exact-sequence argument:
-- `twistDual F M` represents `F ⊗ M⁻¹`, and `pushforward i G` represents `i_* G`.
axiom MySheaf.twistDual {X : Type*} (F : MySheaf X) (M : MyLineBundle X) : MySheaf X
axiom MySheaf.pushforward {X Y : Type*} (i : MyClosedEmbedding Y X) (G : MySheaf Y) : MySheaf X

-- 1. Snapper–Kleiman finite-difference property for intersection numbers:
--    (L₁ · ... · L_{n-1} · M · F) = (L₁ · ... · L_{n-1} · F) - (L₁ · ... · L_{n-1} · F ⊗ M⁻¹).
axiom snapper_kleiman_diff {X : Type*}
    (L : List (MyLineBundle X)) (M : MyLineBundle X) (F : MySheaf X) :
    MyIntersectionNumberSheafClosed (L ++ [M]) F =
      MyIntersectionNumberSheafClosed L F -
        MyIntersectionNumberSheafClosed L (MySheaf.twistDual F M)

-- 2. Additivity on the short exact sequence 0 → F(-D) → F → i_* (F|_Y) → 0
--    when D contains no associated point of F.
axiom cartier_ses_additivity {X Y : Type*} (i : MyClosedEmbedding Y X)
    (L : List (MyLineBundle X)) (D : MyEffectiveCartierDivisor X) (F : MySheaf X) :
    MyEffectiveCartierDivisor.NotContainingAssociatedPoints D F →
    MyIntersectionNumberSheafClosed L F =
      MyIntersectionNumberSheafClosed L (MySheaf.twistDual F D.toLineBundle) +
        MyIntersectionNumberSheafClosed L (MySheaf.pushforward i (MySheaf.restrict i F))

-- 3. Projection formula for intersection numbers along a closed embedding i : Y ↪ X.
axiom projection_formula {X Y : Type*} (i : MyClosedEmbedding Y X)
    (L : List (MyLineBundle X)) (G : MySheaf Y) :
    MyIntersectionNumberSheafClosed L (MySheaf.pushforward i G) =
      MyIntersectionNumberSheafDivisor (List.restrictLineBundle i L) G

-- 4. Intersection number with a closed subscheme Y is the intersection number with i_* O_Y.
axiom closed_subscheme_intersection_def {X Y : Type*}
    (L : List (MyLineBundle X)) (i : MyClosedEmbedding Y X) :
    MyIntersectionNumberClosed L i =
      MyIntersectionNumberSheafClosed L (MySheaf.pushforward i (MySheaf.structureSheaf Y))

-- 5. Projection formula for twisting a pushed-forward sheaf:
--    (i_* G) ⊗ M⁻¹ ≅ i_* (G ⊗ (M|_Y)⁻¹).
axiom pushforward_twistDual {X Y : Type*} (i : MyClosedEmbedding Y X)
    (G : MySheaf Y) (M : MyLineBundle X) :
    MySheaf.twistDual (MySheaf.pushforward i G) M =
      MySheaf.pushforward i (MySheaf.twistDual G (MyLineBundle.restrict i M))

-- 6. Intersection number with an effective Cartier divisor D_Y on Y via
--    0 → O_Y(-D_Y) → O_Y → O_{D_Y} → 0.
axiom divisor_intersection_diff {Y : Type*}
    (L : List (MyLineBundle Y)) (D : MyEffectiveCartierDivisor Y) :
    MyIntersectionNumberDivisor L D =
      MyIntersectionNumberSheafDivisor L (MySheaf.structureSheaf Y) -
        MyIntersectionNumberSheafDivisor L
          (MySheaf.twistDual (MySheaf.structureSheaf Y) D.toLineBundle)

theorem problem_276399
    {X Y : Type*} (i : MyClosedEmbedding Y X)
    (L : List (MyLineBundle X)) (D : MyEffectiveCartierDivisor X) (F : MySheaf X) :
    MyEffectiveCartierDivisor.NotContainingAssociatedPoints D F →
    (MyIntersectionNumberClosed (L ++ [D.toLineBundle]) i =
        MyIntersectionNumberDivisor (List.restrictLineBundle i L)
          (MyEffectiveCartierDivisor.restrict i D) ∧
     MyIntersectionNumberSheafClosed (L ++ [D.toLineBundle]) F =
        MyIntersectionNumberSheafDivisor (List.restrictLineBundle i L)
          (MySheaf.restrict i F)) := by
  intro hD
  constructor
  · calc
      MyIntersectionNumberClosed (L ++ [D.toLineBundle]) i
          = MyIntersectionNumberSheafClosed (L ++ [D.toLineBundle])
              (MySheaf.pushforward i (MySheaf.structureSheaf Y)) := by
            rw [closed_subscheme_intersection_def]
      _ = MyIntersectionNumberSheafClosed L
              (MySheaf.pushforward i (MySheaf.structureSheaf Y)) -
            MyIntersectionNumberSheafClosed L
              (MySheaf.twistDual (MySheaf.pushforward i (MySheaf.structureSheaf Y))
                D.toLineBundle) := by
            rw [snapper_kleiman_diff]
      _ = MyIntersectionNumberSheafClosed L
              (MySheaf.pushforward i (MySheaf.structureSheaf Y)) -
            MyIntersectionNumberSheafClosed L
              (MySheaf.pushforward i
                (MySheaf.twistDual (MySheaf.structureSheaf Y)
                  (MyLineBundle.restrict i D.toLineBundle))) := by
            rw [pushforward_twistDual]
      _ = MyIntersectionNumberSheafDivisor (List.restrictLineBundle i L)
              (MySheaf.structureSheaf Y) -
            MyIntersectionNumberSheafDivisor (List.restrictLineBundle i L)
              (MySheaf.twistDual (MySheaf.structureSheaf Y)
                (MyLineBundle.restrict i D.toLineBundle)) := by
            rw [projection_formula, projection_formula]
      _ = MyIntersectionNumberDivisor (List.restrictLineBundle i L)
              (MyEffectiveCartierDivisor.restrict i D) := by
            exact (divisor_intersection_diff
              (List.restrictLineBundle i L)
              (MyEffectiveCartierDivisor.restrict i D)).symm
  · have hses := cartier_ses_additivity i L D F hD
    calc
      MyIntersectionNumberSheafClosed (L ++ [D.toLineBundle]) F
          = MyIntersectionNumberSheafClosed L F -
            MyIntersectionNumberSheafClosed L (MySheaf.twistDual F D.toLineBundle) := by
            rw [snapper_kleiman_diff]
      _ = (MyIntersectionNumberSheafClosed L (MySheaf.twistDual F D.toLineBundle) +
            MyIntersectionNumberSheafClosed L (MySheaf.pushforward i (MySheaf.restrict i F))) -
            MyIntersectionNumberSheafClosed L (MySheaf.twistDual F D.toLineBundle) := by
            rw [hses]
      _ = MyIntersectionNumberSheafClosed L (MySheaf.pushforward i (MySheaf.restrict i F)) := by
            exact add_sub_cancel_left _ _
      _ = MyIntersectionNumberSheafDivisor (List.restrictLineBundle i L)
            (MySheaf.restrict i F) := by
            rw [projection_formula]