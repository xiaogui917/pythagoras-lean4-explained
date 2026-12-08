import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

open scoped InnerProductSpace RealInnerProductSpace

/-- **Pythagoras for vectors.**

In any real inner product space, if two vectors `u` and `v` are perpendicular
(their inner product is zero), then the squared length of their sum is the sum
of their squared lengths.

Geometrically: place `u` and `v` tail to tail with a right angle between them.
The vector `u + v` is the hypotenuse of the right triangle they span, so this
says: hypotenuse squared = leg squared + leg squared. -/
theorem pythagoras_vectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  -- Step 1: a squared length is the inner product of the vector with itself.
  have step1 : ‖u + v‖ ^ 2 = ⟪u + v, u + v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
  -- Step 2: expand the inner product of a sum with a sum into four pieces.
  -- This is the same "FOIL" expansion as (a + b) * (a + b) in school algebra.
  have step2 : ⟪u + v, u + v⟫_ℝ
      = ⟪u, u⟫_ℝ + ⟪u, v⟫_ℝ + ⟪v, u⟫_ℝ + ⟪v, v⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    ring
  -- Step 3: the two cross terms are both zero, because perpendicularity is
  -- symmetric: if u is perpendicular to v, then v is perpendicular to u.
  have step3 : ⟪v, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h
  -- Step 4: substitute everything and turn the two surviving self inner
  -- products back into squared lengths.
  rw [step1, step2, h, step3, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- **Pythagoras in coordinates.**

A right triangle with the right angle at `A = (ax, ay)` and the other two
corners at `B = (bx, byy)` and `C = (cx, cy)`. The hypothesis `h` says the two
legs `AB` and `AC` are perpendicular: their dot product is zero. The conclusion
says the squared distance from `B` to `C` (the hypotenuse) equals the sum of
the squared lengths of the two legs.

This proof is pure algebra: expand every square, watch the cross terms collect
into exactly twice the dot product from the hypothesis, then use the
hypothesis to make them vanish. -/
theorem pythagoras_coordinates (ax ay bx byy cx cy : ℝ)
    (h : (bx - ax) * (cx - ax) + (byy - ay) * (cy - ay) = 0) :
    (bx - cx) ^ 2 + (byy - cy) ^ 2
      = ((bx - ax) ^ 2 + (byy - ay) ^ 2) + ((cx - ax) ^ 2 + (cy - ay) ^ 2) := by
  -- Expand the hypotenuse square and regroup. The identity below is true for
  -- any six numbers; `ring` checks it by normalizing both sides.
  have expand : (bx - cx) ^ 2 + (byy - cy) ^ 2
      = ((bx - ax) ^ 2 + (byy - ay) ^ 2) + ((cx - ax) ^ 2 + (cy - ay) ^ 2)
        - 2 * ((bx - ax) * (cx - ax) + (byy - ay) * (cy - ay)) := by
    ring
  -- The subtracted term is twice the dot product of the legs. The right angle
  -- hypothesis says that dot product is zero, so the correction disappears.
  rw [expand, h]
  ring

/-- **Pythagoras in the Euclidean plane.**

For points `A`, `B`, `C` in the plane, if the segments `AB` and `AC` meet at a
right angle at `A`, then `dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2`.

This is the statement most people meet in school. It follows from the vector
version: the hypotenuse vector `B - C` is the difference of the two leg
vectors, and flipping the sign of one leg does not change its length or its
perpendicularity to the other leg. -/
theorem pythagoras_euclidean (A B C : EuclideanSpace ℝ (Fin 2))
    (h : ⟪B - A, C - A⟫_ℝ = 0) :
    dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2 := by
  -- Distance between points is the length of the displacement vector.
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  -- The hypotenuse displacement is the difference of the two leg displacements.
  have hBC : B - C = (B - A) + (-(C - A)) := by abel
  -- The negated leg is still perpendicular to the first leg.
  have hperp : ⟪B - A, -(C - A)⟫_ℝ = 0 := by
    rw [inner_neg_right, h, neg_zero]
  rw [hBC, pythagoras_vectors _ _ hperp, norm_neg, norm_sub_rev A B, norm_sub_rev A C]

/-- A sanity check with the classic 3-4-5 triangle: the numbers really do fit
the pattern the theorems describe. -/
example : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num

-- These two commands ask Lean to list every axiom the proofs depend on.
-- The output shows only Lean's three standard axioms (propext, Classical.choice
-- and Quot.sound). In particular there is no `sorryAx`, which is what an
-- unfinished proof would leave behind.
#print axioms pythagoras_vectors
#print axioms pythagoras_coordinates
#print axioms pythagoras_euclidean
