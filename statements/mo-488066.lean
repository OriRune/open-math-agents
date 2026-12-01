import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Venner's quadratrix conjecture about doubling the cube

Source: https://mathoverflow.net/questions/488066, citing Nicole Venner,
*Algebraic Properties of Euclidean Geometry with Transcendental Curves*,
https://arxiv.org/abs/2303.12514, Conjecture 60.

We use the real coordinates of the perpendicular trigonometric field T₁.
This is the restricted quadratrix construction of Definition 35 and
Theorem 36, not arbitrary intersections with oblique lines.
Credit: @OriRune
-/

namespace OMA.S_mo_488066

/-- Square roots give the ordinary straightedge-and-compass extensions.
The other two clauses convert between a segment length and the point at
that signed angle on the unit circle, as in Theorem 31. -/
def PerpendicularClosed (K : Subfield ℝ) : Prop :=
  (∀ x ∈ K, 0 ≤ x → Real.sqrt x ∈ K) ∧
  (∀ t ∈ K, Real.cos t ∈ K ∧ Real.sin t ∈ K) ∧
  (∀ t : ℝ, Real.cos t ∈ K → Real.sin t ∈ K → t ∈ K)

/-- The smallest subfield with these closure properties. -/
noncomputable def perpendicularField : Subfield ℝ := sInf {K | PerpendicularClosed K}

theorem main : ¬ ∃ x : ℝ, x ∈ perpendicularField ∧ x ^ 3 = 2 := by
  sorry

end OMA.S_mo_488066
