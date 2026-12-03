import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.ENNReal.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Mahler's Problem 1 on unbounded irreducible star bodies

Source: https://mathoverflow.net/questions/486532 (JBuck).
Original problem: K. Mahler, *Lattice points in n-dimensional star bodies II*,
first communication (1946), §3, Problem 1, p. 338.
https://dwc.knaw.nl/DL/publications/PU00018132.pdf
Credit: @OriRune

Mahler predicts that no unbounded irreducible star body of finite type exists.
As in his §2, the reduction is to a proper star subbody of the same critical
determinant. The subbody is not required to be bounded.
The gauge can vanish along a nonzero direction, as in Mahler's Part I, §4.
-/

namespace OMA.S_mo_486532

open scoped ENNReal

abbrev Point (n : ℕ) := Fin n → ℝ

/-- The closed unit sublevel set of a continuous nonnegative absolute-homogeneous gauge. -/
def IsStarBody {n : ℕ} (K : Set (Point n)) : Prop :=
  ∃ f : Point n → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∃ x, 0 < f x) ∧
    (∀ (t : ℝ) (x : Point n), f (t • x) = |t| * f x) ∧ K = {x | f x ≤ 1}

/-- The columns of `A` are a lattice basis. Boundary points are allowed. -/
def IsAdmissible {n : ℕ} (K : Set (Point n)) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.det ≠ 0 ∧ ∀ z : Fin n → ℤ, z ≠ 0 → A.mulVec (fun i => (z i : ℝ)) ∉ interior K

/-- The critical determinant is infinite if there is no admissible lattice. -/
noncomputable def criticalDeterminant {n : ℕ} (K : Set (Point n)) : ℝ≥0∞ :=
  sInf {d | ∃ A, IsAdmissible K A ∧ d = ENNReal.ofReal |A.det|}

theorem main : ∀ (n : ℕ) (K : Set (Point n)), 0 < n → IsStarBody K →
    (∃ A, IsAdmissible K A) → ¬ Bornology.IsBounded K →
    ∃ H : Set (Point n), IsStarBody H ∧ H ⊂ K ∧ criticalDeterminant H = criticalDeterminant K := by
  sorry

end OMA.S_mo_486532
