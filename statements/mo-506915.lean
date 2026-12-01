import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite generation of the Green ring of a finite group scheme

Source: https://mathoverflow.net/questions/506915. We represent a finite
group scheme by its finite-dimensional commutative coordinate Hopf algebra.
The Green ring here is the split Grothendieck ring: relations come from
direct sums, not all short exact sequences.
Credit: @OriRune
-/

namespace OMA.S_mo_506915

open scoped BigOperators TensorProduct

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

/-- A matrix of a finite-dimensional coordinate comodule in a chosen basis. -/
structure Rep where
  dim : ℕ
  coeff : Matrix (Fin dim) (Fin dim) H
  coassociative : ∀ i j, Coalgebra.comul (R := k) (coeff i j) =
    ∑ l, (coeff i l) ⊗ₜ[k] (coeff l j)
  counital : ∀ i j, Coalgebra.counit (R := k) (coeff i j) = if i = j then 1 else 0

variable {k H}

/-- A linear change of coordinates that intertwines the two coactions. -/
def Isomorphic (r s : Rep k H) : Prop :=
  ∃ (u : Matrix (Fin s.dim) (Fin r.dim) k)
    (v : Matrix (Fin r.dim) (Fin s.dim) k),
    u * v = 1 ∧ v * u = 1 ∧
    ∀ i j, (∑ l, s.coeff i l * algebraMap k H (u l j)) =
      ∑ l, algebraMap k H (u i l) * r.coeff l j

/-- The representation `t` is a direct sum in a basis divided into two blocks. -/
def SumModel (r s t : Rep k H) : Prop :=
  ∃ e : Fin t.dim ≃ Fin r.dim ⊕ Fin s.dim,
    ∀ i j, t.coeff i j =
      match e i, e j with
      | .inl a, .inl b => r.coeff a b
      | .inr a, .inr b => s.coeff a b
      | _, _ => 0

/-- The representation `t` is a tensor product in the corresponding product basis. -/
def TensorModel (r s t : Rep k H) : Prop :=
  ∃ e : Fin t.dim ≃ Fin r.dim × Fin s.dim,
    ∀ i j, t.coeff i j = r.coeff (e i).1 (e j).1 * s.coeff (e i).2 (e j).2

def Indecomposable (t : Rep k H) : Prop :=
  0 < t.dim ∧ ¬ ∃ r s z : Rep k H, 0 < r.dim ∧ 0 < s.dim ∧
    SumModel r s z ∧ Isomorphic z t

/-- There are only finitely many isomorphism classes of nonzero
indecomposable representations. -/
def finiteRepresentationType : Prop :=
  ∃ representatives : Finset (Rep k H),
    ∀ t : Rep k H, Indecomposable t →
      ∃ s ∈ representatives, Isomorphic s t

abbrev RepPolynomial (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] :=
  MvPolynomial (Rep k H) ℤ

/-- The ring presentation imposes change of basis, direct sum, and tensor
product relations, along with the zero and unit relations. -/
def greenRelations : Set (RepPolynomial k H) :=
  {p | (∃ r s : Rep k H, Isomorphic r s ∧ p = MvPolynomial.X r - MvPolynomial.X s) ∨
    (∃ r s t : Rep k H, SumModel r s t ∧
      p = MvPolynomial.X t - (MvPolynomial.X r + MvPolynomial.X s)) ∨
    (∃ r s t : Rep k H, TensorModel r s t ∧
      p = MvPolynomial.X t - MvPolynomial.X r * MvPolynomial.X s) ∨
    (∃ r : Rep k H, r.dim = 0 ∧ p = MvPolynomial.X r) ∨
    (∃ r : Rep k H, r.dim = 1 ∧ (∀ i j, r.coeff i j = 1) ∧ p = MvPolynomial.X r - 1)}

abbrev GreenRing (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] :=
  RepPolynomial k H ⧸ Ideal.span (greenRelations (k := k) (H := H))

theorem main : ∀ (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]
    [FiniteDimensional k H], Algebra.FiniteType ℤ (GreenRing k H) ↔
      finiteRepresentationType (k := k) (H := H) := by
  sorry

end OMA.S_mo_506915
