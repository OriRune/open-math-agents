import Mathlib

/-!
# Is the nonzero multiplicative monoid of a group ring amenable?

Source: https://mathoverflow.net/questions/386507 (ARG, Question 2)
Credit: @OriRune

The question asks for a finitely generated, torsion-free, nonabelian amenable group `G` and
some finite field `K` such that `K[G]` has no zero divisors and its nonzero elements admit a
left- or right-invariant mean under multiplication. Here groups and monoids are discrete.

An invariant mean is presented as a nonnegative, normalized, finitely additive function on
all subsets, invariant under inverse images of the specified translations. This is the set
form of the source's mean on bounded real functions: restrict a mean to indicators in one
direction, and integrate finite-valued functions and extend uniformly in the other.
-/

namespace OMA.S_mo_386507

open Set

/-- Invariance uses the inverse image under translation, not its image. -/
def HasInvariantMean {M : Type*} (translate : M → M → M) : Prop :=
  ∃ μ : Set M → ℝ,
    μ ∅ = 0 ∧ μ univ = 1 ∧
    (∀ s, 0 ≤ μ s) ∧
    (∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
    ∀ a s, μ (translate a ⁻¹' s) = μ s

/-- The multiplicative domain of the amenability question excludes the absorbing zero. -/
def Nonzero (R : Type*) [Zero R] := {x : R // x ≠ 0}

def nonzeroMul {R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    (a b : Nonzero R) : Nonzero R :=
  ⟨a.val * b.val, mul_ne_zero a.property b.property⟩

/-- No-zero-divisors and amenability of the nonzero elements for at least one side. -/
def HasAmenableNonzeroProducts (R : Type*) [MulZeroClass R] : Prop :=
  ∃ h : NoZeroDivisors R,
    letI := h
    HasInvariantMean (nonzeroMul (R := R)) ∨
      HasInvariantMean (fun a x : Nonzero R => nonzeroMul x a)

/-- The target is the existential question over all finite fields, not just `𝔽₂`. -/
theorem main :
    ∃ (G : Type) (g : Group G) (K : Type) (k : Field K),
      letI := g
      letI := k
      Finite K ∧
      (∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤) ∧
      (∀ x : G, IsOfFinOrder x → x = 1) ∧
      (∃ x y : G, x * y ≠ y * x) ∧
      HasInvariantMean (fun a x : G => a * x) ∧
      HasAmenableNonzeroProducts (MonoidAlgebra K G) := by
  sorry

end OMA.S_mo_386507
