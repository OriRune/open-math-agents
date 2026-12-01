import Mathlib

/-!
# Exactness of the rank-two free Burnside groups

Source: https://mathoverflow.net/questions/490824 (Onur Oktay)
Credit: @OriRune

This states the affirmative answer to the first question. We read "large odd" as
"all sufficiently large odd exponents", the range used in the cited discussion
following Theorem 1.7 of Breuillard, Kalantar, Kennedy and Ozawa
(https://doi.org/10.1007/s10240-017-0091-2).
-/

namespace OMA.S_mo_490824

open scoped ComplexOrder

/-- The free group on two generators with all `n`th powers killed. -/
abbrev Burnside (n : ℕ) :=
  FreeGroup (Fin 2) ⧸ Subgroup.normalClosure (Set.range fun w : FreeGroup (Fin 2) => w ^ n)

/-- Ozawa's kernel criterion, equivalent to exactness of the reduced group C*-algebra
for a discrete group (Theorem 3(ii), https://arxiv.org/abs/math/0002185).
`Matrix.PosSemidef` tests the quadratic form on vectors of finite support. -/
def IsExactDiscreteGroup (G : Type*) [Group G] : Prop :=
  ∀ (E : Finset G) (ε : ℝ), 0 < ε →
    ∃ (F : Finset G) (k : G → G → ℂ),
      (Matrix.of k).PosSemidef ∧
      (∀ s t, s * t⁻¹ ∉ F → k s t = 0) ∧
      (∀ s t, s * t⁻¹ ∈ E → ‖1 - k s t‖ < ε)

theorem main : ∃ N : ℕ, ∀ n ≥ N, Odd n → IsExactDiscreteGroup (Burnside n) := by
  sorry

end OMA.S_mo_490824
