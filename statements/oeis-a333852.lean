import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-!
# Singer's count of reduced perfect difference sets

Source: https://oeis.org/A333852, with the count given in https://oeis.org/A335866.
Original conjecture: J. Singer, *A Theorem in Finite Projective Geometry and Some
Applications to Number Theory* (1938), p. 383. https://doi.org/10.1090/S0002-9947-1938-1501951-4
Credit: @OriRune

The ordered pair realizing difference 1 is unique. Translating its second entry
to 0 yields the unique representative containing 0 and 1. The count is of
translation classes, without identifying classes related by multiplication by a unit.
-/

namespace OMA.S_oeis_a333852

def modulus (q : ℕ) : ℕ := q ^ 2 + q + 1

def IsRepresentative (q : ℕ) (D : Finset (ZMod (modulus q))) : Prop :=
  D.card = q + 1 ∧ 0 ∈ D ∧ 1 ∈ D ∧
    ∀ r : ZMod (modulus q), r ≠ 0 →
      ∃! ab : ZMod (modulus q) × ZMod (modulus q),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = r

noncomputable def representativeCount (q : ℕ) : ℕ :=
  Set.ncard {D : Finset (ZMod (modulus q)) | IsRepresentative q D}

/-- The conjectural formula for prime powers `p ^ e > 1`, with the denominator cleared. -/
theorem main : ∀ p e : ℕ, p.Prime → 0 < e →
    3 * e * representativeCount (p ^ e) = Nat.totient (modulus (p ^ e)) := by
  sorry

end OMA.S_oeis_a333852
