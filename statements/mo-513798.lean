import Mathlib

/-!
# Maximum number of sides of a simple polygon supported by n lines

Source: https://mathoverflow.net/questions/513798 (Johnathan Will, CC BY-SA 4.0).
Credit: @OriRune

We state the extremal question for the simple (genus-zero) version explicitly
asked at the end of the post. Unlike the crossing-allowed examples also
discussed there, nonadjacent sides of a simple polygon must be disjoint.
The arrangement is chosen along with the polygon, not prescribed in advance.
Several nonadjacent sides may lie on the same supporting line.
-/

namespace OMA.S_mo_513798

abbrev Point := ℝ × ℝ

/-- A line is a set, so different parameterizations do not count as different lines. -/
def IsLine (L : Set Point) : Prop :=
  ∃ p d : Point, d ≠ 0 ∧ L = Set.range (fun t : ℝ => p + t • d)

def next {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def side {k : ℕ} (v : Fin k → Point) (i : Fin k) : Set Point :=
  segment ℝ (v i) (v (next i))

/-- A simple `k`-gon has exactly `n` different supporting lines. Consecutive
sides must have different supporting lines, excluding flat corners. -/
def HasSimplePolygon (n k : ℕ) : Prop :=
  3 ≤ k ∧
    ∃ (v : Fin k → Point) (L : Fin n → Set Point) (lineOf : Fin k → Fin n),
      Function.Injective v ∧ Function.Injective L ∧ Function.Surjective lineOf ∧
      (∀ a, IsLine (L a)) ∧
      (∀ i, side v i ⊆ L (lineOf i) ∧ lineOf i ≠ lineOf (next i)) ∧
      (∀ i, side v i ∩ side v (next i) = {v (next i)}) ∧
      ∀ i j, i ≠ j → next i ≠ j → next j ≠ i → Disjoint (side v i) (side v j)

/-- The maximum side count is the Eulerian-trail bound from the question. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    IsGreatest {k : ℕ | HasSimplePolygon n k} (n * ((n - 1) / 2)) := by
  sorry

end OMA.S_mo_513798
