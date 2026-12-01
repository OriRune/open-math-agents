import Mathlib

/-!
# Noncomputability of the maximal order of a finite group with a short presentation

Source: https://mathoverflow.net/questions/480631 (Andrei Sipoș)
Credit: @OriRune

The target is the author's suggested negative answer to the computability question. As in the
source clarification, the cost is the sum of the word lengths of the relators. Counting letters
before free reduction gives the same family of groups of cost at most `n`, since reducing each
relator preserves the presented group and cannot increase the cost. The separate Busy Beaver
growth comparison is not part of the statement.
-/

namespace OMA.S_mo_480631

/-- A relator word on `k` generators, written as a list of signed letters. -/
abbrev Word (k : ℕ) := List (Fin k × Bool)

/-- The relators as elements of the free group. Order and repetitions have no effect here. -/
def relations {k : ℕ} (rs : List (Word k)) : Set (FreeGroup (Fin k)) :=
  FreeGroup.mk '' {w | w ∈ rs}

/-- A presentation imposes that each relator is the identity. -/
abbrev GroupOf {k : ℕ} (rs : List (Word k)) := PresentedGroup (relations rs)

/-- Sum of the lengths of the relators, with each signed generator counted as one letter. -/
def presentationLength {k : ℕ} (rs : List (Word k)) : ℕ := (rs.map List.length).sum

/-- Orders of finite groups admitting some presentation within the word-length budget. -/
def finiteOrders (n : ℕ) : Set ℕ :=
  {m | ∃ (k : ℕ) (rs : List (Word k)),
    presentationLength rs ≤ n ∧ Finite (GroupOf rs) ∧ Nat.card (GroupOf rs) = m}

/-- This is a maximum: the empty presentation gives the trivial group, unused generators give
infinite groups, and at most `n` generators can occur. Empty relators can be discarded, leaving
only finitely many lists of words of total length at most `n` on any fixed set of `k ≤ n`
generators. -/
noncomputable def maxFiniteOrder (n : ℕ) : ℕ := sSup (finiteOrders n)

theorem main : ¬ Computable maxFiniteOrder := by
  sorry

end OMA.S_mo_480631
