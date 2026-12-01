import Mathlib.Data.Set.Countable

/-!
# Cocountable spaces and the 2-Markov Menger game

Source: https://mathoverflow.net/questions/492388 (Jakobian).
Game conventions: S. Clontz, *Applications of limited information strategies in Menger's game*,
Game 1.5 and Definitions 2.2 and 2.5. https://doi.org/10.14712/1213-7243.2015.201226
Credit: @OriRune

This states the proposed equivalence for an arbitrary cardinality. It does not
assert that the common property for the continuum is independent of ZFC.
-/

namespace OMA.S_mo_492388

universe u

def IsCocountableOpen {X : Type u} (U : Set X) : Prop :=
  U = ∅ ∨ Uᶜ.Countable

/-- `none` is the new point. The other points are isolated. -/
def IsLindeloficationOpen {X : Type u} (U : Set (Option X)) : Prop :=
  none ∈ U → Uᶜ.Countable

structure OpenCover {X : Type u} (isOpen : Set X → Prop) where
  sets : Set (Set X)
  open_sets : ∀ U ∈ sets, isOpen U
  covers : ⋃₀ sets = Set.univ

/-- The response is covered by a finite subcollection of the current cover. -/
def OpenCover.FiniteResponse {X : Type u} {isOpen : Set X → Prop}
    (U : OpenCover isOpen) (A : Set X) : Prop :=
  ∃ F : Set (Set X), F.Finite ∧ F ⊆ U.sets ∧ A ⊆ ⋃₀ F

def IsTwoMarkovMenger {X : Type u} (isOpen : Set X → Prop) : Prop :=
  ∃ first : OpenCover isOpen → Set X,
  ∃ step : ℕ → OpenCover isOpen → OpenCover isOpen → Set X,
    (∀ U : OpenCover isOpen, U.FiniteResponse (first U)) ∧
    (∀ (n : ℕ) (U V : OpenCover isOpen), V.FiniteResponse (step n U V)) ∧
    ∀ (U : ℕ → OpenCover isOpen) (x : X),
      x ∈ first (U 0) ∨ ∃ n : ℕ, x ∈ step n (U n) (U (n + 1))

theorem main : ∀ X : Type u,
    IsTwoMarkovMenger (IsCocountableOpen (X := X)) ↔
      IsTwoMarkovMenger (IsLindeloficationOpen (X := X)) := by
  sorry

end OMA.S_mo_492388
