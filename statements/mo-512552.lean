import Mathlib

/-!
# Two values for the limiting density of normal subgroups in an infinite group

Source: https://mathoverflow.net/questions/512552 (Millie)
Credit: @OriRune

This formalizes the two explicit irrational-value questions, `√2 / 2` and `1 / π`, allowing
separate witness groups. The density counts actual subgroups, not conjugacy classes. We require
finitely many subgroups up to each finite index bound so that these are ordinary numerical
ratios. Neither finite generation nor residual finiteness is imposed.
-/

namespace OMA.S_mo_512552

open Filter
open scoped Topology

/-- The subgroups of finite index at most `k`. `FiniteIndex` excludes infinite-index subgroups,
whose natural-number `index` in Mathlib is zero. -/
def boundedSubgroups (G : Type*) [Group G] (k : ℕ) : Set (Subgroup G) :=
  {H | H.FiniteIndex ∧ H.index ≤ k}

/-- The normal subgroups in the same finite-index range. -/
def boundedNormalSubgroups (G : Type*) [Group G] (k : ℕ) : Set (Subgroup G) :=
  {H | H ∈ boundedSubgroups G k ∧ H.Normal}

/-- The quotient `Nₖ(G) / Sₖ(G)` in the source. The denominator is positive for `k ≥ 1`
when the counts are finite, since the whole group is counted. -/
noncomputable def normalProportion (G : Type*) [Group G] (k : ℕ) : ℝ :=
  ((boundedNormalSubgroups G k).ncard : ℝ) / ((boundedSubgroups G k).ncard : ℝ)

/-- Realization of an actual limit, with finite subgroup counts for each finite bound. -/
def Attainable (r : ℝ) : Prop :=
  ∃ (G : Type) (g : Group G),
    letI := g
    Infinite G ∧ (∀ k : ℕ, (boundedSubgroups G k).Finite) ∧
      Tendsto (normalProportion G) atTop (𝓝 r)

theorem main : Attainable (Real.sqrt 2 / 2) ∧ Attainable (1 / Real.pi) := by
  sorry

end OMA.S_mo_512552
