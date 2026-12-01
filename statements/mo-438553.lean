import Mathlib

/-!
# The normalized spectral gap of the generalized Rubik's-cube walk

Source: https://mathoverflow.net/questions/438553 (Mark S).
For the slice-turn convention, see Demaine–Eisenstat–Rudoy, STACS 2018, §1.1,
https://doi.org/10.4230/LIPIcs.STACS.2018.24.
Credit: @OriRune

We state the proposed vanishing of the gap, not a sharp rate or a mixing-time
bound. Since the source takes the top eigenvalue to be 1, the operator is the
normalized adjacency operator. We take every single layer about each coordinate
axis, and the quarter, half and inverse quarter turns of that layer. The Cayley
group acts on individually labeled surface stickers in a fixed frame.
-/

namespace OMA.S_mo_438553

open scoped BigOperators Topology

abbrev Axis := Fin 3

/-- `n` indexes a cube of side length `n + 2`. A face normal has an axis and a sign. -/
abbrev RawSticker (n : ℕ) := (Axis → Fin (n + 2)) × (Axis × Bool)

abbrev Sticker (n : ℕ) :=
  {s : RawSticker n // s.1 s.2.1 = if s.2.2 then Fin.last (n + 1) else 0}

/-- Rotation about axis `i` in the layer at coordinate `k`. -/
def rawQuarterTurn {n : ℕ} (i : Axis) (k : Fin (n + 2)) (s : RawSticker n) : RawSticker n :=
  if s.1 i = k then
    (fun j => if j = i + 1 then (s.1 (i + 2)).rev else if j = i + 2 then s.1 (i + 1) else s.1 j,
      if s.2.1 = i + 1 then (i + 2, s.2.2)
      else if s.2.1 = i + 2 then (i + 1, !s.2.2) else s.2)
  else s

def IsQuarterTurn {n : ℕ} (i : Axis) (k : Fin (n + 2)) (p : Equiv.Perm (Sticker n)) : Prop :=
  ∀ s : Sticker n, (p s).val = rawQuarterTurn i k s.val

def turns (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {g | ∃ (i : Axis) (k : Fin (n + 2)) (p : Equiv.Perm (Sticker n)),
    IsQuarterTurn i k p ∧ (g = p ∨ g = p ^ 2 ∨ g = p ^ 3)}

abbrev CubeGroup (n : ℕ) := ↥(Subgroup.closure (turns n))

noncomputable def turnSet (n : ℕ) : Finset (CubeGroup n) := by
  classical
  letI := Fintype.ofFinite (CubeGroup n)
  exact Finset.univ.filter fun g => g.val ∈ turns n

/-- Rayleigh quotient for `1` minus the normalized adjacency, on the unit sphere
orthogonal to constants. The edge sum is over directed Cayley edges. -/
noncomputable def spectralGap (n : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite (CubeGroup n)
  exact sInf {r : ℝ | ∃ f : CubeGroup n → ℝ,
    (∑ g, f g) = 0 ∧ (∑ g, (f g) ^ 2) = 1 ∧
      r = (∑ g, ∑ s ∈ turnSet n, (f (g * s) - f g) ^ 2) / (2 * (turnSet n).card)}

theorem main : Filter.Tendsto spectralGap Filter.atTop (𝓝 0) := by
  sorry

end OMA.S_mo_438553
