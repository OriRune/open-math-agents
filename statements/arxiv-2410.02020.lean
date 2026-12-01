import Mathlib

/-!
# Alternating multisoliton chains for a wormhole wave map

Source: https://arxiv.org/abs/2410.02020 (Bizoń, Jendrej, and Maliborski),
Equations (6), (7), (9), (12), (18), and (28).
Credit: @OriRune

We formalize the conjecture in the equivariance `k = 2` used for the
quantitative predictions in Sections 3 and 4. The profile error in (12),
whose norm is not specified in the paper, is read as uniform in space. The
sign of (12b) is kept as printed (multiplying the entire wave by `-1` has no
effect on the existence question). In the growth law we convert the time
of the effective ODE back to the time of Equation (6).
-/

namespace OMA.S_arxiv_2410_02020

open Filter MeasureTheory
open scoped Topology

noncomputable def kink (x : ℝ) : ℝ := 2 * Real.arctan (Real.exp (2 * x))

noncomputable def spatialDeriv (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (u t) x

noncomputable def timeDeriv (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u s x) t

/-- Equation (6) at `k = 2`, with finite energy as in Equation (7). -/
def IsWave (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) {p | 0 < p.1} ∧
    ∀ t > 0,
      (∀ x, Real.cosh x ^ 2 * deriv (fun s => timeDeriv u s x) t =
        deriv (spatialDeriv u t) x - 2 * Real.sin (2 * u t x)) ∧
      Integrable (fun x => Real.cosh x ^ 2 * timeDeriv u t x ^ 2 +
        spatialDeriv u t x ^ 2 + 4 * Real.sin (u t x) ^ 2) volume

/-- Eq. (12) at `J` outer pairs of kinks or antikinks. For the odd chain
there is also the fixed kink at the origin. Indices here start at zero. -/
noncomputable def profile {J : ℕ} (odd : Bool) (c : Fin J → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (if odd then kink x else 0) +
    ∑ i : Fin J, (-1 : ℝ) ^ (i.val + 1) *
      (kink (x + c i t) + (if odd then 1 else -1) * kink (x - c i t))

noncomputable def exponent (J : ℕ) (odd : Bool) (i : Fin J) : ℝ :=
  if odd then ((i.val : ℝ) + 1) / ((J : ℝ) + 1)
  else (2 * (i.val : ℝ) + 1) / (2 * (J : ℝ) + 1)

/-- The growth constants of (18) and (28) multiplied by the conversion
factor `8 / √π` between the ODE and PDE times. -/
noncomputable def growthConstant (J : ℕ) (odd : Bool) : ℝ :=
  (8 / Real.sqrt Real.pi) *
    (if odd then ((J : ℝ) + 1) / Real.sqrt J
      else (2 * (J : ℝ) + 1) / Real.sqrt (4 * (J : ℝ) - 2))

/-- After each time slice, the two spatial ends remain in the sectors of
the profile. The right end of an odd chain is `(-1)^J π`. -/
def HasProfileEnds (J : ℕ) (odd : Bool) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, Tendsto (u t) atBot (𝓝 0) ∧
    Tendsto (u t) atTop (𝓝 (if odd then (-1 : ℝ) ^ J * Real.pi else 0))

/-- The conjectured solutions of (6) for every length `2J` or `2J+1`,
where `J ≥ 1`, including the power laws for the expanding radii. -/
theorem main : ∀ J : ℕ, 1 ≤ J → ∀ odd : Bool,
    ∃ (u : ℝ → ℝ → ℝ) (c : Fin J → ℝ → ℝ),
      IsWave u ∧ HasProfileEnds J odd u ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ x,
        |u t x - profile odd c t x| < ε) ∧
      ∀ i, ContDiffOn ℝ 1 (c i) (Set.Ioi 0) ∧
        Tendsto (fun t : ℝ => Real.exp (c i t) /
          (growthConstant J odd * t) ^ exponent J odd i) atTop (𝓝 1) ∧
        Tendsto (deriv (fun t : ℝ => Real.exp (c i t))) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2410_02020
