import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Filter.Prod

/-!
# Equilibration after releasing a planar hard-particle gas

Source: https://mathoverflow.net/questions/463063. We use the separation
threshold ε and wall margin ε in the question's formal definition of the
configuration space. Reflection is specular in that space. An initial state
with an undefined or singular flight is not counted as a success.
Credit: @OriRune
-/

namespace OMA.S_mo_463063

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

abbrev Config (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 2)

def sepSq {n : ℕ} (x : Config n) (i j : Fin n) : ℝ :=
  (x (i, 0) - x (j, 0)) ^ 2 + (x (i, 1) - x (j, 1)) ^ 2

def admissible {n : ℕ} (a b ε : ℝ) (x : Config n) : Prop :=
  (∀ i, -a + ε ≤ x (i, 0) ∧ x (i, 0) ≤ a - ε ∧
    -b + ε ≤ x (i, 1) ∧ x (i, 1) ≤ b - ε) ∧
  ∀ i j, i < j → ε ^ 2 ≤ sepSq x i j

def startPositions (n : ℕ) (a b ε : ℝ) : Set (Config n) :=
  {x | admissible a b ε x ∧ ∀ i, x (i, 0) ≤ -ε}

inductive Face (n : ℕ) where
  | left (i : Fin n)
  | right (i : Fin n)
  | bottom (i : Fin n)
  | top (i : Fin n)
  | pair (i j : Fin n) (h : i < j)

def onFace {n : ℕ} (a b ε : ℝ) (x : Config n) : Face n → Prop
  | .left i => x (i, 0) = -a + ε
  | .right i => x (i, 0) = a - ε
  | .bottom i => x (i, 1) = -b + ε
  | .top i => x (i, 1) = b - ε
  | .pair i j _ => sepSq x i j = ε ^ 2

noncomputable def normal {n : ℕ} (x : Config n) (f : Face n) : Config n :=
  WithLp.toLp 2 fun (j, k) =>
    match f with
    | .left i => if (j, k) = (i, 0) then 1 else 0
    | .right i => if (j, k) = (i, 0) then -1 else 0
    | .bottom i => if (j, k) = (i, 1) then 1 else 0
    | .top i => if (j, k) = (i, 1) then -1 else 0
    | .pair i j' _ =>
      if j = i then x (i, k) - x (j', k)
      else if j = j' then x (j', k) - x (i, k) else 0

def reflects {n : ℕ} (a b ε : ℝ) (x u v : Config n) : Prop :=
  ∃ f, onFace a b ε x f ∧ (∀ g, onFace a b ε x g → g = f) ∧
    let N := normal x f
    ⟪u, N⟫ < 0 ∧ v = u - (2 * ⟪u, N⟫ / ⟪N, N⟫) • N

/-- A finite simple flight with strictly increasing collision times. The
last endpoint may occur at a collision, without requiring a subsequent leg. -/
def endsAt {n : ℕ} (a b ε T : ℝ) (x v z : Config n) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 2) → ℝ) (p : Fin (m + 2) → Config n)
    (u : Fin (m + 1) → Config n),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (m + 1)) = T ∧
    p 0 = x ∧ u 0 = v ∧ p (Fin.last (m + 1)) = z ∧
    (∀ i, admissible a b ε (p i)) ∧
    (∀ i : Fin (m + 1),
      p i.succ = p i.castSucc + (t i.succ - t i.castSucc) • u i) ∧
    (∀ (i : Fin (m + 1)) (s : ℝ), 0 < s → s < t i.succ - t i.castSucc →
      let q := p i.castSucc + s • u i
      admissible a b ε q ∧ ∀ f, ¬ onFace a b ε q f) ∧
    (∀ i : Fin m, reflects a b ε (p i.castSucc.succ) (u i.castSucc) (u i.succ))

noncomputable def uniformOn {X : Type} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) : Measure X :=
  (μ S)⁻¹ • μ.restrict S

noncomputable def initialLaw (n : ℕ) (a b ε K : ℝ) : Measure (Config n × Config n) :=
  (uniformOn volume (startPositions n a b ε)).prod
    (uniformOn (Measure.hausdorffMeasure ((2 * n - 1 : ℕ) : ℝ))
      (Metric.sphere 0 (Real.sqrt (2 * K * n))))

noncomputable def imbalance {n : ℕ} (z : Config n) : ℝ := by
  classical
  let left := (Finset.univ.filter fun i => z (i, 0) < 0).card
  let right := n - left
  exact |(left : ℝ) - right| / n

/-- The fraction imbalance tends to zero in probability in the joint
large-time, many-particle limit, in Boltzmann–Grad scaling. -/
theorem main : ∀ (a b K : ℝ), 0 < a → 0 < b → 0 < K →
    ∀ (ε : ℕ → ℝ),
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c ≤ (n : ℝ) * ε n ∧ (n : ℝ) * ε n ≤ C) →
      ∀ η : ℝ, 0 < η →
        ∀ᶠ q : ℝ × ℕ in ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℕ)),
          ENNReal.ofReal (1 - η) ≤ initialLaw q.2 a b (ε q.2) K
            {w | ∃ z, endsAt a b (ε q.2) q.1 w.1 w.2 z ∧ imbalance z ≤ η} := by
  sorry

end OMA.S_mo_463063
