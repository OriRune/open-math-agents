import OMAStatements.S_oeis_a031172

namespace OMA.R_oeis_a031172_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma wheel_table : ∀ r : Fin 210,
    let W := (Finset.range 37).filter fun j => (r.val + j).Coprime 210
    W.card ≤ 11 ∧ (W.card = 11 → 0 ∈ W → 36 ∈ W →
      W = ({0,4,6,10,16,18,24,28,30,34,36} : Finset ℕ) ∨
      W = ({0,2,6,8,12,18,20,26,30,32,36} : Finset ℕ)) := by
  decide +kernel

/-- Abundance of the two ten-prime prefixes in arbitrarily late dyadic intervals. -/
def H1 : Prop := ∀ M : ℕ, ∃ X ≥ M,
  let A : Finset ℕ := {0, 4, 6, 10, 16, 18, 24, 28, 30, 34}
  let B : Finset ℕ := {0, 2, 6, 8, 12, 18, 20, 26, 30, 32}
  let S := (Finset.Ico X (2 * X)).filter fun x =>
    (∀ j ∈ A, (x + j).Prime) ∨ (∀ j ∈ B, (x + j).Prime)
  X.sqrt < S.card

/-- Conditional prime density at offset 36, allowing a square-root error. -/
def H2 : Prop := ∃ C M : ℕ, ∀ X ≥ M,
  let A : Finset ℕ := {0, 4, 6, 10, 16, 18, 24, 28, 30, 34}
  let B : Finset ℕ := {0, 2, 6, 8, 12, 18, 20, 26, 30, 32}
  let S := (Finset.Ico X (2 * X)).filter fun x =>
    (∀ j ∈ A, (x + j).Prime) ∨ (∀ j ∈ B, (x + j).Prime)
  S.card ≤ X.sqrt + C * (Nat.log 2 X + 1) * (S.filter fun x => (x + 36).Prime).card

lemma wheel (x : ℕ) :
    let W := (Finset.range 37).filter fun j => (x + j).Coprime 210
    W.card ≤ 11 ∧ (W.card = 11 → 0 ∈ W → 36 ∈ W →
      W = ({0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 36} : Finset ℕ) ∨ W = ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36} : Finset ℕ)) := by
  let r : Fin 210 := ⟨x % 210, Nat.mod_lt _ (by decide)⟩
  have eq : ((Finset.range 37).filter fun j => (x + j).Coprime 210) =
      ((Finset.range 37).filter fun j => (r.val + j).Coprime 210) := by
    apply Finset.filter_congr
    intro j _
    unfold Nat.Coprime
    rw [((Nat.mod_modEq x 210).add_right j).gcd_eq]
  dsimp only
  rw [eq]
  exact wheel_table r

lemma subset_wheel {x : ℕ} (hx : 210 < x) :
    ((Finset.range 37).filter fun j => (x + j).Prime) ⊆
      ((Finset.range 37).filter fun j => (x + j).Coprime 210) := by
  intro j hj
  obtain ⟨bound, prime⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨bound, prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))⟩

/-- All large prime windows of this size with both endpoints prime are
exactly one of the two reflected constellations. -/
lemma classify {x : ℕ} (hx : 210 < x) :
    let V := (Finset.range 37).filter fun j => (x + j).Prime
    (V.card = 11 ∧ 0 ∈ V ∧ 36 ∈ V) ↔ V = ({0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 36} : Finset ℕ) ∨ V = ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36} : Finset ℕ) := by
  let V := (Finset.range 37).filter fun j => (x + j).Prime
  let W := (Finset.range 37).filter fun j => (x + j).Coprime 210
  obtain ⟨cap, shape⟩ := wheel x
  have sub : V ⊆ W := subset_wheel hx
  constructor
  · rintro ⟨card, first, last⟩
    change V.card = 11 at card
    have eq : V = W := Finset.eq_of_subset_of_card_le sub (card ▸ cap)
    have hw : W.card = 11 := eq ▸ card
    change V = _ ∨ V = _
    rw [eq]
    exact shape hw (sub first) (sub last)
  · intro h
    rcases h with h | h <;> rw [h] <;> decide

lemma span_iff {x : ℕ} (endPrime : (x + 36).Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime x + 10) = x + 36 ↔
    ((Finset.range 37).filter fun j => (x + j).Prime).card = 11 := by
  have h := Nat.count_add Nat.Prime x 37
  rw [Nat.count_eq_card_filter_range (fun j => (x + j).Prime)] at h
  have last := Nat.count_succ Nat.Prime (x + 36)
  rw [if_pos endPrime] at last
  have total : Nat.count Nat.Prime (x + 36) + 1 =
      Nat.count Nat.Prime x + ((Finset.range 37).filter fun j => (x + j).Prime).card :=
    last.symm.trans h
  constructor
  · intro eq
    have idx := congrArg (Nat.count Nat.Prime) eq
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at idx
    rw [← idx] at total
    omega
  · intro card
    rw [card] at total
    have idx : Nat.count Nat.Prime x + 10 = Nat.count Nat.Prime (x + 36) := by omega
    rw [idx]
    exact Nat.nth_count endPrime

lemma complete_window {x : ℕ} (large : 210 < x)
    (pre : (∀ j ∈ ({0, 4, 6, 10, 16, 18, 24, 28, 30, 34} : Finset ℕ), (x + j).Prime) ∨
           (∀ j ∈ ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32} : Finset ℕ), (x + j).Prime))
    (last : (x + 36).Prime) :
    x.Prime ∧ Nat.nth Nat.Prime (Nat.count Nat.Prime x + 10) = x + 36 := by
  let V := (Finset.range 37).filter fun j => (x + j).Prime
  have cap : V.card ≤ 11 := (Finset.card_le_card (subset_wheel large)).trans (wheel x).1
  have run {s : Finset ℕ} (card : s.card = 10) (bounds : s ⊆ Finset.range 36)
      (hz : 0 ∈ s) (prime : ∀ j ∈ s, (x + j).Prime) : x.Prime ∧ V.card = 11 := by
    have sub : insert 36 s ⊆ V := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | mem
      · exact Finset.mem_filter.mpr ⟨by decide, last⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (bounds mem); omega), prime j mem⟩
    have count := Finset.card_le_card sub
    have outside : 36 ∉ s := fun h => (by simpa using bounds h : False)
    rw [Finset.card_insert_of_notMem outside, card] at count
    exact ⟨by simpa using prime 0 hz, by omega⟩
  have got : x.Prime ∧ V.card = 11 := by
    rcases pre with p | p <;> exact run (by decide) (by decide) (by decide) p
  exact ⟨got.1, (span_iff last).mpr got.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031172.main := by
  intro abundance density
  obtain ⟨C, M, h⟩ := density
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨X, far, many⟩ := abundance (max M (max 211 (Nat.nth Nat.Prime n + 1)))
  have compare := h X (by omega)
  let A : Finset ℕ := {0, 4, 6, 10, 16, 18, 24, 28, 30, 34}
  let B : Finset ℕ := {0, 2, 6, 8, 12, 18, 20, 26, 30, 32}
  let S := (Finset.Ico X (2 * X)).filter fun x =>
    (∀ j ∈ A, (x + j).Prime) ∨ (∀ j ∈ B, (x + j).Prime)
  change X.sqrt < S.card at many
  change S.card ≤ X.sqrt + C * (Nat.log 2 X + 1) * (S.filter fun x => (x + 36).Prime).card at compare
  have nonempty : 0 < (S.filter fun x => (x + 36).Prime).card := by
    by_contra! z
    rw [show (S.filter fun x => (x + 36).Prime).card = 0 by omega, Nat.mul_zero, Nat.add_zero] at compare
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp nonempty
  obtain ⟨hxS, last⟩ := Finset.mem_filter.mp hx
  obtain ⟨hI, pre⟩ := Finset.mem_filter.mp hxS
  have low := (Finset.mem_Ico.mp hI).1
  obtain ⟨prime, gap⟩ := complete_window (by omega) pre last
  have start := Nat.nth_count prime
  refine ⟨Nat.count Nat.Prime x, ?_, ?_⟩
  · change Nat.nth Nat.Prime (Nat.count Nat.Prime x + 10) - Nat.nth Nat.Prime (Nat.count Nat.Prime x) = 36
    rw [gap, start]
    omega
  · have hn : Nat.nth Nat.Prime n + 1 ≤ X :=
      (Nat.le_max_right 211 _).trans ((Nat.le_max_right M _).trans far)
    have lt : Nat.nth Nat.Prime n < x := lt_of_lt_of_le (Nat.lt_of_succ_le hn) low
    have lift : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (Nat.count Nat.Prime x) := by rwa [start]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp lift

end OMA.R_oeis_a031172_R1
