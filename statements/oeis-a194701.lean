import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Infinitely many common values of the two D-toothpick sequences

Source: https://oeis.org/A194701 and https://oeis.org/A194271. The placement
rules are the normal-start rules in David Applegate's linked animation,
https://oeis.org/A139250/a139250.anim.html (A194700 and A194270).
Coordinates are doubled so full segments have integer centers and endpoints.
Credit: @OriRune
-/

namespace OMA.S_oeis_a194701

abbrev Point := ℤ × ℤ

/-- Full picks carry the four line orientations. All half-diagonal picks can
share one tag: they emit no further endpoints and only their count is used. -/
inductive PickKind where
  | vertical | falling | horizontal | rising | half
  deriving DecidableEq

abbrev Pick := Point × PickKind

/-- Endpoints carry the direction going out from their parent, in the cyclic
order N, NW, W, SW, S, SE, E, NE. -/
abbrev Tip := Point × Fin 8

def shift (p : Point) (x y : ℤ) : Point := (p.1 + x, p.2 + y)

def tips : Pick → List Tip
  | (p, .vertical) => [(shift p 0 1, 0), (shift p 0 (-1), 4)]
  | (p, .falling) => [(shift p (-1) 1, 1), (shift p 1 (-1), 5)]
  | (p, .horizontal) => [(shift p (-1) 0, 2), (shift p 1 0, 6)]
  | (p, .rising) => [(shift p (-1) (-1), 3), (shift p 1 1, 7)]
  | (_, .half) => []

def proposals (t : Tip) : List Pick :=
  let (p, d) := t
  match d.val with
  | 0 => [(shift p 1 1, .rising), (shift p (-1) 1, .falling)]
  | 1 => [(shift p 0 1, .vertical), (shift p (-1) 0, .horizontal)]
  | 2 => [(shift p (-1) 1, .falling), (shift p (-1) (-1), .rising)]
  | 3 => [(shift p (-1) 0, .horizontal), (shift p 0 (-1), .vertical)]
  | 4 => [(shift p (-1) (-1), .rising), (shift p 1 (-1), .falling)]
  | 5 => [(shift p 0 (-1), .vertical), (shift p 1 0, .horizontal)]
  | 6 => [(shift p 1 (-1), .falling), (shift p 1 1, .rising)]
  | _ => [(shift p 1 0, .horizontal), (shift p 0 1, .vertical)]

/-- Covering a coordinate removes any exposed endpoint there. -/
def cover (s : List Point × List Tip) (p : Point) : List Point × List Tip :=
  (p :: s.1, s.2.filter (fun t => t.1 != p))

def visit (s : List Point × List Tip) (t : Tip) : List Point × List Tip :=
  if s.1.contains t.1 then s
  else if s.2.any (fun u => u.1 == t.1) then cover s t.1
  else (s.1, t :: s.2)

/-- Decide placement for all proposals at one center. In the third-kind rule,
a blocked full placement is shortened, and the specified same-direction
crossing gives two half-diagonals instead of no placement. -/
def place (shorten blocked : Bool) (p : Point)
    (entries : List (PickKind × Fin 8)) : List Pick :=
  let one := fun orient =>
    if !blocked then [(p, orient)] else if shorten then [(p, .half)] else []
  match entries with
  | [(orient, _)] => one orient
  | [(o₁, d₁), (o₂, d₂)] =>
    if o₁ == o₂ then one o₁
    else if shorten && d₁ == d₂ then [(p, .half), (p, .half)] else []
  | _ => []

/-- Past blocked points, and the picks to be added in the current stage. -/
abbrev Stage := List Point × List Pick

def next (shorten : Bool) (s : Stage) : Stage := Id.run do
  let (covered, exposed) := s.2.foldl
    (fun acc pick => (tips pick).foldl visit (cover acc pick.1)) (s.1, [])
  let offered := exposed.flatMap fun tip =>
    (proposals tip).map fun pick => (pick.1, (pick.2, tip.2))
  let centers := (offered.map Prod.fst).eraseDups
  let picks := centers.flatMap fun p =>
    place shorten (covered.contains p) p
      ((offered.filter fun q => q.1 == p).map Prod.snd)
  return (exposed.map Prod.fst ++ covered, picks)

def stage (shorten : Bool) : ℕ → Stage
  | 0 => ([], [])
  | 1 => ([(0, 0)], [((0, 0), .rising)])
  | n + 2 => next shorten (stage shorten (n + 1))

def added (shorten : Bool) (n : ℕ) : ℕ := (stage shorten n).2.length

theorem main : (Set.range (added true) ∩ Set.range (added false)).Infinite := by
  sorry

end OMA.S_oeis_a194701
