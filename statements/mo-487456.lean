import Mathlib

/-!
# Finiteness of the isomorphism types of three-generated Moufang loops of small element orders

Source: https://mathoverflow.net/questions/487456 (Taras Banakh)
Credit: @OriRune

This is the source's finiteness question up to loop isomorphism. An element can have order
1, 2, or 3. In particular, the permitted loops are not required to have exponent 3, and a
loop of exponent 6 is not automatically permitted, as it may contain an element of order 6.
-/

namespace OMA.S_mo_487456

/-- A loop has a two-sided unit and all left and right translations are bijections. The last
field is the middle Moufang identity. Neither associativity nor finiteness is assumed. -/
structure MoufangLoopData (A : Type*) where
  unit : A
  mul : A → A → A
  unit_mul : ∀ a, mul unit a = a
  mul_unit : ∀ a, mul a unit = a
  left_bijective : ∀ a, Function.Bijective (mul a)
  right_bijective : ∀ a, Function.Bijective (fun b => mul b a)
  moufang : ∀ a b c, mul (mul a b) (mul c a) = mul (mul a (mul b c)) a

/-- Closure under the unit, multiplication and both divisions of the loop. -/
def IsSubloop {A : Type*} (L : MoufangLoopData A) (S : Set A) : Prop :=
  L.unit ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, L.mul a b ∈ S) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ x, L.mul a x = b → x ∈ S) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ x, L.mul x a = b → x ∈ S)

/-- The three generators need not be distinct or form a minimal generating family. -/
def ThreeGenerated {A : Type*} (L : MoufangLoopData A) : Prop :=
  ∃ g : Fin 3 → A, ∀ S : Set A, IsSubloop L S → (∀ i, g i ∈ S) → S = Set.univ

/-- Powers of one element in a Moufang loop are associative, so this is the condition on orders. -/
def SmallOrders {A : Type*} (L : MoufangLoopData A) : Prop :=
  ∀ a, L.mul a a = L.unit ∨ L.mul (L.mul a a) a = L.unit

def Isomorphic {A B : Type*} (L : MoufangLoopData A) (M : MoufangLoopData B) : Prop :=
  ∃ e : A ≃ B, e L.unit = M.unit ∧ ∀ a b, e (L.mul a b) = M.mul (e a) (e b)

/-- Finitely many isomorphism types, expressed by a finite list of representatives. -/
theorem main :
    ∃ (n : ℕ) (A : Fin n → Type) (L : ∀ i, MoufangLoopData (A i)),
      (∀ i, ThreeGenerated (L i) ∧ SmallOrders (L i)) ∧
      ∀ (B : Type) (M : MoufangLoopData B),
        ThreeGenerated M → SmallOrders M → ∃ i, Isomorphic M (L i) := by
  sorry

end OMA.S_mo_487456
