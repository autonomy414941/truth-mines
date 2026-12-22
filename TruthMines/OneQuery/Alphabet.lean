-- SPDX-License-Identifier: MIT
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Uniform polynomial data

The scale n is given in unary. Shapes describe registers of polynomial
bit length, fixed before n is given. A bit is represented by a proposition.
Indices have a nonempty range. Binary coding of an index uses a one-hot
vector, with invalid vectors decoded to the first index.
-/

@[expose] public section
namespace TruthMines.OneQuery
noncomputable section

/-- Strictly positive polynomials in the input scale plus one. -/
inductive Bound where
  | one
  | scale
  | add (p q : Bound)
  | mul (p q : Bound)

instance : Add Bound := ⟨.add⟩
instance : Mul Bound := ⟨.mul⟩

def Bound.val : Bound → ℕ → ℕ
  | .one, _ => 1
  | .scale, n => n + 1
  | .add p q, n => p.val n + q.val n
  | .mul p q, n => p.val n * q.val n

theorem Bound.pos (p : Bound) (n : ℕ) : 0 < p.val n := by
  induction p with
  | one => exact Nat.zero_lt_one
  | scale => exact Nat.succ_pos _
  | add _ _ h k => simp only [val]; omega
  | mul _ _ h k => exact Nat.mul_pos h k

abbrev Ix (p : Bound) (n : ℕ) := Fin (p.val n)
abbrev Tape (p : Bound) (n : ℕ) := Ix p n → Prop
def first (p : Bound) (n : ℕ) : Ix p n := ⟨0, p.pos n⟩

inductive Shape where
  | unit
  | bit
  | idx (p : Bound)
  | pair (X Y : Shape)
  | vec (p : Bound) (X : Shape)

infixr:35 " ⊗ₛ " => Shape.pair

abbrev bits (p : Bound) := Shape.vec p .bit

def El : Shape → ℕ → Type
  | .unit, _ => Unit
  | .bit, _ => Prop
  | .idx p, n => Ix p n
  | .pair X Y, n => El X n × El Y n
  | .vec p X, n => Ix p n → El X n

def Shape.width : Shape → Bound
  | .unit | .bit => .one
  | .idx p => p
  | .pair X Y => X.width + Y.width
  | .vec p X => p * X.width

abbrev Map (X Y : Shape) := ∀ n, El X n → El Y n
abbrev Lang (X : Shape) := ∀ n, El X n → Prop
abbrev Oracle := ∀ k : ℕ, (Fin k → Prop) → Prop

def blank : (X : Shape) → ∀ n, El X n
  | .unit, _ => ()
  | .bit, _ => False
  | .idx p, n => first p n
  | .pair X Y, n => (blank X n, blank Y n)
  | .vec _ X, n => fun _ => blank X n

instance (X : Shape) (n : ℕ) : Nonempty (El X n) := ⟨blank X n⟩

instance elFintype (X : Shape) (n : ℕ) : Fintype (El X n) := by
  induction X with
  | unit => exact inferInstanceAs (Fintype Unit)
  | bit => exact inferInstanceAs (Fintype Prop)
  | idx p => exact inferInstanceAs (Fintype (Ix p n))
  | pair X Y i j =>
    letI := i
    letI := j
    exact inferInstanceAs (Fintype (El X n × El Y n))
  | vec p X i =>
    letI := i
    exact inferInstanceAs (Fintype (Ix p n → El X n))

open Classical in
def readIndex {p : Bound} {n : ℕ} (t : Tape p n) : Ix p n :=
  if h : ∃! i, t i then h.exists.choose else first p n

theorem read_single {p : Bound} {n : ℕ} (i : Ix p n) :
    readIndex (p := p) (n := n) (fun j => j = i) = i := by
  have h : ∃! j, j = i := ⟨i, rfl, fun _ e => e⟩
  rw [readIndex, dite_eq_left h]
  exact h.exists.choose_spec

def pack : (X : Shape) → ∀ n, El X n → Tape X.width n
  | .unit, _, _ => fun _ => False
  | .bit, _, b => fun _ => b
  | .idx _, _, i => fun j => j = i
  | .pair X Y, n, w => Fin.append (pack X n w.1) (pack Y n w.2)
  | .vec p X, n, w => fun i =>
    let a := (finProdFinEquiv (m := p.val n) (n := X.width.val n)).symm i
    pack X n (w a.1) a.2

def unpack : (X : Shape) → ∀ n, Tape X.width n → El X n
  | .unit, _, _ => ()
  | .bit, n, t => t (first .one n)
  | .idx p, n, t => readIndex (p := p) (n := n) t
  | .pair X Y, n, t =>
    (unpack X n (fun i => t (Fin.castAdd (Y.width.val n) i)),
     unpack Y n (fun i => t (Fin.natAdd (X.width.val n) i)))
  | .vec _ X, n, t => fun i => unpack X n (fun j => t (finProdFinEquiv (i,j)))

@[simp] theorem unpack_pack (X : Shape) (n : ℕ) (x : El X n) :
    unpack X n (pack X n x) = x := by
  induction X with
  | unit => cases x; rfl
  | bit => rfl
  | idx p => exact read_single x
  | pair X Y i j =>
    simp only [pack, unpack, Fin.append_left, Fin.append_right, i, j]
    rfl
  | vec p X i =>
    funext a
    simp only [pack, unpack, Equiv.symm_apply_apply, i]

theorem card_limit (X : Shape) (n : ℕ) :
    Fintype.card (El X n) ≤ 2 ^ (X.width.val n) := by
  have h : Function.Injective (pack X n) := Function.LeftInverse.injective (unpack_pack X n)
  simpa only [Tape, Ix, Fintype.card_fun, Fintype.card_prop, Fintype.card_fin] using
    Fintype.card_le_of_injective _ h

end
end TruthMines.OneQuery
