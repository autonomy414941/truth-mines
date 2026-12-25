-- SPDX-License-Identifier: MIT
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Statements for Relative Two-Query Collapse and Strict One-Bit Advice

Declares the uniform polynomial-time register model (`Bound`, `Shape`, `El`, `Oracle`, `Poly`, `P`),
complexity classes (`NP`, `CoNP`, `One`, `Two`, `TwoToOne`, `PH`, `Flat`, `Fair`, `BPP`, `CoRP`,
`Split`, `Certified`), and the main claim (`Claim.twoQueries`).
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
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


open Classical

/-- Iterate the step for the first k indices. Out-of-range steps have no effect. -/
def drive {α : Type} {m : ℕ} (s : α) (f : Fin m → α → α) : ℕ → α
  | 0 => s
  | k+1 => if h : k < m then f ⟨k,h⟩ (drive s f k) else drive s f k

def run {α : Type} {m : ℕ} (s : α) (f : Fin m → α → α) : α := drive s f m

def initial {m : ℕ} (t : Fin m → Prop) (k : Fin m) : Fin k.val → Prop :=
  fun i => t ⟨i.val, i.isLt.trans k.isLt⟩

/-- The shape arguments are explicit, so each rule also fixes the resource
bounds of any intermediate registers. -/
inductive Poly (A : Oracle) : (X Y : Shape) → Map X Y → Prop where
  | arg {X} : Poly A X X (fun _ x => x)
  | comp {X Y Z} {f : Map Y Z} {g : Map X Y} :
    Poly A Y Z f → Poly A X Y g → Poly A X Z (fun n x => f n (g n x))
  | zero {X Y} : Poly A X Y (fun n _ => blank Y n)
  | lit {X} (b : Prop) : Poly A X .bit (fun _ _ => b)
  | unit {X} : Poly A X .unit (fun _ _ => ())
  | pair {X Y Z} {f : Map X Y} {g : Map X Z} :
    Poly A X Y f → Poly A X Z g → Poly A X (Y ⊗ₛ Z) (fun n x => (f n x, g n x))
  | fst {X Y Z} {f : Map X (Y ⊗ₛ Z)} :
    Poly A X (Y ⊗ₛ Z) f → Poly A X Y (fun n x => (f n x).1)
  | snd {X Y Z} {f : Map X (Y ⊗ₛ Z)} :
    Poly A X (Y ⊗ₛ Z) f → Poly A X Z (fun n x => (f n x).2)
  | eq {X Y} {f g : Map X Y} :
    Poly A X Y f → Poly A X Y g → Poly A X .bit (fun n x => f n x = g n x)
  | neg {X} {f : Lang X} :
    Poly A X .bit f → Poly A X .bit (fun n x => ¬ f n x)
  | both {X} {f g : Lang X} :
    Poly A X .bit f → Poly A X .bit g → Poly A X .bit (fun n x => f n x ∧ g n x)
  | either {X} {f g : Lang X} :
    Poly A X .bit f → Poly A X .bit g → Poly A X .bit (fun n x => f n x ∨ g n x)
  | iff {X} {f g : Lang X} :
    Poly A X .bit f → Poly A X .bit g → Poly A X .bit (fun n x => (f n x ↔ g n x))
  | imp {X} {f g : Lang X} :
    Poly A X .bit f → Poly A X .bit g → Poly A X .bit (fun n x => (f n x → g n x))
  | branch {X Y} {c : Lang X} {f g : Map X Y} :
    Poly A X .bit c → Poly A X Y f → Poly A X Y g →
    Poly A X Y (fun n x => if c n x then f n x else g n x)
  | vec {X Y p} {f : Map (X ⊗ₛ .idx p) Y} :
    Poly A (X ⊗ₛ .idx p) Y f → Poly A X (.vec p Y) (fun n x i => f n (x,i))
  | get {X Y p} {f : Map X (.vec p Y)} {i : Map X (.idx p)} :
    Poly A X (.vec p Y) f → Poly A X (.idx p) i → Poly A X Y (fun n x => f n x (i n x))
  | all {X p} {f : Lang (X ⊗ₛ .idx p)} :
    Poly A (X ⊗ₛ .idx p) .bit f → Poly A X .bit (fun n x => ∀ i : Ix p n, f n (x,i))
  | any {X p} {f : Lang (X ⊗ₛ .idx p)} :
    Poly A (X ⊗ₛ .idx p) .bit f → Poly A X .bit (fun n x => ∃ i : Ix p n, f n (x,i))
  | lt {X p q} {i : Map X (.idx p)} {j : Map X (.idx q)} :
    Poly A X (.idx p) i → Poly A X (.idx q) j →
    Poly A X .bit (fun n x => (i n x).val < (j n x).val)
  | splitIndex (p q : Bound) :
    Poly A (.idx (p*q)) (.idx p ⊗ₛ .idx q)
      (fun n i => (finProdFinEquiv (m := p.val n) (n := q.val n)).symm i)
  | encode {X Y} {f : Map X Y} :
    Poly A X Y f → Poly A X (bits Y.width) (fun n x => pack Y n (f n x))
  | decode {X} (Y : Shape) {f : Map X (bits Y.width)} :
    Poly A X (bits Y.width) f → Poly A X Y (fun n x => unpack Y n (f n x))
  | loop {X Y p} {s : Map X Y} {f : Map (X ⊗ₛ .idx p ⊗ₛ Y) Y} :
    Poly A X Y s → Poly A (X ⊗ₛ .idx p ⊗ₛ Y) Y f →
    Poly A X Y (fun n x => run (m := p.val n) (s n x) (fun i y => f n (x,i,y)))
  | read {X p} {w : Map X (bits p)} {k : Map X (.idx p)} :
    Poly A X (bits p) w → Poly A X (.idx p) k →
    Poly A X .bit (fun n x => A (k n x).val (initial (w n x) (k n x)))

abbrev P (A : Oracle) (X : Shape) (L : Lang X) := Poly A X .bit L



def compl {X : Shape} (L : Lang X) : Lang X := fun n x => ¬L n x

def project {X Y : Shape} (R : Lang (X ⊗ₛ Y)) : Lang X :=
  fun n x => ∃ y : El Y n, R n (x,y)

/-- The width of the witness register is fixed as part of the verifier. -/
def NP (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ W : Shape, ∃ v : Lang (X ⊗ₛ W), P A (X ⊗ₛ W) v ∧ L = project v

def CoNP (A : Oracle) (X : Shape) (L : Lang X) := NP A X (compl L)

/-- The two possible outputs of a one-query algorithm may coincide. Absorb
such a branch in the verifier by replacing the query by a constant false one. -/
def One (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ p q : Lang X, P A X p ∧ NP A X q ∧ ∀ n x, L n x ↔ (p n x ↔ ¬q n x)

def Two (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ q t f : Lang X, NP A X q ∧ One A X t ∧ One A X f ∧
    ∀ n x, L n x ↔ if q n x then t n x else f n x

def TwoToOne (A : Oracle) : Prop :=
  ∀ {X : Shape} {L : Lang X}, Two A X L → One A X L

inductive PH (A : Oracle) : (X : Shape) → Lang X → Prop where
  | basic {X L} : P A X L → PH A X L
  | neg {X L} : PH A X L → PH A X (compl L)
  | ex {X Y} {R : Lang (X ⊗ₛ Y)} : PH A (X ⊗ₛ Y) R → PH A X (project R)

def Flat (A : Oracle) := ∀ {X : Shape} {L : Lang X}, PH A X L → One A X L

/-- Random tapes consist only of fair bits, split into independent blocks. -/
inductive Fair : Shape → Prop where
  | tape (p : Bound) : Fair (bits p)
  | pair {X Y} : Fair X → Fair Y → Fair (X ⊗ₛ Y)
  | array {p X} : Fair X → Fair (.vec p X)

def Count {α : Type} [Fintype α] (event : α → Prop) : ℕ :=
  (Finset.univ.filter event).card

def Rare {α : Type} [Fintype α] (factor : ℕ) (event : α → Prop) :=
  factor * Count event ≤ Fintype.card α

def BPP (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ R, Fair R ∧ ∃ M : Lang (X ⊗ₛ R), P A (X ⊗ₛ R) M ∧
    ∀ n x, Rare 3 (fun r : El R n => ¬(M n (x,r) ↔ L n x))

def CoRP (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ R, Fair R ∧ ∃ M : Lang (X ⊗ₛ R), P A (X ⊗ₛ R) M ∧
    (∀ n x, L n x → ∀ r, M n (x,r)) ∧
    ∀ n x, ¬L n x → Rare 3 (fun r : El R n => M n (x,r))

/-- A tally language is evaluated at the scale alone. -/
def Split (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ (N C D : Lang X) (U : Lang .unit),
    NP A X N ∧ CoRP A X C ∧ P A X D ∧ CoNP A .unit U ∧
    (∀ n x, L n x ↔ N n x ∨ C n x ∨ (U n () ∧ D n x)) ∧
    (∀ n, U n () → ∀ x, D n x ↔ L n x)

/-- A total BPP language on pairs. Whenever the tally NP test has
a witness, *all* valid witnesses work. The randomized machine must
satisfy its error guarantee even away from the valid pairs. -/
def Certified (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ (W : Shape) (v : Lang W) (B : Lang (X ⊗ₛ W)) (F : Lang X),
    P A W v ∧ BPP A (X ⊗ₛ W) B ∧ One A X F ∧
    (∀ n x w, B n (x,w) ↔ v n w ∧ L n x) ∧
    (∀ n, (¬ ∃ w, v n w) → ∀ x, F n x ↔ L n x)


/-- Relative two-query collapse (`TwoToOne A`) yields a strict one-bit split for `coNP`,
certified `BPP`/one-query tests for `PH`, and equivalence of `PH ⊆ P^{NP[1]}` with
`BPP ⊆ P^{NP[1]}`. -/
def Claim.twoQueries : Prop :=
  ∀ {A : Oracle}, TwoToOne A →
    (∀ {X : Shape} {L : Lang X}, CoNP A X L → Split A X L) ∧
    (∀ {X : Shape} {L : Lang X}, PH A X L → Certified A X L) ∧
    (Flat A ↔ ∀ {X : Shape} {L : Lang X}, BPP A X L → One A X L)

end
end TruthMines.Results.OneQuery
