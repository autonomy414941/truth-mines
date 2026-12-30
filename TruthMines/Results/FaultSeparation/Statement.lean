module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Union

/-!
# Separation of nonzero quadratic terms of an all-wire expansion

A vertex is selected when its gate equation is in the mask. The two
polynomials count patterns with no adjacent unselected vertices, by the
number of selected leaves, with the root selected and unselected respectively.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FaultSeparation

open Finset Polynomial
open scoped Classical

inductive Mark
  | leaf (b : Bool)
  | fork (b : Bool) (left right : Mark)

/-- All legal markings at fixed height and prescribed root status. -/
def trees (h : ℕ) (b : Bool) : Finset Mark :=
  Nat.rec (motive := fun _ => Bool → Finset Mark) (fun a => {.leaf a})
    (fun _ f a =>
      let S := if a then f true ∪ f false else f true
      (S ×ˢ S).image fun p => .fork a p.1 p.2) h b

def leaves (t : Mark) : ℕ :=
  Mark.rec (motive := fun _ => ℕ) (fun b => if b then 1 else 0)
    (fun _ _ _ l r => l + r) t

def patterns (h : ℕ) : ℕ[X] × ℕ[X] :=
  Nat.rec (motive := fun _ => ℕ[X] × ℕ[X]) (X, 1)
    (fun _ p => ((p.1 + p.2)^2, p.1^2)) h

/-- A block of height 10 contributes more than 2^(1446+15/16)
independent local choices with 721 of its 1024 leaves selected. -/
def Claim.patternCount : Prop :=
  2^23151 < ((trees 10 true).filter fun t => 721 = leaves t).card^16

/-- Coefficients count actual markings, with the order of the children
retained. The second component counts unselected roots. -/
def Claim.distribution : Prop :=
  ∀ h k, ((patterns h).1.coeff k = ((trees h true).filter fun t => k = leaves t).card) ∧
    ((patterns h).2.coeff k = ((trees h false).filter fun t => k = leaves t).card)

abbrev Pair := Bool × Bool

def sign (b : Bool) : ℤ := if b then -1 else 1

/-- The local phase for a sibling pair. Here m holds the two linear
coefficients and p is the selection bit of the parent. -/
def localPhase (p : Bool) (m v : Pair) : ℤ :=
  sign ((p && v.1 && v.2) ^^ (m.1 && v.1) ^^ (m.2 && v.2))

/-- On any uniform parametrization, these phase products have nonzero
sum precisely when the unselected parents carry no linear terms. In
particular all linear shifts survive on independent active leaves. -/
def Claim.survival : Prop :=
  ∀ (Y I : Type) [Fintype Y] [Fintype I] (q : Y → I → Pair) (D : ℕ),
    0 < D → (∀ v, (univ.filter fun y => q y = v).card = D) →
    ∀ (p : I → Bool) (m : I → Pair),
      (∑ y, ∏ i, localPhase (p i) (m i) (q y i)) ≠ 0 ↔
      ∀ i, p i = true ∨ m i = (false, false)

/-- All 4^|I| shifts on independent pairs give distinct signs even
up to a common sign. -/
def Claim.separate : Prop :=
  ∀ (Y I : Type) [Fintype I] (q : Y → I → Pair), Function.Surjective q →
    ∀ (p : I → Bool) (m n : I → Pair) (c : ℤ),
      (∀ y, (∏ i, localPhase (p i) (m i) (q y i)) =
        c * ∏ i, localPhase (p i) (n i) (q y i)) → m = n

/-- A is the row map of the selected forms, J the polar pairing.
Even after a common linear parametrization P, high row rank and
low codimension force a large polar rank. -/
def Claim.polar : Prop :=
  ∀ (K I V W : Type) [Field K] [Fintype I] [Fintype V] [Fintype W]
    (A : Matrix I V K) (J : Matrix I I K) (P : Matrix V W K),
    J.rank = Fintype.card I →
    2*A.rank + 2*P.rank ≤
      (P.transpose * (A.transpose * J * A) * P).rank + Fintype.card I + 2*Fintype.card V

/-- A cell may assign its nonzero terms to classes in its own way.
If every class contains at most B terms, the number of occupied classes
over all cells times B bounds the number of globally nonzero terms.
The conclusion counts classes before cancellation within each class. -/
def Claim.classes : Prop :=
  ∀ (I D C : Type) [Fintype D] (M : Finset I) (z : D → I → ℤ) (c : D → I → C)
    (B : ℕ), (∀ i ∈ M, (∑ d, z d i) ≠ 0) →
    (∀ d j, (M.filter fun i => z d i ≠ 0 ∧ c d i = j).card ≤ B) →
    M.card ≤ (∑ d, ((M.filter fun i => z d i ≠ 0).image (c d)).card) * B

/-- For each primary assignment, acyclicity gives a permutation of
the wire cube by the residual map e. Orthogonality of different
masks persists on any subset of primary assignments. -/
def Claim.orthogonal : Prop :=
  ∀ (X I : Type) [Fintype I] (S : Finset X) (e : X → Equiv.Perm (I → Bool))
    (f : X → (I → Bool) → Bool) (a b : I → Bool), a ≠ b →
    let term := fun (m : I → Bool) x w =>
      sign (f x w) * ∏ i, sign (m i && e x w i)
    (∑ x ∈ S, ∑ w, term a x w * term b x w) = 0

end TruthMines.Results.FaultSeparation
