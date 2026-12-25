module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TruthMines.Core.Algebra.TensorStrength

/-!
# Statements for Arbitrarily Large Slice-Rank Loss over the Algebraic Closure

Defines the fixed characteristic-two ground field `Ground = FractionRing (MvPolynomial ℕ (ZMod 2))`,
its algebraic closure `Closure`, the binary-leg trilinear tensor family `tensor`, and the
low-degree filtration `low`, together with the settled slice-rank instability claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InseparableSlice

open MvPolynomial Finset TruthMines.Core.Algebra.TensorStrength

noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Poly := MvPolynomial ℕ (ZMod 2)
abbrev Ground := FractionRing Poly
abbrev Closure := AlgebraicClosure Ground

def variableAt {n : ℕ} (i : Fin n) : Poly := X i.val

def param {n : ℕ} (i : Fin n) : Ground := algebraMap Poly Ground (variableAt i)

def localTable {K : Type} [Field K] (t : K) : Table Bool K
  | true, true, true => t
  | true, false, false | false, true, false | false, false, true => 1
  | _, _, _ => 0

def tensor {n : ℕ} {K : Type} [Field K] (t : Fin n → K) : Table (Word n) K :=
  fun a b c => ∏ i, localTable (t i) (a i) (b i) (c i)

def bitWeight (a : Bool) : ℕ := if a then 1 else 0

def degree {n : ℕ} (a : Word n) : ℕ := ∑ i, bitWeight (a i)

def low (m : ℕ) : Finset (Word (3 * m)) := univ.filter (fun a => degree a ≤ m)

/-- A quantitative family over the same ground field in every dimension. -/
def Claim.rank_bounds : Prop :=
  ∀ m : ℕ,
    let T := tensor (param (n := 3 * m))
    2 ^ (3 * m) ≤ sliceRank T ∧
    sliceRank (changeField T : Table (Word (3 * m)) Closure) ≤ 3 * (low m).card

/-- Negative answer to the arbitrary-field version of Adiprasito–Kazhdan–Ziegler
Conjecture 1.16, using just the span of a single trilinear form. -/
def Claim.unbounded_loss : Prop :=
  ∀ C : ℕ,
    ∃ (n : ℕ) (T : Table (Word n) Ground),
      C * sliceRank (changeField T : Table (Word n) Closure) < sliceRank T

end

end TruthMines.Results.InseparableSlice
