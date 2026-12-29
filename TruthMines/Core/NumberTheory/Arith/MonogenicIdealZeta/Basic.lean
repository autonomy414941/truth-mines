-- SPDX-License-Identifier: MIT
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TruthMines.Core.NumberTheory.Arith.Local.ResidueCard

/-! Monogenic orders on the Steinberg characteristic-polynomial fiber, with actual finite-index ideal counts and reduced coefficients. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open Polynomial
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith.Local

/-- Monic degree-`n` characteristic polynomial on the `GL_n` Steinberg–Hitchin fiber at
determinant `c ∈ R` with trace coordinates `a : Fin (n - 1) → R`:
`P_{a,c}(X) = X^n + ∑_{i < n-1} (-1)^{i+1} a_i X^{n-1-i} + (-1)^n c`. -/
def steinbergCharPoly {R : Type*} [CommRing R] (n : ℕ)
    (a : Fin (n - 1) → R) (c : R) : R[X] :=
  X ^ n +
    (∑ i : Fin (n - 1),
      C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * X ^ (n - 1 - (i : ℕ))) +
    C ((-1 : R) ^ n * c)

/-- The monogenic `R`-order `R[X] ⧸ (P_{a,c}(X))`, defined uniformly across both the regular
semisimple locus `disc(P_{a,c}) ≠ 0` and the singular discriminant locus `disc(P_{a,c}) = 0`. -/
abbrev MonogenicOrder (R : Type*) [CommRing R] (n : ℕ)
    (a : Fin (n - 1) → R) (c : R) : Type _ :=
  AdjoinRoot (steinbergCharPoly n a c)

/-- Number `N_n(a, c; k)` of ideals `I ◁ R[X] ⧸ (P_{a,c}(X))` of finite quotient cardinality
`|R_{a,c} ⧸ I| = q^k` when the residue field is finite. The defining expression uses
`Nat.card`; for infinite residue field it is not an index-by-residue-size count. -/
def localIdealCount (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) (k : ℕ) : ℕ :=
  Nat.card {I : Ideal (MonogenicOrder R n a c) //
    Nat.card (MonogenicOrder R n a c ⧸ I) = (residueCard R) ^ k}

/-- Reduced local ideal coefficient `C_n(a, c; k) = [q^{-k s}] ((1 - q^{-s}) Z_{R_{a,c}}(s))` for finite residue field. -/
def localReducedIdealCoeff (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) : ℕ → ℤ
  | 0 => (localIdealCount R n a c 0 : ℤ)
  | k + 1 => (localIdealCount R n a c (k + 1) : ℤ) - (localIdealCount R n a c k : ℤ)

theorem localIdealCount_zero {R : Type*} [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) :
    localIdealCount R n a c 0 = 1 := by
  unfold localIdealCount
  simp only [pow_zero]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⊤, by simp⟩, ?_⟩
  intro J
  apply Subtype.ext
  let : Subsingleton (MonogenicOrder R n a c ⧸ J.1) :=
    (Nat.card_eq_one_iff_unique.mp J.2).1
  exact (Ideal.eq_top_iff_one _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _))

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
