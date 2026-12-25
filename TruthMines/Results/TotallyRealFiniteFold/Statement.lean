module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Halting
public import Mathlib.Computability.PartrecCode
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Statements for Finite-Fold Diophantine Representations over Totally Real Integer Rings

Declares signed natural-number coordinates (`slot`, `coeff`, `decode`) in an integral basis
of a number field and the main claim (`Claim.finite_fold`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Module MvPolynomial

def slot {n d : ℕ} (i : Fin n) (j : Fin d) (s : Fin 2) : Fin (n * (d * 2)) :=
  finProdFinEquiv (i, finProdFinEquiv (j, s))

def coeff {n d : ℕ} (a : Fin (n * (d * 2)) → ℕ) (i : Fin n) (j : Fin d) : ℤ :=
  (a (slot i j 0) : ℤ) - a (slot i j 1)

/-- The input convention for computable enumerability is the full inverse
image under this map. The two entries at each slot may be arbitrary. -/
def decode {K : Type*} [Field K] {n d : ℕ}
    (b : Basis (Fin d) ℤ (𝓞 K)) (a : Fin (n * (d * 2)) → ℕ) (i : Fin n) : 𝓞 K :=
  ∑ j : Fin d, coeff a i j • b j

/-- Finite-fold representation for every computably enumerable relation
over a totally real integer ring. The hypothesis uses Mathlib's `REPred`
on the full inverse image in signed natural coordinates of the given
integral basis. No witness variable is excluded from the finiteness clause. -/
def Claim.finite_fold.{u} : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] [IsTotallyReal K] {n d : ℕ}
    (b : Basis (Fin d) ℤ (𝓞 K)) (S : Set (Fin n → 𝓞 K)),
    REPred (fun a => decode b a ∈ S) →
    ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) (𝓞 K)), ∀ x : Fin n → 𝓞 K,
      (x ∈ S ↔ ∃ w : Fin m → 𝓞 K, eval (Sum.elim x w) P = 0) ∧
      {w : Fin m → 𝓞 K | eval (Sum.elim x w) P = 0}.Finite

end TruthMines.Results.TotallyRealFiniteFold
