module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Definitions and Claims for Modular Isomorphism Varieties in Characteristic Two

Defines the quadratic and cubic forms `evalHyperbolic`, `evalShifted`, `evalElliptic`, `evalCubic`,
and `commonZeros` on `Fin (2 * r) → F`, together with all proved headline claims settling
García-Lucas–Margolis Problem 5.6 (`arXiv:2306.06957`) and Kao–Sun's characteristic-2 parity
classification (`arXiv:2611.38589`).

Note: The unproved open follow-up definition `CharPPolynomialVarietyFiniteFieldLinearReduction`
from the retired `Questions.lean` frontier workflow is omitted from `Statement.lean` and retained
as prose in `README.md`.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.Results.ModularIsomorphismVarieties

/-- Hyperbolic quadratic form `f_r` directly on `Fin (2 * r) → F`. -/
def evalHyperbolic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  ∑ i : Fin r, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩

/-- `k`-shifted quadratic form `g_{r,k}` directly on `Fin (2 * r) → F`. -/
def evalShifted {F : Type*} [Semiring F] {r : ℕ} (k : ℕ) (x : Fin (2 * r) → F) : F :=
  (∑ i : Fin r,
    if i.val < k then (x ⟨2 * i.val, by omega⟩) ^ 2 + (x ⟨2 * i.val + 1, by omega⟩) ^ 2 else 0) +
    evalHyperbolic x

/-- Elliptic quadratic form `g_r = g_{r,1}` directly on `Fin (2 * r) → F`. -/
def evalElliptic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  evalShifted 1 x

/-- Cubic form `h_r` directly on `Fin (2 * r) → F`. -/
def evalCubic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  ∑ i : Fin r,
    x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ *
      (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩)

/-- Common zero locus `{x | q x = 0 ∧ evalCubic x = 0}` in `Fin (2 * r) → F`. -/
def commonZeros {F : Type*} [Semiring F] {r : ℕ}
    (q : (Fin (2 * r) → F) → F) : Set (Fin (2 * r) → F) :=
  {x | q x = 0 ∧ evalCubic x = 0}

/-- García-Lucas and Margolis (`arXiv:2306.06957`, Problem 5.6) at `Type 0`. -/
def GarciaLucasMargolisProblem5_6 : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r : ℕ), 2 ≤ r → (∃ ω : F, ω ^ 2 + ω + 1 = 0) →
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r))

/-- Linear non-equivalence of `commonZeros evalHyperbolic` and `commonZeros evalElliptic` over
every characteristic-2 field `F : Type` and every `r ≥ 1`. -/
def Char2ModularIsomorphismVarietiesNonEquivalent : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r : ℕ), 1 ≤ r →
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r))

/-- Complete `GL_{2r}(F)` parity classification of `V_F(g_{r,k}, h_r)` over `F : Type`. -/
def Char2ShiftedVarietiesParityClassification : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r kLeft kRight : ℕ),
    1 ≤ r → kLeft ≤ r → kRight ≤ r →
      ((∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
        φ '' commonZeros (evalShifted kLeft) = commonZeros (evalShifted kRight)) ↔
        kLeft % 2 = kRight % 2)

/-- Over every field `F` of characteristic `2` and every `r ≥ 1`, `commonZeros evalElliptic`
contains no `r`-dimensional `F`-linear subspace. -/
def Claim.no_halfDim_subspace_in_elliptic_variety.{u} : Prop :=
  ∀ {F : Type u} [Field F] [CharP F 2] {r : ℕ}, 1 ≤ r →
    ¬ ∃ L : Submodule F (Fin (2 * r) → F),
      Module.finrank F L = r ∧ ∀ x ∈ L, x ∈ commonZeros (evalElliptic (F := F) (r := r))

/-- Over every field `F` of characteristic `2` and every `r ≥ 1`, `commonZeros evalHyperbolic` and
`commonZeros evalElliptic` are not `GL_{2r}(F)`-equivalent. -/
def Claim.no_linearEquiv_modularIsomorphism_varieties.{u} : Prop :=
  ∀ {F : Type u} [Field F] [CharP F 2] {r : ℕ}, 1 ≤ r →
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r))

/-- Resolution of García-Lucas and Margolis (`arXiv:2306.06957`, Problem 5.6). -/
def Claim.garciaLucas_margolis_problem_5_6.{u} : Prop :=
  ∀ {F : Type u} [Field F] [CharP F 2] {r : ℕ},
    2 ≤ r → (∃ ω : F, ω ^ 2 + ω + 1 = 0) →
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r))

/-- Complete `GL_{2r}(F)` parity classification of Kao and Sun's characteristic-2 varieties. -/
def Claim.linearEquiv_shiftedVarieties_iff_parity.{u} : Prop :=
  ∀ {F : Type u} [Field F] [CharP F 2] {r kLeft kRight : ℕ},
    1 ≤ r → kLeft ≤ r → kRight ≤ r →
    ((∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalShifted kLeft) = commonZeros (evalShifted kRight)) ↔
      kLeft % 2 = kRight % 2)

/-- Settled question wrapper (`GarciaLucasMargolisProblem5_6`). -/
def Claim.garciaLucasMargolisProblem5_6 : Prop :=
  GarciaLucasMargolisProblem5_6

/-- Settled question wrapper (`Char2ModularIsomorphismVarietiesNonEquivalent`). -/
def Claim.char2ModularIsomorphismVarietiesNonEquivalent : Prop :=
  Char2ModularIsomorphismVarietiesNonEquivalent

/-- Settled question wrapper (`Char2ShiftedVarietiesParityClassification`). -/
def Claim.char2ShiftedVarietiesParityClassification : Prop :=
  Char2ShiftedVarietiesParityClassification

end TruthMines.Results.ModularIsomorphismVarieties
