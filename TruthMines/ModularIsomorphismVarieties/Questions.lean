import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import TruthMines.Frontier
import TruthMines.ModularIsomorphismVarieties.MainTheorems

/-!
# Named Questions and Frontier for Modular Isomorphism Varieties

This module registers the settled general-field theorems for the characteristic-2 varieties
`V_F(g_{r,k}, h_r)` studied in Diego García-Lucas and Leo Margolis, *On the Modular Isomorphism
Problem for groups of nilpotency class 2 with cyclic center* (`arXiv:2306.06957`, Problem 5.6),
and Chih-Chiang Kao and Wei-Liang Sun, *Rational point counts arising in the modular isomorphism
problem* (`arXiv:2611.38589`), together with the open general characteristic-`p` finite-field
linear-equivalence reduction question.

## Settled
* `GarciaLucasMargolisProblemFiveSix` (**proved**): exact resolution of Problem 5.6 of
  `arXiv:2306.06957` over every characteristic-2 field containing a root of `ω ^ 2 + ω + 1 = 0`
  and every `r ≥ 2`.
* `CharTwoModularIsomorphismVarietiesNonEquivalent` (**proved**): linear non-equivalence of
  `V_F(f_r, h_r)` and `V_F(g_r, h_r)` over every characteristic-2 field and every `r ≥ 1`.
* `CharTwoShiftedVarietiesParityClassification` (**proved**): complete `GL_{2r}(F)` parity
  classification of `V_F(g_{r,k}, h_r)` for all `0 ≤ kLeft, kRight ≤ r` (`r ≥ 1`) over every
  characteristic-2 field.

## Open next questions
* `CharPPolynomialVarietyFiniteFieldLinearReduction`: whether `GL_n(F)`-equivalence of two
  `ZMod p`-defined polynomial zero sets over an arbitrary characteristic-`p` field `F` always
  descends to `GL_n(E)`-equivalence over some finite field `E` of characteristic `p`.
-/

set_option autoImplicit false

namespace TruthMines.ModularIsomorphismVarieties

open _root_.ModularIsomorphismVarieties

/-! ## Settled questions -/

/-- García-Lucas and Margolis (`arXiv:2306.06957`, Problem 5.6): for every field `F` of
characteristic `2` containing a root of `ω ^ 2 + ω + 1 = 0` and every `r ≥ 2`, the varieties
`commonZeros evalHyperbolic` and `commonZeros evalElliptic` are not `GL_{2r}(F)`-equivalent. -/
@[open_question, search_keys "2306.06957" "2611.38589" "Garcia-Lucas" "Margolis"
  "modular isomorphism"]
def GarciaLucasMargolisProblemFiveSix : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r : ℕ), 2 ≤ r → (∃ ω : F, ω ^ 2 + ω + 1 = 0) →
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r))

/-- Proof of `GarciaLucasMargolisProblemFiveSix`. -/
theorem garciaLucasMargolisProblemFiveSix_proved : GarciaLucasMargolisProblemFiveSix :=
  fun _ _ _ _ hr hCube => garciaLucas_margolis_problem_five_six hr hCube

/-- Over every field `F` of characteristic `2` (finite, infinite, algebraic, transcendental, or
imperfect) and every `r ≥ 1`, `commonZeros evalHyperbolic` and `commonZeros evalElliptic` are not
`GL_{2r}(F)`-equivalent. -/
@[open_question, search_keys "2306.06957" "2611.38589" "Garcia-Lucas" "Margolis"
  "modular isomorphism"]
def CharTwoModularIsomorphismVarietiesNonEquivalent : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r : ℕ), 1 ≤ r →
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r))

/-- Proof of `CharTwoModularIsomorphismVarietiesNonEquivalent`. -/
theorem charTwoModularIsomorphismVarietiesNonEquivalent_proved :
    CharTwoModularIsomorphismVarietiesNonEquivalent :=
  fun _ _ _ _ hr => no_linearEquiv_modularIsomorphism_varieties hr

/-- Complete `GL_{2r}(F)` parity classification of Kao and Sun's characteristic-2 varieties
`V_F(g_{r,k}, h_r)`: for every field `F` of characteristic `2`, every `1 ≤ r`, and all
`kLeft, kRight ≤ r`, linear equivalence holds iff `kLeft % 2 = kRight % 2`. -/
@[open_question, search_keys "2306.06957" "2611.38589" "Garcia-Lucas" "Margolis"
  "modular isomorphism"]
def CharTwoShiftedVarietiesParityClassification : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r kLeft kRight : ℕ),
    1 ≤ r → kLeft ≤ r → kRight ≤ r →
      ((∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
        φ '' commonZeros (evalShifted kLeft) = commonZeros (evalShifted kRight)) ↔
        kLeft % 2 = kRight % 2)

/-- Proof of `CharTwoShiftedVarietiesParityClassification`. -/
theorem charTwoShiftedVarietiesParityClassification_proved :
    CharTwoShiftedVarietiesParityClassification :=
  fun _ _ _ _ _ _ hr hLeft hRight => linearEquiv_shiftedVarieties_iff_parity hr hLeft hRight

/-! ## Open next questions -/

/-- General characteristic-`p` finite-field linear-equivalence reduction question (motivated by
lifting finite-field non-equivalence results such as Kao and Sun, `arXiv:2611.38589`, to arbitrary
fields of characteristic `p`): if two finite sets of polynomials over `ZMod p` in `n` variables have
`GL_n(F)`-equivalent common zero sets over some field `F` of characteristic `p`, must there exist a
finite field `E` of characteristic `p` over which their common zero sets are `GL_n(E)`-equivalent? -/
@[open_question, search_keys "2306.06957" "2611.38589" "Garcia-Lucas" "Margolis"
  "modular isomorphism"]
def CharPPolynomialVarietyFiniteFieldLinearReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ)
    (polyLeft polyRight : Finset (MvPolynomial (Fin n) (ZMod p)))
    (F : Type) [Field F] [CharP F p],
    (∃ φ : (Fin n → F) ≃ₗ[F] (Fin n → F),
      φ '' {x | ∀ poly ∈ polyLeft,
        MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) F) x poly = 0} =
      {x | ∀ poly ∈ polyRight,
        MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) F) x poly = 0}) →
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : CharP E p),
      ∃ ψ : (Fin n → E) ≃ₗ[E] (Fin n → E),
        ψ '' {x | ∀ poly ∈ polyLeft,
          MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) E) x poly = 0} =
        {x | ∀ poly ∈ polyRight,
          MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) E) x poly = 0}

end TruthMines.ModularIsomorphismVarieties
