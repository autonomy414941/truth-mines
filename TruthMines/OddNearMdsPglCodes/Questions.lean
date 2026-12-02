import TruthMines.Frontier
import TruthMines.OddNearMdsPglCodes.MainTheorems

/-!
# Named Questions and Frontier for Odd-Characteristic `PGL(2, q)`-Invariant Near-MDS Codes

This module registers the settled classification and `4`-design refutation resolving Problem 1(2)
(`prob:classify(2)`) of Jae-Hyun Baek and Jon-Lark Kim, *A second infinite family of near-MDS codes
holding 4-designs* (`arXiv:2611.39596`), together with the remaining open Problem 1(1)
(`prob:classify(1)`) on characteristic-`2` Moore exponent triples `{0, 1, j}`.

## Settled
* `OddPglMonomialNearMdsDimSixClassification` (**proved**): over odd finite fields `F`, `|F| = 9`
  and `canonicalCodeNine F` (up to diagonal rescaling) is the unique `6`-dimensional near-MDS code
  on `PG(1, F)` invariant under a monomial `PGL(2, F)`-action inducing the natural Möbius action.
* `OddPglMonomialNearMdsDimSixNoFourDesign` (**proved**): no weight shell of any such code or its
  dual forms a nontrivial `4`-design.

## Open next question
* `CharTwoMooreExponentTripleArithmeticProgression`: Problem 1(1) of `arXiv:2611.39596` — for every
  `h ≥ 5` and `2 ≤ j ≤ h - 2`, if `{0, 1, j}` is a Moore exponent set for `q = 2` and `n = h`, then
  `{0, 1, j}` is an arithmetic progression modulo `h`.
-/

set_option autoImplicit false

namespace TruthMines.OddNearMdsPglCodes

open _root_.OddNearMdsPglCodes

/-! ## Settled questions -/

/-- Complete classification of `6`-dimensional near-MDS codes on `PG(1, F)` over odd finite fields
`F` invariant under a monomial `PGL(2, F)`-action inducing the natural Möbius action: `|F| = 9` and
the code is diagonally rescaling-equivalent to `canonicalCodeNine F`, and conversely
`canonicalCodeNine F` realizes this property whenever `|F| = 9`. -/
@[open_question, search_keys "2611.39596" "Baek" "Kim" "near-MDS" "PGL(2,q)"]
def OddPglMonomialNearMdsDimSixClassification : Prop :=
  (∀ (F : Type) [Field F] [Fintype F],
    Odd (Fintype.card F) →
    ∀ (action : PglMonomialAction F) (code : Submodule F (ProjLine F → F)),
      IsPglInvariant action code →
      Module.finrank F code = 6 →
      IsNearMds code →
      Fintype.card F = 9 ∧ IsDiagRescaleEquiv code (canonicalCodeNine F)) ∧
  (∀ (F : Type) [Field F] [Fintype F],
    Fintype.card F = 9 →
    Module.finrank F (canonicalCodeNine F) = 6 ∧
    IsNearMds (canonicalCodeNine F) ∧
    ∃ action : PglMonomialAction F, IsPglInvariant action (canonicalCodeNine F))

/-- Proof of `OddPglMonomialNearMdsDimSixClassification`. -/
theorem oddPglMonomialNearMdsDimSixClassification_proved :
    OddPglMonomialNearMdsDimSixClassification :=
  ⟨fun _ _ _ hodd action code hinv hrank hnmds =>
      odd_pgl_invariant_dimSix_nearMds_unique hodd action code hinv hrank hnmds,
   fun _ _ _ hcard =>
      exists_pgl_invariant_dimSix_nearMds_over_nine hcard⟩

/-- Non-existence of nontrivial `4`-designs across all weight shells of every `6`-dimensional
near-MDS code on `PG(1, F)` over an odd finite field `F` invariant under a monomial
`PGL(2, F)`-action inducing the natural Möbius action, and across all weight shells of its dual. -/
@[open_question, search_keys "2611.39596" "Baek" "Kim" "near-MDS" "PGL(2,q)"]
def OddPglMonomialNearMdsDimSixNoFourDesign : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    Odd (Fintype.card F) →
    ∀ (action : PglMonomialAction F) (code : Submodule F (ProjLine F → F)),
      IsPglInvariant action code →
      Module.finrank F code = 6 →
      IsNearMds code →
      ∀ wt : ℕ,
        ¬ IsNontrivialTDesign 4 wt (weightShell code wt) ∧
        ¬ IsNontrivialTDesign 4 wt (weightShell (dualCode code) wt)

/-- Proof of `OddPglMonomialNearMdsDimSixNoFourDesign`. -/
theorem oddPglMonomialNearMdsDimSixNoFourDesign_proved :
    OddPglMonomialNearMdsDimSixNoFourDesign :=
  fun _ _ _ hodd action code hinv hrank hnmds wt =>
    odd_pgl_invariant_dimSix_nearMds_no_nontrivial_fourDesign hodd action code hinv hrank hnmds wt

/-! ## Open follow-up question -/

/-- `{0, 1, exp}` is a Moore exponent set for `q = 2` and `n = height` (`arXiv:2611.39596`,
Section 5.2 (Remark `rem:moore`) and Section 7.3): over every finite field `F` of order `2 ^ height`, the `3 × 3`
Moore matrix `[[α, β, γ], [α^2, β^2, γ^2], [α^(2^exp), β^(2^exp), γ^(2^exp)]]` is nonsingular
whenever `α, β, γ ∈ F` are `𝔽_2`-linearly independent. -/
def IsCharTwoMooreExponentTriple (height exp : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    Fintype.card F = 2 ^ height →
    ∀ (alpha beta gamma : F),
      (∀ (useAlpha useBeta useGamma : Bool),
        (if useAlpha then alpha else 0) +
          (if useBeta then beta else 0) +
          (if useGamma then gamma else 0) = 0 →
        useAlpha = false ∧ useBeta = false ∧ useGamma = false) →
      Matrix.det
        (![![alpha, beta, gamma],
           ![alpha ^ 2, beta ^ 2, gamma ^ 2],
           ![alpha ^ (2 ^ exp), beta ^ (2 ^ exp), gamma ^ (2 ^ exp)]] : Matrix (Fin 3) (Fin 3) F) ≠ 0

/-- Problem 1(1) of Baek and Kim (`arXiv:2611.39596`, `prob:classify(1)`): for every `height ≥ 5`
and `2 ≤ exp ≤ height - 2`, if `{0, 1, exp}` is a Moore exponent set for `q = 2` and `n = height`,
then `{0, 1, exp}` is an arithmetic progression modulo `height`. -/
@[open_question, search_keys "2611.39596" "Baek" "Kim" "near-MDS" "PGL(2,q)" "Moore exponent set"]
def CharTwoMooreExponentTripleArithmeticProgression : Prop :=
  ∀ (height exp : ℕ),
    5 ≤ height →
    2 ≤ exp →
    exp ≤ height - 2 →
    IsCharTwoMooreExponentTriple height exp →
    ∃ start diff : ZMod height,
      ({(0 : ZMod height), 1, (exp : ZMod height)} : Finset (ZMod height)) =
        {start, start + diff, start + 2 * diff}

end TruthMines.OddNearMdsPglCodes
