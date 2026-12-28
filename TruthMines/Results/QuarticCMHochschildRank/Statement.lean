module

public import TruthMines.Results.QuarticCMHochschildRank.Statement.Basic
public import TruthMines.Results.QuarticCMHochschildRank.Statement.MatrixModel
public import TruthMines.Results.QuarticCMHochschildRank.Statement.WitnessDefs

/-!
# Statements for Quartic CM Hochschild Contraction Rank `112`

Declares `Claim.hochschildContractionRank2_eq_contractionNumber`,
`Claim.quartic_cm_lci_forces_hochschild_rank_112`, and
`Claim.qSqrt6_quartic_cm_lci_rank_112_witness`, matching `Main.lean` verbatim.
-/

@[expose] public section

namespace TruthMines.Results.QuarticCMHochschildRank

open TruthMines.QuarticCMHochschildRank

/-- **Weight-Space Bridge Theorem**: On the `16`-generator exterior algebra
`DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)` over any characteristic-zero
field `K`, the degree-2 Hochschild contraction rank
`hochschildContractionRank2 (quarticCMCharacter u v e)` of any two-place quartic-CM character with
`u ≠ 0` and `v ≠ 0` equals the finite block-rank invariant `contractionNumber u v e`. -/
def Claim.hochschildContractionRank2_eq_contractionNumber : Prop :=
  ∀ {K : Type*} [Field K] [CharZero K]
    {u v : K} (_hu : u ≠ 0) (_hv : v ≠ 0) (e : Entry K),
    hochschildContractionRank2 (quarticCMCharacter u v e) = contractionNumber u v e

/-- **Headline Exterior-Algebra Classification Theorem**: In the Dolbeault exterior algebra
`DolbeaultCohomology K 8` over any characteristic-zero field `K` with ring equivalence
`σ : K ≃+* K` and `∀ x : K, x ^ 2 + u ≠ 0`, the codimension-two regular-immersion Chern–Hankel
identities `(3, 3)`, `(3, 4)`, and (`e 1 0 = 0 → (4, 4)`) force the degree-2 Hochschild contraction
rank of every `σ`-Hermitian two-place quartic-CM character `quarticCMCharacter u (σ u) e` to equal
the maximum `112`. -/
def Claim.quartic_cm_lci_forces_hochschild_rank_112 : Prop :=
  ∀ {K : Type*} [Field K] [CharZero K]
    (σ : K ≃+* K) (u : K) (e : Entry K)
    (c : ℕ → DolbeaultCohomology K 8)
    (_hu_nonsq : ∀ x : K, x ^ 2 + u ≠ 0)
    (_he_herm : ∀ i j : Fin 5, σ (e i j) = e j i)
    (_hc_newton : IsChernSeriesThrough K 6 (quarticCMCharDeg u (σ u) e) c)
    (_h33 : HasChernMinor c 3 3)
    (_h34 : HasChernMinor c 3 4)
    (_h44 : e 1 0 = 0 → HasChernMinor c 4 4),
    hochschildContractionRank2 (quarticCMCharacter u (σ u) e) = 112

/-- **Explicit `ℚ(√6)` Algebraic Sharpness and Non-Vacuity Witness**: On the concrete quadratic
field `QSqrt6` (`ℚ(√6)`) with `ℚ`-fixing Galois involution `qSqrt6Conj`, parameter
`qSqrt6ParamU = 1 / 12`, `qSqrt6Conj`-Hermitian coefficient matrix `qSqrt6WitnessEntry`
(`qSqrt6WitnessEntry 0 0 = 1`), and Chern series `qSqrt6ChernSeries` in
`DolbeaultCohomology QSqrt6 8`, all hypotheses of `quartic_cm_lci_forces_hochschild_rank_112` hold
together with all four codimension-two regular-immersion Hankel identities `(3, 3)`, `(3, 4)`,
`(3, 5)`, and `(4, 4)`, and the exterior-algebra Hochschild contraction rank equals `112`. -/
def Claim.qSqrt6_quartic_cm_lci_rank_112_witness : Prop :=
  (∀ x : QSqrt6, qSqrt6Conj (qSqrt6Conj x) = x) ∧
  (∀ x : QSqrt6, qSqrt6Conj x = x → ∃ t : ℚ, (t : QSqrt6) = x) ∧
  (∀ x : QSqrt6, x ^ 2 + qSqrt6ParamU ≠ 0) ∧
  (∀ i j : Fin 5, qSqrt6Conj (qSqrt6WitnessEntry i j) = qSqrt6WitnessEntry j i) ∧
  qSqrt6WitnessEntry 0 0 = 1 ∧
  IsChernSeriesThrough QSqrt6 6
    (quarticCMCharDeg qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry)
    qSqrt6ChernSeries ∧
  HasChernMinor qSqrt6ChernSeries 3 3 ∧
  HasChernMinor qSqrt6ChernSeries 3 4 ∧
  HasChernMinor qSqrt6ChernSeries 3 5 ∧
  HasChernMinor qSqrt6ChernSeries 4 4 ∧
  hochschildContractionRank2
    (quarticCMCharacter qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry) = 112

end TruthMines.Results.QuarticCMHochschildRank
