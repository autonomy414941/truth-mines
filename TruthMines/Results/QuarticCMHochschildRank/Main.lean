module

public import TruthMines.Results.QuarticCMHochschildRank.Basic
public import TruthMines.Results.QuarticCMHochschildRank.MatrixModel
public import TruthMines.Results.QuarticCMHochschildRank.WeightBridge
public import TruthMines.Results.QuarticCMHochschildRank.Elimination
public import TruthMines.Results.QuarticCMHochschildRank.Witness

/-!
# Codimension-Two Chern–Hankel Identities Force Maximal Hochschild Contraction Rank `112`

This file proves the main theorems of the `QuarticCMHochschildRank` package directly on Mathlib's
`DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)` and its canonical degree-2
Hochschild–Kostant–Rosenberg contraction rank `hochschildContractionRank2`:

1. `hochschildContractionRank2_eq_contractionNumber`: Weight-space decomposition theorem proving
   that over any characteristic-zero field `K`, for all `u ≠ 0`, `v ≠ 0`, and
   `e : Matrix (Fin 5) (Fin 5) K`, the exterior-algebra degree-2 Hochschild contraction rank
   `hochschildContractionRank2 (quarticCMCharacter u v e)` equals the rescaled block-rank sum
   `contractionNumber u v e = 72 + 16 μ + 4(rk H₁ + rk H₂) + rk K₁ + rk K₂` matching
   Bhattacharjee–Bhattacharya, *Secant Objects for Weil Classes on Abelian Varieties*
   (`https://www.preprints.org/manuscript/202611.0672`, Theorem 41, where the `15` general values
   `64 + 16 μ + 4(ρ₁ + ρ₂) + R₁ + R₂` satisfy `ρ_i = rk H_i` and `R_i = 4 + rk K_i`, and
   `Corollary 16(ii)` restricts Galois-conjugate polynomial parts `e_{ji} = ι(e_{ij})` to the `9`
   candidate ranks `{80, 88, 94, 95, 96, 104, 110, 111, 112}`).
2. `quartic_cm_lci_forces_hochschild_rank_112`: Headline exterior-algebra classification theorem —
   over any characteristic-zero field `K` with ring equivalence `σ : K ≃+* K`, parameter `u : K`
   satisfying `∀ x : K, x ^ 2 + u ≠ 0`, and `σ`-Hermitian `5 × 5` matrix `e`, if a Chern series
   `c : ℕ → DolbeaultCohomology K 8` satisfying Newton's recursion
   `IsChernSeriesThrough K 6 (quarticCMCharDeg u (σ u) e) c` (taken through degree `6` to align with
   `HasChernMinor c 3 5` in the witness below; for a fixed character `quarticCMCharDeg u (σ u) e`,
   whose degree-`6` term is determined by `e`, `c 6` is uniquely determined in characteristic zero by
   Newton's recursion from `c 0, …, c 5` and the character components `γ₁, …, γ₆`) obeys the
   codimension-two regular-immersion Hankel identities `HasChernMinor c 3 3`, `HasChernMinor c 3 4`,
   and `e 1 0 = 0 → HasChernMinor c 4 4`,
   then `hochschildContractionRank2 (quarticCMCharacter u (σ u) e) = 112`. Whereas
   Bhattacharjee–Bhattacharya Proposition 37 proves via Weil tori that characters in the corner span
   `span{θ₁^i θ₂^j : i, j ∈ {0, 4}}` (including the constant rank-`80`, corner rank-`88`, and corner
   rank-`104` shapes) have non-injective semiregularity map and strict inequality
   `dim Ext²(E, E) > r(ch E)` — and only restricts rank `88` to separated linear or exponential
   shapes under the additional equality hypothesis `dim Ext²(E, E) = r(ch E) = 88` —
   `quartic_cm_lci_forces_hochschild_rank_112` eliminates all sub-`112` contraction ranks directly
   at the level of `r(γ)` without assuming `dim Ext² = r(γ)`.
3. `qSqrt6_quartic_cm_lci_rank_112_witness`: Explicit algebraic sharpness and non-vacuity witness
   over the concrete quadratic field `QSqrt6` (`ℚ(√6)`) with Galois involution `qSqrt6Conj`,
   `qSqrt6ParamU = 1 / 12`, and `qSqrt6WitnessEntry` (`e 0 0 = 1`), satisfying all hypotheses of
   `quartic_cm_lci_forces_hochschild_rank_112` together with all four codimension-two Hankel
   identities `(3, 3)`, `(3, 4)`, `(3, 5)`, and `(4, 4)` in `DolbeaultCohomology QSqrt6 8`, and
   achieving `hochschildContractionRank2 = 112`.

**Scope note.** All formal theorems in this package are proved strictly on the exterior-algebra
cohomology and polyvector model `DolbeaultCohomology K 8`. Passing from a geometric codimension-two
regular immersion `Z ↪ A` and twisted ideal sheaf `E = I_Z ⊗ L` on an eight-dimensional quartic-CM
abelian variety `A` to these Chern–Hankel hypotheses and to `dim Ext²(E, E) ≥ 112` (via
Grothendieck–Riemann–Roch and the Atiyah–Hochschild trace map) is external geometric motivation
outside the formal statements, and `qSqrt6_quartic_cm_lci_rank_112_witness` establishes algebraic
non-vacuity and sharpness on `DolbeaultCohomology QSqrt6 8` rather than geometric realizability by a
smooth subvariety.
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

/-- **Weight-Space Bridge Theorem**: On the `16`-generator exterior algebra
`DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)` over any characteristic-zero
field `K`, the degree-2 Hochschild contraction rank
`hochschildContractionRank2 (quarticCMCharacter u v e)` of any two-place quartic-CM character with
`u ≠ 0` and `v ≠ 0` equals the finite block-rank invariant `contractionNumber u v e`. -/
theorem hochschildContractionRank2_eq_contractionNumber
    {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    hochschildContractionRank2 (quarticCMCharacter u v e) = contractionNumber u v e :=
  hochschildContractionRank2_eq_contractionNumber_proof hu hv e

/-- **Headline Exterior-Algebra Classification Theorem**: In the Dolbeault exterior algebra
`DolbeaultCohomology K 8` over any characteristic-zero field `K` with ring equivalence
`σ : K ≃+* K` and `∀ x : K, x ^ 2 + u ≠ 0`, the codimension-two regular-immersion Chern–Hankel
identities `(3, 3)`, `(3, 4)`, and (`e 1 0 = 0 → (4, 4)`) force the degree-2 Hochschild contraction
rank of every `σ`-Hermitian two-place quartic-CM character `quarticCMCharacter u (σ u) e` to equal
the maximum `112`. -/
theorem quartic_cm_lci_forces_hochschild_rank_112
    {K : Type*} [Field K] [CharZero K]
    (σ : K ≃+* K) (u : K) (e : Entry K)
    (c : ℕ → DolbeaultCohomology K 8)
    (hu_nonsq : ∀ x : K, x ^ 2 + u ≠ 0)
    (he_herm : ∀ i j : Fin 5, σ (e i j) = e j i)
    (hc_newton : IsChernSeriesThrough K 6 (quarticCMCharDeg u (σ u) e) c)
    (h33 : HasChernMinor c 3 3)
    (h34 : HasChernMinor c 3 4)
    (h44 : e 1 0 = 0 → HasChernMinor c 4 4) :
    hochschildContractionRank2 (quarticCMCharacter u (σ u) e) = 112 := by
  have hu : u ≠ 0 := fun h0 => hu_nonsq 0 (by simp [h0])
  have hv : σ u ≠ 0 := by
    intro h0
    exact hu (σ.injective (by rw [h0, map_zero]))
  rw [hochschildContractionRank2_eq_contractionNumber hu hv e]
  exact contractionNumber_eq_112_of_lci_minors σ u e c hu_nonsq he_herm hc_newton h33 h34 h44

/-- **Explicit `ℚ(√6)` Algebraic Sharpness and Non-Vacuity Witness**: On the concrete quadratic
field `QSqrt6` (`ℚ(√6)`) with `ℚ`-fixing Galois involution `qSqrt6Conj`, parameter
`qSqrt6ParamU = 1 / 12`, `qSqrt6Conj`-Hermitian coefficient matrix `qSqrt6WitnessEntry`
(`qSqrt6WitnessEntry 0 0 = 1`), and Chern series `qSqrt6ChernSeries` in
`DolbeaultCohomology QSqrt6 8`, all hypotheses of `quartic_cm_lci_forces_hochschild_rank_112` hold
together with all four codimension-two regular-immersion Hankel identities `(3, 3)`, `(3, 4)`,
`(3, 5)`, and `(4, 4)`, and the exterior-algebra Hochschild contraction rank equals `112`. -/
theorem qSqrt6_quartic_cm_lci_rank_112_witness :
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
      (quarticCMCharacter qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry) = 112 := by
  have hu : qSqrt6ParamU ≠ 0 := fun h0 => qSqrt6ParamU_nonsq 0 (by simp [h0])
  have hv : qSqrt6Conj qSqrt6ParamU ≠ 0 :=
    fun h0 => hu (qSqrt6Conj.injective (by rw [h0, map_zero]))
  exact qSqrt6_quartic_cm_lci_rank_112_witness_of_bridge
    (hochschildContractionRank2_eq_contractionNumber hu hv qSqrt6WitnessEntry)

end TruthMines.QuarticCMHochschildRank
