import TruthMines.Frontier
import TruthMines.DixmierConjecture.WeylAlgebraFoundation
import TruthMines.DixmierConjecture.HigherRankRefutationAndJacobianBridge
import TruthMines.DixmierConjecture.MatrixMoritaAndKontsevichObstruction
import TruthMines.DixmierConjecture.FractionalWeylAndMultiRootWronskian
import TruthMines.DixmierConjecture.MinimalCounterexampleDegreeBounds

/-!
# Frontier Questions for the Dixmier Conjecture on Weyl Algebras

Jacques Dixmier (*Bull. Soc. Math. France* 96 (1968), 209–242, Problem 1) asked whether every
`K`-algebra endomorphism of the first Weyl algebra `A_1(K)` over a characteristic-zero field `K`
is automatically an automorphism, and more generally whether every `K`-algebra endomorphism of the
rank-`n` Weyl algebra `A_n(K)` is surjective (`End_K(A_n(K)) = Aut_K(A_n(K))`).

While Tsuchimoto (*J. Math. Sci. Univ. Tokyo* 12 (2005), 419–499), Belov-Kanel & Kontsevich
(*Invent. Math.* 167 (2007), 395–412), and Adjamagbo & van den Essen (*Invent. Math.* 168 (2007),
423–428) established the implication `DC_n → JC_n` (and stable equivalence `DC_∞ ↔ JC_∞`),
Levent Alpöge (`arXiv:2602.07257`, 2026) refuted `DC_n` for all ranks `n ≥ 3` over every
characteristic-zero field, leaving `DC_1` (`A_1(K)`) and `DC_2` (`A_2(K)`), together with the
Kanel-Belov & Fedorov matrix generalization `End_K(M_2(A_1(K))) = Aut_K(M_2(A_1(K)))`
(`arXiv:2610.33919`, November 2026), as the central open frontiers.

For `DC_1`, Guccione, Guccione, and Valqui (*J. Algebra* 399 (2014), 581–633, `arXiv:1111.6100`)
reduced any minimal counterexample pair `(P, Q) ∈ A_1(K)²` (`[P, Q] = 1`, total degrees
`(m B, n B)` with `gcd(m, n) = 1`, `m, n ≥ 2`, `B = gcd(deg P, deg Q)`) to a crossing-corner
Newton-polygon descent in fractional Weyl extensions `A_1^{(ℓ)}(K) = K[X^{±1/ℓ}][Y; X ∂_X]` and
proved `B > 15`. By proving an exact multi-root Wronskian logarithmic-residue obstruction, a
single-linear-factor Wronskian integer-pole obstruction, starting-`Y` self-bracket rigidity
`jStart ≤ 1`, and an unconditional Bézout upper bound terminating all unbounded-depth
vanishing-commutator continuations, this package establishes new unconditional exclusions beyond
`15` (`u + v ∉ {17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31}`, `u + v > 24` in the all-positive
multi-root regime, `B > 20` outside one explicit Diophantine ray, and `B > 24` outside three
explicit Diophantine rays).
-/

set_option autoImplicit false

namespace TruthMines.DixmierConjecture

/-- **Dixmier's Problem One (`DC_1`, 1968 — Open)**:
over every characteristic-zero field `K`, every `K`-algebra endomorphism of the first Weyl algebra
`WeylAlgebra 1 K` (`A_1(K)`) is bijective. -/
@[open_question, search_keys "Dixmier conjecture" "Weyl algebra" "rank one"
  "automorphism" "first Weyl algebra"]
def DixmierConjectureRankOneCharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], DixmierConjectureAt 1 K

/-- **Rank-Two Dixmier Conjecture (`DC_2` — Open)**:
over every characteristic-zero field `K`, every `K`-algebra endomorphism of the second Weyl algebra
`WeylAlgebra 2 K` (`A_2(K)`) is bijective (equivalently, implies the planar Jacobian Conjecture
`JC_2` via `dixmierConjectureAt_implies_jacobianConjectureAt`). -/
@[open_question, search_keys "Dixmier conjecture" "second Weyl algebra" "rank two"
  "planar Jacobian conjecture"]
def DixmierConjectureRankTwoCharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], DixmierConjectureAt 2 K

/-- **Two-by-Two Matrix Dixmier Conjecture over the First Weyl Algebra (Open, Kanel-Belov &
Fedorov `arXiv:2610.33919`)**:
over every characteristic-zero field `K`, every `K`-algebra endomorphism of the matrix Weyl
algebra `Matrix (Fin 2) (Fin 2) (WeylAlgebra 1 K)` (`M_2(A_1(K))`) is bijective. -/
@[open_question, search_keys "Dixmier conjecture" "matrix Weyl algebra" "Morita"
  "2610.33919" "Kanel-Belov" "Fedorov"]
def MatrixDixmierConjectureRankOneSizeTwoCharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K]
    (φ : Matrix (Fin 2) (Fin 2) (WeylAlgebra 1 K) →ₐ[K]
         Matrix (Fin 2) (Fin 2) (WeylAlgebra 1 K)),
    Function.Bijective φ

/-- **Crossing-Corner Degree Exclusions Beyond Fifteen for Minimal `DC_1` Counterexamples
(Settled)**:
for every coprime multiplicity pair `(m, n)` (`2 ≤ m`, `2 ≤ n`, `Nat.Coprime m n`) and every
admissible crossing-corner configuration `AdmissibleCrossingConfiguration m n u v` in the
unbounded fractional Weyl descent tree:
1. `15 < u + v` (recovering Guccione–Guccione–Valqui's Theorem `B > 15` purely inside the Lean
   kernel) AND `u + v ∉ {17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31}` unconditionally across all
   coprime `(m, n)`;
2. `24 < u + v` (`u + v ≥ 25`, sharp at `(5, 20)` with `κ = (2, 1, 1)`) whenever all roots of
   `hTilde` divide `gBar` (`∀ j, 1 ≤ kap j`);
3. `20 < u + v` (`B > 20`) whenever `{m, n} ≠ {3 s + 1, 2 s + 1}` (`s ≥ 1`); and
4. `24 < u + v` (`B > 24`) outside the three explicit Diophantine rays `{3 s + 1, 2 s + 1}`,
   `{5 s + 2, 2 s + 1}`, and `{4 s + 3, s + 1}` (`s ≥ 1`). -/
@[open_question, search_keys "Dixmier conjecture" "Weyl algebra" "1111.6100"
  "Guccione" "Valqui" "crossing corner" "fractional Weyl algebra" "degree bound"]
def DixmierCrossingCornerBoundsBeyondFifteen : Prop :=
  (∀ (m n u v : ℕ), AdmissibleCrossingConfiguration m n u v →
    15 < u + v ∧
    u + v ∉ ({17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31} : Finset ℕ)) ∧
  (∀ (m n u v : ℕ) (hcfg : AdmissibleCrossingConfiguration m n u v),
    (∀ j : Fin hcfg.d, 1 ≤ hcfg.kap j) → 24 < u + v) ∧
  (∀ (m n u v : ℕ), AdmissibleCrossingConfiguration m n u v →
    (¬ ∃ s : ℕ, 1 ≤ s ∧
      ((m = 3 * s + 1 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 3 * s + 1))) →
    20 < u + v) ∧
  (∀ (m n u v : ℕ), AdmissibleCrossingConfiguration m n u v →
    (¬ ∃ s : ℕ, 1 ≤ s ∧
      ((m = 3 * s + 1 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 3 * s + 1))) →
    (¬ ∃ s : ℕ, 1 ≤ s ∧
      ((m = 5 * s + 2 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 5 * s + 2))) →
    (¬ ∃ s : ℕ, 1 ≤ s ∧
      ((m = 4 * s + 3 ∧ n = s + 1) ∨ (m = s + 1 ∧ n = 4 * s + 3))) →
    24 < u + v)

theorem dixmierCrossingCornerBoundsBeyondFifteen_proved :
    DixmierCrossingCornerBoundsBeyondFifteen :=
  ⟨fun _ _ _ _ hcfg =>
      ⟨crossing_corner_sum_gt_fifteen hcfg,
       crossing_corner_sum_excluded_new_values hcfg⟩,
   fun _ _ _ _ hcfg hpos =>
      allPositive_multiRoot_crossing_sum_gt_twentyFour hcfg hpos,
   fun _ _ _ _ hcfg hnotRay =>
      minimal_counterexample_gcd_gt_twenty_outside_one_ray hcfg hnotRay,
   fun _ _ _ _ hcfg hOne hTwo hThree =>
      minimal_counterexample_gcd_gt_twentyFour_outside_three_rays hcfg hOne hTwo hThree⟩

end TruthMines.DixmierConjecture
