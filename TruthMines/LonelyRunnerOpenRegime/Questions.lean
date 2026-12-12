import TruthMines.Frontier
import TruthMines.LonelyRunnerOpenRegime.Barriers
import TruthMines.LonelyRunnerOpenRegime.Defs
import TruthMines.LonelyRunnerOpenRegime.GapBounds
import TruthMines.LonelyRunnerOpenRegime.Reductions

set_option autoImplicit false

/-!
# Structural Reductions, Sharp Gap Bounds, and Barriers for the Lonely Runner Open Regime

Kernel-checked summary theorems and open frontier questions for the Lonely Runner Conjecture
in the `n ≥ 8` (`k ≥ 7` moving runners) and general open regime:

* `DirichletSharpnessAndPrimitiveReduction` (settled): Dirichlet's pigeonhole sharpness
  witness `{1, ..., k}` (`gap ≤ 1 / (k + 1)`), Wills' rational-to-positive-integer and
  primitive `gcd = 1` reductions, and the codimension-1 coprime-modulus extension lemma
  (`gcd_extension_lonely` / `minimal_counterexample_no_codim1_gcd`).
* `UniversalAndLacunaryGapBounds` (settled): the universal unconditional `1 / (2 * k)`
  gap lower bound (attained on `[0, 1]` for integer speeds) and the Bohman–Holzman–Kleitman
  lacunary geometric-ratio bound `r ≥ 2 * k / (k - 1) ⟹ HasLonelyGap v (1 / (k + 1))`.
* `ViewObstructionAndOpenRegimeBarriers` (settled): Cusick's shifted-lattice
  view-obstruction equivalence, the first-moment union-bound collapse at `1 / (2 * k)`,
  and the bounded-modulus finite-prime sieve obstruction.
* `LonelyRunnerConjectureFrom13MovingRunners` (open): the Lonely Runner Conjecture for
  `k ≥ 13` moving runners (`n ≥ 14` total runners), beyond all known computer-assisted
  verifications.
* `LonelyRunnerConjectureGeneral` (open): the full Wills–Goddyn Lonely Runner Conjecture
  for all `k ≥ 1`.
-/

namespace TruthMines.LonelyRunnerOpenRegime

/-- **Settled Theorem 1 (Dirichlet Sharpness, Primitive Reduction, and Coprime-GCD Extension)**:
the canonical speed vector `{1, ..., k}` admits no lonely gap `> 1 / (k + 1)`, every nonzero
rational speed vector reduces to a positive integer vector and then to a primitive `gcd = 1`
vector, and any codimension-1 common divisor `d ≥ 2` coprime to the remaining speed extends
a lonely time whenever `δ ≤ (d - 1) / (2 * d)`. -/
@[open_question, search_keys "Lonely Runner Conjecture" "Dirichlet sharpness"
  "Wills integer reduction" "coprime modulus extension"]
def DirichletSharpnessAndPrimitiveReduction : Prop :=
  (∀ {k : ℕ}, 1 ≤ k → ∀ {δ : ℝ}, 1 / ((k + 1 : ℕ) : ℝ) < δ →
    ¬ HasLonelyGap (fun i : Fin k => ((i : ℕ) + 1 : ℝ)) δ) ∧
  (∀ {k : ℕ} (v : Fin k → ℚ), (∀ i, v i ≠ 0) →
    ∃ (w : Fin k → ℕ) (D : ℕ), 0 < D ∧ (∀ i, 0 < w i) ∧
      (∀ i, |v i| = (w i : ℚ) / (D : ℚ)) ∧
      (∀ δ : ℝ, HasLonelyGap (fun i => (v i : ℝ)) δ ↔
        HasLonelyGap (fun i => (w i : ℝ)) δ)) ∧
  (∀ {k : ℕ}, 1 ≤ k → ∀ (w : Fin k → ℕ), (∀ i, 0 < w i) →
    ∃ (w' : Fin k → ℕ) (g : ℕ), 0 < g ∧ (∀ i, 0 < w' i) ∧
      (∀ i, w i = g * w' i) ∧ Finset.univ.gcd w' = 1 ∧
      (∀ δ : ℝ, HasLonelyGap (fun i => (w i : ℝ)) δ ↔
        HasLonelyGap (fun i => (w' i : ℝ)) δ)) ∧
  (∀ {k : ℕ}, 3 ≤ k → ∀ (w : Fin (k + 1) → ℕ),
    ¬ HasLonelyGap (fun i : Fin (k + 1) => (w i : ℝ)) (1 / ((k + 2 : ℕ) : ℝ)) →
    ∀ (i₀ : Fin (k + 1)),
      HasLonelyGap (fun j : Fin k => (w (i₀.succAbove j) : ℝ)) (1 / ((k + 1 : ℕ) : ℝ)) →
      ∀ {d : ℕ}, 2 ≤ d → (∀ i : Fin (k + 1), i ≠ i₀ → d ∣ w i) → ¬ Nat.Coprime (w i₀) d)

theorem dirichletSharpnessAndPrimitiveReduction_proved :
    DirichletSharpnessAndPrimitiveReduction :=
  ⟨fun hk _ hδ => canonical_speeds_gap_le hk hδ,
   fun v hv => rational_to_positive_integer_reduction v hv,
   fun hk w hw => primitive_gcd_reduction hk w hw,
   fun hk w hfail i₀ hsub _ hd hdvd =>
     minimal_counterexample_no_codim1_gcd hk w hfail i₀ hsub hd hdvd⟩

/-- **Settled Theorem 2 (Universal `1 / (2 * k)` and Lacunary Gap Lower Bounds)**:
every `k ≥ 1` nonzero real speeds achieve every gap `δ < 1 / (2 * k)`, every `k ≥ 1`
positive integer speeds attain `1 / (2 * k)`, and every geometric-ratio speed sequence with
`v (i + 1) / v i ≥ 2 * k / (k - 1)` (`k ≥ 2`) achieves the full `1 / (k + 1)` gap. -/
@[open_question, search_keys "Lonely Runner Conjecture" "lacunary speeds"
  "Bohman Holzman Kleitman" "universal gap 1/(2k)"]
def UniversalAndLacunaryGapBounds : Prop :=
  (∀ {k : ℕ}, 1 ≤ k → ∀ (v : Fin k → ℝ), (∀ i, v i ≠ 0) →
    ∀ {δ : ℝ}, δ < 1 / (2 * (k : ℝ)) → HasLonelyGap v δ) ∧
  (∀ {k : ℕ}, 1 ≤ k → ∀ (w : Fin k → ℕ), (∀ i, 0 < w i) →
    HasLonelyGap (fun i => (w i : ℝ)) (1 / (2 * (k : ℝ)))) ∧
  (∀ {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ℝ), 0 < v ⟨0, by omega⟩ →
    (∀ i : ℕ, ∀ hi : i + 1 < k,
      (2 * (k : ℝ) / ((k : ℝ) - 1)) * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) →
    HasLonelyGap v (1 / ((k + 1 : ℕ) : ℝ)))

theorem universalAndLacunaryGapBounds_proved : UniversalAndLacunaryGapBounds :=
  ⟨fun hk v hv _ hδ => universal_gap_lower_bound hk v hv hδ,
   fun hk w hw => integer_universal_gap_attained hk w hw,
   fun hk v hv0 hstep => lacunary_loneliness_threshold hk v hv0 hstep⟩

/-- **Settled Theorem 3 (Cusick View-Obstruction Equivalence and Open-Regime Barriers)**:
`HasLonelyGap v δ` (`0 < δ ≤ 1/2`) is equivalent to `ViewObstructionHit v (1/2 - δ)`,
the union-bound margin `1 - 2 * k * δ` collapses at `δ ≥ 1 / (2 * k)`, and for any modulus
`M ≥ 1` there exist strictly increasing primitive speeds all coprime to `M`. -/
@[open_question, search_keys "Cusick view obstruction" "first moment barrier"
  "bounded modulus sieve obstruction" "Lonely Runner"]
def ViewObstructionAndOpenRegimeBarriers : Prop :=
  (∀ {k : ℕ}, 1 ≤ k → ∀ (v : Fin k → ℝ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
    (HasLonelyGap v δ ↔ ViewObstructionHit v (1 / 2 - δ))) ∧
  (∀ {k : ℕ}, 1 ≤ k → ∀ {δ : ℝ}, 1 / (2 * (k : ℝ)) ≤ δ →
    1 - 2 * (k : ℝ) * δ ≤ 0) ∧
  (∀ {k M : ℕ} (hk : 1 ≤ k), 1 ≤ M →
    ∃ w : Fin k → ℕ, StrictMono w ∧ (∀ i, 0 < w i) ∧ w ⟨0, by omega⟩ = 1 ∧
      (∀ i, Nat.Coprime (w i) M))

theorem viewObstructionAndOpenRegimeBarriers_proved :
    ViewObstructionAndOpenRegimeBarriers :=
  ⟨fun hk v _ hδ0 hδ1 => view_obstruction_iff_hasLonelyGap hk v hδ0 hδ1,
   fun hk _ hδ => (first_moment_threshold_collapse hk hδ).1,
   fun hk hM => bounded_modulus_sieve_obstruction hk hM⟩

/-- **Open Frontier Question 1 (`k ≥ 13` Moving Runners, `n ≥ 14` Total Runners)**:
the Wills–Goddyn Lonely Runner Conjecture for `k ≥ 13` moving runners, completely open
beyond all current theoretical and computer-assisted bounds. -/
@[open_question, search_keys "Lonely Runner Conjecture" "fourteen runners" "k >= 13"]
def LonelyRunnerConjectureFrom13MovingRunners : Prop :=
  ∀ k : ℕ, 13 ≤ k → LonelyRunnerConjectureAt k

/-- **Open Frontier Question 2 (General Lonely Runner Conjecture)**:
the Wills–Goddyn Lonely Runner Conjecture for all `k ≥ 1` moving runners. -/
@[open_question, search_keys "Lonely Runner Conjecture" "Wills Goddyn" "view obstruction"]
def LonelyRunnerConjectureGeneral : Prop :=
  ∀ k : ℕ, 1 ≤ k → LonelyRunnerConjectureAt k

end TruthMines.LonelyRunnerOpenRegime
