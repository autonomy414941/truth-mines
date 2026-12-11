import TruthMines.Frontier
import TruthMines.BinaryCodeRateBounds.MovingSubspaceFiniteBounds
import TruthMines.BinaryCodeRateBounds.ClassicalQuantumPrettyGoodBarriers
import TruthMines.BinaryCodeRateBounds.CertifiedRankThreeRateRecord
import TruthMines.BinaryCodeRateBounds.HornChannelInfiniteStrictHierarchy

/-!
# Named Questions and Frontier for Binary Code Asymptotic Rate–Distance Bounds

Registers the machine-checked moving-subspace harmonic leakage dichotomy, block-isometric
classical–quantum channel embedding, and sharp infinite-dimensional barriers on classical–quantum
and Horn–channel rate bounds, alongside the open asymptotic binary Gilbert–Varshamov conjecture.
-/

set_option autoImplicit false

namespace TruthMines.BinaryCodeRateBounds

/-! ## Settled questions -/

/-- **Exact Harmonic Leakage Dichotomy for Moving-Subspace Code Bounds (Barg `arXiv:2609.01860`)**:
In Barg's moving-subspace projection framework on `{±1}ⁿ`, the upward and downward shell transition
weights satisfy `p_{i, i+1} + p_{i, i-1} = 1` if and only if the harmonic degree is `k = 0`, and
are strictly sub-stochastic (`p_{i, i+1} + p_{i, i-1} < 1`) at every shell whenever `1 ≤ k ≤ n`. -/
@[open_question, search_keys "moving subspace projection bound binary codes" "Barg 2026 MRRW tridiagonal substochastic" "harmonic degree k moving subspace"]
def MovingSubspaceHarmonicSubstochasticDichotomy : Prop :=
  ∀ n k i : ℕ, 0 < n → k ≤ n → i ≤ n →
    ((movingTransitionUp n k i + movingTransitionDown n k i = 1 ↔ k = 0) ∧
      (1 ≤ k → movingTransitionUp n k i + movingTransitionDown n k i < 1))

theorem movingSubspaceHarmonicSubstochasticDichotomy_proved :
    MovingSubspaceHarmonicSubstochasticDichotomy := by
  intro n k i hn hk hi
  exact ⟨movingTransition_conservative_iff_ground_harmonic hn hk hi,
    fun hk_pos => movingTransition_strictly_substochastic_of_pos_harmonic hn hk_pos hk hi⟩

/-- **Exact Block-Isometric Embedding of Horn–Channel Pairs into Output-Symmetric CQ Channels
(Alrabiah–Guruswami `arXiv:2608.09347` §1.2 & Gay–Jeronimo–Liu `arXiv:2608.20287` §9)**:
For every finite dimension `m` and every square-root pair `(A, B)` on `Fin m` with
`tr(A² + B²) = 1` and commuting reflexive pseudoinverses `(Ainv, Binv)`, the `2m`-dimensional
block cq channel `(blockChannelZero A B, blockChannelOne A B)` is output-symmetric under
`diag(I, -I)` and satisfies `tr(σ_zero M_invSq σ_one M_invSq) = (1 - 2 tr(A B)) / 2`. -/
@[open_question, search_keys "binary code rate bounds classical-quantum channels" "Horn-channel hierarchy pretty good measurement" "output-symmetric four-dimensional cq channel honeycomb"]
def BlockIsometricHornToCqChannelEmbedding : Prop :=
  ∀ (m : ℕ) (A B Ainv Binv : Matrix (Fin m) (Fin m) ℝ),
    Matrix.trace (A * A) + Matrix.trace (B * B) = 1 →
    A * Ainv = Ainv * A → A * Ainv * A = A →
    B * Binv = Binv * B → B * Binv * B = B →
    blockSymmetryInvolution (Fin m) * blockChannelZero A B * blockSymmetryInvolution (Fin m) =
      blockChannelOne A B ∧
    Matrix.trace (blockChannelZero A B * blockSumInvSqrt Ainv Binv *
      blockChannelOne A B * blockSumInvSqrt Ainv Binv) =
      (1 - (2 : ℝ) * Matrix.trace (A * B)) / (2 : ℝ)

theorem blockIsometricHornToCqChannelEmbedding_proved :
    BlockIsometricHornToCqChannelEmbedding := by
  intro m A B Ainv Binv htr hAc hAm hBc hBm
  exact ⟨blockChannel_output_symmetric A B,
    blockChannel_pgm_error_eq_half_sub_overlap A B Ainv Binv htr hAc hAm hBc hBm⟩

/-- **Infinite-Dimensional Commuting Horn–Channel First-MRRW Barrier**:
Across every finite dimension `m ≥ 1`, every commuting positive-semidefinite Horn–channel pair on
`Fin m` with `Γ_ch ≥ 1 - 2 δ` (`0 < δ < 1 / 2`) satisfies `Φ_ch ≥ firstMrrwRate δ`, proving that
non-commutativity (`K L ≠ L K`) is strictly necessary to improve upon the first MRRW bound at any
level of the infinite Horn–channel hierarchy. -/
@[open_question, search_keys "Horn-channel hierarchy commuting barrier" "MRRW first bound commuting operators" "Gay Jeronimo Liu honeycomb hierarchy"]
def CommutingHornChannelFirstMrrwBarrier : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ) (δ : ℝ),
    (∀ i : Fin m, 0 ≤ a i) → (∀ i : Fin m, 0 ≤ b i) →
    (∑ i : Fin m, (a i + b i)) = 1 →
    0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    1 - (2 : ℝ) * δ ≤ (2 : ℝ) * (∑ i : Fin m, Real.sqrt (a i * b i)) →
    firstMrrwRate δ ≤
      ∑ i : Fin m,
        (if a i + b i = 0 then 0 else (a i + b i) * binaryEntropy (b i / (a i + b i)))

theorem commutingHornChannelFirstMrrwBarrier_proved :
    CommutingHornChannelFirstMrrwBarrier := by
  intro m a b δ ha hb htr hδp hδl hgam
  exact commuting_hornChannel_ge_firstMrrwRate a b ha hb htr hδp hδl hgam

/-- **Classical Commuting CQ-Channel Elias–Bassalygo Barrier (`arXiv:2608.09347` §1.1)**:
Across every finite dimension `m ≥ 1`, every commuting binary-input cq channel on `Fin m` with PGM
bit-error rate at most `δ ∈ (0, 1 / 2)` has uniform-prior Holevo capacity at least
`eliasBassalygoRate δ = 1 - H(J(δ))`. -/
@[open_question, search_keys "pretty good criterion classical channel barrier" "Elias-Bassalygo bound pretty good measurement" "Alrabiah Guruswami cq channel optimization"]
def ClassicalCommutingCqEliasBassalygoBarrier : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ) (δ : ℝ),
    (∀ i : Fin m, 0 ≤ a i) → (∀ i : Fin m, 0 ≤ b i) →
    (∑ i : Fin m, a i) = 1 → (∑ i : Fin m, b i) = 1 →
    0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    (∑ i : Fin m, if a i + b i = 0 then 0 else (a i * b i) / (a i + b i)) ≤ δ →
    eliasBassalygoRate δ ≤
      1 - ∑ i : Fin m,
        (if a i + b i = 0 then 0 else ((a i + b i) / (2 : ℝ)) * binaryEntropy (b i / (a i + b i)))

theorem classicalCommutingCqEliasBassalygoBarrier_proved :
    ClassicalCommutingCqEliasBassalygoBarrier := by
  intro m a b δ ha hb htra htrb hδp hδl hpe
  exact commuting_cq_holevo_ge_eliasBassalygoRate a b ha hb htra htrb hδp hδl hpe

/-- **Unconditional Infinite Strict Decrease of the Horn–Channel Rate-Bound Hierarchy
(resolving Gay–Jeronimo–Liu `arXiv:2608.20287` Proposition 9.5 & Section 9 unconditionally)**:
For every relative distance `δ ∈ (0, 1 / 2)` and every hierarchy level `r ∈ ℕ`, every global
minimizer `(A*, B*) ∈ closedHornFeasible r δ` is strictly positive definite (`A*.PosDef ∧ B*.PosDef`),
and the Horn–channel rate-bound sequence `r ↦ κ_ch^{[r]}(δ)` is unconditionally strictly decreasing
(`StrictAnti`), strictly separating `κ_ch^{[2]}(δ) < κ_ch^{[1]}(δ) < κ_ch^{[0]}(δ) = firstMrrwRate δ`. -/
@[open_question, search_keys "Horn-channel hierarchy rank-opening conjecture" "Gay Jeronimo Liu Proposition 9.5 positive definite minimizer" "strictly decreasing Horn channel rate bounds MRRW"]
def UnconditionalInfiniteStrictHornChannelHierarchy : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    (∀ (r : ℕ) (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ),
      (A, B) ∈ closedHornFeasible r δ →
      hornChannelPhi A B = hornChannelExponent r δ →
      A.PosDef ∧ B.PosDef) ∧
    StrictAnti (fun r : ℕ => hornChannelExponent r δ)

theorem unconditionalInfiniteStrictHornChannelHierarchy_proved :
    UnconditionalInfiniteStrictHornChannelHierarchy := by
  intro δ hδp hδl
  exact ⟨fun r _ _ hmem hphi => hornChannel_global_minimizer_posDef hδp hδl hmem hphi,
    hornChannelExponent_strictAnti hδp hδl⟩

/-- **Certified Rational Rank-Three Horn–Channel Rate Bound at Relative Distance One-Fifth
(`arXiv:2608.20287` Table 5)**:
At relative minimum distance `δ = 1 / 5`, the rank-three Horn–channel rate bound satisfies the
exact rational certificate `κ_ch^{[2]}(1 / 5) < 11469 / 25000 = 0.45876`, strictly improving upon
the first MRRW bound (`0.468995594`), the second MRRW bound (`0.461359604`), the
Alrabiah–Guruswami 2MQC bound (`0.459676098`), and Gay–Jeronimo–Liu's first honeycomb bound
`κ_HC(1 / 5)` (`0.458906624`). -/
@[open_question, search_keys "certified rank-three Horn-channel rate bound delta one fifth" "kappa_ch rank 3 honeycomb binary code rate bound" "rational certificate improving MRRW2 and honeycomb bound"]
def CertifiedRankThreeHornChannelRecordOneFifth : Prop :=
  hornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) < (11469 : ℝ) / (25000 : ℝ) ∧
    (117248 : ℝ) / (250000 : ℝ) < firstMrrwRate ((1 : ℝ) / (5 : ℝ))

theorem certifiedRankThreeHornChannelRecordOneFifth_proved :
    CertifiedRankThreeHornChannelRecordOneFifth :=
  ⟨hornChannel_rank_three_one_fifth_lt_record, firstMrrwRate_one_fifth_gt_benchmark⟩

/-! ## Open frontier questions -/

/-- **Asymptotic Binary Gilbert–Varshamov Rate Conjecture**:
Does every asymptotic family of binary codes of relative minimum distance `δ ∈ (0, 1 / 2)` have
rate bounded above by the Gilbert–Varshamov curve `1 - H(δ)`? -/
@[open_question, search_keys "asymptotic Gilbert-Varshamov conjecture binary codes" "R_2(delta) = 1 - H_2(delta)" "GV vs MRRW gap binary error-correcting codes"]
def AsymptoticBinaryGilbertVarshamovConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ C : Finset (BinaryWord n),
          IsMinDistCode C (Nat.ceil (δ * (n : ℝ))) →
            (C.card : ℝ) ≤ (2 : ℝ) ^ ((1 - binaryEntropy δ + ε) * (n : ℝ))

end TruthMines.BinaryCodeRateBounds
