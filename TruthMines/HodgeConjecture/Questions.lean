import TruthMines.Frontier
import TruthMines.HodgeConjecture.OrthogonalParityAndTannakianDichotomy
import TruthMines.HodgeConjecture.PartitionCapacityAndPowerThresholds
import TruthMines.HodgeConjecture.MultilinearBlockDeterminantBridge
import TruthMines.HodgeConjecture.SpinTrialityAndMixedProductGoursat

set_option autoImplicit false

/-!
# Frontier Registry — The Hodge Conjecture: Orthogonal Parity, Multilinear Partition Capacity, and Spin Triality

Registers four pure-kernel theorem suites advancing the Tannakian parity structure,
block-symmetric multilinear `O(V, B)`-representation bridge, partition-capacity self-power
thresholds, unique staircase determinant line, feasible/infeasible Hard Lefschetz middle-degree
determinant window, signature-`(2, 6)` Killing-form spin-triality obstruction, and equal-rank
conformal Hodge-similarity Goursat exclusion for the rational Hodge Conjecture on projective
hyper-Kähler varieties of `K3^[n]`-type and their powers and mixed products.
-/

namespace TruthMines.HodgeConjecture

/-- **Settled Suite One — Orthogonal Motivic Parity Decomposition and Partnerless Five-Way
All-Power Hodge Equivalence**:
For any nondegenerate symmetric bilinear space `(V, B)` over a characteristic-zero field `K`,
any subgroup `SO(V, B) ≤ Gmot ≤ O(V, B)`, and any indexed family `ρ` of `O(V, B)`-representations
with a single nontrivial `det`-semi-invariant onset `baseIdx` (discharged unconditionally via
`partnerless_five_way_hodge_equivalence_with_staircase_onset` whenever the balanced-staircase
block-symmetric module embeds equivariantly into `W baseIdx`), equality `Gmot = SO(V, B)`,
triviality of the determinant character on `Gmot`, full Hodge equality `Fix(Gmot) = Fix(SO)`
across the entire family, Hodge equality at `baseIdx`, and algebraicity of a single nonzero
`det`-semi-invariant class at `baseIdx` are mutually equivalent. -/
@[open_question, search_keys "Hodge conjecture" "motivic Galois group" "orthogonal determinant character" "hyper-Kahler" "transcendental lattice"]
def OrthogonalParityAndPartnerlessFiveWayEquivalence : Prop :=
  ∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
    ∀ (Gmot : Subgroup (V ≃ₗ[K] V)),
      SpecialOrthogonalSubgroup B ≤ Gmot →
      ∀ (hUpper : Gmot ≤ OrthogonalSubgroup B)
      {Idx : Type} (W : Idx → Type)
      [∀ idx, AddCommGroup (W idx)] [∀ idx, Module K (W idx)]
      (ρ : ∀ idx : Idx, OrthogonalSubgroup B →* (W idx ≃ₗ[K] W idx))
      (baseIdx : Idx),
      (∃ y ∈ oDetEigenSubmodule B (ρ baseIdx), y ≠ 0) →
      (((Gmot = SpecialOrthogonalSubgroup B) ↔ DeterminantCharacterTrivial Gmot) ∧
       (DeterminantCharacterTrivial Gmot ↔
         (∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = soFixedSubmodule B (ρ idx))) ∧
       ((∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = soFixedSubmodule B (ρ idx)) ↔
         (gmotFixedSubmodule B Gmot hUpper (ρ baseIdx) = soFixedSubmodule B (ρ baseIdx))) ∧
       ((gmotFixedSubmodule B Gmot hUpper (ρ baseIdx) = soFixedSubmodule B (ρ baseIdx)) ↔
         (∃ y ∈ oDetEigenSubmodule B (ρ baseIdx),
           y ≠ 0 ∧ y ∈ gmotFixedSubmodule B Gmot hUpper (ρ baseIdx))) ∧
       ((∃ y ∈ oDetEigenSubmodule B (ρ baseIdx),
           y ≠ 0 ∧ y ∈ gmotFixedSubmodule B Gmot hUpper (ρ baseIdx)) ↔
         (Gmot = SpecialOrthogonalSubgroup B)))

/-- Proof settling `OrthogonalParityAndPartnerlessFiveWayEquivalence`. -/
theorem orthogonalParityAndPartnerlessFiveWayEquivalence_holds :
    OrthogonalParityAndPartnerlessFiveWayEquivalence := by
  intro K V _ _ _ _ _ _ B hSymm hNondegen Gmot hLower hUpper Idx W _ _ ρ baseIdx hOnset
  exact partnerless_five_way_hodge_equivalence
    B hSymm hNondegen Gmot hLower hUpper W ρ baseIdx hOnset

/-- **Settled Suite Two — Multilinear Block-Symmetric Representation Bridge, Balanced-Staircase
Onset Survival, and Unique One-Dimensional Staircase Determinant Line**:
1. Every nonzero block-symmetric `det`-eigenform in any `PowerPartitionSummand n m N` yields an
   explicit feasible factor allocation `alloc` with `r ≤ ∑ f, alloc f`,
   `∀ f, triangularNum (alloc f) ≤ n`, `balancedPartitionCost m r ≤ halfDeg`, and
   `partitionOnsetHalfDegree n m r = ↑(balancedPartitionCost m r)`; hence in the infeasible regime
   `PartitionCapacityDeterminantFree n m r` (`partitionOnsetHalfDegree n m r = ⊤`), every
   `PowerPartitionSummand n m N` has trivial block-symmetric `det`-eigenspace (`= ⊥`);
2. Whenever `triangularNum (ceilDiv r m) ≤ n`, `balancedStaircaseSummand` realizes exact half-degree
   `balancedPartitionCost m r ≤ n * m` with injective block assignment and nonzero surviving
   `b.det.toMultilinearMap`;
3. At the single-factor onset `n = triangularNum r` (`m = 1`), both the staircase partition
   `(1^1, ..., r^1)` (`N = r`) and the **one-dimensional determinant line** `K · b.det` are unique. -/
@[open_question, search_keys "Hodge conjecture" "multilinear representation" "block symmetrizer" "staircase determinant line" "partition capacity"]
def MultilinearBlockSymmetricBridgeAndUniqueStaircaseLine : Prop :=
  (∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
    ∀ {n m N r : ℕ}, 1 ≤ m → 1 ≤ r → Module.finrank K V = r →
      PartitionCapacityDeterminantFree n m r →
      ∀ (S : PowerPartitionSummand n m N),
        blockSymmetricSubmodule (K := K) (V := V) S.blockOf ⊓
          oDetEigenSubmodule B (multilinearOrthAction B N) = ⊥) ∧
  (∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V), B.Nondegenerate →
    ∀ {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hFeas : triangularNum (ceilDiv r m) ≤ n)
      (b : Module.Basis (Fin r) K V),
      let S := balancedStaircaseSummand hm hr hFeas
      S.halfDeg = balancedPartitionCost m r ∧
      S.halfDeg ≤ n * m ∧
      b.det.toMultilinearMap ≠ 0 ∧
      b.det.toMultilinearMap ∈
        blockSymmetricSubmodule (K := K) (V := V) S.blockOf ⊓
          oDetEigenSubmodule B (multilinearOrthAction B r)) ∧
  (∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
    ∀ {r : ℕ}, Module.finrank K V = r →
      ∀ (b : Module.Basis (Fin r) K V)
        {Φ : MultilinearMap K (fun _ : Fin r => V) K},
        Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B r) →
        Φ = (Φ b) • b.det.toMultilinearMap ∧
          ∀ c : K, Φ = c • b.det.toMultilinearMap → c = Φ b)

/-- Proof settling `MultilinearBlockSymmetricBridgeAndUniqueStaircaseLine`. -/
theorem multilinearBlockSymmetricBridgeAndUniqueStaircaseLine_holds :
    MultilinearBlockSymmetricBridgeAndUniqueStaircaseLine := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ _ _ B hSymm hNondegen n m N r hm hr hRank hInfeas S
    exact infeasible_powerPartitionSummand_detEigen_eq_bot
      B hSymm hNondegen hm hr hRank hInfeas S
  · intro K V _ _ _ _ _ B hNondegen n m r hm hr hFeas b
    obtain ⟨_, hHalf, hLeMid, hNe, hMem, _⟩ :=
      balancedStaircaseSummand_onset_detForm_survives B hNondegen hm hr hFeas b
    exact ⟨hHalf, hLeMid, hNe, hMem⟩
  · intro K V _ _ _ _ _ B hSymm hNondegen r hRank b Φ hDet
    exact detEigen_finrank_slots_eq_span_basis_det B hSymm hNondegen hRank b hDet

/-- **Settled Suite Three — Partition-Capacity Self-Power Thresholds, Unbounded Gain over
Free-Polynomial Level Bounds, `WithTop ℕ` Onset Dichotomy, and Hard Lefschetz Window**:
1. The partition-capacity bound `n < triangularNum (ceilDiv r m)` (`partitionOnsetHalfDegree n m r = ⊤`)
   strictly subsumes the prior free-polynomial bound and achieves an unbounded strict dimension gain
   `q - q / m → ∞` along `r = q * m + 1`, unlocking new thresholds for `r = 22` and RM `d = 5`
   (including `(31, 3, 22)`, where `balancedPartitionCost 3 22 = 92 ≤ 93 = 31 * 3` yet
   `partitionOnsetHalfDegree 31 3 22 = ⊤`);
2. Under the explicit hypotheses `2 * onset ≤ D`, `hBelowZero`, `hAboveZero`, Hard Lefschetz
   injectivity from `onset` to `D - onset`, and `hOnsetNonzero` (all proved in the feasible regime
   `triangularNum (ceilDiv r m) ≤ n` by `feasible_vs_infeasible_hardLefschetz_detWindow_dichotomy`),
   `det`-type classes exist in degree `p` if and only if `onset ≤ p ≤ D - onset`. -/
@[open_question, search_keys "Hodge conjecture" "Hilbert scheme of points on K3" "de Cataldo Migliorini" "self-powers" "Hard Lefschetz"]
def PartitionCapacityUnboundedGainAndLefschetzWindow : Prop :=
  (∀ {n m r : ℕ}, 1 ≤ m → 1 ≤ r → 2 ≤ n →
    FreePolynomialDeterminantFree n m r → PartitionCapacityDeterminantFree n m r) ∧
  (∀ {m q n : ℕ}, 2 ≤ m → 2 ≤ q →
    triangularNum q + q / m + 1 ≤ n → n ≤ triangularNum (q + 1) - 1 →
    PartitionCapacityDeterminantFree n m (q * m + 1) ∧
      ¬ FreePolynomialDeterminantFree n m (q * m + 1) ∧
      q - q / m = (triangularNum (q + 1) - 1) - (triangularNum q + q / m)) ∧
  ((∀ n ∈ Finset.Icc 31 35,
      PartitionCapacityDeterminantFree n 3 22 ∧ ¬ FreePolynomialDeterminantFree n 3 22) ∧
   (∀ n ∈ Finset.Icc 18 20,
      PartitionCapacityDeterminantFree n 4 22 ∧ ¬ FreePolynomialDeterminantFree n 4 22) ∧
   (∀ n ∈ Finset.Icc 12 14,
      PartitionCapacityDeterminantFree n 5 22 ∧ ¬ FreePolynomialDeterminantFree n 5 22) ∧
   (∀ n ∈ Finset.Icc 7 9,
      PartitionCapacityDeterminantFree n 7 22 ∧ ¬ FreePolynomialDeterminantFree n 7 22) ∧
   (∀ n ∈ Finset.Icc 4 5,
      PartitionCapacityDeterminantFree n 10 22 ∧ ¬ FreePolynomialDeterminantFree n 10 22) ∧
   (PartitionCapacityDeterminantFree 5 2 5 ∧ ¬ FreePolynomialDeterminantFree 5 2 5)) ∧
  (balancedPartitionCost 3 22 = 92 ∧ 31 * 3 = 93 ∧ partitionOnsetHalfDegree 31 3 22 = ⊤) ∧
  (∀ {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]
    (B : LinearMap.BilinForm K V) (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (Hdeg : ℕ → Submodule K H) (L : H →ₗ[K] H),
    (∀ (p : ℕ) {x : H}, x ∈ Hdeg p → L x ∈ Hdeg (p + 1)) →
    (∀ (g : OrthogonalSubgroup B) (x : H), L (ρ g x) = ρ g (L x)) →
    ∀ (D onset : ℕ), 2 * onset ≤ D →
      (∀ p < onset, Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥) →
      (∀ p : ℕ, D - onset < p → Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥) →
      (∀ x ∈ Hdeg onset, linearIter L (D - 2 * onset) x = 0 → x = 0) →
      (∃ y ∈ Hdeg onset ⊓ oDetEigenSubmodule B ρ, y ≠ 0) →
      ∀ p ≤ D, (Hdeg p ⊓ oDetEigenSubmodule B ρ ≠ ⊥) ↔ (onset ≤ p ∧ p ≤ D - onset))

/-- Proof settling `PartitionCapacityUnboundedGainAndLefschetzWindow`. -/
theorem partitionCapacityUnboundedGainAndLefschetzWindow_holds :
    PartitionCapacityUnboundedGainAndLefschetzWindow := by
  have hEx := partitionOnsetHalfDegree_thirtyOne_three_twentyTwo
  refine ⟨?_, ?_, concrete_veryGeneral_and_realMultiplication_improvements,
    ⟨hEx.1, hEx.2.1, hEx.2.2.2.2.1⟩, ?_⟩
  · intro n m r hm hr hn hFree
    exact freePolynomial_implies_partitionCapacity hm hr hn hFree
  · intro m q n hm hq hL hU
    exact unbounded_strict_improvement_family hm hq hL hU
  · intro K V H _ _ _ _ _ B ρ Hdeg L hGr hEq D onset hLe hBel hAb hInj hOn
    exact hardLefschetz_detEigen_middle_window_iff
      B ρ Hdeg L hGr hEq D onset hLe hBel hAb hInj hOn

/-- **Settled Suite Four — Hodge–Riemann Signature-`(2, 6)` Killing-Form Obstruction to Rank-Eight
`D_4` Spin Triality, Rank-Four Jointly Faithful Counterexample, and Goursat Splitting / Conformal
Similarity Rigidity**:
1. Over any linearly ordered field `K`, no `K`-Lie equivalence of `so(2, 6)` maps the spin-triality
   K3 cocharacter `J_spin` (`[z(J_spin), z(J_spin)]` having an element of Killing norm `+96 > 0`) to
   any nonzero scalar multiple of the vector K3 cocharacter `J_vec` (nonpositive Killing norm `≤ 0`);
2. In rank four (`so(2, 2) ≅ sl_2 × sl_2`), each factor is a faithful `sl_2 × sl_2`-module while
   `sl_2^3` acting via projections `(1, 2)` and `(1, 3)` is **jointly** faithful on the pair (with
   each omitted summand acting by zero on the individual factor), yielding scalar endomorphisms,
   zero intertwiners (`Hom = 0`), and a strict proper joint subalgebra of the product;
3. Cocharacter-intertwining Goursat dichotomy, unconditional distinct-dimension direct-sum splitting
   (`goursat_direct_sum_of_ne_finrank`, covering distinct orthogonal ranks `r_left ≠ r_right ≥ 2`),
   and equal-rank spatial conformal Hodge-similarity rigidity
   (`conformal_hodge_similarity_of_spatial_skew_conj`). -/
@[open_question, search_keys "Hodge conjecture" "Mumford-Tate group" "D4 spin triality" "Killing form" "Goursat lemma"]
def SpinTrialitySignatureObstructionAndLowRankDichotomy : Prop :=
  (∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : soTwoSix K ≃ₗ⁅K⁆ soTwoSix K) {c : K},
    c ≠ 0 → φ (spinTrialityCocharacter K) ≠ c • vectorKthreeCocharacter K) ∧
  (∀ {K : Type} [Field K] [CharZero K],
    (∀ Ψ : Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K,
      (∀ Afirst Asecond : LieAlgebra.SpecialLinear.sl Bool K,
        Ψ.comp (slTwoPairEnd Afirst Asecond) = (slTwoPairEnd Afirst Asecond).comp Ψ) →
      ∃ c : K, Ψ = c • LinearMap.id) ∧
    (∀ Φ : Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K,
      (∀ Afirst Asecond Athird : LieAlgebra.SpecialLinear.sl Bool K,
        Φ.comp (slTwoPairEnd Afirst Asecond) = (slTwoPairEnd Afirst Athird).comp Φ) →
      Φ = 0) ∧
    (∃ pairEnd : (Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K) ×
        (Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K),
      (∃ A B : LieAlgebra.SpecialLinear.sl Bool K, pairEnd.1 = slTwoPairEnd A B) ∧
      (∃ C D : LieAlgebra.SpecialLinear.sl Bool K, pairEnd.2 = slTwoPairEnd C D) ∧
      ¬ ∃ Afirst Asecond Athird : LieAlgebra.SpecialLinear.sl Bool K,
          pairEnd = (slTwoPairEnd Afirst Asecond, slTwoPairEnd Afirst Athird))) ∧
  (∀ {K Lleft Lright : Type} [Field K]
    [LieRing Lleft] [LieAlgebra K Lleft] [FiniteDimensional K Lleft]
    [LieRing Lright] [LieAlgebra K Lright] [FiniteDimensional K Lright],
    IsSimpleLieAlgebra K Lleft → IsSimpleLieAlgebra K Lright →
    Module.finrank K Lleft ≠ Module.finrank K Lright →
    ∀ (H : LieSubalgebra K (Lleft × Lright)),
      (∀ x : Lleft, ∃ y : Lright, (x, y) ∈ H) →
      (∀ y : Lright, ∃ x : Lleft, (x, y) ∈ H) →
      H = ⊤) ∧
  (∀ {K Vleft Vright : Type} [Field K] [CharZero K]
    [AddCommGroup Vleft] [Module K Vleft] [Nontrivial Vleft]
    [AddCommGroup Vright] [Module K Vright]
    (Bleft : LinearMap.BilinForm K Vleft), Bleft.IsSymm → Bleft.Nondegenerate →
    ∀ (Bright : LinearMap.BilinForm K Vright), Bright.IsSymm → Bright.Nondegenerate →
      ∀ (Ψ : Vleft ≃ₗ[K] Vright),
        (∀ X : Vleft →ₗ[K] Vleft,
          IsSkewAdjointForBilin Bleft X →
          IsSkewAdjointForBilin Bright (Ψ.toLinearMap ∘ₗ X ∘ₗ Ψ.symm.toLinearMap)) →
        ∀ (Jleft : Vleft →ₗ[K] Vleft) (Jright : Vright →ₗ[K] Vright),
          Ψ.toLinearMap ∘ₗ Jleft ∘ₗ Ψ.symm.toLinearMap = Jright →
          (Ψ.toLinearMap ∘ₗ Jleft = Jright ∘ₗ Ψ.toLinearMap ∧ Ψ.toLinearMap ≠ 0) ∧
          ∃ c : K, c ≠ 0 ∧ ∀ x y : Vleft, Bright (Ψ x) (Ψ y) = c * Bleft x y)

/-- Proof settling `SpinTrialitySignatureObstructionAndLowRankDichotomy`. -/
theorem spinTrialitySignatureObstructionAndLowRankDichotomy_holds :
    SpinTrialitySignatureObstructionAndLowRankDichotomy := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _ φ c hc
    exact no_lieEquiv_maps_spinTriality_to_vectorKthree_cocharacter φ hc
  · intro K _ _
    exact rankFour_nonSimilar_proper_joint_gluing
  · intro K Lleft Lright _ _ _ _ _ _ _ hSL hSR hNe H hL hR
    exact goursat_direct_sum_of_ne_finrank hSL hSR hNe H hL hR
  · intro K Vleft Vright _ _ _ _ _ _ _ BL hSL hNL BR hSR hNR Ψ hSkew JL JR hJ
    exact conformal_hodge_similarity_of_spatial_skew_conj
      BL hSL hNL BR hSR hNR Ψ hSkew JL JR hJ

end TruthMines.HodgeConjecture
