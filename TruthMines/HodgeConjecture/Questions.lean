import TruthMines.Frontier
import TruthMines.HodgeConjecture.OrthogonalParityAndTannakianDichotomy
import TruthMines.HodgeConjecture.PartitionCapacityAndPowerThresholds
import TruthMines.HodgeConjecture.SpinTrialityAndMixedProductGoursat

set_option autoImplicit false

/-!
# Frontier Registry — The Hodge Conjecture: Orthogonal Parity, Partition Capacity, and Spin Triality

Registers three pure-kernel theorem suites advancing the Tannakian parity structure,
partition-capacity self-power thresholds, Hard Lefschetz middle-degree determinant window,
and signature-`(2, 6)` Killing-form spin-triality obstruction for the rational Hodge Conjecture
on projective hyper-Kähler varieties of `K3^[n]`-type and their powers and mixed products.
-/

namespace TruthMines.HodgeConjecture

/-- **Settled Suite One — Orthogonal Motivic Parity Decomposition and Partnerless Five-Way
All-Power Hodge Equivalence**:
For any nondegenerate symmetric bilinear space `(V, B)` over a characteristic-zero field `K`,
any subgroup `SO(V, B) ≤ Gmot ≤ O(V, B)`, and any indexed family `ρ` of `O(V, B)`-representations
with a single nontrivial `det`-semi-invariant onset `baseIdx`, equality `Gmot = SO(V, B)`,
triviality of the determinant character on `Gmot`, full Hodge algebraicity `Fix(Gmot) = Fix(SO)`
across the entire family, Hodge algebraicity at `baseIdx`, and algebraicity of a single nonzero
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

/-- **Settled Suite Two — Partition-Capacity Self-Power Thresholds, Unbounded Gain over
Free-Polynomial Level Bounds, and Hard Lefschetz All-Intermediate-Degree Window**:
1. The partition-capacity bound `n < triangularNum (ceilDiv r m)` strictly subsumes the prior
   free-polynomial bound and achieves an unbounded strict dimension gain `q - q / m → ∞` along the
   infinite family `r = q * m + 1`, unlocking new concrete thresholds for `r = 22` and RM `d = 5`;
2. Under an `O(V, B)`-equivariant Hard Lefschetz operator injective from `onset` to `D - onset`,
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
  refine ⟨?_, ?_, concrete_veryGeneral_and_realMultiplication_improvements, ?_⟩
  · intro n m r hm hr hn hFree
    exact freePolynomial_implies_partitionCapacity hm hr hn hFree
  · intro m q n hm hq hL hU
    exact unbounded_strict_improvement_family hm hq hL hU
  · intro K V H _ _ _ _ _ B ρ Hdeg L hGr hEq D onset hLe hBel hAb hInj hOn
    exact hardLefschetz_detEigen_middle_window_iff
      B ρ Hdeg L hGr hEq D onset hLe hBel hAb hInj hOn

/-- **Settled Suite Three — Hodge–Riemann Signature-`(2, 6)` Killing-Form Obstruction to Rank-Eight
`D_4` Spin Triality, Rank-Four Non-Similar Gluing Counterexample, and Goursat Dichotomy**:
1. Over any linearly ordered field `K`, no `K`-Lie equivalence of `so(2, 6)` maps the spin-triality
   K3 cocharacter `J_spin` (`[z(J_spin), z(J_spin)]` having an element of Killing norm `+96 > 0`) to
   any nonzero scalar multiple of the vector K3 cocharacter `J_vec` (nonpositive Killing norm `≤ 0`);
2. In rank four (`so(2, 2) ≅ sl_2 × sl_2`), `sl_2^3` acting via `(1, 2)` and `(1, 3)` yields two
   faithful representations with scalar endomorphisms and zero intertwiners (`Hom = 0`) whose joint
   Lie algebra is nevertheless a strict proper subalgebra of the product;
3. Cocharacter-intertwining Goursat dichotomy and injectivity of `orthogonalLieDim` on `r ≥ 2`
   (with `orthogonalLieDim r > 6` for `r ≥ 5`). -/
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
  (∀ {K Lleft Lright : Type} [CommRing K] [LieRing Lleft] [LieAlgebra K Lleft]
    [LieRing Lright] [LieAlgebra K Lright],
    IsSimpleLieAlgebra K Lleft → IsSimpleLieAlgebra K Lright →
    ∀ (H : LieSubalgebra K (Lleft × Lright)),
      (∀ x : Lleft, ∃ y : Lright, (x, y) ∈ H) →
      (∀ y : Lright, ∃ x : Lleft, (x, y) ∈ H) →
      ∀ (Xleft : Lleft) (Xright : Lright), (Xleft, Xright) ∈ H →
        H = ⊤ ∨
          ∃ φ : Lleft ≃ₗ⁅K⁆ Lright,
            (∀ p : Lleft × Lright, p ∈ H ↔ p.2 = φ p.1) ∧ φ Xleft = Xright) ∧
  ((∀ {rLeft rRight : ℕ}, 2 ≤ rLeft → 2 ≤ rRight →
      orthogonalLieDim rLeft = orthogonalLieDim rRight → rLeft = rRight) ∧
   (∀ {r : ℕ}, 5 ≤ r → 6 < orthogonalLieDim r))

/-- Proof settling `SpinTrialitySignatureObstructionAndLowRankDichotomy`. -/
theorem spinTrialitySignatureObstructionAndLowRankDichotomy_holds :
    SpinTrialitySignatureObstructionAndLowRankDichotomy := by
  refine ⟨?_, ?_, ?_, orthogonalLieDim_inj_and_gt_six⟩
  · intro K _ _ _ φ c hc
    exact no_lieEquiv_maps_spinTriality_to_vectorKthree_cocharacter φ hc
  · intro K _ _
    exact rankFour_nonSimilar_proper_joint_gluing
  · intro K Lleft Lright _ _ _ _ _ hSL hSR H hL hR XL XR hJ
    exact goursat_lieSubalgebra_direct_sum_or_isomorphism_graph hSL hSR H hL hR XL XR hJ

end TruthMines.HodgeConjecture
