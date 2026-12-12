import TruthMines.Frontier
import TruthMines.HodgeConjecture.GottscheFockAndWittTransfer
import TruthMines.HodgeConjecture.SpinTrialityAndMixedProductGoursat

set_option autoImplicit false

/-!
# Frontier Registry — Sharp Heterogeneous Göttsche Determinant Threshold, Ambient Witt Transitivity, and Spin-Triality / Goursat Obstructions

Registers two self-contained, unconditional algebraic, representation-theoretic, and Lie-theoretic
settled `@[open_question]` theorems in `TruthMines.HodgeConjecture` (while exporting conditional
`O(V, B)`-equivariant source-cover reductions and arithmetic parameter separations as plain theorems
without `@[open_question]`, and without claiming scheme-theoretic singular cohomology transfer):

1. **`SharpHeterogeneousGottscheDeterminantThresholdAndWittTransitivity`** (*settled*):
   - Exact necessary-and-sufficient (`↔`) invariant-theoretic threshold
     `mixedGottscheBlock_detEigen_eq_bot_iff`: across all `MixedGottscheBlockSummand m M` of
     heterogeneous weight profile `weights : Fin m → ℕ`, the block-symmetric `O(V, B)`
     `det`-eigenspace on `(V × U)^M` vanishes identically (`= ⊥`) **if and only if**
     `∑_{f=1}^m maxStaircaseParts (weights f) < Module.finrank K V`;
   - Necessity of full `O(V, B)`-equivariance across determinant-`-1` reflections
     (`soEquivariant_iso_does_not_preserve_detEigen`): an `SO(V, B)`-equivariant linear bijection
     mapping `soFixedSubmodule` onto `soFixedSubmodule` can map a module with `oDetEigenSubmodule = ⊥`
     onto one with `oDetEigenSubmodule = ⊤ ≠ ⊥`;
   - Constructive ambient Witt subspace-transitivity (`exists_ambient_orthogonal_mapping_subspace`)
     over any algebraically closed characteristic-zero field `K` for arbitrary `r`-dimensional
     nondegenerate subspaces `W1, W2 ≤ E`.
2. **`SpinTrialityKillingObstructionStaircaseLineAndGoursatCounterexample`** (*settled*):
   - Uniqueness of both the staircase partition `(1^1, ..., r^1)` (`N = r`) and the one-dimensional
     determinant line `K · b.det` at the single-factor onset `n = triangularNum r`;
   - Signature-`(2, 6)` Killing-form obstruction: `[z(J_spin), z(J_spin)]` contains an explicit
     commutator of Killing norm `+96 > 0`, ruling out any `K`-Lie equivalence of `so(2, 6)` mapping
     `J_spin` to `c • J_vec` (`c ≠ 0`);
   - Rank-`4` `sl_2^3` non-similar jointly faithful proper-gluing counterexample and equal-rank
     spatial conformal Hodge-similarity rigidity.
-/

namespace TruthMines.HodgeConjecture

/-- **Sharp Necessary-and-Sufficient (`↔`) Heterogeneous Göttsche Determinant-Free Threshold,
Necessity of `det = -1` `O(V, B)`-Equivariance, and Ambient Witt Subspace-Transitivity**:
1. On any finite-dimensional nondegenerate symmetric bilinear space `(V, B)` over a
   characteristic-zero field `K`, for any `K`-module `U` and any heterogeneous weight tuple
   `weights : Fin m → ℕ`, every `MixedGottscheBlockSummand m M` of weight profile `weights` has
   trivial block-symmetric `O(V, B)` `det`-eigenspace on `(V × U)^M` (`= ⊥`) **if and only if**
   `(∑ f : Fin m, maxStaircaseParts (weights f)) < Module.finrank K V`;
2. On any finite-dimensional nonzero nondegenerate symmetric bilinear space `(V, B)` over a
   characteristic-zero field `K`, there exist `O(V, B)`-representations `ρTriv, ρDet` on `K` and an
   `SO(V, B)`-equivariant linear isomorphism `φ : K ≃ₗ[K] K` mapping `soFixedSubmodule B ρTriv`
   onto `soFixedSubmodule B ρDet` while `oDetEigenSubmodule B ρTriv = ⊥` and
   `oDetEigenSubmodule B ρDet = ⊤ ≠ ⊥`;
3. Over any algebraically closed characteristic-zero field `K`, any two `r`-dimensional
   nondegenerate subspaces `W1, W2 ≤ E` of a finite-dimensional nondegenerate symmetric bilinear
   space `(E, BE)` are intertwined by an ambient orthogonal transformation
   `g0 ∈ OrthogonalSubgroup BE` (`Submodule.map (g0 : E ≃ₗ[K] E).toLinearMap W1 = W2`). -/
@[open_question, search_keys "orthogonal group invariants" "block-symmetric multilinear forms" "Göttsche Fock module" "staircase partition threshold" "Witt subspace transitivity"]
def SharpHeterogeneousGottscheDeterminantThresholdAndWittTransitivity : Prop :=
  (∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
    ∀ (U : Type) [AddCommGroup U] [Module K U] {m : ℕ} (weights : Fin m → ℕ),
      (∀ (M : ℕ) (G : MixedGottscheBlockSummand m M),
        G.weights = weights →
        blockSymmetricSubmodule (K := K) (V := V × U) G.blockOf ⊓
          oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M) = ⊥) ↔
        (∑ f : Fin m, maxStaircaseParts (weights f)) < Module.finrank K V) ∧
  (∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
    ∃ (ρTriv ρDet : OrthogonalSubgroup B →* (K ≃ₗ[K] K)) (φ : K ≃ₗ[K] K),
      (∀ (g : OrthogonalSubgroup B),
        (g : V ≃ₗ[K] V) ∈ SpecialOrthogonalSubgroup B →
        ∀ x : K, φ (ρTriv g x) = ρDet g (φ x)) ∧
      (∀ y ∈ soFixedSubmodule B ρDet, ∃ x ∈ soFixedSubmodule B ρTriv, φ x = y) ∧
      oDetEigenSubmodule B ρTriv = ⊥ ∧
      oDetEigenSubmodule B ρDet = ⊤ ∧
      oDetEigenSubmodule B ρDet ≠ ⊥) ∧
  (∀ {K E : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (BE : LinearMap.BilinForm K E), BE.IsSymm → BE.Nondegenerate →
    ∀ {r : ℕ} (W1 W2 : Submodule K E),
      Module.finrank K W1 = r → Module.finrank K W2 = r →
      (bilinRestrict BE W1).Nondegenerate → (bilinRestrict BE W2).Nondegenerate →
      ∃ g0 : OrthogonalSubgroup BE,
        (∀ w : W1, (g0 : E ≃ₗ[K] E) w.1 ∈ W2) ∧
        (∀ w : W2, (g0 : E ≃ₗ[K] E).symm w.1 ∈ W1) ∧
        Submodule.map (g0 : E ≃ₗ[K] E).toLinearMap W1 = W2)

/-- Proof settling `SharpHeterogeneousGottscheDeterminantThresholdAndWittTransitivity`. -/
theorem sharpHeterogeneousGottscheDeterminantThresholdAndWittTransitivity_holds :
    SharpHeterogeneousGottscheDeterminantThresholdAndWittTransitivity := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ _ _ B hSymm hNondegen U _ _ m weights
    exact mixedGottscheBlock_detEigen_eq_bot_iff B hSymm hNondegen U weights
  · intro K V _ _ _ _ _ _ B hSymm hNondegen
    exact soEquivariant_iso_does_not_preserve_detEigen B hSymm hNondegen
  · intro K E _ _ _ _ _ _ BE hSymmE hNondegenE r W1 W2 hR1 hR2 hN1 hN2
    exact exists_ambient_orthogonal_mapping_subspace BE hSymmE hNondegenE W1 W2 hR1 hR2 hN1 hN2

/-- **Unique One-Dimensional Staircase Determinant Line, Signature-`(2, 6)` Killing-Form Obstruction
to Rank-Eight `D_4` Spin Triality, Rank-Four Goursat Counterexample, and Conformal-Similarity
Rigidity**:
1. At single-factor onset `n = triangularNum r` (`m = 1`, `r = finrank K V ≥ 1`), every
   `PowerPartitionSummand (triangularNum r) 1 N` supporting a nonzero block-symmetric
   `det`-eigenform `Φ` uniquely forces `S.activeLevels 0 = Icc 1 r`, `N = r`, and
   `Φ = (Φ b) • b.det.toMultilinearMap` on the one-dimensional determinant line `K · b.det`;
2. Over any linearly ordered field `K`, `[z(J_spin), z(J_spin)]` in `so(2, 6)` contains an explicit
   commutator element of Killing norm `+96 > 0`, and no `K`-Lie equivalence of `so(2, 6)` maps
   `J_spin` to `c • J_vec` (`c ≠ 0`);
3. Rank-four `sl_2^3` jointly faithful non-similar proper joint-subalgebra counterexample and
   equal-rank spatial conformal-similarity rigidity for skew-adjoint endomorphism conjugations. -/
@[open_question, search_keys "so(2,6) Killing form" "D4 spin triality" "staircase determinant line" "Goursat lemma" "sl_2 triple"]
def SpinTrialityKillingObstructionStaircaseLineAndGoursatCounterexample : Prop :=
  (∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
    ∀ {N r : ℕ}, 1 ≤ r → Module.finrank K V = r →
      ∀ (b : Module.Basis (Fin r) K V)
        (S : PowerPartitionSummand (triangularNum r) 1 N)
        {Φ : MultilinearMap K (fun _ : Fin N => V) K},
        Φ ∈ blockSymmetricSubmodule (K := K) (V := V) S.blockOf →
        Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N) →
        Φ ≠ 0 →
        S.activeLevels 0 = Finset.Icc 1 r ∧ N = r ∧
          ∀ hNR : N = r,
            (hNR ▸ Φ : MultilinearMap K (fun _ : Fin r => V) K) =
              ((hNR ▸ Φ : MultilinearMap K (fun _ : Fin r => V) K) b) • b.det.toMultilinearMap) ∧
  (∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    (∃ Y ∈ DerivedCentralizerSubmodule K (spinTrialityCocharacter K),
      killingForm K (soTwoSix K) Y Y = 96 ∧
      (0 : K) < killingForm K (soTwoSix K) Y Y) ∧
    (∀ (φ : soTwoSix K ≃ₗ⁅K⁆ soTwoSix K) {c : K},
      c ≠ 0 → φ (spinTrialityCocharacter K) ≠ c • vectorKthreeCocharacter K)) ∧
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

/-- Proof settling `SpinTrialityKillingObstructionStaircaseLineAndGoursatCounterexample`. -/
theorem spinTrialityKillingObstructionStaircaseLineAndGoursatCounterexample_holds :
    SpinTrialityKillingObstructionStaircaseLineAndGoursatCounterexample := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _ _ B hSymm hNondegen N r hr hRank b S Φ hSym hDet hNe
    obtain ⟨hAct, _, _, hNR, hLine⟩ :=
      staircase_singleFactor_unique_partition_and_unique_det_line
        B hSymm hNondegen hr hRank b S hSym hDet hNe
    exact ⟨hAct, hNR, hLine⟩
  · intro K _ _ _
    obtain ⟨hMem, hEq96, hPos⟩ :=
      spinTriality_derivedCentralizer_has_positive_killing (K := K)
    exact ⟨⟨_, hMem, hEq96, hPos⟩, fun φ {c} hc =>
      no_lieEquiv_maps_spinTriality_to_vectorKthree_cocharacter φ hc⟩
  · intro K _ _
    exact rankFour_nonSimilar_proper_joint_gluing
  · intro K Vleft Vright _ _ _ _ _ _ _ BL hSL hNL BR hSR hNR Ψ hSkew JL JR hJ
    exact conformal_hodge_similarity_of_spatial_skew_conj
      BL hSL hNL BR hSR hNR Ψ hSkew JL JR hJ

end TruthMines.HodgeConjecture
