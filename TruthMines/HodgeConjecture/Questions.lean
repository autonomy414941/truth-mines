import TruthMines.Frontier
import TruthMines.HodgeConjecture.GottscheFockAndWittTransfer
import TruthMines.HodgeConjecture.SpinTrialityAndMixedProductGoursat

set_option autoImplicit false

/-!
# Frontier Registry — The Hodge Conjecture: Göttsche Partition Capacity, Ambient Witt Transfer, and Spin-Triality Obstructions

Registers two settled `@[open_question]` advances in `TruthMines.HodgeConjecture` (reserving
`@[open_question]` strictly for genuinely new mathematical advances over external December 2026
bounds and obstructions, while exporting conditional parity/Lefschetz equivalence summaries as plain
theorems without `@[open_question]`):

1. **`GottschePartitionCapacityMixedProductAndWittAdvance`** (*settled*):
   - Unconditional vanishing of `det`-eigenclasses and motivic Galois equality
     `gmotFixedSubmodule = soFixedSubmodule` on any `O(V, B)`-representation covered on
     `SO(V, B)`-invariants by mixed-weight `(V × U a)` Göttsche block modules whenever
     `∑_{f=1}^m maxStaircaseParts ((G a).weights f) < Module.finrank K V`, plus unconditional
     discharge of `hSummandWitness` on graded `V × (∀ d : Fin D, Ufam d)` Göttsche sources;
   - Direct characteristic-zero subspace restriction (`T ≤ Vsurf`) and constructive ambient Witt
     subspace-transitivity (`exists_ambient_orthogonal_mapping_subspace`,
     `ambient_witt_surface_gottsche_iso_detEigen_eq_bot`) over algebraically closed fields for any
     nondegenerate `T ≤ E` of rank `1 ≤ r ≤ finrank K Vsurf`;
   - Unbounded gain `q - q / m` over `FreePolynomialDeterminantFree` along `r = q * m + 1`, newly
     unlocked Picard-one K3 Hilbert scheme (`r = 21`) self-power ranges (`m ∈ {2, 4, 5, 10}`),
     `r = 22` ranges, and heterogeneous mixed-dimension certificates (`(152, 14)` at `r = 21` and
     `(170, 14)`, `(135, 14, 2)` at `r = 22`).
2. **`SpinTrialityObstructionGoursatAndUniqueStaircaseLine`** (*settled*):
   - Uniqueness of both the staircase partition `(1^1, ..., r^1)` (`N = r`) and the one-dimensional
     determinant line `K · b.det` at the single-factor onset `n = triangularNum r`;
   - Signature-`(2, 6)` Killing-form obstruction ruling out any `K`-Lie equivalence of `so(2, 6)`
     mapping `J_spin` to `c • J_vec` (`c ≠ 0`), rank-`4` `sl_2^3` non-similar jointly faithful
     gluing counterexample, distinct-dimension Goursat splitting, and equal-rank spatial conformal
     Hodge-similarity rigidity.
-/

namespace TruthMines.HodgeConjecture

/-- **Göttsche Direct-Sum Partition-Capacity Vanishing, Heterogeneous Mixed-Dimension Products,
Constructive Ambient Witt Transfer, and Picard-One / Rank-22 Threshold Improvements**:
1. On any finite-dimensional nonzero nondegenerate symmetric bilinear space `(V, B)` over a
   characteristic-zero field `K`, any `O(V, B)`-representation `(H, ρ)` covered on
   `SO(V, B)`-invariants by a finite family of `O(V, B)`-equivariant maps from mixed-weight
   `(V × U a)` Göttsche block modules `G a` with
   `∑_{f=1}^m maxStaircaseParts ((G a).weights f) < Module.finrank K V` satisfies
   `oDetEigenSubmodule B ρ = ⊥` and `gmotFixedSubmodule = soFixedSubmodule` across all
   `SO(V, B) ≤ Gmot ≤ O(V, B)`;
2. Over any algebraically closed characteristic-zero field `K`, any two `r`-dimensional
   nondegenerate subspaces `W1, W2 ≤ E` of `(E, BE)` are intertwined by an ambient orthogonal
   transformation `g0 ∈ OrthogonalSubgroup BE` (`Submodule.map g0.1 W1 = W2`), and any
   `O(E, BE)`-representation whose `O(Vsurf)`-restriction is `O(Vsurf)`-equivariantly isomorphic to
   a finite sum of mixed-weight `(Vsurf × U a)` Göttsche block modules with
   `∑_f maxStaircaseParts ((G a).weights f) < r` (`1 ≤ r ≤ finrank K Vsurf`) has trivial
   `O(T)`-`det`-eigenspace (`= ⊥`) and `gmotFixedSubmodule = soFixedSubmodule` for every
   `r`-dimensional nondegenerate `T ≤ E`;
3. `PartitionCapacityDeterminantFree` strictly dominates `FreePolynomialDeterminantFree` with
   unbounded gain `q - q / m` along `r = q * m + 1`, unlocking new ranges at `r = 21`
   (`m = 2`: `n ∈ [61, 65]`; `m = 4`: `n ∈ [17, 20]`; `m = 5`: `n ∈ [11, 14]`; `m = 10`:
   `n ∈ [4, 5]`), `r = 22` (`m ∈ {3, 4, 5, 7, 10}`), `r = 5`, and heterogeneous mixed-dimension
   products `(152, 14)` (`r = 21`) and `(170, 14)`, `(135, 14, 2)` (`r = 22`). -/
@[open_question, search_keys "Hodge conjecture" "Hilbert scheme of points on K3" "de Cataldo Migliorini" "partition capacity" "Witt theorem"]
def GottschePartitionCapacityMixedProductAndWittAdvance : Prop :=
  (∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
    ∀ {α : Type} [Fintype α] {m : ℕ} (M : α → ℕ) (U : α → Type)
      [∀ a, AddCommGroup (U a)] [∀ a, Module K (U a)]
      (G : ∀ a : α, MixedGottscheBlockSummand m (M a)),
      (∀ a : α, (∑ f : Fin m, maxStaircaseParts ((G a).weights f)) < Module.finrank K V) →
      ∀ {H : Type} [AddCommGroup H] [Module K H]
        (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
        (ι : ∀ a : α,
          blockSymmetricSubmodule (K := K) (V := V × U a) (G a).blockOf →ₗ[K] H),
        (∀ (a : α) (g : OrthogonalSubgroup B) x,
          ι a (gottscheBlockSymmetricOrthAction B (U a) (G a).blockOf g x) = ρ g (ι a x)) →
        (∀ y ∈ soFixedSubmodule B ρ,
          ∃ x : ∀ a : α, blockSymmetricSubmodule (K := K) (V := V × U a) (G a).blockOf,
            (∀ a : α, x a ∈ soFixedSubmodule B
              (gottscheBlockSymmetricOrthAction B (U a) (G a).blockOf)) ∧
            (∑ a : α, ι a (x a)) = y) →
        oDetEigenSubmodule B ρ = ⊥ ∧
          ∀ (Gmot : Subgroup (V ≃ₗ[K] V)),
            SpecialOrthogonalSubgroup B ≤ Gmot →
            ∀ (hUpper : Gmot ≤ OrthogonalSubgroup B),
              gmotFixedSubmodule B Gmot hUpper ρ = soFixedSubmodule B ρ) ∧
  (∀ {K E : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm), BE.Nondegenerate →
    ∀ (Vsurf T : Submodule K E)
      (hNondegenSurf : (bilinRestrict BE Vsurf).Nondegenerate)
      (hNondegenT : (bilinRestrict BE T).Nondegenerate)
      {r : ℕ}, 1 ≤ r → r ≤ Module.finrank K Vsurf → Module.finrank K T = r →
      ∀ {α : Type} [Fintype α] {m : ℕ} (M : α → ℕ) (U : α → Type)
        [∀ a, AddCommGroup (U a)] [∀ a, Module K (U a)]
        (G : ∀ a : α, MixedGottscheBlockSummand m (M a)),
        (∀ a : α, (∑ f : Fin m, maxStaircaseParts ((G a).weights f)) < r) →
        ∀ {H : Type} [AddCommGroup H] [Module K H]
          (ρE : OrthogonalSubgroup BE →* (H ≃ₗ[K] H))
          (iso : (∀ a : α,
            blockSymmetricSubmodule (K := K) (V := Vsurf × U a) (G a).blockOf) ≃ₗ[K] H),
          (∀ (g : OrthogonalSubgroup (bilinRestrict BE Vsurf)) x,
            iso (piOrthAction (bilinRestrict BE Vsurf)
              (fun a => gottscheBlockSymmetricOrthAction (bilinRestrict BE Vsurf) (U a) (G a).blockOf)
              g x) =
            ρE (liftOrthogonalSubspace BE hSymmE Vsurf hNondegenSurf g) (iso x)) →
          oDetEigenSubmodule (bilinRestrict BE T)
            (ρE.comp (liftOrthogonalSubspace BE hSymmE T hNondegenT)) = ⊥) ∧
  (∀ {m q n : ℕ}, 2 ≤ m → 2 ≤ q →
    triangularNum q + q / m + 1 ≤ n → n ≤ triangularNum (q + 1) - 1 →
    PartitionCapacityDeterminantFree n m (q * m + 1) ∧
      ¬ FreePolynomialDeterminantFree n m (q * m + 1) ∧
      q - q / m = (triangularNum (q + 1) - 1) - (triangularNum q + q / m)) ∧
  ((∀ n ∈ Finset.Icc 61 65,
      PartitionCapacityDeterminantFree n 2 21 ∧ ¬ FreePolynomialDeterminantFree n 2 21) ∧
   (∀ n ∈ Finset.Icc 17 20,
      PartitionCapacityDeterminantFree n 4 21 ∧ ¬ FreePolynomialDeterminantFree n 4 21) ∧
   (∀ n ∈ Finset.Icc 11 14,
      PartitionCapacityDeterminantFree n 5 21 ∧ ¬ FreePolynomialDeterminantFree n 5 21) ∧
   (∀ n ∈ Finset.Icc 4 5,
      PartitionCapacityDeterminantFree n 10 21 ∧ ¬ FreePolynomialDeterminantFree n 10 21)) ∧
  (maxStaircaseParts 152 + maxStaircaseParts 14 < 21 ∧
   maxStaircaseParts 170 + maxStaircaseParts 14 < 22 ∧
   maxStaircaseParts 135 + maxStaircaseParts 14 + maxStaircaseParts 2 < 22)

/-- Proof settling `GottschePartitionCapacityMixedProductAndWittAdvance`. -/
theorem gottschePartitionCapacityMixedProductAndWittAdvance_holds :
    GottschePartitionCapacityMixedProductAndWittAdvance := by
  obtain ⟨_, _, h21, _, h22a, _, _, h22b⟩ := concrete_mixedDimension_gottsche_improvements
  refine ⟨?_, ?_, ?_, concrete_picard1_k3Hilbert_r21_improvements, ⟨h21, h22a, h22b⟩⟩
  · intro K V _ _ _ _ _ _ B hSymm hNondegen α _ m M U _ _ G hCap H _ _ ρ ι hEq hSurj
    exact gottsche_mixed_source_detEigen_eq_bot_and_hodge_equality
      B hSymm hNondegen M U G hCap ρ ι hEq hSurj
  · intro K E _ _ _ _ _ _ BE hSymmE hNondegenE Vsurf T hNS hNT r hr hrLe hRT
      α _ m M U _ _ G hCap H _ _ ρE iso hIso
    exact (ambient_witt_surface_gottsche_iso_detEigen_eq_bot
      BE hSymmE hNondegenE Vsurf T hNS hNT hr hrLe hRT M U G hCap ρE iso hIso).1
  · intro m q n hm hq hL hU
    exact unbounded_strict_improvement_family hm hq hL hU

/-- **Unique One-Dimensional Staircase Determinant Line, Signature-`(2, 6)` Killing-Form Obstruction
to Rank-Eight `D_4` Spin Triality, Rank-Four Counterexample, and Conformal Hodge-Similarity Goursat
Rigidity**:
1. At single-factor onset `n = triangularNum r` (`m = 1`, `r = finrank K V ≥ 1`), every
   `PowerPartitionSummand (triangularNum r) 1 N` supporting a nonzero block-symmetric
   `det`-eigenform `Φ` uniquely forces `S.activeLevels 0 = Icc 1 r`, `N = r`, and
   `Φ = (Φ b) • b.det.toMultilinearMap` on the one-dimensional determinant line `K · b.det`;
2. Over any linearly ordered field `K`, no `K`-Lie equivalence of `so(2, 6)` maps the spin-triality
   K3 cocharacter `J_spin` (`+96 > 0` Killing norm on `[z(J_spin), z(J_spin)]`) to `c • J_vec`
   (`c ≠ 0`, Killing norm `≤ 0`);
3. Rank-four `sl_2^3` jointly faithful non-similar proper joint-subalgebra counterexample,
   distinct-dimension Goursat direct-sum splitting, and equal-rank spatial conformal
   Hodge-similarity rigidity. -/
@[open_question, search_keys "Hodge conjecture" "Mumford-Tate group" "D4 spin triality" "staircase determinant line" "Goursat lemma"]
def SpinTrialityObstructionGoursatAndUniqueStaircaseLine : Prop :=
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

/-- Proof settling `SpinTrialityObstructionGoursatAndUniqueStaircaseLine`. -/
theorem spinTrialityObstructionGoursatAndUniqueStaircaseLine_holds :
    SpinTrialityObstructionGoursatAndUniqueStaircaseLine := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _ _ B hSymm hNondegen N r hr hRank b S Φ hSym hDet hNe
    obtain ⟨hAct, _, _, hNR, hLine⟩ :=
      staircase_singleFactor_unique_partition_and_unique_det_line
        B hSymm hNondegen hr hRank b S hSym hDet hNe
    exact ⟨hAct, hNR, hLine⟩
  · intro K _ _ _ φ c hc
    exact no_lieEquiv_maps_spinTriality_to_vectorKthree_cocharacter φ hc
  · intro K _ _
    exact rankFour_nonSimilar_proper_joint_gluing
  · intro K Vleft Vright _ _ _ _ _ _ _ BL hSL hNL BR hSR hNR Ψ hSkew JL JR hJ
    exact conformal_hodge_similarity_of_spatial_skew_conj
      BL hSL hNL BR hSR hNR Ψ hSkew JL JR hJ

end TruthMines.HodgeConjecture
