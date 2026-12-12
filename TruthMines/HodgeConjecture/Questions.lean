import TruthMines.Frontier
import TruthMines.HodgeConjecture.FactorwiseHardLefschetzAndRealMultiplication

set_option autoImplicit false

/-!
# Frontier Registry — Factorwise Hard Lefschetz and Real-Multiplication Advances on `K3^[n]`-Type Products

Registers two genuinely new mathematical advances over the December 6–7, 2026 Hodge-conjecture
results on products of projective hyper-Kähler varieties of `K3^[n]`-type (`hodge_conjecture_226`
v2, Theorem C & Corollary D(3); `hodge_conjecture_227` v2, Theorem 1 & Corollary 3), requiring
**only** `SO`-equivariant motivic retractions (zero `O(T)` target action, zero `det = -1`
reflection compatibility hypothesis, and zero de Cataldo–Migliorini transfer assumption):

1. **`FactorwiseHardLefschetzKunnethHodgeAlgebraicityAdvance`** (*settled*):
   - Applies factorwise algebraic Hard Lefschetz (`q_f = min(p_f, 2n_f - p_f) ≤ n_f`) on each
     Künneth factor before Floccari–Fu level-symmetric expansion (`FactorwiseHardLefschetzProductSystem`),
     proving `Alg p = soOnlyFixedSubmodule B (ρSO p)` in every degree `2p` with
     `min(p, 2 ∑_f n_f - p) < capacityConstrainedOnset nVec (finrank K V)` and across **all**
     degrees whenever `∑_f maxStaircaseParts (n_f) < finrank K V`;
   - Machine-checks the exact equivalence between Paper 226 Theorem C's multiset criterion
     `n * m < paper226MultisetCost n m r` and `FreePolynomialDeterminantFree n m r`, together with
     strict unbounded dominance `capacityConstrainedOnset = ⊤` vs `paper226MultisetCost ≤ ↑(n * m)`
     across intervals of length `q - q / m → ∞` along `r = q * m + 1`.
2. **`RealMultiplicationFactorwiseHardLefschetzHodgeAdvance`** (*settled*):
   - Proves multi-orthogonal block-symmetric invariant collapse
     (`multiOrthogonal_blockSymmetric_soFixed_eq_oFixed_of_card_lt`) across `∏_{σ=1}^e SO(W_σ, B_σ)
     ≤ ∏_{σ=1}^e O(W_σ, B_σ)` whenever active blocks are `< d = finrank K (W_σ)`, and establishes
     the Real-Multiplication Factorwise Hard Lefschetz Product Theorem
     (`realMultiplication_factorwise_hardLefschetz_product_hodge_eq_algebraic`), strictly improving
     Paper 227 Theorem 1 & Corollary 3 (including `n = 5, m = 2, d = 5`).
-/

namespace TruthMines.HodgeConjecture

/-- **Factorwise Hard Lefschetz Künneth Hodge-Algebraicity Theorem and Unbounded Strict Improvement
Over Paper 226 Theorem C (`paper226MultisetCost`)**:
1. Paper 226's pooled multiset threshold `paper226MultisetCost n m r` satisfies
   `(((n * m : ℕ) : WithTop ℕ) < paper226MultisetCost n m r) ↔ FreePolynomialDeterminantFree n m r`,
   and for every `m ≥ 2, q ≥ 2` (`r = q * m + 1`) and every `n` in the interval
   `triangularNum q + q / m + 1 ≤ n ≤ triangularNum (q + 1) - 1` (length `q - q / m`),
   `capacityConstrainedOnset (fun _ : Fin m => n) (q * m + 1) = ⊤` holds while
   `paper226MultisetCost n m (q * m + 1) ≤ ((n * m : ℕ) : WithTop ℕ)`;
2. On any finite-dimensional nonzero nondegenerate symmetric bilinear space `(V, B)` in
   characteristic zero and any `FactorwiseHardLefschetzProductSystem B nVec` (carrying **only** an
   `SO(V, B)` action on target cohomology), `sys.Alg p = soOnlyFixedSubmodule B (sys.ρSO p)` holds
   whenever `↑(min p (2 * ∑_f nVec f - p)) < capacityConstrainedOnset nVec (Module.finrank K V)`
   (`p ≤ 2 * ∑_f nVec f`), and across **all** degrees `p ≤ 2 * ∑_f nVec f` whenever `∀ f, 2 ≤ nVec f`
   and `(∑ f : Fin m, maxStaircaseParts (nVec f)) < Module.finrank K V`. -/
@[open_question, search_keys "Hodge conjecture" "K3^[n]-type" "Floccari-Fu" "factorwise Hard Lefschetz" "capacityConstrainedOnset"]
def FactorwiseHardLefschetzKunnethHodgeAlgebraicityAdvance : Prop :=
  ((∀ n m r : ℕ,
      (((n * m : ℕ) : WithTop ℕ) < paper226MultisetCost n m r) ↔
        FreePolynomialDeterminantFree n m r) ∧
    (∀ {m q n : ℕ}, 2 ≤ m → 2 ≤ q →
      triangularNum q + q / m + 1 ≤ n → n ≤ triangularNum (q + 1) - 1 →
      capacityConstrainedOnset (fun _ : Fin m => n) (q * m + 1) = ⊤ ∧
      paper226MultisetCost n m (q * m + 1) ≤ ((n * m : ℕ) : WithTop ℕ) ∧
      q - q / m = (triangularNum (q + 1) - 1) - (triangularNum q + q / m))) ∧
  (∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate →
    ∀ {m : ℕ} {nVec : Fin m → ℕ}
      (sys : FactorwiseHardLefschetzProductSystem.{0, 0, 0, 0} B nVec),
      (∀ {p : ℕ}, p ≤ 2 * (∑ f : Fin m, nVec f) →
        ((min p (2 * (∑ f : Fin m, nVec f) - p) : ℕ) : WithTop ℕ) <
          capacityConstrainedOnset nVec (Module.finrank K V) →
        sys.Alg p = soOnlyFixedSubmodule B (sys.ρSO p)) ∧
      ((∀ f : Fin m, 2 ≤ nVec f) →
        (∑ f : Fin m, maxStaircaseParts (nVec f)) < Module.finrank K V →
        ∀ p ≤ 2 * (∑ f : Fin m, nVec f),
          sys.Alg p = soOnlyFixedSubmodule B (sys.ρSO p)))

/-- Proof settling `FactorwiseHardLefschetzKunnethHodgeAlgebraicityAdvance`. -/
theorem factorwiseHardLefschetzKunnethHodgeAlgebraicityAdvance_holds :
    FactorwiseHardLefschetzKunnethHodgeAlgebraicityAdvance := by
  refine ⟨⟨paper226_allDegrees_criterion_iff_freePolynomialDeterminantFree, ?_⟩, ?_⟩
  · intro m q n hm hq hLow hHigh
    obtain ⟨hPart, hNotFree, hGap⟩ := unbounded_strict_improvement_family hm hq hLow hHigh
    have hTriGe : 3 ≤ triangularNum q :=
      le_trans (show 3 ≤ triangularNum 2 by decide) (triangularNum_mono hq)
    have hnGeTwo : 2 ≤ n :=
      le_trans (Nat.succ_le_succ (le_trans (by decide : 1 ≤ 3)
        (le_trans hTriGe (Nat.le_add_right _ _)))) hLow
    have hEq := (capacityConstrainedOnset_const_eq_and_ge_paper226
      (n := n) (m := m) (r := q * m + 1) (by omega) (by omega) hnGeTwo).1
    refine ⟨hEq.trans ((partitionOnsetHalfDegree_eq_top_iff n m (q * m + 1)).mpr hPart), ?_, hGap⟩
    by_contra hNotLe
    exact hNotFree ((paper226_allDegrees_criterion_iff_freePolynomialDeterminantFree
      n m (q * m + 1)).mp (lt_of_not_ge hNotLe))
  · intro K V _ _ _ _ _ _ B hSymm hNondegen m nVec sys
    exact factorwise_hardLefschetz_product_hodge_eq_algebraic B hSymm hNondegen sys

/-- **Real-Multiplication Multi-Orthogonal Invariant Collapse and Factorwise Hard Lefschetz Upgrade
Over Paper 227 Theorem 1 (`∏_{σ=1}^e SO(W_σ, B_σ)`)**:
1. On any finite family `(W_σ, B_σ)` (`σ : Fin e`) of finite-dimensional nonzero nondegenerate
   symmetric bilinear spaces in characteristic zero, whenever
   `(Finset.univ.image blockOf).card < Module.finrank K (W σ)` for all `σ`, every block-symmetric
   multilinear form on `∀ σ, W_σ` fixed by `∏_σ SO(W_σ, B_σ)` is fixed by `∏_σ O(W_σ, B_σ)`;
2. For any `RealMultiplicationProductSystem B nVec` with `∀ σ, Module.finrank K (W σ) = d`,
   `sys.Alg p = multiSOOnlyFixedSubmodule B (sys.ρSO p)` holds in every half-degree
   `p ≤ 2 * ∑_f nVec f` with `↑(min p (2 * ∑_f nVec f - p)) < capacityConstrainedOnset nVec d`
   (and across **all** degrees whenever `∀ f, 2 ≤ nVec f` and `∑_f maxStaircaseParts (nVec f) < d`,
   including `n = 5, m = 2, d = 5` where `capacityConstrainedOnset ![5, 5] 5 = ⊤` while
   `paper226MultisetCost 5 2 5 = ↑9 ≤ ↑10`). -/
@[open_question, search_keys "Hodge conjecture" "real multiplication" "K3^[n]-type" "Zarhin Hodge group" "multi-orthogonal invariants"]
def RealMultiplicationFactorwiseHardLefschetzHodgeAdvance : Prop :=
  (∀ {K : Type} [Field K] [CharZero K] {e N : ℕ} {W : Fin e → Type}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    [∀ σ, FiniteDimensional K (W σ)] [∀ σ, Nontrivial (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ)),
    (∀ σ : Fin e, (B σ).IsSymm) → (∀ σ : Fin e, (B σ).Nondegenerate) →
    ∀ {BIdx : Type} [DecidableEq BIdx] (blockOf : Fin N → BIdx),
      (∀ σ : Fin e, (Finset.univ.image blockOf).card < Module.finrank K (W σ)) →
      ∀ {Ψ : MultilinearMap K (fun _ : Fin N => ∀ σ : Fin e, W σ) K},
        Ψ ∈ blockSymmetricSubmodule (K := K) (V := ∀ σ : Fin e, W σ) blockOf →
        (∀ g : MultiSpecialOrthogonalGroup B,
          multiOrthMultilinearAction B N (multiSOToMultiOHom B g) Ψ = Ψ) →
        ∀ g : MultiOrthogonalGroup B, multiOrthMultilinearAction B N g Ψ = Ψ) ∧
  (∀ {K : Type} [Field K] [CharZero K] {e m d : ℕ} {W : Fin e → Type}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    [∀ σ, FiniteDimensional K (W σ)] [∀ σ, Nontrivial (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ)),
    (∀ σ : Fin e, (B σ).IsSymm) → (∀ σ : Fin e, (B σ).Nondegenerate) →
    (∀ σ : Fin e, Module.finrank K (W σ) = d) →
    ∀ {nVec : Fin m → ℕ}
      (sys : RealMultiplicationProductSystem.{0, 0, 0, 0} B nVec),
      (∀ {p : ℕ}, p ≤ 2 * (∑ f : Fin m, nVec f) →
        ((min p (2 * (∑ f : Fin m, nVec f) - p) : ℕ) : WithTop ℕ) <
          capacityConstrainedOnset nVec d →
        sys.Alg p = multiSOOnlyFixedSubmodule B (sys.ρSO p)) ∧
      ((∀ f : Fin m, 2 ≤ nVec f) →
        (∑ f : Fin m, maxStaircaseParts (nVec f)) < d →
        ∀ p ≤ 2 * (∑ f : Fin m, nVec f),
          sys.Alg p = multiSOOnlyFixedSubmodule B (sys.ρSO p))) ∧
  (capacityConstrainedOnset (fun _ : Fin 2 => 5) 5 = ⊤ ∧
    paper226MultisetCost 5 2 5 = ((9 : ℕ) : WithTop ℕ))

/-- Proof settling `RealMultiplicationFactorwiseHardLefschetzHodgeAdvance`. -/
theorem realMultiplicationFactorwiseHardLefschetzHodgeAdvance_holds :
    RealMultiplicationFactorwiseHardLefschetzHodgeAdvance := by
  obtain ⟨_, _, _, ⟨hRM5Top, hRM5Cost, _⟩, _⟩ :=
    concrete_factorwiseHardLefschetz_improvements_over_paper226_and_227
  refine ⟨?_, ?_, ⟨hRM5Top, hRM5Cost⟩⟩
  · intro K _ _ e N W _ _ _ _ B hSymm hNondegen BIdx _ blockOf hCardLt Ψ hSym hSO
    exact multiOrthogonal_blockSymmetric_soFixed_eq_oFixed_of_card_lt
      B hSymm hNondegen blockOf hCardLt hSym hSO
  · intro K _ _ e m d W _ _ _ _ B hSymm hNondegen hRank nVec sys
    exact realMultiplication_factorwise_hardLefschetz_product_hodge_eq_algebraic
      B hSymm hNondegen hRank sys

end TruthMines.HodgeConjecture
