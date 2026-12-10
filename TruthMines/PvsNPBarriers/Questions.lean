import TruthMines.Frontier
import TruthMines.PvsNPBarriers.AlgebraicToBooleanBarrier
import TruthMines.PvsNPBarriers.YannakakisExtensionBarrier

/-!
# Named Questions and Frontier for Algebraic-to-Boolean and Polytope-Extension P vs NP Barriers

Registers settled machine-checked barrier theorems explaining why:
1. formal-polynomial algebraic circuit separations over `𝔽₂` (`VNP ⊄ overline(VP)`, Nov 2026,
   `hexagon:2611.00954v1`) do not directly transfer across multilinearization modulo `(X_i^2 - X_i)`
   to Boolean circuit lower bounds (`NP ⊄ P/poly`), and
2. fixed-network linear or multicommodity-flow feasibility characterizations of polytopes projecting
   onto high-fooling-set slack matrices (`arXiv:2606.03194`, `arXiv:2610.15914`) require at least
   as many inequality constraints as the target fooling-set size,

together with open complexity reduction questions on the P versus NP frontier.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.PvsNPBarriers

/-! ## Settled barrier theorems -/

/-- **Algebraic-to-Boolean Quotient-Ring and Bipartite Evaluation-Rank Barrier**:
over `ZMod 2` and `MvPolynomial σ (ZMod 2)`, `permanent = det` identically; every Boolean function
is interpolated by a canonical multilinear polynomial while admitting formal representatives in the
same `(X_i^2 - X_i)`-coset of arbitrarily large total degree; and the `m`-factor equality product
`∏ i : Fin m, (1 + x_i + y_i)` realizes the invertible `2^m × 2^m` identity evaluation matrix
(`det = 1`). -/
@[open_question, search_keys "P vs NP" "VP vs VNP" "Boolean ideal" "multilinearization barrier" "permanent determinant" "bipartite rank"]
def AlgebraicToBooleanQuotientBarrier : Prop :=
  (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)), M.permanent = M.det) ∧
  (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (ZMod 2))),
    M.permanent = M.det) ∧
  (∀ (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
    evalBool (multilinearInterpolant f) = f) ∧
  (∀ (n : ℕ) (P : MvPolynomial (Fin (n + 1)) (ZMod 2)) (d : ℕ),
    ∃ Q : MvPolynomial (Fin (n + 1)) (ZMod 2),
      evalBool Q = evalBool P ∧ d < Q.totalDegree) ∧
  (∀ m : ℕ, (bipartiteEqualityMatrix m).det = 1)

/-- Unconditional formal proof of `AlgebraicToBooleanQuotientBarrier`. -/
theorem algebraicToBooleanQuotientBarrier_proved : AlgebraicToBooleanQuotientBarrier :=
  ⟨fun _ M => permanent_eq_det_zmod_two M,
   fun _ M => permanent_eq_det_mvPolynomial_zmod_two M,
   fun _ f => evalBool_multilinearInterpolant f,
   fun _ P d => exists_same_evalBool_totalDegree_gt P d,
   bipartiteEqualityMatrix_det_eq_one⟩

/-- **Yannakakis Farkas-Lift and Projected Fooling-Set Barrier for Linear / MCF Polytope Lifts**:
every Farkas-certified linear or multicommodity-flow projection with `K` inequality constraints
onto a polytope whose slack matrix projects via entrywise nonnegative `L, R` onto a matrix `S₂`
containing an `r`-element fooling set satisfies `r ≤ K`. -/
@[open_question, search_keys "P vs NP" "Yannakakis" "extension complexity" "nonnegative rank" "fooling set" "pedigree polytope" "multicommodity flow"]
def ProjectedFoolingSetMCFConstraintBarrier : Prop :=
  ∀ (F₁ V₁ F₂ V₂ d K r : ℕ)
    (a : Fin F₁ → Fin d → ℝ) (b : Fin F₁ → ℝ) (v : Fin V₁ → Fin d → ℝ)
    (Y : Type) (proj : Y → Fin d → ℝ) (E : Y → ℝ) (C : Fin K → Y → ℝ)
    (yLift : Fin V₁ → Y),
    (∀ j, proj (yLift j) = v j) →
    (∀ j, E (yLift j) = 0) →
    (∀ j k, 0 ≤ C k (yLift j)) →
    ∀ (lam : Fin F₁ → Fin K → ℝ),
      (∀ i k, 0 ≤ lam i k) →
      (∀ i y, E y = 0 →
        b i - (∑ coord : Fin d, a i coord * proj y coord) = ∑ k : Fin K, lam i k * C k y) →
      ∀ (S₂ : Matrix (Fin F₂) (Fin V₂) ℝ)
        (L : Matrix (Fin F₂) (Fin F₁) ℝ) (R : Matrix (Fin V₁) (Fin V₂) ℝ),
        (∀ i₂ i₁, 0 ≤ L i₂ i₁) →
        (∀ j₁ j₂, 0 ≤ R j₁ j₂) →
        S₂ = L * polytopeSlackMatrix a b v * R →
        ∀ (f : Fin r → Fin F₂) (w : Fin r → Fin V₂),
          IsFoolingSet S₂ f w →
          r ≤ K

/-- Unconditional formal proof of `ProjectedFoolingSetMCFConstraintBarrier`. -/
theorem projectedFoolingSetMCFConstraintBarrier_proved :
    ProjectedFoolingSetMCFConstraintBarrier := by
  intro F₁ V₁ F₂ V₂ d K r a b v Y proj E C yLift hProj hEq hFeas lam hLam hFarkas
    S₂ L R hL hR hRel f w hFool
  have hCard :=
    projected_foolingSet_le_mcf_constraints a b v proj E C yLift hProj hEq hFeas
      lam hLam hFarkas L R hL hR hRel hFool
  simpa using hCard

end TruthMines.PvsNPBarriers
