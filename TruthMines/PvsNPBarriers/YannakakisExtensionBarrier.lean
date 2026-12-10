import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Yannakakis Nonnegative-Rank and Fooling-Set Barrier for Linear / MCF Polytope Characterizations

Formalizes the structural linear-programming and multicommodity-flow (MCF) obstruction ruling out
polynomial-size fixed-constraint MCF characterizations of polytopes that project onto high-fooling-set
or high-nonnegative-rank slack matrices (addressing June/October 2026 pedigree-polytope MCF claims,
`arXiv:2606.03194` and `arXiv:2610.15914`):

1. **Farkas-Lift Factorization (`slackMatrix_hasNonnegFactorization_of_farkasLift`)**:
   Every linear or multicommodity-flow feasibility characterization `{y | E y = 0 ∧ ∀ k : K, 0 ≤ C k y}`
   projecting onto a polytope `P` with nonnegative Farkas multipliers certifying the facet slacks of
   `P` induces a nonnegative factorization of `polytopeSlackMatrix` through `K`.

2. **Affine Slack-Projection Monotonicity (`hasNonnegFactorization_of_nonnegBimult`)**:
   If a target slack matrix `S₂` factors as `L * S₁ * R` for entrywise nonnegative matrices `L, R`
   (the algebraic signature of an affine polytope projection `P₁ ↠ P₂`), then every `K`-indexed
   nonnegative factorization of `S₁` induces a `K`-indexed nonnegative factorization of `S₂`.

3. **Fooling-Set Lower Bound (`foolingSet_card_le_of_hasNonnegFactorization`,
   `projected_foolingSet_le_mcf_constraints`)**:
   Any `r`-element fooling set in a nonnegative matrix `S` forces `r ≤ Fintype.card K` for every
   nonnegative factorization through `K`, and hence forces at least `r` inequality constraints in
   every Farkas-certified linear or MCF lift of any polytope projecting onto `S`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.PvsNPBarriers

/-- A matrix `S : Matrix F V ℝ` admits a nonnegative factorization through index type `K` if
`S = U * W` with entrywise nonnegative `U : Matrix F K ℝ` and `W : Matrix K V ℝ`. -/
def HasNonnegFactorization {F V : Type*} (K : Type*) [Fintype K]
    (S : Matrix F V ℝ) : Prop :=
  ∃ (U : Matrix F K ℝ) (W : Matrix K V ℝ),
    (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ W k j) ∧ S = U * W

/-- Slack matrix of facet inequalities `⟨a i, x⟩ ≤ b i` evaluated at vertices `v j`. -/
def polytopeSlackMatrix {F V d : Type*} [Fintype d]
    (a : F → d → ℝ) (b : F → ℝ) (v : V → d → ℝ) : Matrix F V ℝ :=
  Matrix.of fun i j => b i - ∑ coord : d, a i coord * v j coord

/-- **Yannakakis Farkas-Lift Factorization Theorem**:
every Farkas-certified linear or multicommodity-flow projection with `K`-indexed inequality
constraints induces an explicit nonnegative factorization of `polytopeSlackMatrix` through `K`. -/
theorem slackMatrix_hasNonnegFactorization_of_farkasLift
    {F V d Y K : Type*} [Fintype d] [Fintype K] {EqType : Type*} [Zero EqType]
    (a : F → d → ℝ) (b : F → ℝ) (v : V → d → ℝ)
    (proj : Y → d → ℝ) (E : Y → EqType) (C : K → Y → ℝ)
    (yLift : V → Y)
    (hProj : ∀ j : V, proj (yLift j) = v j)
    (hEq : ∀ j : V, E (yLift j) = 0)
    (hFeas : ∀ (j : V) (k : K), 0 ≤ C k (yLift j))
    (lam : F → K → ℝ)
    (hLamNonneg : ∀ (i : F) (k : K), 0 ≤ lam i k)
    (hFarkas : ∀ (i : F) (y : Y), E y = 0 →
      b i - (∑ coord : d, a i coord * proj y coord) = ∑ k : K, lam i k * C k y) :
    HasNonnegFactorization K (polytopeSlackMatrix a b v) := by
  refine ⟨Matrix.of lam, Matrix.of (fun k j => C k (yLift j)), hLamNonneg, ?_, ?_⟩
  · intro k j
    exact hFeas j k
  · ext i j
    simp only [polytopeSlackMatrix, Matrix.of_apply, Matrix.mul_apply]
    rw [← hProj j]
    exact hFarkas i (yLift j) (hEq j)

/-- **Affine Projection / Slack-Pullback Monotonicity**:
if `S₂ = L * S₁ * R` for entrywise nonnegative matrices `L` and `R`, then any nonnegative
factorization of `S₁` through `K` induces a nonnegative factorization of `S₂` through `K`. -/
theorem hasNonnegFactorization_of_nonnegBimult
    {F₁ V₁ F₂ V₂ K : Type*} [Fintype F₁] [Fintype V₁] [Fintype K]
    {S₁ : Matrix F₁ V₁ ℝ} {S₂ : Matrix F₂ V₂ ℝ}
    (L : Matrix F₂ F₁ ℝ) (R : Matrix V₁ V₂ ℝ)
    (hL : ∀ i₂ i₁, 0 ≤ L i₂ i₁)
    (hR : ∀ j₁ j₂, 0 ≤ R j₁ j₂)
    (hRel : S₂ = L * S₁ * R)
    (hFac : HasNonnegFactorization K S₁) :
    HasNonnegFactorization K S₂ := by
  rcases hFac with ⟨U, W, hU, hW, rfl⟩
  refine ⟨L * U, W * R, ?_, ?_, ?_⟩
  · intro i₂ k
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun i₁ _ => mul_nonneg (hL i₂ i₁) (hU i₁ k)
  · intro k j₂
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j₁ _ => mul_nonneg (hW k j₁) (hR j₁ j₂)
  · rw [hRel]
    simp only [Matrix.mul_assoc]

/-- An `r`-element fooling set in a matrix `S : Matrix F V ℝ`: every diagonal entry
`S (f α) (v α)` is strictly positive, while for every `α ≠ β` at least one of the off-diagonal
entries `S (f α) (v β)` or `S (f β) (v α)` is nonpositive. -/
def IsFoolingSet {F V : Type*} (S : Matrix F V ℝ) {r : ℕ}
    (f : Fin r → F) (v : Fin r → V) : Prop :=
  (∀ α : Fin r, 0 < S (f α) (v α)) ∧
    ∀ α β : Fin r, α ≠ β → S (f α) (v β) ≤ 0 ∨ S (f β) (v α) ≤ 0

/-- **Fooling-Set Lower Bound on Nonnegative Factorizations**:
if `S` admits an `r`-element fooling set and a nonnegative factorization through `K`, then
`r ≤ Fintype.card K`. -/
theorem foolingSet_card_le_of_hasNonnegFactorization
    {F V K : Type*} [Fintype K] {S : Matrix F V ℝ} {r : ℕ}
    {f : Fin r → F} {v : Fin r → V}
    (hFool : IsFoolingSet S f v)
    (hFac : HasNonnegFactorization K S) :
    r ≤ Fintype.card K := by
  rcases hFac with ⟨U, W, hU, hW, hEq⟩
  have hExists : ∀ α : Fin r, ∃ k : K, 0 < U (f α) k ∧ 0 < W k (v α) := by
    intro α
    have hDiagPos : 0 < (U * W) (f α) (v α) := by
      rw [← hEq]
      exact hFool.1 α
    simp only [Matrix.mul_apply] at hDiagPos
    have hTermPos : ∃ k ∈ (Finset.univ : Finset K), 0 < U (f α) k * W k (v α) := by
      by_contra hAllLe
      push Not at hAllLe
      have hSumNonpos : ∑ k : K, U (f α) k * W k (v α) ≤ 0 :=
        Finset.sum_nonpos hAllLe
      linarith
    rcases hTermPos with ⟨k, _, hProdPos⟩
    have hUkPos : 0 < U (f α) k := by
      rcases lt_or_eq_of_le (hU (f α) k) with hLt | hZero
      · exact hLt
      · rw [← hZero, zero_mul] at hProdPos
        exact False.elim (lt_irrefl 0 hProdPos)
    have hWkPos : 0 < W k (v α) := by
      rcases lt_or_eq_of_le (hW k (v α)) with hLt | hZero
      · exact hLt
      · rw [← hZero, mul_zero] at hProdPos
        exact False.elim (lt_irrefl 0 hProdPos)
    exact ⟨k, hUkPos, hWkPos⟩
  classical
  let witnessK : Fin r → K := fun α => Classical.choose (hExists α)
  have hWitness : ∀ α : Fin r,
      0 < U (f α) (witnessK α) ∧ 0 < W (witnessK α) (v α) :=
    fun α => Classical.choose_spec (hExists α)
  have hInj : Function.Injective witnessK := by
    intro α β hSameK
    by_contra hNe
    have hPosAB : 0 < S (f α) (v β) := by
      rw [hEq, Matrix.mul_apply]
      have hTerm : 0 < U (f α) (witnessK α) * W (witnessK α) (v β) := by
        refine mul_pos (hWitness α).1 ?_
        rw [hSameK]
        exact (hWitness β).2
      have hLeSum : U (f α) (witnessK α) * W (witnessK α) (v β) ≤
          ∑ k : K, U (f α) k * W k (v β) :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hU (f α) k) (hW k (v β)))
          (Finset.mem_univ (witnessK α))
      exact lt_of_lt_of_le hTerm hLeSum
    have hPosBA : 0 < S (f β) (v α) := by
      rw [hEq, Matrix.mul_apply]
      have hTerm : 0 < U (f β) (witnessK β) * W (witnessK β) (v α) := by
        refine mul_pos (hWitness β).1 ?_
        rw [← hSameK]
        exact (hWitness α).2
      have hLeSum : U (f β) (witnessK β) * W (witnessK β) (v α) ≤
          ∑ k : K, U (f β) k * W k (v α) :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hU (f β) k) (hW k (v α)))
          (Finset.mem_univ (witnessK β))
      exact lt_of_lt_of_le hTerm hLeSum
    rcases hFool.2 α β hNe with hLeAB | hLeBA
    · exact not_lt_of_ge hLeAB hPosAB
    · exact not_lt_of_ge hLeBA hPosBA
  simpa using Fintype.card_le_of_injective witnessK hInj

/-- **End-to-End Projected MCF Constraint Lower Bound**:
if an extended linear or multicommodity-flow system with `K`-indexed inequalities projects with
nonnegative Farkas multipliers onto a polytope `(a, b, v)` whose slack matrix projects via
nonnegative `L, R` onto a matrix `S₂` containing an `r`-element fooling set, then
`r ≤ Fintype.card K`. -/
theorem projected_foolingSet_le_mcf_constraints
    {F₁ V₁ F₂ V₂ d Y K : Type*} [Fintype F₁] [Fintype V₁] [Fintype d] [Fintype K]
    {EqType : Type*} [Zero EqType]
    (a : F₁ → d → ℝ) (b : F₁ → ℝ) (v : V₁ → d → ℝ)
    (proj : Y → d → ℝ) (E : Y → EqType) (C : K → Y → ℝ)
    (yLift : V₁ → Y)
    (hProj : ∀ j : V₁, proj (yLift j) = v j)
    (hEq : ∀ j : V₁, E (yLift j) = 0)
    (hFeas : ∀ (j : V₁) (k : K), 0 ≤ C k (yLift j))
    (lam : F₁ → K → ℝ)
    (hLamNonneg : ∀ (i : F₁) (k : K), 0 ≤ lam i k)
    (hFarkas : ∀ (i : F₁) (y : Y), E y = 0 →
      b i - (∑ coord : d, a i coord * proj y coord) = ∑ k : K, lam i k * C k y)
    {S₂ : Matrix F₂ V₂ ℝ}
    (L : Matrix F₂ F₁ ℝ) (R : Matrix V₁ V₂ ℝ)
    (hL : ∀ i₂ i₁, 0 ≤ L i₂ i₁) (hR : ∀ j₁ j₂, 0 ≤ R j₁ j₂)
    (hRel : S₂ = L * polytopeSlackMatrix a b v * R)
    {r : ℕ} {f : Fin r → F₂} {w : Fin r → V₂}
    (hFool : IsFoolingSet S₂ f w) :
    r ≤ Fintype.card K :=
  foolingSet_card_le_of_hasNonnegFactorization hFool
    (hasNonnegFactorization_of_nonnegBimult L R hL hR hRel
      (slackMatrix_hasNonnegFactorization_of_farkasLift a b v proj E C yLift hProj hEq hFeas
        lam hLamNonneg hFarkas))

end TruthMines.PvsNPBarriers
