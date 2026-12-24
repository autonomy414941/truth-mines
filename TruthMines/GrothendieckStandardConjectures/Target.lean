module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Algebraic Quadratic-Form Invariants for Fourfold Hodge-Index Defects

This module formalizes over any linearly ordered field `𝕜` (such as `ℚ` or `ℝ`) the exact
quadratic-form inertia identities underlying three fourfold reductions for Grothendieck's
Standard Conjecture `I²_num`:

1. `sigPos_prod` and `sigNeg_prod`: additivity of positive and negative Sylvester inertia indices
   under orthogonal direct sums of finite-dimensional quadratic spaces.
2. `fourfold_defect_eq_of_primitive_split`: polarization invariance of the codimension-`2`
   Hodge-index defect `δ = sigNeg P` across any orthogonal Lefschetz decomposition
   `Q_N2 ≃ Q_L.prod P` whose divisor-pushforward summand `Q_L` has `HR¹` signature `(1, ρ₁ - 1)`.
3. `blowup_surface_defect_eq` and `mukai_derived_defect_eq`: blow-up / Atiyah-flop neutrality
   under adding a negated surface Néron-Severi summand of signature `(ρ_S - 1, 1)` while shifting
   `ρ₁ ↦ ρ₁ + 1`, and invariance of `2 * ρ₁ + ρ₂` and `δ + 2 * ρ₁` under any total Mukai isometry
   between numerically `K`-trivial fourfold pairings.

Scheme-theoretic cycle rings, `ℓ`-adic / Saito polarization of `Ab²`, and `D^b(Coh)` equivalences
are intentionally not modeled here (pending Track 12.2 / Track 4 foundations).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace TruthMines.GrothendieckStandardConjectures

open Finset QuadraticMap QuadraticForm

section OrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Explicit linear equivalence `((ι₁ → 𝕜) × (ι₂ → 𝕜)) ≃ₗ[𝕜] (ι₁ ⊕ ι₂ → 𝕜)` via `Sum.elim`. -/
def prodPiEquivSumPi (ι₁ ι₂ : Type*) : ((ι₁ → 𝕜) × (ι₂ → 𝕜)) ≃ₗ[𝕜] (ι₁ ⊕ ι₂ → 𝕜) where
  toFun p := Sum.elim p.1 p.2
  map_add' p q := by ext x; cases x <;> simp
  map_smul' c p := by ext x; cases x <;> simp
  invFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  left_inv p := by ext <;> rfl
  right_inv f := by ext x; cases x <;> rfl

/-- Orthogonal product of two `weightedSumSquares` forms is isometric to `weightedSumSquares`
on the disjoint sum of index types. -/
noncomputable def isometryEquivProdWeightedSumSquares
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (w₁ : ι₁ → 𝕜) (w₂ : ι₂ → 𝕜) :
    ((weightedSumSquares 𝕜 w₁).prod (weightedSumSquares 𝕜 w₂)).IsometryEquiv
      (weightedSumSquares 𝕜 (Sum.elim w₁ w₂)) where
  toLinearEquiv := prodPiEquivSumPi (𝕜 := 𝕜) ι₁ ι₂
  map_app' p := by
    simp [prodPiEquivSumPi, weightedSumSquares_apply, Fintype.sum_sum_type]

private lemma ncard_sum_pred {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ : ι₁ → Prop) (P₂ : ι₂ → Prop) :
    {x : ι₁ ⊕ ι₂ | Sum.elim P₁ P₂ x}.ncard = {i : ι₁ | P₁ i}.ncard + {j : ι₂ | P₂ j}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  have hcard :
      (Finset.univ.filter fun x : ι₁ ⊕ ι₂ => Sum.elim P₁ P₂ x).card =
        ((Finset.univ.filter P₁).disjSum (Finset.univ.filter P₂)).card := by
    congr 1
    ext x
    cases x <;> simp
  simpa [Set.toFinset_ofPred, Finset.card_disjSum] using hcard

/-- Positive Sylvester inertia index is additive across orthogonal products. -/
theorem sigPos_prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕜 M₁] [FiniteDimensional 𝕜 M₁]
    [AddCommGroup M₂] [Module 𝕜 M₂] [FiniteDimensional 𝕜 M₂]
    (Q₁ : QuadraticForm 𝕜 M₁) (Q₂ : QuadraticForm 𝕜 M₂) :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w₁, ⟨e₁⟩⟩ := Q₁.equivalent_weightedSumSquares
  obtain ⟨w₂, ⟨e₂⟩⟩ := Q₂.equivalent_weightedSumSquares
  have eProd : Equivalent (Q₁.prod Q₂) (weightedSumSquares 𝕜 (Sum.elim w₁ w₂)) :=
    ⟨(e₁.prod e₂).trans (isometryEquivProdWeightedSumSquares w₁ w₂)⟩
  rw [sigPos_of_equiv_weightedSumSquares eProd,
    sigPos_of_equiv_weightedSumSquares ⟨e₁⟩,
    sigPos_of_equiv_weightedSumSquares ⟨e₂⟩]
  convert ncard_sum_pred (fun i => 0 < w₁ i) (fun j => 0 < w₂ j) with x
  cases x <;> rfl

/-- Negative Sylvester inertia index is additive across orthogonal products. -/
theorem sigNeg_prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕜 M₁] [FiniteDimensional 𝕜 M₁]
    [AddCommGroup M₂] [Module 𝕜 M₂] [FiniteDimensional 𝕜 M₂]
    (Q₁ : QuadraticForm 𝕜 M₁) (Q₂ : QuadraticForm 𝕜 M₂) :
    sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w₁, ⟨e₁⟩⟩ := Q₁.equivalent_weightedSumSquares
  obtain ⟨w₂, ⟨e₂⟩⟩ := Q₂.equivalent_weightedSumSquares
  have eProd : Equivalent (Q₁.prod Q₂) (weightedSumSquares 𝕜 (Sum.elim w₁ w₂)) :=
    ⟨(e₁.prod e₂).trans (isometryEquivProdWeightedSumSquares w₁ w₂)⟩
  rw [sigNeg_of_equiv_weightedSumSquares eProd,
    sigNeg_of_equiv_weightedSumSquares ⟨e₁⟩,
    sigNeg_of_equiv_weightedSumSquares ⟨e₂⟩]
  convert ncard_sum_pred (fun i => w₁ i < 0) (fun j => w₂ j < 0) with x
  cases x <;> rfl

/-- Polarization invariance of the codimension-`2` fourfold Hodge-index defect:
whenever `Q_N2` splits orthogonally as `Q_L.prod P` and `Q_L' .prod P'` where `Q_L` and `Q_L'`
both have `HR¹` negative index `ρ₁ - 1`, we have `sigNeg P = sigNeg P'`. -/
theorem fourfold_defect_eq_of_primitive_split
    {N₂ L₁ P₁ L₂ P₂ : Type*}
    [AddCommGroup N₂] [Module 𝕜 N₂] [FiniteDimensional 𝕜 N₂]
    [AddCommGroup L₁] [Module 𝕜 L₁] [FiniteDimensional 𝕜 L₁]
    [AddCommGroup P₁] [Module 𝕜 P₁] [FiniteDimensional 𝕜 P₁]
    [AddCommGroup L₂] [Module 𝕜 L₂] [FiniteDimensional 𝕜 L₂]
    [AddCommGroup P₂] [Module 𝕜 P₂] [FiniteDimensional 𝕜 P₂]
    {Q : QuadraticForm 𝕜 N₂}
    {QL₁ : QuadraticForm 𝕜 L₁} {QP₁ : QuadraticForm 𝕜 P₁}
    {QL₂ : QuadraticForm 𝕜 L₂} {QP₂ : QuadraticForm 𝕜 P₂}
    {ρ₁ : ℕ}
    (hsplit₁ : Equivalent Q (QL₁.prod QP₁))
    (hsplit₂ : Equivalent Q (QL₂.prod QP₂))
    (hL₁ : sigNeg QL₁ = ρ₁ - 1)
    (hL₂ : sigNeg QL₂ = ρ₁ - 1) :
    sigNeg QP₁ = sigNeg QP₂ := by
  have h₁ : sigNeg Q = (ρ₁ - 1) + sigNeg QP₁ := by
    rw [hsplit₁.sigNeg_eq, sigNeg_prod, hL₁]
  have h₂ : sigNeg Q = (ρ₁ - 1) + sigNeg QP₂ := by
    rw [hsplit₂.sigNeg_eq, sigNeg_prod, hL₂]
  omega

/-- Blow-up / Atiyah-flop neutrality of the fourfold Hodge-index defect `δ = sigNeg P`:
blowing up a smooth surface adds an orthogonal negated `N¹(S₀)` summand `Q_S` of negative index
`1` (from `HR¹(S₀)`) to `N²` while shifting `ρ₁ ↦ ρ₁ + 1` (with `ρ₁ ≥ 1`), leaving `δ` unchanged. -/
theorem blowup_surface_defect_eq
    {N₂ S L P L' P' : Type*}
    [AddCommGroup N₂] [Module 𝕜 N₂] [FiniteDimensional 𝕜 N₂]
    [AddCommGroup S] [Module 𝕜 S] [FiniteDimensional 𝕜 S]
    [AddCommGroup L] [Module 𝕜 L] [FiniteDimensional 𝕜 L]
    [AddCommGroup P] [Module 𝕜 P] [FiniteDimensional 𝕜 P]
    [AddCommGroup L'] [Module 𝕜 L'] [FiniteDimensional 𝕜 L']
    [AddCommGroup P'] [Module 𝕜 P'] [FiniteDimensional 𝕜 P']
    {QN₂ : QuadraticForm 𝕜 N₂} {QS : QuadraticForm 𝕜 S}
    {QL : QuadraticForm 𝕜 L} {QP : QuadraticForm 𝕜 P}
    {QL' : QuadraticForm 𝕜 L'} {QP' : QuadraticForm 𝕜 P'}
    {ρ₁ : ℕ} (hρ₁ : 1 ≤ ρ₁)
    (hsplit : Equivalent QN₂ (QL.prod QP))
    (hsplit' : Equivalent (QN₂.prod QS) (QL'.prod QP'))
    (hL : sigNeg QL = ρ₁ - 1)
    (hS : sigNeg QS = 1)
    (hL' : sigNeg QL' = ρ₁) :
    sigNeg QP' = sigNeg QP := by
  have hbase : sigNeg QN₂ = (ρ₁ - 1) + sigNeg QP := by
    rw [hsplit.sigNeg_eq, sigNeg_prod, hL]
  have hblow : sigNeg (QN₂.prod QS) = ρ₁ + sigNeg QP' := by
    rw [hsplit'.sigNeg_eq, sigNeg_prod, hL']
  rw [sigNeg_prod, hbase, hS] at hblow
  omega

/-- Algebraic core of **Theorem D (Mukai Derived Defect Transfer)**:
Suppose two fourfold total numerical Mukai pairings `(Q₀₄X.prod Q₂X).prod Q₁₃X` and
`(Q₀₄Y.prod Q₂Y).prod Q₁₃Y` are isometric, where:
- `Q₀₄` is the `(N⁰ ⊕ N⁴)` hyperbolic plane (`finrank = 2`, `sigNeg = 1`),
- `Q₁₃` is the odd-degree Mukai pairing on `N¹ ⊕ N³` (`finrank = 2 * ρ₁`, `sigNeg = ρ₁`),
- `Q₂` splits orthogonally as `QL.prod QP` with `HR¹` negative index `sigNeg QL = ρ₁ - 1` (`ρ₁ ≥ 1`).
Then both `2 * ρ₁ + ρ₂` and `sigNeg QP + 2 * ρ₁` are invariant. -/
theorem mukai_derived_defect_eq
    {M₀₄X N₂X M₁₃X LX PX M₀₄Y N₂Y M₁₃Y LY PY : Type*}
    [AddCommGroup M₀₄X] [Module 𝕜 M₀₄X] [FiniteDimensional 𝕜 M₀₄X]
    [AddCommGroup N₂X] [Module 𝕜 N₂X] [FiniteDimensional 𝕜 N₂X]
    [AddCommGroup M₁₃X] [Module 𝕜 M₁₃X] [FiniteDimensional 𝕜 M₁₃X]
    [AddCommGroup LX] [Module 𝕜 LX] [FiniteDimensional 𝕜 LX]
    [AddCommGroup PX] [Module 𝕜 PX] [FiniteDimensional 𝕜 PX]
    [AddCommGroup M₀₄Y] [Module 𝕜 M₀₄Y] [FiniteDimensional 𝕜 M₀₄Y]
    [AddCommGroup N₂Y] [Module 𝕜 N₂Y] [FiniteDimensional 𝕜 N₂Y]
    [AddCommGroup M₁₃Y] [Module 𝕜 M₁₃Y] [FiniteDimensional 𝕜 M₁₃Y]
    [AddCommGroup LY] [Module 𝕜 LY] [FiniteDimensional 𝕜 LY]
    [AddCommGroup PY] [Module 𝕜 PY] [FiniteDimensional 𝕜 PY]
    {Q₀₄X : QuadraticForm 𝕜 M₀₄X} {Q₂X : QuadraticForm 𝕜 N₂X} {Q₁₃X : QuadraticForm 𝕜 M₁₃X}
    {QLX : QuadraticForm 𝕜 LX} {QPX : QuadraticForm 𝕜 PX}
    {Q₀₄Y : QuadraticForm 𝕜 M₀₄Y} {Q₂Y : QuadraticForm 𝕜 N₂Y} {Q₁₃Y : QuadraticForm 𝕜 M₁₃Y}
    {QLY : QuadraticForm 𝕜 LY} {QPY : QuadraticForm 𝕜 PY}
    {ρ₁X ρ₂X ρ₁Y ρ₂Y : ℕ} (hρX : 1 ≤ ρ₁X) (hρY : 1 ≤ ρ₁Y)
    (hMukai : Equivalent ((Q₀₄X.prod Q₂X).prod Q₁₃X) ((Q₀₄Y.prod Q₂Y).prod Q₁₃Y))
    (hrk₀₄X : Module.finrank 𝕜 M₀₄X = 2) (hrk₀₄Y : Module.finrank 𝕜 M₀₄Y = 2)
    (hrk₂X : Module.finrank 𝕜 N₂X = ρ₂X) (hrk₂Y : Module.finrank 𝕜 N₂Y = ρ₂Y)
    (hrk₁₃X : Module.finrank 𝕜 M₁₃X = 2 * ρ₁X) (hrk₁₃Y : Module.finrank 𝕜 M₁₃Y = 2 * ρ₁Y)
    (hsig₀₄X : sigNeg Q₀₄X = 1) (hsig₀₄Y : sigNeg Q₀₄Y = 1)
    (hsig₁₃X : sigNeg Q₁₃X = ρ₁X) (hsig₁₃Y : sigNeg Q₁₃Y = ρ₁Y)
    (hsplitX : Equivalent Q₂X (QLX.prod QPX))
    (hsplitY : Equivalent Q₂Y (QLY.prod QPY))
    (hLX : sigNeg QLX = ρ₁X - 1) (hLY : sigNeg QLY = ρ₁Y - 1) :
    2 * ρ₁X + ρ₂X = 2 * ρ₁Y + ρ₂Y ∧ sigNeg QPX + 2 * ρ₁X = sigNeg QPY + 2 * ρ₁Y := by
  obtain ⟨e⟩ := hMukai
  have hfin :
      Module.finrank 𝕜 ((M₀₄X × N₂X) × M₁₃X) = Module.finrank 𝕜 ((M₀₄Y × N₂Y) × M₁₃Y) :=
    e.toLinearEquiv.finrank_eq
  simp only [Module.finrank_prod, hrk₀₄X, hrk₀₄Y, hrk₂X, hrk₂Y, hrk₁₃X, hrk₁₃Y] at hfin
  have hsig :
      sigNeg ((Q₀₄X.prod Q₂X).prod Q₁₃X) = sigNeg ((Q₀₄Y.prod Q₂Y).prod Q₁₃Y) :=
    QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩
  rw [sigNeg_prod, sigNeg_prod, sigNeg_prod, sigNeg_prod,
    hsig₀₄X, hsig₀₄Y, hsig₁₃X, hsig₁₃Y,
    hsplitX.sigNeg_eq, hsplitY.sigNeg_eq, sigNeg_prod, sigNeg_prod, hLX, hLY] at hsig
  omega

end OrderedField

end TruthMines.GrothendieckStandardConjectures
