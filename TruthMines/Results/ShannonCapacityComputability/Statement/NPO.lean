module

public import TruthMines.Core.Combinatorics.StrongProductCapacity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Real.Sqrt

/-!
# NPO Operator Statements for Shannon Capacity Computability

Defines Meiburg's noncommutative polynomial optimization (NPO) operator tuples, unmixed and literal
mixed validity constraints, objective operator and real right-eigenvalue / Appendix-C Hermitianized
maximum-eigenvalue predicates, finite-dimensional and spatial tensor-product Kronecker operators,
the corresponding finite-tensor, spatial-tensor, and commuting-operator score sets and values,
reversible partial DFAs and Meiburg's `C_5` operator witness `meiburgC5NPO`, and `graphJoin`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ## Operator tuple and Meiburg's NPO constraints -/

/-- Operator assignment `(U_{g,0}, U_{0,h}, U_{g,h}, S, D, F)` on a complex Hilbert space `H`
indexed by vertices `V` of a graph `G`, as in Meiburg (`arXiv:2403.10985v1`, §6.2 & Appendix B). -/
structure MeiburgNPOOperatorData (V : Type*) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Left transition operators `U_{g,0}`. -/
  U_L : V → (H →L[ℂ] H)
  /-- Right transition operators `U_{0,h}`. -/
  U_R : V → (H →L[ℂ] H)
  /-- Joint transition operators `U_{g,h} = U_{g,0} U_{0,h}`. -/
  U : V → V → (H →L[ℂ] H)
  /-- Swap involution `S`. -/
  S : H →L[ℂ] H
  /-- Diagonal-subspace orthogonal projection `D`. -/
  D : H →L[ℂ] H
  /-- Final-subspace orthogonal projection `F`. -/
  F : H →L[ℂ] H

/-- Core algebraic and Loewner-positivity constraints with unmixed partial-isometry / contraction
bounds matching Meiburg's §6.4.1 subpermutation embedding and Appendix B (`arXiv:2403.10985v1`,
§6.2 Eqs. (11), (14)–(17), §6.4.1, and Appendix B). -/
structure IsMeiburgCoreValid {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop where
  comm : ∀ g h : V, op.U_R h * op.U_L g = op.U_L g * op.U_R h
  prod_eq : ∀ g h : V, op.U g h = op.U_L g * op.U_R h
  ul_dom_le : ∀ g : V, 0 ≤ star (op.U_L g) * op.U_L g ∧ star (op.U_L g) * op.U_L g ≤ 1
  ul_cod_le : ∀ g : V, 0 ≤ op.U_L g * star (op.U_L g) ∧ op.U_L g * star (op.U_L g) ≤ 1
  ul_partialIso : ∀ g : V, op.U_L g * star (op.U_L g) * op.U_L g = op.U_L g
  ur_dom_le : ∀ g : V, 0 ≤ star (op.U_R g) * op.U_R g ∧ star (op.U_R g) * op.U_R g ≤ 1
  ur_cod_le : ∀ g : V, 0 ≤ op.U_R g * star (op.U_R g) ∧ op.U_R g * star (op.U_R g) ≤ 1
  ur_partialIso : ∀ g : V, op.U_R g * star (op.U_R g) * op.U_R g = op.U_R g
  swap_selfAdjoint : star op.S = op.S
  swap_sq : op.S * op.S = 1
  swap_intertwine : ∀ g : V, op.S * op.U_L g = op.U_R g * op.S
  diag_selfAdjoint : star op.D = op.D
  diag_idem : op.D * op.D = op.D
  final_selfAdjoint : star op.F = op.F
  final_idem : op.F * op.F = op.F
  swap_comm_diag : op.S * op.D = op.D * op.S
  swap_comm_final : op.S * op.F = op.F * op.S
  diag_comm_final : op.D * op.F = op.F * op.D
  diag_le_final : op.D ≤ op.F
  diag_closed : ∀ g : V,
    op.D * op.U g g * op.D * star (op.U g g) * op.D = op.U g g * op.D * star (op.U g g)
  confusable_orth : ∀ g h : V, G.Adj g h →
    op.F * op.U g h * op.D * star (op.U g h) * op.F = 0

/-- Core constraints using the literal Section 6.2 mixed positivity formula
`0 ≤ U_{g,0} U_{0,g}† ≤ 1` (`arXiv:2403.10985v1`, §6.2 line 346 and Eqs. (11), (14)–(17)). -/
structure IsLiteralMixedCoreValid {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop where
  comm : ∀ g h : V, op.U_R h * op.U_L g = op.U_L g * op.U_R h
  prod_eq : ∀ g h : V, op.U g h = op.U_L g * op.U_R h
  mixed_le : ∀ g : V,
    0 ≤ op.U_L g * star (op.U_R g) ∧ op.U_L g * star (op.U_R g) ≤ 1
  swap_selfAdjoint : star op.S = op.S
  swap_sq : op.S * op.S = 1
  swap_intertwine : ∀ g : V, op.S * op.U_L g = op.U_R g * op.S
  diag_selfAdjoint : star op.D = op.D
  diag_idem : op.D * op.D = op.D
  final_selfAdjoint : star op.F = op.F
  final_idem : op.F * op.F = op.F
  swap_comm_diag : op.S * op.D = op.D * op.S
  swap_comm_final : op.S * op.F = op.F * op.S
  diag_comm_final : op.D * op.F = op.F * op.D
  diag_le_final : op.D ≤ op.F
  diag_closed : ∀ g : V,
    op.D * op.U g g * op.D * star (op.U g g) * op.D = op.U g g * op.D * star (op.U g g)
  confusable_orth : ∀ g h : V, G.Adj g h →
    op.F * op.U g h * op.D * star (op.U g h) * op.F = 0

/-- Literal forward closure of `F` under `U_{g,g}` and confusable `U_{g,h}`
(Meiburg `arXiv:2403.10985v1`, §6.2 Eqs. (12)–(13)). -/
def IsForwardFinalClosed {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop :=
  (∀ g : V,
    op.F * op.U g g * op.F * star (op.U g g) * op.F = op.U g g * op.F * star (op.U g g)) ∧
  (∀ g h : V, G.Adj g h →
    op.F * op.U g h * op.F * star (op.U g h) * op.F = op.U g h * op.F * star (op.U g h))

/-- Algorithm-1 backwards-reachability closure of `F` under `U_{g,g}†` and confusable `U_{g,h}†`
(matching `alg:check` in Meiburg `arXiv:2403.10985v1`, §4.3). -/
def IsBackwardFinalClosed {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop :=
  (∀ g : V,
    op.F * star (op.U g g) * op.F * op.U g g * op.F = star (op.U g g) * op.F * op.U g g) ∧
  (∀ g h : V, G.Adj g h →
    op.F * star (op.U g h) * op.F * op.U g h * op.F = star (op.U g h) * op.F * op.U g h)

/-- Full Meiburg NPO feasibility with §6.2 forward closure of `F` and unmixed partial isometries. -/
def IsMeiburgForwardNPO {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop :=
  IsMeiburgCoreValid G op ∧ IsForwardFinalClosed G op

/-- Full Meiburg NPO feasibility with Algorithm-1 backwards closure of `F` and unmixed partial
isometries. -/
def IsMeiburgBackwardNPO {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop :=
  IsMeiburgCoreValid G op ∧ IsBackwardFinalClosed G op

/-- Literal §6.2 mixed-condition (`0 ≤ U_{g,0} U_{0,g}† ≤ 1`) NPO feasibility with forward closure. -/
def IsMeiburgLiteralForwardNPO {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop :=
  IsLiteralMixedCoreValid G op ∧ IsForwardFinalClosed G op

/-- Literal §6.2 mixed-condition (`0 ≤ U_{g,0} U_{0,g}† ≤ 1`) NPO feasibility with backwards closure. -/
def IsMeiburgLiteralBackwardNPO {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop :=
  IsLiteralMixedCoreValid G op ∧ IsBackwardFinalClosed G op

/-! ## Objective operator and Appendix-C Hermitianization (`M P = P²`) -/

/-- Meiburg's objective operator `M = D (∑_g U_{g,g}) D` (`arXiv:2403.10985v1`, §6.3 Eq. (18)). -/
def objectiveOp {V : Type*} [Fintype V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : H →L[ℂ] H :=
  op.D * (∑ g : V, op.U g g) * op.D

/-- Nonnegative real right-eigenvalue achievement for a non-Hermitian operator `M`:
either `lam = 0` (trivially achieved at `P = 0`) or `0 < lam` with `M ψ = lam • ψ` for some
`ψ ≠ 0` (`arXiv:2403.10985v1`, §6.3 & Appendix C). -/
def HasRightEigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (lam : ℝ) : Prop :=
  lam = 0 ∨ (0 < lam ∧ ∃ ψ : H, ψ ≠ 0 ∧ M ψ = (lam : ℂ) • ψ)

/-- Meiburg's Appendix-C Hermitian polynomial reformulation (`arXiv:2403.10985v1`, Appendix C):
there exists a self-adjoint operator `P` (`star P = P`) satisfying `M * P = P * P` and having
real eigenvalue `lam ≥ 0` (with `P = 0` witnessing `lam = 0`). -/
def HasHermitianSqEigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∃ P : H →L[ℂ] H, star P = P ∧ M * P = P * P ∧
    (lam = 0 ∨ ∃ ψ : H, ψ ≠ 0 ∧ P ψ = (lam : ℂ) • ψ)

/-- `lam ≥ 0` is the **attained maximum real right eigenvalue** of `M`
(`arXiv:2403.10985v1`, §6.3 & Appendix C): `M` achieves `HasRightEigenvalue M lam`, and every real
`mu` satisfying `HasRightEigenvalue M mu` obeys `mu ≤ lam`. -/
def HasMaxRightEigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (lam : ℝ) : Prop :=
  HasRightEigenvalue M lam ∧ ∀ mu : ℝ, HasRightEigenvalue M mu → mu ≤ lam

/-- Meiburg's Appendix-C Hermitianized maximum-eigenvalue attainment (`arXiv:2403.10985v1`,
Appendix C): `lam ≥ 0` is the attained maximum real eigenvalue of a self-adjoint `P`
(`star P = P`) satisfying `M * P = P * P`, and no self-adjoint `P'` satisfying `M * P' = P' * P'`
has a real eigenvalue `mu > lam`. -/
def HasMaxHermitianSqEigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (lam : ℝ) : Prop :=
  0 ≤ lam ∧
    (∃ P : H →L[ℂ] H, star P = P ∧ M * P = P * P ∧ HasMaxRightEigenvalue P lam) ∧
    ∀ (P' : H →L[ℂ] H), star P' = P' → M * P' = P' * P' →
      ∀ mu : ℝ, HasRightEigenvalue P' mu → mu ≤ lam

/-! ## Commuting-operator values -/

/-- Set of attained maximum real objective eigenvalues across all complex Hilbert spaces `H : Type`
under Meiburg's §6.2 forward-closed NPO constraints (`IsMeiburgForwardNPO`). -/
def forwardCommutingScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (H : Type) (instN : NormedAddCommGroup H)
      (instI : @InnerProductSpace ℂ H _ instN.toSeminormedAddCommGroup)
      (instC : @CompleteSpace H instN.toUniformSpace)
      (op : @MeiburgNPOOperatorData V H instN instI instC),
      @IsMeiburgForwardNPO V G H instN instI instC op ∧
      @HasMaxHermitianSqEigenvalue H instN instI instC
        (@objectiveOp V _ H instN instI instC op) lam }

/-- Set of attained maximum real objective eigenvalues across all complex Hilbert spaces `H : Type`
under the §4.3 Algorithm-1 backwards-closed NPO constraints (`IsMeiburgBackwardNPO`). -/
def backwardCommutingScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (H : Type) (instN : NormedAddCommGroup H)
      (instI : @InnerProductSpace ℂ H _ instN.toSeminormedAddCommGroup)
      (instC : @CompleteSpace H instN.toUniformSpace)
      (op : @MeiburgNPOOperatorData V H instN instI instC),
      @IsMeiburgBackwardNPO V G H instN instI instC op ∧
      @HasMaxHermitianSqEigenvalue H instN instI instC
        (@objectiveOp V _ H instN instI instC op) lam }

/-- Commuting-operator value of Meiburg's §6.2 forward-closed NPO. -/
def meiburgForwardCommutingValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (forwardCommutingScoreSet G)

/-- Commuting-operator value of the Algorithm-1 backwards-closed NPO. -/
def meiburgBackwardCommutingValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (backwardCommutingScoreSet G)

/-! ## Finite-dimensional bipartite Kronecker operators and tensor-product values -/

/-- Left slice `a ↦ ψ (a, b)` of a bipartite vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}`. -/
def sliceLeft {dA dB : ℕ} (b : Fin dB)
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) : EuclideanSpace ℂ (Fin dA) :=
  WithLp.toLp 2 (fun a => ψ.ofLp (a, b))

/-- Right slice `b ↦ ψ (a, b)` of a bipartite vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}`. -/
def sliceRight {dA dB : ℕ} (a : Fin dA)
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) : EuclideanSpace ℂ (Fin dB) :=
  WithLp.toLp 2 (fun b => ψ.ofLp (a, b))

/-- Left tensor factor `T ⊗ I_{dB}` on `EuclideanSpace ℂ (Fin dA × Fin dB)`. -/
def kronLeft {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (fun p => (T (sliceLeft p.2 ψ)).ofLp p.1)
      map_add' := fun ψ₁ ψ₂ => by
        ext p
        have hslice : sliceLeft p.2 (ψ₁ + ψ₂) = sliceLeft p.2 ψ₁ + sliceLeft p.2 ψ₂ := by
          ext a; rfl
        change (T (sliceLeft p.2 (ψ₁ + ψ₂))).ofLp p.1 =
          (T (sliceLeft p.2 ψ₁)).ofLp p.1 + (T (sliceLeft p.2 ψ₂)).ofLp p.1
        rw [hslice, map_add]
        rfl
      map_smul' := fun c ψ => by
        ext p
        have hslice : sliceLeft p.2 (c • ψ) = c • sliceLeft p.2 ψ := by
          ext a; rfl
        change (T (sliceLeft p.2 (c • ψ))).ofLp p.1 = c * (T (sliceLeft p.2 ψ)).ofLp p.1
        rw [hslice, map_smul]
        rfl }

/-- Right tensor factor `I_{dA} ⊗ R` on `EuclideanSpace ℂ (Fin dA × Fin dB)`. -/
def kronRight {dA dB : ℕ}
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (fun p => (R (sliceRight p.1 ψ)).ofLp p.2)
      map_add' := fun ψ₁ ψ₂ => by
        ext p
        have hslice : sliceRight p.1 (ψ₁ + ψ₂) = sliceRight p.1 ψ₁ + sliceRight p.1 ψ₂ := by
          ext b; rfl
        change (R (sliceRight p.1 (ψ₁ + ψ₂))).ofLp p.2 =
          (R (sliceRight p.1 ψ₁)).ofLp p.2 + (R (sliceRight p.1 ψ₂)).ofLp p.2
        rw [hslice, map_add]
        rfl
      map_smul' := fun c ψ => by
        ext p
        have hslice : sliceRight p.1 (c • ψ) = c • sliceRight p.1 ψ := by
          ext b; rfl
        change (R (sliceRight p.1 (c • ψ))).ofLp p.2 = c * (R (sliceRight p.1 ψ)).ofLp p.2
        rw [hslice, map_smul]
        rfl }

/-- Swap operator `S (ψ)(a, b) = ψ(b, a)` on `EuclideanSpace ℂ (Fin d × Fin d)`. -/
def swapBipartite (d : ℕ) :
    EuclideanSpace ℂ (Fin d × Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (fun p => ψ.ofLp (p.2, p.1))
      map_add' := fun _ _ => by ext p; rfl
      map_smul' := fun _ _ => by ext p; rfl }

/-- Set of attained maximum real objective eigenvalues across all finite-dimensional bipartite
tensor-product Hilbert spaces `ℂ^{dA} ⊗ ℂ^{dB}` under `IsMeiburgForwardNPO`. -/
def forwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (dA dB : ℕ)
      (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
      (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
      (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))),
      IsMeiburgForwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeft (A g)) ∧
      (∀ h : V, op.U_R h = kronRight (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Set of attained maximum real objective eigenvalues across all finite-dimensional bipartite
tensor-product Hilbert spaces `ℂ^{dA} ⊗ ℂ^{dB}` under `IsMeiburgBackwardNPO`. -/
def backwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (dA dB : ℕ)
      (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
      (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
      (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))),
      IsMeiburgBackwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeft (A g)) ∧
      (∀ h : V, op.U_R h = kronRight (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Finite-dimensional tensor-product value of Meiburg's §6.2 forward-closed NPO. -/
def meiburgForwardFiniteTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (forwardFiniteTensorScoreSet G)

/-- Finite-dimensional tensor-product value of Meiburg's Algorithm-1 backwards-closed NPO. -/
def meiburgBackwardFiniteTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (backwardFiniteTensorScoreSet G)

/-! ## Spatial tensor-product operators on `ℓ²(α × β)` and spatial tensor value -/

/-- Shorthand for the complex sequence Hilbert space `ℓ²(α, ℂ) = lp (fun _ : α => ℂ) 2`. -/
abbrev L2Seq (α : Type*) : Type _ :=
  lp (fun _ : α => ℂ) 2

lemma two_toReal_gt_zero : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

lemma memℓp_sliceLeftL2 {α β : Type*} (b : β) (f : L2Seq (α × β)) :
    Memℓp (fun a : α => f (a, b)) 2 := by
  refine memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
  let emb : α ↪ α × β := ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩
  have hmap : ∑ p ∈ s.map emb, ‖f p‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ a ∈ s, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    Finset.sum_map s emb (fun p => ‖f p‖ ^ (2 : ℝ≥0∞).toReal)
  rw [← hmap]
  exact lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (s.map emb)

lemma memℓp_sliceRightL2 {α β : Type*} (a : α) (f : L2Seq (α × β)) :
    Memℓp (fun b : β => f (a, b)) 2 := by
  refine memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
  let emb : β ↪ α × β := ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩
  have hmap : ∑ p ∈ s.map emb, ‖f p‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ b ∈ s, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    Finset.sum_map s emb (fun p => ‖f p‖ ^ (2 : ℝ≥0∞).toReal)
  rw [← hmap]
  exact lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (s.map emb)

/-- Column slice `a ↦ f (a, b)` in `ℓ²(α)` of a bipartite vector `f ∈ ℓ²(α × β)`. -/
def sliceLeftL2 {α β : Type*} (b : β) (f : L2Seq (α × β)) : L2Seq α :=
  ⟨fun a => f (a, b), memℓp_sliceLeftL2 b f⟩

/-- Row slice `b ↦ f (a, b)` in `ℓ²(β)` of a bipartite vector `f ∈ ℓ²(α × β)`. -/
def sliceRightL2 {α β : Type*} (a : α) (f : L2Seq (α × β)) : L2Seq β :=
  ⟨fun b => f (a, b), memℓp_sliceRightL2 a f⟩

private lemma sum_norm_sq_sliceLeftL2_le {α β : Type*} (f : L2Seq (α × β)) (sB : Finset β) :
    ∑ b ∈ sB, ‖sliceLeftL2 b f‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  have hsum : Summable (fun p : α × β => ‖f p‖ ^ (2 : ℝ≥0∞).toReal) :=
    f.2.summable two_toReal_gt_zero
  have hcol : ∀ b : β, Summable (fun a : α => ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal) :=
    fun b => hsum.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hnorm : ∀ b : β,
      ‖sliceLeftL2 b f‖ ^ (2 : ℝ≥0∞).toReal = ∑' a : α, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    fun b => lp.norm_rpow_eq_tsum two_toReal_gt_zero (sliceLeftL2 b f)
  simp_rw [hnorm]
  rw [← Summable.tsum_finsetSum (fun b _ => hcol b)]
  refine Real.tsum_le_of_sum_le
    (fun a => Finset.sum_nonneg fun b _ => Real.rpow_nonneg (norm_nonneg _) _) fun sA => ?_
  rw [← Finset.sum_product']
  exact lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (sA ×ˢ sB)

private lemma sum_norm_sq_sliceRightL2_le {α β : Type*} (f : L2Seq (α × β)) (sA : Finset α) :
    ∑ a ∈ sA, ‖sliceRightL2 a f‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  have hsum : Summable (fun p : α × β => ‖f p‖ ^ (2 : ℝ≥0∞).toReal) :=
    f.2.summable two_toReal_gt_zero
  have hrow : ∀ a : α, Summable (fun b : β => ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal) :=
    fun a => hsum.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  have hnorm : ∀ a : α,
      ‖sliceRightL2 a f‖ ^ (2 : ℝ≥0∞).toReal = ∑' b : β, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    fun a => lp.norm_rpow_eq_tsum two_toReal_gt_zero (sliceRightL2 a f)
  simp_rw [hnorm]
  rw [← Summable.tsum_finsetSum (fun a _ => hrow a)]
  refine Real.tsum_le_of_sum_le
    (fun b => Finset.sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _) fun sB => ?_
  rw [Finset.sum_comm, ← Finset.sum_product']
  exact lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (sA ×ˢ sB)

lemma kronLeftL2_sum_rpow_le {α β : Type*}
    (A : L2Seq α →L[ℂ] L2Seq α) (f : L2Seq (α × β)) (s : Finset (α × β)) :
    ∑ p ∈ s, ‖(A (sliceLeftL2 p.2 f)) p.1‖ ^ (2 : ℝ≥0∞).toReal ≤
      (‖A‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  let sA : Finset α := s.image Prod.fst
  let sB : Finset β := s.image Prod.snd
  have hsub : s ⊆ sA ×ˢ sB := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    ∑ p ∈ s, ‖(A (sliceLeftL2 p.2 f)) p.1‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ∑ p ∈ sA ×ˢ sB, ‖(A (sliceLeftL2 p.2 f)) p.1‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Real.rpow_nonneg (norm_nonneg _) _
    _ = ∑ b ∈ sB, ∑ a ∈ sA, ‖(A (sliceLeftL2 b f)) a‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [Finset.sum_product_right]
    _ ≤ ∑ b ∈ sB, ‖A (sliceLeftL2 b f)‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum fun b _ =>
            lp.sum_rpow_le_norm_rpow two_toReal_gt_zero (A (sliceLeftL2 b f)) sA
    _ ≤ ∑ b ∈ sB, (‖A‖ * ‖sliceLeftL2 b f‖) ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum fun b _ =>
            Real.rpow_le_rpow (norm_nonneg _) (le_opNorm A (sliceLeftL2 b f))
              two_toReal_gt_zero.le
    _ = ‖A‖ ^ (2 : ℝ≥0∞).toReal *
          ∑ b ∈ sB, ‖sliceLeftL2 b f‖ ^ (2 : ℝ≥0∞).toReal := by
          simp_rw [Real.mul_rpow (norm_nonneg A) (norm_nonneg _)]
          rw [← Finset.mul_sum]
    _ ≤ ‖A‖ ^ (2 : ℝ≥0∞).toReal * ‖f‖ ^ (2 : ℝ≥0∞).toReal :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_sliceLeftL2_le f sB)
            (Real.rpow_nonneg (norm_nonneg A) _)
    _ = (‖A‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal :=
          (Real.mul_rpow (norm_nonneg A) (norm_nonneg f)).symm

lemma kronRightL2_sum_rpow_le {α β : Type*}
    (B : L2Seq β →L[ℂ] L2Seq β) (f : L2Seq (α × β)) (s : Finset (α × β)) :
    ∑ p ∈ s, ‖(B (sliceRightL2 p.1 f)) p.2‖ ^ (2 : ℝ≥0∞).toReal ≤
      (‖B‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  let sA : Finset α := s.image Prod.fst
  let sB : Finset β := s.image Prod.snd
  have hsub : s ⊆ sA ×ˢ sB := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    ∑ p ∈ s, ‖(B (sliceRightL2 p.1 f)) p.2‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ∑ p ∈ sA ×ˢ sB, ‖(B (sliceRightL2 p.1 f)) p.2‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Real.rpow_nonneg (norm_nonneg _) _
    _ = ∑ a ∈ sA, ∑ b ∈ sB, ‖(B (sliceRightL2 a f)) b‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [Finset.sum_product]
    _ ≤ ∑ a ∈ sA, ‖B (sliceRightL2 a f)‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum fun a _ =>
            lp.sum_rpow_le_norm_rpow two_toReal_gt_zero (B (sliceRightL2 a f)) sB
    _ ≤ ∑ a ∈ sA, (‖B‖ * ‖sliceRightL2 a f‖) ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum fun a _ =>
            Real.rpow_le_rpow (norm_nonneg _) (le_opNorm B (sliceRightL2 a f))
              two_toReal_gt_zero.le
    _ = ‖B‖ ^ (2 : ℝ≥0∞).toReal *
          ∑ a ∈ sA, ‖sliceRightL2 a f‖ ^ (2 : ℝ≥0∞).toReal := by
          simp_rw [Real.mul_rpow (norm_nonneg B) (norm_nonneg _)]
          rw [← Finset.mul_sum]
    _ ≤ ‖B‖ ^ (2 : ℝ≥0∞).toReal * ‖f‖ ^ (2 : ℝ≥0∞).toReal :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_sliceRightL2_le f sA)
            (Real.rpow_nonneg (norm_nonneg B) _)
    _ = (‖B‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal :=
          (Real.mul_rpow (norm_nonneg B) (norm_nonneg f)).symm

/-- Left spatial tensor factor `A ⊗ I` on `ℓ²(α × β)`. -/
def kronLeftL2 {α β : Type*} (A : L2Seq α →L[ℂ] L2Seq α) :
    L2Seq (α × β) →L[ℂ] L2Seq (α × β) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun p => (A (sliceLeftL2 p.2 f)) p.1,
          memℓp_gen' (C := (‖A‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal) (kronLeftL2_sum_rpow_le A f)⟩
      map_add' := fun f₁ f₂ => by
        apply lp.ext; funext ⟨a, b⟩
        have hs : sliceLeftL2 b (f₁ + f₂) = sliceLeftL2 b f₁ + sliceLeftL2 b f₂ := by
          apply lp.ext; funext a'; rfl
        change (A (sliceLeftL2 b (f₁ + f₂))) a =
          (A (sliceLeftL2 b f₁)) a + (A (sliceLeftL2 b f₂)) a
        rw [hs, map_add]; rfl
      map_smul' := fun c f => by
        apply lp.ext; funext ⟨a, b⟩
        have hs : sliceLeftL2 b (c • f) = c • sliceLeftL2 b f := by
          apply lp.ext; funext a'; rfl
        change (A (sliceLeftL2 b (c • f))) a = c * (A (sliceLeftL2 b f)) a
        rw [hs, map_smul]; rfl }
    ‖A‖
    (fun f => lp.norm_le_of_forall_sum_le two_toReal_gt_zero
      (mul_nonneg (norm_nonneg A) (norm_nonneg f)) (kronLeftL2_sum_rpow_le A f))

/-- Right spatial tensor factor `I ⊗ B` on `ℓ²(α × β)`. -/
def kronRightL2 {α β : Type*} (B : L2Seq β →L[ℂ] L2Seq β) :
    L2Seq (α × β) →L[ℂ] L2Seq (α × β) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun p => (B (sliceRightL2 p.1 f)) p.2,
          memℓp_gen' (C := (‖B‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal) (kronRightL2_sum_rpow_le B f)⟩
      map_add' := fun f₁ f₂ => by
        apply lp.ext; funext ⟨a, b⟩
        have hs : sliceRightL2 a (f₁ + f₂) = sliceRightL2 a f₁ + sliceRightL2 a f₂ := by
          apply lp.ext; funext b'; rfl
        change (B (sliceRightL2 a (f₁ + f₂))) b =
          (B (sliceRightL2 a f₁)) b + (B (sliceRightL2 a f₂)) b
        rw [hs, map_add]; rfl
      map_smul' := fun c f => by
        apply lp.ext; funext ⟨a, b⟩
        have hs : sliceRightL2 a (c • f) = c • sliceRightL2 a f := by
          apply lp.ext; funext b'; rfl
        change (B (sliceRightL2 a (c • f))) b = c * (B (sliceRightL2 a f)) b
        rw [hs, map_smul]; rfl }
    ‖B‖
    (fun f => lp.norm_le_of_forall_sum_le two_toReal_gt_zero
      (mul_nonneg (norm_nonneg B) (norm_nonneg f)) (kronRightL2_sum_rpow_le B f))

/-- Set of attained maximum real objective eigenvalues across all unrestricted bipartite spatial
tensor-product Hilbert spaces `ℓ²(α × β)` (`α, β : Type`) under `IsMeiburgForwardNPO`. -/
def forwardSpatialTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (α β : Type)
      (A : V → (L2Seq α →L[ℂ] L2Seq α))
      (B : V → (L2Seq β →L[ℂ] L2Seq β))
      (op : MeiburgNPOOperatorData V (L2Seq (α × β))),
      IsMeiburgForwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeftL2 (A g)) ∧
      (∀ h : V, op.U_R h = kronRightL2 (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Unrestricted spatial tensor-product value of Meiburg's §6.2 forward-closed NPO. -/
def meiburgForwardSpatialTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (forwardSpatialTensorScoreSet G)

/-! ## Finite masks, reversible partial DFAs, Meiburg's `C_5` witness, and graph join -/

/-- Coordinate-mask orthogonal projection on finite-dimensional `EuclideanSpace ℂ α`. -/
def finMaskCLM {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => if P i then v.ofLp i else 0)
      map_add' := fun v w => by
        ext i
        change (if P i then v.ofLp i + w.ofLp i else 0) =
          (if P i then v.ofLp i else 0) + (if P i then w.ofLp i else 0)
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext i
        change (if P i then c * v.ofLp i else 0) = c * (if P i then v.ofLp i else 0)
        split_ifs <;> simp }

/-- A `k`-state reversible partial deterministic finite automaton over alphabet `V`
(Meiburg `arXiv:2403.10985v1`, §5 & §6.4.1): each symbol `g : V` induces an injective partial
transition function `step g : Fin k → Option (Fin k)`. -/
structure ReversiblePartialDFA (V : Type*) (k : ℕ) where
  step : V → Fin k → Option (Fin k)
  step_inj : ∀ (g : V) {s₁ s₂ t : Fin k},
    step g s₁ = some t → step g s₂ = some t → s₁ = s₂

/-- Subpermutation linear operator `T_g` on `ℂ^k` associated with symbol `g` of a reversible
partial DFA `M`. -/
def dfaSubpermOp {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (g : V) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        WithLp.toLp 2 (fun t => ∑ s : Fin k, if M.step g s = some t then v.ofLp s else 0)
      map_add' := fun v w => by
        ext t
        change (∑ s : Fin k, if M.step g s = some t then v.ofLp s + w.ofLp s else 0) =
          (∑ s : Fin k, if M.step g s = some t then v.ofLp s else 0) +
          (∑ s : Fin k, if M.step g s = some t then w.ofLp s else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext t
        change (∑ s : Fin k, if M.step g s = some t then c * v.ofLp s else 0) =
          c * (∑ s : Fin k, if M.step g s = some t then v.ofLp s else 0)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp }

/-- Partial transition function of Meiburg's Appendix-A 6-state reversible partial DFA on `C_5`. -/
def c5Step (g : Fin 5) (s : Fin 6) : Option (Fin 6) :=
  if s.val = 0 then
    some ⟨g.val + 1, by omega⟩
  else if g.val = (2 * (s.val - 1)) % 5 then
    some 0
  else
    none

lemma c5Step_inj (g : Fin 5) {s₁ s₂ t : Fin 6}
    (h₁ : c5Step g s₁ = some t) (h₂ : c5Step g s₂ = some t) : s₁ = s₂ := by
  revert h₁ h₂
  fin_cases g <;> fin_cases s₁ <;> fin_cases s₂ <;> simp [c5Step] <;> (rintro rfl; decide)

/-- Meiburg's Appendix-A 6-state reversible partial DFA on `C_5`. -/
def meiburgC5DFA : ReversiblePartialDFA (Fin 5) 6 where
  step := c5Step
  step_inj := fun g {_ _ _} h₁ h₂ => c5Step_inj g h₁ h₂

/-- Boolean form of the backwards-closed final-subspace coordinate predicate on `Fin 6 × Fin 6`
for `meiburgC5DFA`. -/
def c5FinalBool (p : Fin 6 × Fin 6) : Bool :=
  (p.1 == p.2) ||
    (p.1.val != 0 && p.2.val != 0 &&
      ((p.1.val + 5 - p.2.val) % 5 == 2 || (p.1.val + 5 - p.2.val) % 5 == 3))

/-- Backwards-closed final-subspace coordinate predicate on `Fin 6 × Fin 6` for `meiburgC5DFA`. -/
def c5FinalPred (p : Fin 6 × Fin 6) : Prop :=
  c5FinalBool p = true

instance : DecidablePred c5FinalPred := fun p => by
  unfold c5FinalPred
  infer_instance

/-- Meiburg's §6.4.1 tensor-product operator witness on `ℂ^6 ⊗ ℂ^6` built from `meiburgC5DFA`. -/
def meiburgC5NPO : MeiburgNPOOperatorData (Fin 5) (EuclideanSpace ℂ (Fin 6 × Fin 6)) where
  U_L := fun g => kronLeft (dfaSubpermOp meiburgC5DFA g)
  U_R := fun h => kronRight (dfaSubpermOp meiburgC5DFA h)
  U := fun g h => kronLeft (dfaSubpermOp meiburgC5DFA g) * kronRight (dfaSubpermOp meiburgC5DFA h)
  S := swapBipartite 6
  D := finMaskCLM (fun p : Fin 6 × Fin 6 => p.1 = p.2)
  F := finMaskCLM c5FinalPred

/-- Graph join `G + H` on `V ⊕ W` (`arXiv:2403.10985v1`, §5.1 Theorem 11): internal edges follow `G`
and `H`, while every vertex in `V` is adjacent to every vertex in `W`. -/
def graphJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | Sum.inl v₁, Sum.inl v₂ => G.Adj v₁ v₂
    | Sum.inr w₁, Sum.inr w₂ => H.Adj w₁ w₂
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm.symm x y := by
    cases x <;> cases y <;> simp only
    · exact fun h => h.symm
    · exact id
    · exact id
    · exact fun h => h.symm
  loopless.irrefl x := by
    cases x <;> simp

end

end TruthMines.Results.ShannonCapacityComputability
