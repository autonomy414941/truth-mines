import TruthMines.ShannonCapacityComputability.MeiburgNPODefs

/-!
# Operator-Projection Reductions, Norm Bounds, and Commuting-Operator Values

Develops the Hilbert-space operator identities underlying Meiburg's NPO constraints:
1. Contraction norm bounds from `star T * T ≤ 1` and star-projection bounds `‖P‖ ≤ 1`.
2. Equivalence between quadratic conjugation closure `P X P X† P = X P X†` and linear subspace
   invariance `P X P = X P` for orthogonal projections `P`.
3. Equivalence between Loewner dominance `D ≤ F` and `F D = D` for orthogonal projections.
4. Universal upper bound `‖objectiveOp op‖ ≤ |V|` and `lam ≤ |V|` for all contraction-valid and
   core-valid commuting-operator assignments, ensuring the commuting-operator `sSup` values
   `meiburgForwardCommutingValue G` and `meiburgBackwardCommutingValue G` are well-defined and
   bounded above by `|V|`.
5. Algebraic consequence of literal §6.2 forward closure: `U_{g,h} D = 0` for every edge
   `(g, h) ∈ E(G)`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace RCLike
open scoped ComplexConjugate

noncomputable section

section HilbertOperatorLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any bounded operator `T : H →L[ℂ] H` satisfying `star T * T ≤ 1` is a contraction (`‖T‖ ≤ 1`). -/
theorem norm_le_one_of_star_mul_le_one {T : H →L[ℂ] H} (hT : star T * T ≤ 1) :
    ‖T‖ ≤ 1 := by
  have hpos : ((1 : H →L[ℂ] H) - star T * T).IsPositive := by
    rwa [← ContinuousLinearMap.le_def]
  refine opNorm_le_bound T zero_le_one fun x => ?_
  rw [one_mul]
  have hx := hpos.re_inner_nonneg_left x
  have hcalc : re ⟪((1 : H →L[ℂ] H) - star T * T) x, x⟫_ℂ = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
    have h1 : ⟪((1 : H →L[ℂ] H) - star T * T) x, x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪T x, T x⟫_ℂ := by
      simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp, star_eq_adjoint,
        inner_sub_left, adjoint_inner_left]
    rw [h1, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  rw [hcalc, sub_nonneg] at hx
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx

/-- If `X * star X = 0` on a complex Hilbert space, then `X = 0`. -/
theorem eq_zero_of_mul_star_eq_zero {X : H →L[ℂ] H} (hX : X * star X = 0) :
    X = 0 := by
  have hstar : star X = 0 := by
    ext y
    have h0 : ⟪star X y, star X y⟫_ℂ = 0 := by
      calc
        ⟪star X y, star X y⟫_ℂ = ⟪(X * star X) y, y⟫_ℂ := by
          simp only [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
        _ = 0 := by simp [hX]
    exact inner_self_eq_zero.mp h0
  simpa using congrArg star hstar

/-- Any orthogonal projection `P` (`star P = P`, `P * P = P`) satisfies `‖P‖ ≤ 1`. -/
theorem norm_proj_le_one {P : H →L[ℂ] H} (hsa : star P = P) (hidem : P * P = P) :
    ‖P‖ ≤ 1 := by
  apply norm_le_one_of_star_mul_le_one
  rw [hsa, hidem, ContinuousLinearMap.le_def]
  have hQ : IsStarProjection ((1 : H →L[ℂ] H) - P) := by
    refine ⟨?_, ?_⟩
    · simp only [IsIdempotentElem, sub_mul, mul_sub, one_mul, mul_one, hidem, sub_self, sub_zero]
    · simp only [IsSelfAdjoint, star_sub, star_one, hsa]
  exact IsPositive.of_isStarProjection hQ

/-- For an orthogonal projection `P`, `P * X * P * star X * P = X * P * star X` iff `P * X * P = X * P`. -/
theorem proj_conj_eq_iff {P : H →L[ℂ] H} (hsa : star P = P) (hidem : P * P = P)
    (X : H →L[ℂ] H) :
    P * X * P * star X * P = X * P * star X ↔ P * X * P = X * P := by
  constructor
  · intro h
    let Y : H →L[ℂ] H := (1 - P) * X * P
    have hP1 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
    have h1P : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hidem, sub_self]
    have hYstar : star Y = P * star X * (1 - P) := by
      simp [Y, star_mul, star_sub, star_one, hsa, mul_assoc]
    have hYY : Y * star Y = 0 := by
      calc
        Y * star Y = (1 - P) * (X * (P * P) * star X) * (1 - P) := by
          rw [hYstar]
          dsimp only [Y]
          simp only [mul_assoc]
        _ = (1 - P) * (X * P * star X) * (1 - P) := by rw [hidem]
        _ = (1 - P) * (P * X * P * star X * P) * (1 - P) := by rw [← h]
        _ = ((1 - P) * P) * X * P * star X * (P * (1 - P)) := by simp only [mul_assoc]
        _ = 0 := by simp [hP1, h1P]
    have hY0 : (1 - P) * X * P = 0 := eq_zero_of_mul_star_eq_zero hYY
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hY0
    exact hY0.symm
  · intro h
    have hstar : P * star X * P = P * star X := by
      have hs := congrArg star h
      simpa [star_mul, hsa, mul_assoc] using hs
    calc
      P * X * P * star X * P = (P * X * P) * star X * P := rfl
      _ = (X * P) * star X * P := by rw [h]
      _ = X * (P * star X * P) := by simp only [mul_assoc]
      _ = X * (P * star X) := by rw [hstar]
      _ = X * P * star X := by simp only [mul_assoc]

/-- For orthogonal projections `D, F`, `D ≤ F` iff `F * D = D`. -/
theorem proj_le_iff_mul_eq {D F : H →L[ℂ] H}
    (hD_sa : star D = D) (hD_id : D * D = D)
    (hF_sa : star F = F) (hF_id : F * F = F) :
    D ≤ F ↔ F * D = D := by
  constructor
  · intro hle
    have hpos : (F - D).IsPositive := by rwa [← ContinuousLinearMap.le_def]
    have hDF : D * (1 - F) = 0 := by
      ext x
      let y : H := (1 - F) x
      have hFy : F y = 0 := by
        show (F * (1 - F)) x = 0
        rw [mul_sub, mul_one, hF_id, sub_self, zero_apply]
      have hy_pos := hpos.re_inner_nonneg_left y
      have hcalc : re ⟪(F - D) y, y⟫_ℂ = -‖D y‖ ^ 2 := by
        have hDy : ⟪D y, y⟫_ℂ = ⟪D y, D y⟫_ℂ := by
          calc
            ⟪D y, y⟫_ℂ = ⟪(D * D) y, y⟫_ℂ := by rw [hD_id]
            _ = ⟪D y, star D y⟫_ℂ := by
              simp only [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
            _ = ⟪D y, D y⟫_ℂ := by rw [hD_sa]
        have h1 : ⟪(F - D) y, y⟫_ℂ = -⟪D y, D y⟫_ℂ := by
          rw [sub_apply, hFy, inner_sub_left, inner_zero_left, zero_sub, hDy]
        rw [h1, map_neg, inner_self_eq_norm_sq]
      rw [hcalc] at hy_pos
      have hnorm0 : ‖D y‖ = 0 := by
        have hsq : ‖D y‖ ^ 2 ≤ 0 := by linarith
        have hsq0 : ‖D y‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      exact norm_eq_zero.mp hnorm0
    rw [mul_sub, mul_one, sub_eq_zero] at hDF
    have hs := congrArg star hDF.symm
    simpa [star_mul, hD_sa, hF_sa] using hs
  · intro hFD
    have hDF : D * F = D := by
      have hs := congrArg star hFD
      simpa [star_mul, hD_sa, hF_sa] using hs
    rw [ContinuousLinearMap.le_def]
    have hproj : IsStarProjection (F - D) := by
      refine ⟨?_, ?_⟩
      · simp only [IsIdempotentElem, sub_mul, mul_sub, hF_id, hFD, hDF, hD_id]
        abel
      · simp only [IsSelfAdjoint, star_sub, hF_sa, hD_sa]
    exact IsPositive.of_isStarProjection hproj

/-- Confusable orthogonality `F * X * D * star X * F = 0` is equivalent to `F * X * D = 0`. -/
theorem confusable_orth_iff {D F : H →L[ℂ] H}
    (hD_sa : star D = D) (hD_id : D * D = D) (hF_sa : star F = F) (X : H →L[ℂ] H) :
    F * X * D * star X * F = 0 ↔ F * X * D = 0 := by
  constructor
  · intro h
    have hsq : (F * X * D) * star (F * X * D) = 0 := by
      calc
        (F * X * D) * star (F * X * D) = F * X * (D * star D) * star X * star F := by
          simp only [star_mul, mul_assoc]
        _ = F * X * D * star X * F := by rw [hD_sa, hD_id, hF_sa]
        _ = 0 := h
    exact eq_zero_of_mul_star_eq_zero hsq
  · intro h
    calc
      F * X * D * star X * F = (F * X * D) * (star X * F) := by simp only [mul_assoc]
      _ = 0 := by rw [h, zero_mul]

end HilbertOperatorLemmas

section CoreValidConsequences

variable {V : Type*} {G : SimpleGraph V}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {op : MeiburgNPOOperatorData V H}

theorem IsContractionCoreValid.norm_u_le_one (h : IsContractionCoreValid G op) (g₁ g₂ : V) :
    ‖op.U g₁ g₂‖ ≤ 1 := by
  rw [h.prod_eq g₁ g₂]
  calc
    ‖op.U_L g₁ * op.U_R g₂‖ ≤ ‖op.U_L g₁‖ * ‖op.U_R g₂‖ := opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (h.norm_ul_le g₁) (h.norm_ur_le g₂) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem IsContractionCoreValid.norm_diag_le_one (h : IsContractionCoreValid G op) :
    ‖op.D‖ ≤ 1 :=
  norm_proj_le_one h.diag_selfAdjoint h.diag_idem

theorem IsContractionCoreValid.diag_mul_u_diag (h : IsContractionCoreValid G op) (g : V) :
    op.D * op.U g g * op.D = op.U g g * op.D :=
  (proj_conj_eq_iff h.diag_selfAdjoint h.diag_idem (op.U g g)).mp (h.diag_closed g)

theorem IsContractionCoreValid.final_mul_diag (h : IsContractionCoreValid G op) :
    op.F * op.D = op.D :=
  (proj_le_iff_mul_eq h.diag_selfAdjoint h.diag_idem h.final_selfAdjoint h.final_idem).mp
    h.diag_le_final

theorem IsContractionCoreValid.diag_mul_final (h : IsContractionCoreValid G op) :
    op.D * op.F = op.D := by
  rw [h.diag_comm_final, h.final_mul_diag]

theorem IsContractionCoreValid.final_mul_u_diag_eq_zero (h : IsContractionCoreValid G op)
    {g₁ g₂ : V} (hadj : G.Adj g₁ g₂) :
    op.F * op.U g₁ g₂ * op.D = 0 :=
  (confusable_orth_iff h.diag_selfAdjoint h.diag_idem h.final_selfAdjoint (op.U g₁ g₂)).mp
    (h.confusable_orth g₁ g₂ hadj)

/-- Every contraction-valid Meiburg assignment has objective operator norm bounded above by `|V|`. -/
theorem IsContractionCoreValid.norm_objectiveOp_le_card [Fintype V]
    (h : IsContractionCoreValid G op) :
    ‖objectiveOp op‖ ≤ (Fintype.card V : ℝ) := by
  unfold objectiveOp
  have hsum : ‖∑ g : V, op.U g g‖ ≤ (Fintype.card V : ℝ) := by
    calc
      ‖∑ g : V, op.U g g‖ ≤ ∑ g : V, ‖op.U g g‖ := norm_sum_le _ _
      _ ≤ ∑ _g : V, (1 : ℝ) := Finset.sum_le_sum fun g _ => h.norm_u_le_one g g
      _ = (Fintype.card V : ℝ) := by simp
  calc
    ‖op.D * (∑ g : V, op.U g g) * op.D‖
        ≤ ‖op.D * (∑ g : V, op.U g g)‖ * ‖op.D‖ := opNorm_comp_le _ _
    _ ≤ (‖op.D‖ * ‖∑ g : V, op.U g g‖) * ‖op.D‖ :=
        mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * (Fintype.card V : ℝ)) * 1 := by
        have hD := h.norm_diag_le_one
        have h1 : ‖op.D‖ * ‖∑ g : V, op.U g g‖ ≤ 1 * (Fintype.card V : ℝ) :=
          mul_le_mul hD hsum (norm_nonneg _) zero_le_one
        exact mul_le_mul h1 hD (norm_nonneg _) (by positivity)
    _ = (Fintype.card V : ℝ) := by ring

/-- Every feasible objective score `lam` of a contraction-valid `objectiveOp op` satisfies
`lam ≤ |V|`. -/
theorem IsContractionCoreValid.eigenvalue_le_card [Fintype V]
    (h : IsContractionCoreValid G op)
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ (Fintype.card V : ℝ) := by
  have hright := (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam
  rcases hright with rfl | ⟨hpos, ψ, hψ, hMψ⟩
  · positivity
  · have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    have h1 : lam * ‖ψ‖ ≤ (Fintype.card V : ℝ) * ‖ψ‖ := by
      calc
        lam * ‖ψ‖ = ‖(lam : ℂ) • ψ‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        _ = ‖objectiveOp op ψ‖ := by rw [← hMψ]
        _ ≤ ‖objectiveOp op‖ * ‖ψ‖ := le_opNorm _ _
        _ ≤ (Fintype.card V : ℝ) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right h.norm_objectiveOp_le_card hnorm_pos.le
    exact le_of_mul_le_mul_right h1 hnorm_pos

/-- Under literal §6.2 forward closure of `F`, every edge `(g₁, g₂) ∈ E(G)` forces
`U_{g₁,g₂} D = 0`. -/
theorem IsContractionForwardNPO.edge_mul_diag_eq_zero (h : IsContractionForwardNPO G op)
    {g₁ g₂ : V} (hadj : G.Adj g₁ g₂) :
    op.U g₁ g₂ * op.D = 0 := by
  have hF : op.F * op.U g₁ g₂ * op.F = op.U g₁ g₂ * op.F :=
    (proj_conj_eq_iff h.1.final_selfAdjoint h.1.final_idem (op.U g₁ g₂)).mp (h.2.2 g₁ g₂ hadj)
  calc
    op.U g₁ g₂ * op.D = op.U g₁ g₂ * (op.F * op.D) := by rw [h.1.final_mul_diag]
    _ = (op.U g₁ g₂ * op.F) * op.D := by simp only [mul_assoc]
    _ = (op.F * op.U g₁ g₂ * op.F) * op.D := by rw [← hF]
    _ = op.F * op.U g₁ g₂ * (op.F * op.D) := by simp only [mul_assoc]
    _ = op.F * op.U g₁ g₂ * op.D := by rw [h.1.final_mul_diag]
    _ = 0 := h.1.final_mul_u_diag_eq_zero hadj

theorem IsMeiburgCoreValid.norm_ul_le_one (h : IsMeiburgCoreValid G op) (g : V) :
    ‖op.U_L g‖ ≤ 1 :=
  norm_le_one_of_star_mul_le_one (h.ul_dom_le g).2

theorem IsMeiburgCoreValid.norm_ur_le_one (h : IsMeiburgCoreValid G op) (g : V) :
    ‖op.U_R g‖ ≤ 1 :=
  norm_le_one_of_star_mul_le_one (h.ur_dom_le g).2

/-- Every core-valid partial-isometry assignment satisfies the weaker contraction-only core
constraints (`‖U_{g,0}‖ ≤ 1`, `‖U_{0,g}‖ ≤ 1`). -/
theorem IsMeiburgCoreValid.toContractionCoreValid (h : IsMeiburgCoreValid G op) :
    IsContractionCoreValid G op :=
  { comm := h.comm
    prod_eq := h.prod_eq
    norm_ul_le := h.norm_ul_le_one
    norm_ur_le := h.norm_ur_le_one
    swap_selfAdjoint := h.swap_selfAdjoint
    swap_sq := h.swap_sq
    swap_intertwine := h.swap_intertwine
    diag_selfAdjoint := h.diag_selfAdjoint
    diag_idem := h.diag_idem
    final_selfAdjoint := h.final_selfAdjoint
    final_idem := h.final_idem
    swap_comm_diag := h.swap_comm_diag
    swap_comm_final := h.swap_comm_final
    diag_comm_final := h.diag_comm_final
    diag_le_final := h.diag_le_final
    diag_closed := h.diag_closed
    confusable_orth := h.confusable_orth }

theorem IsMeiburgCoreValid.norm_u_le_one (h : IsMeiburgCoreValid G op) (g₁ g₂ : V) :
    ‖op.U g₁ g₂‖ ≤ 1 :=
  h.toContractionCoreValid.norm_u_le_one g₁ g₂

theorem IsMeiburgCoreValid.norm_diag_le_one (h : IsMeiburgCoreValid G op) :
    ‖op.D‖ ≤ 1 :=
  h.toContractionCoreValid.norm_diag_le_one

theorem IsMeiburgCoreValid.diag_mul_u_diag (h : IsMeiburgCoreValid G op) (g : V) :
    op.D * op.U g g * op.D = op.U g g * op.D :=
  h.toContractionCoreValid.diag_mul_u_diag g

theorem IsMeiburgCoreValid.final_mul_diag (h : IsMeiburgCoreValid G op) :
    op.F * op.D = op.D :=
  h.toContractionCoreValid.final_mul_diag

theorem IsMeiburgCoreValid.diag_mul_final (h : IsMeiburgCoreValid G op) :
    op.D * op.F = op.D :=
  h.toContractionCoreValid.diag_mul_final

theorem IsMeiburgCoreValid.final_mul_u_diag_eq_zero (h : IsMeiburgCoreValid G op)
    {g₁ g₂ : V} (hadj : G.Adj g₁ g₂) :
    op.F * op.U g₁ g₂ * op.D = 0 :=
  h.toContractionCoreValid.final_mul_u_diag_eq_zero hadj

theorem IsMeiburgCoreValid.norm_objectiveOp_le_card [Fintype V] (h : IsMeiburgCoreValid G op) :
    ‖objectiveOp op‖ ≤ (Fintype.card V : ℝ) :=
  h.toContractionCoreValid.norm_objectiveOp_le_card

theorem IsMeiburgCoreValid.eigenvalue_le_card [Fintype V] (h : IsMeiburgCoreValid G op)
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ (Fintype.card V : ℝ) :=
  h.toContractionCoreValid.eigenvalue_le_card hlam

theorem IsMeiburgForwardNPO.toContractionForwardNPO (h : IsMeiburgForwardNPO G op) :
    IsContractionForwardNPO G op :=
  ⟨h.1.toContractionCoreValid, h.2⟩

theorem IsMeiburgBackwardNPO.toContractionBackwardNPO (h : IsMeiburgBackwardNPO G op) :
    IsContractionBackwardNPO G op :=
  ⟨h.1.toContractionCoreValid, h.2⟩

theorem IsMeiburgForwardNPO.edge_mul_diag_eq_zero (h : IsMeiburgForwardNPO G op)
    {g₁ g₂ : V} (hadj : G.Adj g₁ g₂) :
    op.U g₁ g₂ * op.D = 0 :=
  h.toContractionForwardNPO.edge_mul_diag_eq_zero hadj

end CoreValidConsequences

/-! ## Commuting-operator values -/

/-- Set of attained maximum real objective eigenvalues (`HasMaxHermitianSqEigenvalue`, proved
equivalent to `HasMaxRightEigenvalue` in `hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue`)
across all complex Hilbert spaces `H : Type` (in universe `0`, which includes all
finite-dimensional `EuclideanSpace ℂ (Fin d)` and separable infinite-dimensional `ℓ²` spaces such
as `ℓ²(List V × List V)`) under Meiburg's §6.2 forward-closed NPO constraints with unmixed
§6.4.1 / Appendix-B transitions (`IsMeiburgForwardNPO`). -/
def forwardCommutingScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (H : Type) (instN : NormedAddCommGroup H)
      (instI : @InnerProductSpace ℂ H _ instN.toSeminormedAddCommGroup)
      (instC : @CompleteSpace H instN.toUniformSpace)
      (op : @MeiburgNPOOperatorData V H instN instI instC),
      @IsMeiburgForwardNPO V G H instN instI instC op ∧
      @HasMaxHermitianSqEigenvalue H instN instI instC
        (@objectiveOp V _ H instN instI instC op) lam }

/-- Set of attained maximum real objective eigenvalues (`HasMaxHermitianSqEigenvalue`, equivalent
to `HasMaxRightEigenvalue`) across all complex Hilbert spaces `H : Type` (in universe `0`) under
the §4.3 Algorithm-1 backwards-closed NPO constraints with unmixed §6.4.1 / Appendix-B transitions
(`IsMeiburgBackwardNPO`). -/
def backwardCommutingScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (H : Type) (instN : NormedAddCommGroup H)
      (instI : @InnerProductSpace ℂ H _ instN.toSeminormedAddCommGroup)
      (instC : @CompleteSpace H instN.toUniformSpace)
      (op : @MeiburgNPOOperatorData V H instN instI instC),
      @IsMeiburgBackwardNPO V G H instN instI instC op ∧
      @HasMaxHermitianSqEigenvalue H instN instI instC
        (@objectiveOp V _ H instN instI instC op) lam }

/-- Commuting-operator value of Meiburg's §6.2 forward-closed NPO (`arXiv:2403.10985v1`,
quantifying over complex Hilbert spaces `H : Type` in universe `0` and taking the attained maximum
real right eigenvalue of each feasible operator tuple). -/
def meiburgForwardCommutingValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (forwardCommutingScoreSet G)

/-- Commuting-operator value of the Algorithm-1 backwards-closed NPO (quantifying over complex
Hilbert spaces `H : Type` in universe `0` and taking the attained maximum real right eigenvalue of
each feasible operator tuple). -/
def meiburgBackwardCommutingValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (backwardCommutingScoreSet G)

theorem zero_mem_forwardCommutingScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (0 : ℝ) ∈ forwardCommutingScoreSet G :=
  Or.inl rfl

theorem zero_mem_backwardCommutingScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (0 : ℝ) ∈ backwardCommutingScoreSet G :=
  Or.inl rfl

theorem bddAbove_forwardCommutingScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (forwardCommutingScoreSet G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro lam (rfl | ⟨H, instN, instI, instC, op, hvalid, hlam⟩)
  · positivity
  · exact @IsMeiburgCoreValid.eigenvalue_le_card V G H instN instI instC op _ hvalid.1 lam
      (@HasMaxHermitianSqEigenvalue.toHasHermitianSqEigenvalue H instN instI instC _ lam hlam)

theorem bddAbove_backwardCommutingScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (backwardCommutingScoreSet G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro lam (rfl | ⟨H, instN, instI, instC, op, hvalid, hlam⟩)
  · positivity
  · exact @IsMeiburgCoreValid.eigenvalue_le_card V G H instN instI instC op _ hvalid.1 lam
      (@HasMaxHermitianSqEigenvalue.toHasHermitianSqEigenvalue H instN instI instC _ lam hlam)

theorem meiburgForwardCommutingValue_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    meiburgForwardCommutingValue G ≤ (Fintype.card V : ℝ) := by
  apply csSup_le ⟨0, zero_mem_forwardCommutingScoreSet G⟩
  rintro lam (rfl | ⟨H, instN, instI, instC, op, hvalid, hlam⟩)
  · positivity
  · exact @IsMeiburgCoreValid.eigenvalue_le_card V G H instN instI instC op _ hvalid.1 lam
      (@HasMaxHermitianSqEigenvalue.toHasHermitianSqEigenvalue H instN instI instC _ lam hlam)

theorem meiburgBackwardCommutingValue_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    meiburgBackwardCommutingValue G ≤ (Fintype.card V : ℝ) := by
  apply csSup_le ⟨0, zero_mem_backwardCommutingScoreSet G⟩
  rintro lam (rfl | ⟨H, instN, instI, instC, op, hvalid, hlam⟩)
  · positivity
  · exact @IsMeiburgCoreValid.eigenvalue_le_card V G H instN instI instC op _ hvalid.1 lam
      (@HasMaxHermitianSqEigenvalue.toHasHermitianSqEigenvalue H instN instI instC _ lam hlam)

end

end TruthMines.ShannonCapacityComputability
