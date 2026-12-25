module

public import TruthMines.Results.MatrixGeneralizedCommutator.PencilReduction
public import Mathlib.Tactic.Abel

/-!
# Single Invertible Surjectivity Witness for Full-Span Pencils `A ≠ B`

This module proves the core theorem for `A ≠ B` under the full column-span condition
`colSpace A ⊔ colSpace B = ⊤`: there exists a single invertible matrix `X ∈ GL_n(F)` whose
trace-adjoint `V ↦ V * A * X - X * V * B` is injective (`V * A * X = X * V * B → V = 0`), over
every field `F` (including characteristic two) and every `n : ℕ`.

## Case structure
1. **Non-scalar helper** (`exists_linearIndependent_pair_of_not_scalar`):
   any non-scalar matrix `M` has a vector `u` with `u` and `M *ᵥ u` linearly independent.
2. **Subcase A (`IsUnit A`)**: reduce to `A = 1`, `B = 1 + M` with `M ≠ 0`. If `IsUnit M`, take
   `X = 1`. Otherwise conjugate so column `0` of `M` is `e_{n-1}`, peel off the strictly upper
   triangular part `N` leaving superdiagonal `1`, set `X = 1 + N`, and iterate
   `V = (X⁻¹ - 1) * V * X * (M - N)⁻¹` `n` times.
3. **Subcase B (`IsUnit B`)**: immediate dual of Subcase A via `X ↦ X⁻¹` and swapping `(A, B)`.
4. **Subcase C (`¬ IsUnit A ∧ ¬ IsUnit B`)**: decompose `F^n = C_left ⊕ C_mid ⊕ C_right`, reduce
   by strict pencil equivalence to `B = diag(0, I_b)` and `A = [U; 0]` with `U` full row rank `a`,
   extend `U` to an invertible matrix `Ũ`, set `X = Ũ⁻¹ * diag(S_a, I)` with `S_a` the cyclic
   shift on `a` coordinates, and run the unified column chase on `V * A * X = X * V * B`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MatrixGeneralizedCommutator

open scoped BigOperators Matrix

section NonScalarAndNilpotent

/-- If `mat` is not a scalar multiple of the identity, then there is a vector `seed` such that
`seed` and `mat *ᵥ seed` are linearly independent. -/
lemma exists_linearIndependent_pair_of_not_scalar {F : Type*} [Field F] {n : ℕ}
    (mat : Matrix (Fin n) (Fin n) F)
    (hNotScalar : ∀ scalar : F, mat ≠ scalar • (1 : Matrix (Fin n) (Fin n) F)) :
    ∃ seed : Fin n → F,
      LinearIndependent F (fun flag : Bool => if flag then seed else mat *ᵥ seed) := by
  classical
  by_contra hNone
  push Not at hNone
  have hEveryEigen : ∀ vec : Fin n → F, vec ≠ 0 → ∃ eig : F, mat *ᵥ vec = eig • vec := by
    intro vec hVecNe
    have hDep := hNone vec
    rw [Fintype.linearIndependent_iff] at hDep
    push Not at hDep
    rcases hDep with ⟨coeffs, hSum, badFlag, hBadNe⟩
    rw [Fintype.sum_bool] at hSum
    have hFalseNe : coeffs false ≠ 0 := by
      intro hFalseZero
      rw [hFalseZero, zero_smul, add_zero] at hSum
      have hTrueNe : coeffs true ≠ 0 := by
        cases badFlag
        · exact absurd hFalseZero hBadNe
        · exact hBadNe
      exact hVecNe ((smul_eq_zero.mp hSum).resolve_left hTrueNe)
    refine ⟨-(coeffs false)⁻¹ * coeffs true, ?_⟩
    have hIsolate : coeffs false • (mat *ᵥ vec) = -(coeffs true • vec) :=
      eq_neg_of_add_eq_zero_right hSum
    have hScaled := congrArg ((coeffs false)⁻¹ • ·) hIsolate
    rw [smul_smul, inv_mul_cancel₀ hFalseNe, one_smul, smul_neg, smul_smul, ← neg_smul] at hScaled
    simpa [neg_mul] using hScaled
  cases n with
  | zero =>
      apply hNotScalar 0
      ext row
      exact Fin.elim0 row
  | succ pred =>
      let firstBasis : Fin (pred + 1) → F := Pi.single (0 : Fin (pred + 1)) 1
      have hFirstNe : firstBasis ≠ 0 := by
        intro hZero
        have hAt := congrFun hZero (0 : Fin (pred + 1))
        simp [firstBasis] at hAt
      rcases hEveryEigen firstBasis hFirstNe with ⟨baseEig, hBaseEig⟩
      have hAllStd : ∀ col : Fin (pred + 1), mat *ᵥ Pi.single col (1 : F) = baseEig • Pi.single col 1 := by
        intro col
        by_cases hIsZero : col = 0
        · subst hIsZero
          exact hBaseEig
        · let colBasis : Fin (pred + 1) → F := Pi.single col 1
          have hColNe : colBasis ≠ 0 := by
            intro hZero
            have hAt := congrFun hZero col
            simp [colBasis] at hAt
          rcases hEveryEigen colBasis hColNe with ⟨colEig, hColEig⟩
          have hColAtZero : colBasis (0 : Fin (pred + 1)) = 0 := by
            simp [colBasis, Ne.symm hIsZero]
          have hFirstAtCol : firstBasis col = 0 := by
            simp [firstBasis, hIsZero]
          have hSumNe : firstBasis + colBasis ≠ 0 := by
            intro hZero
            have hAt := congrFun hZero (0 : Fin (pred + 1))
            simp [firstBasis, hColAtZero] at hAt
          rcases hEveryEigen (firstBasis + colBasis) hSumNe with ⟨sumEig, hSumEig⟩
          have hCompare :
              baseEig • firstBasis + colEig • colBasis =
                sumEig • firstBasis + sumEig • colBasis := by
            calc
              baseEig • firstBasis + colEig • colBasis
                  = mat *ᵥ firstBasis + mat *ᵥ colBasis := by rw [hBaseEig, hColEig]
              _ = mat *ᵥ (firstBasis + colBasis) := (Matrix.mulVec_add mat firstBasis colBasis).symm
              _ = sumEig • (firstBasis + colBasis) := hSumEig
              _ = sumEig • firstBasis + sumEig • colBasis := smul_add sumEig firstBasis colBasis
          have hAtZero := congrFun hCompare (0 : Fin (pred + 1))
          have hBaseEqSum : baseEig = sumEig := by
            simpa [firstBasis, hColAtZero] using hAtZero
          have hAtCol := congrFun hCompare col
          have hColEqSum : colEig = sumEig := by
            simpa [colBasis, hFirstAtCol] using hAtCol
          rw [hColEig, hColEqSum, ← hBaseEqSum]
      apply hNotScalar baseEig
      ext row col
      have hColAt := congrFun (hAllStd col) row
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hColAt

/-- Every strictly upper triangular `n × n` matrix is nilpotent of order `n`. -/
lemma strictlyUpperTriangular_pow_eq_zero {F : Type*} [Ring F] {n : ℕ}
    (nilMat : Matrix (Fin n) (Fin n) F)
    (hStrict : ∀ row col : Fin n, col.val ≤ row.val → nilMat row col = 0) :
    nilMat ^ n = 0 := by
  have hStep : ∀ steps : ℕ, ∀ row col : Fin n,
      col.val < row.val + steps → (nilMat ^ steps) row col = 0 := by
    intro steps
    induction steps with
    | zero =>
        intro row col hLt
        have hNe : row ≠ col := by
          intro hEq
          subst hEq
          omega
        simp [hNe]
    | succ prev ih =>
        intro row col hLt
        rw [pow_succ, Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro mid _
        by_cases hMidLt : mid.val < row.val + prev
        · rw [ih row mid hMidLt, zero_mul]
        · have hColLeMid : col.val ≤ mid.val := by omega
          rw [hStrict mid col hColLeMid, mul_zero]
  ext row col
  exact hStep n row col (by omega)

/-- If `nilMat ^ n = 0`, then `1 + nilMat` is a unit and `((1 + nilMat)⁻¹ - 1) ^ n = 0`. -/
lemma isUnit_one_add_and_inv_sub_one_pow_zero {F : Type*} [Field F] {n : ℕ}
    (nilMat : Matrix (Fin n) (Fin n) F) (hNil : nilMat ^ n = 0) :
    IsUnit (1 + nilMat) ∧ ((1 + nilMat)⁻¹ - 1) ^ n = 0 := by
  have hNegPow : (-nilMat) ^ n = 0 := by
    rw [neg_pow, hNil, mul_zero]
  let invCand : Matrix (Fin n) (Fin n) F := ∑ step ∈ Finset.range n, (-nilMat) ^ step
  have hLeftMul : (1 + nilMat) * invCand = 1 := by
    have hRewrite :
        (1 + nilMat) * invCand =
          (∑ step ∈ Finset.range n, (-nilMat) ^ step) -
            (∑ step ∈ Finset.range n, (-nilMat) ^ (step + 1)) := by
      have hDist : (1 + nilMat) * invCand = invCand - (-nilMat) * invCand := by
        simp only [add_mul, one_mul, neg_mul, sub_neg_eq_add]
      rw [hDist]
      congr 1
      dsimp [invCand]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun step _ => ?_
      rw [pow_succ']
    rw [hRewrite]
    have hTele := Finset.sum_range_sub' (fun step => (-nilMat) ^ step) n
    rw [← Finset.sum_sub_distrib, hTele, pow_zero, hNegPow, sub_zero]
  have hRightMul : invCand * (1 + nilMat) = 1 := by
    have hRewrite :
        invCand * (1 + nilMat) =
          (∑ step ∈ Finset.range n, (-nilMat) ^ step) -
            (∑ step ∈ Finset.range n, (-nilMat) ^ (step + 1)) := by
      have hDist : invCand * (1 + nilMat) = invCand - invCand * (-nilMat) := by
        simp only [mul_add, mul_one, mul_neg, sub_neg_eq_add]
      rw [hDist]
      congr 1
      dsimp [invCand]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun step _ => ?_
      rw [pow_succ]
    rw [hRewrite]
    have hTele := Finset.sum_range_sub' (fun step => (-nilMat) ^ step) n
    rw [← Finset.sum_sub_distrib, hTele, pow_zero, hNegPow, sub_zero]
  have hUnit : IsUnit (1 + nilMat) := by
    rw [isUnit_iff_exists]
    exact ⟨invCand, hLeftMul, hRightMul⟩
  refine ⟨hUnit, ?_⟩
  have hMulInv : (1 + nilMat) * (1 + nilMat)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hUnit
  have hInvMul : (1 + nilMat)⁻¹ * (1 + nilMat) = 1 := nonsing_inv_mul_of_isUnit hUnit
  have hSubEqLeft : (1 + nilMat)⁻¹ - 1 = (-nilMat) * (1 + nilMat)⁻¹ := by
    rw [add_mul, one_mul] at hMulInv
    have hSub := congrArg (· - 1) hMulInv
    have hZero : (1 + nilMat)⁻¹ + nilMat * (1 + nilMat)⁻¹ - 1 = 0 := by
      simpa using hSub
    calc
      (1 + nilMat)⁻¹ - 1 = -(nilMat * (1 + nilMat)⁻¹) := by
        have hRearr : ((1 + nilMat)⁻¹ - 1) + nilMat * (1 + nilMat)⁻¹ = 0 := by
          rw [← hZero]; abel
        exact eq_neg_of_add_eq_zero_left hRearr
      _ = (-nilMat) * (1 + nilMat)⁻¹ := by rw [neg_mul]
  have hSubEqRight : (1 + nilMat)⁻¹ - 1 = (1 + nilMat)⁻¹ * (-nilMat) := by
    rw [mul_add, mul_one] at hInvMul
    have hSub := congrArg (· - 1) hInvMul
    have hZero : (1 + nilMat)⁻¹ + (1 + nilMat)⁻¹ * nilMat - 1 = 0 := by
      simpa using hSub
    calc
      (1 + nilMat)⁻¹ - 1 = -((1 + nilMat)⁻¹ * nilMat) := by
        have hRearr : ((1 + nilMat)⁻¹ - 1) + (1 + nilMat)⁻¹ * nilMat = 0 := by
          rw [← hZero]; abel
        exact eq_neg_of_add_eq_zero_left hRearr
      _ = (1 + nilMat)⁻¹ * (-nilMat) := by rw [mul_neg]
  have hComm : Commute (-nilMat) (1 + nilMat)⁻¹ := by
    change (-nilMat) * (1 + nilMat)⁻¹ = (1 + nilMat)⁻¹ * (-nilMat)
    rw [← hSubEqLeft, hSubEqRight]
  rw [hSubEqLeft, hComm.mul_pow, hNegPow, zero_mul]

/-- Nilpotent iteration: if `V = L * V * R` and `L ^ n = 0`, then `V = 0`. -/
lemma eq_zero_of_eq_mul_mul_of_pow_zero {F : Type*} [Ring F] {n : ℕ}
    {target leftOp rightOp : Matrix (Fin n) (Fin n) F}
    (hFix : target = leftOp * target * rightOp) (hPow : leftOp ^ n = 0) :
    target = 0 := by
  have hIter : ∀ steps : ℕ, target = leftOp ^ steps * target * rightOp ^ steps := by
    intro steps
    induction steps with
    | zero => simp
    | succ prev ih =>
        calc
          target = leftOp * target * rightOp := hFix
          _ = leftOp * (leftOp ^ prev * target * rightOp ^ prev) * rightOp := by rw [← ih]
          _ = (leftOp * leftOp ^ prev) * target * (rightOp ^ prev * rightOp) := by
                simp [Matrix.mul_assoc]
          _ = leftOp ^ (prev + 1) * target * rightOp ^ (prev + 1) := by
                rw [pow_succ', pow_succ]
  rw [hIter n, hPow, zero_mul, zero_mul]

end NonScalarAndNilpotent

section SubcaseInvertible

/-- Build a basis of `Fin n → F` placing `seed` at index `0` and `img` at index `n - 1`, given
that `seed` and `img` are linearly independent. -/
private lemma exists_basis_first_last_of_pair {F : Type*} [Field F] {n : ℕ}
    {seed img : Fin n → F}
    (hIndep : LinearIndependent F (fun flag : Bool => if flag then seed else img)) :
    ∃ (hTwo : 2 ≤ n) (basis : Module.Basis (Fin n) F (Fin n → F)),
      basis ⟨0, by omega⟩ = seed ∧ basis ⟨n - 1, by omega⟩ = img := by
  classical
  let pairFn : Bool → (Fin n → F) := fun flag => if flag then seed else img
  let pairSpan : Submodule F (Fin n → F) := Submodule.span F (Set.range pairFn)
  have hPairDim : Module.finrank F pairSpan = 2 := by
    simpa [pairSpan, Fintype.card_bool] using finrank_span_eq_card hIndep
  have hTwo : 2 ≤ n := by
    have hLe : Module.finrank F pairSpan ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le pairSpan
    omega
  rcases Submodule.exists_isCompl pairSpan with ⟨complSub, hCompl⟩
  have hComplDim : Module.finrank F complSub = n - 2 := by
    have hAdd := finrank_add_eq_of_isCompl hCompl
    omega
  let complBasis := Module.finBasis F complSub
  let rawVec : Bool ⊕ Fin (Module.finrank F complSub) → (Fin n → F)
    | Sum.inl flag => pairFn flag
    | Sum.inr idx => (complBasis idx : Fin n → F)
  have hRawIndep : LinearIndependent F rawVec := by
    rw [Fintype.linearIndependent_iff]
    intro coeffs hSum
    rw [Fintype.sum_sum_type] at hSum
    have hLeftMem : (∑ flag : Bool, coeffs (Sum.inl flag) • pairFn flag) ∈ pairSpan :=
      Submodule.sum_mem _ fun flag _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨flag, rfl⟩)
    have hRightMem :
        (∑ idx : Fin (Module.finrank F complSub),
          coeffs (Sum.inr idx) • (complBasis idx : Fin n → F)) ∈ complSub :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (complBasis idx).2
    have hLeftZero : (∑ flag : Bool, coeffs (Sum.inl flag) • pairFn flag) = 0 := by
      have hNeg := eq_neg_of_add_eq_zero_left hSum
      have hInInf : (∑ flag : Bool, coeffs (Sum.inl flag) • pairFn flag) ∈ pairSpan ⊓ complSub :=
        ⟨hLeftMem, hNeg ▸ Submodule.neg_mem _ hRightMem⟩
      rw [hCompl.inf_eq_bot] at hInInf
      exact hInInf
    have hRightZero :
        (∑ idx : Fin (Module.finrank F complSub),
          coeffs (Sum.inr idx) • (complBasis idx : Fin n → F)) = 0 := by
      rw [hLeftZero, zero_add] at hSum
      exact hSum
    have hLeftCoeffs := (Fintype.linearIndependent_iff.mp hIndep) (fun flag => coeffs (Sum.inl flag)) hLeftZero
    have hRightCoeffs : ∀ idx : Fin (Module.finrank F complSub), coeffs (Sum.inr idx) = 0 := by
      have hSubZero :
          (∑ idx : Fin (Module.finrank F complSub), coeffs (Sum.inr idx) • complBasis idx) = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finsetSum] using hRightZero
      exact (Fintype.linearIndependent_iff.mp complBasis.linearIndependent) _ hSubZero
    intro idx
    cases idx with
    | inl flag => exact hLeftCoeffs flag
    | inr pos => exact hRightCoeffs pos
  have hRawSpan : ⊤ ≤ Submodule.span F (Set.range rawVec) := by
    rw [← hCompl.sup_eq_top]
    refine sup_le ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro vec ⟨flag, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl flag, rfl⟩
    · intro vec hVec
      have hExp := (complBasis.sum_repr ⟨vec, hVec⟩).symm
      have hCoe := congrArg Subtype.val hExp
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hCoe
      rw [hCoe]
      refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨Sum.inr idx, rfl⟩
  let sumBasis : Module.Basis (Bool ⊕ Fin (Module.finrank F complSub)) F (Fin n → F) :=
    Module.Basis.mk hRawIndep hRawSpan
  let toFin : Bool ⊕ Fin (Module.finrank F complSub) → Fin n
    | Sum.inl true => ⟨0, by omega⟩
    | Sum.inl false => ⟨n - 1, by omega⟩
    | Sum.inr idx => ⟨idx.val + 1, by omega⟩
  let fromFin : Fin n → Bool ⊕ Fin (Module.finrank F complSub) := fun idx =>
    if hZero : idx.val = 0 then Sum.inl true
    else if hLast : idx.val = n - 1 then Sum.inl false
    else Sum.inr ⟨idx.val - 1, by omega⟩
  have hLeftInv : Function.LeftInverse fromFin toFin := by
    intro idx
    cases idx with
    | inl flag =>
        cases flag
        · have hNeZero : n - 1 ≠ 0 := by omega
          simp [toFin, fromFin, hNeZero]
        · simp [toFin, fromFin]
    | inr pos =>
        have hNotLast : pos.val + 1 ≠ n - 1 := by omega
        simp [toFin, fromFin, hNotLast]
  have hRightInv : Function.RightInverse fromFin toFin := by
    intro idx
    dsimp [fromFin]
    split_ifs with hZero hLast
    · ext; dsimp [toFin]; omega
    · ext; dsimp [toFin]; omega
    · ext; dsimp [toFin]; omega
  let idxEquiv : (Bool ⊕ Fin (Module.finrank F complSub)) ≃ Fin n :=
    ⟨toFin, fromFin, hLeftInv, hRightInv⟩
  let basis : Module.Basis (Fin n) F (Fin n → F) := sumBasis.reindex idxEquiv
  refine ⟨hTwo, basis, ?_, ?_⟩
  · have hSymm : idxEquiv.symm ⟨0, by omega⟩ = Sum.inl true := by
      simp [idxEquiv, fromFin]
    simp [basis, Module.Basis.reindex_apply, hSymm, sumBasis, rawVec, pairFn]
  · have hSymm : idxEquiv.symm ⟨n - 1, by omega⟩ = Sum.inl false := by
      have hNeZero : n - 1 ≠ 0 := by omega
      simp [idxEquiv, fromFin, hNeZero]
    simp [basis, Module.Basis.reindex_apply, hSymm, sumBasis, rawVec, pairFn]

/-- **Subcase A**: when `leftCoeff` is invertible and `leftCoeff ≠ rightCoeff`, there exists an
invertible matrix `X` whose trace-adjoint `V ↦ V * A * X - X * V * B` is injective. -/
theorem exists_unit_adjoint_injective_of_isUnit_left {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F}
    (hLeftUnit : IsUnit leftCoeff) (hNe : leftCoeff ≠ rightCoeff) :
    ∃ xMat : Matrix (Fin n) (Fin n) F,
      IsUnit xMat ∧
      ∀ dualMat : Matrix (Fin n) (Fin n) F,
        dualMat * leftCoeff * xMat = xMat * dualMat * rightCoeff → dualMat = 0 := by
  let invLeft : Matrix (Fin n) (Fin n) F := leftCoeff⁻¹
  have hInvLeftUnit : IsUnit invLeft := isUnit_nonsing_inv_of_isUnit hLeftUnit
  let rightNorm : Matrix (Fin n) (Fin n) F := invLeft * rightCoeff
  let diffMat : Matrix (Fin n) (Fin n) F := rightNorm - 1
  have hDiffNe : diffMat ≠ 0 := by
    intro hZero
    have hRightNormOne : rightNorm = 1 := sub_eq_zero.mp hZero
    apply hNe
    calc
      leftCoeff = leftCoeff * 1 := (Matrix.mul_one leftCoeff).symm
      _ = leftCoeff * (leftCoeff⁻¹ * rightCoeff) := by rw [← hRightNormOne]
      _ = rightCoeff := by
            rw [← Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hLeftUnit, Matrix.one_mul]
  suffices hNorm :
      ∃ equivX : Matrix (Fin n) (Fin n) F,
        IsUnit equivX ∧
        ∀ dualMat : Matrix (Fin n) (Fin n) F,
          dualMat * (1 : Matrix (Fin n) (Fin n) F) * equivX =
            equivX * dualMat * (1 + diffMat) → dualMat = 0 by
    rcases hNorm with ⟨equivX, hEquivXUnit, hAdjNorm⟩
    apply adjoint_injective_of_strict_equiv hInvLeftUnit isUnit_one hEquivXUnit
    intro dualMat hEq
    apply hAdjNorm dualMat
    have hLeftEq : invLeft * leftCoeff * 1 = 1 := by
      rw [Matrix.mul_one, nonsing_inv_mul_of_isUnit hLeftUnit]
    have hRightEq : invLeft * rightCoeff * 1 = 1 + diffMat := by
      simp [diffMat, rightNorm]
    rwa [hLeftEq, hRightEq] at hEq
  by_cases hDiffUnit : IsUnit diffMat
  · refine ⟨1, isUnit_one, ?_⟩
    intro dualMat hEq
    have hMulZero : dualMat * diffMat = 0 := by
      simp only [Matrix.mul_one, Matrix.one_mul, mul_add] at hEq
      have hSub := congrArg (· - dualMat) hEq
      simpa using hSub.symm
    exact mul_right_cancel_of_isUnit hDiffUnit (by simpa using hMulZero)
  · have hNotScalar : ∀ scalar : F, diffMat ≠ scalar • (1 : Matrix (Fin n) (Fin n) F) := by
      intro scalar hEq
      by_cases hSc : scalar = 0
      · apply hDiffNe
        rw [hEq, hSc, zero_smul]
      · apply hDiffUnit
        rw [hEq, isUnit_iff_exists]
        refine ⟨scalar⁻¹ • 1, ?_, ?_⟩
        · simp [smul_smul, inv_mul_cancel₀ hSc]
        · simp [smul_smul, mul_inv_cancel₀ hSc]
    rcases exists_linearIndependent_pair_of_not_scalar diffMat hNotScalar with ⟨seed, hPairIndep⟩
    rcases exists_basis_first_last_of_pair hPairIndep with ⟨hTwo, conjBasis, hFirst, hLast⟩
    let conjMat : Matrix (Fin n) (Fin n) F := basisCoordMatrix conjBasis
    have hConjUnit : IsUnit conjMat := isUnit_basisCoordMatrix conjBasis
    have hConjInvUnit : IsUnit conjMat⁻¹ := isUnit_nonsing_inv_of_isUnit hConjUnit
    let conjDiff : Matrix (Fin n) (Fin n) F := conjMat * diffMat * conjMat⁻¹
    have hColZero : ∀ row : Fin n,
        conjDiff row ⟨0, by omega⟩ = if row.val = n - 1 then 1 else 0 := by
      intro row
      have hInvSingle : conjMat⁻¹ *ᵥ Pi.single (⟨0, by omega⟩ : Fin n) (1 : F) = seed := by
        have hFwd : conjMat *ᵥ seed = Pi.single (⟨0, by omega⟩ : Fin n) (1 : F) := by
          rw [← hFirst, basisCoordMatrix_mulVec, conjBasis.repr_self]
          ext pos
          simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
        rw [← hFwd, Matrix.mulVec_mulVec, nonsing_inv_mul_of_isUnit hConjUnit, Matrix.one_mulVec]
      have hMulCol :
          conjDiff *ᵥ Pi.single (⟨0, by omega⟩ : Fin n) (1 : F) =
            Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : F) := by
        calc
          conjDiff *ᵥ Pi.single (⟨0, by omega⟩ : Fin n) (1 : F)
              = (conjMat * diffMat) *ᵥ (conjMat⁻¹ *ᵥ Pi.single (⟨0, by omega⟩ : Fin n) 1) := by
                rw [← Matrix.mulVec_mulVec]
          _ = conjMat *ᵥ (diffMat *ᵥ (conjMat⁻¹ *ᵥ Pi.single (⟨0, by omega⟩ : Fin n) 1)) := by
                rw [← Matrix.mulVec_mulVec]
          _ = conjMat *ᵥ (diffMat *ᵥ seed) := by rw [hInvSingle]
          _ = conjMat *ᵥ conjBasis ⟨n - 1, by omega⟩ := by rw [hLast]
          _ = conjBasis.repr (conjBasis ⟨n - 1, by omega⟩) := basisCoordMatrix_mulVec conjBasis _
          _ = Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : F) := by
                rw [conjBasis.repr_self]
                ext pos
                simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      have hAtRow := congrFun hMulCol row
      have hLhs : (conjDiff *ᵥ Pi.single (⟨0, by omega⟩ : Fin n) (1 : F)) row =
          conjDiff row ⟨0, by omega⟩ := by
        simp [Matrix.mulVec_single]
      rw [hLhs] at hAtRow
      rw [hAtRow, Pi.single_apply]
      by_cases hVal : row.val = n - 1
      · have hEq : row = ⟨n - 1, by omega⟩ := Fin.ext hVal
        simp [hEq]
      · have hNeRow : row ≠ ⟨n - 1, by omega⟩ := fun h => hVal (congrArg Fin.val h)
        simp [hNeRow, hVal]
    let nilMat : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun row col =>
        if col.val = row.val + 1 then conjDiff row col - 1
        else if row.val + 1 < col.val then conjDiff row col
        else 0
    have hNilStrict : ∀ row col : Fin n, col.val ≤ row.val → nilMat row col = 0 := by
      intro row col hLe
      have hNe : col.val ≠ row.val + 1 := by omega
      have hNotLt : ¬ row.val + 1 < col.val := by omega
      simp [nilMat, hNe, hNotLt]
    have hNilPow : nilMat ^ n = 0 := strictlyUpperTriangular_pow_eq_zero nilMat hNilStrict
    rcases isUnit_one_add_and_inv_sub_one_pow_zero nilMat hNilPow with ⟨hUnitX, hInvSubPow⟩
    let conjX : Matrix (Fin n) (Fin n) F := 1 + nilMat
    let remMat : Matrix (Fin n) (Fin n) F := conjDiff - nilMat
    have hRemUnit : IsUnit remMat := by
      apply isUnit_of_mulVec_injective
      intro vec hZero
      have hPosZero : ∀ step : ℕ, ∀ col : Fin n, 1 ≤ col.val → col.val ≤ step → vec col = 0 := by
        intro step
        induction step with
        | zero =>
            intro col hGe hLe
            omega
        | succ prev ih =>
            intro col hGe hLe
            by_cases hOld : col.val ≤ prev
            · exact ih col hGe hOld
            · have hColEq : col.val = prev + 1 := by omega
              let prevRow : Fin n := ⟨prev, by omega⟩
              have hRowAt := congrFun hZero prevRow
              have hSum : (remMat *ᵥ vec) prevRow = vec col := by
                rw [Matrix.mulVec, dotProduct]
                rw [Finset.sum_eq_single col]
                · have hSuper : remMat prevRow col = 1 := by
                    have hCond : col.val = prevRow.val + 1 := hColEq
                    simp [remMat, nilMat, hCond]
                  rw [hSuper, one_mul]
                · intro idx _ hNe
                  by_cases hIdxZero : idx.val = 0
                  · have hIdxEq : idx = ⟨0, by omega⟩ := Fin.ext hIdxZero
                    rw [hIdxEq]
                    have hNotLast : prevRow.val ≠ n - 1 := by dsimp [prevRow]; omega
                    have hRemZero : remMat prevRow ⟨0, by omega⟩ = 0 := by
                      have hNilZ : nilMat prevRow ⟨0, by omega⟩ = 0 :=
                        hNilStrict prevRow ⟨0, by omega⟩ (by omega)
                      simp [remMat, hColZero prevRow, hNotLast, hNilZ]
                    rw [hRemZero, zero_mul]
                  · by_cases hIdxLe : idx.val ≤ prev
                    · rw [ih idx (by omega) hIdxLe, mul_zero]
                    · have hIdxGt : prevRow.val + 1 < idx.val := by
                        have hNeVal : idx.val ≠ col.val := fun h => hNe (Fin.ext h)
                        dsimp [prevRow]
                        omega
                      have hNotEq : idx.val ≠ prevRow.val + 1 := by omega
                      have hRemZero : remMat prevRow idx = 0 := by
                        simp [remMat, nilMat, hNotEq, hIdxGt]
                      rw [hRemZero, zero_mul]
                · intro hMem
                  exact absurd (Finset.mem_univ _) hMem
              rw [hSum] at hRowAt
              exact hRowAt
      have hTailZero : ∀ col : Fin n, 1 ≤ col.val → vec col = 0 :=
        fun col hGe => hPosZero n col hGe (by omega)
      have hZeroCoord : vec ⟨0, by omega⟩ = 0 := by
        let lastRow : Fin n := ⟨n - 1, by omega⟩
        have hLastAt := congrFun hZero lastRow
        have hSum : (remMat *ᵥ vec) lastRow = vec ⟨0, by omega⟩ := by
          rw [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · have hNilZ : nilMat lastRow ⟨0, by omega⟩ = 0 :=
              hNilStrict lastRow ⟨0, by omega⟩ (by dsimp [lastRow]; omega)
            have hEntry : remMat lastRow ⟨0, by omega⟩ = 1 := by
              simp [remMat, hColZero lastRow, lastRow, hNilZ]
            rw [hEntry, one_mul]
          · intro idx _ hNe
            have hPos : 1 ≤ idx.val := by
              have hNeZero : idx.val ≠ 0 := fun h => hNe (Fin.ext h)
              omega
            rw [hTailZero idx hPos, mul_zero]
          · intro hMem
            exact absurd (Finset.mem_univ _) hMem
        rw [hSum] at hLastAt
        exact hLastAt
      ext idx
      by_cases hIdxZero : idx.val = 0
      · have hEq : idx = ⟨0, by omega⟩ := Fin.ext hIdxZero
        rw [hEq]
        exact hZeroCoord
      · exact hTailZero idx (by omega)
    apply adjoint_injective_of_strict_equiv hConjUnit hConjInvUnit hUnitX
    intro dualMat hEq
    have hLeftSimp : conjMat * (1 : Matrix (Fin n) (Fin n) F) * conjMat⁻¹ = 1 := by
      rw [Matrix.mul_one, mul_nonsing_inv_of_isUnit hConjUnit]
    have hRightSimp : conjMat * (1 + diffMat) * conjMat⁻¹ = 1 + conjDiff := by
      simp [conjDiff, mul_add, add_mul, mul_nonsing_inv_of_isUnit hConjUnit]
    rw [hLeftSimp, hRightSimp, Matrix.mul_one] at hEq
    have hInvMul : conjX⁻¹ * dualMat * conjX = dualMat * (1 + conjDiff) := by
      have hLeft := congrArg (conjX⁻¹ * ·) hEq
      have hRhs : conjX⁻¹ * (conjX * dualMat * (1 + conjDiff)) = dualMat * (1 + conjDiff) := by
        simp only [← Matrix.mul_assoc]
        change (1 + nilMat)⁻¹ * (1 + nilMat) * dualMat * (1 + conjDiff) = _
        rw [nonsing_inv_mul_of_isUnit hUnitX, Matrix.one_mul]
      have hLhs : conjX⁻¹ * (dualMat * conjX) = conjX⁻¹ * dualMat * conjX :=
        (Matrix.mul_assoc _ _ _).symm
      rw [← hLhs, hLeft, hRhs]
    have hDiffEq : (conjX⁻¹ - 1) * dualMat * conjX = dualMat * remMat := by
      calc
        (conjX⁻¹ - 1) * dualMat * conjX
            = conjX⁻¹ * dualMat * conjX - dualMat * conjX := by
              simp only [sub_mul, Matrix.one_mul]
        _ = dualMat * (1 + conjDiff) - dualMat * (1 + nilMat) := by
              rw [hInvMul]
        _ = dualMat * remMat := by
              simp only [remMat, mul_add, mul_sub, Matrix.mul_one]
              abel
    have hFix : dualMat = (conjX⁻¹ - 1) * dualMat * (conjX * remMat⁻¹) := by
      have hMul := congrArg (· * remMat⁻¹) hDiffEq
      have hRhs : dualMat * remMat * remMat⁻¹ = dualMat := by
        rw [Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hRemUnit, Matrix.mul_one]
      have hLhs : (conjX⁻¹ - 1) * dualMat * conjX * remMat⁻¹ =
          (conjX⁻¹ - 1) * dualMat * (conjX * remMat⁻¹) :=
        Matrix.mul_assoc _ _ _
      rw [hLhs, hRhs] at hMul
      exact hMul.symm
    exact eq_zero_of_eq_mul_mul_of_pow_zero hFix hInvSubPow

/-- **Subcase B**: when `rightCoeff` is invertible and `leftCoeff ≠ rightCoeff`, there exists an
invertible matrix `X` whose trace-adjoint `V ↦ V * A * X - X * V * B` is injective. -/
theorem exists_unit_adjoint_injective_of_isUnit_right {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F}
    (hRightUnit : IsUnit rightCoeff) (hNe : leftCoeff ≠ rightCoeff) :
    ∃ xMat : Matrix (Fin n) (Fin n) F,
      IsUnit xMat ∧
      ∀ dualMat : Matrix (Fin n) (Fin n) F,
        dualMat * leftCoeff * xMat = xMat * dualMat * rightCoeff → dualMat = 0 := by
  rcases exists_unit_adjoint_injective_of_isUnit_left hRightUnit hNe.symm with
    ⟨swapX, hSwapUnit, hSwapAdj⟩
  refine ⟨swapX⁻¹, isUnit_nonsing_inv_of_isUnit hSwapUnit, ?_⟩
  intro dualMat hEq
  apply hSwapAdj dualMat
  have hStep := congrArg (fun m => swapX * m * swapX) hEq
  have hLhs : swapX * (dualMat * leftCoeff * swapX⁻¹) * swapX = swapX * dualMat * leftCoeff := by
    simp only [Matrix.mul_assoc, nonsing_inv_mul_of_isUnit hSwapUnit, Matrix.mul_one]
  have hRhs : swapX * (swapX⁻¹ * dualMat * rightCoeff) * swapX = dualMat * rightCoeff * swapX := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc swapX swapX⁻¹, mul_nonsing_inv_of_isUnit hSwapUnit, Matrix.one_mul]
  rw [hLhs, hRhs] at hStep
  exact hStep.symm

end SubcaseInvertible

section SubcaseSingularPair

/-- Concatenate bases of three subspaces `leftSub`, `midSub`, `rightSub` that form an internal
direct sum of `Fin n → F`. -/
private lemma exists_three_part_basis {F : Type*} [Field F] {n : ℕ}
    {leftSub midSub rightSub : Submodule F (Fin n → F)}
    (hSpan : leftSub ⊔ midSub ⊔ rightSub = ⊤)
    (hLeftMid : leftSub ⊓ midSub = ⊥)
    (hLeftMidRight : (leftSub ⊔ midSub) ⊓ rightSub = ⊥) :
    ∃ (_ : Module.finrank F leftSub + Module.finrank F midSub + Module.finrank F rightSub = n)
      (basis : Module.Basis (Fin n) F (Fin n → F)),
      (∀ idx : Fin n, idx.val < Module.finrank F leftSub → basis idx ∈ leftSub) ∧
      (∀ idx : Fin n, Module.finrank F leftSub ≤ idx.val →
        idx.val < Module.finrank F leftSub + Module.finrank F midSub → basis idx ∈ midSub) ∧
      (∀ idx : Fin n, Module.finrank F leftSub + Module.finrank F midSub ≤ idx.val →
        basis idx ∈ rightSub) := by
  classical
  have hComplOuter : IsCompl (leftSub ⊔ midSub) rightSub :=
    ⟨disjoint_iff.mpr hLeftMidRight, codisjoint_iff.mpr hSpan⟩
  have hOuterDim : Module.finrank F ↥(leftSub ⊔ midSub) + Module.finrank F rightSub = n :=
    finrank_add_eq_of_isCompl hComplOuter
  have hInnerDim : Module.finrank F leftSub + Module.finrank F midSub =
      Module.finrank F ↥(leftSub ⊔ midSub) := by
    have hAdd := Submodule.finrank_sup_add_finrank_inf_eq leftSub midSub
    rw [hLeftMid, finrank_bot, add_zero] at hAdd
    exact hAdd.symm
  have hSum : Module.finrank F leftSub + Module.finrank F midSub + Module.finrank F rightSub = n := by
    omega
  let leftDim := Module.finrank F leftSub
  let midDim := Module.finrank F midSub
  let rightDim := Module.finrank F rightSub
  let leftBasis := Module.finBasis F leftSub
  let midBasis := Module.finBasis F midSub
  let rightBasis := Module.finBasis F rightSub
  let rawVec : (Fin leftDim ⊕ Fin midDim) ⊕ Fin rightDim → (Fin n → F)
    | Sum.inl (Sum.inl idx) => (leftBasis idx : Fin n → F)
    | Sum.inl (Sum.inr idx) => (midBasis idx : Fin n → F)
    | Sum.inr idx => (rightBasis idx : Fin n → F)
  have hRawIndep : LinearIndependent F rawVec := by
    rw [Fintype.linearIndependent_iff]
    intro coeffs hSumZero
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hSumZero
    let leftSum : Fin n → F :=
      ∑ idx : Fin leftDim, coeffs (Sum.inl (Sum.inl idx)) • (leftBasis idx : Fin n → F)
    let midSum : Fin n → F :=
      ∑ idx : Fin midDim, coeffs (Sum.inl (Sum.inr idx)) • (midBasis idx : Fin n → F)
    let rightSum : Fin n → F :=
      ∑ idx : Fin rightDim, coeffs (Sum.inr idx) • (rightBasis idx : Fin n → F)
    have hLeftMem : leftSum ∈ leftSub :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (leftBasis idx).2
    have hMidMem : midSum ∈ midSub :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (midBasis idx).2
    have hRightMem : rightSum ∈ rightSub :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (rightBasis idx).2
    have hEqSum : (leftSum + midSum) + rightSum = 0 := hSumZero
    have hRightZero : rightSum = 0 := by
      have hNeg := eq_neg_of_add_eq_zero_right hEqSum
      have hInInf : rightSum ∈ (leftSub ⊔ midSub) ⊓ rightSub :=
        ⟨hNeg ▸ Submodule.neg_mem _ (Submodule.add_mem_sup hLeftMem hMidMem), hRightMem⟩
      rw [hLeftMidRight] at hInInf
      exact hInInf
    have hLeftMidZero : leftSum + midSum = 0 := by
      rw [hRightZero, add_zero] at hEqSum
      exact hEqSum
    have hLeftZero : leftSum = 0 := by
      have hNeg := eq_neg_of_add_eq_zero_left hLeftMidZero
      have hInInf : leftSum ∈ leftSub ⊓ midSub :=
        ⟨hLeftMem, hNeg ▸ Submodule.neg_mem _ hMidMem⟩
      rw [hLeftMid] at hInInf
      exact hInInf
    have hMidZero : midSum = 0 := by
      rw [hLeftZero, zero_add] at hLeftMidZero
      exact hLeftMidZero
    have hLeftCoeffs : ∀ idx : Fin leftDim, coeffs (Sum.inl (Sum.inl idx)) = 0 := by
      have hSub : (∑ idx : Fin leftDim, coeffs (Sum.inl (Sum.inl idx)) • leftBasis idx) = 0 := by
        apply Subtype.ext
        simpa [leftSum, AddSubmonoidClass.coe_finsetSum] using hLeftZero
      exact (Fintype.linearIndependent_iff.mp leftBasis.linearIndependent) _ hSub
    have hMidCoeffs : ∀ idx : Fin midDim, coeffs (Sum.inl (Sum.inr idx)) = 0 := by
      have hSub : (∑ idx : Fin midDim, coeffs (Sum.inl (Sum.inr idx)) • midBasis idx) = 0 := by
        apply Subtype.ext
        simpa [midSum, AddSubmonoidClass.coe_finsetSum] using hMidZero
      exact (Fintype.linearIndependent_iff.mp midBasis.linearIndependent) _ hSub
    have hRightCoeffs : ∀ idx : Fin rightDim, coeffs (Sum.inr idx) = 0 := by
      have hSub : (∑ idx : Fin rightDim, coeffs (Sum.inr idx) • rightBasis idx) = 0 := by
        apply Subtype.ext
        simpa [rightSum, AddSubmonoidClass.coe_finsetSum] using hRightZero
      exact (Fintype.linearIndependent_iff.mp rightBasis.linearIndependent) _ hSub
    intro idx
    cases idx with
    | inl inner =>
        cases inner with
        | inl leftIdx => exact hLeftCoeffs leftIdx
        | inr midIdx => exact hMidCoeffs midIdx
    | inr rightIdx => exact hRightCoeffs rightIdx
  have hRawSpan : ⊤ ≤ Submodule.span F (Set.range rawVec) := by
    rw [← hSpan]
    refine sup_le (sup_le ?_ ?_) ?_
    · intro vec hVec
      have hExp := (leftBasis.sum_repr ⟨vec, hVec⟩).symm
      have hCoe := congrArg Subtype.val hExp
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hCoe
      rw [hCoe]
      exact Submodule.sum_mem _ fun idx _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inl idx), rfl⟩)
    · intro vec hVec
      have hExp := (midBasis.sum_repr ⟨vec, hVec⟩).symm
      have hCoe := congrArg Subtype.val hExp
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hCoe
      rw [hCoe]
      exact Submodule.sum_mem _ fun idx _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inr idx), rfl⟩)
    · intro vec hVec
      have hExp := (rightBasis.sum_repr ⟨vec, hVec⟩).symm
      have hCoe := congrArg Subtype.val hExp
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hCoe
      rw [hCoe]
      exact Submodule.sum_mem _ fun idx _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr idx, rfl⟩)
  let sumEquiv : ((Fin leftDim ⊕ Fin midDim) ⊕ Fin rightDim) ≃ Fin n :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin rightDim))).trans finSumFinEquiv).trans
      (finCongr hSum)
  let sumBasis : Module.Basis ((Fin leftDim ⊕ Fin midDim) ⊕ Fin rightDim) F (Fin n → F) :=
    Module.Basis.mk hRawIndep hRawSpan
  let basis : Module.Basis (Fin n) F (Fin n → F) := sumBasis.reindex sumEquiv
  refine ⟨hSum, basis, ?_, ?_, ?_⟩
  · intro idx hLt
    have hSymm : sumEquiv.symm idx = Sum.inl (Sum.inl ⟨idx.val, hLt⟩) := by
      apply sumEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [sumEquiv]
    simp [basis, Module.Basis.reindex_apply, hSymm, sumBasis, rawVec]
  · intro idx hGe hLt
    have hSubLt : idx.val - leftDim < midDim := by omega
    have hSymm : sumEquiv.symm idx = Sum.inl (Sum.inr ⟨idx.val - leftDim, hSubLt⟩) := by
      apply sumEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp only [sumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_natAdd]
      omega
    simp [basis, Module.Basis.reindex_apply, hSymm, sumBasis, rawVec]
  · intro idx hGe
    have hSubLt : idx.val - (leftDim + midDim) < rightDim := by omega
    have hSymm : sumEquiv.symm idx = Sum.inr ⟨idx.val - (leftDim + midDim), hSubLt⟩ := by
      apply sumEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp only [sumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      omega
    simp [basis, Module.Basis.reindex_apply, hSymm, sumBasis, rawVec]

/-- Stage 1 of Subcase C: reduce a singular full-span pair `(A, B)` by strict pencil equivalence
`(P, Q)` to normal form where `P * B * Q = diag(0_{leftDim}, 1)` and `P * A * Q` has column space
spanned by the first `leftRank` standard basis vectors (`1 ≤ leftDim ≤ leftRank < n`). -/
private lemma exists_singular_pair_normal_form {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F}
    (hLeftSing : ¬ IsUnit leftCoeff) (hRightSing : ¬ IsUnit rightCoeff)
    (hSpanTop : colSpace leftCoeff ⊔ colSpace rightCoeff = ⊤) :
    ∃ (rowUnit colUnit : Matrix (Fin n) (Fin n) F) (leftDim leftRank : ℕ),
      IsUnit rowUnit ∧ IsUnit colUnit ∧
      1 ≤ leftDim ∧ leftDim ≤ leftRank ∧ leftRank < n ∧
      (∀ col : Fin n, (rowUnit * rightCoeff * colUnit).col col =
        if leftDim ≤ col.val then Pi.single col (1 : F) else 0) ∧
      (∀ row col : Fin n, leftRank ≤ row.val → (rowUnit * leftCoeff * colUnit) row col = 0) ∧
      (∀ idx : Fin n, idx.val < leftRank →
        Pi.single idx (1 : F) ∈ colSpace (rowUnit * leftCoeff * colUnit)) := by
  classical
  let colLeft : Submodule F (Fin n → F) := colSpace leftCoeff
  let colRight : Submodule F (Fin n → F) := colSpace rightCoeff
  let midSub : Submodule F (Fin n → F) := colLeft ⊓ colRight
  rcases Submodule.exists_isCompl (midSub.comap colLeft.subtype) with ⟨leftInner, hLeftInner⟩
  rcases Submodule.exists_isCompl (midSub.comap colRight.subtype) with ⟨rightInner, hRightInner⟩
  let leftSub : Submodule F (Fin n → F) := leftInner.map colLeft.subtype
  let rightSub : Submodule F (Fin n → F) := rightInner.map colRight.subtype
  have hLeftLe : leftSub ≤ colLeft := by
    rintro vec ⟨⟨subVec, hSubMem⟩, _, rfl⟩
    exact hSubMem
  have hRightLe : rightSub ≤ colRight := by
    rintro vec ⟨⟨subVec, hSubMem⟩, _, rfl⟩
    exact hSubMem
  have hLeftMidSup : leftSub ⊔ midSub = colLeft := by
    apply le_antisymm (sup_le hLeftLe inf_le_left)
    intro vec hVec
    have hMemTop : (⟨vec, hVec⟩ : colLeft) ∈ leftInner ⊔ midSub.comap colLeft.subtype := by
      rw [hLeftInner.symm.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hMemTop with ⟨uVec, hU, vVec, hV, hAdd⟩
    have hAddVal : (uVec : Fin n → F) + (vVec : Fin n → F) = vec := congrArg Subtype.val hAdd
    rw [← hAddVal]
    exact Submodule.add_mem_sup ⟨uVec, hU, rfl⟩ hV
  have hLeftMidInf : leftSub ⊓ midSub = ⊥ := by
    rw [eq_bot_iff]
    intro vec hVec
    rcases Submodule.mem_inf.mp hVec with ⟨⟨subVec, hInLeft, rfl⟩, hInMid⟩
    have hInInf : subVec ∈ leftInner ⊓ midSub.comap colLeft.subtype := ⟨hInLeft, hInMid⟩
    rw [hLeftInner.symm.inf_eq_bot] at hInInf
    have hZero : subVec = 0 := hInInf
    simp [hZero]
  have hRightMidSup : midSub ⊔ rightSub = colRight := by
    apply le_antisymm (sup_le inf_le_right hRightLe)
    intro vec hVec
    have hMemTop : (⟨vec, hVec⟩ : colRight) ∈ midSub.comap colRight.subtype ⊔ rightInner := by
      rw [hRightInner.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hMemTop with ⟨uVec, hU, vVec, hV, hAdd⟩
    have hAddVal : (uVec : Fin n → F) + (vVec : Fin n → F) = vec := congrArg Subtype.val hAdd
    rw [← hAddVal]
    exact Submodule.add_mem_sup hU ⟨vVec, hV, rfl⟩
  have hRightMidInf : rightSub ⊓ midSub = ⊥ := by
    rw [eq_bot_iff]
    intro vec hVec
    rcases Submodule.mem_inf.mp hVec with ⟨⟨subVec, hInRight, rfl⟩, hInMid⟩
    have hInInf : subVec ∈ rightInner ⊓ midSub.comap colRight.subtype := ⟨hInRight, hInMid⟩
    rw [hRightInner.symm.inf_eq_bot] at hInInf
    have hZero : subVec = 0 := hInInf
    simp [hZero]
  have hThreeSpan : leftSub ⊔ midSub ⊔ rightSub = ⊤ := by
    rw [← hSpanTop]
    change leftSub ⊔ midSub ⊔ rightSub = colLeft ⊔ colRight
    rw [← hLeftMidSup, ← hRightMidSup]
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right))
        (le_sup_of_le_right le_sup_right)
    · exact sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right))
        (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  have hThreeInf : (leftSub ⊔ midSub) ⊓ rightSub = ⊥ := by
    rw [hLeftMidSup, eq_bot_iff]
    intro vec hVec
    rcases Submodule.mem_inf.mp hVec with ⟨hInLeft, hInRight⟩
    have hInMid : vec ∈ midSub := ⟨hInLeft, hRightLe hInRight⟩
    have hInInf : vec ∈ rightSub ⊓ midSub := ⟨hInRight, hInMid⟩
    rw [hRightMidInf] at hInInf
    exact hInInf
  rcases exists_three_part_basis hThreeSpan hLeftMidInf hThreeInf with
    ⟨hDimSum, rowBasis, hRowLeft, hRowMid, hRowRight⟩
  let leftDim := Module.finrank F leftSub
  let midDim := Module.finrank F midSub
  let rightDim := Module.finrank F rightSub
  let leftRank := leftDim + midDim
  have hColLeftNeTop : colLeft ≠ ⊤ := by
    intro hTop
    apply hLeftSing
    apply isUnit_of_mulVec_injective
    have hSurj : Function.Surjective (Matrix.mulVecLin leftCoeff) :=
      LinearMap.range_eq_top.mp hTop
    have hInj := LinearMap.injective_iff_surjective.mpr hSurj
    intro vec hZero
    exact hInj (by simpa using hZero)
  have hColRightNeTop : colRight ≠ ⊤ := by
    intro hTop
    apply hRightSing
    apply isUnit_of_mulVec_injective
    have hSurj : Function.Surjective (Matrix.mulVecLin rightCoeff) :=
      LinearMap.range_eq_top.mp hTop
    have hInj := LinearMap.injective_iff_surjective.mpr hSurj
    intro vec hZero
    exact hInj (by simpa using hZero)
  have hColLeftDim : Module.finrank F colLeft = leftRank := by
    have hAdd := Submodule.finrank_sup_add_finrank_inf_eq leftSub midSub
    rw [hLeftMidSup, hLeftMidInf, finrank_bot, add_zero] at hAdd
    exact hAdd
  have hColRightDim : Module.finrank F colRight = midDim + rightDim := by
    have hAdd := Submodule.finrank_sup_add_finrank_inf_eq midSub rightSub
    rw [hRightMidSup, inf_comm, hRightMidInf, finrank_bot, add_zero] at hAdd
    exact hAdd
  have hRightDimPos : 1 ≤ rightDim := by
    have hLt : Module.finrank F colLeft < n := by
      have hLe : Module.finrank F colLeft ≤ n := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le colLeft
      rcases lt_or_eq_of_le hLe with hLt | hEq
      · exact hLt
      · exfalso
        exact hColLeftNeTop (Submodule.eq_top_of_finrank_eq
          (by simpa [Module.finrank_fin_fun] using hEq))
    omega
  have hLeftDimPos : 1 ≤ leftDim := by
    have hLt : Module.finrank F colRight < n := by
      have hLe : Module.finrank F colRight ≤ n := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le colRight
      rcases lt_or_eq_of_le hLe with hLt | hEq
      · exact hLt
      · exfalso
        exact hColRightNeTop (Submodule.eq_top_of_finrank_eq
          (by simpa [Module.finrank_fin_fun] using hEq))
    omega
  let rowUnit : Matrix (Fin n) (Fin n) F := basisCoordMatrix rowBasis
  have hRowUnit : IsUnit rowUnit := isUnit_basisCoordMatrix rowBasis
  let rotLeft : Matrix (Fin n) (Fin n) F := rowUnit * leftCoeff
  let rotRight : Matrix (Fin n) (Fin n) F := rowUnit * rightCoeff
  have hReprZeroForLeft : ∀ vec ∈ colLeft, ∀ row : Fin n, leftRank ≤ row.val →
      rowBasis.repr vec row = 0 := by
    intro vec hVec row hRowGe
    have hComplLR : IsCompl colLeft rightSub :=
      ⟨disjoint_iff.mpr (by rwa [← hLeftMidSup]),
       codisjoint_iff.mpr (by rw [← hLeftMidSup]; exact hThreeSpan)⟩
    have hDecomp := (rowBasis.sum_repr vec).symm
    let headSum : Fin n → F :=
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => idx.val < leftRank),
        rowBasis.repr vec idx • rowBasis idx
    let tailSum : Fin n → F :=
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => leftRank ≤ idx.val),
        rowBasis.repr vec idx • rowBasis idx
    have hSplit : vec = headSum + tailSum := by
      rw [hDecomp]
      have hPart :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin n => idx.val < leftRank)
          (fun idx : Fin n => rowBasis.repr vec idx • rowBasis idx)).symm
      rw [hPart]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext idx
      simp [not_lt]
    have hHeadMem : headSum ∈ colLeft := by
      refine Submodule.sum_mem _ fun idx hIdx => Submodule.smul_mem _ _ ?_
      have hLt := (Finset.mem_filter.mp hIdx).2
      by_cases hLeftCase : idx.val < leftDim
      · exact hLeftLe (hRowLeft idx hLeftCase)
      · exact (hRowMid idx (by omega) hLt).1
    have hTailMem : tailSum ∈ rightSub :=
      Submodule.sum_mem _ fun idx hIdx =>
        Submodule.smul_mem _ _ (hRowRight idx (Finset.mem_filter.mp hIdx).2)
    have hTailInCol : tailSum ∈ colLeft := by
      have hSub : tailSum = vec - headSum := by rw [hSplit]; abel
      rw [hSub]
      exact Submodule.sub_mem _ hVec hHeadMem
    have hTailZero : tailSum = 0 := by
      have hInInf : tailSum ∈ colLeft ⊓ rightSub := ⟨hTailInCol, hTailMem⟩
      rw [hComplLR.inf_eq_bot] at hInInf
      exact hInInf
    have hCoeffZero :
        ∀ idx : Fin n, (if leftRank ≤ idx.val then rowBasis.repr vec idx else 0) = 0 := by
      apply (Fintype.linearIndependent_iff.mp rowBasis.linearIndependent)
      simpa [tailSum, Finset.sum_filter, ite_smul, zero_smul] using hTailZero
    simpa [hRowGe] using hCoeffZero row
  have hSingleInRotLeft : ∀ idx : Fin n, idx.val < leftRank →
      Pi.single idx (1 : F) ∈ colSpace rotLeft := by
    intro idx hLt
    have hMem : rowBasis idx ∈ colLeft := by
      by_cases hLeftCase : idx.val < leftDim
      · exact hLeftLe (hRowLeft idx hLeftCase)
      · exact (hRowMid idx (by omega) hLt).1
    rcases hMem with ⟨preVec, hPre⟩
    refine ⟨preVec, ?_⟩
    change (rowUnit * leftCoeff) *ᵥ preVec = Pi.single idx 1
    rw [← Matrix.mulVec_mulVec]
    change rowUnit *ᵥ (leftCoeff.mulVecLin preVec) = Pi.single idx 1
    rw [hPre, basisCoordMatrix_mulVec, rowBasis.repr_self]
    ext pos
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hSingleInRotRight : ∀ idx : Fin n, leftDim ≤ idx.val →
      Pi.single idx (1 : F) ∈ colSpace rotRight := by
    intro idx hGe
    have hMem : rowBasis idx ∈ colRight := by
      by_cases hMidCase : idx.val < leftRank
      · exact (hRowMid idx hGe hMidCase).2
      · exact hRightLe (hRowRight idx (by omega))
    rcases hMem with ⟨preVec, hPre⟩
    refine ⟨preVec, ?_⟩
    change (rowUnit * rightCoeff) *ᵥ preVec = Pi.single idx 1
    rw [← Matrix.mulVec_mulVec]
    change rowUnit *ᵥ (rightCoeff.mulVecLin preVec) = Pi.single idx 1
    rw [hPre, basisCoordMatrix_mulVec, rowBasis.repr_self]
    ext pos
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hKerDim : Module.finrank F (LinearMap.ker (Matrix.mulVecLin rotRight)) = leftDim := by
    have hRankNull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin rotRight)
    have hRangeEq : LinearMap.range (Matrix.mulVecLin rotRight) =
        colRight.map (Matrix.mulVecLin rowUnit) := by
      ext vec
      simp [rotRight, colRight, colSpace, Matrix.mulVec_mulVec]
    have hInjRow : Function.Injective (Matrix.mulVecLin rowUnit) := by
      intro uVec vVec hEq
      have hSub : rowUnit *ᵥ (uVec - vVec) = 0 := by
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.mpr hEq
      exact sub_eq_zero.mp (mulVec_eq_zero_of_isUnit hRowUnit hSub)
    have hMapEquiv : colRight ≃ₗ[F] colRight.map (Matrix.mulVecLin rowUnit) :=
      Submodule.equivMapOfInjective (Matrix.mulVecLin rowUnit) hInjRow colRight
    have hRangeDim : Module.finrank F (LinearMap.range (Matrix.mulVecLin rotRight)) =
        midDim + rightDim := by
      rw [hRangeEq, ← hMapEquiv.finrank_eq, hColRightDim]
    rw [hRangeDim, Module.finrank_fin_fun] at hRankNull
    omega
  let kerBasis := Module.finBasis F (LinearMap.ker (Matrix.mulVecLin rotRight))
  have hPreRight : ∀ col : Fin n, leftDim ≤ col.val →
      ∃ preVec : Fin n → F, rotRight *ᵥ preVec = Pi.single col (1 : F) := by
    intro col hGe
    rcases hSingleInRotRight col hGe with ⟨preVec, hPre⟩
    exact ⟨preVec, hPre⟩
  let colVec : Fin n → (Fin n → F) := fun col =>
    if hGe : leftDim ≤ col.val then
      Classical.choose (hPreRight col hGe)
    else
      (kerBasis ⟨col.val, by omega⟩ : Fin n → F)
  let colUnit : Matrix (Fin n) (Fin n) F := Matrix.of fun row col => colVec col row
  have hColUnitCol : ∀ col : Fin n, colUnit.col col = colVec col := fun _ => rfl
  have hRotRightCol : ∀ col : Fin n,
      rotRight *ᵥ colVec col = if leftDim ≤ col.val then Pi.single col (1 : F) else 0 := by
    intro col
    by_cases hGe : leftDim ≤ col.val
    · simp only [colVec, hGe, ↓reduceDIte, ↓reduceIte]
      exact Classical.choose_spec (hPreRight col hGe)
    · simp only [colVec, hGe, ↓reduceDIte, ↓reduceIte]
      exact (kerBasis ⟨col.val, by omega⟩).2
  have hColUnit : IsUnit colUnit := by
    apply isUnit_of_mulVec_injective
    intro vec hZero
    have hMulRight : rotRight *ᵥ (colUnit *ᵥ vec) = 0 := by
      rw [hZero, Matrix.mulVec_zero]
    have hExpand : colUnit *ᵥ vec = ∑ col : Fin n, vec col • colVec col := by
      ext row
      simp only [Matrix.mulVec, dotProduct, colUnit, Matrix.of_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun col _ => mul_comm _ _
    have hRightExpand :
        rotRight *ᵥ (colUnit *ᵥ vec) =
          ∑ col : Fin n, vec col • (if leftDim ≤ col.val then Pi.single col (1 : F) else 0) := by
      rw [hExpand]
      change (Matrix.mulVecLin rotRight) (∑ col : Fin n, vec col • colVec col) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [map_smul]
      change vec col • (rotRight *ᵥ colVec col) = _
      rw [hRotRightCol col]
    have hTailZero : ∀ col : Fin n, leftDim ≤ col.val → vec col = 0 := by
      intro col hGe
      have hAt := congrFun (hRightExpand.symm.trans hMulRight) col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hAt
      rw [Finset.sum_eq_single col] at hAt
      · simp only [hGe, ↓reduceIte, Pi.single_eq_same, mul_one] at hAt
        exact hAt
      · intro idx _ hNe
        split_ifs
        · simp [hNe.symm]
        · simp
      · intro hMem
        exact absurd (Finset.mem_univ _) hMem
    have hKerSum :
        (∑ idx : Fin (Module.finrank F (LinearMap.ker (Matrix.mulVecLin rotRight))),
          vec ⟨idx.val, by omega⟩ • kerBasis idx) = 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
      rw [← hZero, hExpand]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun col : Fin n => col.val < leftDim))]
      · refine Finset.sum_bij (fun col hCol => ⟨col.val, by
            have hLt := (Finset.mem_filter.mp hCol).2
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro leftIdx _ rightIdx _ hEq
          exact Fin.ext (by simpa using congrArg Fin.val hEq)
        · intro idx _
          refine ⟨⟨idx.val, by omega⟩, ?_, by ext; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro col hCol
          have hLt := (Finset.mem_filter.mp hCol).2
          have hNotGe : ¬ leftDim ≤ col.val := by omega
          simp only [colVec, hNotGe, ↓reduceDIte]
      · intro col _ hNotIn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hNotIn
        rw [hTailZero col hNotIn, zero_smul]
    have hKerCoeffs :=
      (Fintype.linearIndependent_iff.mp kerBasis.linearIndependent) _ hKerSum
    ext col
    by_cases hGe : leftDim ≤ col.val
    · exact hTailZero col hGe
    · exact hKerCoeffs ⟨col.val, by omega⟩
  refine ⟨rowUnit, colUnit, leftDim, leftRank, hRowUnit, hColUnit, hLeftDimPos, by omega,
    by omega, ?_, ?_, ?_⟩
  · intro col
    calc
      (rowUnit * rightCoeff * colUnit).col col
          = rotRight *ᵥ colUnit.col col := col_mul_eq_mulVec_col rotRight colUnit col
      _ = rotRight *ᵥ colVec col := by rw [hColUnitCol]
      _ = if leftDim ≤ col.val then Pi.single col (1 : F) else 0 := hRotRightCol col
  · intro row col hGe
    have hColMem : (leftCoeff * colUnit).col col ∈ colLeft := by
      rw [col_mul_eq_mulVec_col]
      exact ⟨colUnit.col col, rfl⟩
    have hEq : (rowUnit * leftCoeff * colUnit) row col =
        (rowBasis.repr ((leftCoeff * colUnit).col col)) row := by
      rw [Matrix.mul_assoc]
      have hCol := col_mul_eq_mulVec_col rowUnit (leftCoeff * colUnit) col
      simpa [rowUnit, Matrix.col_apply, basisCoordMatrix_mulVec] using congrFun hCol row
    rw [hEq]
    exact hReprZeroForLeft _ hColMem row hGe
  · intro idx hLt
    rcases hSingleInRotLeft idx hLt with ⟨preVec, hPre⟩
    refine ⟨colUnit⁻¹ *ᵥ preVec, ?_⟩
    change (rotLeft * colUnit) *ᵥ (colUnit⁻¹ *ᵥ preVec) = Pi.single idx 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hColUnit, Matrix.mul_one]
    exact hPre

/-- Stage 2 of Subcase C: given a normal-form pair `(normLeft, normRight)`, build the invertible
cyclic-shift witness `equivX` and prove adjoint injectivity via the unified column chase. -/
private lemma exists_unit_adjoint_injective_of_normal_form {F : Type*} [Field F] {n : ℕ}
    {normLeft normRight : Matrix (Fin n) (Fin n) F} {leftDim leftRank : ℕ}
    (hLeftDimPos : 1 ≤ leftDim) (hLeftLe : leftDim ≤ leftRank) (hRankLt : leftRank < n)
    (hNormRightCol : ∀ col : Fin n,
      normRight.col col = if leftDim ≤ col.val then Pi.single col (1 : F) else 0)
    (hNormLeftBot : ∀ row col : Fin n, leftRank ≤ row.val → normLeft row col = 0)
    (hSingleInNormLeft : ∀ idx : Fin n, idx.val < leftRank →
      Pi.single idx (1 : F) ∈ colSpace normLeft) :
    ∃ equivX : Matrix (Fin n) (Fin n) F,
      IsUnit equivX ∧
      ∀ dualMat : Matrix (Fin n) (Fin n) F,
        dualMat * normLeft * equivX = equivX * dualMat * normRight → dualMat = 0 := by
  classical
  let topRows : Fin leftRank → (Fin n → F) := fun idx => normLeft ⟨idx.val, by omega⟩
  have hTopRowsIndep : LinearIndependent F topRows := by
    rw [Fintype.linearIndependent_iff]
    intro coeffs hSumZero
    let covec : Fin n → F := fun row =>
      if hLt : row.val < leftRank then coeffs ⟨row.val, hLt⟩ else 0
    have hCovecMul : covec ᵥ* normLeft = 0 := by
      ext col
      have hAtCol := congrFun hSumZero col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hAtCol
      calc
        (covec ᵥ* normLeft) col
            = ∑ row : Fin n, covec row * normLeft row col := rfl
        _ = ∑ row ∈ Finset.univ.filter (fun row : Fin n => row.val < leftRank),
              covec row * normLeft row col := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) ?_
              intro row _ hNotIn
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hNotIn
              simp [covec, hNotIn]
        _ = ∑ idx : Fin leftRank, coeffs idx * topRows idx col := by
              refine Finset.sum_bij
                (fun row hRow => ⟨row.val, (Finset.mem_filter.mp hRow).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro leftIdx _ rightIdx _ hEq
                exact Fin.ext (by simpa using congrArg Fin.val hEq)
              · intro idx _
                refine ⟨⟨idx.val, by omega⟩, ?_, by ext; rfl⟩
                simp
              · intro row hRow
                have hLt := (Finset.mem_filter.mp hRow).2
                simp [covec, hLt, topRows]
        _ = 0 := hAtCol
    intro idx
    rcases hSingleInNormLeft ⟨idx.val, by omega⟩ idx.isLt with ⟨preVec, hPre⟩
    have hDot : dotProduct covec (Pi.single (⟨idx.val, by omega⟩ : Fin n) (1 : F)) = coeffs idx := by
      simp [dotProduct, Pi.single_apply, covec, idx.isLt]
    rw [← hDot, ← hPre]
    change dotProduct covec (normLeft *ᵥ preVec) = 0
    rw [Matrix.dotProduct_mulVec, hCovecMul, zero_dotProduct]
  let topRowSpan : Submodule F (Fin n → F) := Submodule.span F (Set.range topRows)
  have hTopSpanDim : Module.finrank F topRowSpan = leftRank := by
    simpa [topRowSpan, Fintype.card_fin] using finrank_span_eq_card hTopRowsIndep
  rcases Submodule.exists_isCompl topRowSpan with ⟨rowCompl, hRowCompl⟩
  have hRowComplDim : Module.finrank F rowCompl = n - leftRank := by
    have hAdd := finrank_add_eq_of_isCompl hRowCompl
    omega
  let rowComplBasis := Module.finBasis F rowCompl
  let upperExt : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun row col =>
      if hLt : row.val < leftRank then normLeft row col
      else (rowComplBasis ⟨row.val - leftRank, by omega⟩ : Fin n → F) col
  have hUpperExtUnit : IsUnit upperExt := by
    have hTransUnit : IsUnit upperExtᵀ := by
      apply isUnit_of_mulVec_injective
      intro covec hZero
      have hVecMul : covec ᵥ* upperExt = 0 := by
        simpa [Matrix.mulVec_transpose] using hZero
      let topSum : Fin n → F :=
        ∑ idx : Fin leftRank, covec ⟨idx.val, by omega⟩ • topRows idx
      let botSum : Fin n → F :=
        ∑ idx : Fin (Module.finrank F rowCompl),
          covec ⟨leftRank + idx.val, by omega⟩ • (rowComplBasis idx : Fin n → F)
      have hSumEq : topSum + botSum = 0 := by
        ext col
        have hAtCol := congrFun hVecMul col
        have hPart :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun row : Fin n => row.val < leftRank)
            (fun row : Fin n => covec row * upperExt row col))
        have hTopEq :
            (∑ row ∈ Finset.univ.filter (fun row : Fin n => row.val < leftRank),
              covec row * upperExt row col) = topSum col := by
          simp only [topSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_bij
            (fun row hRow => ⟨row.val, (Finset.mem_filter.mp hRow).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro leftIdx _ rightIdx _ hEq
            exact Fin.ext (by simpa using congrArg Fin.val hEq)
          · intro idx _
            refine ⟨⟨idx.val, by omega⟩, ?_, by ext; rfl⟩
            simp
          · intro row hRow
            have hLt := (Finset.mem_filter.mp hRow).2
            simp [upperExt, hLt, topRows]
        have hBotEq :
            (∑ row ∈ Finset.univ.filter (fun row : Fin n => ¬ row.val < leftRank),
              covec row * upperExt row col) = botSum col := by
          simp only [botSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_bij
            (fun row hRow => ⟨row.val - leftRank, by
              have hGe := (Finset.mem_filter.mp hRow).2
              omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro leftIdx hLeft rightIdx hRight hEq
            have hLeftGe := (Finset.mem_filter.mp hLeft).2
            have hRightGe := (Finset.mem_filter.mp hRight).2
            have hVal := congrArg Fin.val hEq
            dsimp at hVal
            ext
            omega
          · intro idx _
            refine ⟨⟨leftRank + idx.val, by omega⟩, ?_, by ext; dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            omega
          · intro row hRow
            have hNotLt := (Finset.mem_filter.mp hRow).2
            have hRowEq : (⟨leftRank + (row.val - leftRank), by omega⟩ : Fin n) = row := by
              ext; dsimp; omega
            simp [upperExt, hNotLt, hRowEq]
        rw [hTopEq, hBotEq] at hPart
        simpa [Matrix.vecMul, dotProduct] using hPart.trans hAtCol
      have hTopMem : topSum ∈ topRowSpan :=
        Submodule.sum_mem _ fun idx _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
      have hBotMem : botSum ∈ rowCompl :=
        Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (rowComplBasis idx).2
      have hTopZero : topSum = 0 := by
        have hNeg := eq_neg_of_add_eq_zero_left hSumEq
        have hInInf : topSum ∈ topRowSpan ⊓ rowCompl :=
          ⟨hTopMem, hNeg ▸ Submodule.neg_mem _ hBotMem⟩
        rw [hRowCompl.inf_eq_bot] at hInInf
        exact hInInf
      have hBotZero : botSum = 0 := by
        rw [hTopZero, zero_add] at hSumEq
        exact hSumEq
      have hTopCoeffs := (Fintype.linearIndependent_iff.mp hTopRowsIndep) _ hTopZero
      have hBotCoeffs : ∀ idx : Fin (Module.finrank F rowCompl),
          covec ⟨leftRank + idx.val, by omega⟩ = 0 := by
        have hSub :
            (∑ idx : Fin (Module.finrank F rowCompl),
              covec ⟨leftRank + idx.val, by omega⟩ • rowComplBasis idx) = 0 := by
          apply Subtype.ext
          simpa [botSum, AddSubmonoidClass.coe_finsetSum] using hBotZero
        exact (Fintype.linearIndependent_iff.mp rowComplBasis.linearIndependent) _ hSub
      ext row
      by_cases hLt : row.val < leftRank
      · exact hTopCoeffs ⟨row.val, hLt⟩
      · have hAt := hBotCoeffs ⟨row.val - leftRank, by omega⟩
        have hFinEq : (⟨leftRank + (row.val - leftRank), by omega⟩ : Fin n) = row := by
          ext; dsimp; omega
        rwa [hFinEq] at hAt
    rw [Matrix.isUnit_iff_isUnit_det] at hTransUnit ⊢
    rwa [Matrix.det_transpose] at hTransUnit
  have hLeftRankPos : 0 < leftRank := by omega
  let shiftIdx : Fin n → Fin n := fun idx =>
    if idx.val < leftRank then
      ⟨(idx.val + 1) % leftRank, by
        have hMod := Nat.mod_lt (idx.val + 1) hLeftRankPos
        omega⟩
    else idx
  let shiftInv : Fin n → Fin n := fun idx =>
    if idx.val < leftRank then
      ⟨(idx.val + leftRank - 1) % leftRank, by
        have hMod := Nat.mod_lt (idx.val + leftRank - 1) hLeftRankPos
        omega⟩
    else idx
  have hShiftLeftInv : Function.LeftInverse shiftInv shiftIdx := by
    intro idx
    dsimp [shiftIdx, shiftInv]
    by_cases hLt : idx.val < leftRank
    · have hModLt : (idx.val + 1) % leftRank < leftRank := Nat.mod_lt _ hLeftRankPos
      simp only [hLt, ↓reduceIte, hModLt]
      ext
      dsimp
      by_cases hWrap : idx.val + 1 = leftRank
      · rw [hWrap, Nat.mod_self, zero_add]
        have hSubLt : leftRank - 1 < leftRank := by omega
        rw [Nat.mod_eq_of_lt hSubLt]
        omega
      · have hSuccLt : idx.val + 1 < leftRank := by omega
        rw [Nat.mod_eq_of_lt hSuccLt]
        have hRew : idx.val + 1 + leftRank - 1 = idx.val + leftRank := by omega
        rw [hRew, Nat.add_mod_right, Nat.mod_eq_of_lt hLt]
    · simp [hLt]
  have hShiftRightInv : Function.RightInverse shiftInv shiftIdx := by
    intro idx
    dsimp [shiftIdx, shiftInv]
    by_cases hLt : idx.val < leftRank
    · have hModLt : (idx.val + leftRank - 1) % leftRank < leftRank := Nat.mod_lt _ hLeftRankPos
      simp only [hLt, ↓reduceIte, hModLt]
      ext
      dsimp
      by_cases hZero : idx.val = 0
      · rw [hZero, zero_add]
        have hSubLt : leftRank - 1 < leftRank := by omega
        rw [Nat.mod_eq_of_lt hSubLt, Nat.sub_add_cancel (by omega : 1 ≤ leftRank), Nat.mod_self]
      · have hRew : idx.val + leftRank - 1 = (idx.val - 1) + leftRank := by omega
        rw [hRew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : idx.val - 1 < leftRank)]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ idx.val), Nat.mod_eq_of_lt hLt]
    · simp [hLt]
  let shiftPerm : Equiv.Perm (Fin n) := ⟨shiftIdx, shiftInv, hShiftLeftInv, hShiftRightInv⟩
  let shiftMat : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun row col => if row = shiftPerm col then 1 else 0
  have hShiftUnit : IsUnit shiftMat := by
    apply isUnit_of_mulVec_injective
    intro vec hZero
    ext col
    have hAt := congrFun hZero (shiftPerm col)
    have hEval : (shiftMat *ᵥ vec) (shiftPerm col) = vec col := by
      rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single col]
      · simp [shiftMat]
      · intro idx _ hNe
        have hPermNe : shiftPerm col ≠ shiftPerm idx := fun h => hNe (shiftPerm.injective h).symm
        simp [shiftMat, hPermNe]
      · intro hMem
        exact absurd (Finset.mem_univ _) hMem
    rw [hEval] at hAt
    exact hAt
  let equivX : Matrix (Fin n) (Fin n) F := upperExt⁻¹ * shiftMat
  have hEquivXUnit : IsUnit equivX := (isUnit_nonsing_inv_of_isUnit hUpperExtUnit).mul hShiftUnit
  have hNormLeftMulX : ∀ row col : Fin n,
      (normLeft * equivX) row col = if row.val < leftRank then shiftMat row col else 0 := by
    intro row col
    by_cases hLt : row.val < leftRank
    · simp only [hLt, ↓reduceIte]
      have hRowAgree : normLeft row = upperExt row := by
        ext mid
        simp [upperExt, hLt]
      calc
        (normLeft * equivX) row col
            = ∑ mid : Fin n, normLeft row mid * equivX mid col := Matrix.mul_apply
        _ = ∑ mid : Fin n, upperExt row mid * equivX mid col := by
              refine Finset.sum_congr rfl fun mid _ => by rw [congrFun hRowAgree mid]
        _ = (upperExt * equivX) row col := rfl
        _ = shiftMat row col := by
              simp [equivX, ← Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hUpperExtUnit]
    · simp only [hLt, ↓reduceIte]
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun mid _ => by rw [hNormLeftBot row mid (by omega), zero_mul]
  have hNormLeftMulXCol : ∀ col : Fin n,
      (normLeft * equivX).col col =
        if col.val < leftRank then Pi.single (shiftPerm col) (1 : F) else 0 := by
    intro col
    ext row
    rw [Matrix.col_apply, hNormLeftMulX row col]
    by_cases hColLt : col.val < leftRank
    · simp only [hColLt, ↓reduceIte, Pi.single_apply, shiftMat, Matrix.of_apply]
      have hShiftLt : (shiftPerm col).val < leftRank := by
        dsimp [shiftPerm, shiftIdx]
        rw [if_pos hColLt]
        exact Nat.mod_lt _ hLeftRankPos
      split_ifs with hRowLt hEq hEq
      · rfl
      · rfl
      · exfalso
        rw [hEq] at hRowLt
        exact hRowLt hShiftLt
      · rfl
    · simp only [hColLt, ↓reduceIte, Pi.zero_apply, shiftMat, Matrix.of_apply]
      split_ifs with hRowLt hEq
      · exfalso
        have hShiftEq : shiftPerm col = col := by
          dsimp [shiftPerm, shiftIdx]
          simp [hColLt]
        rw [hShiftEq] at hEq
        rw [hEq] at hRowLt
        exact hColLt hRowLt
      · rfl
      · rfl
  refine ⟨equivX, hEquivXUnit, ?_⟩
  intro dualMat hEq
  have hColEq : ∀ col : Fin n,
      (if col.val < leftRank then dualMat.col (shiftPerm col) else 0) =
        (if leftDim ≤ col.val then equivX *ᵥ dualMat.col col else 0) := by
    intro col
    have hCols := congrArg (fun m => m.col col) hEq
    have hLhs : (dualMat * normLeft * equivX).col col =
        if col.val < leftRank then dualMat.col (shiftPerm col) else 0 := by
      rw [Matrix.mul_assoc, col_mul_eq_mulVec_col, hNormLeftMulXCol col]
      split_ifs
      · ext row
        simp [Matrix.mulVec_single, Matrix.col_apply]
      · simp
    have hRhs : (equivX * dualMat * normRight).col col =
        if leftDim ≤ col.val then equivX *ᵥ dualMat.col col else 0 := by
      rw [col_mul_eq_mulVec_col, hNormRightCol col]
      split_ifs
      · ext row
        have hAt : ((equivX * dualMat) *ᵥ Pi.single col (1 : F)) row = (equivX * dualMat) row col := by
          simp [Matrix.mulVec_single]
        rw [hAt]
        have hCol := col_mul_eq_mulVec_col equivX dualMat col
        exact congrFun hCol row
      · simp
    rw [← hLhs, ← hRhs]
    exact hCols
  have hRightColsZero : ∀ col : Fin n, leftRank ≤ col.val → dualMat.col col = 0 := by
    intro col hGe
    have hAt := hColEq col
    have hNotLt : ¬ col.val < leftRank := by omega
    have hGeLeft : leftDim ≤ col.val := by omega
    simp only [hNotLt, ↓reduceIte, hGeLeft] at hAt
    exact mulVec_eq_zero_of_isUnit hEquivXUnit hAt.symm
  have hShiftColsZero : ∀ step : ℕ, ∀ hStep : step < leftRank,
      dualMat.col (shiftPerm ⟨step, by omega⟩) = 0 := by
    intro step
    induction step with
    | zero =>
        intro hLt
        have hAt := hColEq ⟨0, by omega⟩
        have hNotGe : ¬ leftDim ≤ 0 := by omega
        simpa [hLt, hNotGe] using hAt
    | succ prev ih =>
        intro hLt
        by_cases hInLeft : prev + 1 < leftDim
        · have hAt := hColEq ⟨prev + 1, by omega⟩
          have hNotGe : ¬ leftDim ≤ prev + 1 := by omega
          simpa [hLt, hNotGe] using hAt
        · have hPrevZero : dualMat.col (shiftPerm ⟨prev, by omega⟩) = 0 := ih (by omega)
          have hShiftPrev : shiftPerm ⟨prev, by omega⟩ = ⟨prev + 1, by omega⟩ := by
            ext
            dsimp [shiftPerm, shiftIdx]
            have hPrevLt : prev < leftRank := by omega
            rw [if_pos hPrevLt]
            exact Nat.mod_eq_of_lt hLt
          rw [hShiftPrev] at hPrevZero
          have hAt := hColEq ⟨prev + 1, by omega⟩
          have hGeLeft : leftDim ≤ prev + 1 := by omega
          simp only [hLt, ↓reduceIte, hGeLeft, hPrevZero, Matrix.mulVec_zero] at hAt
          exact hAt
  have hAllColsZero : ∀ col : Fin n, dualMat.col col = 0 := by
    intro col
    by_cases hLt : col.val < leftRank
    · let preIdx : Fin n := shiftPerm.symm col
      have hPreLt : preIdx.val < leftRank := by
        dsimp [preIdx, shiftPerm, shiftInv]
        rw [if_pos hLt]
        exact Nat.mod_lt _ hLeftRankPos
      have hZero := hShiftColsZero preIdx.val hPreLt
      have hPreFin : (⟨preIdx.val, by omega⟩ : Fin n) = preIdx := Fin.eta preIdx _
      rw [hPreFin, Equiv.apply_symm_apply] at hZero
      exact hZero
    · exact hRightColsZero col (by omega)
  ext row col
  exact congrFun (hAllColsZero col) row

/-- **Subcase C**: when both `leftCoeff` and `rightCoeff` are singular and
`colSpace leftCoeff ⊔ colSpace rightCoeff = ⊤`, there exists an invertible matrix `X` whose
trace-adjoint `V ↦ V * A * X - X * V * B` is injective. -/
theorem exists_unit_adjoint_injective_of_singular_pair {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F}
    (hLeftSing : ¬ IsUnit leftCoeff) (hRightSing : ¬ IsUnit rightCoeff)
    (hSpanTop : colSpace leftCoeff ⊔ colSpace rightCoeff = ⊤) :
    ∃ xMat : Matrix (Fin n) (Fin n) F,
      IsUnit xMat ∧
      ∀ dualMat : Matrix (Fin n) (Fin n) F,
        dualMat * leftCoeff * xMat = xMat * dualMat * rightCoeff → dualMat = 0 := by
  rcases exists_singular_pair_normal_form hLeftSing hRightSing hSpanTop with
    ⟨rowUnit, colUnit, leftDim, leftRank, hRowUnit, hColUnit, hLeftDimPos, hLeftLe, hRankLt,
      hNormRightCol, hNormLeftBot, hSingleInNormLeft⟩
  rcases exists_unit_adjoint_injective_of_normal_form hLeftDimPos hLeftLe hRankLt
      hNormRightCol hNormLeftBot hSingleInNormLeft with
    ⟨equivX, hEquivXUnit, hAdj⟩
  exact adjoint_injective_of_strict_equiv hRowUnit hColUnit hEquivXUnit hAdj

end SubcaseSingularPair

section CombinedWitness

/-- **Full-span single invertible witness**: for every field `F`, `n : ℕ`, and `A ≠ B` in `M_n(F)`
with `colSpace A ⊔ colSpace B = ⊤`, there exists a single invertible matrix `X` whose trace-adjoint
`V ↦ V * A * X - X * V * B` is injective. -/
theorem exists_unit_adjoint_injective_of_ne_of_colSpace_sup_eq_top {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F}
    (hNe : leftCoeff ≠ rightCoeff)
    (hSpanTop : colSpace leftCoeff ⊔ colSpace rightCoeff = ⊤) :
    ∃ xMat : Matrix (Fin n) (Fin n) F,
      IsUnit xMat ∧
      ∀ dualMat : Matrix (Fin n) (Fin n) F,
        dualMat * leftCoeff * xMat = xMat * dualMat * rightCoeff → dualMat = 0 := by
  by_cases hLeftUnit : IsUnit leftCoeff
  · exact exists_unit_adjoint_injective_of_isUnit_left hLeftUnit hNe
  · by_cases hRightUnit : IsUnit rightCoeff
    · exact exists_unit_adjoint_injective_of_isUnit_right hRightUnit hNe
    · exact exists_unit_adjoint_injective_of_singular_pair hLeftUnit hRightUnit hSpanTop

end CombinedWitness

end TruthMines.Results.MatrixGeneralizedCommutator
