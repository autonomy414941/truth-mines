import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TruthMines.QuadraticPermutationEquivalence.UniversalDisproof

/-!
# Complete Classification of Fiberwise-Linear Quadratic Shears

For any field `K` (finite or infinite, of arbitrary characteristic including characteristic `2`)
and any `2 × 2` matrix `mat : Matrix (Fin 2) (Fin 2) K`, we define the 3-variable fiberwise-linear
quadratic shear
```text
fiberShear mat =
  (X 0,
   X 1 + X 0 * (mat 0 0 * X 1 + mat 0 1 * X 2),
   X 2 + X 0 * (mat 1 0 * X 1 + mat 1 1 * X 2))
```
and prove its complete classification:
1. `fiberShear_isQuadratic`: `IsQuadraticSystem (fiberShear mat)`.
2. `fiberShear_bijective_iff`: `evalSystem (fiberShear mat) (R := K)` is bijective if and only if
   `∀ scalar : K, (1 + scalar • mat).det ≠ 0` (equivalently, `mat` has no nonzero eigenvalue in
   `K`: `∀ eigenVal : K, eigenVal ≠ 0 → (mat - eigenVal • 1).det ≠ 0`).
3. `fiberShear_paperEquiv_id_iff` and `fiberShear_tameEquiv_id_iff`:
   `PaperEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0` and
   `TameEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0`.
4. `exists_fiberShear_bijection_not_tameEquiv_id_of_finiteField`: over every finite field `K` (even
   or odd characteristic), there exists a `2 × 2` matrix `mat` whose `fiberShear mat` is a
   quadratic bijection on `K^3` that is neither tame-equivalent nor paper-equivalent to
   `idSystem K 3`.
-/

set_option autoImplicit false

namespace QuadraticPermutationEquivalence

universe u v

/-- The 3-variable fiberwise-linear quadratic shear associated with a `2 × 2` matrix `mat`. -/
noncomputable def fiberShear {K : Type u} [CommRing K]
    (mat : Matrix (Fin 2) (Fin 2) K) : PolySystem K 3 :=
  ![MvPolynomial.X 0,
    MvPolynomial.X 1 + MvPolynomial.X 0 *
      (MvPolynomial.C (mat 0 0) * MvPolynomial.X 1 +
       MvPolynomial.C (mat 0 1) * MvPolynomial.X 2),
    MvPolynomial.X 2 + MvPolynomial.X 0 *
      (MvPolynomial.C (mat 1 0) * MvPolynomial.X 1 +
       MvPolynomial.C (mat 1 1) * MvPolynomial.X 2)]

theorem evalSystem_fiberShear {K : Type u} [CommRing K] {R : Type v} [CommRing R]
    [Algebra K R] (mat : Matrix (Fin 2) (Fin 2) K) (pt : Fin 3 → R) :
    evalSystem (fiberShear mat) pt =
      ![pt 0,
        ((1 + pt 0 • mat.map (algebraMap K R)).mulVec ![pt 1, pt 2]) 0,
        ((1 + pt 0 • mat.map (algebraMap K R)).mulVec ![pt 1, pt 2]) 1] := by
  funext idx
  fin_cases idx
  · simp [evalSystem, fiberShear]
  · simp [evalSystem, fiberShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [evalSystem, fiberShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

theorem fiberShear_isQuadratic {K : Type u} [CommRing K]
    (mat : Matrix (Fin 2) (Fin 2) K) :
    IsQuadraticSystem (fiberShear mat) := by
  intro idx
  fin_cases idx
  · exact le_trans (totalDegree_X_le_one _) (by decide)
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_X_le_one _) (by decide)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hLin :
          (MvPolynomial.C (mat 0 0) * MvPolynomial.X 1 +
            MvPolynomial.C (mat 0 1) * MvPolynomial.X 2 :
              MvPolynomial (Fin 3) K).totalDegree ≤ 1 := by
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_le_one _)
        · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_le_one _)
      exact Nat.add_le_add (totalDegree_X_le_one _) hLin
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_X_le_one _) (by decide)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hLin :
          (MvPolynomial.C (mat 1 0) * MvPolynomial.X 1 +
            MvPolynomial.C (mat 1 1) * MvPolynomial.X 2 :
              MvPolynomial (Fin 3) K).totalDegree ≤ 1 := by
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_le_one _)
        · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_le_one _)
      exact Nat.add_le_add (totalDegree_X_le_one _) hLin

theorem forall_det_one_add_smul_ne_zero_iff_no_nonzero_eigenvalue {K : Type u} [Field K]
    (mat : Matrix (Fin 2) (Fin 2) K) :
    (∀ scalar : K, (1 + scalar • mat).det ≠ 0) ↔
      ∀ eigenVal : K, eigenVal ≠ 0 → (mat - eigenVal • 1).det ≠ 0 := by
  constructor
  · intro hAll eigenVal hEigNe hDetVanish
    have hEq : 1 + (-eigenVal⁻¹) • mat = (-eigenVal⁻¹) • (mat - eigenVal • 1) := by
      ext row col
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hDiag : row = col
      · subst hDiag
        simp only [↓reduceIte]
        field_simp [hEigNe]
        ring
      · simp only [hDiag, ↓reduceIte]
        ring
    have hShiftedDetVanish : (1 + (-eigenVal⁻¹) • mat).det = 0 := by
      rw [hEq, Matrix.det_smul, Fintype.card_fin, hDetVanish, mul_zero]
    exact hAll (-eigenVal⁻¹) hShiftedDetVanish
  · intro hNoEig scalar hDetVanish
    by_cases hScalarNull : scalar = 0
    · rw [hScalarNull, zero_smul, add_zero, Matrix.det_one] at hDetVanish
      exact one_ne_zero hDetVanish
    · have hEigNe : -scalar⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hScalarNull)
      have hEq : 1 + scalar • mat = scalar • (mat - (-scalar⁻¹) • 1) := by
        ext row col
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        by_cases hDiag : row = col
        · subst hDiag
          simp only [↓reduceIte]
          field_simp [hScalarNull]
          ring
        · simp only [hDiag, ↓reduceIte]
          ring
      rw [hEq, Matrix.det_smul, Fintype.card_fin, mul_eq_zero] at hDetVanish
      rcases hDetVanish with hPowVanish | hEigDetVanish
      · exact pow_ne_zero 2 hScalarNull hPowVanish
      · exact hNoEig (-scalar⁻¹) hEigNe hEigDetVanish

theorem fiberShear_bijective_iff {K : Type u} [Field K]
    (mat : Matrix (Fin 2) (Fin 2) K) :
    Function.Bijective (evalSystem (fiberShear mat) (R := K)) ↔
      ∀ scalar : K, (1 + scalar • mat).det ≠ 0 := by
  have hMapId : mat.map (algebraMap K K) = mat := by
    ext row col
    simp
  constructor
  · intro hBij scalar hDetVanish
    obtain ⟨kerVec, hKerNe, hKerMul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetVanish
    let witnessPt : Fin 3 → K := ![scalar, kerVec 0, kerVec 1]
    let basePt : Fin 3 → K := ![scalar, 0, 0]
    have hWitnessBase : witnessPt 0 = scalar := rfl
    have hBaseLead : basePt 0 = scalar := rfl
    have hWitnessTail : ![witnessPt 1, witnessPt 2] = kerVec := by
      funext idx
      fin_cases idx <;> rfl
    have hBaseTail : ![basePt 1, basePt 2] = (0 : Fin 2 → K) := by
      funext idx
      fin_cases idx <;> rfl
    have hSameImg :
        evalSystem (fiberShear mat) (R := K) witnessPt =
          evalSystem (fiberShear mat) (R := K) basePt := by
      rw [evalSystem_fiberShear, evalSystem_fiberShear, hMapId, hWitnessBase, hBaseLead,
        hWitnessTail, hBaseTail, hKerMul, Matrix.mulVec_zero]
    have hPtsEq : witnessPt = basePt := hBij.1 hSameImg
    apply hKerNe
    funext idx
    fin_cases idx
    · exact congr_fun hPtsEq 1
    · exact congr_fun hPtsEq 2
  · intro hDetNe
    rw [Function.bijective_iff_has_inverse]
    let invMap : (Fin 3 → K) → (Fin 3 → K) := fun out =>
      ![out 0,
        ((1 + out 0 • mat)⁻¹.mulVec ![out 1, out 2]) 0,
        ((1 + out 0 • mat)⁻¹.mulVec ![out 1, out 2]) 1]
    refine ⟨invMap, ?_, ?_⟩
    · intro pt
      have hUnit : IsUnit (1 + pt 0 • mat).det := isUnit_iff_ne_zero.mpr (hDetNe (pt 0))
      have hInvLeft : (1 + pt 0 • mat)⁻¹ * (1 + pt 0 • mat) = 1 :=
        Matrix.nonsing_inv_mul _ hUnit
      let imgPt := evalSystem (fiberShear mat) (R := K) pt
      have hImgBase : imgPt 0 = pt 0 := by
        change evalSystem (fiberShear mat) (R := K) pt 0 = pt 0
        rw [evalSystem_fiberShear]
        rfl
      have hImgTail : ![imgPt 1, imgPt 2] = (1 + pt 0 • mat).mulVec ![pt 1, pt 2] := by
        funext idx
        fin_cases idx
        · change evalSystem (fiberShear mat) (R := K) pt 1 = _
          rw [evalSystem_fiberShear, hMapId]
          rfl
        · change evalSystem (fiberShear mat) (R := K) pt 2 = _
          rw [evalSystem_fiberShear, hMapId]
          rfl
      change invMap imgPt = pt
      dsimp only [invMap]
      rw [hImgBase, hImgTail, Matrix.mulVec_mulVec, hInvLeft, Matrix.one_mulVec]
      funext idx
      fin_cases idx <;> rfl
    · intro out
      have hUnit : IsUnit (1 + out 0 • mat).det := isUnit_iff_ne_zero.mpr (hDetNe (out 0))
      have hInvRight : (1 + out 0 • mat) * (1 + out 0 • mat)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ hUnit
      have hInvBase : invMap out 0 = out 0 := rfl
      have hInvTail : ![invMap out 1, invMap out 2] = (1 + out 0 • mat)⁻¹.mulVec ![out 1, out 2] := by
        funext idx
        fin_cases idx <;> rfl
      rw [evalSystem_fiberShear, hMapId, hInvBase, hInvTail, Matrix.mulVec_mulVec, hInvRight,
        Matrix.one_mulVec]
      funext idx
      fin_cases idx <;> rfl

/-- Block-diagonal embedding `diag(1, block)` of a `2 × 2` matrix into `3 × 3` matrices. -/
def blockEmbed {K : Type u} [Zero K] [One K]
    (block : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  ![![1, 0, 0],
    ![0, block 0 0, block 0 1],
    ![0, block 1 0, block 1 1]]

theorem blockEmbed_mul {K : Type u} [CommRing K]
    (leftBlock rightBlock : Matrix (Fin 2) (Fin 2) K) :
    blockEmbed leftBlock * blockEmbed rightBlock = blockEmbed (leftBlock * rightBlock) := by
  ext row col
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases row <;> fin_cases col <;>
    simp [blockEmbed, Matrix.mul_apply, Fin.sum_univ_two]

theorem blockEmbed_one {K : Type u} [CommRing K] :
    blockEmbed (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext row col
  fin_cases row <;> fin_cases col <;> simp [blockEmbed]

theorem fiberShear_linearEquivRel_conj {K : Type u} [Field K]
    (mat basisMat : Matrix (Fin 2) (Fin 2) K) (hDet : basisMat.det ≠ 0) :
    LinearEquivRel (fiberShear mat) (fiberShear (basisMat⁻¹ * mat * basisMat)) := by
  have hUnit : IsUnit basisMat.det := isUnit_iff_ne_zero.mpr hDet
  have hInvMul : basisMat⁻¹ * basisMat = 1 := Matrix.nonsing_inv_mul _ hUnit
  have hMulInv : basisMat * basisMat⁻¹ = 1 := Matrix.mul_nonsing_inv _ hUnit
  let fwdLin : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := Matrix.mulVecLin (blockEmbed basisMat)
  let bwdLin : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := Matrix.mulVecLin (blockEmbed basisMat⁻¹)
  have hBwdFwd : Function.LeftInverse bwdLin fwdLin := by
    intro vec
    simp only [fwdLin, bwdLin, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, blockEmbed_mul,
      hInvMul, blockEmbed_one, Matrix.one_mulVec]
  have hFwdBwd : Function.RightInverse bwdLin fwdLin := by
    intro vec
    simp only [fwdLin, bwdLin, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, blockEmbed_mul,
      hMulInv, blockEmbed_one, Matrix.one_mulVec]
  let blockEquiv : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fwdLin
      invFun := bwdLin
      map_add' := fwdLin.map_add
      map_smul' := fwdLin.map_smul
      left_inv := hBwdFwd
      right_inv := hFwdBwd }
  refine ⟨blockEquiv.symm, blockEquiv, ?_⟩
  have hTopLeft : basisMat⁻¹ 0 0 * basisMat 0 0 + basisMat⁻¹ 0 1 * basisMat 1 0 = 1 := by
    have hEntry := congrFun (congrFun hInvMul 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hEntry
  have hTopRight : basisMat⁻¹ 0 0 * basisMat 0 1 + basisMat⁻¹ 0 1 * basisMat 1 1 = 0 := by
    have hEntry := congrFun (congrFun hInvMul 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hEntry
  have hBotLeft : basisMat⁻¹ 1 0 * basisMat 0 0 + basisMat⁻¹ 1 1 * basisMat 1 0 = 0 := by
    have hEntry := congrFun (congrFun hInvMul 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hEntry
  have hBotRight : basisMat⁻¹ 1 0 * basisMat 0 1 + basisMat⁻¹ 1 1 * basisMat 1 1 = 1 := by
    have hEntry := congrFun (congrFun hInvMul 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hEntry
  have hTopLeftC :
      MvPolynomial.C (basisMat⁻¹ 0 0) * MvPolynomial.C (basisMat 0 0) +
        MvPolynomial.C (basisMat⁻¹ 0 1) * MvPolynomial.C (basisMat 1 0) =
        (1 : MvPolynomial (Fin 3) K) := by
    rw [← map_mul, ← map_mul, ← map_add, hTopLeft, map_one]
  have hTopRightC :
      MvPolynomial.C (basisMat⁻¹ 0 0) * MvPolynomial.C (basisMat 0 1) +
        MvPolynomial.C (basisMat⁻¹ 0 1) * MvPolynomial.C (basisMat 1 1) =
        (0 : MvPolynomial (Fin 3) K) := by
    rw [← map_mul, ← map_mul, ← map_add, hTopRight, map_zero]
  have hBotLeftC :
      MvPolynomial.C (basisMat⁻¹ 1 0) * MvPolynomial.C (basisMat 0 0) +
        MvPolynomial.C (basisMat⁻¹ 1 1) * MvPolynomial.C (basisMat 1 0) =
        (0 : MvPolynomial (Fin 3) K) := by
    rw [← map_mul, ← map_mul, ← map_add, hBotLeft, map_zero]
  have hBotRightC :
      MvPolynomial.C (basisMat⁻¹ 1 0) * MvPolynomial.C (basisMat 0 1) +
        MvPolynomial.C (basisMat⁻¹ 1 1) * MvPolynomial.C (basisMat 1 1) =
        (1 : MvPolynomial (Fin 3) K) := by
    rw [← map_mul, ← map_mul, ← map_add, hBotRight, map_one]
  have hFwdApply : ∀ col : Fin 3, blockEquiv.toLinearMap (Pi.single col 1) =
      fun row => blockEmbed basisMat row col := by
    intro col
    funext row
    change (blockEmbed basisMat).mulVec (Pi.single col 1) row = blockEmbed basisMat row col
    simp [Matrix.mulVec_single]
  have hBwdApply : ∀ col : Fin 3, blockEquiv.symm.toLinearMap (Pi.single col 1) =
      fun row => blockEmbed basisMat⁻¹ row col := by
    intro col
    funext row
    change (blockEmbed basisMat⁻¹).mulVec (Pi.single col 1) row = blockEmbed basisMat⁻¹ row col
    simp [Matrix.mulVec_single]
  funext idx
  fin_cases idx
  · simp [compSystem, linearPolySystem, hFwdApply, hBwdApply, blockEmbed, fiberShear,
      Fin.sum_univ_three]
  · simp [compSystem, linearPolySystem, hFwdApply, hBwdApply, blockEmbed, fiberShear,
      Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination
      -(MvPolynomial.X 1 * hTopLeftC + MvPolynomial.X 2 * hTopRightC)
  · simp [compSystem, linearPolySystem, hFwdApply, hBwdApply, blockEmbed, fiberShear,
      Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination
      -(MvPolynomial.X 1 * hBotLeftC + MvPolynomial.X 2 * hBotRightC)

/-- Standard strictly lower triangular nilpotent `2 × 2` matrix `[[0, 0], [1, 0]]`. -/
def lowerShiftMatrix (K : Type u) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  ![![0, 0], ![1, 0]]

theorem fiberShear_lowerShift_paperEquiv_id (K : Type u) [Field K] :
    PaperEquiv (fiberShear (lowerShiftMatrix K)) (idSystem K 3) := by
  have hShift : CoordShiftRel (idSystem K 3) (fiberShear (lowerShiftMatrix K)) := by
    refine ⟨2, ![0, 0, MvPolynomial.X 0 * MvPolynomial.X 1], by decide, ?_, ?_⟩
    · intro idx hLt
      fin_cases idx
      · refine ⟨by simp [idSystem, fiberShear, lowerShiftMatrix], ?_⟩
        intro var hVar
        have hSub : var ∈ ({(0 : Fin 3)} : Finset (Fin 3)) := by
          simpa [idSystem, MvPolynomial.vars_X] using hVar
        simp only [Finset.mem_singleton] at hSub
        subst hSub
        decide
      · refine ⟨by simp [idSystem, fiberShear, lowerShiftMatrix], ?_⟩
        intro var hVar
        have hSub : var ∈ ({(1 : Fin 3)} : Finset (Fin 3)) := by
          simpa [idSystem, MvPolynomial.vars_X] using hVar
        simp only [Finset.mem_singleton] at hSub
        subst hSub
        decide
      · exact absurd hLt (by decide)
    · intro idx hGe
      fin_cases idx
      · exact absurd hGe (by decide)
      · exact absurd hGe (by decide)
      · refine ⟨by simp [idSystem], by simp [fiberShear, lowerShiftMatrix],
          fun hIdx => absurd hIdx (by decide), ?_⟩
        intro var hVar
        have hSub :
            var ∈ (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K).vars ∪
              (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K).vars :=
          MvPolynomial.vars_mul _ _ (by simpa using hVar)
        simp only [Finset.mem_union, MvPolynomial.vars_X, Finset.mem_singleton] at hSub
        rcases hSub with rfl | rfl <;> decide
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr hShift)))

theorem fiberShear_paperEquiv_id_of_sq_eq_zero {K : Type u} [Field K]
    {mat : Matrix (Fin 2) (Fin 2) K} (hSq : mat * mat = 0) :
    PaperEquiv (fiberShear mat) (idSystem K 3) := by
  by_cases hMatNull : mat = 0
  · subst hMatNull
    have hId : fiberShear (0 : Matrix (Fin 2) (Fin 2) K) = idSystem K 3 := by
      funext idx
      fin_cases idx <;> simp [fiberShear, idSystem]
    rw [hId]
    exact Relation.EqvGen.refl _
  · have hExistsEntry : ∃ row col : Fin 2, mat row col ≠ 0 := by
      by_contra hAllNull
      push Not at hAllNull
      apply hMatNull
      ext row col
      exact hAllNull row col
    rcases hExistsEntry with ⟨rowWitness, colWitness, hEntryNe⟩
    let seedVec : Fin 2 → K := Pi.single colWitness 1
    let imgVec : Fin 2 → K := mat.mulVec seedVec
    have hImgNe : imgVec ≠ 0 := by
      intro hImgNull
      have hAt : imgVec rowWitness = 0 := congr_fun hImgNull rowWitness
      have hVal : imgVec rowWitness = mat rowWitness colWitness := by
        simp [imgVec, seedVec, Matrix.mulVec_single]
      exact hEntryNe (hVal.symm.trans hAt)
    have hMatImg : mat.mulVec imgVec = 0 := by
      dsimp only [imgVec]
      rw [Matrix.mulVec_mulVec, hSq, Matrix.zero_mulVec]
    let basisMat : Matrix (Fin 2) (Fin 2) K :=
      ![![seedVec 0, imgVec 0], ![seedVec 1, imgVec 1]]
    have hDetNe : basisMat.det ≠ 0 := by
      intro hDetVanish
      obtain ⟨coeffs, hCoeffNe, hBasisKer⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetVanish
      have hLinComb : coeffs 0 • seedVec + coeffs 1 • imgVec = 0 := by
        funext idx
        have hAt := congr_fun hBasisKer idx
        fin_cases idx
        · simpa [basisMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hAt
        · simpa [basisMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hAt
      have hApplyMat : coeffs 0 • imgVec = 0 := by
        have hMul := congrArg (mat.mulVec) hLinComb
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMatImg, smul_zero,
          add_zero, Matrix.mulVec_zero] at hMul
        exact hMul
      have hSeedCoeff : coeffs 0 = 0 :=
        (smul_eq_zero.mp hApplyMat).resolve_right hImgNe
      have hImgCoeff : coeffs 1 = 0 := by
        rw [hSeedCoeff, zero_smul, zero_add] at hLinComb
        exact (smul_eq_zero.mp hLinComb).resolve_right hImgNe
      apply hCoeffNe
      funext idx
      fin_cases idx
      · exact hSeedCoeff
      · exact hImgCoeff
    have hMatBasis : mat * basisMat = basisMat * lowerShiftMatrix K := by
      ext row col
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases row <;> fin_cases col
      · simp [imgVec, basisMat, lowerShiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · have hAt : mat 0 0 * imgVec 0 + mat 0 1 * imgVec 1 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hMatImg 0
        simpa [basisMat, lowerShiftMatrix] using hAt
      · simp [imgVec, basisMat, lowerShiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · have hAt : mat 1 0 * imgVec 0 + mat 1 1 * imgVec 1 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hMatImg 1
        simpa [basisMat, lowerShiftMatrix] using hAt
    have hConj : basisMat⁻¹ * mat * basisMat = lowerShiftMatrix K := by
      have hUnit : IsUnit basisMat.det := isUnit_iff_ne_zero.mpr hDetNe
      calc
        basisMat⁻¹ * mat * basisMat = basisMat⁻¹ * (mat * basisMat) := by rw [Matrix.mul_assoc]
        _ = basisMat⁻¹ * (basisMat * lowerShiftMatrix K) := by rw [hMatBasis]
        _ = (basisMat⁻¹ * basisMat) * lowerShiftMatrix K := by rw [← Matrix.mul_assoc]
        _ = 1 * lowerShiftMatrix K := by rw [Matrix.nonsing_inv_mul _ hUnit]
        _ = lowerShiftMatrix K := Matrix.one_mul _
    have hRel : LinearEquivRel (fiberShear mat) (fiberShear (lowerShiftMatrix K)) := by
      rw [← hConj]
      exact fiberShear_linearEquivRel_conj mat basisMat hDetNe
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inl hRel))
      (fiberShear_lowerShift_paperEquiv_id K)

theorem mat_sq_eq_trace_smul_sub_det_smul {K : Type u} [CommRing K]
    (mat : Matrix (Fin 2) (Fin 2) K) :
    mat * mat = mat.trace • mat - mat.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

theorem det_one_add_smul_fin_two {K : Type u} [CommRing K] {R : Type v} [CommRing R]
    [Algebra K R] (mat : Matrix (Fin 2) (Fin 2) K) (scalar : R) :
    (1 + scalar • mat.map (algebraMap K R)).det =
      1 + algebraMap K R mat.trace * scalar + algebraMap K R mat.det * scalar ^ 2 := by
  have hFinDistinct : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, smul_eq_mul,
    ↓reduceIte, Fin.zero_ne_one, hFinDistinct, map_add, map_sub, map_mul]
  ring

theorem sq_eq_zero_of_fiberShear_tameEquiv_id {K : Type u} [Field K]
    {mat : Matrix (Fin 2) (Fin 2) K}
    (hEquiv : TameEquiv (fiberShear mat) (idSystem K 3)) :
    mat * mat = 0 := by
  by_contra hSqNe
  have hNotBothNull : mat.trace ≠ 0 ∨ mat.det ≠ 0 := by
    by_contra hBoth
    push Not at hBoth
    rcases hBoth with ⟨hTrNull, hDetNull⟩
    apply hSqNe
    rw [mat_sq_eq_trace_smul_sub_det_smul, hTrNull, hDetNull, zero_smul, zero_smul, sub_zero]
  let charPoly : Polynomial K :=
    1 + Polynomial.C mat.trace * Polynomial.X + Polynomial.C mat.det * Polynomial.X ^ 2
  have hDegPos : 1 ≤ charPoly.natDegree := by
    by_cases hDet : mat.det ≠ 0
    · have hQuadDeg : (Polynomial.C mat.det * Polynomial.X ^ 2).natDegree = 2 :=
        Polynomial.natDegree_C_mul_X_pow 2 mat.det hDet
      have hLinDeg : (1 + Polynomial.C mat.trace * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hCharDeg : charPoly.natDegree = 2 := by
        dsimp only [charPoly]
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
        · exact hQuadDeg
        · omega
      omega
    · push Not at hDet
      have hTr : mat.trace ≠ 0 := hNotBothNull.resolve_right (not_not.mpr hDet)
      have hCharEq : charPoly = 1 + Polynomial.C mat.trace * Polynomial.X := by
        simp [charPoly, hDet]
      have hLinDeg : (Polynomial.C mat.trace * Polynomial.X).natDegree = 1 := by
        simpa using Polynomial.natDegree_C_mul_X_pow 1 mat.trace hTr
      have hCharDeg : charPoly.natDegree = 1 := by
        rw [hCharEq, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
        · exact hLinDeg
        · simp [hLinDeg]
      omega
  have hPolyNe : charPoly ≠ 0 := by
    intro hPolyNull
    rw [hPolyNull, Polynomial.natDegree_zero] at hDegPos
    omega
  have hNotUnit : ¬ IsUnit charPoly := by
    intro hUnit
    have hDegNull := Polynomial.natDegree_eq_zero_of_isUnit hUnit
    omega
  obtain ⟨irred, hIrred, quotPoly, hFactor⟩ :=
    WfDvdMonoid.exists_irreducible_factor hNotUnit hPolyNe
  have : Fact (Irreducible irred) := ⟨hIrred⟩
  let rootVal : AdjoinRoot irred := AdjoinRoot.root irred
  have hCharRoot : Polynomial.aeval rootVal charPoly = 0 := by
    rw [hFactor, map_mul]
    have hIrredRoot : Polynomial.aeval rootVal irred = 0 := by
      dsimp only [rootVal]
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [hIrredRoot, zero_mul]
  have hDetVanish : (1 + rootVal • mat.map (algebraMap K (AdjoinRoot irred))).det = 0 := by
    rw [det_one_add_smul_fin_two]
    dsimp only [charPoly] at hCharRoot
    simpa only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X] using
      hCharRoot
  obtain ⟨kerVec, hKerNe, hKerMul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetVanish
  have hBij : Function.Bijective (evalSystem (fiberShear mat) (R := AdjoinRoot irred)) :=
    bijective_over_algebra_of_tameEquiv hEquiv (AdjoinRoot irred)
  let witnessPt : Fin 3 → AdjoinRoot irred := ![rootVal, kerVec 0, kerVec 1]
  let basePt : Fin 3 → AdjoinRoot irred := ![rootVal, 0, 0]
  have hWitnessBase : witnessPt 0 = rootVal := rfl
  have hBaseLead : basePt 0 = rootVal := rfl
  have hWitnessTail : ![witnessPt 1, witnessPt 2] = kerVec := by
    funext idx
    fin_cases idx <;> rfl
  have hBaseTail : ![basePt 1, basePt 2] = (0 : Fin 2 → AdjoinRoot irred) := by
    funext idx
    fin_cases idx <;> rfl
  have hSameImg :
      evalSystem (fiberShear mat) (R := AdjoinRoot irred) witnessPt =
        evalSystem (fiberShear mat) (R := AdjoinRoot irred) basePt := by
    rw [evalSystem_fiberShear, evalSystem_fiberShear, hWitnessBase, hBaseLead, hWitnessTail,
      hBaseTail, hKerMul, Matrix.mulVec_zero]
  have hPtsEq : witnessPt = basePt := hBij.1 hSameImg
  apply hKerNe
  funext idx
  fin_cases idx
  · exact congr_fun hPtsEq 1
  · exact congr_fun hPtsEq 2

/-- **Complete Paper-Equivalence Classification for Fiberwise-Linear Quadratic Shears**:
over any field `K` (finite or infinite, of arbitrary characteristic), `fiberShear mat` is
paper-equivalent (`arXiv:2508.01143`, Section 3) to `idSystem K 3` if and only if
`mat * mat = 0`. -/
theorem fiberShear_paperEquiv_id_iff {K : Type u} [Field K]
    (mat : Matrix (Fin 2) (Fin 2) K) :
    PaperEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0 :=
  ⟨fun hPaper => sq_eq_zero_of_fiberShear_tameEquiv_id (paperEquiv_imp_tameEquiv hPaper),
   fiberShear_paperEquiv_id_of_sq_eq_zero⟩

/-- **Complete Tame-Equivalence Classification for Fiberwise-Linear Quadratic Shears**:
over any field `K` (finite or infinite, of arbitrary characteristic), `fiberShear mat` is
tame-equivalent to `idSystem K 3` if and only if `mat * mat = 0`. -/
theorem fiberShear_tameEquiv_id_iff {K : Type u} [Field K]
    (mat : Matrix (Fin 2) (Fin 2) K) :
    TameEquiv (fiberShear mat) (idSystem K 3) ↔ mat * mat = 0 :=
  ⟨sq_eq_zero_of_fiberShear_tameEquiv_id,
   fun hSq => paperEquiv_imp_tameEquiv (fiberShear_paperEquiv_id_of_sq_eq_zero hSq)⟩

/-- Over every finite field `K` (even or odd characteristic), there exists a pair
`(trVal, detVal) ∈ K × K` not of the form `(leftRoot + rightRoot, leftRoot * rightRoot)`. -/
theorem exists_nonfactoring_trace_det_of_finiteField {K : Type u} [Field K] [Fintype K] :
    ∃ trVal detVal : K, ∀ leftRoot rightRoot : K,
      (leftRoot + rightRoot, leftRoot * rightRoot) ≠ (trVal, detVal) := by
  let vietaMap : K × K → K × K := fun pair => (pair.1 + pair.2, pair.1 * pair.2)
  have hNotInj : ¬ Function.Injective vietaMap := by
    intro hInj
    have hEq : ((0 : K), (1 : K)) = ((1 : K), (0 : K)) :=
      hInj (by simp [vietaMap])
    exact zero_ne_one (congrArg Prod.fst hEq)
  have hNotSurj : ¬ Function.Surjective vietaMap :=
    fun hSurj => hNotInj ((Finite.injective_iff_surjective).mpr hSurj)
  simp only [Function.Surjective, not_forall, not_exists] at hNotSurj
  rcases hNotSurj with ⟨⟨trVal, detVal⟩, hMiss⟩
  refine ⟨trVal, detVal, fun leftRoot rightRoot hEq => hMiss (leftRoot, rightRoot) hEq⟩

/-- Over every finite field `K` (even or odd characteristic, including characteristic `2`, extending
beyond the odd-characteristic Section 4 Conjecture of `arXiv:2508.01143`), there exists a `2 × 2`
matrix `mat` whose `fiberShear mat` is a quadratic bijection on `K^3` that is neither
tame-equivalent nor paper-equivalent to `idSystem K 3`. -/
theorem exists_fiberShear_bijection_not_tameEquiv_id_of_finiteField
    {K : Type u} [Field K] [Fintype K] :
    ∃ mat : Matrix (Fin 2) (Fin 2) K,
      IsQuadraticSystem (fiberShear mat) ∧
      Function.Bijective (evalSystem (fiberShear mat) (R := K)) ∧
      ¬ TameEquiv (fiberShear mat) (idSystem K 3) ∧
      ¬ PaperEquiv (fiberShear mat) (idSystem K 3) := by
  rcases exists_nonfactoring_trace_det_of_finiteField (K := K) with ⟨trVal, detVal, hMiss⟩
  let mat : Matrix (Fin 2) (Fin 2) K := ![![0, -detVal], ![1, trVal]]
  have hTr : mat.trace = trVal := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
    simp [mat]
  have hDet : mat.det = detVal := by
    rw [Matrix.det_fin_two]
    simp [mat]
  have hAllNonsing : ∀ scalar : K, (1 + scalar • mat).det ≠ 0 := by
    intro scalar hDetVanish
    have hPoly : 1 + trVal * scalar + detVal * scalar ^ 2 = 0 := by
      have hEval := det_one_add_smul_fin_two (R := K) mat scalar
      have hMapId : mat.map (algebraMap K K) = mat := by ext row col; simp
      rw [hMapId, hTr, hDet] at hEval
      simpa using hEval.symm.trans hDetVanish
    by_cases hScalarNull : scalar = 0
    · rw [hScalarNull] at hPoly
      norm_num at hPoly
    · let leftRoot : K := -scalar⁻¹
      let rightRoot : K := trVal - leftRoot
      apply hMiss leftRoot rightRoot
      refine Prod.ext (by ring) ?_
      have hProd : leftRoot * rightRoot = detVal := by
        dsimp only [leftRoot, rightRoot]
        have hRearr : detVal * scalar ^ 2 = -(1 + trVal * scalar) :=
          eq_neg_of_add_eq_zero_left (by linear_combination hPoly)
        have hScSq : scalar ^ 2 ≠ 0 := pow_ne_zero 2 hScalarNull
        calc
          -scalar⁻¹ * (trVal - -scalar⁻¹) = -(1 + trVal * scalar) * (scalar ^ 2)⁻¹ := by
            field_simp [hScalarNull]
            ring
          _ = (detVal * scalar ^ 2) * (scalar ^ 2)⁻¹ := by rw [← hRearr]
          _ = detVal := by rw [mul_assoc, mul_inv_cancel₀ hScSq, mul_one]
      exact hProd
  have hSqNe : mat * mat ≠ 0 := by
    intro hSqNull
    have hTopLeftNull : (mat * mat) 0 0 = 0 := congrFun (congrFun hSqNull 0) 0
    have hBotLeftNull : (mat * mat) 1 0 = 0 := congrFun (congrFun hSqNull 1) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hTopLeftNull hBotLeftNull
    simp [mat] at hTopLeftNull hBotLeftNull
    exact hMiss 0 0 (by simp [hBotLeftNull, hTopLeftNull])
  refine ⟨mat, fiberShear_isQuadratic mat, (fiberShear_bijective_iff mat).mpr hAllNonsing, ?_, ?_⟩
  · intro hTame
    exact hSqNe ((fiberShear_tameEquiv_id_iff mat).mp hTame)
  · intro hPaper
    exact hSqNe ((fiberShear_paperEquiv_id_iff mat).mp hPaper)

end QuadraticPermutationEquivalence
