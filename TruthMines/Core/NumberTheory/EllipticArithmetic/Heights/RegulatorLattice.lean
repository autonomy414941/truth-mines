module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Néron–Tate regulators of sublattices

We use the actual point group of a Mathlib Weierstrass curve over a number
field, and the existing relative height normalization. Integer changes of
generators act on the height matrix by congruence. The lattice index is the
absolute determinant in a basis, giving the square-index law for regulators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve Matrix
open scoped Matrix BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- The Néron–Tate pairing annihilates torsion in the first variable. -/
theorem numberFieldNeronTatePairing_eq_zero_of_torsion (W : WeierstrassCurve K) [W.IsElliptic]
    {P : W.toAffine.Point} (hP : IsOfFinAddOrder P) (Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W P Q = 0 := by
  obtain ⟨n,hn,hzero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
  have H := numberFieldNeronTatePairing_nsmul_left W n P Q
  rw [hzero, numberFieldNeronTatePairing_zero_left] at H
  exact (mul_eq_zero.mp H.symm).resolve_left (by exact_mod_cast hn.ne')

/-- Apply an integer coordinate matrix to a tuple of actual points, column by column. -/
def linearCombinationTuple (W : WeierstrassCurve K) {r : ℕ}
    (P : Fin r → W.toAffine.Point) (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    W.toAffine.Point :=
  ∑ i : Fin r, A i j • P i

/-- A change of generators acts by Gram congruence on the canonical height pairing. -/
theorem numberFieldBsdHeightMatrix_linearCombinationTuple (W : WeierstrassCurve K)
    [W.IsElliptic] {r : ℕ} (P : Fin r → W.toAffine.Point) (A : Matrix (Fin r) (Fin r) ℤ) :
    numberFieldBsdHeightMatrix W (linearCombinationTuple W P A) =
      (A.map (Int.cast : ℤ → ℝ))ᵀ *
        (numberFieldBsdHeightMatrix W P * A.map (Int.cast : ℤ → ℝ)) := by
  ext i j
  simp only [numberFieldBsdHeightMatrix, Matrix.of_apply, linearCombinationTuple,
    numberFieldNeronTatePairing_sum_left, numberFieldNeronTatePairing_sum_right,
    numberFieldNeronTatePairing_zsmul_left, numberFieldNeronTatePairing_zsmul_right,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl (fun l _ ↦ ?_))
  ring

/-- The determinant version of the change-of-generators formula. -/
theorem numberFieldBsdRegulator_linearCombinationTuple (W : WeierstrassCurve K)
    [W.IsElliptic] {r : ℕ} (P : Fin r → W.toAffine.Point) (A : Matrix (Fin r) (Fin r) ℤ) :
    numberFieldBsdRegulator W (linearCombinationTuple W P A) =
      (A.det : ℝ)^2 * numberFieldBsdRegulator W P := by
  have hd : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  simp only [numberFieldBsdRegulator, numberFieldBsdHeightMatrix_linearCombinationTuple,
    Matrix.det_mul, Matrix.det_transpose, hd]
  ring


/-- The actual group of points modulo its torsion subgroup. -/
abbrev PointsModTorsion (W : WeierstrassCurve K) :=
  W.toAffine.Point ⧸ AddCommGroup.torsion (W.toAffine.Point)

/-- The native quotient map from the actual Weierstrass point group. -/
abbrev modTorsion (W : WeierstrassCurve K) : W.toAffine.Point →+ PointsModTorsion W :=
  QuotientAddGroup.mk' (AddCommGroup.torsion (W.toAffine.Point))

omit [NumberField K] in
/-- Integral independence is unchanged by passing to the torsion-free point group.
A relation downstairs lifts to a torsion point; a positive integer annihilating
it produces a relation with rescaled coefficients upstairs. -/
theorem linearIndependent_modTorsion_iff (W : WeierstrassCurve K) {r : ℕ}
    (P : Fin r → W.toAffine.Point) :
    LinearIndependent ℤ (modTorsion W ∘ P) ↔ LinearIndependent ℤ P := by
  simp only [Fintype.linearIndependent_iff, Function.comp_apply]
  constructor
  · intro h c hc
    apply h c
    have hc' := congrArg (modTorsion W) hc
    simpa only [map_sum, map_zsmul, map_zero] using hc'
  · intro h c hc i
    have hq : modTorsion W (∑ j, c j • P j) = modTorsion W 0 := by
      simpa only [map_sum, map_zsmul, map_zero] using hc
    have ht : IsOfFinAddOrder (∑ j, c j • P j) := by
      have hm := QuotientAddGroup.eq_iff_sub_mem.mp hq
      exact (AddCommGroup.mem_torsion _).mp (by simpa only [sub_zero] using hm)
    obtain ⟨n,hn,hkill⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    have hc' : ∑ j, ((n : ℤ) * c j) • P j = 0 := by
      calc
        _ = (n : ℤ) • ∑ j, c j • P j := by rw [Finset.smul_sum]; simp only [mul_smul]
        _ = 0 := by simpa only [Nat.cast_smul_eq_nsmul ℤ] using hkill
    exact (mul_eq_zero.mp (h _ hc' i)).resolve_left (by exact_mod_cast hn.ne')

/-- The height pairing depends only on the first point's class modulo torsion. -/
theorem numberFieldNeronTatePairing_congr_left (W : WeierstrassCurve K) [W.IsElliptic]
    {P P' : W.toAffine.Point} (h : modTorsion W P = modTorsion W P') (Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W P Q = numberFieldNeronTatePairing W P' Q := by
  have ht : IsOfFinAddOrder (P - P') :=
    (AddCommGroup.mem_torsion _).mp (QuotientAddGroup.eq_iff_sub_mem.mp h)
  have hz := numberFieldNeronTatePairing_eq_zero_of_torsion W ht Q
  rw [sub_eq_add_neg, numberFieldNeronTatePairing_add_left,
    numberFieldNeronTatePairing_neg_left, ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

/-- The canonical determinant is unchanged by altering point representatives modulo torsion. -/
theorem numberFieldBsdRegulator_congr (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    {P Q : Fin r → W.toAffine.Point} (h : ∀ i, modTorsion W (P i) = modTorsion W (Q i)) :
    numberFieldBsdRegulator W P = numberFieldBsdRegulator W Q := by
  unfold numberFieldBsdRegulator
  congr 1
  ext i j
  simp only [numberFieldBsdHeightMatrix, Matrix.of_apply]
  rw [numberFieldNeronTatePairing_congr_left W (h i),
    numberFieldNeronTatePairing_comm W (Q i) (P j),
    numberFieldNeronTatePairing_congr_left W (h j), numberFieldNeronTatePairing_comm]

private def coordinateMap (W : WeierstrassCurve K) {r : ℕ} (P : Fin r → W.toAffine.Point) :
    (Fin r → ℤ) →ₗ[ℤ] PointsModTorsion W :=
  Fintype.linearCombination ℤ (modTorsion W ∘ P)

/-- The subgroup of the torsion-free point group generated by the given points. -/
@[no_expose] def pointLattice (W : WeierstrassCurve K) {r : ℕ} (P : Fin r → W.toAffine.Point) :
    AddSubgroup (PointsModTorsion W) :=
  (coordinateMap W P).toAddMonoidHom.range

omit [NumberField K] in
theorem pointLattice_eq_span (W : WeierstrassCurve K) {r : ℕ} (P : Fin r → W.toAffine.Point) :
    pointLattice W P = (Submodule.span ℤ (Set.range (modTorsion W ∘ P))).toAddSubgroup := by
  unfold pointLattice
  change (LinearMap.range (coordinateMap W P)).toAddSubgroup = _
  rw [coordinateMap, Fintype.range_linearCombination]

omit [NumberField K] in
private theorem coordinateMap_comp_matrix (W : WeierstrassCurve K) {r : ℕ}
    (P Q : Fin r → W.toAffine.Point) (A : Matrix (Fin r) (Fin r) ℤ)
    (hQ : ∀ j, modTorsion W (Q j) = modTorsion W (linearCombinationTuple W P A j)) :
    (coordinateMap W P).comp A.mulVecLin = coordinateMap W Q := by
  apply (Pi.basisFun ℤ (Fin r)).ext
  intro j
  rw [Pi.basisFun_apply, LinearMap.comp_apply]
  change coordinateMap W P (A *ᵥ Pi.single j 1) = coordinateMap W Q (Pi.single j 1)
  rw [Matrix.mulVec_single_one, coordinateMap, coordinateMap,
    Fintype.linearCombination_apply_single, one_smul, Fintype.linearCombination_apply]
  rw [Function.comp_apply, hQ]
  simp [linearCombinationTuple, map_sum, map_zsmul, Matrix.col, Function.comp_apply]

omit [NumberField K] in
/-- The index of the actual lattices is the absolute determinant of a full-rank coordinate matrix. -/
theorem pointLattice_relIndex_eq_natAbs_det (W : WeierstrassCurve K) {r : ℕ}
    (P Q : Fin r → W.toAffine.Point) (A : Matrix (Fin r) (Fin r) ℤ)
    (hP : LinearIndependent ℤ (modTorsion W ∘ P)) (hA : A.det ≠ 0)
    (hQ : ∀ j, modTorsion W (Q j) = modTorsion W (linearCombinationTuple W P A j)) :
    (pointLattice W Q).relIndex (pointLattice W P) = A.det.natAbs := by
  let f := (coordinateMap W P).toAddMonoidHom
  let l := A.mulVecLin.toAddMonoidHom
  have hf : Function.Injective f :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hP
  have hQmap : l.range.map f = pointLattice W Q := by
    rw [AddMonoidHom.map_range, pointLattice]
    exact congrArg (fun g : (Fin r → ℤ) →ₗ[ℤ] PointsModTorsion W ↦ g.toAddMonoidHom.range)
      (coordinateMap_comp_matrix W P Q A hQ)
  have hPmap : (⊤ : AddSubgroup (Fin r → ℤ)).map f = pointLattice W P := by
    change (⊤ : AddSubgroup (Fin r → ℤ)).map f = f.range
    ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, AddMonoidHom.mem_range]
  rw [← hQmap, ← hPmap, AddSubgroup.relIndex_map_map_of_injective _ _ hf,
    AddSubgroup.relIndex_top_right]
  have hi := Submodule.natAbs_det_equiv A.mulVecLin.range
    (LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hA))
  have hi' : (LinearMap.det A.mulVecLin).natAbs = l.range.index := hi
  rw [← hi']
  exact congrArg Int.natAbs (LinearMap.det_toLin' A)

/-- Finite-index scaling of the Néron–Tate regulator: the actual relative index
of two full-rank point sublattices enters squared. Point representatives may
differ from their integer linear combinations by arbitrary torsion. -/
theorem numberFieldBsdRegulator_eq_relIndex_sq (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P Q : Fin r → W.toAffine.Point) (A : Matrix (Fin r) (Fin r) ℤ)
    (hP : LinearIndependent ℤ (modTorsion W ∘ P)) (hA : A.det ≠ 0)
    (hQ : ∀ j, modTorsion W (Q j) = modTorsion W (linearCombinationTuple W P A j)) :
    numberFieldBsdRegulator W Q =
      ((pointLattice W Q).relIndex (pointLattice W P) : ℝ)^2 * numberFieldBsdRegulator W P := by
  rw [numberFieldBsdRegulator_congr W hQ, numberFieldBsdRegulator_linearCombinationTuple,
    pointLattice_relIndex_eq_natAbs_det W P Q A hP hA hQ]
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- Coordinate-free finite-index scaling for two genuine same-rank lattices of
elliptic points modulo torsion. The coordinate matrix is obtained from the
subgroup inclusion, not supplied as an extra hypothesis. -/
theorem numberFieldBsdRegulator_eq_relIndex_sq_of_le (W : WeierstrassCurve K) [W.IsElliptic]
    {r : ℕ} (P Q : Fin r → W.toAffine.Point)
    (hP : LinearIndependent ℤ P) (hQ : LinearIndependent ℤ Q)
    (hle : pointLattice W Q ≤ pointLattice W P) :
    numberFieldBsdRegulator W Q =
      ((pointLattice W Q).relIndex (pointLattice W P) : ℝ)^2 * numberFieldBsdRegulator W P := by
  have hcoords (i : Fin r) : ∃ c : Fin r → ℤ, coordinateMap W P c = modTorsion W (Q i) := by
    have hi : modTorsion W (Q i) ∈ pointLattice W Q := by
      refine ⟨Pi.single i 1, ?_⟩
      change coordinateMap W Q (Pi.single i 1) = _
      rw [coordinateMap, Fintype.linearCombination_apply_single, one_smul]
      rfl
    exact hle hi
  choose c hc using hcoords
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun j i ↦ c i j)
  have hQ' (i : Fin r) : modTorsion W (Q i) = modTorsion W (linearCombinationTuple W P A i) := by
    simpa only [coordinateMap, Fintype.linearCombination_apply, linearCombinationTuple,
      Matrix.of_apply, A, Function.comp_apply, map_sum, map_zsmul] using (hc i).symm
  have hcomp := coordinateMap_comp_matrix W P Q A hQ'
  have hAinj : Function.Injective A.mulVecLin := by
    intro x y hxy
    apply linearIndependent_iff_injective_fintypeLinearCombination.mp
      ((linearIndependent_modTorsion_iff W Q).2 hQ)
    change coordinateMap W Q x = coordinateMap W Q y
    rw [← hcomp]
    exact congrArg (coordinateMap W P) hxy
  have hA : A.det ≠ 0 := fun hzero ↦
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp ((LinearMap.det_toLin' A).trans hzero))
      (LinearMap.ker_eq_bot.mpr hAinj)
  exact numberFieldBsdRegulator_eq_relIndex_sq W P Q A
    ((linearIndependent_modTorsion_iff W P).2 hP) hA hQ'

/-- In particular, the regulator of a point lattice does not depend on a choice
of basis or of lifts of that basis to actual points. -/
theorem numberFieldBsdRegulator_eq_of_pointLattice_eq (W : WeierstrassCurve K) [W.IsElliptic]
    {r : ℕ} (P Q : Fin r → W.toAffine.Point)
    (hP : LinearIndependent ℤ P) (hQ : LinearIndependent ℤ Q)
    (h : pointLattice W Q = pointLattice W P) :
    numberFieldBsdRegulator W Q = numberFieldBsdRegulator W P := by
  rw [numberFieldBsdRegulator_eq_relIndex_sq_of_le W P Q hP hQ h.le, h,
    AddSubgroup.relIndex_self, Nat.cast_one, one_pow, one_mul]
end TruthMines.Core.NumberTheory.EllipticArithmetic
