module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RegulatorLattice
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.Transport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwistPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exact quadratic comparison for Néron–Tate regulators

The two actual base and twist point families are orthogonal over a
quadratic extension. Relative heights scale by the extension degree and
the regulator on a larger lattice is related by the actual index squared.
No finite generation of the ambient group is assumed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist

open WeierstrassCurve WeierstrassCurve.Affine
open Filter Topology
open scoped WeierstrassCurve.Affine Matrix
open TruthMines.Core.NumberTheory.Arith (logHeight₁_algebraMap_eq_finrank_mul)

variable {K L : Type*} [Field K] [Field L] [NumberField L] [DecidableEq L] [Algebra K L]

private theorem logHeight₁_ringEquiv {L : Type*} [Field L] [NumberField L]
    (g : L ≃+* L) (x : L) : Height.logHeight₁ (g x) = Height.logHeight₁ x := by
  let A : Algebra L L := g.toRingHom.toAlgebra
  have hbij : Function.Bijective (@algebraMap L L _ _ A) := g.bijective
  have hr := @Module.finrank_of_bijective_algebraMap L L _ _ A _ hbij
  have h := @logHeight₁_algebraMap_eq_finrank_mul L L _ _ _ _ A x
  rw [hr, Nat.cast_one, one_mul] at h
  exact h

private theorem naiveHeight_pointAut (W : WeierstrassCurve K) (g : L ≃ₐ[K] L)
    (P : (W.baseChange L).toAffine.Point) :
    Point.naiveHeight (pointAut W g P) = Point.naiveHeight P := by
  cases P with
  | zero =>
    change Point.naiveHeight (pointAut W g 0) =
      Point.naiveHeight (0 : (W.baseChange L).toAffine.Point)
    rw [map_zero]
  | some x y h =>
    rw [pointAut, Point.map_some, Point.naiveHeight_eq_logHeight₁,
      Point.naiveHeight_eq_logHeight₁]
    exact logHeight₁_ringEquiv g.toRingEquiv x

private theorem height_pointAut (W : WeierstrassCurve K) [W.IsElliptic]
    (g : L ≃ₐ[K] L) (P : (W.baseChange L).toAffine.Point) :
    numberFieldNeronTateHeight (W.baseChange L) (pointAut W g P) =
      numberFieldNeronTateHeight (W.baseChange L) P := by
  have hfun :
      (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
        Point.naiveHeight ((2 ^ n) • pointAut W g P)) =
      (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P)) := by
    funext n
    rw [← map_nsmul, naiveHeight_pointAut]
  exact tendsto_nhds_unique
    (hfun ▸ tendsto_numberFieldNeronTateHeight (W.baseChange L) (pointAut W g P))
    (tendsto_numberFieldNeronTateHeight (W.baseChange L) P)

private theorem pairing_pointAut (W : WeierstrassCurve K) [W.IsElliptic]
    (g : L ≃ₐ[K] L) (P Q : (W.baseChange L).toAffine.Point) :
    numberFieldNeronTatePairing (W.baseChange L) (pointAut W g P) (pointAut W g Q) =
      numberFieldNeronTatePairing (W.baseChange L) P Q := by
  unfold numberFieldNeronTatePairing
  simp only [← map_add, height_pointAut]

private theorem pairing_fixed_antiFixed (W : WeierstrassCurve K) [W.IsElliptic]
    (g : L ≃ₐ[K] L) (P Q : (W.baseChange L).toAffine.Point)
    (hP : pointAut W g P = P) (hQ : pointAut W g Q = -Q) :
    numberFieldNeronTatePairing (W.baseChange L) P Q = 0 := by
  have h := pairing_pointAut W g P Q
  rw [hP, hQ] at h
  have ht : numberFieldNeronTatePairing (W.baseChange L) P (-Q) =
      -numberFieldNeronTatePairing (W.baseChange L) P Q := by
    rw [numberFieldNeronTatePairing_comm _ P (-Q), numberFieldNeronTatePairing_neg_left,
      numberFieldNeronTatePairing_comm _ Q P]
  rw [ht] at h
  exact (neg_eq_self.mp h)

private theorem pairing_curve_eq {U V : WeierstrassCurve L}
    [U.IsElliptic] [V.IsElliptic] (h : U = V) (P Q : U.toAffine.Point) :
    numberFieldNeronTatePairing V
      (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine h) P)
      (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine h) Q) =
    numberFieldNeronTatePairing U P Q := by
  subst V
  have same (T : U.toAffine.Point) :
      affineCurveEqPointEquiv (rfl : U.toAffine = U.toAffine) T = T := by
    cases T <;> rfl
  rw [same, same]

private theorem short_twist_pairing_transport
    (A B e : K) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K L e)
    (P Q : ((shortWeierstrassCurve A B).baseChange L).toAffine.Point) :
    let _ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
      short_twist_elliptic A B e he
    numberFieldNeronTatePairing ((shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).baseChange L)
      (short_twist_transport A B e s hs0 hs P)
      (short_twist_transport A B e s hs0 hs Q) =
    numberFieldNeronTatePairing ((shortWeierstrassCurve A B).baseChange L) P Q := by
  let _ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
    short_twist_elliptic A B e he
  let T := (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).baseChange L
  let C : VariableChange L := ⟨Units.mk0 s hs0, 0, 0, 0⟩
  have h := (short_twist_change A B e s hs0 hs).symm
  let F := affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine h)
  exact (numberFieldNeronTatePairing_variableChange C T (F P) (F Q)).trans
    (pairing_curve_eq h P Q)

private theorem regulator_orthogonal_concat (W : WeierstrassCurve L) [W.IsElliptic]
    {r n : ℕ} (P : Fin r → W.toAffine.Point) (Q : Fin n → W.toAffine.Point)
    (h : ∀ i j, numberFieldNeronTatePairing W (P i) (Q j) = 0) :
    numberFieldBsdRegulator W (Fin.addCases P Q) =
      numberFieldBsdRegulator W P * numberFieldBsdRegulator W Q := by
  have h' (i : Fin n) (j : Fin r) : numberFieldNeronTatePairing W (Q i) (P j) = 0 :=
    (numberFieldNeronTatePairing_comm W (Q i) (P j)).trans (h j i)
  have hb : (numberFieldBsdHeightMatrix W (Fin.addCases P Q)).submatrix
      finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (numberFieldBsdHeightMatrix W P) 0 0
        (numberFieldBsdHeightMatrix W Q) := by
    ext i j
    cases i <;> cases j <;>
      simp [numberFieldBsdHeightMatrix, Matrix.fromBlocks,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, h, h']
  have hd := congrArg Matrix.det hb
  simpa only [numberFieldBsdRegulator, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁] using hd

private theorem short_twist_joined_scaled [DecidableEq K] [NumberField K] {r n : ℕ}
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (A B e : K) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e)
    (P : Fin r → (shortWeierstrassCurve A B).toAffine.Point)
    (Q : Fin n → (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point) :
    let _ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
      short_twist_elliptic A B e he
    numberFieldBsdRegulator ((shortWeierstrassCurve A B).baseChange L)
      (short_twist_joined A B e s hs0 hs P Q) =
    (2 : ℝ) ^ (r + n) * numberFieldBsdRegulator (shortWeierstrassCurve A B) P *
      numberFieldBsdRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) Q := by
  let W := shortWeierstrassCurve A B
  let V := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let _ : V.IsElliptic := short_twist_elliptic A B e he
  let F := short_twist_transport A B e s hs0 hs
  let P' : Fin r → (W.baseChange L).toAffine.Point := fun i ↦ baseChangePointHom L W (P i)
  let Q' : Fin n → (W.baseChange L).toAffine.Point :=
    fun i ↦ F.symm (baseChangePointHom L V (Q i))
  have horth (i : Fin r) (j : Fin n) :
      numberFieldNeronTatePairing (W.baseChange L) (P' i) (Q' j) = 0 :=
    pairing_fixed_antiFixed W g _ _
      (pointAut_baseChangePointHom W g (P i))
      (original_image_of_twist_is_anti A B e s hs0 hs g hsg (Q j))
  have hmat : numberFieldBsdHeightMatrix (W.baseChange L) Q' =
      (2 : ℝ) • numberFieldBsdHeightMatrix V Q := by
    ext i j
    simp only [numberFieldBsdHeightMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have ht := short_twist_pairing_transport A B e he s hs0 hs (Q' i) (Q' j)
    change numberFieldNeronTatePairing (V.baseChange L) (F (Q' i)) (F (Q' j)) =
      numberFieldNeronTatePairing (W.baseChange L) (Q' i) (Q' j) at ht
    simp only [Q', AddEquiv.apply_symm_apply] at ht
    rw [← ht, numberFieldNeronTatePairing_baseChange, d, Nat.cast_ofNat]
  have hdet : numberFieldBsdRegulator (W.baseChange L) Q' =
      (2 : ℝ) ^ n * numberFieldBsdRegulator V Q := by
    rw [numberFieldBsdRegulator, hmat, Matrix.det_smul, Fintype.card_fin, numberFieldBsdRegulator]
  change numberFieldBsdRegulator (W.baseChange L) (Fin.addCases P' Q') =
    (2 : ℝ) ^ (r + n) * numberFieldBsdRegulator W P * numberFieldBsdRegulator V Q
  rw [regulator_orthogonal_concat _ P' Q' horth, hdet,
    show numberFieldBsdRegulator (W.baseChange L) P' =
      (Module.finrank K L : ℝ) ^ r * numberFieldBsdRegulator W P from
      numberFieldBsdRegulator_baseChange W P, d, Nat.cast_ofNat, pow_add]
  ring

private theorem independent_from_regulator_nonzero
    (W : WeierstrassCurve L) [W.IsElliptic] {r : ℕ} (P : Fin r → W.toAffine.Point)
    (hd : numberFieldBsdRegulator W P ≠ 0) : LinearIndependent ℤ P := by
  refine Fintype.linearIndependent_iff.mpr (fun c hc i ↦ ?_)
  let M := numberFieldBsdHeightMatrix W P
  have hz (R : W.toAffine.Point) : numberFieldNeronTatePairing W R 0 = 0 :=
    (numberFieldNeronTatePairing_comm W R 0).trans (numberFieldNeronTatePairing_zero_left W R)
  have hzero : M *ᵥ (fun j ↦ (c j : ℝ)) = 0 := by
    ext j
    have hsum := numberFieldNeronTatePairing_sum_right W (P j) Finset.univ
      (fun k : Fin r ↦ c k • P k)
    rw [hc, hz] at hsum
    simp only [numberFieldNeronTatePairing_zsmul_right] at hsum
    simpa only [M, Matrix.mulVec, dotProduct, Pi.zero_apply, numberFieldBsdHeightMatrix,
      Matrix.of_apply, mul_comm] using hsum.symm
  have hinj : Function.Injective M.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hd
  have hz' : M.mulVecLin (fun j ↦ (c j : ℝ)) = M.mulVecLin 0 :=
    hzero.trans (Matrix.mulVec_zero M).symm
  have hi : (c i : ℝ) = 0 := by
    simpa only [Pi.zero_apply] using congrFun (hinj hz') i
  exact_mod_cast hi

private theorem short_twist_regulator_indexed [DecidableEq K] [NumberField K] {r n : ℕ}
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (A B e : K) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e)
    (P : Fin r → (shortWeierstrassCurve A B).toAffine.Point)
    (Q : Fin n → (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point)
    (G : Fin (r + n) → ((shortWeierstrassCurve A B).baseChange L).toAffine.Point)
    (hP : LinearIndependent ℤ P) (hQ : LinearIndependent ℤ Q) (hG : LinearIndependent ℤ G)
    (hH : pointLattice ((shortWeierstrassCurve A B).baseChange L)
      (short_twist_joined A B e s hs0 hs P Q) ≤
      pointLattice ((shortWeierstrassCurve A B).baseChange L) G) :
    let _ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
      short_twist_elliptic A B e he
    (((pointLattice ((shortWeierstrassCurve A B).baseChange L)
      (short_twist_joined A B e s hs0 hs P Q)).relIndex
      (pointLattice ((shortWeierstrassCurve A B).baseChange L) G)) : ℝ) ^ 2 *
      numberFieldBsdRegulator ((shortWeierstrassCurve A B).baseChange L) G =
    (2 : ℝ) ^ (r + n) * numberFieldBsdRegulator (shortWeierstrassCurve A B) P *
      numberFieldBsdRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) Q := by
  let _ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
    short_twist_elliptic A B e he
  have hscl := short_twist_joined_scaled d g A B e he s hs0 hsg hs P Q
  have hpos : 0 < numberFieldBsdRegulator ((shortWeierstrassCurve A B).baseChange L)
      (short_twist_joined A B e s hs0 hs P Q) := by
    rw [hscl]
    exact mul_pos (mul_pos (pow_pos (by norm_num) _)
      (numberFieldBsdRegulator_pos (shortWeierstrassCurve A B) hP))
      (numberFieldBsdRegulator_pos (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) hQ)
  exact (numberFieldBsdRegulator_eq_relIndex_sq_of_le
    ((shortWeierstrassCurve A B).baseChange L) G (short_twist_joined A B e s hs0 hs P Q)
    hG (independent_from_regulator_nonzero _ _ hpos.ne') hH).symm.trans hscl

private def point_quotient_equiv {U V : WeierstrassCurve L}
    (E : U.toAffine.Point ≃+ V.toAffine.Point) : PointsModTorsion U ≃+ PointsModTorsion V :=
  QuotientAddGroup.congr _ _ E E.map_torsion

omit [NumberField L] in
private theorem point_quotient_equiv_on_points {U V : WeierstrassCurve L}
    (E : U.toAffine.Point ≃+ V.toAffine.Point) (P : U.toAffine.Point) :
    point_quotient_equiv E (modTorsion U P) = modTorsion V (E P) :=
  rfl

omit [NumberField L] in
private theorem point_lattice_equiv_map {U V : WeierstrassCurve L} {r : ℕ}
    (E : U.toAffine.Point ≃+ V.toAffine.Point) (P : Fin r → U.toAffine.Point) :
    (pointLattice U P).map (point_quotient_equiv E).toAddMonoidHom =
    pointLattice V (E ∘ P) := by
  let F := (point_quotient_equiv E).toIntLinearEquiv.toLinearMap
  rw [pointLattice_eq_span, pointLattice_eq_span]
  change ((Submodule.span ℤ (Set.range (modTorsion U ∘ P))).map F).toAddSubgroup = _
  have h : F ∘ (modTorsion U ∘ P) = modTorsion V ∘ (E ∘ P) := by
    funext i
    exact point_quotient_equiv_on_points E (P i)
  rw [Submodule.map_span, ← Set.range_comp (F : PointsModTorsion U → PointsModTorsion V)
    (modTorsion U ∘ P), h]

omit [NumberField L] in
private theorem point_lattice_equiv_relIndex {U V : WeierstrassCurve L} {r n : ℕ}
    (E : U.toAffine.Point ≃+ V.toAffine.Point) (P : Fin r → U.toAffine.Point)
    (Q : Fin n → U.toAffine.Point) :
    (pointLattice V (E ∘ Q)).relIndex (pointLattice V (E ∘ P)) =
      (pointLattice U Q).relIndex (pointLattice U P) := by
  rw [← point_lattice_equiv_map E Q, ← point_lattice_equiv_map E P]
  exact AddSubgroup.relIndex_map_map_of_injective
    (f := (point_quotient_equiv E).toAddMonoidHom) _ _ (point_quotient_equiv E).injective

private theorem curve_model_regulator {F : Type*} [Field F] [NumberField F] [DecidableEq F]
    {U V : WeierstrassCurve F} [U.IsElliptic] [V.IsElliptic]
    (C : VariableChange F) (h : C • V = U) {r : ℕ} (P : Fin r → U.toAffine.Point) :
    numberFieldBsdRegulator V (curve_model_equiv C h ∘ P) =
      numberFieldBsdRegulator U P := by
  subst U
  have same (T : (C • V).toAffine.Point) :
      affineCurveEqPointEquiv (rfl : (C • V).toAffine = (C • V).toAffine) T = T := by cases T <;> rfl
  have hh : curve_model_equiv C (rfl : C • V = C • V) ∘ P =
      (fun i ↦ variableChangePointEquiv C V (P i)) := by
    funext i
    change variableChangePointEquiv C V (affineCurveEqPointEquiv
      (rfl : (C • V).toAffine = (C • V).toAffine) (P i)) = _
    rw [same]
  rw [hh]
  exact numberFieldBsdRegulator_variableChange C V P

/-- The exact quadratic regulator comparison for genuine nested point lattices.
The relative height scales by the extension degree on each orthogonal block;
the actual subgroup index scales the determinant by its square. -/
theorem regulator_relIndex_sq_quadratic [DecidableEq K] [NumberField K] {r n : ℕ}
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e)
    (P : Fin r → W.toAffine.Point)
    (Q : Fin n → (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point)
    (G : Fin (r+n) → (W.baseChange L).toAffine.Point)
    (hP : LinearIndependent ℤ P) (hQ : LinearIndependent ℤ Q) (hG : LinearIndependent ℤ G)
    (hH : pointLattice (W.baseChange L) (model_twist_joined W C A B e hm s hs0 hs P Q) ≤
      pointLattice (W.baseChange L) G) :
    let _ : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
    let _ : (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic :=
      short_twist_elliptic A B e he
    (((pointLattice (W.baseChange L) (model_twist_joined W C A B e hm s hs0 hs P Q)).relIndex
      (pointLattice (W.baseChange L) G)) : ℝ)^2 * numberFieldBsdRegulator (W.baseChange L) G =
    (2 : ℝ)^(r+n) * numberFieldBsdRegulator W P *
      numberFieldBsdRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) Q := by
  let S := shortWeierstrassCurve A B
  let V := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let _ : S.IsElliptic := by
    change (shortWeierstrassCurve A B).IsElliptic
    rw [← hm]
    infer_instance
  let _ : V.IsElliptic := short_twist_elliptic A B e he
  let E := curve_model_equiv C hm
  let E' := curve_model_equiv (C.baseChange L) (model_baseChange C hm)
  let P0 : Fin r → S.toAffine.Point := E.symm ∘ P
  let G0 : Fin (r+n) → (S.baseChange L).toAffine.Point := E'.symm ∘ G
  let H0 := short_twist_joined A B e s hs0 hs P0 Q
  have hPP : E ∘ P0 = P := by
    funext j
    exact E.apply_symm_apply (P j)
  have hGG : E' ∘ G0 = G := by
    funext j
    exact E'.apply_symm_apply (G j)
  have hP0 : LinearIndependent ℤ P0 := hP.map'
    E.symm.toAddMonoidHom.toIntLinearMap (LinearMap.ker_eq_bot.mpr E.symm.injective)
  have hG0 : LinearIndependent ℤ G0 := hG.map'
    E'.symm.toAddMonoidHom.toIntLinearMap (LinearMap.ker_eq_bot.mpr E'.symm.injective)
  have hH0 : pointLattice (S.baseChange L) H0 ≤ pointLattice (S.baseChange L) G0 := by
    apply (AddSubgroup.map_le_map_iff_of_injective
      (f := (point_quotient_equiv E').toAddMonoidHom) (point_quotient_equiv E').injective).mp
    rw [point_lattice_equiv_map E' H0, point_lattice_equiv_map E' G0, hGG]
    exact hH
  have hi := point_lattice_equiv_relIndex E' G0 H0
  rw [hGG] at hi
  have hRW := curve_model_regulator C hm P0
  rw [hPP] at hRW
  have hRG := curve_model_regulator (C.baseChange L) (model_baseChange C hm) G0
  rw [hGG] at hRG
  change (((pointLattice (W.baseChange L) (E' ∘ H0)).relIndex
    (pointLattice (W.baseChange L) G)) : ℝ)^2 * numberFieldBsdRegulator (W.baseChange L) G =
      (2 : ℝ)^(r+n) * numberFieldBsdRegulator W P * numberFieldBsdRegulator V Q
  rw [hi, hRW, hRG]
  exact short_twist_regulator_indexed d g A B e he s hs0 hsg hs P0 Q G0 hP0 hQ hG0 hH0

end TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
