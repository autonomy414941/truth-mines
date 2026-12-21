module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTateElements
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.Fricke
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The weight-two Mazur–Tate functional equation

At a conductor m prime to N, Fricke reverses the cusp edge and sends the
residue a to (−Na)⁻¹. The corresponding native group-ring identity is the
weight-two functional equation of Ota, *On the rank-part of the Mazur–Tate
refined conjecture for higher weight modular forms*, §2.3. We use all units
and all integral symbols; the special case of a Fricke eigensymbol has the
usual scalar sign.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate

open HeckeMatrix IntegralFricke OrdinarySymbolMeasure

/-- The minus level, viewed as an actual unit at a prime-to-level conductor. -/
def negLevelUnit (N m : ℕ) (hNm : Nat.Coprime N m) : (ZMod m)ˣ :=
  -ZMod.unitOfCoprime N hNm

@[simp] theorem negLevelUnit_val (N m : ℕ) (hNm : Nat.Coprime N m) :
    (negLevelUnit N m hNm : ZMod m) = -(N : ZMod m) := by
  unfold negLevelUnit
  rw [Units.val_neg,ZMod.coe_unitOfCoprime]

/-- The involutive reciprocal permutation of unit residues. -/
def frickeResidue (N m : ℕ) (hNm : Nat.Coprime N m) (u : (ZMod m)ˣ) : (ZMod m)ˣ :=
  (negLevelUnit N m hNm)⁻¹ * u⁻¹

private theorem frickeResidue_congruence (N m : ℕ) (hNm : Nat.Coprime N m) (u : (ZMod m)ˣ) :
    -(N : ZMod m)*(u : ZMod m)*(frickeResidue N m hNm u : ZMod m) = 1 := by
  have he : negLevelUnit N m hNm * u * frickeResidue N m hNm u = 1 := by
    simp [frickeResidue, mul_assoc]
  simpa only [Units.val_mul,Units.val_one,negLevelUnit_val] using
    congrArg (fun u : (ZMod m)ˣ ↦ (u : ZMod m)) he

private theorem reciprocityProduct (N m u v d : ℕ) (h : m*d = 1+N*u*v) :
    (reciprocitySL N m u v d h : Mat2)*frickeMatrix N =
      !![(N : ℤ)*u, -(d : ℤ); (N : ℤ)*m, -(N : ℤ)*v] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reciprocitySL,frickeMatrix,Matrix.mul_apply,
    Fin.sum_univ_two,mul_comm]

private theorem infty_val : (maninCuspAt 1).val = (OnePoint.infty : OnePoint ℝ) := by
  rw [← map_one projectiveModularQuotient, maninCuspAt_integral_val]
  simp

private theorem reciprocity_infty (N m u v d : ℕ) [NeZero N] [NeZero m] (h : m*d = 1+N*u*v)
    (hA : ((reciprocitySL N m u v d h : Mat2)*frickeMatrix N).det ≠ 0) :
    rationalCuspTranslate (ratGL ((reciprocitySL N m u v d h : Mat2)*frickeMatrix N) hA)
      (maninCuspAt 1) = rationalCusp ((u : ℚ)/m) := by
  apply Subtype.ext
  rw [rationalCuspTranslate_val,infty_val,OnePoint.smul_infty_eq_ite]
  simp only [ratGL_real_entry,reciprocityProduct]
  change (if (((N : ℤ)*m : ℤ) : ℝ) = 0 then (OnePoint.infty : OnePoint ℝ)
      else (((((N : ℤ)*u : ℤ) : ℝ) / (((N : ℤ)*m : ℤ) : ℝ) : ℝ) : OnePoint ℝ)) =
    (((((u : ℚ)/m : ℚ) : ℝ)) : OnePoint ℝ)
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp only [Int.cast_mul,Int.cast_natCast,Rat.cast_div,Rat.cast_natCast,ite_eq_right (mul_ne_zero hN hm)]
  congr 1
  field_simp

private theorem reciprocity_to_infty (N m u v d : ℕ) [NeZero N] [NeZero m] (h : m*d = 1+N*u*v)
    (hA : ((reciprocitySL N m u v d h : Mat2)*frickeMatrix N).det ≠ 0) :
    rationalCuspTranslate (ratGL ((reciprocitySL N m u v d h : Mat2)*frickeMatrix N) hA)
      (rationalCusp ((v : ℚ)/m)) = maninCuspAt 1 := by
  apply Subtype.ext
  rw [rationalCuspTranslate_val,infty_val]
  change ((ratGL _ hA).map (Rat.castHom ℝ)) • (((((v : ℚ)/m : ℚ) : ℝ)) : OnePoint ℝ) = OnePoint.infty
  rw [OnePoint.smul_some_eq_ite]
  apply ite_eq_left
  rw [ratGL_real_entry,ratGL_real_entry,reciprocityProduct]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  change (((N : ℤ)*m : ℤ) : ℝ) * (((v : ℚ)/m : ℚ) : ℝ) + ((-(N : ℤ)*v : ℤ) : ℝ) = 0
  push_cast
  field_simp
  ring

/-- On the oriented rational cusp edge, the native Fricke involution
reverses the edge and uses the exact reciprocal residue (−Nu)⁻¹. -/
theorem weightTwoFricke_rational_edge (N m : ℕ) [NeZero N] [NeZero m]
    (hNm : Nat.Coprime N m) (u : (ZMod m)ˣ) :
    weightTwoFricke N (weightTwoCuspEdge N (maninCuspAt 1) (rationalCusp (((u : ZMod m).val : ℚ)/m))) =
      -weightTwoCuspEdge N (maninCuspAt 1)
        (rationalCusp (((frickeResidue N m hNm u : ZMod m).val : ℚ)/m)) := by
  let v := frickeResidue N m hNm u
  have h := frickeResidue_congruence N m hNm u
  have hp : -(N : ZMod m)*(v : ZMod m)*(u : ZMod m) = 1 := by
    simpa only [mul_assoc,mul_comm (v : ZMod m) (u : ZMod m)] using h
  obtain ⟨d,hd⟩ := reciprocal_lift hp
  let g := reciprocitySL N m (v : ZMod m).val (u : ZMod m).val d hd
  have hg := reciprocitySL_mem hd
  change weightTwoFricke N (cuspQ N (cuspDivisorFromInfty (rationalCusp (((u : ZMod m).val : ℚ)/m)) -
    cuspDivisorFromInfty (maninCuspAt 1))) = _
  rw [weightTwoFricke_mk_left N g hg]
  unfold matrixAct
  rw [rationalDegreeZeroRep_edge,reciprocity_infty,reciprocity_to_infty]
  change cuspQ N (cuspDivisorFromInfty (maninCuspAt 1) -
    cuspDivisorFromInfty (rationalCusp (((v : ZMod m).val : ℚ)/m))) =
    -(cuspQ N (cuspDivisorFromInfty (rationalCusp (((v : ZMod m).val : ℚ)/m)) -
      cuspDivisorFromInfty (maninCuspAt 1)))
  rw [← map_neg,neg_sub]

variable (R : Type*) [CommRing R]

/-- The group-ring involution on the standard basis is inversion of units. -/
def invertTheta (m : ℕ) : MonoidAlgebra R (ZMod m)ˣ →+* MonoidAlgebra R (ZMod m)ˣ :=
  MonoidAlgebra.mapDomainRingHom R invMonoidHom

@[simp] theorem invertTheta_coeff (m : ℕ) (x : MonoidAlgebra R (ZMod m)ˣ) (u : (ZMod m)ˣ) :
    (invertTheta R m x).coeff u = x.coeff u⁻¹ := by
  change Finsupp.mapDomain (fun v : (ZMod m)ˣ ↦ v⁻¹) x.coeff u = _
  simpa only [inv_inv] using
    Finsupp.mapDomain_apply_of_injective (fun a b (h : a⁻¹ = b⁻¹) ↦ inv_injective h) x.coeff u⁻¹

/-- Coefficient form of Fricke's reciprocity, before collecting into
a group-ring identity. -/
theorem thetaAtConductor_fricke_coeff (N m : ℕ) [NeZero N] [NeZero m] (hNm : Nat.Coprime N m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : (ZMod m)ˣ) :
    (thetaAtConductor R N m (φ.comp (weightTwoFricke N))).coeff u =
      -(thetaAtConductor R N m φ).coeff (frickeResidue N m hNm u) := by
  simp only [thetaAtConductor_coeff,symbolAt,LinearMap.comp_apply,weightTwoFricke_rational_edge N m hNm u,
    map_neg]

/-- The functional equation in the actual finite group ring, with no
eigenform, ordinarity or modularity hypothesis. -/
theorem thetaAtConductor_fricke (N m : ℕ) [NeZero N] [NeZero m] (hNm : Nat.Coprime N m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    thetaAtConductor R N m (φ.comp (weightTwoFricke N)) =
      -(MonoidAlgebra.single (negLevelUnit N m hNm)⁻¹ 1 * invertTheta R m (thetaAtConductor R N m φ)) := by
  ext u
  rw [thetaAtConductor_fricke_coeff R N m hNm φ u]
  simp only [MonoidAlgebra.coeff_neg,Finsupp.neg_apply,MonoidAlgebra.coeff_single_mul_apply,one_mul,
    invertTheta_coeff,inv_inv,_root_.mul_inv_rev,frickeResidue,mul_comm]

variable (p : ℕ) [Fact p.Prime]

omit [Fact (Nat.Prime p)] in
private theorem reduce_negLevelUnit (N n : ℕ) (hNp : Nat.Coprime N p) :
    reduce p n (negLevelUnit N (p^(n+1)) (hNp.pow_right _)) =
      negLevelUnit N (p^n) (hNp.pow_right _) := by
  apply Units.ext
  change ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))
    (negLevelUnit N (p^(n+1)) (hNp.pow_right _) : ZMod (p^(n+1))) = _
  rw [negLevelUnit_val,negLevelUnit_val,map_neg,map_natCast]

omit [Fact (Nat.Prime p)] in
private theorem reduce_frickeResidue (N n : ℕ) (hNp : Nat.Coprime N p) (u : CycUnits p (n+1)) :
    reduce p n (frickeResidue N (p^(n+1)) (hNp.pow_right _) u) =
      frickeResidue N (p^n) (hNp.pow_right _) (reduce p n u) := by
  simp only [frickeResidue,map_mul,map_inv]
  rw [reduce_negLevelUnit p N n hNp]

private theorem theta_fricke_coeff (N n : ℕ) [NeZero N] (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : CycUnits p n) :
    (theta p R N n (φ.comp (weightTwoFricke N))).coeff u =
      -(theta p R N n φ).coeff (frickeResidue N (p^n) (hNp.pow_right _) u) := by
  simpa only [theta_coeff,thetaAtConductor_coeff,Nat.cast_pow] using
    (thetaAtConductor_fricke_coeff R N (p^n) (hNp.pow_right _) φ u)

/-- Stabilization is compatible with the reciprocal Fricke permutation
at every positive conductor. The lower-level transfer has the same
permutation because reduction of units commutes with it. -/
theorem stabilizedTheta_fricke_coeff (N n : ℕ) [NeZero N] (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (α : Rˣ) (u : CycUnits p (n+1)) :
    (stabilizedTheta p R N n (φ.comp (weightTwoFricke N)) α).coeff u =
      -(stabilizedTheta p R N n φ α).coeff (frickeResidue N (p^(n+1)) (hNp.pow_right _) u) := by
  rw [stabilizedTheta_coeff_reduce,stabilizedTheta_coeff_reduce,theta_fricke_coeff R p N _ hNp,
    theta_fricke_coeff R p N _ hNp,reduce_frickeResidue p N n hNp]
  ring

/-- The finite group-ring functional equation also holds for the norm-
compatible stabilized theta family. -/
theorem stabilizedTheta_fricke (N n : ℕ) [NeZero N] (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (α : Rˣ) :
    stabilizedTheta p R N n (φ.comp (weightTwoFricke N)) α =
      -(MonoidAlgebra.single (negLevelUnit N (p^(n+1)) (hNp.pow_right _))⁻¹ 1 *
        invertTheta R (p^(n+1)) (stabilizedTheta p R N n φ α)) := by
  ext u
  rw [stabilizedTheta_fricke_coeff R p N n hNp φ α u]
  simp only [MonoidAlgebra.coeff_neg,Finsupp.neg_apply,MonoidAlgebra.coeff_single_mul_apply,one_mul,
    invertTheta_coeff,inv_inv,_root_.mul_inv_rev,frickeResidue,mul_comm]

end TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate
