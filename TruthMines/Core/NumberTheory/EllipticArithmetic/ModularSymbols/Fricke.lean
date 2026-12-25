module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.HeckeCuspMatrix
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The integral Fricke involution

The rational matrix of determinant N acts on the existing degree-zero
cusp divisors and normalizes the Gamma0 level. Its square is a nonzero
scalar matrix, so its action descends to a genuine integral involution
on the native weight-two Manin coinvariants. The determinant-one auxiliary matrix, integral lift, and reciprocal residue
unit are shared by the Mazur–Tate, primitive-twist, and Sprung reciprocity
proofs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.IntegralFricke

open HeckeMatrix

/-- The usual integral representative of the Fricke involution. -/
def frickeMatrix (N : ℕ) : Mat2 := !![0, -1; (N : ℤ), 0]

theorem frickeMatrix_det (N : ℕ) : (frickeMatrix N).det = (N : ℤ) := by
  simp [frickeMatrix,Matrix.det_fin_two]

theorem frickeMatrix_det_ne (N : ℕ) [NeZero N] : (frickeMatrix N).det ≠ 0 := by
  rw [frickeMatrix_det]
  exact_mod_cast NeZero.ne N

/-- The determinant-one auxiliary level matrix in Fricke's reciprocity. -/
def reciprocitySL (N m u v d : ℕ) (h : m*d = 1+N*u*v) : SL(2,ℤ) :=
  ⟨!![(d : ℤ), (u : ℤ); (N : ℤ)*(v : ℤ), (m : ℤ)], by
    simp [Matrix.det_fin_two]
    have hi : (m : ℤ)*d = 1+(N : ℤ)*u*v := by exact_mod_cast h
    linear_combination hi⟩

theorem reciprocitySL_mem {N m u v d : ℕ} (h : m*d = 1+N*u*v) :
    reciprocitySL N m u v d h ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [reciprocitySL]

/-- The minus level, viewed as an actual unit at a prime-to-level conductor. -/
def negLevelUnit (N m : ℕ) (hNm : Nat.Coprime N m) : (ZMod m)ˣ :=
  -ZMod.unitOfCoprime N hNm

@[simp] theorem negLevelUnit_val (N m : ℕ) (hNm : Nat.Coprime N m) :
    (negLevelUnit N m hNm : ZMod m) = -(N : ZMod m) := by
  unfold negLevelUnit
  rw [Units.val_neg, ZMod.coe_unitOfCoprime]

/-- The involutive reciprocal permutation `u ↦ (-N * u)⁻¹` of unit residues. -/
def frickeResidue (N m : ℕ) (hNm : Nat.Coprime N m) (u : (ZMod m)ˣ) : (ZMod m)ˣ :=
  (negLevelUnit N m hNm)⁻¹ * u⁻¹

theorem frickeResidue_congruence (N m : ℕ) (hNm : Nat.Coprime N m) (u : (ZMod m)ˣ) :
    -(N : ZMod m) * (u : ZMod m) * (frickeResidue N m hNm u : ZMod m) = 1 := by
  have he : negLevelUnit N m hNm * u * frickeResidue N m hNm u = 1 := by
    simp [frickeResidue, mul_assoc]
  simpa only [Units.val_mul, Units.val_one, negLevelUnit_val] using
    congrArg (fun v : (ZMod m)ˣ ↦ (v : ZMod m)) he

theorem frickeResidue_involutive (N m : ℕ) (hNm : Nat.Coprime N m) :
    Function.Involutive (frickeResidue N m hNm) := by
  intro u
  simp [frickeResidue, mul_comm]

/-- A reciprocal pair modulo m gives the integral determinant-one lift.
This is the lift shared by the Mazur–Tate, primitive-twist, and Sprung
Fricke calculations. -/
theorem reciprocal_lift {N m : ℕ} [NeZero m] {u v : ZMod m}
    (h : -(N : ZMod m)*u*v = 1) : ∃ d : ℕ, m*d = 1+N*u.val*v.val := by
  have he : m ∣ 1+N*u.val*v.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    linear_combination -h
  obtain ⟨d,hd⟩ := he
  exact ⟨d,hd.symm⟩

/-- The Fricke representative normalizes the integral level subgroup. -/
theorem fricke_refactor (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (hg : g ∈ Gamma0 N) :
    ∃ h : SL(2,ℤ), h ∈ Gamma0 N ∧ frickeMatrix N * (g : Mat2) = (h : Mat2) * frickeMatrix N := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  let H : Mat2 := !![g 1 1,-c;-(N : ℤ)*g 0 1,g 0 0]
  have hfac : frickeMatrix N*(g : Mat2) = H*frickeMatrix N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H,frickeMatrix, Matrix.mul_apply,Fin.sum_univ_two,hc,mul_comm]
  have hdet : H.det = 1 := by
    have he := congrArg Matrix.det hfac
    rw [det_mul,det_mul,frickeMatrix_det,det_coe,mul_one] at he
    have hn : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_right_cancel₀ hn (by simpa only [one_mul] using he.symm)
  let h : SL(2,ℤ) := ⟨H,hdet⟩
  have hh : h ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    change ((-(N : ℤ)*g 0 1 : ℤ) : ZMod N) = 0
    simp
  exact ⟨h,hh,hfac⟩

private abbrev frickeDivisors (N : ℕ) [NeZero N] : Module.End ℤ CuspDegreeZero :=
  matrixAct (frickeMatrix N) (frickeMatrix_det_ne N)

private theorem fricke_comp (N : ℕ) [NeZero N] (a : Gamma0Projective N) :
    (cuspQ N ∘ₗ frickeDivisors N) ∘ₗ cuspDegreeZeroRep (Gamma0Projective N) a =
      cuspQ N ∘ₗ frickeDivisors N := by
  obtain ⟨g,hg,ha⟩ := Subgroup.mem_map.mp a.property
  obtain ⟨h,hh,hfact⟩ := fricke_refactor N g hg
  let a' : Gamma0Projective N := ⟨projectiveModularQuotient h, ⟨h,hh,rfl⟩⟩
  have hmat : frickeDivisors N * cuspDegreeZeroRep (Gamma0Projective N) a =
      cuspDegreeZeroRep (Gamma0Projective N) a' * frickeDivisors N := by
    rw [← matrixAct_integral _ a g ha,← matrixAct_integral _ a' h rfl]
    change matrixAct (frickeMatrix N) _ * matrixAct (g : Mat2) _ =
      matrixAct (h : Mat2) _ * matrixAct (frickeMatrix N) _
    rw [← matrixAct_mul,← matrixAct_mul]
    exact matrixAct_eq _ _ hfact
  apply LinearMap.ext
  intro x
  change cuspQ N ((frickeDivisors N * cuspDegreeZeroRep (Gamma0Projective N) a) x) =
    cuspQ N (frickeDivisors N x)
  rw [hmat]
  exact Representation.Coinvariants.mk_self_apply _ _ _

/-- The classical Fricke endomorphism on the actual weight-two integral
coinvariants, including their torsion. -/
@[no_expose] def weightTwoFricke (N : ℕ) [NeZero N] :
    Module.End ℤ (WeightTwoSymbols (Gamma0Projective N)) :=
  Representation.Coinvariants.lift (cuspDegreeZeroRep (Gamma0Projective N))
    (cuspQ N ∘ₗ frickeDivisors N) (fricke_comp N)

theorem weightTwoFricke_mk (N : ℕ) [NeZero N] (x : CuspDegreeZero) :
    weightTwoFricke N (cuspQ N x) = cuspQ N (matrixAct (frickeMatrix N) (frickeMatrix_det_ne N) x) := by
  unfold weightTwoFricke
  rfl

theorem weightTwoFricke_edge (N : ℕ) [NeZero N] (x y : ManinCusps) :
    weightTwoFricke N (weightTwoCuspEdge N x y) =
      weightTwoCuspEdge N (rationalCuspTranslate (ratGL (frickeMatrix N) (frickeMatrix_det_ne N)) x)
        (rationalCuspTranslate (ratGL (frickeMatrix N) (frickeMatrix_det_ne N)) y) := by
  change weightTwoFricke N (cuspQ N (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) = _
  rw [weightTwoFricke_mk]
  unfold matrixAct
  rw [rationalDegreeZeroRep_edge, weightTwoCuspEdge_eq_mk]
  rfl

/-- A left factor in the level subgroup does not change the Fricke
output on coinvariants, so one may use a cusp-adapted representative. -/
theorem weightTwoFricke_mk_left (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (hg : g ∈ Gamma0 N)
    (x : CuspDegreeZero) :
    weightTwoFricke N (cuspQ N x) =
      cuspQ N (matrixAct ((g : Mat2)*frickeMatrix N)
        (by rw [det_mul,det_coe,one_mul]; exact frickeMatrix_det_ne N) x) := by
  let a : Gamma0Projective N := ⟨projectiveModularQuotient g,⟨g,hg,rfl⟩⟩
  rw [weightTwoFricke_mk,matrixAct_mul (g : Mat2) (frickeMatrix N)
    (by rw [det_coe]; norm_num) (frickeMatrix_det_ne N),matrixAct_integral _ a g rfl]
  exact (Representation.Coinvariants.mk_self_apply _ _ _).symm

private theorem frickeMatrix_sq (N : ℕ) : frickeMatrix N * frickeMatrix N = -(N : ℤ) • (1 : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frickeMatrix,Matrix.mul_apply,Fin.sum_univ_two]

/-- The Fricke action squares to the identity on the integral symbols. -/
theorem weightTwoFricke_sq (N : ℕ) [NeZero N] :
    weightTwoFricke N * weightTwoFricke N = 1 := by
  have hN : -(N : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast NeZero.ne N)
  have hsq : frickeDivisors N * frickeDivisors N = 1 := by
    change matrixAct (frickeMatrix N) _ * matrixAct (frickeMatrix N) _ = _
    rw [← matrixAct_mul]
    exact (matrixAct_eq _ _ (frickeMatrix_sq N)).trans (matrixAct_scalar _ hN)
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro x
  change weightTwoFricke N (weightTwoFricke N (cuspQ N x)) = cuspQ N x
  rw [weightTwoFricke_mk,weightTwoFricke_mk]
  change cuspQ N ((frickeDivisors N * frickeDivisors N) x) = _
  rw [hsq]
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.IntegralFricke
