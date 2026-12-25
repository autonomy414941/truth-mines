module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoCuspTransport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTwist
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.Fricke
import Mathlib.Tactic.NormNum

/-!
# Compatibility of the analytic and integral Fricke involutions

The period symbol of the actual normalized Fricke companion is the
period symbol precomposed with the integral Fricke on coinvariants.
The two sides use the same rational matrix. Thus the analytic Fricke
sign agrees with the eigensymbol sign, including the zero symbol, and
the analytic Fricke squares to one by the injective period map.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CongruenceSubgroup UpperHalfPlane Matrix.GeneralLinearGroup
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ComplexPeriodSymbols

open HeckeMatrix IntegralFricke WeightTwoAdditiveTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist.FrickeCompanion

/-- The two canonical rational representatives of Fricke are the same matrix. -/
theorem rationalFricke_eq_integralRepresentative (N : ℕ) [NeZero N] :
    rationalFricke N = ratGL (frickeMatrix N) (frickeMatrix_det_ne N) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rationalFricke, ratGL_entry, frickeMatrix]

private theorem rationalFricke_det_pos (N : ℕ) [NeZero N] : 0 < (rationalFricke N).det.val := by
  change 0 < (!![0, -1; (N : ℚ), 0] : Matrix (Fin 2) (Fin 2) ℚ).det
  rw [Matrix.det_fin_two_of]
  simp only [mul_zero, neg_mul, one_mul, zero_sub, neg_neg]
  exact_mod_cast NeZero.pos N

private theorem cuspPeriodValue_cast_level {Γ Γ' : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] [Γ'.IsArithmetic] (h : Γ = Γ') (f : CuspForm Γ 2) (x : ManinCusps) :
    cuspPeriodValue (h ▸ f : CuspForm Γ' 2) x = cuspPeriodValue f x := by
  subst Γ'
  rfl

/-- The complex period map intertwines the normalized analytic Fricke and
the actual integral involution, including its descended action at each edge. -/
theorem complexPeriodSymbol_frickeMate (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    complexPeriodSymbol N (frickeMate f) =
      (complexPeriodSymbol N f).comp (weightTwoFricke N) := by
  apply weightTwoCuspEdges_ext N
  intro x y
  rw [LinearMap.comp_apply, weightTwoFricke_edge, complexPeriodSymbol_edge, complexPeriodSymbol_edge]
  unfold frickeMate
  rw [cuspPeriodValue_cast_level, cuspPeriodValue_cast_level]
  simpa only [rationalFricke_eq_integralRepresentative] using
    cuspPeriodValue_diff_rationalTranslate f (rationalFricke N) (rationalFricke_det_pos N) x y

/-- The analytic Fricke eigenvalue can be read from the true integral
modular-symbol functional without any period normalization hypothesis. -/
theorem complexPeriodSymbol_fricke_eigenvalue_iff (N : ℕ) [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (a : ℂ) :
    (complexPeriodSymbol N f).comp (weightTwoFricke N) = a • complexPeriodSymbol N f ↔
      frickeMate f = a • f := by
  rw [← complexPeriodSymbol_frickeMate]
  change complexPeriodMap N (frickeMate f) = a • complexPeriodMap N f ↔ _
  rw [← map_smul]
  exact (complexPeriodMap_injective N).eq_iff

/-- The normalized Fricke on the native cusp forms is an involution,
as follows from the actual integral operator and period injectivity. -/
theorem frickeMate_frickeMate (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    frickeMate (frickeMate f) = f := by
  apply complexPeriodMap_injective N
  change complexPeriodSymbol N (frickeMate (frickeMate f)) = complexPeriodSymbol N f
  rw [complexPeriodSymbol_frickeMate, complexPeriodSymbol_frickeMate, LinearMap.comp_assoc]
  have h : (weightTwoFricke N).comp (weightTwoFricke N) = LinearMap.id := weightTwoFricke_sq N
  rw [h, LinearMap.comp_id]

end TruthMines.Core.NumberTheory.EllipticArithmetic.ComplexPeriodSymbols
