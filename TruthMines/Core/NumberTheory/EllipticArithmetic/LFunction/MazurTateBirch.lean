module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTateElements
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoComplexPeriods
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTwist
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Birch's complex interpolation formula for the Mazur–Tate element

For an actual weight-two cusp form, the theta element built from its
integral period symbol evaluates at a primitive character to the Gauss
sum times the central value of the inverse twist. We use unscaled complex
periods and the existing completed native `L`-function, so the conversion
at the central point is multiplication by `2π`.

This is the complex modular-symbol identity underlying Mazur–Tate–Teitelbaum,
*On p-adic analogues of the conjectures of Birch and Swinnerton-Dyer*,
Invent. Math. 84 (1986), §I.8 (8.6). It does not identify complex periods
with arithmetic or `p`-adic periods.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate

open OrdinarySymbolMeasure ComplexPeriodSymbols WeightTwoAdditiveTwist
open WeightTwoPrimitiveTwist WeightTwoPrimitiveTwist.AnalyticCompletion
open WeightTwoPrimitiveTwist.Translation

/-- Evaluation on the full conductor group ring via the native group-algebra lift. -/
def complexCharacterEvaluation {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    MonoidAlgebra ℂ (ZMod q)ˣ →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (ZMod q)ˣ (ψ.toMonoidHom.comp (Units.coeHom (ZMod q)))

theorem complexCharacterEvaluation_eq_sum {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (x : MonoidAlgebra ℂ (ZMod q)ˣ) :
    complexCharacterEvaluation ψ x =
      ∑ u : (ZMod q)ˣ, ψ (u : ZMod q) * x.coeff u := by
  unfold complexCharacterEvaluation
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · apply Finset.sum_congr rfl
    intro u _
    rw [smul_eq_mul, MonoidHom.comp_apply, Units.coeHom_apply, MulChar.coe_toMonoidHom, mul_comm]
  · intro u
    exact zero_smul ℂ _

private theorem sum_dirichlet_units {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (F : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, ψ (u : ZMod q) * F u) = ∑ x : ZMod q, ψ x * F x := by
  classical
  let e : (ZMod q)ˣ ≃ {x : ZMod q // IsUnit x} :=
    ⟨fun u ↦ ⟨u.val, u.isUnit⟩, fun x ↦ x.property.unit,
      fun u ↦ Units.ext (IsUnit.unit_spec u.isUnit),
      fun x ↦ Subtype.ext (IsUnit.unit_spec x.property)⟩
  calc
    _ = ∑ x : {x : ZMod q // IsUnit x}, ψ x.val * F x.val :=
      Equiv.sum_comp e (fun x ↦ ψ x.val * F x.val)
    _ = _ := by
      rw [← Finset.subtype_univ,
        Finset.sum_subtype_eq_sum_filter (fun x : ZMod q ↦ ψ x * F x), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : IsUnit x
      · simp [hx]
      · simp [hx, MulChar.map_nonunit ψ hx]

private theorem additiveL_one_eq_two_pi_completion (N : ℕ) [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (r : ℚ) :
    additiveL f r 1 = (2 * (Real.pi : ℂ)) *
      ModularForm.Λ (by norm_num : (0 : ℤ) < 2) (additiveTranslate f r) 1 := by
  unfold additiveL ModularForm.L
  rw [strictWidthInfty_Gamma0, Complex.ofReal_one, Complex.one_cpow, one_mul,
    Complex.Gammaℂ_one, div_div_eq_mul_div, div_one, mul_comm]

/-- Even for a nonprimitive character, evaluating the actual theta element
is the weighted additive completion at the centre, with its archimedean factor. -/
theorem complexCharacterEvaluation_thetaAtConductor_eq_weighted (N q : ℕ)
    [NeZero N] [NeZero q] (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) :
    complexCharacterEvaluation ψ (thetaAtConductor ℂ N q (complexPeriodSymbol N f)) =
      (2 * (Real.pi : ℂ)) * weightedCompletion f ψ 1 := by
  have hcoeff (u : (ZMod q)ˣ) :
      (thetaAtConductor ℂ N q (complexPeriodSymbol N f)).coeff u =
        additiveL f (atResidue (u : ZMod q)) 1 := by
    rw [thetaAtConductor_coeff, atResidue]
    exact complexPeriodSymbol_eq_additiveL N f _
  rw [complexCharacterEvaluation_eq_sum]
  simp_rw [hcoeff]
  calc
    _ = ∑ x : ZMod q, ψ x * additiveL f (atResidue x) 1 :=
      sum_dirichlet_units ψ (fun x ↦ additiveL f (atResidue x) 1)
    _ = _ := by
      rw [weightedCompletion, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [additiveL_one_eq_two_pi_completion N f]
      ring

/-- Birch's formula at every positive conductor, for the unscaled complex
period symbol of a Mathlib cusp form and the existing completed inverse twist.
Neither coprimality with the level nor an eigenform assumption is needed. -/
theorem complexCharacterEvaluation_thetaAtConductor_eq_gauss_mul (N q : ℕ)
    [NeZero N] [NeZero q] (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) :
    complexCharacterEvaluation ψ (thetaAtConductor ℂ N q (complexPeriodSymbol N f)) =
      (2 * (Real.pi : ℂ)) * gaussSum ψ ZMod.stdAddChar * normalizedCompletion f ψ⁻¹ 1 := by
  have hτprod : gaussSum ψ ZMod.stdAddChar * gaussSum ψ⁻¹ ZMod.stdAddChar ≠ 0 := by
    rw [gauss_product_primitive ψ hψ]
    exact mul_ne_zero (MulChar.apply_ne_zero_iff.mpr isUnit_one.neg)
      (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hτ := (mul_ne_zero_iff.mp hτprod).1
  rw [complexCharacterEvaluation_thetaAtConductor_eq_weighted, normalizedCompletion, inv_inv]
  calc
    _ = (2 * (Real.pi : ℂ)) *
        (gaussSum ψ ZMod.stdAddChar * (weightedCompletion f ψ 1 / gaussSum ψ ZMod.stdAddChar)) := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hτ]
    _ = _ := (mul_assoc _ _ _).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate
