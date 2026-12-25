/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ChowCharacterFunctoriality

/-! # Low-order normalizations of the Chow Chern character

The first numerator is c₁; the second is c₁²−2c₂ integrally. In particular
the normalization distinguishes the signed integrality convention even in
the presence of integral Chow torsion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.Geometry.EtaleMotives
namespace ChowNewton
variable {R : Type*} [CommRing R]

private theorem logarithmic_constant (f : PowerSeries R) :
    PowerSeries.constantCoeff (logarithmic f) = PowerSeries.coeff 1 f := by
  rw [logarithmic,map_mul,PowerSeries.constantCoeff_invOfUnit,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_derivative]
  simp

theorem positive_zero (f : PowerSeries R) : positive f 0 = PowerSeries.coeff 1 f := by
  rw [positive,pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply,logarithmic_constant]

theorem positive_one (f : PowerSeries R) (h : PowerSeries.constantCoeff f=1) :
    positive f 1 = (PowerSeries.coeff 1 f)^2 - 2 • PowerSeries.coeff 2 f := by
  have H : logarithmic f*f = PowerSeries.derivative f := by
    rw [logarithmic,mul_assoc,f.invOfUnit_mul 1 h,mul_one]
  have h₁ := congrArg (PowerSeries.coeff 1) H
  rw [PowerSeries.coeff_one_mul,h,mul_one,logarithmic_constant,PowerSeries.coeff_derivative] at h₁
  rw [positive,pow_one,neg_one_mul,two_nsmul]
  linear_combination -h₁

end ChowNewton
namespace Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem chowNewton_one (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) :
    chowNewton s E r h 1 = chowChernFamily E s r h 1 := by
  change (ChowNewton.positive (chernInSubring s E r h) 0).val = _
  simp only [ChowNewton.positive_zero,chernInSubring,PowerSeries.coeff_toSubring,totalChern_coeff]

theorem chowNewton_two (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) :
    let c : ℕ → AddMonoid.End (fieldChowFamily s) := fun j ↦ chowChernFamily E s r h j
    chowNewton s E r h 2 = (c 1)^2 - 2 • c 2 := by
  let V : chernOperatorSubring s →+* AddMonoid.End (fieldChowFamily s) := (chernOperatorSubring s).subtype
  change V (ChowNewton.positive _ 1) = _
  rw [ChowNewton.positive_one _ (chernInSubring_constant s E r h),map_sub,map_pow,map_nsmul]
  dsimp only [V,Subring.subtype_apply]
  simp only [chernInSubring,PowerSeries.coeff_toSubring,totalChern_coeff]

theorem chowCharacterAt_one (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (p : ℤ) :
    chowCharacterAt s E r h 1 p = (chowChern E s r h 1 p).toIntLinearMap.baseChange ℚ := by
  have := noetherianOverField s
  have H : chowNewtonAt s E r h 1 p = chowChern E s r h 1 p := by
    apply AddMonoidHom.ext
    intro a
    let z := Graded.single s p a
    have hz : z p=a := Pi.single_eq_same p a
    rw [← hz,chowNewtonAt_evaluate,chowNewton_one,chowChern_evaluate]
  simp [chowCharacterAt,H]

end Projectivization.Relative
end TruthMines.Core.Geometry.EtaleMotives
