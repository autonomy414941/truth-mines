/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SphericalEstimate
public import TruthMines.Results.TripleProductBasic.Bounds

/-!
# Comparison with the actual spherical averages

A uniform pointwise lower bound survives averaging with unit
compact volume. The product is compared to the exponential gauge
at the least widths containing the three lower-root coordinates.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open IsUltrametricDist

namespace HC

private lemma lower_xi {m : ℤ} {J : ℕ} {y : LocalField v} (hm : m ≤ J)
    (hy : ‖y‖ ≤ v.step ^ J) :
    rootQ v ^ (m-2*J) ≤ xiTwo v (lowerMatrix v m y) := by
  let g := lowerMatrix v m y
  have hc : Continuous (fun k => spherical v (k * g)) :=
    ((UnramifiedSphericalSpace.continuous_valueAt v 1
      (normalizedSphericalVector v (1 : Fin 2 → ℂˣ))).comp (continuous_mul_const g)).norm
  have hi := hc.continuousOn.integrableOn_compact (μ := finitePlaceSphericalHaar 2 v)
    (finitePlaceIntegralSubgroup_isCompact 2 v)
  have h := setIntegral_ge_of_const_le (c := rootQ v ^ (m-2*J))
    (finitePlaceIntegralSubgroup_isOpen 2 v).measurableSet
    (by rw [finitePlaceSphericalHaar_unitMass]; exact ENNReal.one_ne_top)
    (fun k hk => rotated_spherical hm hy ⟨k,hk⟩) hi
  rwa [Measure.real,finitePlaceSphericalHaar_unitMass,ENNReal.toReal_one,one_smul] at h

private lemma at_width {x : Base} {y : Triple v} (i : B)
    (hy : ‖y i * power v (x.b i)‖ ≤ 1) :
    rootQ v ^ ((x.b i : ℤ) - x.a i - 2 * width v x y i) ≤
      xiTwo v (lowerMatrix v ((x.b i : ℤ) - x.a i) (y i)) := by
  have he : {j : ℕ | x.b i ≤ x.a i + j ∧ ‖y i‖ ≤ v.step ^ j}.Nonempty := by
    refine ⟨x.b i,by omega,?_⟩
    rwa [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
      div_le_iff₀ (pow_pos v.step_pos _),one_mul] at hy
  have h : x.b i ≤ x.a i + width v x y i ∧ ‖y i‖ ≤ v.step ^ width v x y i :=
    Nat.sInf_mem he
  exact lower_xi (by omega) h.2

public lemma lower {x : Base} {y : Triple v} (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) :
    rootQ v ^ (gauge v x y - ∑ i, (x.κ i : ℤ)) ≤ xi v x y := by
  apply Real.le_sqrt_of_sq_le
  have h (i : B) := at_width (x := x) (y := y) i (hy i)
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun i _ => (zpow_pos (root_positive v) _).le) (fun i _ => h i))
    (zpow_pos (root_positive v) _).le)
  apply le_of_eq
  rw [sq,Fin.prod_univ_three]
  simp only [← zpow_add₀ (root_positive v).ne']
  congr 1
  simp only [gauge,Base.mass,Fin.sum_univ_three,Nat.cast_add]
  ring

end HC

end TruthMines.Results.TripleProductBasic
