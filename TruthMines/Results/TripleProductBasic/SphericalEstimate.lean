/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LowerBlock

/-!
# A lower bound for the rank-two spherical integrand

For kM = bu the two diagonal orders of b sum to the determinant
order. The entry bound controls the second order from below.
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

variable (v)

private lemma spherical_borel (b : ↥(finitePlaceBorel 2 v))
    (k : ↥(finitePlaceIntegralSubgroup 2 v)) :
    spherical v (b.val * k.val) =
      rootQ v ^ (v.ord (upperBorelDiagonal 2 b 1) - v.ord (upperBorelDiagonal 2 b 0)) := by
  have he : unramifiedBorelCharacter v (1 : Fin 2 → ℂˣ) b = 1 := by
    simp [unramifiedBorelCharacter]
  have hp : positiveRootPairs 2 = {(0,1)} := by decide
  rw [spherical,normalizedSphericalVector_apply,normalizedUnramifiedCharacter,
    MonoidHom.mul_apply,he,one_mul,borelHalfModulus_eq_zpow,positiveRootOrderSum,hp,
    sum_singleton,Units.val_zpow_eq_zpow_val,norm_zpow]
  change ‖(rootQ v : ℂ)‖ ^ _ = _
  rw [Complex.norm_of_nonneg (zero_lt_one.trans (rootQ_pos v)).le]

private lemma borel_entry (b : ↥(finitePlaceBorel 2 v)) (i : Fin 2) :
    ‖b.val.val i i‖ = v.step ^ (-v.ord (upperBorelDiagonal 2 b i)) :=
  v.norm_eq (upperBorelDiagonal 2 b i)

private lemma borel_det (b : ↥(finitePlaceBorel 2 v)) :
    ‖b.val.val.det‖ =
      v.step ^ (-v.ord (upperBorelDiagonal 2 b 0) + -v.ord (upperBorelDiagonal 2 b 1)) := by
  have hl : b.val.val 1 0 = 0 := b.property.1 (by decide : (0 : Fin 2) < 1)
  rw [Matrix.det_fin_two,hl,mul_zero,sub_zero,norm_mul,borel_entry,borel_entry,
    ← zpow_add₀ v.step_pos.ne']

variable {v} {m : ℤ} {J : ℕ} {y : LocalField v}

public lemma rotated_spherical (hm : m ≤ J) (hy : ‖y‖ ≤ v.step ^ J)
    (k : ↥(finitePlaceIntegralSubgroup 2 v)) :
    rootQ v ^ (m - 2 * J) ≤ spherical v (k.val * lowerMatrix v m y) := by
  obtain ⟨⟨b,u⟩,he⟩ := borelIntegralFactor v (k.val * lowerMatrix v m y)
  change k.val * lowerMatrix v m y = b.val * u.val at he
  have hb := rotated_bound hm hy k u⁻¹ 1 1
  rw [he,Subgroup.coe_inv,mul_inv_cancel_right,borel_entry,step_cmp] at hb
  have hd := congrArg (fun a : FinitePlaceGL 2 v => ‖a.val.det‖) he
  simp only [Units.val_mul,Matrix.det_mul,norm_mul,finitePlaceIntegralSubgroup_norm_det v k.property,
    finitePlaceIntegralSubgroup_norm_det v u.property,one_mul,mul_one,lower_det,borel_det] at hd
  have ho := (zpow_right_strictMono₀ v.one_lt_step).injective hd
  rw [he,spherical_borel]
  exact zpow_le_zpow_right₀ (rootQ_pos v).le (by omega)

end HC

end TruthMines.Results.TripleProductBasic
