/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTameSymbol
/-! # Signs, arbitrary integral powers and the Steinberg relation for the DVR boundary -/
@[expose] public noncomputable section
open WithZero IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTame
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- When the first input comes from a unit, only its residue and the order
of the other input enter. -/
theorem symbol_unit_left (u : Rˣ) (y : Kˣ) :
    symbol R (Units.map (algebraMap R K).toMonoidHom u) y =
      (Units.map (residue R).toMonoidHom u)^(order R y) := by
  let ι := Units.map (algebraMap R K).toMonoidHom
  have cp : crossPower R (ι u) y = ι (u^(order R y)) := by
    rw [crossPower,show order R (ι u)=0 from order_of_unit (K := K) R u,zpow_zero,div_one,map_zpow]
  rw [symbol,localUnit_eq_of_map R _ _ cp,order_of_unit,zero_mul,zpow_zero,one_mul,map_zpow]

/-- When the second input is a local unit its exponent has the opposite sign. -/
theorem symbol_unit_right (x : Kˣ) (u : Rˣ) :
    symbol R x (Units.map (algebraMap R K).toMonoidHom u) =
      (Units.map (residue R).toMonoidHom u)^(-order R x) := by
  let ι := Units.map (algebraMap R K).toMonoidHom
  have cp : crossPower R x (ι u) = ι (u^(-order R x)) := by
    rw [crossPower,show order R (ι u)=0 from order_of_unit (K := K) R u,zpow_zero,one_div,map_zpow,zpow_neg]
  rw [symbol,localUnit_eq_of_map R _ _ cp,order_of_unit,mul_zero,zpow_zero,one_mul,map_zpow]

theorem symbol_skew (x y : Kˣ) : symbol R x y * symbol R y x = 1 := by
  have h : localUnit R (crossPower R x y) (order_crossPower R _ _) *
        localUnit R (crossPower R y x) (order_crossPower R _ _) = 1 := by
    apply Units.ext
    apply IsFractionRing.injective R K
    change ((Units.map (algebraMap R K).toMonoidHom (_ * _) : Kˣ) : K) = _
    rw [map_mul,localUnit_map,localUnit_map]
    simp [crossPower,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  let m := Units.map (residue R).toMonoidHom
  have hh := congrArg m h
  rw [map_mul,map_one] at hh
  unfold symbol
  rw [mul_comm (order R y) (order R x)]
  change _ * m _ * (_ * m _) = 1
  rw [mul_mul_mul_comm,hh,mul_one,←mul_zpow]
  simp

theorem symbol_self_neg (x : Kˣ) : symbol R x (-x) = 1 := by
  let ι := Units.map (algebraMap R K).toMonoidHom
  have hx : (-x) = x * ι (-1) := by apply Units.ext; simp [ι]
  have cp : crossPower R x x = 1 := by simp [crossPower]
  have eu : localUnit R (crossPower R x x) (order_crossPower R _ _) = 1 :=
    localUnit_eq_of_map R _ 1 (by simpa using cp)
  rw [hx,symbol_mul_right,symbol_unit_right,show symbol R x x = (-1)^(order R x * order R x) by simp [symbol,eu]]
  have hz : (Units.map (residue R).toMonoidHom (-1)) = -1 := by apply Units.ext; simp
  rw [hz,←zpow_add]
  have he : Even (order R x * order R x + -order R x) := by
    obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Int.even_or_odd (order R x)
    · exact ⟨2*k*k-k, by rw [hk]; ring⟩
    · exact ⟨2*k*k+k, by rw [hk]; ring⟩
  exact he.neg_one_zpow

private theorem symbol_unitOfResidue (x y : Kˣ) (a : R) (ha : residue R a = 1)
    (e : (y:K) = algebraMap R K a) : symbol R x y = 1 := by
  have u := (residue_ne_zero_iff_isUnit a).mp (by rw [ha]; exact one_ne_zero)
  have ey : y = Units.map (algebraMap R K).toMonoidHom u.unit := Units.ext e
  have hu : Units.map (residue R).toMonoidHom u.unit = 1 := Units.ext ha
  rw [ey,symbol_unit_right,hu,one_zpow]

private theorem steinberg_integral (x y : Kˣ) (a : R) (ha : (x:K) = algebraMap R K a)
    (h : (x:K) + (y:K) = 1) : symbol R x y = 1 := by
  let b := 1-a
  have hb : (y:K) = algebraMap R K b := by simp only [b,map_sub,map_one,←ha]; linear_combination h
  by_cases ea : residue R a = 0
  · exact symbol_unitOfResidue R x y b (by simp [b,ea]) hb
  by_cases eb : residue R b = 0
  · have ee : 1 - residue R a = 0 := by simpa [b] using eb
    have ex := symbol_unitOfResidue R y x a (sub_eq_zero.mp ee).symm ha
    simpa [ex] using symbol_skew R x y
  have ox : order R x = 0 := by
    rw [show x = Units.map (algebraMap R K).toMonoidHom
      ((residue_ne_zero_iff_isUnit a).mp ea).unit from Units.ext ha,order_of_unit]
  have oy : order R y = 0 := by
    rw [show y = Units.map (algebraMap R K).toMonoidHom
      ((residue_ne_zero_iff_isUnit b).mp eb).unit from Units.ext hb,order_of_unit]
  exact symbol_of_orders_zero R _ _ ox oy

/-- Steinberg's relation, including both nonintegral inputs in the fraction
field: the signed symbol vanishes multiplicatively on (x,1-x). -/
theorem symbol_steinberg (x y : Kˣ) (h : (x:K) + (y:K) = 1) : symbol R x y = 1 := by
  obtain ⟨a,ha⟩ | ⟨a,ha⟩ := ValuationRing.isInteger_or_isInteger R (x:K)
  · exact steinberg_integral R x y a ha.symm h
  · let z := -y/x
    have hz : ((x⁻¹ : Kˣ):K) + (z:K) = 1 := by
      simp only [z,Units.val_inv_eq_inv_val,Units.val_div_eq_div_val,Units.val_neg]
      field_simp; linear_combination -h
    have e := steinberg_integral R x⁻¹ z a (by simpa only [Units.val_inv_eq_inv_val] using ha.symm) hz
    have so : symbol R (1:Kˣ) z = 1 := by
      simpa using symbol_unit_left R (1 : Rˣ) z
    have e' := symbol_mul_left R x x⁻¹ z
    rw [mul_inv_cancel,so,e,mul_one] at e'
    have e'' : y = (-x)*z := by
      apply Units.ext; simp only [z,Units.val_mul,Units.val_neg,Units.val_div_eq_div_val]; field_simp
    rw [e'',symbol_mul_right,symbol_self_neg,one_mul,e'.symm]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTame
