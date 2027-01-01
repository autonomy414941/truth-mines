/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # The tame symbol on a discretely valued field
The value is the residue of the signed quotient of cross-powers. Recovering
an actual local unit uses the kernel of the normalized valuation, not a
choice of uniformizer. See Stacks Project, §42.5, formula (42.5.0.1). -/

@[expose] public noncomputable section
open WithZero
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTame
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Normalized additive valuation on nonzero rational functions. -/
def order (x : Kˣ) : ℤ := WithZero.log (Ring.ordFrac R (x : K))

@[simp] theorem order_mul (x y : Kˣ) : order R (x*y) = order R x + order R y := by
  simp [order, WithZero.log_mul ((map_ne_zero (Ring.ordFrac (K := K) R)).mpr x.ne_zero) ((map_ne_zero (Ring.ordFrac (K := K) R)).mpr y.ne_zero)]

@[simp] theorem order_div (x y : Kˣ) : order R (x/y) = order R x - order R y := by
  simp [order, WithZero.log_div ((map_ne_zero (Ring.ordFrac (K := K) R)).mpr x.ne_zero) ((map_ne_zero (Ring.ordFrac (K := K) R)).mpr y.ne_zero)]

@[simp] theorem order_pow (x : Kˣ) (n : ℤ) : order R (x^n) = n*order R x := by
  simp [order,WithZero.log_zpow,zsmul_eq_mul]

@[simp] theorem order_one : order R (1 : Kˣ) = 0 := by simp [order]

/-- The rational unit whose residue, with the parity factor, is the tame symbol. -/
def crossPower (x y : Kˣ) : Kˣ := x^(order R y) / y^(order R x)

@[simp] theorem order_crossPower (x y : Kˣ) : order R (crossPower R x y) = 0 := by
  simp [crossPower,mul_comm]

theorem exists_unit (x : Kˣ) (hx : order R x = 0) :
    ∃ u : Rˣ, Units.map (algebraMap R K).toMonoidHom u = x := by
  have h := WithZero.exp_log ((map_ne_zero (Ring.ordFrac (K := K) R)).mpr x.ne_zero)
  rw [←order,hx,WithZero.exp_zero] at h
  have hm : (x:K) ∈ MonoidHom.mker (Ring.ordFrac R) := h.symm
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hm
  obtain ⟨u,hu,he⟩ := hm
  exact ⟨(show IsUnit u from hu).unit,Units.ext (by simpa using he)⟩

/-- The unique local unit representing an order-zero element of the fraction field. -/
def localUnit (x : Kˣ) (hx : order R x = 0) : Rˣ := (exists_unit R x hx).choose

@[simp] theorem localUnit_map (x : Kˣ) (hx : order R x = 0) :
    Units.map (algebraMap R K).toMonoidHom (localUnit R x hx) = x :=
  (exists_unit R x hx).choose_spec

private theorem localUnit_ext {x y : Rˣ}
    (e : Units.map (algebraMap R K).toMonoidHom x = Units.map (algebraMap R K).toMonoidHom y) :
    x=y := Units.ext (IsFractionRing.injective R K (congrArg Units.val e))

/-- The genuine tame symbol, including its sign. -/
def symbol (x y : Kˣ) : (IsLocalRing.ResidueField R)ˣ :=
  (-1)^(order R x*order R y) *
    Units.map (IsLocalRing.residue R).toMonoidHom (localUnit R (crossPower R x y) (order_crossPower R x y))

theorem symbol_mul_left (x y z : Kˣ) : symbol R (x*y) z = symbol R x z * symbol R y z := by
  have eq : crossPower R (x*y) z = crossPower R x z * crossPower R y z := by
    simp [crossPower,order_mul,mul_zpow,zpow_add,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  have e : localUnit R (crossPower R (x*y) z) (order_crossPower R _ _) =
      localUnit R (crossPower R x z) (order_crossPower R _ _) * localUnit R (crossPower R y z) (order_crossPower R _ _) := by
    apply localUnit_ext (K := K) R; rw [map_mul,localUnit_map,localUnit_map,localUnit_map,eq]
  simp only [symbol,order_mul,add_mul,zpow_add,e,map_mul]
  ac_rfl

theorem symbol_mul_right (x y z : Kˣ) : symbol R x (y*z) = symbol R x y * symbol R x z := by
  have eq : crossPower R x (y*z) = crossPower R x y * crossPower R x z := by
    simp [crossPower,order_mul,mul_zpow,zpow_add,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  have e : localUnit R (crossPower R x (y*z)) (order_crossPower R _ _) =
      localUnit R (crossPower R x y) (order_crossPower R _ _) * localUnit R (crossPower R x z) (order_crossPower R _ _) := by
    apply localUnit_ext (K := K) R; rw [map_mul,localUnit_map,localUnit_map,localUnit_map,eq]
  simp only [symbol,order_mul,mul_add,zpow_add,e,map_mul]
  ac_rfl

theorem symbol_of_orders_zero (x y : Kˣ) (hx : order R x = 0) (hy : order R y = 0) :
    symbol R x y = 1 := by
  have ec : crossPower R x y = 1 := by simp [crossPower,hx,hy]
  have e : localUnit R (crossPower R x y) (order_crossPower R x y) = 1 := by
    apply localUnit_ext (K := K) R
    rw [localUnit_map,ec,map_one]
  simp [symbol,hx,hy,e]

@[simp] theorem order_of_unit (u : Rˣ) :
    order R (Units.map (algebraMap R K).toMonoidHom u) = 0 := by
  change WithZero.log (Ring.ordFrac R (algebraMap R K (u : R))) = _
  rw [Ring.ordFrac_of_isUnit u.isUnit,WithZero.log_one]

@[simp] theorem order_natPow (x : Kˣ) (n : ℕ) : order R (x^n) = (n:ℤ)*order R x := by
  simpa only [zpow_natCast] using order_pow R x (n:ℤ)

/-- Identify the canonical lift of an order-zero fraction by its field image. -/
theorem localUnit_eq_of_map {x : Kˣ} (h : order R x = 0) (u : Rˣ)
    (e : x = Units.map (algebraMap R K).toMonoidHom u) : localUnit R x h = u := by
  apply Units.ext
  apply IsFractionRing.injective R K
  exact congrArg Units.val ((localUnit_map R x h).trans e)

/-- Tame symbol in unit-power coordinates, including poles of either argument. -/
theorem symbol_uniformizer_zpow (t : Kˣ) (ht : order R t = 1)
    (u v : Rˣ) (i j : ℤ) :
    let embed := Units.map (algebraMap R K).toMonoidHom
    let res := Units.map (IsLocalRing.residue R).toMonoidHom
    symbol R (embed u*t^i) (embed v*t^j) = (-1)^(i*j) * (res u)^j / (res v)^i := by
  let ι := Units.map (algebraMap R K).toMonoidHom
  have eo (w : Rˣ) (k : ℤ) : order R (ι w*t^k) = k := by
    rw [order_mul,order_pow,ht,show order R (ι w)=0 from order_of_unit (K := K) R w]; ring
  have cp : crossPower R (ι u*t^i) (ι v*t^j) = ι (u^j/v^i) := by
    simp only [crossPower,eo,mul_zpow,map_div,map_zpow,←zpow_mul]
    rw [mul_comm i j,mul_div_mul_right_eq_div]
  change symbol R (ι u*t^i) (ι v*t^j) = _
  rw [symbol,localUnit_eq_of_map R _ _ cp,eo,eo,map_div,map_zpow,map_zpow,mul_div_assoc]

/-- The nonnegative-exponent form is directly suited to regular equations. -/
theorem symbol_on_uniformizerPowers (t : Kˣ) (ht : order R t = 1)
    (u v : Rˣ) (i j : ℕ) :
    let embed := Units.map (algebraMap R K).toMonoidHom
    let res := Units.map (IsLocalRing.residue R).toMonoidHom
    symbol R (embed u*t^i) (embed v*t^j) = (-1)^((i:ℤ)*(j:ℤ)) * (res u)^j / (res v)^i := by
  simpa only [zpow_natCast] using symbol_uniformizer_zpow R t ht u v (i:ℤ) (j:ℤ)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTame
