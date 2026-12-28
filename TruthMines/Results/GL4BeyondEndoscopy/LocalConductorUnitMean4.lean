-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorShellMass4
public import TruthMines.Results.GL4BeyondEndoscopy.FiniteUniformFiber4
public import TruthMines.Results.GL4BeyondEndoscopy.ConductorBoxCoefficients4

/-! # Actual unit-averaged lattice indicators and conditional masses -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => (monogenicLocalProductIntegers4 P v)
attribute [local instance] Place.Above.finite

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "d" => localConductorValuations4 P v hP
local notation "T" => (LocalConductorBox4 P v hP)
local notation "U" => (localConductorUnitGroup4 P v hP)

/-- Genuine unit orbit map from the finite image of product units. -/
def localConductorOrbitMap4 (t : T) (u : U) : localConductorShell4 P v hP t :=
  ⟨(u.val : G)*Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t),⟨u,rfl⟩⟩

theorem localConductorOrbitMap4_surjective (t : T) :
    Function.Surjective (localConductorOrbitMap4 P v hP t) := by
  intro x
  obtain ⟨u,hu⟩ := x.property
  exact ⟨u,Subtype.ext hu⟩

private theorem localConductorOrbitMap4_mul (t : T) (g a b : U)
    (h : localConductorOrbitMap4 P v hP t a = localConductorOrbitMap4 P v hP t b) :
    localConductorOrbitMap4 P v hP t (g*a) = localConductorOrbitMap4 P v hP t (g*b) := by
  apply Subtype.ext
  have he := congrArg Subtype.val h
  change (a.val : G)*Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t) =
    (b.val : G)*Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t) at he
  change (((g*a).val : Gˣ) : G)*Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t) =
    (((g*b).val : Gˣ) : G)*Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t)
  simp only [Subgroup.coe_mul,Units.val_mul,mul_assoc]
  rw [he]

/-- Translation by a genuine finite product unit identifies any two
fibers of a unit shell orbit map. -/
def localConductorOrbitFiberEquiv4 (t : T) (x y : localConductorShell4 P v hP t) :
    {u : U // localConductorOrbitMap4 P v hP t u=x} ≃
      {u : U // localConductorOrbitMap4 P v hP t u=y} := by
  let a := Classical.choose (localConductorOrbitMap4_surjective P v hP t x)
  let b := Classical.choose (localConductorOrbitMap4_surjective P v hP t y)
  have ha := Classical.choose_spec (localConductorOrbitMap4_surjective P v hP t x)
  have hb := Classical.choose_spec (localConductorOrbitMap4_surjective P v hP t y)
  let g : U := b*a⁻¹
  have hg : g*a=b := by dsimp [g]; simp
  have hg' : g⁻¹*b=a := by rw [←hg,←mul_assoc,inv_mul_cancel,one_mul]
  let fwd : {u : U // localConductorOrbitMap4 P v hP t u=x} →
      {u : U // localConductorOrbitMap4 P v hP t u=y} := fun u => ⟨g*u.val,by
    rw [localConductorOrbitMap4_mul P v hP t g u.val a (u.property.trans ha.symm),hg]
    exact hb⟩
  let rev : {u : U // localConductorOrbitMap4 P v hP t u=y} →
      {u : U // localConductorOrbitMap4 P v hP t u=x} := fun u => ⟨g⁻¹*u.val,by
    rw [localConductorOrbitMap4_mul P v hP t g⁻¹ u.val b (u.property.trans hb.symm),hg']
    exact ha⟩
  exact
    { toFun := fwd
      invFun := rev
      left_inv := fun u => Subtype.ext (show g⁻¹*(g*u.val)=u.val by simp [←mul_assoc])
      right_inv := fun u => Subtype.ext (show g*(g⁻¹*u.val)=u.val by simp [←mul_assoc]) }

/-- Unit average of the exact lattice membership indicator at a
valuation tuple. -/
def localConductorUnitMean4 (H : AddSubgroup G) (t : T) : ℝ :=
  (Nat.card {u : U // (u.val : G)*Ideal.Quotient.mk C₀
    (localConductorBoxGenerator4 P v hP t) ∈ H} : ℝ) / Nat.card U

theorem localConductorUnitMean4_eq (H : AddSubgroup G) (t : T) :
    localConductorUnitMean4 P v hP H t =
      (Nat.card {x : G // x∈H ∧ x∈localConductorShell4 P v hP t} : ℝ) /
        Nat.card (localConductorShell4 P v hP t) := by
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Finite Gˣ := Finite.of_injective Units.val Units.val_injective
  let : Finite U := Finite.of_injective Subtype.val Subtype.val_injective
  let S := localConductorShell4 P v hP t
  let : Finite S := Finite.of_injective Subtype.val Subtype.val_injective
  let : Nonempty S := (localConductorShell4_nonempty P v hP t).to_subtype
  let f := localConductorOrbitMap4 P v hP t
  let K : Set S := {x | x.val∈H}
  have he := finiteUniformFiber4 f (localConductorOrbitMap4_surjective P v hP t)
    (fun x y => Nat.card_congr (localConductorOrbitFiberEquiv4 P v hP t x y)) K
  let e : K ≃ {x : G // x∈H ∧ x∈S} :=
    { toFun := fun x => ⟨x.val.val,x.property,x.val.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  have h := Nat.card_congr e
  change localConductorUnitMean4 P v hP H t = _ at he
  rw [h] at he
  exact he

/-- Actual relative counting mass of a subgroup in a valuation box. -/
def localConductorRelativeBoxMass4 (H : AddSubgroup G) (k : T) : ℝ :=
  (Nat.card ↥(H ⊓ localConductorQuotientBox4 P v hP k) : ℝ) /
    Nat.card (localConductorQuotientBox4 P v hP k)

/-- Exact conditional tail transform of the unit-averaged lattice. -/
theorem localConductorRelativeBoxMass4_transform (H : AddSubgroup G) (k : T) :
    localConductorRelativeBoxMass4 P v hP H k =
      ∑ t : T, conductorBoxCoefficients4 d (localConductorUnitMean4 P v hP H) t *
        ∏ w : W, conductorBoxTail4 (localConductorResidueInv4 P v w) (k w) (t w) := by
  let a := localConductorUnitMean4 P v hP H
  let r := localConductorResidueInv4 P v
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  have hq : (v.asIdeal.absNorm : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (rationalLocalAbsNorm_prime4 v).ne_zero
  have hr (w : W) : r w ≠ 0 := inv_ne_zero (pow_ne_zero _ hq)
  rw [← conductorBoxConditionalTransform4 d r hr a k]
  rw [← localConductorQuotientBox4_probability P v hP k]
  unfold localConductorRelativeBoxMass4
  have hG : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hS (t : T) : (Nat.card (localConductorShell4 P v hP t) : ℝ) ≠ 0 := by
    let : Finite (localConductorShell4 P v hP t) := Finite.of_injective Subtype.val Subtype.val_injective
    let : Nonempty (localConductorShell4 P v hP t) := (localConductorShell4_nonempty P v hP t).to_subtype
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he (t : T) : (∏ w : W, conductorShellWeight4 (r w) (t w))*a t =
      (Nat.card {x : G // x∈H ∧ x∈localConductorShell4 P v hP t} : ℝ) / Nat.card G := by
    rw [show ∏ w : W, conductorShellWeight4 (r w) (t w) = _ from
      (localConductorShell4_probability P v hP t).symm,
      show a t = _ from localConductorUnitMean4_eq P v hP H t]
    rw [div_eq_mul_inv,div_eq_mul_inv]
    let w : ℝ := Nat.card (localConductorShell4 P v hP t)
    let n : ℝ := Nat.card {x : G // x∈H ∧ x∈localConductorShell4 P v hP t}
    change (w*(Nat.card G:ℝ)⁻¹)*(n*w⁻¹)=n*(Nat.card G:ℝ)⁻¹
    calc
      _ = n*(w*w⁻¹)*(Nat.card G:ℝ)⁻¹ := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hS t),mul_one]
  simp_rw [he]
  rw [localConductorBoxPartition4]
  push_cast
  rw [Finset.sum_div]
  have hsum :
      (∑ t : T, if k≤t then
        (Nat.card {x : G // x∈H ∧ x∈localConductorShell4 P v hP t} : ℝ) / Nat.card G else 0) =
      (∑ t : T, if k≤t then
        (Nat.card {x : G // x∈H ∧ x∈localConductorShell4 P v hP t} : ℝ) else 0) / Nat.card G := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [hsum,div_div_div_cancel_right₀ hG,Finset.sum_div]

end Local
end TruthMines.Results.GL4BeyondEndoscopy
