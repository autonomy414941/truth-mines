-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorUnitMean4
public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderEulerNumerator4

/-! # Actual product-unit action on normalized stable lattices

Multiplication by a product unit preserves saturation, stability and
colength. The actual finite unit average of dual lattice membership
is therefore the average of the original admissibility indicator under
a permutation of the whole genuine normalized lattice family. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => (monogenicLocalProductIntegers4 P v)
local notation "q" => v.asIdeal.absNorm

@[reducible] local instance localAboveNormedAlgebraUnitAction4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

@[reducible] local instance localProductAlgebraUnitAction4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

attribute [local instance] Place.Above.finite

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "d" => localConductorValuations4 P v hP
local notation "T" => (LocalConductorBox4 P v hP)
local notation "U" => (localConductorUnitGroup4 P v hP)
local notation "L" => localGorensteinPair4 P v hP
local notation "R₀" => (RingHom.range (monogenicLocalOrderIntoIntegers4 P v hP))

def localOrderUnitMul4 (u : Zˣ) : Z ≃ₗ[Z] Z where
  toFun x := u.val*x
  invFun x := (u⁻¹).val*x
  left_inv x := by simp [←mul_assoc]
  right_inv x := by simp [←mul_assoc]
  map_add' x y := mul_add _ _ _
  map_smul' r x := by
    change u.val*(r*x)=r*(u.val*x)
    exact mul_left_comm _ _ _

/-- Multiply a genuine normalized stable lattice by an actual product
unit. -/
def localNormalizedUnitAction4 (u : Zˣ) (M : NormalizedLocalOrderLattice4 P v hP) :
    NormalizedLocalOrderLattice4 P v hP where
  carrier := M.carrier.map (localOrderUnitMul4 P v u).toLinearMap.toAddMonoidHom
  stable r hr x hx := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨r*y,M.stable r hr y hy,by
      change u.val*(r*y)=r*(u.val*y)
      exact mul_left_comm _ _ _⟩
  saturated := by
    let A := (localOrderUnitMul4 P v u).toLinearMap
    change Submodule.span Z (A '' (M.carrier : Set Z)) = ⊤
    rw [← Submodule.map_span]
    have he : Submodule.span Z (M.carrier : Set Z) = ⊤ := M.saturated
    rw [he,Submodule.map_top]
    exact LinearMap.range_eq_top.2 (localOrderUnitMul4 P v u).surjective

theorem localNormalizedUnitAction4_inv (u : Zˣ) (M : NormalizedLocalOrderLattice4 P v hP) :
    localNormalizedUnitAction4 P v hP u⁻¹ (localNormalizedUnitAction4 P v hP u M) = M := by
  apply NormalizedLocalOrderLattice4.ext
  change (M.carrier.map (localOrderUnitMul4 P v u).toLinearMap.toAddMonoidHom).map
    (localOrderUnitMul4 P v u⁻¹).toLinearMap.toAddMonoidHom = _
  rw [AddSubgroup.map_map]
  have he : ((localOrderUnitMul4 P v u⁻¹).toLinearMap.toAddMonoidHom).comp
      ((localOrderUnitMul4 P v u).toLinearMap.toAddMonoidHom) = AddMonoidHom.id Z := by
    apply AddMonoidHom.ext
    intro x
    change (u⁻¹).val*(u.val*x)=x
    simp [←mul_assoc]
  rw [he,AddSubgroup.map_id]

def localNormalizedUnitEquiv4 (u : Zˣ) : NormalizedLocalOrderLattice4 P v hP ≃
    NormalizedLocalOrderLattice4 P v hP where
  toFun := localNormalizedUnitAction4 P v hP u
  invFun := localNormalizedUnitAction4 P v hP u⁻¹
  left_inv := localNormalizedUnitAction4_inv P v hP u
  right_inv M := by simpa only [inv_inv] using localNormalizedUnitAction4_inv P v hP u⁻¹ M

theorem localNormalizedUnitAction4_colength (u : Zˣ) (M : NormalizedLocalOrderLattice4 P v hP) :
    normalizedLocalOrderColength4 P v hP (localNormalizedUnitAction4 P v hP u M) =
      normalizedLocalOrderColength4 P v hP M := by
  have h := AddSubgroup.index_map_equiv M.carrier (localOrderUnitMul4 P v u).toAddEquiv
  change (localNormalizedUnitAction4 P v hP u M).carrier.index = M.carrier.index at h
  rw [normalizedLocalOrderColength4_spec,normalizedLocalOrderColength4_spec] at h
  exact (Nat.pow_right_injective (rationalLocalAbsNorm_prime4 v).one_lt) h

/-- Every unit in the finite image has an actual integral product-unit
representative; its chosen representative is only used after
establishing independence in the quotient. -/
def localConductorUnitRep4 (u : U) : Zˣ := u.property.choose

theorem localConductorUnitRep4_spec (u : U) :
    Units.map (Ideal.Quotient.mk C₀).toMonoidHom (localConductorUnitRep4 P v hP u) = u.val :=
  u.property.choose_spec

/-- Dual membership at the actual product-unit orbit point is the
original valuation admissibility for the transformed lattice. -/
theorem localConductorUnitDualIndicator4 (M : NormalizedLocalOrderLattice4 P v hP)
    (t : T) (u : U) :
    (u.val : G)*Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t) ∈
      (localConductorLatticeDual4 P v hP M.carrier).map (localConductorQuotientMap4 P v hP) ↔
    localValuationValid4 P v hP
      (localNormalizedUnitAction4 P v hP (localConductorUnitRep4 P v hP u) M) (fun w => (t w).val) := by
  let a := localConductorUnitRep4 P v hP u
  let z := localConductorBoxGenerator4 P v hP t
  let D := localConductorLatticeDual4 P v hP M.carrier
  let f := localConductorQuotientMap4 P v hP
  have he : (u.val : G) = Ideal.Quotient.mk C₀ a.val :=
    (congrArg Units.val (localConductorUnitRep4_spec P v hP u)).symm
  rw [he, ←map_mul]
  change a.val*z ∈ (D.map f).comap f ↔ _
  rw [AddSubgroup.comap_map_eq,localConductorQuotientMap4_ker,
    sup_of_le_left (localConductorLatticeDual4_containsConductor P v hP M.carrier)]
  constructor
  · intro h x hx
    obtain ⟨m,hm,rfl⟩ := hx
    change z*(a.val*m) ∈ R₀
    have hR : (z*(a.val*m)).val ∈ (monogenicLocalOrderEmbed4 P v).range := by
      apply (localGorensteinPair4_selfDual P v hP _).mp
      intro r hr
      obtain ⟨w,rfl⟩ := hr
      let r' := monogenicLocalOrderIntoIntegers4 P v hP w
      have hr' : r' ∈ R₀ := ⟨w,rfl⟩
      have hm' := M.stable r' hr' m hm
      change L (z.val*(a.val.val*m.val)) r'.val ∈ O
      have heq : z.val*(a.val.val*m.val) = (a.val.val*z.val)*m.val := by ring
      rw [heq,localGorensteinPair4_assoc,mul_comm m.val r'.val]
      exact h (r'*m) hm'
    obtain ⟨w,hw⟩ := hR
    exact ⟨w,Subtype.ext hw⟩
  · intro h m hm
    have hx : a.val*m ∈ (localNormalizedUnitAction4 P v hP a M).carrier := ⟨m,hm,rfl⟩
    have hh := h (a.val*m) hx
    obtain ⟨w,hw⟩ := hh
    have hR : (z*(a.val*m)).val ∈ (monogenicLocalOrderEmbed4 P v).range :=
      ⟨w,congrArg Subtype.val hw⟩
    change L (a.val.val*z.val) m.val ∈ O
    rw [localGorensteinPair4_apply,mul_comm a.val.val z.val,mul_assoc]
    exact localGorensteinLinear4_integral P v hP hR

end Local
end TruthMines.Results.GL4BeyondEndoscopy
