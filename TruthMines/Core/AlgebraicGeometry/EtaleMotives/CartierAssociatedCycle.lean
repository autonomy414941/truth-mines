/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPullImage

/-! # The Cartier divisor group and its associated Weil cycle
Locally principal rational equations modulo actual stalk units form the Cartier group of an integral scheme. On a Noetherian integral scheme their orders give a homogeneous cycle in codimension one, compatible with principal divisors. Passage to the native Chow quotient kills principal changes.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Set Filter
open scoped Topology
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u
variable (X : Scheme.{u}) [IsIntegral X]

/-- Units of the actual local ring, viewed inside the rational function field. -/
def stalkRationalUnits (x : X) : Subgroup X.functionFieldˣ :=
  (Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom).range

/-- A local rational equation modulo multiplication by a local unit. -/
abbrev CartierGerm (x : X) := X.functionFieldˣ ⧸ stalkRationalUnits X x

def principalCartierGerm (x : X) : X.functionFieldˣ →* CartierGerm X x :=
  QuotientGroup.mk' _

/-- Cartier divisors on an integral scheme, in the locally principal
rational-equation model: stalk classes are locally given by one rational function. -/
def cartierDivisors : Subgroup (∀ x : X, CartierGerm X x) where
  carrier c := ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧ ∃ q : X.functionFieldˣ,
    ∀ y ∈ U, c y = principalCartierGerm X y q
  one_mem' x := ⟨⊤, by simp, 1, fun y _ ↦ by change (1 : CartierGerm X y) = principalCartierGerm X y 1; exact (map_one (principalCartierGerm X y)).symm⟩
  mul_mem' := by
    intro a b ha hb x
    obtain ⟨U,hxU,q,hq⟩ := ha x
    obtain ⟨V,hxV,r,hr⟩ := hb x
    exact ⟨U ⊓ V, ⟨hxU,hxV⟩, q*r, fun y hy ↦ by
      rw [map_mul]; exact congrArg₂ (· * ·) (hq y hy.1) (hr y hy.2)⟩
  inv_mem' := by
    intro a ha x
    obtain ⟨U,hxU,q,hq⟩ := ha x
    exact ⟨U,hxU,q⁻¹, fun y hy ↦ by rw [map_inv]; exact congrArg Inv.inv (hq y hy)⟩

def principalCartier : X.functionFieldˣ →* cartierDivisors X where
  toFun q := ⟨fun x ↦ principalCartierGerm X x q, fun x ↦ ⟨⊤, by simp, q, fun _ _ ↦ rfl⟩⟩
  map_one' := Subtype.ext (funext fun x ↦ map_one (principalCartierGerm X x))
  map_mul' q r := Subtype.ext (funext fun x ↦ map_mul (principalCartierGerm X x) q r)

section Weil
variable [IsLocallyNoetherian X]

def rationalOrderAt (x : X) : X.functionFieldˣ →* Multiplicative ℤ where
  toFun q := Multiplicative.ofAdd (X.ord q.val x)
  map_one' := by
    have h := X.ord_mul (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    exact congrArg Multiplicative.ofAdd (by omega : X.ord 1 x = 0)
  map_mul' q r := congrArg Multiplicative.ofAdd (X.ord_mul q.ne_zero r.ne_zero)

theorem stalkRationalUnits_le_orderKer (x : X) :
    stalkRationalUnits X x ≤ (rationalOrderAt X x).ker := by
  rintro a ⟨b,rfl⟩
  change Multiplicative.ofAdd (X.ord (algebraMap (X.presheaf.stalk x) X.functionField b.val) x) = 1
  apply congrArg Multiplicative.ofAdd
  by_cases hx : coheight x = 1
  · apply (X.ord_eq_iff hx ((Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom b).ne_zero)).mpr
    let : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
    exact Ring.ordFrac_of_isUnit b.isUnit
  · exact X.ord_eq_zero_of_coheight_neq_one hx _

def cartierGermOrder (x : X) : CartierGerm X x →* Multiplicative ℤ :=
  QuotientGroup.lift _ (rationalOrderAt X x) (stalkRationalUnits_le_orderKer X x)

@[simp] theorem cartierGermOrder_principal (x : X) (q : X.functionFieldˣ) :
    (cartierGermOrder X x (principalCartierGerm X x q)).toAdd = X.ord q.val x := rfl

def cartierOrder (D : cartierDivisors X) (x : X) : ℤ := (cartierGermOrder X x (D.val x)).toAdd

theorem cartierOrder_local (D : cartierDivisors X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ q : X.functionFieldˣ, ∀ y ∈ U, cartierOrder X D y = X.ord q.val y := by
  obtain ⟨U,hx,q,hq⟩ := D.property x
  exact ⟨U,hx,q,fun y hy ↦ by rw [cartierOrder, hq y hy, cartierGermOrder_principal]⟩

variable [NoetherianSpace X]

/-- The actual associated Weil cycle: local coefficients are the lengths
defining the order at a codimension-one stalk, even on singular X. -/
def cartierWeilCycle (D : cartierDivisors X) : AlgebraicCycle X ℤ where
  toFun := cartierOrder X D
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    obtain ⟨U,hx,q,hq⟩ := cartierOrder_local X D x
    refine ⟨U, ?_, (finite_support_order q.val).subset ?_⟩
    · exact U.isOpen.mem_nhds hx
    · intro y hy
      change X.ord q.val y ≠ 0
      rw [← hq y hy.1]
      exact hy.2

@[simp] theorem cartierWeilCycle_principal (q : X.functionFieldˣ) :
    cartierWeilCycle X (principalCartier X q) = principalCycle q.val := by
  ext x
  rfl

theorem cartierWeilCycle_mul (D E : cartierDivisors X) :
    cartierWeilCycle X (D*E) = cartierWeilCycle X D + cartierWeilCycle X E := by
  ext x
  exact congrArg Multiplicative.toAdd (map_mul (cartierGermOrder X x) (D.val x) (E.val x))

/-- The Weil cycle of a Cartier divisor is homogeneous of actual codimension one. -/
theorem cartierWeilCycle_mem (δ : CycleDimensionFunction X) (D : cartierDivisors X) :
    cartierWeilCycle X D ∈ degreeCycles δ (δ.dim (genericPoint X)-1) := by
  intro x hx
  obtain ⟨U,hxU,q,heu⟩ := cartierOrder_local X D x
  have hn : X.ord q.val x ≠ 0 := by
    rw [← heu x hxU]
    exact hx
  have he := dimension_order_support δ q.val hn
  exact eq_sub_of_add_eq he.symm

/-- The geometric divisor cycle with its canonical dimension witness. -/
def cartierGradedCycle (δ : CycleDimensionFunction X) :
    Additive (cartierDivisors X) →+ degreeCycles δ (δ.dim (genericPoint X)-1) where
  toFun D := ⟨cartierWeilCycle X D.toMul, cartierWeilCycle_mem X δ D.toMul⟩
  map_add' D E := Subtype.ext (cartierWeilCycle_mul X D.toMul E.toMul)
  map_zero' := by
    apply Subtype.ext
    ext x
    exact congrArg Multiplicative.toAdd (map_one (cartierGermOrder X x))

end Weil

variable [_root_.AlgebraicGeometry.IsNoetherian X]

/-- Associated cycle, now in the native quotient by rational equivalence. -/
def cartierChow (δ : CycleDimensionFunction X) :
    Additive (cartierDivisors X) →+ ChowGroup δ (δ.dim (genericPoint X)-1) :=
  (QuotientAddGroup.mk' _).comp (cartierGradedCycle X δ)

theorem cartierChow_principal (δ : CycleDimensionFunction X) (q : X.functionFieldˣ) :
    cartierChow X δ (.ofMul (principalCartier X q)) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply (mem_relationCycles_iff _ _ _).mp
  change cartierWeilCycle X (principalCartier X q) ∈ relationCycles _ _
  rw [cartierWeilCycle_principal]
  exact principalCycle_mem_relation δ _ (by omega) q.val q.ne_zero

/-- Invariance under linear equivalence is independent of normality or smoothness. -/
theorem cartierChow_mul_principal (δ : CycleDimensionFunction X) (D : cartierDivisors X)
    (q : X.functionFieldˣ) :
    cartierChow X δ (.ofMul (D * principalCartier X q)) = cartierChow X δ (.ofMul D) := by
  change cartierChow X δ (.ofMul D + .ofMul (principalCartier X q)) = _
  rw [map_add, cartierChow_principal, add_zero]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
