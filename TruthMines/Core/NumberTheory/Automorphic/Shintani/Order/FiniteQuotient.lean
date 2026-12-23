/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteAlgebra
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteClasses

/-!
# FiniteQuotient

Actual integral unit quotients and their Frobenius norm, including functorial reduction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section FiniteOrderQuotientUnits

/-! The integral units of a finite free local order lift every finite quotient unit. -/


open scoped TensorProduct
open Algebra IsLocalRing Module

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R M A : Type*} [CommRing R] [IsLocalRing R] [Ring M] [Algebra R M]
  [Ring A] [Algebra R A] [Module.Free R M] [Module.Finite R M] [Finite A]

/-- No Jacobson hypothesis on the order ideal is required: finite ring
unit lifting follows the lift through the finite local scalar quotient. -/
theorem order_units_surjective_of_finite_quotient (q : M →ₐ[R] A) (hq : Function.Surjective q) :
    Function.Surjective (Units.map q.toRingHom.toMonoidHom) := by
  classical
  rcases subsingleton_or_nontrivial A with hs | hnt
  · let : Subsingleton A := hs
    intro z
    exact ⟨1, Subsingleton.elim _ _⟩
  · let : Nontrivial A := hnt
    let J := RingHom.ker (algebraMap R A)
    let T := R ⧸ J
    let φ : T →+* A := RingHom.kerLift (algebraMap R A)
    let : Finite T := Finite.of_injective φ (RingHom.kerLift_injective _)
    let : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top (algebraMap R A))
    have hRT : Function.Surjective (algebraMap R T) := Ideal.Quotient.mk_surjective
    let : IsLocalHom (algebraMap R T) := IsLocalHom.of_surjective _ hRT
    have hcentral (r : T) (x : A) : Commute (φ r) x := by
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
      exact Algebra.commutes r x
    let : Algebra T A := φ.toAlgebra' hcentral
    let : IsScalarTower R T A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let B := T ⊗[R] M
    let f := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R T A) q
      (fun t x => Algebra.commutes t (q x))
    have hf (x : M) : f ((1 : T) ⊗ₜ[R] x) = q x := by
      change (IsScalarTower.toAlgHom R T A) 1 * q x = q x
      rw [map_one, one_mul]
    have hfs : Function.Surjective f := by
      intro a
      obtain ⟨x,rfl⟩ := hq a
      exact ⟨(1 : T) ⊗ₜ[R] x, hf x⟩
    let β := Module.Free.chooseBasis R M
    let : Module.Finite T B := Module.Finite.of_basis (β.baseChange T)
    let : Finite B := Module.finite_of_finite T
    intro u
    obtain ⟨v,hv⟩ := finite_ring_units_map_surjective f.toRingHom hfs u
    obtain ⟨x,hx⟩ := tensor_units_surjective_of_local (T := T) (M := M) hRT v
    refine ⟨x, Units.ext ?_⟩
    calc
      q x.val = f ((1 : T) ⊗ₜ[R] x.val) := (hf _).symm
      _ = f v.val := congrArg f (congrArg Units.val hx)
      _ = u.val := congrArg Units.val hv

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end FiniteOrderQuotientUnits

section ActualOrderNorm

/-! The norm for finite quotients of arbitrary orders at genuine unramified places. -/


open IsLocalRing Matrix Module MulAction NumberField Polynomial
open scoped BigOperators TensorProduct
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

/-- The residue-degree power of arithmetic Frobenius is the identity on every extended order. -/
theorem finitePlaceOrderUnitFrob_period {A : Type*} [Ring A] [Algebra (integers v.place.Completion) A]
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    orderUnitFrob (A := A) σ ^ w.relF (algebraMap K L) = 1 := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let g₀ : stabilizer Gal(L/K) (Place.fin w) := ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let d := w.relF (algebraMap K L)
  let act := (tensorRightAutHom (R := R) (A := A) (S := S)).comp (actualIntegerFrobHom hw)
  have h : (act g₀) ^ d = 1 := by rw [← map_pow, arithmeticFrob_pow_relF hw he hg, map_one]
  apply MulEquiv.ext
  intro u
  apply Units.ext
  rw [orderUnitFrob_pow_val]
  change (act g₀ ^ d) u.val = u.val
  rw [h]
  rfl

set_option maxHeartbeats 600000 in
/-- Arithmetic norms classify the ordinary and twisted unit classes
of every finite algebra over an actual completed local integer ring. -/
theorem finitePlaceOrderNormClasses {A : Type*} [Ring A] [Finite A]
    [Algebra (integers v.place.Completion) A]
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let S := integers w.place.Completion
    let τ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    OrderNormClassStatement (orderUnitFrob (A := A) τ) (w.relF (algebraMap K L))
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := S)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : FiniteDimensional v.place.Completion w.place.Completion := Place.mapAlgebra_finite _ hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let k := res v.place.Completion
  let l := res w.place.Completion
  let : Fintype k := Fintype.ofFinite _
  let : Module.Finite k l := Module.Finite.of_finite
  let : Algebra.IsAlgebraic k l := Algebra.IsAlgebraic.of_finite k l
  let D := stabilizer Gal(L/K) (Place.fin w)
  let : Fintype D := Fintype.ofFinite _
  let g₀ : D := ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let d := w.relF (algebraMap K L)
  let act : D →* (S ≃ₐ[R] S) := actualIntegerFrobHom hw
  have hgd : g₀ ^ d = 1 := arithmeticFrob_pow_relF hw he hg
  have henum : Function.Bijective (fun j : Fin d => g₀ ^ j.val) :=
    bijective_arithmeticFrob_powers (K := K) (L := L) (v := v) (w := w) hw he hg
  have hbi : ∃ B : Basis D R S, ∀ a c, act a (B c) = B (a * c) :=
    exists_actual_integral_normal_basis (K := K) (L := L) (v := v) (w := w) hw he
  let bi := hbi.choose
  have hbin := hbi.choose_spec
  have hex : ∃ m : ℕ, 0 < m ∧ maximalIdeal R ^ m ≤ RingHom.ker (algebraMap R A) :=
    exists_positive_pow_scalar_ker
  obtain ⟨m,hm,hmA⟩ := hex
  let I := maximalIdeal R ^ m
  let J := I.map (algebraMap R S)
  let Q := S ⧸ J
  let A₀ := R ⧸ I
  let actQ : D →* (Q ≃ₐ[A₀] Q) := (quotientFrobHom I).comp act
  let σ := actQ g₀
  have hσd : σ ^ d = 1 := by change (actQ g₀) ^ d = _; rw [← map_pow, hgd, map_one]
  have hσR : σ.toRingEquiv ^ d = 1 := by
    apply RingEquiv.ext
    intro z
    have h := DFunLike.congr_fun hσd z
    rw [RingAut.coe_pow]
    rw [AlgEquiv.coe_pow] at h
    exact h
  have hbQ : ∃ b : Basis D A₀ Q, ∀ a c, actQ a (b c) = b (a * c) :=
    exists_actual_congruence_normal_basis (K := K) (L := L) (v := v) (w := w) hw he m
  have hdata := cyclic_normalBasis_trace_fixed (R := A₀) (S := Q) (G := D)
    actQ hbQ.choose hbQ.choose_spec g₀ d henum
  let t := hdata.2.1.choose
  have ht := hdata.2.1.choose_spec
  have hJ : J = maximalIdeal S ^ m :=
    map_maximalIdeal_pow_of_full_residue_degree (actual_unramified_full_residue_degree hw he) m
  let : Finite Q := by
    change Finite (S ⧸ J)
    rw [hJ]
    exact actual_finite_congruence_ring w m
  have hle : J ≤ maximalIdeal S := by rw [hJ]; exact Ideal.pow_le_self hm.ne'
  let q : Q →+* l := Ideal.Quotient.factor hle
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := residue_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have hqker (x : Q) (hx : q x = 0) : IsNilpotent x := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨m,?_⟩
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hJ]
    exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hx) m
  have hqF (z : Q) : q (σ z) = FiniteField.frobeniusAlgEquivOfAlgebraic k l (q z) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx := actualIntegerFrob_residue hw hg x
    rw [Nat.card_eq_fintype_card] at hx
    exact hx
  have hd : Module.finrank k l = d := actual_residue_finrank hw
  have hn : σ.toRingEquiv ^ Module.finrank k l = 1 := by rw [hd]; exact hσR
  have htn : ∑ j ∈ Finset.range (Module.finrank k l), (σ.toRingEquiv ^ j) t = 1 := by
    rw [hd]
    exact ht
  exact orderNormClassesOfScalarQuotient (R := R) (A := A) (S := S) (G := D)
    act bi hbin g₀ d henum hgd I hmA
    (fun p hp hs u hu => hd ▸ monicNilpotentNorm_surjective (k := k) q hq hqker σ.toRingEquiv
      hn hqF t htn p hp hs u hu)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end ActualOrderNorm

section NativeOrderUnits

/-! Native integral groups and the two-sided congruence kernel at an order. -/


open scoped TensorProduct
open Algebra IsLocalRing Module
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R M S : Type*} [CommRing R] [Ring M] [Algebra R M]
  [CommRing S] [Algebra R S]
variable (I : Ideal M) [I.IsTwoSided]

/-- Reduction on the units of the original integral order. -/
def baseOrderUnitReduction : Mˣ →* (M ⧸ I)ˣ :=
  Units.map (orderQuotientHom (R := R) I).toRingHom.toMonoidHom

/-- Reduction on the base-changed integral order is linear over
the extended coefficient ring. -/
def relativeOrderRingReduction : S ⊗[R] M →ₐ[S] S ⊗[R] (M ⧸ I) :=
  Algebra.TensorProduct.map (AlgHom.id S S) (orderQuotientHom (R := R) I)

/-- Unit reduction on the extended order, in the coefficient-on-right
convention of the norm correspondence. -/
def relativeOrderUnitReduction : (S ⊗[R] M)ˣ →* ((M ⧸ I) ⊗[R] S)ˣ :=
  (Units.mapEquiv (Algebra.TensorProduct.comm R S (M ⧸ I)).toRingEquiv.toMulEquiv).toMonoidHom.comp
    (Units.map (relativeOrderRingReduction (R := R) (S := S) I).toRingHom.toMonoidHom)

theorem relativeOrderRingReduction_surjective :
    Function.Surjective (relativeOrderRingReduction (R := R) (S := S) I) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨s ⊗ₜ x, rfl⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩

/-- The base kernel is exactly the ordinary congruence condition
on the unit, not on an arbitrary choice of representative. -/
theorem baseOrderUnit_mem_ker_iff (u : Mˣ) :
    u ∈ (baseOrderUnitReduction (R := R) I).ker ↔ u.val - 1 ∈ I := by
  change Units.map (orderQuotientHom (R := R) I).toRingHom.toMonoidHom u = 1 ↔ _
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

private theorem relativeOrderUnitReduction_val (u : (S ⊗[R] M)ˣ) :
    (relativeOrderUnitReduction (R := R) (S := S) I u).val =
      orderTensorReduction (R := R) (S := S) I (Algebra.TensorProduct.comm R S M u.val) := by
  change Algebra.TensorProduct.comm R S (M ⧸ I) (relativeOrderRingReduction I u.val) = _
  generalize u.val = z
  induction z using TensorProduct.inductionOn with
  | tmul s x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The relative kernel identifies exactly with the image of the
tensored ideal (written after the canonical switch of factors). -/
theorem relativeOrderUnit_mem_ker_iff (u : (S ⊗[R] M)ˣ) :
    u ∈ (relativeOrderUnitReduction (R := R) (S := S) I).ker ↔
      Algebra.TensorProduct.comm R S M u.val - 1 ∈ LinearMap.range
        (TensorProduct.map (I.restrictScalars R).subtype (LinearMap.id : S →ₗ[R] S)) := by
  change relativeOrderUnitReduction I u = 1 ↔ _
  let u' := Units.mapEquiv (Algebra.TensorProduct.comm R S M).toRingEquiv.toMulEquiv u
  have hr : relativeOrderUnitReduction I u =
      Units.map (orderTensorReduction (R := R) (S := S) I).toRingHom.toMonoidHom u' :=
    Units.ext (relativeOrderUnitReduction_val I u)
  rw [hr]
  exact orderTensorUnit_kernel_iff I u'

variable [IsLocalRing R] [IsLocalRing S] [Module.Free R M] [Module.Finite R M] [Finite (M ⧸ I)]

theorem baseOrderUnitReduction_surjective :
    Function.Surjective (baseOrderUnitReduction (R := R) I) :=
  order_units_surjective_of_finite_quotient _ Ideal.Quotient.mk_surjective

omit [IsLocalRing R] in
theorem relativeOrderUnitReduction_surjective {ι : Type*} [Fintype ι] (b : Basis ι R S) :
    Function.Surjective (relativeOrderUnitReduction (R := R) (S := S) I) := by
  let : Module.Free S (S ⊗[R] M) := Module.Free.of_basis ((Module.Free.chooseBasis R M).baseChange S)
  let : Module.Finite S (S ⊗[R] M) := Module.Finite.of_basis ((Module.Free.chooseBasis R M).baseChange S)
  let : Finite ((M ⧸ I) ⊗[R] S) := Finite.of_equiv (ι → M ⧸ I) (tensorRightCoords b).symm.toEquiv
  let : Finite (S ⊗[R] (M ⧸ I)) :=
    Finite.of_injective _ (Algebra.TensorProduct.comm R S (M ⧸ I)).injective
  have hs := order_units_surjective_of_finite_quotient (R := S)
    (relativeOrderRingReduction (R := R) (S := S) I) (relativeOrderRingReduction_surjective I)
  exact (Units.mapEquiv (Algebra.TensorProduct.comm R S (M ⧸ I)).toRingEquiv.toMulEquiv).surjective.comp hs

/-- The genuine congruence quotient is the unit group of the
finite two-sided quotient algebra. -/
def baseOrderUnitQuotientEquiv :
    Mˣ ⧸ (baseOrderUnitReduction (R := R) I).ker ≃* (M ⧸ I)ˣ :=
  QuotientGroup.quotientKerEquivOfSurjective _ (baseOrderUnitReduction_surjective (R := R) I)

/-- The genuine relative congruence quotient is the unit group of
the scalar extension of the finite algebra. -/
def relativeOrderUnitQuotientEquiv {ι : Type*} [Fintype ι] (b : Basis ι R S) :
    (S ⊗[R] M)ˣ ⧸ (relativeOrderUnitReduction (R := R) (S := S) I).ker ≃*
      ((M ⧸ I) ⊗[R] S)ˣ :=
  QuotientGroup.quotientKerEquivOfSurjective _ (relativeOrderUnitReduction_surjective I b)

omit [IsLocalRing R] [IsLocalRing S] [Module.Free R M] [Module.Finite R M] [Finite (M ⧸ I)] in
/-- The upstairs action is the actual action on the coefficient
factor of the integral order, prior to reduction. -/
def relativeOrderUnitFrob (σ : S ≃ₐ[R] S) : MulAut (S ⊗[R] M)ˣ :=
  Units.mapEquiv (Algebra.TensorProduct.congr σ (AlgEquiv.refl : M ≃ₐ[R] M)).toRingEquiv.toMulEquiv

omit [IsLocalRing R] [IsLocalRing S] [Module.Free R M] [Module.Finite R M] [Finite (M ⧸ I)] in
/-- Actual arithmetic Frobenius commutes with unit reduction,
so the finite automorphism is the induced congruence automorphism. -/
theorem relativeOrderUnitReduction_frob (σ : S ≃ₐ[R] S) (u : (S ⊗[R] M)ˣ) :
    relativeOrderUnitReduction I (relativeOrderUnitFrob σ u) =
      orderUnitFrob σ (relativeOrderUnitReduction I u) := by
  apply Units.ext
  rw [relativeOrderUnitReduction_val]
  change orderTensorReduction I (Algebra.TensorProduct.comm R S M
    (Algebra.TensorProduct.congr σ (AlgEquiv.refl : M ≃ₐ[R] M) u.val)) =
      tensorRightAut (A := M ⧸ I) σ (relativeOrderUnitReduction I u).val
  rw [relativeOrderUnitReduction_val]
  generalize u.val = z
  induction z using TensorProduct.inductionOn with
  | tmul s x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end NativeOrderUnits

section OrderGroupTransport

/-! Direct untwisted and twisted class transport on the native congruence quotient. -/


open scoped TensorProduct
open Algebra
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {G H G' H' : Type*} [Group G] [Group H] [Group G'] [Group H']

/-- Transport a coefficient automorphism back to its native quotient. -/
def transportOrderMulAut (e : G ≃* G') (F : MulAut G') : MulAut G :=
  e.trans (F.trans e.symm)

@[simp] theorem orderMulAut_intertwine (e : G ≃* G') (F : MulAut G') (u : G) :
    e (transportOrderMulAut e F u) = F (e u) :=
  e.apply_symm_apply _

/-- Transport the scalar inclusion to the native congruence quotients. -/
def transportOrderUnitInclusion (e : G ≃* G') (f : H ≃* H') (i : H' →* G') : H →* G :=
  e.symm.toMonoidHom.comp (i.comp f.toMonoidHom)

@[simp] theorem orderUnitInclusion_intertwine (e : G ≃* G') (f : H ≃* H') (i : H' →* G') (u : H) :
    e (transportOrderUnitInclusion e f i u) = i (f u) :=
  e.apply_symm_apply _

/-- An isomorphism respects ordinary conjugacy classes. -/
private def orderOrdinaryClassCongr (f : H ≃* H') : ConjClasses H ≃ ConjClasses H' where
  toFun := ConjClasses.map f.toMonoidHom
  invFun := ConjClasses.map f.symm.toMonoidHom
  left_inv x := by
    obtain ⟨y,rfl⟩ := x.exists_rep
    change ConjClasses.mk (f.symm (f y)) = ConjClasses.mk y
    rw [f.symm_apply_apply]
  right_inv x := by
    obtain ⟨y,rfl⟩ := x.exists_rep
    change ConjClasses.mk (f (f.symm y)) = ConjClasses.mk y
    rw [f.apply_symm_apply]

private theorem transported_inv_intertwine (e : G ≃* G') (F : MulAut G') (x : G') :
    e.symm (F x) = transportOrderMulAut e F (e.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, orderMulAut_intertwine, e.apply_symm_apply]

/-- An equivariant isomorphism respects the twisted conjugacy
quotient without a choice of representatives. -/
private def orderTwistedClassCongr (e : G ≃* G') (F : MulAut G') (d : ℕ) :
    Quotient (twistedSetoid (transportOrderMulAut e F) d) ≃ Quotient (twistedSetoid F d) where
  toFun := twistedClassMap _ _ e.toMonoidHom (orderMulAut_intertwine e F) d
  invFun := twistedClassMap _ _ e.symm.toMonoidHom (transported_inv_intertwine e F) d
  left_inv q := by
    refine Quotient.inductionOn q fun x => ?_
    change Quotient.mk _ (twistedFixedMap _ _ _ _ _ (twistedFixedMap _ _ _ _ _ x)) = Quotient.mk _ x
    congr 1
    apply Subtype.ext
    exact e.symm_apply_apply _
  right_inv q := by
    refine Quotient.inductionOn q fun x => ?_
    change Quotient.mk _ (twistedFixedMap _ _ _ _ _ (twistedFixedMap _ _ _ _ _ x)) = Quotient.mk _ x
    congr 1
    apply Subtype.ext
    exact e.apply_symm_apply _

private def transportedTwistedCentralizer (e : G ≃* G') (F : MulAut G') (d : ℕ)
    (x : fixedGroup (transportOrderMulAut e F ^ d)) :
    twistedCentralizer (transportOrderMulAut e F) d x ≃*
      twistedCentralizer F d
        (twistedFixedMap _ _ e.toMonoidHom (orderMulAut_intertwine e F) d x) := by
  let F₀ := transportOrderMulAut e F
  let X := twistedFixedMap F₀ F e.toMonoidHom (orderMulAut_intertwine e F) d x
  have hm (u : G) : e u ∈ twistedCentralizer F d X ↔ u ∈ twistedCentralizer F₀ d x := by
    have hp : e ((F₀ ^ d) u) = (F ^ d) (e u) :=
      mulAut_pow_map_intertwining F₀ F e.toMonoidHom (orderMulAut_intertwine e F) d u
    have hc : e ((x : G) * F₀ u * (x : G)⁻¹) = e (x : G) * F (e u) * (e (x : G))⁻¹ := by
      simp only [F₀, map_mul, map_inv, orderMulAut_intertwine]
    change ((F ^ d) (e u) = e u ∧ e (x : G) * F (e u) * (e (x : G))⁻¹ = e u) ↔
      ((F₀ ^ d) u = u ∧ (x : G) * F₀ u * (x : G)⁻¹ = u)
    rw [← hp, ← hc]
    simp only [e.apply_eq_iff_eq]
  refine (e.subgroupMap _).trans (MulEquiv.subgroupCongr ?_)
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (hm u).2 hu
  · intro hz
    exact ⟨e.symm z, (hm _).1 (by simpa only [e.apply_symm_apply] using hz), e.apply_symm_apply z⟩

private def ordinaryCentralizerCongr (f : H ≃* H') (y : H) :
    Subgroup.centralizer ({y} : Set H) ≃* Subgroup.centralizer ({f y} : Set H') := by
  have hm (u : H) : f u ∈ Subgroup.centralizer ({f y} : Set H') ↔
      u ∈ Subgroup.centralizer ({y} : Set H) := by
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      ← f.map_mul, f.apply_eq_iff_eq]
  refine (f.subgroupMap _).trans (MulEquiv.subgroupCongr ?_)
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (hm u).2 hu
  · intro hz
    exact ⟨f.symm z, (hm _).1 (by simpa only [f.apply_symm_apply] using hz), f.apply_symm_apply z⟩

/-- The intrinsic norm characterization and stabilizer isomorphism
transfer unchanged to the two genuine unit quotients. -/
theorem orderNorm_transport (e : G ≃* G') (f : H ≃* H') (F : MulAut G') (d : ℕ) (i : H' →* G')
    (N : Quotient (twistedSetoid F d) ≃ ConjClasses H')
    (hN : ∀ (x : fixedGroup (F ^ d)) (y : H'),
      N (Quotient.mk _ x) = ConjClasses.mk y ↔ IsConj (twistedNorm F d x) (i y))
    (hStab : ∀ x : fixedGroup (F ^ d), ∃ y : H',
      N (Quotient.mk _ x) = ConjClasses.mk y ∧
        Nonempty (twistedCentralizer F d x ≃* Subgroup.centralizer ({y} : Set H'))) :
    let F₀ := transportOrderMulAut e F
    let i₀ := transportOrderUnitInclusion e f i
    ∃ N₀ : Quotient (twistedSetoid F₀ d) ≃ ConjClasses H,
      (∀ (x : fixedGroup (F₀ ^ d)) (y : H),
        N₀ (Quotient.mk _ x) = ConjClasses.mk y ↔ IsConj (twistedNorm F₀ d x) (i₀ y)) ∧
      ∀ x : fixedGroup (F₀ ^ d), ∃ y : H,
        N₀ (Quotient.mk _ x) = ConjClasses.mk y ∧
          Nonempty (twistedCentralizer F₀ d x ≃* Subgroup.centralizer ({y} : Set H)) := by
  let F₀ := transportOrderMulAut e F
  let i₀ := transportOrderUnitInclusion e f i
  let C := orderOrdinaryClassCongr f
  let T := orderTwistedClassCongr e F d
  refine ⟨T.trans (N.trans C.symm), ?_, ?_⟩
  · intro x y
    change C.symm (N (T (Quotient.mk _ x))) = ConjClasses.mk y ↔ IsConj (twistedNorm F₀ d x) (i₀ y)
    rw [← C.apply_eq_iff_eq, C.apply_symm_apply]
    change N (Quotient.mk _ (twistedFixedMap F₀ F e.toMonoidHom (orderMulAut_intertwine e F) d x)) =
      ConjClasses.mk (f y) ↔ IsConj (twistedNorm F₀ d x) (i₀ y)
    rw [hN]
    change IsConj (twistedNorm F d (e (x : G))) (i (f y)) ↔ _
    have hno : e (twistedNorm F₀ d (x : G)) = twistedNorm F d (e x) :=
      twistedNorm_map_intertwining e.toMonoidHom F₀ F (orderMulAut_intertwine e F) d x
    have hin : e (i₀ y) = i (f y) := orderUnitInclusion_intertwine e f i y
    rw [← hno, ← hin]
    constructor
    · intro h
      have hh := e.symm.toMonoidHom.map_isConj h
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hh
    · exact e.toMonoidHom.map_isConj

  · intro x
    let X := twistedFixedMap F₀ F e.toMonoidHom (orderMulAut_intertwine e F) d x
    obtain ⟨Y, hY, ⟨hstab⟩⟩ := hStab X
    refine ⟨f.symm Y, ?_, ?_⟩
    · apply C.injective
      change C (C.symm (N (Quotient.mk _ X))) = ConjClasses.mk (f (f.symm Y))
      rw [C.apply_symm_apply, f.apply_symm_apply, hY]
    · have hOrd : Subgroup.centralizer ({f.symm Y} : Set H) ≃*
          Subgroup.centralizer ({Y} : Set H') := by
        have heq : Subgroup.centralizer ({f (f.symm Y)} : Set H') =
            Subgroup.centralizer ({Y} : Set H') := by rw [f.apply_symm_apply]
        exact (ordinaryCentralizerCongr f (f.symm Y)).trans (MulEquiv.subgroupCongr heq)
      exact ⟨(transportedTwistedCentralizer e F d x).trans (hstab.trans hOrd.symm)⟩


end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end OrderGroupTransport

section FinitePlaceNativeOrder

/-! Genuine finite-place integral order quotients in the norm correspondence. -/


open scoped TensorProduct
open Algebra IsLocalRing Module MulAction NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R M S : Type*} [CommRing R] [Ring M] [Algebra R M] [CommRing S] [Algebra R S]

/-- The integral unit inclusion is induced by the native tensor inclusion. -/
def extendIntegralOrderUnits : Mˣ →* (S ⊗[R] M)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := M)).toRingHom.toMonoidHom

variable (I : Ideal M) [I.IsTwoSided]

theorem relativeOrderReduction_extendIntegralOrderUnits (u : Mˣ) :
    relativeOrderUnitReduction (R := R) (S := S) I (extendIntegralOrderUnits u) =
      Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := M ⧸ I)
        (B := S)).toMonoidHom (baseOrderUnitReduction (R := R) I u) :=
  Units.ext rfl

/-- The finite-place correspondence in the native unit quotients.
The identifications are the reduction maps themselves, and the
transported automorphism and inclusion have the actual integral actions. -/
def NativeOrderNormStatement (σ : S ≃ₐ[R] S) (d : ℕ) : Prop :=
    let H₀ := Mˣ ⧸ (baseOrderUnitReduction (R := R) I).ker
    let G₀ := (S ⊗[R] M)ˣ ⧸ (relativeOrderUnitReduction (R := R) (S := S) I).ker
    let Fb := orderUnitFrob (A := M ⧸ I) σ
    let ib := Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R)
      (A := M ⧸ I) (B := S)).toMonoidHom
    (∀ u : Mˣ, u ∈ (baseOrderUnitReduction (R := R) I).ker ↔ u.val - 1 ∈ I) ∧
    (∀ u : (S ⊗[R] M)ˣ, u ∈ (relativeOrderUnitReduction (R := R) (S := S) I).ker ↔
      Algebra.TensorProduct.comm R S M u.val - 1 ∈ LinearMap.range
        (TensorProduct.map (I.restrictScalars R).subtype (LinearMap.id : S →ₗ[R] S))) ∧
    ∃ (f : H₀ ≃* (M ⧸ I)ˣ) (e : G₀ ≃* ((M ⧸ I) ⊗[R] S)ˣ),
      (∀ u, f (QuotientGroup.mk u) = baseOrderUnitReduction (R := R) I u) ∧
      (∀ u, e (QuotientGroup.mk u) = relativeOrderUnitReduction (R := R) (S := S) I u) ∧
      let F₀ := transportOrderMulAut e Fb
      let i₀ := transportOrderUnitInclusion e f ib
      F₀ ^ d = 1 ∧
      (∀ u, F₀ (QuotientGroup.mk u) = QuotientGroup.mk (relativeOrderUnitFrob σ u)) ∧
      (∀ u, i₀ (QuotientGroup.mk u) = QuotientGroup.mk (extendIntegralOrderUnits u)) ∧
      ∃ N₀ : Quotient (twistedSetoid F₀ d) ≃ ConjClasses H₀,
        (∀ (x : fixedGroup (F₀ ^ d)) (y : H₀),
          N₀ (Quotient.mk _ x) = ConjClasses.mk y ↔ IsConj (twistedNorm F₀ d x) (i₀ y)) ∧
        ∀ x : fixedGroup (F₀ ^ d), ∃ y : H₀,
          N₀ (Quotient.mk _ x) = ConjClasses.mk y ∧
            Nonempty (twistedCentralizer F₀ d x ≃* Subgroup.centralizer ({y} : Set H₀))

private theorem nativeOrderNorm_of_finite [IsLocalRing R] [IsLocalRing S]
    [Module.Free R M] [Module.Finite R M] [Finite (M ⧸ I)]
    {ι : Type*} [Fintype ι] (b : Basis ι R S) (σ : S ≃ₐ[R] S) (d : ℕ)
    (hPeriod : orderUnitFrob (A := M ⧸ I) σ ^ d = 1)
    (h : OrderNormClassStatement (orderUnitFrob (A := M ⧸ I) σ) d
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := M ⧸ I) (B := S))) :
    NativeOrderNormStatement I σ d := by
  let f := baseOrderUnitQuotientEquiv (R := R) I
  let e := relativeOrderUnitQuotientEquiv I b
  let F := orderUnitFrob (A := M ⧸ I) σ
  let i := Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R)
    (A := M ⧸ I) (B := S)).toMonoidHom
  obtain ⟨N, hN, hMatch⟩ := h
  have hStab : ∀ x : fixedGroup (F ^ d), ∃ y : (M ⧸ I)ˣ,
      N (Quotient.mk _ x) = ConjClasses.mk y ∧
        Nonempty (twistedCentralizer F d x ≃*
          Subgroup.centralizer ({y} : Set (M ⧸ I)ˣ)) := by
    intro x
    obtain ⟨y, hy, hs, _⟩ := hMatch x
    exact ⟨y, hy, hs⟩
  have hTransport : transportOrderMulAut e F ^ d = 1 := by
    apply MulEquiv.ext
    intro u
    apply e.injective
    change e.toMonoidHom ((transportOrderMulAut e F ^ d) u) = e u
    rw [mulAut_pow_map_intertwining (transportOrderMulAut e F) F e.toMonoidHom
      (orderMulAut_intertwine e F), show F ^ d = 1 from hPeriod]
    rfl
  refine ⟨baseOrderUnit_mem_ker_iff (R := R) I, relativeOrderUnit_mem_ker_iff (R := R) (S := S) I, ?_⟩
  refine ⟨f, e, fun _ => rfl, fun _ => rfl, hTransport, ?_, ?_, orderNorm_transport e f F d i N hN hStab⟩
  · intro u
    apply e.injective
    rw [orderMulAut_intertwine]
    exact (relativeOrderUnitReduction_frob I σ u).symm
  · intro u
    apply e.injective
    rw [orderUnitInclusion_intertwine]
    exact (relativeOrderReduction_extendIntegralOrderUnits I u).symm

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

set_option maxHeartbeats 600000 in
/-- Genuine base and relative integral congruence quotients at
any arithmetic unramified finite place, for every finite free order. -/
theorem finitePlaceNativeOrderNorm {A : Type*} [Ring A] [Algebra (integers v.place.Completion) A]
    [Module.Free (integers v.place.Completion) A] [Module.Finite (integers v.place.Completion) A]
    (J : Ideal A) [J.IsTwoSided] [Finite (A ⧸ J)]
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    NativeOrderNormStatement J σ (w.relF (algebraMap K L)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let D := stabilizer Gal(L/K) (Place.fin w)
  let : Fintype D := Fintype.ofFinite _
  let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  obtain ⟨b,_⟩ := exists_actual_integral_normal_basis (K := K) (L := L) (v := v) (w := w) hw he
  exact nativeOrderNorm_of_finite (R := R) (S := S) J b σ _
    (finitePlaceOrderUnitFrob_period (A := A ⧸ J) hw he hg) (finitePlaceOrderNormClasses hw he hg)

set_option maxHeartbeats 600000 in
/-- The correspondence applies directly to matrix subalgebras
over the completed local integer ring, in particular full matrix
orders stabilizing a lattice chain (parahoric models). -/
theorem finitePlaceMatrixOrderNorm (n : ℕ)
    (A : Subalgebra (integers v.place.Completion)
      (Matrix (Fin n) (Fin n) (integers v.place.Completion)))
    (J : Ideal A) [J.IsTwoSided] [Finite (A ⧸ J)]
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    NativeOrderNormStatement J σ (w.relF (algebraMap K L)) := by
  let R := integers v.place.Completion
  let : Module.Finite R A := Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  let : IsTorsionFree R A := inferInstanceAs (IsTorsionFree R A.toSubmodule)
  let : Module.Free R A := inferInstance
  exact finitePlaceNativeOrderNorm J hw he hg

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end FinitePlaceNativeOrder

section OrderFiltrationReduction

/-! Natural reduction of Shintani norms between two finite two-sided quotients. -/


open scoped TensorProduct
open Algebra IsLocalRing NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R M S : Type*} [CommRing R] [Ring M] [Algebra R M] [CommRing S] [Algebra R S]
variable {I J : Ideal M} [I.IsTwoSided] [J.IsTwoSided]

/-- The canonical reduction between quotients by comparable
two-sided (not necessarily principal) ideals. -/
def orderQuotientFactor (h : I ≤ J) : (M ⧸ I) →ₐ[R] M ⧸ J where
  __ := Ideal.Quotient.factor h
  commutes' _ := rfl

/-- The same canonical reduction on the actual scalar extension. -/
def orderTensorFactor (h : I ≤ J) : (M ⧸ I) ⊗[R] S →ₐ[R] (M ⧸ J) ⊗[R] S :=
  Algebra.TensorProduct.map (orderQuotientFactor (R := R) h) (AlgHom.id R S)

theorem orderTensorFactor_surjective (h : I ≤ J) :
    Function.Surjective (orderTensorFactor (R := R) (S := S) h) := by
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul a s =>
    obtain ⟨x,rfl⟩ := Ideal.Quotient.factor_surjective h a
    exact ⟨x ⊗ₜ s,rfl⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩

def baseOrderUnitFactor (h : I ≤ J) : (M ⧸ I)ˣ →* (M ⧸ J)ˣ :=
  Units.map (orderQuotientFactor (R := R) h).toRingHom.toMonoidHom

def relativeOrderUnitFactor (h : I ≤ J) : ((M ⧸ I) ⊗[R] S)ˣ →* ((M ⧸ J) ⊗[R] S)ˣ :=
  Units.map (orderTensorFactor (R := R) (S := S) h).toRingHom.toMonoidHom

theorem relativeOrderUnitFactor_frob (h : I ≤ J) (σ : S ≃ₐ[R] S) (u : ((M ⧸ I) ⊗[R] S)ˣ) :
    relativeOrderUnitFactor h (orderUnitFrob σ u) =
      orderUnitFrob σ (relativeOrderUnitFactor h u) := by
  apply Units.ext
  change orderTensorFactor h (tensorRightAut σ u.val) = tensorRightAut σ (orderTensorFactor h u.val)
  generalize u.val = z
  induction z using TensorProduct.inductionOn with
  | tmul a s => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem relativeOrderUnitFactor_include (h : I ≤ J) (u : (M ⧸ I)ˣ) :
    relativeOrderUnitFactor h
      (Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R)
        (A := M ⧸ I) (B := S)).toMonoidHom u) =
      Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R)
        (A := M ⧸ J) (B := S)).toMonoidHom (baseOrderUnitFactor (R := R) h u) :=
  Units.ext rfl

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

def finitePlaceOrderNorm {A : Type*} [Ring A] [Finite A]
    [Algebra (integers v.place.Completion) A]
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    Quotient (twistedSetoid (orderUnitFrob (A := A) σ) (w.relF (algebraMap K L))) ≃ ConjClasses Aˣ :=
  (finitePlaceOrderNormClasses (A := A) hw he hg).choose

set_option maxHeartbeats 600000 in
/-- Intrinsic norms commute with every reduction of two-sided
ideals at the actual unramified finite place. No normal basis choices
enter the square on conjugacy classes. -/
theorem finitePlaceOrderNorm_natural {A : Type*} [Ring A] [Algebra (integers v.place.Completion) A]
    {I J : Ideal A} [I.IsTwoSided] [J.IsTwoSided] [Finite (A ⧸ I)] [Finite (A ⧸ J)]
    (h : I ≤ J) (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := A ⧸ I) σ
    let F' := orderUnitFrob (A := A ⧸ J) σ
    let d := w.relF (algebraMap K L)
    ∀ x : Quotient (twistedSetoid F d),
      finitePlaceOrderNorm (A := A ⧸ J) hw he hg (twistedClassMap F F'
        (relativeOrderUnitFactor h) (relativeOrderUnitFactor_frob h σ) d x) =
        ConjClasses.map (baseOrderUnitFactor (R := integers v.place.Completion) h)
          (finitePlaceOrderNorm (A := A ⧸ I) hw he hg x) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let d := w.relF (algebraMap K L)
  let F := orderUnitFrob (A := A ⧸ I) σ
  let F' := orderUnitFrob (A := A ⧸ J) σ
  dsimp only
  intro x
  exact normClassMap_natural F F' (relativeOrderUnitFactor h) (baseOrderUnitFactor h)
    (relativeOrderUnitFactor_frob h σ) d _ _ (relativeOrderUnitFactor_include h)
    (finitePlaceOrderNorm (A := A ⧸ I) hw he hg) (finitePlaceOrderNorm (A := A ⧸ J) hw he hg)
    (finitePlaceOrderNormClasses (A := A ⧸ I) hw he hg).choose_spec.1
    (finitePlaceOrderNormClasses (A := A ⧸ J) hw he hg).choose_spec.1 x

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end OrderFiltrationReduction
