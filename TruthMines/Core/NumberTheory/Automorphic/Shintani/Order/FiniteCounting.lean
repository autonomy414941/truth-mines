/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Expect
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteQuotient

/-!
# FiniteCounting

Stabilizers, normalized class weights, and conditional class averages in quotient fibres.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section FiniteOrderNormCounting

/-! Exact normalized counting for finite order norms. -/


open scoped BigOperators TensorProduct
open Algebra IsLocalRing Module MulAction NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

/-- The finite-type form of Mathlib's uniform expectation. -/
def countingMean {U E : Type*} [Finite U] [AddCommMonoid E] [Module ℚ≥0 E] (f : U → E) : E :=
  letI := Fintype.ofFinite U
  𝔼 x, f x

/-- Express the finite-type expectation by a sum in a characteristic-zero field. -/
theorem countingMean_eq_sum_div {U E : Type*} [Finite U] [Field E] [CharZero E] (f : U → E) :
    countingMean f = letI := Fintype.ofFinite U; (∑ x : U, f x) / Nat.card U := by
  let : Fintype U := Fintype.ofFinite U
  change (𝔼 x, f x) = _
  rw [Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]

private theorem countingMean_partitions {U C E : Type*} [Finite U] [Fintype C] [Field E] [CharZero E]
    (q : U → C) (f : C → E) :
    countingMean (f ∘ q) = ∑ c : C, f c * ((Nat.card {x // q x = c} : E) / Nat.card U) := by
  classical
  let := Fintype.ofFinite U
  let (c : C) : Fintype {x // q x = c} := Fintype.ofFinite _
  let e := Equiv.sigmaFiberEquiv q
  have hf : (∑ x : U, f (q x)) = ∑ c : C, f c * (Nat.card {x // q x = c} : E) := by
    calc
      (∑ x : U, f (q x)) = ∑ z : (Σ c : C, {x // q x = c}), f z.1 := by
        apply (Fintype.sum_equiv e _ _ ?_).symm
        intro z
        exact congrArg f z.2.property.symm
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro c _
        simp [Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]
  rw [countingMean_eq_sum_div]
  change (∑ x : U, f (q x)) / Nat.card U = _
  rw [hf, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_div_assoc]

/-- Evaluating an indicator gives the normalized cardinality of its fibre. -/
theorem countingMean_indicator {U C E : Type*} [Finite U] [Fintype C] [DecidableEq C] [Field E] [CharZero E]
    (q : U → C) (c : C) :
    countingMean (fun x => if q x = c then (1 : E) else 0) =
      (Nat.card {x // q x = c} : E) / Nat.card U := by
  change countingMean ((fun z => if z = c then (1 : E) else 0) ∘ q) = _
  rw [countingMean_partitions]
  simp [ite_mul]

/-- Equal normalized class masses identify all class-function
averages, even when the underlying finite sets have different sizes. -/
theorem countingMean_of_matching_fibres {U V C D E : Type*} [Finite U] [Finite V] [Finite C] [Finite D]
    [Field E] [CharZero E] (q : U → C) (r : V → D) (e : C ≃ D)
    (hm : ∀ c, (Nat.card {x // q x = c} : E) / Nat.card U =
      (Nat.card {y // r y = e c} : E) / Nat.card V)
    (f : D → E) :
    countingMean (f ∘ e ∘ q) = countingMean (f ∘ r) := by
  classical
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  rw [show f ∘ e ∘ q = (f ∘ e) ∘ q from rfl,
    countingMean_partitions q (f ∘ e), countingMean_partitions r f]
  apply Fintype.sum_equiv e
  intro c
  exact congrArg (f (e c) * ·) (hm c)

variable {A B : Type*} [Ring A] [Ring B]

/-- For period d every finite unit is in the genuine Frobenius fixed group. -/
def orderPeriodPoint (F : MulAut Bˣ) (d : ℕ) (hF : F ^ d = 1) (x : Bˣ) : fixedGroup (F ^ d) :=
  ⟨x, by change (F ^ d) x = x; rw [hF]; rfl⟩

private theorem orderClassMean [Finite A] [Finite B]
    (F : MulAut Bˣ) (d : ℕ) (hF : F ^ d = 1)
    (e : Quotient (twistedSetoid F d) ≃ ConjClasses Aˣ)
    (hm : ∀ X : fixedGroup (F ^ d), ∃ Y : Aˣ,
      e (Quotient.mk _ X) = ConjClasses.mk Y ∧
      (Nat.card {Z // (twistedSetoid F d).r X Z} : ℚ) / Nat.card Bˣ =
        (Nat.card (ConjClasses.mk Y).carrier : ℚ) / Nat.card Aˣ)
    (f : ConjClasses Aˣ → ℚ) :
    countingMean (fun x : Bˣ => f (e (Quotient.mk _ (orderPeriodPoint F d hF x)))) =
      countingMean (fun y : Aˣ => f (ConjClasses.mk y)) := by
  classical
  let p := orderPeriodPoint F d hF
  let q := fun x : Bˣ => Quotient.mk (twistedSetoid F d) (p x)
  let r := @ConjClasses.mk Aˣ _
  let : Finite (Quotient (twistedSetoid F d)) := Finite.of_surjective _ Quotient.mk_surjective
  let : Finite (ConjClasses Aˣ) := Finite.of_surjective _ ConjClasses.mk_surjective
  change countingMean (f ∘ e ∘ q) = countingMean (f ∘ r)
  apply countingMean_of_matching_fibres q r e ?_ f
  intro C
  refine Quotient.inductionOn C ?_
  intro X
  obtain ⟨Y,hY,hw⟩ := hm X
  rw [hY]
  have a : Nat.card {x // q x = Quotient.mk _ X} = Nat.card {Z // (twistedSetoid F d).r X Z} := by
    apply Nat.card_congr
    refine ⟨fun x => ⟨p x.val, (twistedSetoid F d).iseqv.symm (Quotient.exact x.property)⟩,
      fun z => ⟨z.val.val, (Quotient.sound z.property).symm⟩, ?_, ?_⟩
    · intro x; rfl
    · intro x; rfl
  have b : Nat.card {y // r y = ConjClasses.mk Y} = Nat.card (ConjClasses.mk Y).carrier :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun y => ConjClasses.mem_carrier_iff_mk_eq.symm))
  rw [a,b]
  exact hw

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

theorem finitePlaceOrderTensorFinite {A : Type*} [Ring A] [Finite A]
    [Algebra (integers v.place.Completion) A]
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v) (he : w.relE (algebraMap K L) = 1) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    Finite (A ⊗[integers v.place.Completion] (integers w.place.Completion)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let D := stabilizer Gal(L/K) (Place.fin w)
  let : Fintype D := Fintype.ofFinite _
  obtain ⟨b,_⟩ := exists_actual_integral_normal_basis (K := K) (L := L) (v := v) (w := w) hw he
  exact Finite.of_equiv (D → A) (tensorRightCoords b).symm.toEquiv

set_option maxHeartbeats 600000 in
/-- The arithmetic norm sends uniform counting on the relative unit group to
the class distribution induced by uniform counting on the base unit group.
Each base conjugacy class is therefore weighted by its relative cardinality. -/
theorem finitePlaceOrderNorm_countingMean {A : Type*} [Ring A] [Finite A]
    [Algebra (integers v.place.Completion) A]
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal)
    (f : ConjClasses Aˣ → ℚ) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let B := A ⊗[integers v.place.Completion] (integers w.place.Completion)
    letI : Finite B := finitePlaceOrderTensorFinite (A := A) hw he
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := A) σ
    let d := w.relF (algebraMap K L)
    let hF := finitePlaceOrderUnitFrob_period (A := A) hw he hg
    countingMean (fun x : Bˣ => f (finitePlaceOrderNorm (A := A) hw he hg
      (Quotient.mk _ (orderPeriodPoint F d hF x)))) =
      countingMean (fun y : Aˣ => f (ConjClasses.mk y)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let B := A ⊗[integers v.place.Completion] (integers w.place.Completion)
  let : Finite B := finitePlaceOrderTensorFinite (A := A) hw he
  let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let F := orderUnitFrob (A := A) σ
  let d := w.relF (algebraMap K L)
  let hF := finitePlaceOrderUnitFrob_period (A := A) hw he hg
  exact orderClassMean F d hF (finitePlaceOrderNorm (A := A) hw he hg)
    (fun X => by
      obtain ⟨Y,hy,_,hm⟩ := (finitePlaceOrderNormClasses (A := A) hw he hg).choose_spec.2 X
      exact ⟨Y,hy,hm⟩) f

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end FiniteOrderNormCounting

section FiniteConditionalCounting

/-! Finite conditional averages and transport between uniformly related fibres. -/


open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

private theorem countingMean_equiv {U V : Type*} [Finite U] [Finite V] (e : U ≃ V)
    (f : U → ℚ) (g : V → ℚ) (he : ∀ x, f x = g (e x)) :
    countingMean f = countingMean g := by
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  change (𝔼 x, f x) = 𝔼 y, g y
  exact Finset.expect_equiv e (by simp) (fun x _ => he x)

private theorem countingMean_product_const {C U : Type*} [Finite C] [Nonempty C] [Finite U] (f : U → ℚ) :
    countingMean (fun z : C × U => f z.2) = countingMean f := by
  classical
  let := Fintype.ofFinite C
  let := Fintype.ofFinite U
  have hp : (∑ z : C × U, f z.2) = (Nat.card C : ℚ) * ∑ x : U, f x := by
    rw [Fintype.sum_prod_type]
    simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
  have h : (Nat.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hu : @Finset.univ (C × U) (Fintype.ofFinite (C × U)) = Finset.univ := by
    ext x
    exact iff_of_true (@Finset.mem_univ _ (Fintype.ofFinite _) x) (Finset.mem_univ x)
  simp only [countingMean_eq_sum_div]
  change (∑ z ∈ @Finset.univ (C × U) (Fintype.ofFinite (C × U)), f z.2) /
    Nat.card (C × U) = (∑ x : U, f x) / Nat.card U
  rw [hu, hp, Nat.card_prod, Nat.cast_mul, mul_div_mul_left _ _ h]

/-- If all fibres over a class are related by maps preserving the
observable, conditioning on the class agrees with conditioning on
one specified point of that class. -/
theorem countingMean_pullbackClass_eq_fiber {X Y Z : Type*} [Finite X] [Finite Y]
    (p : X → Y) (q : Y → Z) (y : Y) (f : X → ℚ)
    (h : ∀ z : {z // q z = q y}, ∃ e : {x // p x = y} ≃ {x // p x = z.val},
      ∀ x, f (e x).val = f x.val) :
    countingMean (fun x : {x // q (p x) = q y} => f x.val) =
      countingMean (fun x : {x // p x = y} => f x.val) := by
  let C := {z // q z = q y}
  let V := {x // p x = y}
  let U := {x // q (p x) = q y}
  let W := fun z : C => {x // p x = z.val}
  let : Nonempty C := ⟨⟨y,rfl⟩⟩
  let b : U ≃ (Σ z : C, W z) :=
    { toFun := fun x => ⟨⟨p x.val,x.property⟩,⟨x.val,rfl⟩⟩
      invFun := fun s => ⟨s.2.val,(congrArg q s.2.property).trans s.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨z,hz⟩,⟨x,hx⟩⟩
        cases hx
        rfl }
  let e (z : C) := (h z).choose
  let b' := (Equiv.sigmaCongrRight (fun z => (e z).symm)).trans (Equiv.sigmaEquivProd C V)
  change countingMean (fun x : U => f x.val) = countingMean (fun x : V => f x.val)
  refine Eq.trans (b := countingMean (fun z : C × V => f z.2.val)) ?_
    (countingMean_product_const (C := C) (fun x : V => f x.val))
  apply countingMean_equiv (b.trans b')
  intro x
  change f x.val = f ((e (b x).1).symm (b x).2).val
  have hh := (h (b x).1).choose_spec ((e (b x).1).symm (b x).2)
  change f (e (b x).1 ((e (b x).1).symm (b x).2)).val = _ at hh
  rw [Equiv.apply_symm_apply] at hh
  exact hh

private theorem mask_sum {U : Type*} [Fintype U] (s : U → Prop) [DecidablePred s] (f : U → ℚ) :
    letI := Fintype.ofFinite {x // s x}
    (∑ x : U, if s x then f x else 0) = ∑ x : {x // s x}, f x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) f

/-- The average conditioned on an event equals the normalized
masked numerator divided by the normalized probability of the event. -/
theorem countingMean_conditioned_eq {U : Type*} [Finite U] [Nonempty U]
    (s : U → Prop) [DecidablePred s] (f : U → ℚ) :
    countingMean (fun x : {x // s x} => f x.val) =
      countingMean (fun x => if s x then f x else 0) /
        countingMean (fun x => if s x then 1 else 0) := by
  let := Fintype.ofFinite U
  let := Fintype.ofFinite {x // s x}
  let A := ∑ x : {x // s x}, f x.val
  let B := Nat.card {x // s x}
  let C := Nat.card U
  have hm : (∑ x : U, if s x then (1 : ℚ) else 0) = (B : ℚ) := by
    rw [mask_sum s (fun _ => (1 : ℚ))]
    simp [B, Nat.card_eq_fintype_card]
  have hc : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [countingMean_eq_sum_div]
  change A / B = ((∑ x : U, if s x then f x else 0) / C) /
    ((∑ x : U, if s x then (1 : ℚ) else 0) / C)
  rw [mask_sum s f, hm, div_div_div_cancel_right₀ hc]

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end FiniteConditionalCounting

section TwistFibreActions

/-! Ordinary and twisted class functions have constant conditional means on representative fibres. -/


open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

/-- Ordinary conjugation permutes the fibres of a surjective homomorphism
over elements conjugate in the target. -/
theorem countingMean_conjClass_eq_fiber (r : G →* H) (hr : Function.Surjective r) (y : H)
    (f : ConjClasses G → ℚ) :
    countingMean (fun x : {x // ConjClasses.mk (r x) = ConjClasses.mk y} => f (ConjClasses.mk x.val)) =
      countingMean (fun x : {x // r x = y} => f (ConjClasses.mk x.val)) := by
  refine countingMean_pullbackClass_eq_fiber (fun x : G => r x) (@ConjClasses.mk H _) y
    (fun x => f (ConjClasses.mk x)) ?_
  intro z
  obtain ⟨a₀,ha₀⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp z.property.symm)
  obtain ⟨a,ha⟩ := hr a₀
  let e : {x // r x = y} ≃ {x // r x = z.val} :=
    { toFun := fun x => ⟨a * x.val * a⁻¹,by
        simpa only [map_mul, map_inv, x.property, ha] using ha₀⟩
      invFun := fun x => ⟨a⁻¹ * x.val * a,by
        rw [map_mul, map_mul, map_inv, x.property, ha, ← ha₀]
        group⟩
      left_inv := fun x => Subtype.ext (by
        change a⁻¹ * (a * x.val * a⁻¹) * a = x.val
        group)
      right_inv := fun x => Subtype.ext (by
        change a * (a⁻¹ * x.val * a) * a⁻¹ = x.val
        group) }
  refine ⟨e, fun x => congrArg f ?_⟩
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨a,rfl⟩)).symm

variable {A B : Type*} [Ring A] [Ring B]

/-- The twisted class of an actual unit for an arithmetic automorphism
whose order divides the extension degree. -/
def orderTwistClass {d : ℕ} (F : MulAut Aˣ) (hF : F ^ d = 1) (x : Aˣ) :
    Quotient (twistedSetoid F d) :=
  Quotient.mk _ (orderPeriodPoint F d hF x)

/-- Twisted conjugation permutes fibres over a twisted target class;
the observable may be any function of the source twisted class. -/
theorem countingMean_twistClass_eq_fiber [Finite A] [Finite B]
    (r : Aˣ →* Bˣ) (hr : Function.Surjective r)
    (F : MulAut Aˣ) (F' : MulAut Bˣ) (hFr : ∀ x, r (F x) = F' (r x))
    (d : ℕ) (hF : F ^ d = 1) (hF' : F' ^ d = 1) (y : Bˣ)
    (f : Quotient (twistedSetoid F d) → ℚ) :
    countingMean (fun x : {x // orderTwistClass F' hF' (r x) = orderTwistClass F' hF' y} =>
      f (orderTwistClass F hF x.val)) =
      countingMean (fun x : {x // r x = y} => f (orderTwistClass F hF x.val)) := by
  refine countingMean_pullbackClass_eq_fiber (fun x : Aˣ => r x) (orderTwistClass F' hF') y
    (fun x => f (orderTwistClass F hF x)) ?_
  intro z
  have hz : (twistedSetoid F' d).r (orderPeriodPoint F' d hF' y)
      (orderPeriodPoint F' d hF' z.val) := Quotient.exact z.property.symm
  obtain ⟨a₀,ha₀⟩ := hz
  obtain ⟨a,ha⟩ := hr a₀.val
  have ha' : a₀.val⁻¹ * y * F' a₀.val = z.val := ha₀
  let e : {x // r x = y} ≃ {x // r x = z.val} :=
    { toFun := fun x => ⟨a⁻¹ * x.val * F a,by
        simpa only [map_mul, map_inv, x.property, hFr, ha] using ha'⟩
      invFun := fun x => ⟨a * x.val * (F a)⁻¹,by
        rw [map_mul, map_mul, map_inv, x.property, hFr, ha, ← ha']
        group⟩
      left_inv := fun x => Subtype.ext (by
        change a * (a⁻¹ * x.val * F a) * (F a)⁻¹ = x.val
        group)
      right_inv := fun x => Subtype.ext (by
        change a⁻¹ * (a * x.val * (F a)⁻¹) * F a = x.val
        group) }
  refine ⟨e, fun x => congrArg f ?_⟩
  exact (Quotient.sound (s := twistedSetoid F d) ⟨orderPeriodPoint F d hF a,rfl⟩).symm

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end TwistFibreActions

section OrderNormFiniteCosetMean

/-! Transfer of exact finite coset means for compatible arithmetic norm correspondences. -/


open scoped TensorProduct
open IsLocalRing NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {A B C D : Type*} [Ring A] [Ring B] [Group C] [Group D]
  [Finite A] [Finite B] [Finite C] [Finite D]

/-- A compatible class correspondence preserving normalized counting
preserves the averages on the individual reduction fibres, including
between rings whose reduction kernels have different sizes. -/
theorem orderNorm_fibreMean_abstract
    (r : Aˣ →* Bˣ) (hr : Function.Surjective r) (s : C →* D) (hs : Function.Surjective s)
    (F : MulAut Aˣ) (F' : MulAut Bˣ) (hFr : ∀ x, r (F x) = F' (r x))
    (d : ℕ) (hF : F ^ d = 1) (hF' : F' ^ d = 1)
    (N : Quotient (twistedSetoid F d) → ConjClasses C)
    (N' : Quotient (twistedSetoid F' d) → ConjClasses D) (hN' : Function.Injective N')
    (hNat : ∀ x, N' (orderTwistClass F' hF' (r x)) =
      ConjClasses.map s (N (orderTwistClass F hF x)))
    (hAvg : ∀ f : ConjClasses C → ℚ, countingMean (fun x => f (N (orderTwistClass F hF x))) =
      countingMean (fun y : C => f (ConjClasses.mk y)))
    (δ : Bˣ) (γ : D) (hγ : N' (orderTwistClass F' hF' δ) = ConjClasses.mk γ)
    (f : ConjClasses C → ℚ) :
    countingMean (fun x : {x // r x = δ} => f (N (orderTwistClass F hF x.val))) =
      countingMean (fun y : {y // s y = γ} => f (ConjClasses.mk y.val)) := by
  classical
  let P := fun x : Aˣ => orderTwistClass F' hF' (r x) = orderTwistClass F' hF' δ
  let Q := fun y : C => ConjClasses.mk (s y) = ConjClasses.mk γ
  let q := fun c : ConjClasses C => ConjClasses.map s c = ConjClasses.mk γ
  have hP (x : Aˣ) : P x ↔ q (N (orderTwistClass F hF x)) := by
    change orderTwistClass F' hF' (r x) = orderTwistClass F' hF' δ ↔
      ConjClasses.map s (N (orderTwistClass F hF x)) = ConjClasses.mk γ
    rw [← hNat, ← hγ]
    exact hN'.eq_iff.symm
  have hMask (f₀ : ConjClasses C → ℚ) :
      countingMean (fun x => if P x then f₀ (N (orderTwistClass F hF x)) else 0) =
        countingMean (fun y => if Q y then f₀ (ConjClasses.mk y) else 0) := by
    let u := fun c => if q c then f₀ c else 0
    have hu : (fun x => if P x then f₀ (N (orderTwistClass F hF x)) else 0) =
        (fun x => u (N (orderTwistClass F hF x))) := by
      funext x
      exact if_congr (hP x) rfl rfl
    rw [hu]
    exact hAvg u
  calc
    _ = countingMean (fun x : {x // P x} => f (N (orderTwistClass F hF x.val))) :=
      (countingMean_twistClass_eq_fiber r hr F F' hFr d hF hF' δ (f ∘ N)).symm
    _ = countingMean (fun y : {y // Q y} => f (ConjClasses.mk y.val)) := by
      have h1 := countingMean_conditioned_eq P (fun x => f (N (orderTwistClass F hF x)))
      have h2 := countingMean_conditioned_eq Q (fun y => f (ConjClasses.mk y))
      exact h1.trans ((congrArg₂ (· / ·) (hMask f) (hMask (fun _ => 1))).trans h2.symm)
    _ = _ := countingMean_conjClass_eq_fiber s hs γ f

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

set_option maxHeartbeats 600000 in
/-- The finite quotient version of the Shintani averaging identity
for any comparable pair of finite-index two-sided order ideals. It
compares the exact fibres of arithmetic reduction, not merely total masses. -/
theorem finitePlaceOrderNorm_fibreMean {M : Type*} [Ring M] [Algebra (integers v.place.Completion) M]
    {I J : Ideal M} [I.IsTwoSided] [J.IsTwoSided] [Finite (M ⧸ I)] [Finite (M ⧸ J)]
    (h : I ≤ J) (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let S := integers w.place.Completion
    let A := (M ⧸ I) ⊗[R] S
    let B := (M ⧸ J) ⊗[R] S
    letI : Finite A := finitePlaceOrderTensorFinite (A := M ⧸ I) hw he
    letI : Finite B := finitePlaceOrderTensorFinite (A := M ⧸ J) hw he
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := M ⧸ I) σ
    let F' := orderUnitFrob (A := M ⧸ J) σ
    let hF := finitePlaceOrderUnitFrob_period (A := M ⧸ I) hw he hg
    let hF' := finitePlaceOrderUnitFrob_period (A := M ⧸ J) hw he hg
    let r := relativeOrderUnitFactor (R := R) (S := S) h
    let s := baseOrderUnitFactor (R := R) h
    let N := finitePlaceOrderNorm (A := M ⧸ I) hw he hg
    let N' := finitePlaceOrderNorm (A := M ⧸ J) hw he hg
    ∀ (δ : Bˣ) (γ : (M ⧸ J)ˣ), N' (orderTwistClass F' hF' δ) = ConjClasses.mk γ →
      ∀ f : ConjClasses (M ⧸ I)ˣ → ℚ,
        countingMean (fun x : {x : Aˣ // r x = δ} => f (N (orderTwistClass F hF x.val))) =
          countingMean (fun y : {y : (M ⧸ I)ˣ // s y = γ} => f (ConjClasses.mk y.val)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let A := (M ⧸ I) ⊗[R] S
  let B := (M ⧸ J) ⊗[R] S
  let : Finite A := finitePlaceOrderTensorFinite (A := M ⧸ I) hw he
  let : Finite B := finitePlaceOrderTensorFinite (A := M ⧸ J) hw he
  let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let F := orderUnitFrob (A := M ⧸ I) σ
  let F' := orderUnitFrob (A := M ⧸ J) σ
  let hF := finitePlaceOrderUnitFrob_period (A := M ⧸ I) hw he hg
  let hF' := finitePlaceOrderUnitFrob_period (A := M ⧸ J) hw he hg
  let r := relativeOrderUnitFactor (R := R) (S := S) h
  let s := baseOrderUnitFactor (R := R) h
  let N := finitePlaceOrderNorm (A := M ⧸ I) hw he hg
  let N' := finitePlaceOrderNorm (A := M ⧸ J) hw he hg
  have hr : Function.Surjective r :=
    finite_ring_units_map_surjective _ (orderTensorFactor_surjective h)
  have hs : Function.Surjective s :=
    finite_ring_units_map_surjective _ (Ideal.Quotient.factor_surjective h)
  dsimp only
  intro δ γ hγ f
  refine orderNorm_fibreMean_abstract r hr s hs F F' (relativeOrderUnitFactor_frob h σ)
    _ hF hF' N N' N'.injective ?_ (finitePlaceOrderNorm_countingMean hw he hg) δ γ hγ f
  intro x
  exact finitePlaceOrderNorm_natural h hw he hg (orderTwistClass F hF x)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end OrderNormFiniteCosetMean
