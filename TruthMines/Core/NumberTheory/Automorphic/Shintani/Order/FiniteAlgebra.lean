/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Push

/-!
# FiniteAlgebra

Unit lifting, finite-free tensor coordinates, and scalar extension of two-sided quotients.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section FiniteOrderLift

/-! Finite order-quotient groundwork: lift units across finite rings. -/


namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {M : Type*} [Monoid M] [Finite M]

private theorem exists_equal_powers (a : M) : ∃ m n : ℕ, m < n ∧ a ^ m = a ^ n := by
  have hnot : ¬ (∀ m n : ℕ, a ^ m = a ^ n → m = n) := fun h =>
    Infinite.not_finite (α := ℕ) (Finite.of_injective (fun j : ℕ => a ^ j) (fun {_ _} h' => h _ _ h'))
  push Not at hnot
  obtain ⟨m,n,hpow,hn⟩ := hnot
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨m,n,h,hpow⟩
  · exact ⟨n,m,h,hpow.symm⟩

private theorem exists_pos_idempotent_power (a : M) : ∃ N : ℕ, 0 < N ∧ IsIdempotentElem (a ^ N) := by
  obtain ⟨m,n,hmn,he⟩ := exists_equal_powers a
  let d := n - m
  have hd : 0 < d := Nat.sub_pos_of_lt hmn
  have hmn' : m + d = n := by dsimp [d]; omega
  have hperiod (r : ℕ) (hr : m ≤ r) : a ^ (r + d) = a ^ r := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_right_comm m t d, pow_add a (m+d) t, hmn', ← he, ← pow_add]
  have hperiods (r : ℕ) (hr : m ≤ r) (j : ℕ) : a ^ (r + d * j) = a ^ r := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hperiod _ (by omega), ih]
  let N := d * (m + 1)
  have hN : 0 < N := Nat.mul_pos hd (Nat.succ_pos _)
  have hmN : m ≤ N := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left (m + 1) hd)
  exact ⟨N,hN, by change a ^ N * a ^ N = a ^ N; rw [← pow_add]; exact hperiods N hmN (m+1)⟩

variable {A B : Type*} [Ring A] [Ring B] [Finite A]

omit [Finite A] in
private theorem mix_mul (e a b : A) (he : e * e = e) (hbe : Commute e b) :
    (a * e + (1 - e)) * (b * e + (1 - e)) = (a * b) * e + (1 - e) := by
  have hmain : (a * e) * (b * e) = (a * b) * e := by
    calc
      (a * e) * (b * e) = a * (e * b) * e := by noncomm_ring
      _ = (a * b) * (e * e) := by rw [hbe.eq]; noncomm_ring
      _ = _ := by rw [he]
  have hcross₁ : (a * e) * (1 - e) = 0 := by
    rw [mul_assoc, mul_sub, mul_one, he, sub_self, mul_zero]
  have hcross₂ : (1 - e) * (b * e) = 0 := by
    rw [sub_mul, one_mul]
    have h : e * (b * e) = b * e := by rw [← mul_assoc, hbe.eq, mul_assoc, he]
    rw [h, sub_self]
  have hcomp : (1 - e) * (1 - e) = 1 - e := by
    rw [sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
  rw [mul_add, add_mul, add_mul, hmain, hcross₁, hcross₂, hcomp, add_zero, zero_add]

/-- Every quotient map out of a finite ring is surjective on its units,
even when the kernel is not contained in the Jacobson radical. -/
theorem finite_ring_units_map_surjective (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  intro z
  obtain ⟨a,ha⟩ := hf z.val
  obtain ⟨N,hN,hE⟩ := exists_pos_idempotent_power a
  let e := a ^ N
  let b := a ^ (N-1)
  have he : e * e = e := hE
  have hab : a * b = e := by
    change a * a ^ (N-1) = a ^ N
    rw [← pow_succ', Nat.sub_add_cancel hN]
  have hba : b * a = e := by
    change a ^ (N-1) * a = a ^ N
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have hae : Commute e a := (Commute.refl a).pow_left N
  have hbe : Commute e b := hae.pow_right (N-1)
  have h₁ : (a * e + (1 - e)) * (b * e + (1 - e)) = 1 := by
    rw [mix_mul e a b he hbe, hab, he]
    noncomm_ring
  have h₂ : (b * e + (1 - e)) * (a * e + (1 - e)) = 1 := by
    rw [mix_mul e b a he hae, hba, he]
    noncomm_ring
  have hfe : f e = 1 := by
    have hup : IsUnit (f e) := by
      change IsUnit (f (a ^ N))
      rw [map_pow, ha]
      exact z.isUnit.pow _
    have hprod : f e * f e = f e := by rw [← map_mul, he]
    exact hup.mul_left_cancel (hprod.trans (mul_one (f e)).symm)
  refine ⟨⟨a * e + (1 - e), b * e + (1-e), h₁,h₂⟩, Units.ext ?_⟩
  change f (a * e + (1 - e)) = z.val
  rw [map_add, map_mul, map_sub, map_one, hfe, ha, mul_one, sub_self, add_zero]

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end FiniteOrderLift

section RelativeRegularPolynomialActions

open Polynomial MulOpposite

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {A B : Type*} [Ring A] [Ring B]

/-- The relative polynomial action on the right regular space. -/
def RelativeRegularPolynomial (_i : A →+* B) (_a : A) := B

instance (i : A →+* B) (a : A) : AddCommGroup (RelativeRegularPolynomial i a) :=
  inferInstanceAs (AddCommGroup B)

def ofRelative (i : A →+* B) (a : A) (x : B) : RelativeRegularPolynomial i a := x
def toRelative {i : A →+* B} {a : A} (x : RelativeRegularPolynomial i a) : B := x

def relativeRightRegular (i : A →+* B) (a : A) :
    Aᵐᵒᵖ →+* AddMonoid.End (RelativeRegularPolynomial i a) where
  toFun b :=
    { toFun := fun x ↦ ofRelative i a (toRelative x * i b.unop)
      map_zero' := by change (0 : B) * i b.unop = 0; exact zero_mul _
      map_add' := fun x y ↦ by
        change (toRelative x + toRelative y) * i b.unop =
          toRelative x * i b.unop + toRelative y * i b.unop
        exact add_mul _ _ _ }
  map_one' := AddMonoidHom.ext fun x => by
    change toRelative x * i 1 = toRelative x
    rw [map_one, mul_one]
  map_zero' := AddMonoidHom.ext fun x => by
    change toRelative x * i 0 = 0
    rw [map_zero, mul_zero]
  map_add' b c := AddMonoidHom.ext fun x => by
    change toRelative x * i (b.unop + c.unop) = toRelative x * i b.unop + toRelative x * i c.unop
    rw [map_add, mul_add]
  map_mul' b c := AddMonoidHom.ext fun x => by
    change toRelative x * i (c.unop * b.unop) = (toRelative x * i c.unop) * i b.unop
    rw [map_mul, mul_assoc]

def relativeLeftRegular (i : A →+* B) (a : A) : AddMonoid.End (RelativeRegularPolynomial i a) where
  toFun x := ofRelative i a (i a * toRelative x)
  map_zero' := by change i a * (0 : B) = 0; exact mul_zero _
  map_add' x y := by
    change i a * (toRelative x + toRelative y) = i a * toRelative x + i a * toRelative y
    exact mul_add _ _ _

theorem relative_regular_commute (i : A →+* B) (a : A) (b : Aᵐᵒᵖ) :
    Commute (relativeRightRegular i a b) (relativeLeftRegular i a) :=
  AddMonoidHom.ext fun v => by
    change (i a * toRelative v) * i b.unop = i a * (toRelative v * i b.unop)
    exact mul_assoc _ _ _

def relativePolynomialAction (i : A →+* B) (a : A) :
    Aᵐᵒᵖ[X] →+* AddMonoid.End (RelativeRegularPolynomial i a) :=
  Polynomial.eval₂RingHom' (relativeRightRegular i a) (relativeLeftRegular i a)
    (relative_regular_commute i a)

instance (i : A →+* B) (a : A) : Module Aᵐᵒᵖ[X] (RelativeRegularPolynomial i a) :=
  Module.compHom (RelativeRegularPolynomial i a) (relativePolynomialAction i a)

@[simp] theorem relative_C_smul (i : A →+* B) (a b : A) (x : B) :
    (C (op b) : Aᵐᵒᵖ[X]) • ofRelative i a x = ofRelative i a (x * i b) := by
  change Polynomial.eval₂ (relativeRightRegular i a) (relativeLeftRegular i a) (C (op b))
    (ofRelative i a x) = _
  rw [eval₂_C]
  rfl

@[simp] theorem relative_X_smul (i : A →+* B) (a : A) (x : B) :
    (X : Aᵐᵒᵖ[X]) • ofRelative i a x = ofRelative i a (i a * x) := by
  change Polynomial.eval₂ (relativeRightRegular i a) (relativeLeftRegular i a) X
    (ofRelative i a x) = _
  rw [eval₂_X]
  rfl

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end RelativeRegularPolynomialActions

section RegularPolynomialOrderModule

/-! The right regular module remembers conjugacy in a possibly noncommutative order. -/


open Polynomial MulOpposite

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {A : Type*} [Ring A]

/-- The absolute regular polynomial module is the identity-scalar case. -/
abbrev RegularPolynomial (a : A) := RelativeRegularPolynomial (RingHom.id A) a

abbrev ofOriginal (a x : A) : RegularPolynomial a := ofRelative (RingHom.id A) a x

abbrev toOriginal {a : A} (x : RegularPolynomial a) : A := toRelative (i := RingHom.id A) (a := a) x

@[simp] theorem regularPolynomial_C_smul (a b x : A) :
    (C (op b) : Aᵐᵒᵖ[X]) • ofOriginal a x = ofOriginal a (x * b) := by
  simpa only [RingHom.id_apply] using relative_C_smul (RingHom.id A) a b x

@[simp] theorem regularPolynomial_X_smul (a x : A) :
    (X : Aᵐᵒᵖ[X]) • ofOriginal a x = ofOriginal a (a * x) := by
  simpa only [RingHom.id_apply] using relative_X_smul (RingHom.id A) a x

private theorem polynomialLinear_apply_eq (a b : A)
    (f : RegularPolynomial a →ₗ[Aᵐᵒᵖ[X]] RegularPolynomial b) (x : A) :
    toOriginal (f (ofOriginal a x)) = toOriginal (f (ofOriginal a 1)) * x := by
  have h := f.map_smul (C (op x)) (ofOriginal a 1)
  rw [regularPolynomial_C_smul, one_mul] at h
  change _ = _ • ofOriginal b (toOriginal (f (ofOriginal a 1))) at h
  rw [regularPolynomial_C_smul] at h
  exact congrArg toOriginal h

/-- An isomorphism of these polynomial-enhanced right regular modules
descends to an actual unit conjugator in the original ring. -/
theorem isConj_units_of_regularPolynomialEquiv (a b : Aˣ) :
    Nonempty (RegularPolynomial a.val ≃ₗ[Aᵐᵒᵖ[X]] RegularPolynomial b.val) → IsConj a b := by
  rintro ⟨f⟩
  let c : A := toOriginal (f (ofOriginal a.val 1))
  let v : A := toOriginal (f.symm (ofOriginal b.val 1))
  have hcv : c * v = 1 := by
    calc
      c * v = toOriginal (f (ofOriginal a.val v)) :=
        (polynomialLinear_apply_eq a.val b.val f.toLinearMap v).symm
      _ = 1 := congrArg toOriginal (f.apply_symm_apply (ofOriginal b.val 1))
  have hvc : v * c = 1 := by
    calc
      v * c = toOriginal (f.symm (ofOriginal b.val c)) :=
        (polynomialLinear_apply_eq b.val a.val f.symm.toLinearMap c).symm
      _ = 1 := congrArg toOriginal (f.symm_apply_apply (ofOriginal a.val 1))
  let u : Aˣ := ⟨c,v,hcv,hvc⟩
  have h := f.map_smul (X : Aᵐᵒᵖ[X]) (ofOriginal a.val 1)
  rw [regularPolynomial_X_smul, mul_one] at h
  change _ = _ • ofOriginal b.val c at h
  rw [regularPolynomial_X_smul] at h
  have hconj : u * a = b * u := Units.ext
    ((polynomialLinear_apply_eq a.val b.val f.toLinearMap a.val).symm.trans (congrArg toOriginal h))
  exact isConj_iff.mpr ⟨u, mul_inv_eq_iff_eq_mul.mpr hconj⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end RegularPolynomialOrderModule

section RegularTensorCoords

/-! Finite free scalar restriction coordinates, with both ring actions. -/


open scoped TensorProduct
open Algebra Module

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R A S : Type*} [CommRing R] [Ring A] [Algebra R A] [CommRing S] [Algebra R S]
variable {ι : Type*} [Fintype ι]

/-- Scalar extension has precisely one copy of the base module per
basis coordinate, without requiring a basis of the base algebra. -/
def tensorRightCoords (b : Basis ι R S) : (A ⊗[R] S) ≃ₗ[R] (ι → A) :=
  haveI := Classical.decEq ι
  (TensorProduct.congr (LinearEquiv.refl R A) b.equivFun).trans
    ((TensorProduct.piRight R R A (fun _ : ι => R)).trans
      (LinearEquiv.piCongrRight (fun _ : ι => TensorProduct.rid R A)))

@[simp] theorem tensorRightCoords_tmul (b : Basis ι R S) (x : A) (y : S) (j : ι) :
    tensorRightCoords b (x ⊗ₜ[R] y) j = b.equivFun y j • x := by
  simp [tensorRightCoords]

theorem tensorRightCoords_left (b : Basis ι R S) (a : A) (z : A ⊗[R] S) (j : ι) :
    tensorRightCoords b ((a ⊗ₜ[R] (1 : S)) * z) j = a * tensorRightCoords b z j := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      tensorRightCoords_tmul, tensorRightCoords_tmul, mul_smul_comm]
  | add x y hx hy =>
    simp only [mul_add, map_add, Pi.add_apply, hx, hy]

theorem tensorRightCoords_right (b : Basis ι R S) (a : A) (z : A ⊗[R] S) (j : ι) :
    tensorRightCoords b (z * (a ⊗ₜ[R] (1 : S))) j = tensorRightCoords b z j * a := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      tensorRightCoords_tmul, tensorRightCoords_tmul, smul_mul_assoc]
  | add x y hx hy =>
    simp only [add_mul, map_add, Pi.add_apply, hx, hy]

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end RegularTensorCoords

section OrderUnitScalarLift

/-! Unit lifting for a finite free algebra along a local scalar quotient. -/


open scoped TensorProduct
open Algebra

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R T M : Type*} [CommRing R] [CommRing T] [Algebra R T] [Ring M] [Algebra R M]

/-- A surjective coefficient map is surjective on the genuine
scalar-changed regular algebra. -/
theorem includeRight_surjective_of_scalar (h : Function.Surjective (algebraMap R T)) :
    Function.Surjective (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := M)) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul t a =>
    obtain ⟨r,rfl⟩ := h t
    refine ⟨r • a, ?_⟩
    change (1 : T) ⊗ₜ[R] (r • a) = (algebraMap R T r) ⊗ₜ a
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨x₀,rfl⟩ := hx
    obtain ⟨y₀,rfl⟩ := hy
    exact ⟨x₀ + y₀, map_add _ _ _⟩

/-- The left regular action is compatible with extension of scalars. -/
theorem lmul_baseChange_includeRight (a : M) :
    (Algebra.lmul R M a).baseChange T =
      Algebra.lmul T (T ⊗[R] M) ((Algebra.TensorProduct.includeRight (R := R)) a) := by
  apply LinearMap.restrictScalars_injective R
  apply TensorProduct.ext'
  intro t x
  change (Algebra.lmul R M a).baseChange T (t ⊗ₜ x) = (1 ⊗ₜ a) * (t ⊗ₜ x)
  rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

/-- Units lift from a scalar quotient of a finite free, possibly
noncommutative algebra along a surjective local scalar homomorphism. -/
theorem tensor_units_surjective_of_local [Module.Free R M] [Module.Finite R M]
    [IsLocalHom (algebraMap R T)] (h : Function.Surjective (algebraMap R T)) :
    Function.Surjective (Units.map
      (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := M)).toRingHom.toMonoidHom) := by
  intro b
  let f := Algebra.TensorProduct.includeRight (R := R) (A := T) (B := M)
  obtain ⟨a,ha⟩ := includeRight_surjective_of_scalar (M := M) h b.val
  have hU : IsUnit (Algebra.lmul T (T ⊗[R] M) (f a)) := by
    rw [ha]
    exact b.isUnit.map (Algebra.lmul T (T ⊗[R] M)).toRingHom
  have hD : IsUnit (algebraMap R T (LinearMap.det (Algebra.lmul R M a))) := by
    rw [← LinearMap.det_baseChange, lmul_baseChange_includeRight]
    exact LinearMap.isUnit_det _ hU
  have haU : IsUnit a := (Algebra.lmul_isUnit_iff).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr
    ((isUnit_map_iff _ _).mp hD))
  exact ⟨haU.unit, Units.ext ((congrArg f haU.unit_spec).trans ha)⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end OrderUnitScalarLift

section NoncommTensorQuotient

/-! Exactness of the native noncommutative order quotient at scalar extension. -/


open scoped TensorProduct
open Algebra

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R M S : Type*} [CommRing R] [Ring M] [Algebra R M] [CommRing S] [Algebra R S]
variable (I : Ideal M) [I.IsTwoSided]

/-- The canonical quotient map as an algebra homomorphism. -/
def orderQuotientHom : M →ₐ[R] M ⧸ I where
  __ := Ideal.Quotient.mk I
  commutes' _ := rfl

/-- Reduction after tensoring the actual order with its coefficient ring. -/
def orderTensorReduction : M ⊗[R] S →ₐ[R] (M ⧸ I) ⊗[R] S :=
  Algebra.TensorProduct.map (orderQuotientHom (R := R) I) (AlgHom.id R S)

/-- The kernel is exactly the image of the tensor of the two-sided
ideal, without replacing the noncommutative ring by a commutative model. -/
theorem orderTensorReduction_eq_zero_iff (x : M ⊗[R] S) :
    orderTensorReduction (R := R) (S := S) I x = 0 ↔
      x ∈ LinearMap.range (TensorProduct.map (I.restrictScalars R).subtype (LinearMap.id : S →ₗ[R] S)) := by
  let J := I.restrictScalars R
  let U := LinearMap.range (TensorProduct.map J.subtype (LinearMap.id : S →ₗ[R] S))
  let e := TensorProduct.quotientTensorEquiv S J
  let q := orderTensorReduction (R := R) (S := S) I
  have h : e.toLinearMap.comp q.toLinearMap = U.mkQ := by
    apply TensorProduct.ext'
    intro a s
    change e (q (a ⊗ₜ s)) = Submodule.Quotient.mk (a ⊗ₜ s)
    dsimp only [q, orderTensorReduction]
    rw [Algebra.TensorProduct.map_tmul]
    exact TensorProduct.quotientTensorEquiv_apply_tmul_mk J a s
  have hx : e (q x) = (Submodule.Quotient.mk x : (M ⊗[R] S) ⧸ U) :=
    DFunLike.congr_fun h x
  rw [← Submodule.Quotient.mk_eq_zero, ← hx, ← map_zero e]
  exact e.injective.eq_iff.symm

/-- Native principal-level element condition for arbitrary two-sided ideals. -/
theorem orderTensorUnit_kernel_iff (u : (M ⊗[R] S)ˣ) :
    (Units.map (orderTensorReduction (R := R) (S := S) I).toRingHom.toMonoidHom u = 1) ↔
      u.val - 1 ∈ LinearMap.range
        (TensorProduct.map (I.restrictScalars R).subtype (LinearMap.id : S →ₗ[R] S)) := by
  rw [← orderTensorReduction_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end NoncommTensorQuotient
