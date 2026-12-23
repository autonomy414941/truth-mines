/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.LocalRing.Quotient
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.ClassMatch
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.CyclicBasis
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.PolynomialNorm
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteModuleCancellation
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteAlgebra

/-!
# FiniteClasses

Scholze’s centralizing polynomial norm root and the resulting intrinsic conjugacy classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section RegularOrderConjugacyDescent

/-! Ordinary conjugacy in finite orders descends through finite free scalar change. -/


open Polynomial MulOpposite
open scoped TensorProduct
open Algebra Module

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

private theorem polynomial_linear_of_C_X {D E : Type*} [AddCommGroup D] [AddCommGroup E]
    [Module Aᵐᵒᵖ[X] D] [Module Aᵐᵒᵖ[X] E] (f : D →+ E)
    (hC : ∀ (b : Aᵐᵒᵖ) (x : D), f (C b • x) = C b • f x)
    (hX : ∀ x : D, f ((X : Aᵐᵒᵖ[X]) • x) = (X : Aᵐᵒᵖ[X]) • f x) :
    ∀ (p : Aᵐᵒᵖ[X]) (x : D), f (p • x) = p • f x := by
  have hpow (n : ℕ) (x : D) : f ((X : Aᵐᵒᵖ[X]) ^ n • x) = (X : Aᵐᵒᵖ[X]) ^ n • f x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ih, hX, mul_smul]
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => intro x; simp only [add_smul, map_add, hp x, hq x]
  | monomial n b => intro x; rw [← C_mul_X_pow_eq_monomial, mul_smul, hC, hpow, mul_smul]

private def relativeModuleConj (i : A →+* B) (a b : A) (u : Bˣ)
    (hu : (u : B) * i a = i b * u.val) :
    RelativeRegularPolynomial i a ≃ₗ[Aᵐᵒᵖ[X]] RelativeRegularPolynomial i b := by
  let e : RelativeRegularPolynomial i a ≃+ RelativeRegularPolynomial i b :=
    { toFun := fun x ↦ ofRelative i b (u.val * toRelative x)
      invFun := fun x ↦ ofRelative i a (u.inv * toRelative x)
      left_inv := fun x ↦ by
        change u.inv * (u.val * toRelative x) = toRelative x
        rw [← mul_assoc, u.inv_val, one_mul]
      right_inv := fun x ↦ by
        change u.val * (u.inv * toRelative x) = toRelative x
        rw [← mul_assoc, u.val_inv, one_mul]
      map_add' := fun x y ↦ by
        change u.val * (toRelative x + toRelative y) = u.val * toRelative x + u.val * toRelative y
        exact mul_add _ _ _ }
  refine { toAddEquiv := e, map_smul' := polynomial_linear_of_C_X (A := A) e.toAddMonoidHom ?_ ?_ }
  · intro c x
    obtain ⟨c,rfl⟩ := MulOpposite.op_surjective c
    change e ((C (op c)) • ofRelative i a (toRelative x)) =
      C (op c) • ofRelative i b (u.val * toRelative x)
    rw [relative_C_smul, relative_C_smul]
    change u.val * (toRelative x * i c) = (u.val * toRelative x) * i c
    exact (mul_assoc _ _ _).symm
  · intro x
    change e ((X : Aᵐᵒᵖ[X]) • ofRelative i a (toRelative x)) =
      X • ofRelative i b (u.val * toRelative x)
    rw [relative_X_smul, relative_X_smul]
    change u.val * (i a * toRelative x) = i b * (u.val * toRelative x)
    rw [← mul_assoc, hu, mul_assoc]

variable {R S : Type*} [CommRing R] [Algebra R A] [CommRing S] [Algebra R S]
variable {ι : Type*} [Fintype ι]

abbrev orderScalarEmbedding : A →+* (A ⊗[R] S) :=
  Algebra.TensorProduct.includeLeftRingHom (R := R)

private def regularTensorModuleCoords (b : Basis ι R S) (a : A) :
    RelativeRegularPolynomial (orderScalarEmbedding (R := R) (A := A) (S := S)) a ≃ₗ[Aᵐᵒᵖ[X]]
      (ι → RegularPolynomial a) := by
  let i := orderScalarEmbedding (R := R) (A := A) (S := S)
  let e : RelativeRegularPolynomial i a ≃+ (ι → RegularPolynomial a) :=
    (tensorRightCoords (A := A) b).toAddEquiv
  refine { toAddEquiv := e, map_smul' := polynomial_linear_of_C_X (A := A) e.toAddMonoidHom ?_ ?_ }
  · intro c x
    obtain ⟨c,rfl⟩ := MulOpposite.op_surjective c
    funext j
    rw [Pi.smul_apply]
    change e ((C (op c)) • ofRelative i a (toRelative x)) j =
      C (op c) • ofOriginal a (tensorRightCoords (A := A) b (toRelative x) j)
    rw [relative_C_smul, regularPolynomial_C_smul]
    exact tensorRightCoords_right b c (toRelative x) j
  · intro x
    funext j
    rw [Pi.smul_apply]
    change e ((X : Aᵐᵒᵖ[X]) • ofRelative i a (toRelative x)) j =
      (X : Aᵐᵒᵖ[X]) • ofOriginal a (tensorRightCoords (A := A) b (toRelative x) j)
    rw [relative_X_smul, regularPolynomial_X_smul]
    exact tensorRightCoords_left b a (toRelative x) j

/-- Finite-free scalar change reflects unit conjugacy in any finite
algebra, including a noncommutative order quotient. -/
theorem units_isConj_of_tensor_isConj [Finite A] [Nonempty ι] (b : Basis ι R S) (x y : Aˣ)
    (h : IsConj (Units.map (orderScalarEmbedding (R := R) (A := A) (S := S)).toMonoidHom x)
      (Units.map (orderScalarEmbedding (R := R) (A := A) (S := S)).toMonoidHom y)) :
    IsConj x y := by
  obtain ⟨u,hu⟩ := isConj_iff.mp h
  have hu' := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hu)
  let e := relativeModuleConj orderScalarEmbedding x.val y.val u hu'
  let f := (regularTensorModuleCoords b x.val).symm.trans (e.trans (regularTensorModuleCoords b y.val))
  let : Finite (RegularPolynomial x.val) := inferInstanceAs (Finite A)
  let : Finite (RegularPolynomial y.val) := inferInstanceAs (Finite A)
  exact isConj_units_of_regularPolynomialEquiv x y (finite_modules_cancel_pi ι f)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end RegularOrderConjugacyDescent

section OrderTensorFixed

/-! Fixed coefficients in a scalar-extended noncommutative order. -/


open scoped TensorProduct BigOperators
open Algebra Module

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R A S : Type*} [CommRing R] [Ring A] [Algebra R A] [CommRing S] [Algebra R S]

/-- Coefficient action on a native tensor algebra. -/
def tensorRightAut (σ : S ≃ₐ[R] S) : (A ⊗[R] S) ≃ₐ[R] (A ⊗[R] S) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A) σ

@[simp] theorem tensorRightAut_tmul (σ : S ≃ₐ[R] S) (x : A) (y : S) :
    tensorRightAut σ (x ⊗ₜ[R] y) = x ⊗ₜ[R] σ y := rfl

/-- A genuine action homomorphism for coefficient automorphisms. -/
def tensorRightAutHom : (S ≃ₐ[R] S) →* ((A ⊗[R] S) ≃ₐ[R] (A ⊗[R] S)) where
  toFun := tensorRightAut
  map_one' := by
    change Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A) (AlgEquiv.refl : S ≃ₐ[R] S) = _
    exact Algebra.TensorProduct.congr_refl
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a s =>
      change tensorRightAut (A := A) (σ * τ) (a ⊗ₜ s) =
        (tensorRightAut (A := A) σ * tensorRightAut (A := A) τ) (a ⊗ₜ s)
      rw [AlgEquiv.mul_apply, tensorRightAut_tmul, tensorRightAut_tmul,
        tensorRightAut_tmul, AlgEquiv.mul_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {G : Type*} [Group G] [Fintype G]

private theorem equivFun_normal_basis_action
    (act : G →* (S ≃ₐ[R] S)) (b : Basis G R S) (hb : ∀ g h, act g (b h) = b (g * h))
    (g h : G) (x : S) :
    b.equivFun (act g x) (g * h) = b.equivFun x h := by
  classical
  have hLin : (b.coord (g*h)).comp (act g).toLinearEquiv.toLinearMap = b.coord h := by
    apply b.ext
    intro y
    change b.coord (g*h) (act g (b y)) = b.coord h (b y)
    rw [hb g y]
    simp [Finsupp.single_apply]
  exact DFunLike.congr_fun hLin x

private theorem tensor_normal_basis_action
    (act : G →* (S ≃ₐ[R] S)) (b : Basis G R S) (hb : ∀ g h, act g (b h) = b (g * h))
    (g h : G) (z : A ⊗[R] S) :
    tensorRightCoords b (tensorRightAut (act g) z) (g*h) = tensorRightCoords b z h := by
  induction z using TensorProduct.inductionOn with
  | tmul a s =>
    rw [tensorRightAut_tmul, tensorRightCoords_tmul, tensorRightCoords_tmul,
      equivFun_normal_basis_action act b hb]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Fixed coefficients after tensoring a cyclic normal basis are
precisely the original algebra, even when it is noncommutative. -/
theorem orderTensor_fixed_iff
    (act : G →* (S ≃ₐ[R] S)) (b : Basis G R S) (hb : ∀ g h, act g (b h) = b (g * h))
    (g : G) (d : ℕ) (henum : Function.Bijective (fun j : Fin d => g ^ j.val)) :
    let i : A →+* A ⊗[R] S := Algebra.TensorProduct.includeLeftRingHom
    Function.Injective i ∧
      ∀ z : A ⊗[R] S, tensorRightAut (act g) z = z ↔ ∃ a : A, i a = z := by
  let i : A →+* A ⊗[R] S := Algebra.TensorProduct.includeLeftRingHom
  let c := b.equivFun 1 (1 : G)
  let W := ∑ h : G, b h
  have h1 (h : G) : b.equivFun 1 h = c := by
    simpa only [map_one, mul_one, c] using equivFun_normal_basis_action act b hb h 1 1
  have hW : (1 : S) = algebraMap R S c * W := by
    calc
      (1 : S) = ∑ h : G, b.repr 1 h • b h := (b.sum_repr 1).symm
      _ = ∑ h : G, c • b h := Finset.sum_congr rfl (fun h _ => congrArg (· • b h) (h1 h))
      _ = _ := by rw [← Finset.smul_sum, Algebra.smul_def]
  let w := b.repr (W * b (1 : G)) 1
  have hw : c * w = 1 := by
    have hmul : c • (W * b (1 : G)) = b 1 := by
      rw [Algebra.smul_def, ← mul_assoc, ← hW, one_mul]
    have h := congrArg (fun s : S => b.repr s (1 : G)) hmul
    simpa [w] using h
  have hwi : w * c = 1 := (mul_comm _ _).trans hw
  have he (a : A) (h : G) : tensorRightCoords b (i a) h = c • a := by
    change tensorRightCoords b (a ⊗ₜ[R] (1 : S)) h = c • a
    rw [tensorRightCoords_tmul, h1]
  refine ⟨?_, fun z => ?_⟩
  · intro a a' hi
    have h := congrArg (fun z : A ⊗[R] S => tensorRightCoords b z (1 : G)) hi
    rw [he, he] at h
    have h' := congrArg (w • ·) h
    simpa only [smul_smul, hwi, one_smul] using h'
  · constructor
    · intro hz
      have hzG (h : G) : tensorRightAut (act h) z = z := by
        obtain ⟨j,rfl⟩ := henum.surjective h
        let T := (tensorRightAutHom (R := R) (A := A) (S := S)).comp act
        have hp (n : ℕ) : T (g ^ n) z = z := by
          induction n with
          | zero => rw [pow_zero, map_one]; rfl
          | succ n ih =>
            rw [pow_succ', map_mul, AlgEquiv.mul_apply, ih]
            exact hz
        exact hp j.val
      have hzconst (h : G) : tensorRightCoords b z h = tensorRightCoords b z 1 := by
        simpa only [hzG, mul_one] using tensor_normal_basis_action act b hb h 1 z
      refine ⟨w • tensorRightCoords b z 1, (tensorRightCoords b).injective ?_⟩
      funext h
      rw [he, smul_smul, hw, one_smul]
      exact (hzconst h).symm
    · rintro ⟨a,rfl⟩
      change tensorRightAut (act g) (a ⊗ₜ[R] (1 : S)) = a ⊗ₜ[R] (1 : S)
      rw [tensorRightAut_tmul, map_one]

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end OrderTensorFixed

section OrderPolynomialNorm

/-! Central norm representatives for finite noncommutative algebras. -/


open Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {A B S : Type*} [Ring A] [Ring B] [CommRing S] [Algebra S B]

private def orderEvalOfAnnihilator (Y : B) (p : S[X]) (hp : aeval Y p = 0) : AdjoinRoot p →+* B :=
  let C := Algebra.adjoin S ({Y} : Set B)
  letI : CommRing C := Algebra.instCommRingAdjoinSingleton Y
  let r : C := ⟨Y, Algebra.subset_adjoin (Set.mem_singleton Y)⟩
  C.val.toRingHom.comp (AdjoinRoot.lift (algebraMap S C) r (by
    rw [← Polynomial.aeval_def]
    apply Subtype.ext
    change ((aeval r p : C) : B) = 0
    rw [Polynomial.aeval_subalgebra_coe]
    exact hp))

@[simp] private theorem orderEvalOfAnnihilator_mk (Y : B) (p : S[X]) (hp : aeval Y p = 0) (q : S[X]) :
    orderEvalOfAnnihilator Y p hp (AdjoinRoot.mk p q) = aeval Y q := by
  rw [orderEvalOfAnnihilator, RingHom.comp_apply, AdjoinRoot.lift_mk, ← Polynomial.aeval_def]
  exact Polynomial.aeval_subalgebra_coe q _ _

@[simp] private theorem orderEvalOfAnnihilator_root (Y : B) (p : S[X]) (hp : aeval Y p = 0) :
    orderEvalOfAnnihilator Y p hp (AdjoinRoot.root p) = Y := by
  rw [AdjoinRoot.root, orderEvalOfAnnihilator_mk, Polynomial.aeval_X]

/-- Solve the norm in the monic algebra of a base unit, keeping the
whole ambient centralizer. Unlike the characteristic polynomial, a
finite-order annihilator works even for a nonfree quotient order. -/
theorem central_order_norm_of_monicNorm [Finite A] (i : A →+* B) (σ : S ≃+* S) (ψ : B ≃+* B) (d : ℕ)
    (hscalar : (algebraMap S B).comp σ.toRingHom = ψ.toRingHom.comp (algebraMap S B))
    (hfix : ∀ x : A, ψ (i x) = i x)
    (hN : ∀ (p : S[X]), p.Monic → ∀ (hp : p.map σ.toRingHom = p) (u : (AdjoinRoot p)ˣ),
      monicUnitAut σ p hp u = u → ∃ b, twistedNorm (monicUnitAut σ p hp) d b = u)
    (x : Aˣ) :
    ∃ y : Bˣ, twistedNorm (Units.mapEquiv ψ.toMulEquiv) d y = Units.map i.toMonoidHom x ∧
      ∀ z : Bˣ, Commute (Units.map i.toMonoidHom x) z → Commute y z := by
  let : Finite Aˣ := Finite.of_injective Units.val Units.val_injective
  let N := orderOf x
  have hNpos : 0 < N := orderOf_pos x
  let Y := Units.map i.toMonoidHom x
  let p : S[X] := X ^ N - 1
  have hp : p.Monic := monic_X_pow_sub_one hNpos.ne'
  have hσp : p.map σ.toRingHom = p := by simp [p]
  have hYpow : Y ^ N = 1 := by
    change (Units.map i.toMonoidHom x) ^ N = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have han : aeval Y.val p = 0 := by
    change aeval Y.val (X ^ N - 1) = 0
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
    exact congrArg Units.val hYpow
  let eval := orderEvalOfAnnihilator Y.val p han
  let e := Units.map eval.toMonoidHom
  have he (u : (AdjoinRoot p)ˣ) : e (monicUnitAut σ p hσp u) = Units.mapEquiv ψ.toMulEquiv (e u) := by
    apply Units.ext
    change eval (monicCoefficientAut σ p hσp u.val) = ψ (eval u.val)
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective u.val
    rw [← hq, monicCoefficientAut_mk, orderEvalOfAnnihilator_mk, orderEvalOfAnnihilator_mk]
    change aeval Y.val (q.map σ.toRingHom) = ψ.toRingHom (aeval Y.val q)
    rw [Polynomial.map_aeval_eq_aeval_map hscalar]
    change aeval Y.val (q.map σ.toRingHom) = aeval (ψ (i x.val)) (q.map σ.toRingHom)
    rw [hfix]
    rfl
  let r := AdjoinRoot.root p
  have hr : r ^ N = 1 := by
    have hz := AdjoinRoot.aeval_eq (f := p) p
    change aeval r (X ^ N - 1) = AdjoinRoot.mk p p at hz
    rw [map_sub, map_pow, aeval_X, map_one, AdjoinRoot.mk_self, sub_eq_zero] at hz
    exact hz
  let u : (AdjoinRoot p)ˣ :=
    ⟨r, r ^ (N-1), by rw [← pow_succ', Nat.sub_add_cancel hNpos, hr],
      by rw [← pow_succ, Nat.sub_add_cancel hNpos, hr]⟩
  have hu : monicUnitAut σ p hσp u = u := by
    apply Units.ext
    change monicCoefficientAut σ p hσp (AdjoinRoot.mk p X) = AdjoinRoot.mk p X
    rw [monicCoefficientAut_mk, Polynomial.map_X]
  have heU : e u = Y := Units.ext (orderEvalOfAnnihilator_root Y.val p han)
  obtain ⟨b,hb⟩ := hN p hp hσp u hu
  refine ⟨e b, by rw [← twistedNorm_map_intertwining e _ _ he, hb, heU], ?_⟩
  intro z hz
  have hz' : Commute Y.val z.val := congrArg Units.val hz.eq
  obtain ⟨q,hq⟩ := AdjoinRoot.mk_surjective b.val
  apply Units.ext
  change eval b.val * z.val = z.val * eval b.val
  rw [← hq, orderEvalOfAnnihilator_mk]
  have hm : aeval Y.val q ∈ Algebra.adjoin S ({Y.val} : Set B) :=
    Polynomial.aeval_mem_adjoin_singleton S Y.val
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute hm hz'.symm).symm.eq

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end OrderPolynomialNorm

section OrderScalarFactor

/-! Scalar factorization for finite order quotients, directly on their tensor algebras. -/


open Algebra
open scoped TensorProduct
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R A S : Type*} [CommRing R] [Ring A] [Algebra R A] [CommRing S] [Algebra R S]

/-- A finite algebra over a Noetherian local ring has scalar action
annihilated by some positive power of the maximal ideal. -/
theorem exists_positive_pow_scalar_ker [IsLocalRing R] [IsNoetherianRing R]
    [Finite (IsLocalRing.ResidueField R)] [Finite A] :
    ∃ m : ℕ, 0 < m ∧ IsLocalRing.maximalIdeal R ^ m ≤ RingHom.ker (algebraMap R A) := by
  let I := RingHom.ker (algebraMap R A)
  let : Finite (R ⧸ I) :=
    Finite.of_injective (RingHom.kerLift (algebraMap R A)) (RingHom.kerLift_injective _)
  obtain ⟨m,hm⟩ := (IsLocalRing.finite_quotient_iff (I := I)).mp (inferInstance : Finite (R ⧸ I))
  exact ⟨m+1, Nat.succ_pos m, (Ideal.pow_le_pow_right (Nat.le_succ m)).trans hm⟩

/-- If a scalar ideal vanishes in the base algebra, its extension
vanishes in the relative tensor algebra. -/
theorem orderScalarFactor_ker (I : Ideal R) (hI : I ≤ RingHom.ker (algebraMap R A)) :
    I.map (algebraMap R S) ≤ RingHom.ker
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := S)).toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  apply RingHom.mem_ker.mpr
  change (1 : A) ⊗ₜ[R] algebraMap R S x = 0
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, RingHom.mem_ker.mp (hI hx),
    TensorProduct.zero_tmul]

/-- The relative coefficient quotient acts on the actual tensor of a
finite order quotient. -/
def orderScalarFactor (I : Ideal R) (hI : I ≤ RingHom.ker (algebraMap R A)) :
    (S ⧸ I.map (algebraMap R S)) →+* A ⊗[R] S :=
  Ideal.Quotient.lift _ _ fun _x hx => RingHom.mem_ker.mp (orderScalarFactor_ker I hI hx)

@[simp] theorem orderScalarFactor_mk (I : Ideal R) (hI : I ≤ RingHom.ker (algebraMap R A)) (s : S) :
    orderScalarFactor I hI (Ideal.Quotient.mk _ s) = (1 : A) ⊗ₜ[R] s := rfl

/-- The induced scalar map has central image. -/
theorem orderScalarFactor_commutes (I : Ideal R) (hI : I ≤ RingHom.ker (algebraMap R A))
    (x : S ⧸ I.map (algebraMap R S)) (y : A ⊗[R] S) :
    Commute (orderScalarFactor I hI x) y := by
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [orderScalarFactor_mk]
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    change (1 ⊗ₜ s) * (a ⊗ₜ b) = (a ⊗ₜ b) * (1 ⊗ₜ s)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, mul_comm s b]
  | add a b ha hb => exact ha.add_right hb

/-- Coefficients satisfy the required semilinearity on the native tensor. -/
theorem orderScalarFactor_frob (I : Ideal R) (hI : I ≤ RingHom.ker (algebraMap R A))
    (σ : S ≃ₐ[R] S) :
    (orderScalarFactor I hI).comp (quotientFrob I σ).toRingHom =
      (tensorRightAut (A := A) σ).toRingHom.comp (orderScalarFactor I hI) := by
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- A native scalar inclusion which identifies the fixed ring also
identifies the fixed subgroup of units, with inverse entries lifted. -/
theorem fixedUnits_iff_of_fixedRing {B : Type*} [Ring B]
    (i : A →+* B) (hi : Function.Injective i) (σ : B ≃+* B)
    (h : ∀ x : B, σ x = x ↔ ∃ z : A, i z = x) (u : Bˣ) :
    (Units.mapEquiv σ.toMulEquiv) u = u ↔ ∃ v : Aˣ, Units.map i.toMonoidHom v = u := by
  constructor
  · intro hu
    have huv : σ u.val = u.val := congrArg Units.val hu
    have hui : σ u.inv = u.inv := by
      have hh : (Units.mapEquiv σ.toMulEquiv) u⁻¹ = u⁻¹ := by rw [map_inv, hu]
      exact congrArg Units.val hh
    obtain ⟨a,ha⟩ := (h u.val).mp huv
    obtain ⟨b,hb⟩ := (h u.inv).mp hui
    have hab : a * b = 1 := hi (by rw [map_mul, ha, hb, map_one]; exact u.val_inv)
    have hba : b * a = 1 := hi (by rw [map_mul, ha, hb, map_one]; exact u.inv_val)
    exact ⟨⟨a,b,hab,hba⟩, Units.ext ha⟩
  · rintro ⟨v,rfl⟩
    exact Units.ext ((h (i v.val)).mpr ⟨v.val,rfl⟩)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end OrderScalarFactor

section OrderIntrinsicNormClasses

/-! Finite order class norm from the genuine cyclic scalar extension. -/


open Algebra Module MulAction Polynomial
open scoped TensorProduct
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R A B S : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A]
  [CommRing S] [Algebra R S]

/-- Intrinsic matching of ordinary and twisted unit classes. -/
def OrderNormClassStatement (F : MulAut Bˣ) (d : ℕ) (i : A →+* B) : Prop :=
    ∃ e : Quotient (twistedSetoid F d) ≃ ConjClasses Aˣ,
      (∀ (X : fixedGroup (F ^ d)) (Y : Aˣ),
        e (Quotient.mk _ X) = ConjClasses.mk Y ↔
          IsConj (twistedNorm F d X) (Units.map i.toMonoidHom Y)) ∧
      ∀ X : fixedGroup (F ^ d), ∃ Y : Aˣ,
        e (Quotient.mk _ X) = ConjClasses.mk Y ∧
        Nonempty (twistedCentralizer F d X ≃* Subgroup.centralizer ({Y} : Set _)) ∧
        (Nat.card {Z // (twistedSetoid F d).r X Z} : ℚ) / Nat.card Bˣ =
          (Nat.card (ConjClasses.mk Y).carrier : ℚ) / Nat.card Aˣ

/-- The coefficient automorphism of the genuine unit group of an
arbitrary scalar-extended order quotient. -/
def orderUnitFrob (σ : S ≃ₐ[R] S) : MulAut (A ⊗[R] S)ˣ :=
  Units.mapEquiv (tensorRightAut (A := A) σ).toRingEquiv.toMulEquiv

@[simp] theorem orderUnitFrob_pow_val (σ : S ≃ₐ[R] S) (m : ℕ) (x : (A ⊗[R] S)ˣ) :
    ((orderUnitFrob σ ^ m) x).val = (tensorRightAut (A := A) σ ^ m) x.val := by
  induction m with
  | zero => rfl
  | succ m hm =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, AlgEquiv.mul_apply]
    exact congrArg (tensorRightAut (A := A) σ) hm

variable {G : Type*} [Group G] [Fintype G]

/-- Central norm roots on the finite coefficient quotient yield the
intrinsic classification for units of the entire finite algebra. -/
theorem orderNormClassesOfScalarQuotient [Finite A]
    (act : G →* (S ≃ₐ[R] S)) (b : Basis G R S) (hb : ∀ g h, act g (b h) = b (g * h))
    (g : G) (d : ℕ) (henum : Function.Bijective (fun j : Fin d ↦ g ^ j.val))
    (hperiod : g ^ d = 1)
    (I : Ideal R) (hI : I ≤ RingHom.ker (algebraMap R A))
    (hN :
      let σ := (quotientFrob I (act g)).toRingEquiv
      ∀ p : (S ⧸ I.map (algebraMap R S))[X], p.Monic →
        ∀ (hs : p.map σ.toRingHom = p) (u : (AdjoinRoot p)ˣ), monicUnitAut σ p hs u = u →
          ∃ b, twistedNorm (monicUnitAut σ p hs) d b = u) :
    OrderNormClassStatement (orderUnitFrob (A := A) (act g)) d
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := S)) := by
  let B' := A ⊗[R] S
  let i : A →+* B' := Algebra.TensorProduct.includeLeftRingHom
  let Q := S ⧸ I.map (algebraMap R S)
  let : Algebra Q B' := (orderScalarFactor I hI).toAlgebra' (orderScalarFactor_commutes I hI)
  let F := orderUnitFrob (A := A) (act g)
  let ψ := (tensorRightAut (A := A) (act g)).toRingEquiv
  let σ := (quotientFrob I (act g)).toRingEquiv
  let T := (tensorRightAutHom (R := R) (A := A) (S := S)).comp act
  have hTd : (T g) ^ d = 1 := by rw [← map_pow, hperiod, map_one]
  have hF : F ^ d = 1 := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    change ((orderUnitFrob _ ^ d) x).val = x.val
    rw [orderUnitFrob_pow_val]
    change (T g ^ d) x.val = x.val
    rw [hTd]
    rfl
  have hscalar : (algebraMap Q B').comp σ.toRingHom = ψ.toRingHom.comp (algebraMap Q B') :=
    orderScalarFactor_frob I hI (act g)
  obtain ⟨hi, hfix⟩ := orderTensor_fixed_iff (A := A) act b hb g d henum
  have hfixBase (a : A) : ψ (i a) = i a := (hfix _).mpr ⟨a,rfl⟩
  let iU := Units.map i.toMonoidHom
  have hiU : Function.Injective iU := fun x y h => Units.ext (hi (congrArg Units.val h))
  have hfixU (x : B'ˣ) : F x = x ↔ ∃ y : Aˣ, iU y = x := fixedUnits_iff_of_fixedRing i hi ψ hfix x
  let : Nonempty G := ⟨1⟩
  let : Finite B' := Finite.of_equiv (G → A) (tensorRightCoords b).symm.toEquiv
  let : Finite Aˣ := Finite.of_injective Units.val Units.val_injective
  let : Finite B'ˣ := Finite.of_injective Units.val Units.val_injective
  exact intrinsicCyclicNormClasses F d hF iU hiU hfixU
    (units_isConj_of_tensor_isConj b)
    (central_order_norm_of_monicNorm i σ ψ d hscalar hfixBase hN)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end OrderIntrinsicNormClasses
