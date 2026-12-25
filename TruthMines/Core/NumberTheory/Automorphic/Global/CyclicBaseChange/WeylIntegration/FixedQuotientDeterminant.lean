/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Removing the fixed subspace in a cyclic determinant identity

Factoring the exact determinant polynomial by its fixed subspace,
and cancelling before specialization, accounts for the entire cyclic
degree factor in the twisted discriminant. Specializing a determinant
identity too early would instead give the tautological equality zero
equals zero.
-/

@[expose] public section
noncomputable section

open Matrix Module Polynomial

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F V W : Type*} [Field F] [Infinite F]
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable [AddCommGroup W] [Module F W] [FiniteDimensional F W]

private def detPolynomial (A : End F V) : Polynomial F :=
  (LinearMap.toMatrix (Module.finBasis F V) (Module.finBasis F V) A).charpolyRev

omit [Infinite F] in
private theorem eval_detPolynomial (A : End F V) (z : F) :
    (detPolynomial A).eval z = (LinearMap.id - z • A).det := by
  classical
  let b := Module.finBasis F V
  let M := LinearMap.toMatrix b b A
  change M.charpolyRev.eval z = _
  rw [Matrix.charpolyRev,← Polynomial.coe_evalRingHom,RingHom.map_det,
    ← LinearMap.det_toMatrix b]
  simp only [map_sub,LinearMap.toMatrix_id,map_smul]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [M,h] <;> exact mul_comm _ _

/-- The induced endomorphism on the actual quotient by a fixed subspace. -/
def quotientOfFixed (A : End F V) (H : Submodule F V)
    (h : ∀ x ∈ H, A x = x) : End F (V ⧸ H) :=
  H.mapQ H A (fun x hx => by change A x ∈ H; rwa [h x hx])

section Projection
variable {k X : Type*} [Field k] [AddCommGroup X] [Module k X] [FiniteDimensional k X]

/-- The determinant of the identity on the fixed space plus the
adjoint difference on its complement is the quotient determinant. -/
theorem det_fixed_projection (A P : End k X) (H : Submodule k X)
    (hA : ∀ x∈H, A x=x) (hP : ∀ x∈H, P x=x) (hPmem : ∀ x, P x∈H) :
    (LinearMap.id-A.comp (LinearMap.id-P)).det = (LinearMap.id-quotientOfFixed A H hA).det := by
  let L := LinearMap.id-A.comp (LinearMap.id-P)
  have hfix (x : X) (hx : x∈H) : L x=x := by simp [L,hP x hx]
  have hstable : H≤H.comap L := fun x hx => by change L x∈H; rwa [hfix x hx]
  have hr : L.restrict hstable=LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hfix x.val x.prop)
  have hq : H.mapQ H L hstable = LinearMap.id-quotientOfFixed A H hA := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := H.mkQ_surjective y
    change H.mkQ (L x) = H.mkQ x-H.mkQ (A x)
    have hz : H.mkQ (P x)=0 := (Submodule.Quotient.mk_eq_zero _).mpr (hPmem x)
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,
      map_sub,hA _ (hPmem x),hz,sub_zero]
  change L.det=_
  rw [LinearMap.det_eq_det_mul_det H L hstable,hr,hq,LinearMap.det_id,one_mul]

end Projection

private theorem detPolynomial_fixed_quotient (A : End F V) (H : Submodule F V)
    (h : ∀ x ∈ H, A x = x) :
    detPolynomial A = (1 - X)^Module.finrank F H * detPolynomial (quotientOfFixed A H h) := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,
    eval_detPolynomial,eval_detPolynomial]
  let L := LinearMap.id - z • A
  have hstable : H ≤ H.comap L := by
    intro x hx
    change x - z • A x ∈ H
    rw [h x hx]
    exact H.sub_mem hx (H.smul_mem z hx)
  have hr : L.restrict hstable = (1-z) • (LinearMap.id : End F H) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val - z • A x.val = (1-z) • x.val
    rw [h _ x.prop,sub_smul,one_smul]
  have hq : H.mapQ H L hstable = LinearMap.id - z • quotientOfFixed A H h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := H.mkQ_surjective x
    simp only [LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.smul_apply,quotientOfFixed]
    rfl
  change L.det = _
  rw [LinearMap.det_eq_det_mul_det H L hstable,hr,hq,LinearMap.det_smul,LinearMap.det_id,mul_one]

omit [Infinite F] in
private theorem one_sub_X_pow (d : ℕ) :
    (1 : Polynomial F) - X^d = (1-X) * ∑ i ∈ Finset.range d, X^i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Finset.sum_range_succ,mul_add,← ih]
    ring

/-- Removing the fixed directions from an identity of cyclic determinant
polynomials contributes exactly the cyclic degree to the power of the
fixed-subspace dimension. The equality is for the actual quotient
endomorphisms and has no semisimplicity assumption. -/
theorem det_quotient_cyclic_degree (A : End F V) (D : End F W)
    (H : Submodule F V) (K : Submodule F W) (hA : ∀ x ∈ H, A x=x) (hD : ∀ x ∈ K, D x=x)
    (hdim : Module.finrank F H = Module.finrank F K) (d : ℕ)
    (hdet : ∀ z : F, (LinearMap.id-z • A).det = (LinearMap.id-z^d • D).det) :
    (LinearMap.id - quotientOfFixed A H hA).det =
      (d : F)^Module.finrank F H * (LinearMap.id - quotientOfFixed D K hD).det := by
  have hp : detPolynomial A = (detPolynomial D).comp (X^d) := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,eval_detPolynomial,eval_detPolynomial]
    exact hdet z
  rw [detPolynomial_fixed_quotient A H hA,detPolynomial_fixed_quotient D K hD,← hdim,
    Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,Polynomial.one_comp,Polynomial.X_comp,
    one_sub_X_pow,mul_pow,mul_assoc] at hp
  have hne : ((1 : Polynomial F)-X)^Module.finrank F H ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (by intro h; have := congrArg (fun p : Polynomial F => p.eval 0) h; simp at this))
  have hc := mul_left_cancel₀ hne hp
  have he := congrArg (Polynomial.eval (1:F)) hc
  simp only [eval_detPolynomial,one_smul,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_finsetSum,Polynomial.eval_X,one_pow,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Polynomial.eval_comp,mul_one] at he
  simpa using he

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
