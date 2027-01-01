/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Coeff

/-! # The affine modification adjoining one fraction along a regular equation -/

open Polynomial
open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] (t x : R)
local notation "J" => (Ideal.span (singleton t : Set R))
local notation "σ" => Ideal.Quotient.mk J
local notation "L" => (Polynomial.C t * Polynomial.X - Polynomial.C x)
local notation "Q" => AdjoinRoot L

private theorem regular_C {A : Type*} [CommRing A] (a : A) (h : IsRegular a) :
    IsLeftRegular (Polynomial.C a) := by
  intro p q e
  ext n
  apply h.left
  simpa only [Polynomial.coeff_C_mul] using congrArg (fun z : A[X] ↦ z.coeff n) e

theorem modification_saturated (ht : IsRegular t) (hx : IsRegular (σ x)) (p : R[X]) :
    L ∣ Polynomial.C t * p → L ∣ p := by
  rintro ⟨q,hq⟩
  have zt : σ t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
  have e := congrArg (Polynomial.map σ) hq
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,zt,
    map_zero,zero_mul,zero_sub,neg_mul,zero_eq_neg] at e
  have zq : q.map σ = 0 := (regular_C (σ x) hx) (by simpa only [mul_zero] using e)
  have hq' : Polynomial.C t ∣ q := (Polynomial.C_dvd_iff_dvd_coeff t q).mpr fun n ↦ by
    have ec := congrArg (fun z : (R ⧸ J)[X] ↦ z.coeff n) zq
    rw [Polynomial.coeff_map,Polynomial.coeff_zero] at ec
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ec)
  obtain ⟨q',rfl⟩ := hq'
  refine ⟨q',regular_C t ht ?_⟩
  exact hq.trans (by ring)

theorem modification_regular_parameter (ht : IsRegular t) (hx : IsRegular (σ x)) :
    IsLeftRegular (AdjoinRoot.of L t) := by
  intro p q hpq
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective p
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective q
  apply (AdjoinRoot.mk_eq_mk).mpr
  apply modification_saturated t x ht hx
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_mul,AdjoinRoot.mk_C,map_sub,mul_sub,sub_eq_zero]
  exact hpq

theorem modification_equation : AdjoinRoot.of L t * AdjoinRoot.root L = AdjoinRoot.of L x := by
  have e := AdjoinRoot.mk_self (f := L)
  change AdjoinRoot.mk L L = 0 at e
  simpa only [map_sub,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X,sub_eq_zero] using e

/-- Clearing only powers of the parameter expresses any element of the affine modification
as a scalar. This uses the genuine linear equation tY=x even when t is not a unit. -/
theorem modification_clear (z : Q) :
    ∃ n : ℕ, ∃ c : R, (AdjoinRoot.of L t)^n * z = AdjoinRoot.of L c := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n,c,hc⟩ := hp
    obtain ⟨m,d,hd⟩ := hq
    refine ⟨n+m,t^m*c+t^n*d,?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,← hc,← hd,pow_add]
    ring
  | monomial n c =>
    refine ⟨n,c*x^n,?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,
      map_mul,map_pow,← modification_equation t x,mul_pow]
    ring

/-- Any faithful ambient realization of the equation is faithful on the whole modification,
provided t is regular and x stays regular modulo t. -/
theorem modification_map_injective {B : Type*} [CommRing B] (ht : IsRegular t)
    (hx : IsRegular (σ x)) (f : Q →+* B) (h : Function.Injective (f.comp (AdjoinRoot.of L))) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro z hz
  obtain ⟨n,c,hc⟩ := modification_clear t x z
  have ec : c = 0 := h (by
    change f (AdjoinRoot.of L c) = f (AdjoinRoot.of L 0)
    rw [← hc,map_mul,hz,mul_zero,map_zero,map_zero])
  rw [ec,map_zero] at hc
  exact (modification_regular_parameter t x ht hx).pow n (by simpa only [mul_zero] using hc)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
