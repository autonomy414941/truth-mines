/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Standard affine charts of projective space over a commutative ring

On the standard open where the `i`-th coordinate is invertible, the homogeneous
degree-zero localization is the polynomial ring in the remaining coordinates.
The equivalence sends actual coordinate ratios to the corresponding variables.
The coefficient ring is not required to be reduced or a domain. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

universe u v
variable {ι : Type v} [DecidableEq ι] (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev homogeneous (ι : Type v) := MvPolynomial.homogeneousSubmodule ι R
abbrev chart (i : ι) := Away (homogeneous R ι) (MvPolynomial.X i)
abbrev chartRing (i : ι) := MvPolynomial {j : ι // j ≠ i} R

/-- Substitution of `1` for the distinguished coordinate. -/
def evaluateChart (i : ι) : MvPolynomial ι R →+* chartRing R i :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j ↦ if h : j = i then 1 else MvPolynomial.X ⟨j,h⟩)

@[simp] theorem evaluateChart_self (i : ι) :
    evaluateChart R i (MvPolynomial.X i) = 1 := by simp [evaluateChart]

@[simp] theorem evaluateChart_other (i : ι) (j : {j : ι // j ≠ i}) :
    evaluateChart R i (MvPolynomial.X j.val) = MvPolynomial.X j := by
  simp [evaluateChart,j.property]

/-- Dehomogenization of the actual degree-zero localized coordinate ring. -/
def dehomogenize (i : ι) : chart R i →+* chartRing R i :=
  (IsLocalization.Away.lift (MvPolynomial.X i : MvPolynomial ι R)
    (S := Localization.Away (MvPolynomial.X i : MvPolynomial ι R)) (g := evaluateChart R i) (by simp)).comp
    (algebraMap _ _)

theorem dehomogenize_mk (i : ι) (n : ℕ) (p : MvPolynomial ι R)
    (hp : p ∈ homogeneous R ι (n • 1)) :
    dehomogenize R i (Away.mk _ (MvPolynomial.isHomogeneous_X R i) n p hp) =
      evaluateChart R i p := by
  let x := (MvPolynomial.X i : MvPolynomial ι R)
  let L := Localization.Away x
  let F : L →+* chartRing R i := IsLocalization.Away.lift x (g := evaluateChart R i) (by simp [x])
  let v : Submonoid.powers x := ⟨x^n,⟨n,rfl⟩⟩
  change F (Localization.mk p v) = _
  have h := congrArg F (IsLocalization.mk'_spec L p v)
  rw [map_mul] at h
  have hden : F (algebraMap (MvPolynomial ι R) L v) = 1 := by
    change IsLocalization.Away.lift x _ (algebraMap _ L (x^n)) = _
    rw [IsLocalization.Away.lift_eq,map_pow, evaluateChart_self, one_pow]
  rw [hden,mul_one] at h
  simpa only [Localization.mk_eq_mk',F,IsLocalization.Away.lift_eq] using h

omit [DecidableEq ι] in
private theorem homogeneous_scale [Fintype ι] {S : Type*} [CommRing S]
    (g : R →+* S) (v : ι → S) (r : S) (p : MvPolynomial ι R) (n : ℕ)
    (hp : p.IsHomogeneous n) : p.eval₂ g (fun j ↦ r * v j) = r^n * p.eval₂ g v := by
  classical
  rw [MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : d.degree = n := by_contra fun h ↦ (MvPolynomial.mem_support_iff.mp hd) (hp.coeff_eq_zero h)
  have hd' : ∑ j, d j = n := (Finsupp.degree_eq_sum d).symm.trans hdeg
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hd']
  ring

private theorem evaluateChart_detects [Fintype ι] (i : ι) (p : MvPolynomial ι R) (n : ℕ)
    (hp : p.IsHomogeneous n) (hz : evaluateChart R i p = 0) : p = 0 := by
  let x := (MvPolynomial.X i : MvPolynomial ι R)
  let L := Localization.Away x
  let a := algebraMap (MvPolynomial ι R) L
  let inv : L := IsLocalization.Away.invSelf (S := L) x
  have hunit : a x * inv = 1 := IsLocalization.Away.mul_invSelf x
  let g : R →+* L := a.comp MvPolynomial.C
  let v : ι → L := fun j ↦ a (MvPolynomial.X j) * inv
  let e : chartRing R i →+* L := MvPolynomial.eval₂Hom g (fun j ↦ v j.val)
  have hf : e.comp (evaluateChart R i) = MvPolynomial.eval₂Hom g v := by
    apply MvPolynomial.ringHom_ext
    · intro t; simp [e,evaluateChart]
    · intro j
      by_cases h : j = i
      · subst j; simp [e,evaluateChart,v,x,a,inv]
      · simp [e,evaluateChart,h]
  have h0 : p.eval₂ g v = 0 := by
    change (MvPolynomial.eval₂Hom g v) p = 0
    rw [← hf,RingHom.comp_apply,hz,map_zero]
  have ha : a = MvPolynomial.eval₂Hom g (fun j ↦ a (MvPolynomial.X j)) := by
    apply MvPolynomial.ringHom_ext <;> intro t <;> simp [g]
  have hscale (j : ι) : a (MvPolynomial.X j) = a x * v j := by
    change a (MvPolynomial.X j) = a x * (a (MvPolynomial.X j) * inv)
    rw [mul_left_comm,hunit,mul_one]
  have hreg : Function.Injective a := by
    apply (IsLocalization.injective_iff_isRegular (Submonoid.powers x) (S := L)).2
    rintro ⟨_,t,rfl⟩
    exact MvPolynomial.isRegular_X_pow _
  apply hreg
  rw [map_zero,ha]
  change p.eval₂ g (fun j ↦ a (MvPolynomial.X j)) = 0
  simp_rw [hscale]
  rw [homogeneous_scale R g v (a x) p n hp,h0,mul_zero]

theorem dehomogenize_bijective [Fintype ι] (i : ι) : Function.Bijective (dehomogenize R i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective _ (MvPolynomial.isHomogeneous_X R i) w
    rw [dehomogenize_mk] at hw
    apply HomogeneousLocalization.mk_eq_zero_of_num
    exact Subtype.ext (evaluateChart_detects R i p (n • 1) hp hw)
  · intro p
    change p ∈ (dehomogenize R i).range
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨Away.mk _ (MvPolynomial.isHomogeneous_X R i) 0 (MvPolynomial.C a) (by simp),?_⟩
      rw [dehomogenize_mk]; simp [evaluateChart]
    | add p q hp hq => exact add_mem hp hq
    | mul_X p j hp =>
      apply mul_mem hp
      refine ⟨Away.mk _ (MvPolynomial.isHomogeneous_X R i) 1 (MvPolynomial.X j.val)
        (by simpa using MvPolynomial.isHomogeneous_X R j.val),?_⟩
      exact (dehomogenize_mk R i 1 _ _).trans (evaluateChart_other R i j)

/-- The coordinate ring of the standard affine open of the genuine projective scheme. -/
def chartEquiv [Fintype ι] (i : ι) : chart R i ≃+* chartRing R i :=
  RingEquiv.ofBijective _ (dehomogenize_bijective R i)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
