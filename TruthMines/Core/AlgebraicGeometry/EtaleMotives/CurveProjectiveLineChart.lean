/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Two affine charts of the actual projective line
The scheme is the Proj of the ordinary graded binary polynomial ring.
On the chart indexed by b, dehomogenization sets that coordinate to one
and sends the other coordinate to the affine parameter. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped Polynomial

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine

universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Binary := MvPolynomial Bool K
abbrev grading := MvPolynomial.homogeneousSubmodule Bool K
abbrev variableAt (b : Bool) : Binary K := MvPolynomial.X b
abbrev Chart (b : Bool) := Away (grading K) (variableAt K b)

/-- Constants in the degree-zero ring of the ordinary graded polynomial algebra. -/
def scalarZero : K →+* (grading K 0) where
  toFun a := ⟨MvPolynomial.C a,MvPolynomial.isHomogeneous_C Bool a⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' a b := Subtype.ext (map_add _ a b)
  map_mul' a b := Subtype.ext (map_mul _ a b)

theorem scalarZero_bijective : Function.Bijective (scalarZero K) := by
  refine ⟨fun a b h ↦ MvPolynomial.C_injective Bool K (congrArg Subtype.val h),?_⟩
  intro p
  refine ⟨p.1.coeff 0,Subtype.ext ?_⟩
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous Bool).mpr p.prop)).symm

/-- The quotient of the two homogeneous coordinates as an actual regular
function on the chart where its denominator is invertible. -/
def coord (b : Bool) : Chart K b :=
  Away.mk (grading K) (MvPolynomial.isHomogeneous_X K b) 1
    (variableAt K (!b)) (by simpa using MvPolynomial.isHomogeneous_X K (!b))

def binaryEval (b : Bool) : Binary K →+* K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ if i = b then 1 else Polynomial.X)

@[simp] theorem binaryEval_den (b : Bool) : binaryEval K b (variableAt K b) = 1 := by
  simp [binaryEval]

@[simp] theorem binaryEval_other (b : Bool) : binaryEval K b (variableAt K (!b)) = Polynomial.X := by
  cases b <;> simp [binaryEval]

/-- Dehomogenization on the genuine homogeneous localization. -/
def dehom (b : Bool) : Chart K b →+* K[X] :=
  (IsLocalization.Away.lift (variableAt K b) (S := Localization.Away (variableAt K b))
    (g := binaryEval K b) (by simp)).comp (algebraMap _ _)

private theorem dehom_mk (b : Bool) (n : ℕ) (a : Binary K) (ha : a ∈ grading K (n • 1)) :
    dehom K b (Away.mk (grading K) (MvPolynomial.isHomogeneous_X K b) n a ha) = binaryEval K b a := by
  let D := variableAt K b
  let L := Localization.Away D
  let F : L →+* K[X] := IsLocalization.Away.lift D (g := binaryEval K b) (by simp [D])
  let v : Submonoid.powers D := ⟨D^n,⟨n,rfl⟩⟩
  change F (Localization.mk a v) = _
  have h := congrArg F (IsLocalization.mk'_spec L a v)
  rw [map_mul] at h
  have hden : F (algebraMap (Binary K) L v) = 1 := by
    change IsLocalization.Away.lift D _ (algebraMap _ L (D^n)) = _
    rw [IsLocalization.Away.lift_eq,map_pow,binaryEval_den,one_pow]
  rw [hden,mul_one] at h
  simpa only [Localization.mk_eq_mk',F,IsLocalization.Away.lift_eq] using h

@[simp] theorem dehom_coord (b : Bool) : dehom K b (coord K b) = Polynomial.X := by
  rw [coord,dehom_mk,binaryEval_other]

private theorem homogeneous_scale {S : Type*} [CommRing S] (g : K →+* S)
    (v : Bool → S) (r : S) (p : Binary K) (n : ℕ) (hp : p.IsHomogeneous n) :
    p.eval₂ g (fun i ↦ r * v i) = r^n * p.eval₂ g v := by
  classical
  rw [MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : d.degree = n := by_contra fun h ↦ (MvPolynomial.mem_support_iff.mp hd) (hp.coeff_eq_zero h)
  have hd' : ∑ i, d i = n := (Finsupp.degree_eq_sum d).symm.trans hdeg
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hd']
  ring

/-- Evaluating a homogeneous polynomial at (1,T) detects whether it is zero,
over every base field including finite fields. This is a polynomial identity,
not an argument about rational points. -/
theorem binaryEval_detects_zero (b : Bool) (p : Binary K) (n : ℕ) (hp : p.IsHomogeneous n)
    (h : binaryEval K b p = 0) : p = 0 := by
  let F := FractionRing (Binary K)
  let a := algebraMap (Binary K) F
  let D := a (variableAt K b)
  let H := a (variableAt K (!b))
  let g : K →+* F := a.comp MvPolynomial.C
  let v : Bool → F := fun i ↦ if i = b then 1 else H / D
  have hd : D ≠ 0 := by simp [D,a]
  have he (i : Bool) : a (variableAt K i) = D * v i := by
    by_cases hi : i = b
    · subst i; simp [v,D]
    · have hi' : i = !b := by cases i <;> cases b <;> simp_all
      rw [hi']
      change H = D * (if (!b) = b then 1 else H / D)
      have hb : (!b) ≠ b := by cases b <;> decide
      simp [hb,mul_comm D _,div_mul_cancel₀ H hd]
  let e := Polynomial.eval₂RingHom g (H/D)
  have hf : e.comp (binaryEval K b) = MvPolynomial.eval₂Hom g v := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [e,binaryEval]
    · intro i
      by_cases hi : i = b <;> simp [e,binaryEval,v,hi]
  have h0 : p.eval₂ g v = 0 := by
    change (MvPolynomial.eval₂Hom g v) p = 0
    rw [← hf,RingHom.comp_apply,h,map_zero]
  have ha : a = MvPolynomial.eval₂Hom g (fun i ↦ a (variableAt K i)) := by
    apply MvPolynomial.ringHom_ext <;> intro t <;> simp [g]
  apply (IsFractionRing.injective (Binary K) F)
  change a p = a 0
  rw [map_zero,ha]
  change p.eval₂ g (fun i ↦ a (variableAt K i)) = 0
  simp_rw [he]
  rw [homogeneous_scale K g v D p n hp,h0,mul_zero]

/-- The chart coordinate ring identifies with the univariate polynomial
ring by dehomogenizing. This identification remembers the affine parameter. -/
theorem dehom_bijective (b : Bool) : Function.Bijective (dehom K b) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (grading K) (MvPolynomial.isHomogeneous_X K b) w
    rw [dehom_mk] at hw
    have hp0 := binaryEval_detects_zero K b p (n • 1) hp hw
    apply HomogeneousLocalization.mk_eq_zero_of_num
    exact Subtype.ext hp0
  · intro p
    have hC (a : K) : Polynomial.C a ∈ (dehom K b).range := by
      refine ⟨Away.mk (grading K) (MvPolynomial.isHomogeneous_X K b) 0 (MvPolynomial.C a)
        (by simp),?_⟩
      rw [dehom_mk]
      simp [binaryEval]
    have hX : Polynomial.X ∈ (dehom K b).range := ⟨coord K b,dehom_coord K b⟩
    change p ∈ (dehom K b).range
    induction p using Polynomial.induction_on' with
    | add a c ha hc => exact add_mem ha hc
    | monomial i a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact mul_mem (hC a) (pow_mem hX i)

def chartEquiv (b : Bool) : Chart K b ≃+* K[X] :=
  RingEquiv.ofBijective (dehom K b) (dehom_bijective K b)

@[simp] theorem chartEquiv_coord (b : Bool) : chartEquiv K b (coord K b) = Polynomial.X :=
  dehom_coord K b

@[simp] theorem chartEquiv_scalar (b : Bool) (a : K) :
    chartEquiv K b (fromZeroRingHom (grading K) _ (scalarZero K a)) = Polynomial.C a := by
  change dehom K b _ = _
  let h := MvPolynomial.isHomogeneous_X K b
  have he : fromZeroRingHom (grading K) _ (scalarZero K a) =
      Away.mk (grading K) h 0 (MvPolynomial.C a) (by simp) := by
    apply HomogeneousLocalization.val_injective
    apply congrArg (fun d : Submonoid.powers (variableAt K b) ↦ Localization.mk (MvPolynomial.C a) d)
    exact Subtype.ext (pow_zero _).symm
  rw [he,dehom_mk]
  simp [binaryEval]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
