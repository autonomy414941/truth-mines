/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.STransform
public import TruthMines.Core.Probability.FreeProbability.RootMomentSeries
public import TruthMines.Core.Probability.FreeProbability.AdditiveCumulants

/-! # Canonical formal Cauchy inverse and R-transform additivity

Voiculescu's R-transform (Speicher, Free Probability Theory and Random
Matrices, Theorem 3.7), including its exact cumulant coefficients and
the relation to the S-transform. All transforms are native formal power
series, with no analytic or tracial assumptions.-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability.RTransform
open STransform RootBlock
variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*}

/-- The Cauchy transform in reciprocal coordinate, (G_a(1/z)). -/
def reciprocalCauchy (φ : A→ₗ[ℂ] ℂ) (a : A) : ℂ⟦X⟧ := X*powerMoments φ a

theorem reciprocalCauchy_const (φ : A→ₗ[ℂ] ℂ) (a : A) :
    (reciprocalCauchy φ a).constantCoeff=0 := by simp [reciprocalCauchy]

theorem powerMoments_const (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (powerMoments φ a).constantCoeff=1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,powerMoments_coeff,pow_zero,hφ]

theorem reciprocalCauchy_linear (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    PowerSeries.coeff 1 (reciprocalCauchy φ a)=1 := by
  rw [reciprocalCauchy,show (1:ℕ)=0+1 by rfl,PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,powerMoments_const φ hφ]

def cauchyInverse (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) : ℂ⟦X⟧ :=
  (reciprocalCauchy φ a).substInvOfIsUnit (by rw [reciprocalCauchy_linear φ hφ]; exact isUnit_one)

theorem cauchyInverse_const (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (cauchyInverse φ hφ a).constantCoeff=0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit ..

theorem cauchyInverse_linear (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    PowerSeries.coeff 1 (cauchyInverse φ hφ a)=1 := by
  rw [cauchyInverse,PowerSeries.coeff_one_substInvOfIsUnit]
  have hu : (by rw [reciprocalCauchy_linear φ hφ]; exact isUnit_one : IsUnit (PowerSeries.coeff 1 (reciprocalCauchy φ a))).unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec,reciprocalCauchy_linear φ hφ]
    rfl
  rw [hu]
  simp

theorem cauchyInverse_right (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (reciprocalCauchy φ a).subst (cauchyInverse φ hφ a)=X :=
  PowerSeries.subst_substInvOfIsUnit_right _ (reciprocalCauchy_const φ a) _

theorem cauchyInverse_left (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (cauchyInverse φ hφ a).subst (reciprocalCauchy φ a)=X :=
  PowerSeries.subst_substInvOfIsUnit_left _ (reciprocalCauchy_const φ a) _

def inverseSlope (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) : ℂ⟦X⟧ :=
  seriesShift (cauchyInverse φ hφ a)

theorem inverseSlope_const (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (inverseSlope φ hφ a).constantCoeff=1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [inverseSlope,seriesShift,PowerSeries.coeff_mk]
  exact cauchyInverse_linear φ hφ a

theorem X_mul_inverseSlope (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    X*inverseSlope φ hφ a=cauchyInverse φ hφ a :=
  X_mul_shift _ (cauchyInverse_const φ hφ a)

def reciprocalSlope (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) : ℂ⟦X⟧ :=
  (inverseSlope φ hφ a).invOfUnit 1

theorem reciprocalSlope_const (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (reciprocalSlope φ hφ a).constantCoeff=1 := by simp [reciprocalSlope]

theorem inverseSlope_mul_reciprocalSlope (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    inverseSlope φ hφ a*reciprocalSlope φ hφ a=1 :=
  PowerSeries.mul_invOfUnit _ _ (by simpa using inverseSlope_const φ hφ a)

/-- The usual R-transform (R_a) determined by the formal inverse
(K_a(z)=z^{-1}+R_a(z)) of the Cauchy transform. -/
def rTransform (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) : ℂ⟦X⟧ :=
  seriesShift (reciprocalSlope φ hφ a-1)

/-- Native formal inverse identity with the pole removed. -/
theorem cauchyInverse_mul_regular (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    cauchyInverse φ hφ a*(1+X*rTransform φ hφ a)=X := by
  have he : X*rTransform φ hφ a=reciprocalSlope φ hφ a-1 :=
    X_mul_shift _ (by rw [map_sub,reciprocalSlope_const,map_one,sub_self])
  rw [he,show 1+(reciprocalSlope φ hφ a-1)=reciprocalSlope φ hφ a by abel,
    ← X_mul_inverseSlope φ hφ a,mul_assoc,inverseSlope_mul_reciprocalSlope,mul_one]

theorem X_mul_rTransform (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    X*rTransform φ hφ a=reciprocalSlope φ hφ a-1 :=
  X_mul_shift _ (by rw [map_sub,reciprocalSlope_const,map_one,sub_self])

/-- The canonical formal moment/R equation, with positive-degree cumulant convention. -/
theorem rTransform_moment_equation (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (X*rTransform φ hφ a).subst (reciprocalCauchy φ a)=momentSeries φ a := by
  let F := reciprocalCauchy φ a
  let L := inverseSlope φ hφ a
  let K := reciprocalSlope φ hφ a
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero' (reciprocalCauchy_const φ a)
  have h1 : F*L.subst F=X := by
    have h := cauchyInverse_left φ hφ a
    rw [← X_mul_inverseSlope φ hφ a,PowerSeries.subst_mul hF,PowerSeries.subst_X hF] at h
    exact h
  have h2 : powerMoments φ a*L.subst F=1 := by
    apply PowerSeries.X_mul_cancel
    rw [← mul_assoc,mul_one]
    exact h1
  have h3 : L.subst F*K.subst F=1 := by
    rw [← PowerSeries.subst_mul hF]
    change (inverseSlope φ hφ a*reciprocalSlope φ hφ a).subst F=1
    rw [inverseSlope_mul_reciprocalSlope]
    rw [← PowerSeries.coe_substAlgHom hF,map_one]
  have h4 : K.subst F=powerMoments φ a := by
    calc
      _ = 1*K.subst F := (one_mul _).symm
      _ = _ := by rw [← h2,mul_assoc,h3,mul_one]
  rw [X_mul_rTransform,PowerSeries.subst_sub hF]
  have h5 : (1:ℂ⟦X⟧).subst F=1 := by rw [← PowerSeries.coe_substAlgHom hF,map_one]
  rw [h5]
  exact congrArg (·-1) h4


private theorem subst_comp_complex (F t p : ℂ⟦X⟧) (hF : PowerSeries.HasSubst F)
    (ht : PowerSeries.HasSubst t) : PowerSeries.subst t (PowerSeries.subst F p)=PowerSeries.subst (PowerSeries.subst t F) p :=
  PowerSeries.subst_comp_subst_apply hF ht p

private theorem subst_cancel_right (F t p q : ℂ⟦X⟧) (hF : PowerSeries.HasSubst F)
    (ht : PowerSeries.HasSubst t) (hFt : F.subst t=X) (he : p.subst F=q.subst F) : p=q := by
  have h := congrArg (fun s:ℂ⟦X⟧=>s.subst t) he
  change PowerSeries.subst t (PowerSeries.subst F p)=PowerSeries.subst t (PowerSeries.subst F q) at h
  rw [subst_comp_complex F t p hF ht,subst_comp_complex F t q hF ht,hFt,
    PowerSeries.X_subst,PowerSeries.X_subst] at h
  exact h

/-- Exact comparison of the canonical inverse-Cauchy transform with
the previously defined cumulants on noncrossing partitions. -/
theorem X_mul_rTransform_eq_cumulantSeries (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    X*rTransform φ hφ a=cumulantSeries φ a := by
  let F := reciprocalCauchy φ a
  let t := cauchyInverse φ hφ a
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero' (reciprocalCauchy_const φ a)
  have ht := PowerSeries.HasSubst.of_constantCoeff_zero' (cauchyInverse_const φ hφ a)
  have h₁ : (X*rTransform φ hφ a).subst F=momentSeries φ a :=
    rTransform_moment_equation φ hφ a
  have h₂ : (cumulantSeries φ a).subst F=momentSeries φ a :=
    cumulantSeries_moment_equation φ hφ a
  exact subst_cancel_right F t (X*rTransform φ hφ a) (cumulantSeries φ a)
    hF ht (cauchyInverse_right φ hφ a) (h₁.trans h₂.symm)

/-- Coefficients of the R-transform are exactly the scalar free
cumulants of the next order, not a second cumulant definition. -/
theorem rTransform_coeff (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (n : ℕ) :
    PowerSeries.coeff n (rTransform φ hφ a)=scalarCumulant φ a (n+1) := by
  have h := congrArg (PowerSeries.coeff (n+1)) (X_mul_rTransform_eq_cumulantSeries φ hφ a)
  rw [PowerSeries.coeff_succ_X_mul,cumulantSeries_coeff,ite_eq_right (Nat.succ_ne_zero n)] at h
  exact h

theorem rTransform_constant (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (rTransform φ hφ a).constantCoeff=φ a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,rTransform_coeff,scalarCumulant,
    show (univ : Finset (Fin 1))={0} by ext i; simp]
  exact freeCum_singleton φ (fun _ : Fin 1=>a) 0

/-- The R-transform of a sum of freely independent elements is the sum
of their canonical formal R-transforms (Voiculescu). -/
theorem rTransform_add (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S) (i j : ι) (hij : i≠j)
    (a b : A) (ha : a∈S i) (hb : b∈S j) :
    rTransform φ hφ (a+b)=rTransform φ hφ a+rTransform φ hφ b := by
  ext n
  simp only [map_add,rTransform_coeff,scalarCumulant]
  exact freeCum_add_free φ hφ S hF hij a b ha hb (n+1) (Nat.succ_pos n)

/-- The Cauchy/R functional equation in unshifted moment coordinates. -/
theorem reciprocalCauchy_mul_rTransform (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    reciprocalCauchy φ a*(rTransform φ hφ a).subst (reciprocalCauchy φ a)=momentSeries φ a := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero' (reciprocalCauchy_const φ a)
  have h := rTransform_moment_equation φ hφ a
  rw [PowerSeries.subst_mul hF,PowerSeries.subst_X hF] at h
  exact h

/-- The classical relation: positive-order cumulant series and z times
the S-transform are mutual composition inverses for nonzero first moment. -/
theorem rTransform_sTransform_inverse (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    (X*rTransform φ hφ a).subst (X*sTransform φ a ha)=X ∧
      (X*sTransform φ a ha).subst (X*rTransform φ hφ a)=X := by
  let F := reciprocalCauchy φ a
  let t := momentInverse φ a ha
  let r := X*rTransform φ hφ a
  let z := X*sTransform φ a ha
  have ht := PowerSeries.HasSubst.of_constantCoeff_zero' (momentInverse_const φ hφ a ha)
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero' (reciprocalCauchy_const φ a)
  have hz0 : z.constantCoeff=0 := by simp [z]
  have hr0 : r.constantCoeff=0 := by simp [r]
  have hzt : F.subst t=z := by
    have hM : (powerMoments φ a).subst t=1+X :=
      (seriesState_resolvent φ a t (momentInverse_const φ hφ a ha)).symm.trans
        (seriesState_resolvent_inverse φ hφ a ha)
    change (X*powerMoments φ a).subst t=X*sTransform φ a ha
    rw [PowerSeries.subst_mul ht,PowerSeries.subst_X ht,hM,sTransform_X_mul φ hφ a ha]
    exact mul_comm _ _
  have h₁ : r.subst z=X := by
    calc
      _ = r.subst (F.subst t) := congrArg (fun q:ℂ⟦X⟧=>r.subst q) hzt.symm
      _ = PowerSeries.subst t (PowerSeries.subst F r) := (subst_comp_complex F t r hF ht).symm
      _ = (momentSeries φ a).subst t :=
        congrArg (fun q:ℂ⟦X⟧=>q.subst t) (rTransform_moment_equation φ hφ a)
      _ = X := momentInverse_spec φ hφ a ha
  have hunit : IsUnit (PowerSeries.coeff 1 r) := by
    change IsUnit (PowerSeries.coeff (0+1) (X*rTransform φ hφ a))
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply,rTransform_constant]
    exact isUnit_iff_ne_zero.mpr ha
  have hzinv : z=r.substInvOfIsUnit hunit :=
    PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ hr0 hunit
      (PowerSeries.HasSubst.of_constantCoeff_zero' hz0) h₁
  refine ⟨h₁,?_⟩
  change z.subst r=X
  rw [hzinv]
  exact PowerSeries.subst_substInvOfIsUnit_left _ hr0 hunit

end TruthMines.Core.Probability.FreeProbability.RTransform
