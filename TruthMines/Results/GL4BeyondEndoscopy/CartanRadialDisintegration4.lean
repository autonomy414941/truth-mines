-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCartanShell4
public import TruthMines.Results.GL4BeyondEndoscopy.RealComplexBlockOrbit4

/-! # Removing actual positive radial coordinates from a Cartan orbit

The reference shell is calibrated by the original quotient measure.
Only radial variables are removed; all genuine compact orientations stay
in the parametrization. The cyclic-chart exceptional set is removed by
actual ambient Haar nullity and the given disintegration identity. -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {Y R : Type*} [MeasurableSpace Y] [MeasurableSpace R]

private theorem radialRegularAE4 (H : Subgroup RealGL4)
    (D : Set RealGL4) (hD : MeasurableSet D)
    (hfull : ∀ᵐ g ∂realGLWeighted 4,g∈D)
    (hstable : ∀ (u : H) (g : RealGL4),u.val*g∈D↔g∈D)
    (ψ : Y→RealGL4) (hψ : Measurable ψ) (t : R→H)
    (ν : Measure Y) (ρ : Measure R) (hρ : ρ univ≠0)
    (C : ℝ≥0∞) (hC : C≠0)
    (hfac : ∀ F : RealGL4→ℝ≥0∞,Measurable F →
      (∫⁻ g,F g ∂realGLWeighted 4)=C*(∫⁻ y,∫⁻ r,F ((t r).val*ψ y) ∂ρ ∂ν)) :
    ∀ᵐ y ∂ν,ψ y∈D := by
  let F : RealGL4→ℝ≥0∞ := Dᶜ.indicator (fun _=>1)
  have hF : Measurable F := measurable_const.indicator hD.compl
  have hzero : (∫⁻ g,F g ∂realGLWeighted 4)=0 := by
    rw [lintegral_eq_zero_iff' hF.aemeasurable]
    filter_upwards [hfull] with g hg
    exact indicator_of_notMem (by simpa using hg) _
  rw [hfac F hF] at hzero
  have hzero' := (mul_eq_zero.mp hzero).resolve_left hC
  have hpoint (y : Y) : (∫⁻ r,F ((t r).val*ψ y) ∂ρ)=
      if ψ y∈D then 0 else ρ univ := by
    by_cases hy : ψ y∈D
    · simp only [hy,ite_true]
      have he : ∀ r,F ((t r).val*ψ y)=0 := fun r=>indicator_of_notMem
        (by have hh := (hstable (t r) (ψ y)).mpr hy; simpa using hh) _
      simp_rw [he,lintegral_zero]
    · simp only [hy,ite_false]
      have he : ∀ r,F ((t r).val*ψ y)=1 := fun r=>indicator_of_mem
        (by have hh := mt (hstable (t r) (ψ y)).mp hy; simpa using hh) _
      simp_rw [he,lintegral_const,one_mul]
  simp_rw [hpoint] at hzero'
  have hm : Measurable (fun y=>if ψ y∈D then (0:ℝ≥0∞) else ρ univ) :=
    Measurable.ite (hψ hD) measurable_const measurable_const
  have hae := (lintegral_eq_zero_iff' hm.aemeasurable).mp hzero'
  filter_upwards [hae] with y hy
  by_contra hn
  rw [ite_eq_right hn] at hy
  exact hρ hy

/-- Genuine nonnegative quotient integration by a radial/free-variable
factorization. The shell mass and the original ambient measure determine
the constant, even when the radial variables cover only the positive part. -/
theorem realCartan_radial_lintegral4 (H : Subgroup RealGL4)
    (hH : IsClosed (H:Set RealGL4)) (hComm : ∀ a b : H,a*b=b*a)
    (B : Set H) (hB : IsCompact B) (hBint : (interior B).Nonempty)
    (V : ℝ) (hV : 0<V)
    (D : Set RealGL4) (hD : MeasurableSet D)
    (hfull : ∀ᵐ g ∂realGLWeighted 4,g∈D)
    (hstable : ∀ (u : H) (g : RealGL4),u.val*g∈D↔g∈D)
    (χ : RealGL4→H) (hχ : Measurable χ)
    (heq : ∀ (u : H) (g : RealGL4),g∈D→χ (u.val*g)=u*χ g)
    (ψ : Y→RealGL4) (hψ : Measurable ψ) (t : R→H)
    (ν : Measure Y) (ρ : Measure R) (hρ : ρ univ≠0)
    (C W : ℝ≥0∞) (hC : C≠0)
    (hfac : ∀ F : RealGL4→ℝ≥0∞,Measurable F →
      (∫⁻ g,F g ∂realGLWeighted 4)=C*(∫⁻ y,∫⁻ r,F ((t r).val*ψ y) ∂ρ ∂ν))
    (hrad : ∀ u : H,MeasurableSet {r : R | t r*u∈B} ∧ ρ {r : R | t r*u∈B}=W)
    (F : RealGL4 ⧸ H→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q,F q ∂realQuotientMeasureAbelian4 H hH hComm B V)=
      ((ENNReal.ofReal V)⁻¹*C*W)*(∫⁻ y,F (inverseCoset H (ψ y)) ∂ν) := by
  let E := χ ⁻¹' B
  have hE : MeasurableSet E := hχ hB.measurableSet
  let G (g : RealGL4) := E.indicator (fun g=>F (inverseCoset H g)) g
  have hG : Measurable G := (hF.comp (measurable_inverseCoset H)).indicator hE
  rw [realQuotientMeasureAbelian4_eq_equivariantShell4 H hH hComm B hB hBint V hV D hD hfull hstable χ hχ heq,
    lintegral_smul_measure,smul_eq_mul,lintegral_map hF (measurable_inverseCoset H),
    ←lintegral_indicator hE]
  change (ENNReal.ofReal V)⁻¹*(∫⁻ g,G g ∂realGLWeighted 4)=_
  rw [hfac G hG]
  have hreg := radialRegularAE4 H D hD hfull hstable ψ hψ t ν ρ hρ C hC hfac
  have hinner : (fun y=>(∫⁻ r,G ((t r).val*ψ y) ∂ρ))=ᵐ[ν]
      (fun y=>W*F (inverseCoset H (ψ y))) := by
    filter_upwards [hreg] with y hy
    let A : Set R := {r | t r*χ (ψ y)∈B}
    have hA : MeasurableSet A := (hrad (χ (ψ y))).1
    have he (r : R) : G ((t r).val*ψ y)=A.indicator (fun _=>F (inverseCoset H (ψ y))) r := by
      have hm : (t r).val*ψ y∈E↔r∈A := by
        change χ ((t r).val*ψ y)∈B↔t r*χ (ψ y)∈B
        rw [heq (t r) (ψ y) hy]
      by_cases hr : r∈A
      · rw [show G ((t r).val*ψ y)=F (inverseCoset H ((t r).val*ψ y)) from indicator_of_mem (hm.mpr hr) _,
          inverseCoset_subgroup_mul,indicator_of_mem hr]
      · rw [show G ((t r).val*ψ y)=0 from indicator_of_notMem (mt hm.mp hr) _,indicator_of_notMem hr]
    simp_rw [he]
    rw [lintegral_indicator_const hA,(hrad (χ (ψ y))).2,mul_comm]
  rw [lintegral_congr_ae hinner]
  have hM : Measurable (fun y=>F (inverseCoset H (ψ y))) := hF.comp ((measurable_inverseCoset H).comp hψ)
  rw [lintegral_const_mul W hM]
  ac_rfl

end TruthMines.Results.GL4BeyondEndoscopy
