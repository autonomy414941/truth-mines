/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.NonarchimedeanHaar.LocalChangeOfVariables
public import TruthMines.Core.MeasureTheory.NonarchimedeanHaar.ChartMeasureTransport
public import TruthMines.Core.MeasureTheory.NonarchimedeanHaar.CountableChartGlue
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Nonarchimedean Haar change of variables

Igusa, *An Introduction to the Theory of Local Zeta Functions*, §7.4,
Proposition 7.4.1: the local analytic Jacobian formula. The strict
Fréchet derivative version on a finite-dimensional ultrametric vector
space is strengthened here to an open-domain change of variables with
an arbitrary Haar normalization. The map need not be defined or
measurable away from the integration domain.
-/

@[expose] public section
noncomputable section

open Set Metric NumberField MeasureTheory MeasureTheory.Measure Filter
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal Classical

namespace TruthMines.Core.MeasureTheory.NonarchimedeanHaar

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace v.place.Completion X]
  [FiniteDimensional v.place.Completion X] [IsUltrametricDist X]
  [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [IsUltrametricDist X] [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- The determinant module of a continuous linear isomorphism is
strictly positive. -/
private theorem vectorJacobian_pos (e : X≃L[v.place.Completion] X) :
    0 < v.place.moduleCharacter (LinearMap.det e.toLinearEquiv.toLinearMap) := by
  have hn : LinearMap.det e.toLinearEquiv.toLinearMap≠0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr e.injective)
  exact v.place.moduleCharacter_pos (Units.mk0 _ hn)

/-- Change of variables on an arbitrary open domain of a native finite
local vector space. For an injective, strictly differentiable map with
invertible derivative and continuous derivative determinant, the
pushforward of Haar weighted by the determinant module is precisely
Haar restricted to the open image. -/
theorem vectorHaar_changeOfVariables (μ : Measure X) [μ.IsAddHaarMeasure]
    (D : Set X) (hD : IsOpen D) (f : X→X) (e : X→X≃L[v.place.Completion] X)
    (hstrict : ∀ x∈D, HasStrictFDerivAt f (e x).toContinuousLinearMap x)
    (hdet : ContinuousOn (fun x => LinearMap.det (e x).toLinearEquiv.toLinearMap) D)
    (hinj : InjOn f D) :
    IsOpen (f '' D) ∧
    (((μ.withDensity (fun x=>ENNReal.ofReal (v.place.moduleCharacter
      (LinearMap.det (e x).toLinearEquiv.toLinearMap)))).restrict D).map f) =
        μ.restrict (f '' D) := by
  let j (x : X) := LinearMap.det (e x).toLinearEquiv.toLinearMap
  let w (x : X) := ENNReal.ofReal (v.place.moduleCharacter (j x))
  let mw := μ.withDensity w
  have hchart (x : X) (hx : x∈D) : ∃ U : Set X, IsOpen U ∧ x∈U ∧ U⊆D ∧
      IsOpen (f '' U) ∧ InjOn f U ∧ ContinuousOn f U ∧
      ∀ S : Set X, MeasurableSet S → S⊆U →
        MeasurableSet (f '' S) ∧ (mw.restrict S).map f=μ.restrict (f '' S) := by
    have hj : 0 < ‖j x‖ := by
      apply norm_pos_iff.mpr
      intro he
      have hpos := vectorJacobian_pos v (e x)
      change 0 < v.place.moduleCharacter (j x) at hpos
      rw [he,map_zero] at hpos
      exact lt_irrefl _ hpos
    have hsphere : IsOpen (sphere (0:v.place.Completion) ‖j x‖) :=
      IsUltrametricDist.isOpen_sphere _ hj.ne'
    obtain ⟨W,hWo,hW⟩ := continuousOn_iff'.mp hdet _ hsphere
    have hxW : x∈W∩D := by
      rw [← hW]
      exact ⟨by simp [j],hx⟩
    obtain ⟨ε,hε,hεW⟩ := Metric.mem_nhds_iff.mp ((hWo.inter hD).mem_nhds hxW)
    obtain ⟨R,hR,hR'⟩ := local_vectorHaar_jacobian v μ (e x) (hstrict x hx)
    let r := min R (ε/2)
    have hr : 0<r := lt_min hR (half_pos hε)
    let U := closedBall x r
    have hU : IsOpen U := IsUltrametricDist.isOpen_closedBall _ hr.ne'
    have hUW : U⊆W∩D := (closedBall_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self hε))).trans hεW
    have hUD : U⊆D := hUW.trans inter_subset_right
    have hw (y : X) (hy : y∈U) : w y=w x := by
      have h' : y∈j ⁻¹' sphere 0 ‖j x‖∩D := by rw [hW]; exact hUW hy
      have he : ‖j y‖=‖j x‖ := by simpa only [mem_preimage,mem_sphere,dist_zero_right] using h'.1
      change ENNReal.ofReal (v.place.moduleCharacter (j y))=ENNReal.ofReal (v.place.moduleCharacter (j x))
      rw [Place.moduleCharacter_def,Place.moduleCharacter_def,he]
    obtain ⟨hY,hi,hcont,hm⟩ := hR' r hr (min_le_left _ _)
    let Y := f '' U
    have hb : BijOn f U Y := ⟨mapsTo_image _ _,hi,surjOn_image _ _⟩
    let c := compactChart f (isCompact_closedBall x r) hcont hb
    have hc (z : U) : (c z).val=f z.val := rfl
    have hcancel : w x * ENNReal.ofReal ((v.place.moduleCharacter (j x))⁻¹)=1 := by
      have hp := vectorJacobian_pos v (e x)
      change 0 < v.place.moduleCharacter (j x) at hp
      rw [show w x=ENNReal.ofReal (v.place.moduleCharacter (j x)) from rfl,
        ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one]
    have hM : μ.restrict Y=w x • (μ.restrict U).map f := by
      rw [hm,← mul_smul]
      change μ.restrict Y=(w x*ENNReal.ofReal ((v.place.moduleCharacter (j x))⁻¹)) • μ.restrict Y
      rw [hcancel,one_smul]
    refine ⟨U,hU,mem_closedBall_self hr.le,hUD,hY,hi,hcont,?_⟩
    intro S hS hSU
    have hmeas : mw.restrict S=w x • μ.restrict S := by
      rw [show mw=μ.withDensity w from rfl,restrict_withDensity hS,
        withDensity_congr_ae ((ae_restrict_mem hS).mono (fun y hy=>hw y (hSU hy))),withDensity_const]
    obtain ⟨himg,hmap⟩ := restrict_measureChart hU hY c f hc μ μ (w x) hM S hS hSU
    exact ⟨himg,by rw [hmeas,Measure.map_smul _ ((hcont.mono hSU).aemeasurable hS),← hmap]⟩
  have hOpen : IsOpen (f '' D) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨U,hU,hxU,hUD,hY,_⟩ := hchart x hx
    exact Filter.mem_of_superset (hY.mem_nhds (mem_image_of_mem _ hxU)) (image_mono hUD)
  let f' := D.piecewise f (fun _=>0)
  have heq : EqOn f' f D := fun x hx=>piecewise_eq_of_mem _ _ _ hx
  have hN (y : X) (hy : y∈f' '' D) : Nonempty ({x : X // x∈D ∧ f' x=y}≃Fin 1) := by
    obtain ⟨x,hx,hxy⟩ := hy
    let : Unique {z : X // z∈D ∧ f' z=y} := ⟨⟨⟨x,hx,hxy⟩⟩,fun z=>by
      apply Subtype.ext
      apply hinj z.prop.1 hx
      exact (heq z.prop.1).symm.trans (z.prop.2.trans (hxy.symm.trans (heq hx)))⟩
    exact ⟨Equiv.ofUnique _ _⟩
  obtain ⟨_,hm⟩ := finiteSheet_of_localCharts mw μ D (fun _=>D) (fun _=>D) f' (fun _=>f) 0
    (fun _=>Subset.rfl) (fun _=>hD.measurableSet) (by rw [iUnion_const]) (fun _=>heq)
    (fun x hx=>piecewise_eq_of_notMem _ _ _ hx)
    (fun i x hx=>by
      obtain ⟨U,hU,hxU,hUD,hY,hi,hcont,hmap⟩ := hchart x hx
      exact ⟨U,hU,hxU,hi,hcont,hmap⟩) 1 hN
  have hmap : (mw.restrict D).map f'=(mw.restrict D).map f :=
    Measure.map_congr ((ae_restrict_mem hD.measurableSet).mono heq)
  rw [hmap,heq.image_eq,Nat.cast_one,one_smul] at hm
  exact ⟨hOpen,hm⟩

end TruthMines.Core.MeasureTheory.NonarchimedeanHaar
