/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MirrorMatrix
public import TruthMines.Results.TripleProductBasic.NormLayers

/-!
# Invariance of the section measure under the sign change
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

attribute [local instance] countableT radial_sigmaFinite free_sigma flag_sigmaFinite

private lemma mirror_haar :
    MeasurePreserving (fun k => negative v * k)
      ((finitePlaceSphericalHaar 3 v).restrict (finitePlaceIntegralSubgroup 3 v))
      ((finitePlaceSphericalHaar 3 v).restrict (finitePlaceIntegralSubgroup 3 v)) := by
  have h := (measurePreserving_mul_left (finitePlaceSphericalHaar 3 v) (negative v)).restrict_preimage
    (finitePlaceIntegralSubgroup_isOpen 3 v).measurableSet
  have he : (fun g => negative v * g) ⁻¹'
      (finitePlaceIntegralSubgroup 3 v : Set (FinitePlaceGL 3 v)) =
      (finitePlaceIntegralSubgroup 3 v : Set (FinitePlaceGL 3 v)) := by
    ext k
    exact Subgroup.mul_mem_cancel_left _ (negative_mem v)
  rwa [he] at h

private lemma mirror_radial :
    MeasurePreserving (fun k => negative v * k) (radialMeasure v 3) (radialMeasure v 3) := by
  have hm : Measurable (fun k => negative v * k) := measurable_const_mul _
  refine ⟨hm,?_⟩
  rw [radialMeasure,Measure.map_sum hm.aemeasurable]
  refine congrArg Measure.sum (funext fun m => ?_)
  have ha : Measurable (fun k => iwasawaDiagonal v m * k) := measurable_const_mul _
  have he : (fun k => negative v * k) ∘ (fun k => iwasawaDiagonal v m * k) =
      (fun k => iwasawaDiagonal v m * k) ∘ (fun k => negative v * k) := by
    funext g
    rw [Function.comp_apply,Function.comp_apply,← mul_assoc,negative_commutes,mul_assoc]
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm ha,he,← Measure.map_map ha hm,
    (mirror_haar v).map_eq]

public lemma mirror_flag :
    MeasurePreserving (fun g => mirror v * g) (flagMeasure v) (flagMeasure v) := by
  have h := (project_three (fun _ => mirror_radial v)).prod
    (MeasurePreserving.id ((Measure.pi fun _ : B => radialMeasure v 2).prod
      (Measure.count (α := Multiplicative ℤ))))
  have he : (fun g => mirror v * g) =
      Prod.map (fun a : Groups v => fun i => negative v * a i) id := by
    funext g
    exact Prod.ext rfl (one_mul _)
  rw [he]
  exact h

@[expose] public def mirrorPoint (c : Coordinates v) : Coordinates v := (mirror v * c.1,c.2)

public lemma mirror_point :
    MeasurePreserving (mirrorPoint v) (density v) (density v) :=
  (mirror_flag v).prod (MeasurePreserving.id (freeMeasure v))

end Fourier

end TruthMines.Results.TripleProductBasic
