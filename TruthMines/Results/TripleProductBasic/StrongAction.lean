/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Generation

/-!
# Strong continuity from the smooth vectors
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

open Filter Topology

variable {v} {χ : Scale v} {R : Gamma v →* Operators χ} (hR : rightAction χ R)
include hR

private lemma smooth_label (a : Labels χ) :
    uniform (fun g => R g (label χ a)) := by
  apply (a.1.property.wave.smooth.shifted a.2).mono
  intro k hk g
  apply Subtype.ext
  rw [hR _ a.1.property a.2 _ rfl,hR _ a.1.property a.2 _ rfl]
  have h : shift v a.1.val (g*k*a.2) = shift v a.1.val (g*a.2) := by
    funext x
    simp only [shift,← mul_assoc]
    exact hk (x*g)
  rw [vector,vector,h]

private lemma smooth_span {x : sphericalPart χ}
    (hx : x ∈ Submodule.span ℂ (Set.range (label χ))) :
    uniform (fun g => R g x) := by
  induction hx using Submodule.span_induction with
  | mem _ ha => obtain ⟨a,rfl⟩ := ha; exact smooth_label hR a
  | zero => exact .of_forall fun _ _ => by simp
  | add _ _ _ _ ha hb =>
    exact (ha.and hb).mono fun k hk g => by simp only [map_add,hk.1,hk.2]
  | smul _ _ _ ha =>
    exact ha.mono fun k hk g => by simp only [map_smul,hk]

public lemma rightAction.continuous (x : sphericalPart χ) : Continuous (fun g => R g x) := by
  rw [continuous_iff_continuousAt]
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp (label_total χ x) (ε/2) (half_pos he)
  have ht : Tendsto (fun a => g⁻¹*a) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_const_mul g⁻¹).tendsto g
  refine (ht.eventually (smooth_span hR hy)).mono fun h hh => ?_
  have hy' : R h y = R g y := by simpa only [mul_inv_cancel_left] using hh g
  apply (dist_triangle _ (R h y) _).trans_lt
  rw [(R h).isometry.dist_eq,hy',(R g).isometry.dist_eq,dist_comm y x]
  linarith

end Fourier

end TruthMines.Results.TripleProductBasic
