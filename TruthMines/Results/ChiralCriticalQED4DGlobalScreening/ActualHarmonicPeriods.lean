/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualHarmonicDeterminantPolynomial
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NormalizedHarmonicBoxPeriods
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PeriodicBoundaryShift
import Mathlib.Tactic.FieldSimp

/-!
# The actual smaller holonomy periods of the finite determinants

The full link-angle box is a positive integer multiple of the
physical harmonic box in each transverse direction. Large gauge
transformations identify the exact determinant at both endpoints
of each of those physical period translations.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def transverseAngleShift {α : Fin 4} (j : TransverseDirection α) (d : ℝ) :
    TransverseDirection α → ℝ := fun k ↦ if k=j then d else 0

theorem transverseAngleLinks_add_period (α : Fin 4) (e₀ : ℝ) (he : 0<e₀)
    (A : NoncompactGaugeConfig L) (j : TransverseDirection α) (hL : 1<L j.val)
    (θ : TransverseDirection α → ℝ) :
    transverseAngleLinks α e₀ A (θ+transverseAngleShift j (2*Real.pi/(L j.val:ℝ))) =
      sitePhaseLinks (axisSitePhase j.val (2*Real.pi)) (transverseAngleLinks α e₀ A θ) := by
  unfold transverseAngleLinks
  rw [periodicLinks_fullPeriod j.val hL e₀ he.ne']
  congr 1
  funext p
  have hn : (L j.val : ℝ)≠0 := by exact_mod_cast NeZero.ne (L j.val)
  simp only [Pi.add_apply, harmonicEmbedding, LinearMap.coe_mk, AddHom.coe_mk]
  unfold transverseHarmonicExtend harmonicAngleShift transverseAngleShift
  by_cases h : p.2=α
  · have hj : p.2≠j.val := fun hh ↦ j.property (hh.symm.trans h)
    simp [h,hj]
  · let k : TransverseDirection α := ⟨p.2,h⟩
    by_cases hp : p.2=j.val
    · have hk : k=j := Subtype.ext hp
      simp only [dif_neg h,if_pos hp,show (⟨p.2,h⟩ : TransverseDirection α)=j from hk,
        Pi.add_apply]
      rw [if_pos rfl]
      field_simp [he.ne',hn]
      ring
    · have hk : k≠j := fun heq ↦ hp (congrArg Subtype.val heq)
      simp [h,hp,show (⟨p.2,h⟩ : TransverseDirection α)≠j from hk]

theorem wilson_transverseAngleDet_period (α : Fin 4) (e₀ : ℝ) (he : 0<e₀) (κ : ℝ)
    (A : NoncompactGaugeConfig L) (j : TransverseDirection α) (hL : 1<L j.val)
    (θ : TransverseDirection α → ℝ) :
    (wilsonLinkMatrix κ (transverseAngleLinks α e₀ A
      (θ+transverseAngleShift j (2*Real.pi/(L j.val:ℝ))))).det =
      (wilsonLinkMatrix κ (transverseAngleLinks α e₀ A θ)).det := by
  rw [transverseAngleLinks_add_period α e₀ he A j hL,
    wilsonLinkMatrix_det_phase _ _ (axisSitePhase_unit _ _)]

theorem staggered_transverseAngleDet_period (α : Fin 4) (e₀ : ℝ) (he : 0<e₀) (m : ℝ)
    (A : NoncompactGaugeConfig L) (j : TransverseDirection α) (hL : 1<L j.val)
    (θ : TransverseDirection α → ℝ) :
    (staggeredLinkMatrix m (transverseAngleLinks α e₀ A
      (θ+transverseAngleShift j (2*Real.pi/(L j.val:ℝ))))).det =
      (staggeredLinkMatrix m (transverseAngleLinks α e₀ A θ)).det := by
  rw [transverseAngleLinks_add_period α e₀ he A j hL,
    staggeredLinkMatrix_det_phase _ _ (axisSitePhase_unit _ _)]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
