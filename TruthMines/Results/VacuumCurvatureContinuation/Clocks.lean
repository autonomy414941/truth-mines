module

public import TruthMines.Results.VacuumCurvatureContinuation.OldCone

/-! # Strict clocks along Lipschitz causal paths -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

variable {a b : ℝ} {K : ℝ≥0}

theorem increase {f : ℝ → ℝ} (hab : a < b) (hl : LipschitzOnWith K f (Icc a b))
    (hv : ∀ᵐ t : ℝ, t ∈ Ioo a b → 0 < deriv f t) :
    f a < f b := by
  obtain ⟨_,hi,h⟩ := lipschitzOnWith_real_ftc hab.le hl
  have hn : 0 ≤ᵐ[volume.restrict (uIoc a b)] deriv f := by
    rw [EventuallyLE,uIoc_of_le hab.le]
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv] with t ht hx using (ht hx).le
  have hs : Ioo a b ≤ᵐ[volume] Function.support (deriv f) ∩ Ioc a b := by
    filter_upwards [hv] with t ht hx using ⟨(ht hx).ne',Ioo_subset_Ioc_self hx⟩
  rw [← sub_pos,← h,intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hn hi]
  exact ⟨hab,((Measure.measure_Ioo_pos _).mpr hab).trans_le (measure_mono_ae hs)⟩

def causal (g : Tensor) (p v : V) :=
  0 < v 0 ∧ dotProduct (flat v) ((g p).mulVec (flat v)) ≤ 0

structure Motion (g : Tensor) (a b : ℝ) (z : ℝ → V) : Prop where
  lit : ∃ K, LipschitzOnWith K z (Icc a b)
  velocity : ∀ᵐ t : ℝ, t ∈ Ioo a b → DifferentiableAt ℝ z t ∧ causal g (z t) (deriv z t)

namespace Motion
variable {g : Tensor} {z : ℝ → V} (h : Motion g a b z)
include h

theorem advance (hab : a < b) {u : V → ℝ}
    (hs : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 u (z t))
    (hu : ∀ t ∈ Icc a b, ∀ v, causal g (z t) v → 0 < fderiv ℝ u (z t) v) :
    u (z a) < u (z b) := by
  obtain ⟨C,hc⟩ := h.lit
  have hk := isCompact_Icc.image_of_continuousOn hc.continuousOn
  have hl : LocallyLipschitzOn (z '' Icc a b) u := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨L,S,hS,hk'⟩ := (hs t ht).exists_lipschitzOnWith
    exact ⟨L,S,mem_nhdsWithin_of_mem_nhds hS,hk'⟩
  obtain ⟨B,hb⟩ := hl.exists_lipschitzOnWith_of_compact hk
  apply increase hab (hb.comp hc (mapsTo_image _ _))
  filter_upwards [h.velocity] with t ht hx
  have hm := Ioo_subset_Icc_self hx
  rw [(((hs _ hm).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (ht hx).1.hasDerivAt).deriv]
  exact hu _ hm _ (ht hx).2

theorem time (t : ℝ) (ht : t ∈ Icc a b) : z a 0 ≤ z t 0 := by
  rcases ht.1.eq_or_lt with he|ha
  · rw [he]
  have hj : Motion g a t z := by
    obtain ⟨C,hc⟩ := h.lit
    refine ⟨⟨C,hc.mono (Icc_subset_Icc le_rfl ht.2)⟩,?_⟩
    filter_upwards [h.velocity] with s hs hx using hs ⟨hx.1,hx.2.trans_le ht.2⟩
  apply (hj.advance ha (u := timeProj) (fun _ _ => timeProj.contDiff.contDiffAt) ?_).le
  intro s _ v hv
  rw [timeProj.hasFDerivAt.fderiv]
  exact hv.1

end Motion

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
