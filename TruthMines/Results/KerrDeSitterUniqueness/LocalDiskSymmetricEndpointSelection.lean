/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWindowDiscard
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripBounds
import Mathlib.Tactic

/-! # Simultaneous small-source disks at opposite diameter endpoints

The moving-disk length estimate is applied to the actual source and
its measure-preserving negative-coordinate pullback. Both enlarged
bands lie in the original disk after reflection. Their bad sets
have combined length strictly smaller than the available interval.
The common small disk radius is chosen before the source field.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem endpoint_band_subset {R h:ℝ}(_hR:0<R)(hh:0<h)(hhR:h≤R/32):
    edgeThickBand (5*R/4) (7*R/4) h⊆ball (0:Plane) (3*R):=by
  intro z hz
  have hx:z 0∈Icc (5*R/4-4*h) (7*R/4+4*h):=hz.1
  have hy:z 1∈Icc (-4*h) (4*h):=hz.2
  have h0:|z 0|≤15*R/8:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h1:|z 1|≤R/8:=abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hnorm:‖z‖≤|z 0|+|z 1|:=by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]
  rw [mem_ball,dist_zero_right]
  linarith

private theorem edgeCenter_neg (s:ℝ):edgeCenter (-s) = -edgeCenter s:=by
  ext i
  fin_cases i <;> simp [edgeCenter]

private theorem edgeCenter_eq_microscopic (s:ℝ):edgeCenter s=microscopicEuclidean (s,0):=rfl

private theorem neg_preimage_center_ball (s r:ℝ):
    (MeasurableEquiv.neg Plane) ⁻¹' ball (edgeCenter (-s)) r=ball (edgeCenter s) r:=by
  ext z
  change dist (-z) (edgeCenter (-s))<r ↔ dist z (edgeCenter s)<r
  rw [edgeCenter_neg,dist_neg_neg]

private theorem neg_preimage_zero_ball (r:ℝ):
    (MeasurableEquiv.neg Plane) ⁻¹' ball (0:Plane) r=ball (0:Plane) r:=by
  ext z
  change dist (-z) (0:Plane)<r ↔ dist z (0:Plane)<r
  rw [dist_zero_right,dist_zero_right,norm_neg]

/-- A fixed radius satisfying the explicit bounds works simultaneously
at both endpoints, with the actual source ordinary area integrals. -/
theorem symmetric_edge_disk_small_mass {R M ε h:ℝ}
    (hR:0<R)(hM:0≤M)(hε:0<ε)(hh:0<h)(hhR:h≤R/32)
    (hhsmall:h≤ε*R/(128*(M+1))) {F:Plane→ℝ}
    (hF:Measurable F)(hF0:∀z,0≤F z)
    (hFI:IntegrableOn F (ball 0 (3*R)) volume)
    (hFM:(∫z in ball (0:Plane) (3*R),F z)≤M):
    ∃s∈Icc (5*R/4) (7*R/4),
      (IntegrableOn F (ball (microscopicEuclidean (s,0)) (4*h)) volume ∧
        (∫z in ball (microscopicEuclidean (s,0)) (4*h),F z)≤ε) ∧
      (IntegrableOn F (ball (microscopicEuclidean (-s,0)) (4*h)) volume ∧
        (∫z in ball (microscopicEuclidean (-s,0)) (4*h),F z)≤ε):=by
  let a:=5*R/4
  let b:=7*R/4
  let K:=edgeThickBand a b h
  let U:=ball (0:Plane) (3*R)
  let E:=MeasurableEquiv.neg Plane
  let G:=F∘E
  have hE:MeasurePreserving E volume volume:=Measure.measurePreserving_neg volume
  have hG:Measurable G:=hF.comp E.measurable
  have hG0:∀z,0≤G z:=fun z=>hF0 (E z)
  have hGI:IntegrableOn G U volume:=by
    have H:=(hE.integrableOn_comp_preimage E.measurableEmbedding).mpr hFI
    rw [neg_preimage_zero_ball] at H
    exact H
  have hGM:(∫z in U,G z)≤M:=by
    have H:=hE.setIntegral_preimage_emb E.measurableEmbedding F U
    rw [neg_preimage_zero_ball] at H
    exact H.trans_le hFM
  have hsub:K⊆U:=endpoint_band_subset hR hh hhR
  have hFK:IntegrableOn F K volume:=hFI.mono_set hsub
  have hGK:IntegrableOn G K volume:=hGI.mono_set hsub
  have hFKM:(∫z in K,F z)≤M:=
    (setIntegral_mono_set hFI (Eventually.of_forall hF0) hsub.eventuallySubset).trans hFM
  have hGKM:(∫z in K,G z)≤M:=
    (setIntegral_mono_set hGI (Eventually.of_forall hG0) hsub.eventuallySubset).trans hGM
  have hab:a≤b:=by dsimp [a,b];linarith
  let P:=edgeBadMass a b h ε F
  let Q:=edgeBadMass a b h ε G
  have hP:volume.real P≤8*h*M/ε:=
    (edgeBadMass_length_le hab hh hε hF hF0 hFK).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFKM (by positivity)) hε.le)
  have hQ:volume.real Q≤8*h*M/ε:=
    (edgeBadMass_length_le hab hh hε hG hG0 hGK).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGKM (by positivity)) hε.le)
  have hbnd:16*h*M/ε≤R/8:=by
    have H: h*(128*(M+1))≤ε*R:=(le_div_iff₀ (by positivity)).mp hhsmall
    apply (div_le_iff₀ hε).2
    nlinarith [H]
  have hlen:volume.real (P∪Q)≤R/8:=
    ((measureReal_union_le P Q).trans (add_le_add hP hQ)).trans
      (by rw [show 8*h*M/ε+8*h*M/ε=16*h*M/ε by ring];exact hbnd)
  have hFinite:volume (P∪Q)≠⊤:=by
    have hsubset:P∪Q⊆Icc a b:=by
      intro x hx
      rcases hx with hx|hx
      · exact hx.1
      · exact hx.1
    exact (lt_of_le_of_lt (measure_mono hsubset) (by rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top)).ne
  obtain ⟨s,hs,hgood⟩:∃s∈Icc a b,s∉P∪Q:=by
    by_contra! H
    have hs:Icc a b⊆P∪Q:=fun s hs=>H s hs
    have hlen':volume.real (Icc a b)≤R/8:=(measureReal_mono hs hFinite).trans hlen
    rw [Real.volume_real_Icc_of_le hab] at hlen'
    dsimp [a,b] at hlen'
    linarith
  have hnotP:s∉P:=fun hsP=>hgood (Or.inl hsP)
  have hnotQ:s∉Q:=fun hsQ=>hgood (Or.inr hsQ)
  have hFsmall:edgeDiskMass h F s≤ε:=by
    by_contra! H
    exact hnotP ⟨hs,H⟩
  have hGsmall:edgeDiskMass h G s≤ε:=by
    by_contra! H
    exact hnotQ ⟨hs,H⟩
  have hFdisk:IntegrableOn F (ball (edgeCenter s) (4*h)) volume:=
    hFK.mono_set (edgeDisk_subset_band hs)
  have hGdisk:IntegrableOn G (ball (edgeCenter s) (4*h)) volume:=
    hGK.mono_set (edgeDisk_subset_band hs)
  have hnegI:IntegrableOn F (ball (edgeCenter (-s)) (4*h)) volume:=by
    apply (hE.integrableOn_comp_preimage E.measurableEmbedding).mp
    rw [neg_preimage_center_ball]
    exact hGdisk
  have hnegMass:edgeDiskMass h F (-s)=edgeDiskMass h G s:=by
    unfold edgeDiskMass
    have H:=hE.setIntegral_preimage_emb E.measurableEmbedding F (ball (edgeCenter (-s)) (4*h))
    rw [neg_preimage_center_ball] at H
    exact H.symm
  rw [←hnegMass] at hGsmall
  refine ⟨s,hs,?_⟩
  unfold edgeDiskMass at hFsmall hGsmall
  simpa only [edgeCenter_eq_microscopic] using
    And.intro (And.intro hFdisk hFsmall) (And.intro hnegI hGsmall)

/-- Choose the common endpoint radius before any source satisfying
the ordinary uniform mass bound. -/
theorem exists_symmetric_endpoint_small_mass_radius {R M ε:ℝ}
    (hR:0<R)(hM:0≤M)(hε:0<ε):
    ∃h>0,h≤R/32∧h≤ε*R/(128*(M+1))∧
      ∀F:Plane→ℝ,Measurable F→(∀z,0≤F z)→
      IntegrableOn F (ball 0 (3*R)) volume→
      (∫z in ball (0:Plane) (3*R),F z)≤M →
      ∃s∈Icc (5*R/4) (7*R/4),
        (IntegrableOn F (ball (microscopicEuclidean (s,0)) (4*h)) volume ∧
          (∫z in ball (microscopicEuclidean (s,0)) (4*h),F z)≤ε) ∧
        (IntegrableOn F (ball (microscopicEuclidean (-s,0)) (4*h)) volume ∧
          (∫z in ball (microscopicEuclidean (-s,0)) (4*h),F z)≤ε):=by
  let h:=min (R/32) (ε*R/(128*(M+1)))
  have hh:0<h:=lt_min (by positivity) (by positivity)
  have hhR:h≤R/32:=min_le_left _ _
  have hhs:h≤ε*R/(128*(M+1)):=min_le_right _ _
  exact ⟨h,hh,hhR,hhs,fun F hF hF0 hFI hFM=>
    symmetric_edge_disk_small_mass hR hM hε hh hhR hhs hF hF0 hFI hFM⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
