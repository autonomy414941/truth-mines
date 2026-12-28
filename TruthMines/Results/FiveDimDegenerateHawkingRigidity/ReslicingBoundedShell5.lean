/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRadialHessian5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingNativePaths5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def smallerNativeShell (S : CompactT2HorizonShell3) : Set Vec4 :=
  S.U_shell ∩ {q | S.r_fn q∈Ioo (-S.r₀/2) (S.r₀/2)}

def compactNativeShell (S : CompactT2HorizonShell3) : Set Vec4 :=
  (fun p : Vec4×ℝ => radialRay S p.2 p.1) ''
    (S.crossSectionSet3×ˢ Icc (-S.r₀/2) (S.r₀/2))

lemma smallerNativeShell_open (S : CompactT2HorizonShell3) : IsOpen (smallerNativeShell S) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hd := (S.smooth_r.continuousOn q hq.1).continuousAt (S.isOpen_shell.mem_nhds hq.1)
  exact inter_mem (S.isOpen_shell.mem_nhds hq.1) (hd.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq.2))

lemma section_subset_smallerNativeShell (S : CompactT2HorizonShell3) :
    S.crossSectionSet3⊆smallerNativeShell S := by
  intro q hq
  refine ⟨hq.1,?_⟩
  change S.r_fn q∈Ioo (-S.r₀/2) (S.r₀/2)
  rw [hq.2]
  constructor <;> linarith [S.hr₀]

lemma compactNativeShell_compact (S : CompactT2HorizonShell3) :
    IsCompact (compactNativeShell S) := by
  apply ((compact_crossSection S).prod isCompact_Icc).image_of_continuousOn
  unfold radialRay
  exact continuousOn_fst.add (continuousOn_snd.smul
    (S.contDiffOn_gradR4.continuousOn.comp continuousOn_fst (fun p hp => hp.1.1)))

lemma compactNativeShell_subset (S : CompactT2HorizonShell3) :
    compactNativeShell S⊆S.U_shell := by
  rintro _ ⟨⟨q,r⟩,⟨hq,hr⟩,rfl⟩
  apply radialRay_mem S hq
  exact ⟨by linarith [hr.1,S.hr₀],by linarith [hr.2,S.hr₀]⟩

lemma smallerNativeShell_subset_compact (S : CompactT2HorizonShell3) :
    smallerNativeShell S⊆compactNativeShell S := by
  intro q hq
  refine ⟨(retractSection S q,S.r_fn q),⟨retractSection_mem S hq.1,⟨hq.2.1.le,hq.2.2.le⟩⟩,?_⟩
  exact S.retract_ray_eq q hq.1

lemma retractSection_on_smallerNativeShell (S : CompactT2HorizonShell3) :
    MapsTo (retractSection S) (smallerNativeShell S) S.crossSectionSet3 :=
  fun _ hq => retractSection_mem S hq.1

lemma retractSection_deriv_bounded (S : CompactT2HorizonShell3) :
    ∃ C≥0, ∀ q∈smallerNativeShell S, ‖fderiv ℝ (retractSection S) q‖≤C := by
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (retractSection S)) S.U_shell :=
    (retractSection_smooth S).fderiv_of_isOpen S.isOpen_shell (by simp)
  obtain ⟨c,hc⟩ := (compactNativeShell_compact S).exists_bound_of_continuousOn
    (hs.continuousOn.mono (compactNativeShell_subset S))
  exact ⟨|c|,abs_nonneg _,fun q hq => (hc q (smallerNativeShell_subset_compact S hq)).trans (le_abs_self c)⟩

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
