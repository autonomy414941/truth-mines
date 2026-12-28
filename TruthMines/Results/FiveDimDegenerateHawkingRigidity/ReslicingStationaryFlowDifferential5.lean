/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRetractionJet5
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma stationaryFlow5_joint_smooth (Ω₁ Ω₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => stationaryFlow5 Ω₁ Ω₂ p.1 p.2) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => p.2 0+p.1) :=
    ((proj5CLM 0).contDiff.comp contDiff_snd).add contDiff_fst
  have hθ (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => p.1*a) :=
    contDiff_fst.mul contDiff_const
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => (p.1*Ω₁,p.1*Ω₂,proj4 p.2)) :=
    (hθ Ω₁).prodMk ((hθ Ω₂).prodMk (contDiff_proj4.comp contDiff_snd))
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => rotT2_4 (p.1*Ω₁) (p.1*Ω₂) (proj4 p.2)) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×ℝ×Vec4 => rotT2_4 p.1 p.2.1 p.2.2) ∘
      (fun p : ℝ×Vec5 => (p.1*Ω₁,p.1*Ω₂,proj4 p.2)))
    exact contDiff_rotT2_4.comp hp
  change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×Vec4 => embed4_5 p.1 p.2) ∘
    (fun p : ℝ×Vec5 => (p.2 0+p.1,rotT2_4 (p.1*Ω₁) (p.1*Ω₂) (proj4 p.2))))
  exact contDiff_embed4_5.comp (hu.prodMk hr)

lemma stationaryFlow5_deriv_vector (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    HasDerivAt (fun t : ℝ => stationaryFlow5 Ω₁ Ω₂ t x) (stationaryGen5 Ω₁ Ω₂ x) 0 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have h : HasDerivAt (fun t : ℝ => e (stationaryFlow5 Ω₁ Ω₂ t x)) (e (stationaryGen5 Ω₁ Ω₂ x)) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_stationaryFlow5_zero Ω₁ Ω₂ x i
  simpa [Function.comp_def,e] using e.symm.hasFDerivAt.comp_hasDerivAt 0 h

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
