/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.AmbientFlatCalculus5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveGauge5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- The actual deformation tensor of the axial combination transforms
by the actual stationary chart. The proof differentiates the two
genuine commuting rotation flows, including both tensor indices. -/
theorem lieDerivMetric5_stationaryChart
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (Ω₁ Ω₂ a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    lieDerivMetric5 (torusLinGen5 a b) (stationaryChartMetric5 Ω₁ Ω₂ g) x=
      pullbackSym2_5 (stationaryChart5 Ω₁ Ω₂)
        (lieDerivMetric5 (torusLinGen5 a b) g) x := by
  let Φ := stationaryChart5 Ω₁ Ω₂
  have hΦ := (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn (s:=S.collarDomain5)
  have hmap := stationaryChart5_maps S Ω₁ Ω₂
  let R := fun t : ℝ=>rotT2_5 (a*t) (b*t)
  have hR (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (R t) :=
    contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hRm (t : ℝ) : MapsTo (R t) S.collarDomain5 S.collarDomain5 := by
    intro z hz
    change proj4 (R t z)∈S.U_shell
    change proj4 (rotT2_5 (a*t) (b*t) z)∈S.U_shell
    unfold rotT2_5
    rw [proj4_embed4_5]
    exact S.rot_invariant_shell _ _ hz
  have hEq (t : ℝ) : pullbackSym2_5 (R t) (pullbackSym2_5 Φ g) x=
      pullbackSym2_5 Φ (pullbackSym2_5 (R t) g) x := by
    have h₁ := pullbackSym2_5_comp S.isOpen_collarDomain5 S.isOpen_collarDomain5
      (hR t).contDiffOn (hRm t) hΦ g hx
    have h₂ := pullbackSym2_5_comp S.isOpen_collarDomain5 S.isOpen_collarDomain5
      hΦ hmap (hR t).contDiffOn g hx
    rw [show Φ ∘ R t=R t ∘ Φ from funext (stationaryChart5_rot Ω₁ Ω₂ _ _),h₂] at h₁
    exact h₁.symm
  ext i j
  have hleft := hasDerivAt_pullbackSym2_rotT2_5_zero S
    (stationaryChartMetric5_vacuum hg Ω₁ Ω₂).smooth a b hx i j
  have hright : HasDerivAt (fun t=>pullbackSym2_5 Φ (pullbackSym2_5 (R t) g) x i j)
      (pullbackSym2_5 Φ (lieDerivMetric5 (torusLinGen5 a b) g) x i j) 0 := by
    have h (k l : Fin 5) := hasDerivAt_pullbackSym2_rotT2_5_zero S hg.smooth a b (hmap hx) k l
    have hs := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun k _=>
      HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun l _=>
        ((h k l).mul_const (jacobianMat5 Φ x k i)).mul_const (jacobianMat5 Φ x l j)
    convert hs using 1
    · ext t
      exact Coordinate.pullback_entry (pullbackSym2_5 (R t) g (Φ x)) (jacobianMat5 Φ x) i j
    · exact Coordinate.pullback_entry (lieDerivMetric5 (torusLinGen5 a b) g (Φ x)) (jacobianMat5 Φ x) i j
  change HasDerivAt (fun t=>pullbackSym2_5 (R t) (pullbackSym2_5 Φ g) x i j)
    (lieDerivMetric5 (torusLinGen5 a b) (stationaryChartMetric5 Ω₁ Ω₂ g) x i j) 0 at hleft
  rw [funext (fun t=>congr_fun (congr_fun (hEq t) i) j)] at hleft
  exact hleft.unique hright

/-- All native derivatives of the actual stationary deformation vanish
on the entire horizon, including the collapsed orbits. -/
theorem stationaryDeformation_ambient_flat
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    (hT : IsKillingField5 (stationaryGen5 Ω₁ Ω₂) g S.collarDomain5)
    (i j : Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun x=>lieDerivMetric5 (torusLinGen5 Ω₁ Ω₂) (stationaryChartMetric5 Ω₁ Ω₂ g) x i j) := by
  let U := S.collarDomain5
  let H := S.horizonSet5
  let Φ := stationaryChart5 Ω₁ Ω₂
  let Z := torusLinGen5 Ω₁ Ω₂
  have hU : IsOpen U := S.isOpen_collarDomain5
  have hHU : H⊆U := fun _ h=>h.1
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U := (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn
  have hm := stationaryChart5_maps S Ω₁ Ω₂
  have hH : MapsTo Φ H H := fun x hx=>⟨hm hx.1,(stationaryChart5_radius S Ω₁ Ω₂ hx.1).trans hx.2⟩
  have hF (k l : Fin 5) : AmbientFlat5 U H (fun z=>lieDerivMetric5 Z g z k l) := by
    have hK : AmbientFlat5 U H (fun z=>-lieDerivMetric5 horizonNullGen5 g z k l) := by
      have he : (fun z=>lieDerivMetric5 horizonNullGen5 g z k l)=pderiv5 0 (fun z=>g z k l) :=
        funext fun z=>lieDerivMetric5_horizonNullGen5_eq g z k l
      have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>lieDerivMetric5 horizonNullGen5 g z k l) U := by
        rw [he]; exact contDiffOn_pderiv5_of_isOpen hU (D.vacuum.smooth k l) 0
      refine ⟨hs.neg,fun x hx L=>?_⟩
      rw [iterPderiv5_neg hU hs L (hHU hx),ambient_lieDeriv_K_jet_zero_on_horizon D x hx k l L,neg_zero]
    refine hK.congr_on hU hHU fun z hz=>?_
    have he := hT z hz k l
    rw [lieDerivMetric5_stationaryGen5_split] at he
    change -lieDerivMetric5 horizonNullGen5 g z k l=lieDerivMetric5 Z g z k l
    rw [lieDerivMetric5_horizonNullGen5_eq]
    change -(pderiv5 0 (fun w=>g w k l) z)=lieDerivMetric5 (torusLinGen5 Ω₁ Ω₂) g z k l
    linarith
  have hJ (k l : Fin 5) := contDiffOn_jacobianMat5_entry hU hΦ k l
  have hSum : AmbientFlat5 U H (fun z=>∑ k : Fin 5,∑ l : Fin 5,
      lieDerivMetric5 Z g (Φ z) k l*jacobianMat5 Φ z k i*jacobianMat5 Φ z l j) :=
    AmbientFlat5.sum hU hHU univ fun k _=>AmbientFlat5.sum hU hHU univ fun l _=>
      (((hF k l).comp hU hU hHU hHU hΦ hm hH).mul_right hU hHU (hJ k i)).mul_right hU hHU (hJ l j)
  refine hSum.congr_on hU hHU fun z hz=>?_
  rw [lieDerivMetric5_stationaryChart D.vacuum Ω₁ Ω₂ Ω₁ Ω₂ hz]
  exact (Coordinate.pullback_entry (lieDerivMetric5 Z g (Φ z)) (jacobianMat5 Φ z) i j).symm

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
