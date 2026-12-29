/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryAuxiliaryFlat5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.GaussianNullDeformation5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFlatTensors5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKTransportDerivatives5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Actual stationary-coordinate wave-transport inputs. The following
existence theorem constructs this record from the given native metric;
none of the transport, radial, or flatness fields is an extra input to
the frozen Claim 2. -/
structure StationaryIKPreparation5 (S : CompactT2HorizonShell3)
    (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) where
  aux : Sym2Field5
  vacuum : SatisfiesEinsteinVacuum5 g S.collarDomain5
  stationary_metric : ∀ t : ℝ,∀ x∈S.collarDomain5,g (x+t • basisVec5 0)=g x
  gaussian_null : ∀ x∈S.collarDomain5,∀ v : Vec5,bilinForm5 (g x) (S.radialDir5 x) v=v 0
  stationary_aux : ∀ t : ℝ,∀ x : Vec5,aux (x+t • basisVec5 0)=aux x
  aux_skew : ∀ x i j,aux x j i= -aux x i j
  aux_zero : ∀ x∈S.horizonSet5,aux x=0
  aux_flat : ∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>aux z i j)
  pi_flat : ∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5
    (fun z=>lieDerivMetric5 (torusLinGen5 Ω₁ Ω₂) g z i j)
  aux_ode : ∀ x∈S.collarDomain5,∀ i j,
    (∑ μ : Fin 5,S.radialDir5 x μ*IKFive.covDerivSym2_5 g aux x μ i j)=
      ikAuxSource5 g (torusLinGen5 Ω₁ Ω₂) S.radialDir5 x i j

namespace StationaryIKPreparation5
variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S g Ω₁ Ω₂)

include P in
lemma geodesic (x : Vec5) (hx : x∈S.collarDomain5) :
    covDerivVec5 g S.radialDir5 S.radialDir5 x=0 :=
  IKFive.gaussianNull_radial_geodesic5 P.vacuum P.gaussian_null hx

include P in
lemma radial_deformation_zero (x : Vec5) (hx : x∈S.collarDomain5) (j : Fin 5) :
    (∑ i : Fin 5,S.radialDir5 x i*lieDerivMetric5 (torusLinGen5 Ω₁ Ω₂) g x i j)=0 :=
  gaussianNull_deformation_radial_zero5 P.vacuum P.gaussian_null Ω₁ Ω₂ hx j

theorem tensors_flat :
    (∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>IKFive.ikDeformB5 g (torusLinGen5 Ω₁ Ω₂) P.aux z i j)) ∧
    (∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>IKFive.ikDeformBdot5 g (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux z i j)) ∧
    (∀ i j k,AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>IKFive.ikCurlP5 g (torusLinGen5 Ω₁ Ω₂) P.aux z i j k)) ∧
    (∀ i j k l,AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>IKFive.ikModifiedCurvature5 g (torusLinGen5 Ω₁ Ω₂) P.aux z i j k l)) :=
  IKFive.ik_tensors_flat5 S.isOpen_collarDomain5 (fun _ h=>h.1) P.vacuum.smooth
    (contDiff_torusLinGen5 Ω₁ Ω₂).contDiffOn (radialDir5_smooth S)
    (fun x hx=>(P.vacuum.lorentzian x hx).isSymm)
    (fun x hx=>(P.vacuum.lorentzian x hx).det_neg.ne) P.pi_flat P.aux_flat

end StationaryIKPreparation5

/-- On a genuine uniformly small collar, all the exact hypotheses of
the native 5D IK system are derived in stationary coordinates. -/
theorem exists_stationary_IK_preparation5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) :
    ∃ r : ℝ,∃ hrpos : 0<r,∃ hr : r≤S.r₀,
      Nonempty (StationaryIKPreparation5 (S.restrictRadius r hrpos hr)
        (stationaryChartMetric5 Ω₁ Ω₂ g) Ω₁ Ω₂) := by
  let G := stationaryChartMetric5 Ω₁ Ω₂ g
  have hV := stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂
  have hInv : ∀ t : ℝ,∀ x∈S.collarDomain5,G (x+t • basisVec5 0)=G x :=
    fun t x hx=>stationaryChartMetric5_time_translation D.vacuum D.killing_T t hx
  obtain ⟨r,hr,hr₀,A,hA,hskew,hzero,hAi,hODE⟩ := exists_stationary_IK_aux5 hV hInv Ω₁ Ω₂
  let S' := S.restrictRadius r hr hr₀
  have hsub : S'.collarDomain5⊆S.collarDomain5 := fun _ hx=>hx.1
  have hH : S'.horizonSet5=S.horizonSet5 := S.restrictRadius_horizonSet5 r hr hr₀
  have hV' : SatisfiesEinsteinVacuum5 G S'.collarDomain5 :=
    ⟨S'.isOpen_collarDomain5,fun i j=>(hV.smooth i j).mono hsub,
      fun x hx=>hV.lorentzian x (hsub hx),fun x hx=>hV.ricci_zero x (hsub hx)⟩
  have hπ : ∀ i j,AmbientFlat5 S'.collarDomain5 S'.horizonSet5
      (fun z=>lieDerivMetric5 (torusLinGen5 Ω₁ Ω₂) G z i j) := by
    intro i j
    have hh := stationaryDeformation_ambient_flat D D.killing_T i j
    refine ⟨hh.1.mono hsub,fun x hx N=>?_⟩
    exact hh.2 x (hH ▸ hx) N
  have hzero' : ∀ x∈S'.horizonSet5,A x=0 := fun x hx=>hzero x (hH ▸ hx)
  have hODE' : ∀ x∈S'.collarDomain5,∀ i j : Fin 5,
      (∑ μ : Fin 5,S'.radialDir5 x μ*IKFive.covDerivSym2_5 G A x μ i j)=
        ikAuxSource5 G (torusLinGen5 Ω₁ Ω₂) S'.radialDir5 x i j := hODE
  have hA' : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>A z i j) S'.collarDomain5 := hA
  have hflat := stationaryAuxiliary_ambient_flat hV' Ω₁ Ω₂ hπ hA' hzero' hODE'
  exact ⟨r,hr,hr₀,⟨⟨A,hV',fun t x hx=>hInv t x (hsub hx),
    fun x hx v=>stationaryChartMetric5_gaussian_null D (hsub hx) v,
    hAi,hskew,hzero',hflat,hπ,hODE'⟩⟩⟩

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
