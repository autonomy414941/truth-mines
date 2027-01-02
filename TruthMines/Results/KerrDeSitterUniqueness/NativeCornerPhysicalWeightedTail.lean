/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerPhysicalQuarterRegion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerWeightedPolarTail

/-! # Conditional cubic conformal integrability in the physical quarter-tail

The verified weighted polar tail is transported by the actual planar
measure equivalence and the full-sector physical map. The exponential
first-density ceiling remains an explicit hypothesis. This theorem
does not establish which actual asymptotic regime occurs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The true physical quarter-region has finite cubic conformal
integral, uniformly under the stipulated first-density tail ceiling. -/
theorem nativeCorner_physical_weighted_tail_bound {Λ r0 δ B d Mmax C_D Tstar:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hCD:0≤C_D)
    (left north:Bool):
    ∃ Tmin≥max 2 Tstar,∃ C≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      (∀t≥Tstar,nativeCornerDensityMoment S T left north r0 t≤C_D*Real.exp (-t)) →
      let g:=fun x:E₂=>Real.exp (3*S.a (physicalTargetPoint S x))
      let K:=logCornerPhysicalQuarterRegion S left north r0 Tmin
      IntegrableOn g K volume∧(∫x in K,g x)≤C:=by
  obtain ⟨Tmin,ht,C,hC,H⟩:=nativeCorner_weighted_polar_tail_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hCD left north
  refine ⟨Tmin,ht,C,hC,?_⟩
  intro S T hS hrx hb hM hdens g K
  obtain ⟨hi,hbnd⟩:=H S T hS hrx hb hM hdens
  let F:=fun z:E₂=>(logCornerRadius r0 (euclideanPlane z))⁻¹*
    Real.exp (3*logCornerSigma S left north r0 (euclideanPlane z))
  have hset:microscopicEuclidean ⁻¹' logCornerPhysicalTailDomain Tmin=
      Ici Tmin ×ˢ Icc 0 (Real.pi/2):=rfl
  have hF:IntegrableOn F (logCornerPhysicalTailDomain Tmin) volume:=by
    apply (microscopicEuclidean_integrableOn F _).2
    simpa only [F,hset,microscopicEuclidean_plane] using hi
  have hFb:(∫z in logCornerPhysicalTailDomain Tmin,F z)≤C:=by
    rw [microscopicEuclidean_integral,hset]
    simpa only [F,microscopicEuclidean_plane] using hbnd
  refine ⟨(logCornerPhysicalQuarterRegion_expThreeSigma_integrableOn_iff S left north hr Tmin).2 hF,?_⟩
  change (∫x in logCornerPhysicalQuarterRegion S left north r0 Tmin,
    Real.exp (3*S.a (physicalTargetPoint S x)))≤C
  rw [logCornerPhysicalQuarterRegion_expThreeSigma_integral S left north hr Tmin]
  exact hFb

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
