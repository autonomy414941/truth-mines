/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorAllOrdersExponential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDensityMoments
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPositiveDensityC1
import Mathlib.Tactic

/-! # Uniform actual interior matched-density value and gradient estimates

Choose the same small physical interior disk for the already verified
Q eighth moment and the matched density eighth and logarithm moments.
The true local positive-density estimate applies to these native
fields, giving the uniform positive lower and first derivative
bounds without postulating an interior Harnack estimate.
No boundary or annular estimate follows at this stage.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- On the true common interior disks the normalized density has
a uniform positive lower bound, upper value and first-derivative
bound. All constants precede the individual admissible fields. -/
theorem nativeCornerInterior_density_C1_uniform {Λ r0 δ B d Mmax η:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hη:0<η)(hη':η<Real.pi/4):
    ∃tmin≥2,∃R>0,∃m>0,∃C≥0,
      4*R≤η/2∧4*R≤1/2∧4*R≤Real.pi/24∧
      ∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
        tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
        (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
        nativePolarNormalization S T r0 δ B d≤Mmax →
        ∀c∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η),
        let u:=nativeCornerInteriorDensity S T left north r0 t c
        ∀z∈closedBall (0:E₂) (R/4),m≤u z∧u z≤C∧‖fderiv ℝ u z‖≤C:=by
  obtain ⟨tQ,htQ,R,hR,NQ,hNQ,hRη,hR1,hRπ,HQ⟩:=
    nativeCorner_interior_conformal_exponential_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη'
      (k:=16) (by norm_num)
  obtain ⟨tu,htu,Nu,hNu,Hu⟩:=
    nativeCornerInterior_density_disk_moments hr hry hη hR hRη hR1 hRπ (k:=8) (by norm_num)
  let N:=max Nu NQ
  have hN:0≤N:=hNu.trans (le_max_left _ _)
  obtain ⟨m,hm,C,hC,H⟩:=positive_density_local_value_gradient_bounds hR hNu hN
  refine ⟨max tQ tu,htQ.trans (le_max_left _ _),R,hR,m,hm,C,hC,hRη,hR1,hRπ,?_⟩
  intro S T left north t ht hΛ' hrx hb hM c hc
  let u:=nativeCornerInteriorDensity S T left north r0 t c
  let Q:=nativeCornerInteriorPotential S left north r0 t c
  obtain ⟨hu,hQ,hP,hlog,hpow⟩:=Hu S T left north t ((le_max_right _ _).trans ht) hrx c hc
  have hQmom: (∫z in ball (0:E₂) R,Q z^(16/2:ℝ))≤NQ:=
    (HQ S T left north t ((le_max_left _ _).trans ht) hΛ' hrx hb hM c hc).2.2.2.2
  have u8:(∫z in ball (0:E₂) R,u z^8)≤Nu:=by
    have E(z:E₂):u z^(8:ℝ)=u z^8:=by
      rw [show (8:ℝ)=(8:ℕ) by norm_num,Real.rpow_natCast]
    have h:(∫z in ball (0:E₂) R,u z^(8:ℝ))≤Nu:=hpow.2
    simpa only [E] using h
  have Q8:(∫z in ball (0:E₂) R,Q z^8)≤NQ:=by
    have E(z:E₂):Q z^(16/2:ℝ)=Q z^8:=by
      rw [show (16/2:ℝ)=(8:ℕ) by norm_num,Real.rpow_natCast]
    simpa only [E] using hQmom
  exact H u Q hu hQ hP hlog.2
    (u8.trans (le_max_left _ _)) (Q8.trans (le_max_right _ _))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
