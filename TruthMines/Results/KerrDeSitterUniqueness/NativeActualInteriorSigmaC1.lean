/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualHorizonSigmaC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualInteriorAxialHolder
import Mathlib.Tactic

/-! Actual interior version of the conformal step in Theorem H.
The positive sine cutoff agrees with the actual axial logarithm
on the entire smaller disk. Both flags are false, and there is
no divided normal derivative term. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Literal smooth cutoff axial field of the interior H estimate
and its actual conformal data on the same admissible disk. -/
theorem interiorAxial_signed_sigma_data (S:Space)(T:GlobalTwist S)(c:E₂)
    {r0 R:ℝ}(hr0:0<r0)(hR:0<R)(hRr:2*R≤r0)
    (hx:2*R<c 1)(hx':c 1+2*R<S.μ*Real.pi)
    (hy:2*R<c 0)(hy':c 0+2*R<Real.pi):
    let q:=interiorAxialDensity S c
    let v:=interiorAxialVLog S c r0
    let ell:=fun z=>Real.log (q z)-v z
    let u:=S.a∘interiorAxialChart S c
    let TT:=twistEnergy S T∘interiorAxialChart S c
    UnitPhysicalSignedPackedData R false false q ell v u TT:=by
  intro q v ell u TT
  let A0:=fun z:E₂=>axisPhysicalOrbit S true (c 1) (c 0+z 0,z 1)
  let Q:=fun z=>S.U (A0 z)*S.V (A0 z)
  let V:=fun z=>Real.log (S.V (A0 z))
  let E:=fun z=>Real.log (Q z)-V z
  let U:=S.a∘A0
  let W:=twistEnergy S T∘A0
  have H:UnitPhysicalSignedPackedData R false false Q E V U W:=
    interiorPhysical_signed_sigma_data S T (c 1) (c 0) hR hx hx' hy hy'
  have hA(z:E₂):A0 z=interiorAxialChart S c z:=by
    unfold A0 interiorAxialChart
    rw [axisPhysicalOrbit_coords,nativeOpenAxisNormalChart_coords]
    simp only [PiLp.add_apply,ite_true,zero_add]
    rw [add_comm (c 0),add_comm (c 1)]
  have hq:EqOn Q q (ball 0 (2*R)):=by
    intro z _
    change S.U (A0 z)*S.V (A0 z)=S.U (interiorAxialChart S c z)*S.V (interiorAxialChart S c z)
    rw [hA z]
  have hv:EqOn V v (ball 0 (2*R)):=by
    intro z hz
    have hz0:|z 0|≤r0:=
      ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (0:Fin 2) : |z 0|≤‖z‖).trans
        (mem_ball_zero_iff.mp hz).le).trans hRr
    change Real.log (S.V (A0 z))=interiorAxialVLog S c r0 z
    rw [hA z,interiorAxialVLog_eq S c hr0 hz0]
  have he:EqOn E ell (ball 0 (2*R)):=by
    intro z hz
    change Real.log (Q z)-V z=Real.log (q z)-v z
    rw [hq hz,hv hz]
  have hu:U=u:=funext fun z=>congrArg S.a (hA z)
  have hT:W=TT:=funext fun z=>congrArg (twistEnergy S T) (hA z)
  exact H.congr_fields hR hq he hv hu hT

/-- Actual conformal C1,1/3 bounds in the interior normal-first
physical chart. The derivative and value constants are selected
before the actual class and center, with the same margin as H2. -/
theorem fixedSpin_interior_physical_sigma_C1 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃margin>0,∃r>0,r≤margin∧r≤δ/8∧r≤1/1024∧∃C:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
      let u:=S.a∘interiorAxialChart S c
      (∀z∈closedBall 0 r,|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ))∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 r):=by
  obtain ⟨margin,hm,r0,hr0,hrm,hrδ,hr1,K,HK⟩:=
    fixedSpin_interior_physical_axial_C1 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨M,hM,Tcap,_hTcap,HCaps⟩:=fixedSpin_reflected_sigma_twist_caps (A:=A) hΛ hJ hδ hδπ
  let R:=r0/32
  have hR:0<R:=by dsimp [R];positivity
  obtain ⟨C,HC⟩:=physicalAxial_signed_sigma_C1 (K:=K) (Tcap:=Tcap) hR hM
  refine ⟨margin,hm,R/32,by positivity,by dsimp [R];linarith only [hr0,hrm],
    by dsimp [R];linarith only [hr0,hrδ],by dsimp [R];linarith only [hr1],C,?_⟩
  intro S T hS hT hAl hAr c hc hc1 hc2 u
  let q:=interiorAxialDensity S c
  let v:=interiorAxialVLog S c r0
  let TT:=twistEnergy S T∘interiorAxialChart S c
  have hAx:PhysicalAxialC1Data q v R K:=HK S T hS hT hAl hAr c hc hc1 hc2
  have hData:=interiorAxial_signed_sigma_data S T c hr0 hR
    (show 2*R≤r0 by dsimp [R];linarith only [hr0])
    (show 2*R<c 1 by dsimp [R];linarith only [hr0,hrm,hm,hc1])
    (show c 1+2*R<S.μ*Real.pi by dsimp [R];linarith only [hr0,hrm,hm,hc2])
    (show 2*R<c 0 by dsimp [R];linarith only [hrδ,hδ,hc.1])
    (show c 0+2*R<Real.pi by dsimp [R];linarith only [hrδ,hδ,hc.2])
  exact HC false false true q v u TT hAx hData
    (fun z _=>HCaps S T hS hT hAl hAr (interiorAxialChart S c z))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
