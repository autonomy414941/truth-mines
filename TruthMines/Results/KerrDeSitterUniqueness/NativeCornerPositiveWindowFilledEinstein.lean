/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerActualFilledStaticProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitSigmaUniformBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowEinsteinLimit
import Mathlib.Tactic

/-! # The actual filled Einstein cylinder from long positive windows

The original long-window limit supplies the actual smooth filled
profiles. The verified native metric/connection construction and
intrinsic Einstein theorem give a genuine positive metric with
Ricci equal to the true positive constant Λ Dstar times that
metric. The actual uniform conformal floor yields the native
time-coordinate bound. No completeness is inferred here. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function Bundle
open scoped Topology ContDiff NNReal ENNReal Laplacian Manifold
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.StaticCircular
open TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "IX" => filledCylinderModel
local notation "Conn" => CovariantDerivative IX CylinderModel (TangentSpace IX : FilledCylinder→Type _)

set_option maxHeartbeats 1800000 in
theorem nativeCornerD0Normalized_positive_window_filled_einstein
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)(Tstar:ℝ)
    (hfail:∀L:ℝ,0<L→∃(S:Space)(T:GlobalTwist S)(a:ℝ),Tstar≤a∧
      S.Λ=Λ∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      ∀t∈Icc a (a+2*L),dstar≤nativeCornerDensityMoment S T left north r0 t):
    ∃Dstar≥dstar,0<Dstar∧∃R>0,∃F:FilledStaticProfiles R,∃N≥0,
      (∀q∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2),|F.sigmaField q|≤N)∧
      ∃H:Bool→OrbitPlane→ℝ,∃G:PseudoRiemannianMetric IX FilledCylinder,
      (∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)∧
      (∀upper,∀z∈nearCylinderCap R upper,G.form z=cylinderCapForm F H upper z)∧
      (∀z (u:TangentSpace IX z),u≠0→0<G.form z u u)∧
      (∀z (u:TangentSpace IX z),
        Real.exp (2*(-N))*(mvfderiv IX cylinderTimeProjection z u)^2≤G.form z u u)∧
      ∃D:Conn,∃_hmet:G.Compatible D,∃ht:D.torsion=0,
        ∃hreg:∀U:Set FilledCylinder,IsOpen U→ContMDiffCovariantDerivativeOn CylinderModel ∞ D.toFun U,
          ∀p,CurvatureOperator.ricciTensor D hreg ht p=(Λ*Dstar) • G.form p:=by
  obtain ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv1,hv,hp,hσ,hpos,hzero,hHolder,hodd₀,hodd₁,
    hlimq,hlimp,⟨c,hc,C,hC,hsine⟩,hQ,hP,hS,hTF,hRic⟩:=
    nativeCornerD0Normalized_positive_window_einstein_limit hΛ hr hry hrδ hδ hδπ hB hd hMmax
      hdstar left north Tstar hfail
  have hclass':∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax:=Filter.Eventually.of_forall hclass
  have hTF':∀z∈nativeCornerStrip 0 (Real.pi/2),tracelessSecond v z=cornerStaticTracelessSource v p σ z:=
    fun z hz=>(hTF z hz).1
  have hQ':∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z:=hQ
  have hP':∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2:=hP
  obtain ⟨r,hr',hrπ,a,ha,har,g,J⟩:=nativeCornerD0Normalized_positive_limit_smooth_edge_profiles
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDp left north S T t ht hclass' hwin
    v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ' hP' hS hD hHolder hlimp hTF'
  let conf:=fun upper:Bool=>staticCornerSignedConformalExtension r v σ (g upper) upper
  let Hf:=fun upper:Bool=>staticCornerRegularEvenFold (g upper)
  let Sf:=fun upper:Bool=>evenLineExtension (conf upper)
  let Gf:=staticEdgeGlobalCoefficient v
  have hR:0<2*a:=by positivity
  obtain ⟨F,hFd,hFp,hFs,_,_,_⟩:=actualFilledStaticProfiles_of_smooth_edges hR
    (by linarith [Real.pi_pos]) hc v p σ hv hp hσ hpos Hf Sf Gf J
  -- The bound is a bound of the same original principal σ; the
  -- continuous selected representatives used in the proof of
  -- the bound do not change the filled profiles just constructed.
  obtain ⟨r',_,_,ρ,_,_,R',hR',_,_,_,M₀,hM₀,W₀,hW₀,g',J'⟩:=
    nativeCornerD0Normalized_positive_limit_even_conformal_C2_data
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDp left north S T t ht hclass' hwin
      v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ' hP' hS hD hHolder hlimp hTF'
  let conf':=fun upper:Bool=>staticCornerSignedConformalExtension r' v σ (g' upper) upper
  have hBound(upper:Bool)(z:E₂)(hz:|z 1|≤R'/4):|conf' upper z|≤M₀:=
    ((J' upper).2.2.2.2.1 z hz).1
  have hMatch(upper:Bool):∀z∈nativeCornerStrip 0 (R'/2),conf' upper z=σ (polarAffine 0 (cornerNormalOffset upper) upper z):=
    (J' upper).2.2.2.2.2.1
  obtain ⟨N,hN,HN⟩:=nativeCornerD0Normalized_positive_limit_sigma_uniform_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass' hwin σ
    (fun K hK hKU=>(hlimp K hK hKU).2.2.1) hR' hM₀ conf' hBound hMatch
  have hSigmaBound(q:OrbitPlane)(hq:q∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2)):|F.sigmaField q|≤N:=by
    rw [hFs]
    exact HN _ hq.2
  have hRaw(q:Vec4)(hq:q∈principalAngleDomain)(i j:Fin 4):
      ricci4 (staticMetric F.density F.pField F.sigmaField) q i j=
        (Λ*Dstar)*staticMetric F.density F.pField F.sigmaField q i j:=by
    rw [hFd,hFp,hFs]
    exact hRic q ⟨mem_univ _,hq⟩ i j
  obtain ⟨H,G,hPol,hCap,hPos,D,hmet,hTor,hReg,hEinstein⟩:=
    filledCylinder_intrinsic_einstein_exists hR F (Λ*Dstar) hRaw
  have hLower(q:OrbitPlane)(hq:q∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2)):-N≤F.sigmaField q:=
    (abs_le.mp (hSigmaBound q hq)).1
  exact ⟨Dstar,hDstar,hDp,2*a,hR,F,N,hN,hSigmaBound,H,G,hPol,hCap,hPos,
    filledCylinder_time_lower F G hPol hLower,D,hmet,hTor,hReg,hEinstein⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
