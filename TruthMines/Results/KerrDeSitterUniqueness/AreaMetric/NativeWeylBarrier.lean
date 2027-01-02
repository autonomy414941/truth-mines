module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitNativeJets
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedMaximum
import Mathlib.Tactic

/-! # The physical Weyl barrier differential inequality.
It follows from the real native Einstein geometry, the scalar field
equations, and covariant scalar Bochner calculations; no chiral
curvature law, Coulomb gauge, or Weyl sign is assumed. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner
local notation "Plane" => (ℝ×ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

/-- The real Weyl curvature extends to the reflected rectangle through
the Gauss expression, without dividing by either vanishing rod factor. -/
def extendedOrbitWeyl (μ Λ:ℝ)(F:Fields)(z:Plane):ℝ:=
  Λ/3-gaussianCurvature μ (orbitMetricFields F.conformal) z

def orbitBarrier (μ Λ M C:ℝ)(F:Fields)(z:Plane):ℝ:=
  extendedOrbitWeyl μ Λ F z-orbitSpinSq μ F z/2+(41/10:ℝ)*M*orbitSigma F C z

theorem extendedOrbitWeyl_eq {μ Λ:ℝ}{F:Fields}{Ω:Set Plane}(S:F.Solves μ Λ Ω){p:Plane}(hp:p∈Ω):
    extendedOrbitWeyl μ Λ F p=orbitRealWeyl μ Λ F p:=by
  unfold extendedOrbitWeyl;rw [orbitMetric_einstein_curvature S hp];ring

theorem native_barrier_explicit {μ Λ M C:ℝ}{F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω):
    orbitBarrier μ Λ M C F p =
      (1/4:ℝ)*gradSq μ F.conformal (orbitLogDensity F) p-
      (1/4:ℝ)*gradSq μ F.conformal (orbitLogRatio F) p-
      (1/4:ℝ)*orbitSpinSq μ F p+(41/10:ℝ)*M*orbitSigma F C p+Λ/3:=by
  have N:=O.mem_nhds hp
  obtain ⟨u,v⟩:=S.positive _ hp
  have U:=(S.Ureg.contDiffAt N).differentiableAt (by norm_num)
  have V:=(S.Vreg.contDiffAt N).differentiableAt (by norm_num)
  unfold orbitBarrier
  rw [extendedOrbitWeyl_eq S hp,native_realWeyl_eq (μ:=μ) (Λ:=Λ) U V u v,orthoNorm_eq,orthoNorm_eq,orbitTwistVector_sq v]
  unfold realWeyl
  ring

theorem orbit_spin_reg {μ:ℝ}{F:Fields}{p:Plane}
    (a:ContDiffAt ℝ 2 F.conformal p)(V:ContDiffAt ℝ 2 F.axial p)(Y:ContDiffAt ℝ 3 F.twist p)(v:0<F.axial p):
    ContDiffAt ℝ 2 (orbitSpinSq μ F) p:=by
  have E:orbitSpinSq μ F=ᶠ[𝓝 p] fun z=>orbitTwistWeight F z*gradSq μ F.conformal F.twist z:=by
    filter_upwards [V.continuousAt.tendsto.eventually (lt_mem_nhds v)] with z hz
    exact orbit_spin_weight_eq hz
  have h:ContDiffAt ℝ 2 (orbitTwistWeight F) p:=(contDiffAt_const.mul (V.log v.ne')).exp
  have g:ContDiffAt ℝ 2 (gradSq μ F.conformal F.twist) p:=orthoPair_reg a Y Y
  exact (h.mul g).congr_of_eventuallyEq E

theorem native_barrier_reg {μ Λ M C:ℝ}{F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω)(U:ContDiffAt ℝ 3 F.lapse p)(V:ContDiffAt ℝ 3 F.axial p)(Y:ContDiffAt ℝ 3 F.twist p):
    ContDiffAt ℝ 2 (orbitBarrier μ Λ M C F) p:=by
  have N:=O.mem_nhds hp
  obtain ⟨u,v⟩:=S.positive _ hp
  have a:=S.Areg.contDiffAt N
  obtain ⟨t3,s3,_⟩:=orbit_logarithm_reg U V u v
  have A:ContDiffAt ℝ 2 (gradSq μ F.conformal (orbitLogDensity F)) p:=orthoPair_reg a t3 t3
  have B:ContDiffAt ℝ 2 (gradSq μ F.conformal (orbitLogRatio F)) p:=orthoPair_reg a s3 s3
  have H:=orbit_spin_reg (μ:=μ) a (V.of_le (by norm_num)) Y v
  have sig:ContDiffAt ℝ 2 (orbitSigma F C) p:=
    (contDiffAt_const.sub ((U.of_le (by norm_num : (2:ℕ∞ω)≤3)).log u.ne')).sub
      ((V.of_le (by norm_num : (2:ℕ∞ω)≤3)).log v.ne')
  have E:orbitBarrier μ Λ M C F=ᶠ[𝓝 p] fun z=>
      (1/4:ℝ)*gradSq μ F.conformal (orbitLogDensity F) z-
      (1/4:ℝ)*gradSq μ F.conformal (orbitLogRatio F) z-
      (1/4:ℝ)*orbitSpinSq μ F z+(41/10:ℝ)*M*orbitSigma F C z+Λ/3:=by
    filter_upwards [N] with z hz
    exact native_barrier_explicit O S hz
  exact ((((((contDiffAt_const (c:=(1/4:ℝ))).mul A).sub ((contDiffAt_const (c:=(1/4:ℝ))).mul B)).sub
    ((contDiffAt_const (c:=(1/4:ℝ))).mul H)).add ((contDiffAt_const (c:=(41/10:ℝ)*M)).mul sig)).add
    contDiffAt_const).congr_of_eventuallyEq E

theorem native_barrier_identity {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{p:X}{F:Fields}{shift:Plane→ℝ}
    {Ω:Set Plane}{μ Λ M C:ℝ}(hm:0<μ)
    (P:CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S:F.Solves μ Λ Ω)(twist:F.IsShift μ shift Ω)
    (U:ContDiffAt ℝ 3 F.lapse (proj (c p)))(V:ContDiffAt ℝ 3 F.axial (proj (c p)))
    (Y:ContDiffAt ℝ 3 F.twist (proj (c p))):
    let q:=proj (c p);let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F
    let x:=orthoGrad μ a t q;let y:=orthoGrad μ a s q;let z:=orbitTwistVector μ F q
    let B:=orthoHess μ a s q;let H:=orbitTwistHess μ F q
    lap μ a (orbitDensityDrift F) (orbitBarrier μ Λ M C F) q=realBarrierRHS Λ M x y z B H:=by
  let q:=proj (c p);let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F;let l:=orbitDensityDrift F
  let x:=orthoGrad μ a t q;let y:=orthoGrad μ a s q;let z:=orbitTwistVector μ F q
  let T:=orthoHess μ a t q;let B:=orthoHess μ a s q;let H:=orbitTwistHess μ F q
  let K:=gaussianCurvature μ (orbitMetricFields a) q
  have O:=P.regular.isOpen
  have N:=O.mem_nhds P.interior
  obtain ⟨u,v⟩:=S.positive _ P.interior
  have ar:=S.Areg.contDiffAt N
  obtain ⟨t3,s3,_⟩:=orbit_logarithm_reg U V u v
  have A2:ContDiffAt ℝ 2 (gradSq μ a t) q:=orthoPair_reg ar t3 t3
  have B2:ContDiffAt ℝ 2 (gradSq μ a s) q:=orthoPair_reg ar s3 s3
  have J2:=orbit_spin_reg (μ:=μ) ar (V.of_le (by norm_num)) Y v
  have sigmaE:orbitSigma F C=(fun z=> -1*t z+C):=by funext z;unfold t orbitLogDensity orbitSigma;ring
  have sig2:ContDiffAt ℝ 2 (orbitSigma F C) q:=by
    rw [sigmaE];exact ((contDiffAt_const (c:=(-1:ℝ))).mul (t3.of_le (by norm_num : (2:ℕ∞ω)≤3))).add contDiffAt_const
  let R0:=fun z=>(41/10:ℝ)*M*orbitSigma F C z+Λ/3
  let R1:=fun z=>(-1/4:ℝ)*orbitSpinSq μ F z+R0 z
  let R2:=fun z=>(-1/4:ℝ)*gradSq μ a s z+R1 z
  have r0:ContDiffAt ℝ 2 R0 q:=(contDiffAt_const.mul sig2).add contDiffAt_const
  have r1:ContDiffAt ℝ 2 R1 q:=(contDiffAt_const.mul J2).add r0
  have r2:ContDiffAt ℝ 2 R2 q:=(contDiffAt_const.mul B2).add r1
  have E:orbitBarrier μ Λ M C F=ᶠ[𝓝 q] fun z=>(1/4:ℝ)*gradSq μ a t z+R2 z:=by
    filter_upwards [N] with z hz
    rw [native_barrier_explicit O S hz]
    unfold R2 R1 R0 a t s;ring
  have sigLap:lap μ a l (orbitSigma F C) q=2*Λ-2*rsq x:=by
    rw [sigmaE,orthoLap_linear (t3.of_le (by norm_num)) contDiffAt_const,orthoLap_const,
      (native_density_three_fields O S P.interior).1,orthoNorm_eq]
    change _=2*Λ-2*rsq x
    ring
  have A:=density_gradient_bochner hm.ne' O S P.interior U V
  have BB:=ratio_gradient_bochner hm.ne' O S P.interior U V
  have J:=orbit_spin_bochner hm.ne' O S P.interior U V Y
  have R:=orbitSpin_pair_rate hm.ne' O S P.interior s
  have Te:T=densityHess Λ x y z:=native_ortho_density_hess hm P S twist
  have Ke:K=Λ/3-realWeyl Λ x y z:=by
    unfold K
    rw [orbitMetric_einstein_curvature S P.interior,native_realWeyl_eq (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) u v]
  change lap μ a l (gradSq μ a t) q/2=T.normSq+K*gradSq μ a t q+T.pair x x at A
  change lap μ a l (gradSq μ a s) q/2=B.normSq+K*gradSq μ a s q-T.pair y y+2*B.pair x y-
    orthoPair μ a s (orbitSpinSq μ F) q at BB
  change lap μ a l (orbitSpinSq μ F) q/2=H.normSq+K*rsq z+T.pair z z+2*B.pair z z-
      2*H.pair y z+(2*Λ+rsq z+2*rsq y+2*rdot x y)*rsq z at J
  change orthoPair μ a s (orbitSpinSq μ F) q=2*H.pair y z-2*(rdot x y+rdot y y)*rsq z at R
  change lap μ a l (orbitBarrier μ Λ M C F) q=_
  rw [lap_congr μ a l E,orthoLap_linear A2 r2]
  change (1/4:ℝ)*lap μ a l (gradSq μ a t) q+lap μ a l R2 q=_
  unfold R2
  rw [orthoLap_linear B2 r1]
  unfold R1
  rw [orthoLap_linear J2 r0]
  unfold R0
  rw [orthoLap_linear sig2 contDiffAt_const,orthoLap_const,sigLap]
  rw [orthoNorm_eq] at A BB
  change lap μ a l (gradSq μ a t) q/2=T.normSq+K*rsq x+T.pair x x at A
  change lap μ a l (gradSq μ a s) q/2=B.normSq+K*rsq y-T.pair y y+2*B.pair x y-
    orthoPair μ a s (orbitSpinSq μ F) q at BB
  rw [R,show rdot y y=rsq y from rfl] at BB
  have aE:=congrArg (fun h:ℝ=>2*h) A
  have bE:=congrArg (fun h:ℝ=>2*h) BB
  have jE:=congrArg (fun h:ℝ=>2*h) J
  unfold realBarrierRHS
  dsimp only
  rw [←Te,←Ke]
  change _=(T.normSq-B.normSq-H.normSq+K*(rsq x-rsq y-rsq z)+T.pair x x+T.pair y y-T.pair z z-
    2*B.pair x y-2*B.pair z z+4*H.pair y z-(2*Λ+rsq z+4*rsq y+4*rdot x y)*rsq z)/2+
    (41/10:ℝ)*M*(2*Λ-2*rsq x)
  nlinarith only [aE,bE,jE]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
