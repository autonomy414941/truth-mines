module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinRescaling
import Mathlib.Tactic

/-! # Rescaled native Bochner inequalities for the Bernstein comparison.
Both normalized Hessian norms are those of the actual 3-dimensional
circle-invariant geometry including their angular components. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]

def bernsteinX (R μ:ℝ)(F:Fields)(q:OrbitPlane):ℝ:=R^2*gradSq μ F.k (logRadius F) q
def bernsteinY (R μ:ℝ)(F:Fields)(q:OrbitPlane):ℝ:=R^2*spinSq μ F q

theorem bernstein_norms {g:PseudoRiemannianMetric I₀ M}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:M→Type _)}
    {c:OpenPartialHomeomorph M SpacetimeModel}{p:M}{μ Λ R:ℝ}{F:Fields}{shift:OrbitPlane→ℝ}
    {Ω:Set OrbitPlane}(hm:0<μ)(hΛ:0≤Λ)(hR:0<R)
    (P:CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S:F.Solves μ Λ Ω)(twist:F.IsShift μ shift Ω)
    (V3:ContDiffAt ℝ 3 F.axial (proj (c p)))(Y3:ContDiffAt ℝ 3 F.twist (proj (c p)))
    (Ypos:0<spinSq μ F (proj (c p))):
    let q:=proj (c p);let x:=bernsteinX R μ F;let y:=bernsteinY R μ F
    ∃u H n:ℝ,0≤u ∧ 0≤H ∧ 0≤n ∧ x q=u^2 ∧ 0<y q ∧
      H^2-u*y q*n≤scaledLap R μ F x q/2 ∧
      y q*n^2-4*H*y q≤scaledLap R μ F y q/2 ∧
      scaledNorm R μ F x q≤(2*u*H)^2 ∧
      scaledNorm R μ F y q≤(2*y q*n)^2 := by
  let q:=proj (c p);let w:=logRadius F;let x:=bernsteinX R μ F;let y:=bernsteinY R μ F
  let Q:=gradSq μ F.k w q;let J:=spinSq μ F q
  let A:=hessNorm μ F.k (logDensity F) w q;let B:=spinDerivativeSq μ F q
  let u:=R*Real.sqrt Q;let H:=R^2*Real.sqrt A;let n:=R*Real.sqrt (B/J)
  have Q0:0≤Q:=gradSq_nonneg _ _ _ _
  have J0:0<J:=Ypos
  have A0:0≤A:=hessNorm_nonneg _ _ _ _ _
  have B0:0≤B:=spinDerivativeSq_nonneg _ _ _
  have N0:0≤B/J:=div_nonneg B0 J0.le
  have u0:0≤u:=mul_nonneg hR.le (Real.sqrt_nonneg _)
  have H0:0≤H:=mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have n0:0≤n:=mul_nonneg hR.le (Real.sqrt_nonneg _)
  have U2:u^2=R^2*Q:=by dsimp only [u];rw [mul_pow,Real.sq_sqrt Q0]
  have H2:H^2=R^4*A:=by dsimp only [H];rw [mul_pow,Real.sq_sqrt A0];ring
  have N2:n^2=R^2*(B/J):=by dsimp only [n];rw [mul_pow,Real.sq_sqrt N0]
  have yJ:y q=R^2*J:=rfl
  have xQ:x q=R^2*Q:=rfl
  have positive:0<y q:=by rw [yJ];exact mul_pos (sq_pos_of_pos hR) J0
  have O:=P.regular.isOpen;have nq:=O.mem_nhds P.interior
  obtain ⟨l,v⟩:=S.positive _ P.interior
  have L:=S.Ureg.contDiffAt nq
  have V:=S.Vreg.contDiffAt nq
  have K:ContDiffAt ℝ 2 F.k q:=(S.Areg.contDiffAt nq).add (V.log v.ne')
  have Vd:=V.differentiableAt (by norm_num)
  have Kd:=K.differentiableAt (by norm_num)
  have W:ContDiffAt ℝ 3 w q:=V3.log v.ne'
  have W2:ContDiffAt ℝ 2 w q:=W.of_le (by norm_num)
  have Y2:ContDiffAt ℝ 2 F.twist q:=Y3.of_le (by norm_num)
  have dρ:DifferentiableAt ℝ (orbitRadius F) q:=(L.mul V).differentiableAt (by norm_num)
  have nr:orbitRadius F q≠0:=mul_ne_zero l.ne' v.ne'
  have Xreg:ContDiffAt ℝ 2 (gradSq μ F.k w) q:=(scale_C K).mul (cd_dot μ (n:=2) W W)
  have Yreg:ContDiffAt ℝ 2 (spinSq μ F) q:=by
    unfold spinSq rotationSq
    exact (scale_C K).mul ((cd_dot μ (n:=2) Y3 Y3).div (V.pow 4) (pow_ne_zero 4 v.ne'))
  have sh:=twist_of_isShift twist P.interior
  have gd:gradSq μ F.k (gradSq μ F.k w) q≤4*Q*A:=gradSq_gradient_le hm.ne' Kd W2
  have jd:gradSq μ F.k (spinSq μ F) q≤4*J*B:=spinSq_gradient_le hm.ne' Kd Vd Y2 v
  have boundP:(pairing μ F w (spinSq μ F) q)^2≤(2*Real.sqrt Q*J*Real.sqrt (B/J))^2:=by
    calc _≤Q*gradSq μ F.k (spinSq μ F) q:=pairing_sq_le _ _ _ _ _
         _≤Q*(4*J*B):=mul_le_mul_of_nonneg_left jd Q0
         _=_:=by rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt Q0,Real.sq_sqrt N0];field_simp [J0.ne'];ring
  have Pupper:pairing μ F w (spinSq μ F) q≤2*Real.sqrt Q*J*Real.sqrt (B/J):=by
    have H:=lower_of_sq_le (a:= -pairing μ F w (spinSq μ F) q)
      (b:=2*Real.sqrt Q*J*Real.sqrt (B/J)) (by positivity) (by simpa only [neg_sq] using boundP)
    linarith only [H]
  have Lw:=lapse_energy_identity hm P S sh V3
  dsimp only at Lw
  have wlaw:A-Real.sqrt Q*J*Real.sqrt (B/J)≤lap μ F.k (logDensity F) (gradSq μ F.k w) q/2:=by
    change lap μ F.k (logDensity F) (gradSq μ F.k w) q/2=
      A+2*Q^2+(spinPair μ F w q)^2/2+4*Λ/(F.axial q)^2*Q-pairing μ F w (spinSq μ F) q/2 at Lw
    nlinarith only [Lw,Pupper,sq_nonneg Q,sq_nonneg (spinPair μ F w q),
      mul_nonneg (div_nonneg (by positivity:0≤4*Λ) (sq_nonneg (F.axial q))) Q0]
  have JJ:J=gradSq μ F.k F.twist q/(F.axial q)^4:=by unfold J spinSq rotationSq gradSq;ring
  let T:=hessPair μ F.k w F.twist F.twist q/(F.axial q)^4
  have Tsq:T^2≤(Real.sqrt A*J)^2:=by
    have K:=hessPair_sq_le μ F.k (logDensity F) w F.twist F.twist q
    calc T^2=(hessPair μ F.k w F.twist F.twist q)^2/((F.axial q)^4)^2:=by unfold T;ring
         _≤A*gradSq μ F.k F.twist q*gradSq μ F.k F.twist q/((F.axial q)^4)^2:=
           div_le_div_of_nonneg_right K (sq_nonneg _)
         _=_:=by rw [mul_pow,Real.sq_sqrt A0,JJ];ring
  have Tlow:-Real.sqrt A*J≤T:=by
    have K:=lower_of_sq_le (a:=T) (b:=Real.sqrt A*J) (mul_nonneg (Real.sqrt_nonneg _) J0.le) Tsq
    linarith only [K]
  have Lj:=spin_energy_identity hm P S sh Y3
  dsimp only at Lj
  have jlaw:B-4*Real.sqrt A*J≤lap μ F.k (logDensity F) (spinSq μ F) q/2:=by
    have E:lap μ F.k (logDensity F) (spinSq μ F) q/2 =
        B+4*T+4*Q*J+2*(spinPair μ F w q)^2+(3/2:ℝ)*J^2+4*(Λ/(F.axial q)^2)*J:=by
      convert Lj using 1 <;> dsimp only [T,B,Q,J,w,q] <;> ring
    have H1:=mul_nonneg Q0 J0.le
    have H2:=sq_nonneg (spinPair μ F w q)
    have H3:=sq_nonneg J
    have H4:=mul_nonneg (div_nonneg hΛ (sq_nonneg (F.axial q))) J0.le
    nlinarith only [E,Tlow,H1,H2,H3,H4]
  have xlap:scaledLap R μ F x q=R^4*lap μ F.k (logDensity F) (gradSq μ F.k w) q:=by
    have E:=scaledLap_affine (R:=R) (μ:=μ) (F:=F) dρ nr Xreg (R^2) 0
    simp only [add_zero] at E
    change scaledLap R μ F x q=R^2*scaledLap R μ F (gradSq μ F.k w) q at E
    rw [E];unfold scaledLap;ring
  have ylap:scaledLap R μ F y q=R^4*lap μ F.k (logDensity F) (spinSq μ F) q:=by
    have E:=scaledLap_affine (R:=R) (μ:=μ) (F:=F) dρ nr Yreg (R^2) 0
    simp only [add_zero] at E
    change scaledLap R μ F y q=R^2*scaledLap R μ F (spinSq μ F) q at E
    rw [E];unfold scaledLap;ring
  have xnorm:scaledNorm R μ F x q=R^6*gradSq μ F.k (gradSq μ F.k w) q:=by
    have E:=scaledNorm_affine (R:=R) (μ:=μ) (F:=F) (Xreg.differentiableAt (by norm_num)) (R^2) 0
    simp only [add_zero] at E
    change scaledNorm R μ F x q=(R^2)^2*scaledNorm R μ F (gradSq μ F.k w) q at E
    rw [E];unfold scaledNorm;ring
  have ynorm:scaledNorm R μ F y q=R^6*gradSq μ F.k (spinSq μ F) q:=by
    have E:=scaledNorm_affine (R:=R) (μ:=μ) (F:=F) (Yreg.differentiableAt (by norm_num)) (R^2) 0
    simp only [add_zero] at E
    change scaledNorm R μ F y q=(R^2)^2*scaledNorm R μ F (spinSq μ F) q at E
    rw [E];unfold scaledNorm;ring
  refine ⟨u,H,n,u0,H0,n0,xQ.trans U2.symm,positive,?_,?_,?_,?_⟩
  · change H^2-u*y q*n≤scaledLap R μ F x q/2
    rw [xlap,H2,yJ]
    have E:=mul_le_mul_of_nonneg_left wlaw (pow_nonneg hR.le 4)
    dsimp only [u,n]
    nlinarith only [E]
  · change y q*n^2-4*H*y q≤scaledLap R μ F y q/2
    rw [ylap,yJ,N2]
    dsimp only [H]
    field_simp [J0.ne']
    nlinarith only [jlaw]
  · rw [xnorm,mul_pow,mul_pow,U2,H2]
    nlinarith only [mul_le_mul_of_nonneg_left gd (pow_nonneg hR.le 6)]
  · change scaledNorm R μ F y q≤(2*y q*n)^2
    rw [ynorm,mul_pow,mul_pow,N2,yJ]
    field_simp [J0.ne']
    nlinarith only [jd]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
