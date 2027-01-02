module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeWeylBarrier
import Mathlib.Tactic

/-! # The logarithmic barrier attains its minimum strictly inside the orbit
rectangle. The compactness proof uses a positive sublevel of the physical
area radius, not an assumed smooth extension of the twist across a rod. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped ContDiff Topology Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner
local notation "Plane" => (ℝ×ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem logarithmic_barrier_minimum {K O:Set Plane}(Kc:IsCompact K)(sub:O⊆K)
    {ρ e c:Plane→ℝ}(ρc:Continuous ρ)(ec:ContinuousOn e K)(cc:ContinuousOn c O)
    (rp:∀z∈O,0<ρ z)(rz:∀z∈K,z∉O→ρ z=0)
    {M C:ℝ}(M0:0<M)(cb:∀z∈O,c z≤4*M)
    {p:Plane}(hp:p∈O):
    let B:=fun z=>e z-c z/2+(41/10:ℝ)*M*(C-Real.log (ρ z))
    ∃ m∈O,IsMinOn B O m:=by
  let B:=fun z=>e z-c z/2+(41/10:ℝ)*M*(C-Real.log (ρ z))
  obtain ⟨j,hj,minj⟩:=Kc.exists_isMinOn ⟨p,sub hp⟩ ec
  let L:ℝ:=(B p-e j+2*M+1)/((41/10:ℝ)*M)
  let δ:=min (ρ p/2) (Real.exp (C-L))
  have δ0:0<δ:=lt_min (half_pos (rp p hp)) (Real.exp_pos _)
  let K':Set Plane:=K∩{z|δ≤ρ z}
  have Kc':IsCompact K':=Kc.inter_right (isClosed_le continuous_const ρc)
  have pK':p∈K':=by
    refine ⟨sub hp,?_⟩
    change δ≤ρ p
    exact (min_le_left _ _).trans (half_le_self (rp p hp).le)
  have inc:K'⊆O:=by
    intro z hz
    by_contra bad
    have E:=rz z hz.1 bad
    exact δ0.not_ge (E ▸ hz.2)
  have bc:ContinuousOn B O:=(ec.mono sub |>.sub (cc.div_const 2)).add
    (continuousOn_const.mul (continuousOn_const.sub (ρc.continuousOn.log (fun z hz=>(rp z hz).ne'))))
  obtain ⟨m,hm,minm⟩:=Kc'.exists_isMinOn ⟨p,pK'⟩ (bc.mono inc)
  refine ⟨m,inc hm,?_⟩
  intro z hz
  by_cases zK:z∈K'
  · exact minm zK
  · have small:ρ z<δ:=by
      apply lt_of_not_ge
      intro h
      exact zK ⟨sub hz,h⟩
    have loglt:Real.log (ρ z)<C-L:=by
      rw [←Real.log_exp (C-L)]
      exact Real.strictMonoOn_log (rp z hz) (Real.exp_pos _) (small.trans_le (min_le_right _ _))
    have Q:=mul_lt_mul_of_pos_left (show L<C-Real.log (ρ z) by linarith only [loglt])
      (show 0<(41/10:ℝ)*M by positivity)
    have E:(41/10:ℝ)*M*L=B p-e j+2*M+1:=by unfold L;field_simp [M0.ne']
    have Bbig:B p<B z:=by
      unfold B
      have U:e j≤e z:=minj (sub hz)
      have V:=cb z hz
      rw [E] at Q
      unfold B at Q
      linarith only [U,V,Q]
    exact (minm pK').trans Bbig.le

theorem orbit_lap_nonneg_localMin {μ:ℝ}{a l f:Plane→ℝ}{p:Plane}(R:ContDiffAt ℝ 2 f p)
    (m:IsLocalMin f p):0≤lap μ a l f p:=by
  let g:=fun z:Plane=> -1*f z+0
  have max:IsLocalMax g p:=by
    filter_upwards [m] with z hz
    change -1*f z+0≤ -1*f p+0
    linarith only [hz]
  have g2:ContDiffAt ℝ 2 g p:=(contDiffAt_const.mul R).add contDiffAt_const
  have B:=drift_nonpos_at_localMax μ (fun _=>1) g2 max
  have E(i:OrbitSlot):orbitD i f p=0:=by simp [orbitD,m.fderiv_eq_zero]
  have zero:drift μ (fun _=>1) (fun _=>0) p=0:=by
    have H(v:Plane):directional v (fun _ :Plane=>(0:ℝ))=(fun _ :Plane=>0):=by funext q;simp [directional]
    unfold drift conformalLaplacian conformalDot dxConformal dyConformal
    simp [H,directional]
  unfold g at B
  rw [drift_linear μ (-1) (fun _=>1) R contDiffAt_const,zero,add_zero,neg_one_mul] at B
  have D:drift μ (fun _=>1) f p=conformalLaplacian μ f p:=by
    unfold drift conformalDot dxConformal dyConformal
    simp [directional]
  rw [D] at B
  unfold lap
  simp only [dot_forms,dot,d,E,mul_zero,add_zero]
  exact mul_nonneg (Real.exp_nonneg _) (neg_nonpos.mp B)

theorem native_negative_weyl_floor {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {μ Λ M C:ℝ}(hm:0<μ)(Λ0:0<Λ)(M0:0<M)(M1:M≤Λ/100)
    (S:F.Solves μ Λ Ωπ)(twist:F.IsShift μ shift Ωπ)
    (every:∀z∈Ωπ,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (U:ContDiff ℝ ∞ F.lapse)(V:ContDiff ℝ ∞ F.axial)(A:ContDiff ℝ ∞ F.conformal)(Y:ContDiff ℝ ∞ F.twist)
    (rz:∀z∈Dπ,z∉Ωπ → orbitRadius F z=0)
    (σ0:∀z∈Ωπ,0≤orbitSigma F C z)
    (spin:∀z∈Ωπ,orbitSpinSq μ F z≤4*M):
    ∀z∈Ωπ, -(21/1000:ℝ)*Λ-2*M-(41/10:ℝ)*M*orbitSigma F C z≤orbitRealWeyl μ Λ F z:=by
  have O:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have sub:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have rc:Continuous (orbitRadius F):=U.continuous.mul V.continuous
  have ec:ContinuousOn (extendedOrbitWeyl μ Λ F) Dπ:=by
    unfold extendedOrbitWeyl
    apply continuousOn_const.sub
    intro z _
    exact (gaussian_curvature_continuousAt (show ContDiffAt ℝ ∞ (orbitMetricFields F.conformal).k z by rw [orbitMetricFields_k];exact A.contDiffAt)).continuousWithinAt
  have sc:ContinuousOn (orbitSpinSq μ F) Ωπ:=by
    intro z hz
    exact (orbit_spin_reg (A.contDiffAt.of_le (by simp)) (V.contDiffAt.of_le (by simp)) (Y.contDiffAt.of_le (by simp)) (S.positive _ hz).2).continuousAt.continuousWithinAt
  have p0:((Real.pi/2,Real.pi/2):Plane)∈Ωπ:=⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩
  obtain ⟨m,hmO,minm⟩:=logarithmic_barrier_minimum (C:=C) cp sub rc ec sc
    (fun z hz=>mul_pos (S.positive _ hz).1 (S.positive _ hz).2) rz M0 spin p0
  have eq(z:Plane)(hz:z∈Ωπ):orbitSigma F C z=C-Real.log (orbitRadius F z):=by
    obtain ⟨u,v⟩:=S.positive _ hz
    unfold orbitSigma orbitRadius
    rw [Real.log_mul u.ne' v.ne'];ring
  have minB:IsMinOn (orbitBarrier μ Λ M C F) Ωπ m:=by
    intro z hz
    have H:=minm hz
    change orbitBarrier μ Λ M C F m≤orbitBarrier μ Λ M C F z
    unfold orbitBarrier;rw [eq z hz,eq m hmO]
    exact H
  have ml:IsLocalMin (orbitBarrier μ Λ M C F) m:=by
    filter_upwards [O.mem_nhds hmO] with z hz
    exact minB hz
  obtain ⟨p,pe,⟨P⟩⟩:=every m hmO
  have U3:ContDiffAt ℝ 3 F.lapse m:=U.contDiffAt.of_le (by simp)
  have V3:ContDiffAt ℝ 3 F.axial m:=V.contDiffAt.of_le (by simp)
  have Y3:ContDiffAt ℝ 3 F.twist m:=Y.contDiffAt.of_le (by simp)
  have L:=orbit_lap_nonneg_localMin (μ:=μ) (a:=F.conformal) (l:=orbitDensityDrift F)
    (native_barrier_reg (μ:=μ) (Λ:=Λ) (M:=M) (C:=C) O S hmO U3 V3 Y3) ml
  have B:=native_barrier_identity (M:=M) (C:=C) hm P S twist (by rw [pe];exact U3) (by rw [pe];exact V3) (by rw [pe];exact Y3)
  dsimp only at B
  rw [pe] at B
  rw [B] at L
  let x:=orthoGrad μ F.conformal (orbitLogDensity F) m
  let y:=orthoGrad μ F.conformal (orbitLogRatio F) m
  let z:=orbitTwistVector μ F m
  let T:=orthoHess μ F.conformal (orbitLogRatio F) m
  let H:=orbitTwistHess μ F m
  have eE:orbitRealWeyl μ Λ F m=realWeyl Λ x y z:=native_realWeyl_eq
    (U3.differentiableAt (by norm_num)) (V3.differentiableAt (by norm_num)) (S.positive _ hmO).1 (S.positive _ hmO).2
  have sp:rsq z≤4*M:=by rw [←orbitTwistVector_sq (S.positive _ hmO).2];exact spin m hmO
  have tr:=native_twistHess_trace hm.ne' O S hmO
  have lower:-(21/1000:ℝ)*Λ≤orbitRealWeyl μ Λ F m:=by
    by_cases non:orbitRealWeyl μ Λ F m≤0
    · have G:=real_barrier_upper Λ0 M0.le x y z T H (eE ▸ non) sp tr
      change 0≤realBarrierRHS Λ M x y z T H at L
      rw [←eE] at G
      exact negative_weyl_contact_lower Λ0 M0.le M1 non (L.trans G)
    · linarith only [Λ0,le_of_not_ge non]
  intro z' hz'
  have I:=minB hz'
  change orbitBarrier μ Λ M C F m≤orbitBarrier μ Λ M C F z' at I
  unfold orbitBarrier at I
  rw [extendedOrbitWeyl_eq S hmO,extendedOrbitWeyl_eq S hz'] at I
  have non:0≤orbitSpinSq μ F z':=by
    rw [orbitTwistVector_sq (S.positive _ hz').2]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have R:=mul_nonneg (show 0≤(41/10:ℝ)*M by positivity) (σ0 m hmO)
  linarith only [I,lower,spin m hmO,non,R]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
