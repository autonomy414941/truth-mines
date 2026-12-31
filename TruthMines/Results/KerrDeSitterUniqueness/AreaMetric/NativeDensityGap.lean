module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitBarrierMinimum
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.DuhamelEndpoint
import Mathlib.Tactic

/-! # The nonperturbative logarithmic density bound from actual orbit geodesics. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner Optical
local notation "Plane" => (ℝ×ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem normalized_density_point {μ Λ:ℝ}{F:Fields}(S:F.Solves μ Λ Ωπ)
    (U:Continuous F.lapse)(V:Continuous F.axial)
    (rz:∀z∈Dπ,z∉Ωπ → orbitRadius F z=0):
    ∃p∈Ωπ,∃C:ℝ,orbitSigma F C p=0∧∀z∈Ωπ,0≤orbitSigma F C z:=by
  have K:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have sub:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have p0:((Real.pi/2,Real.pi/2):Plane)∈Ωπ:=⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩
  obtain ⟨p,hp,maxp⟩:=K.exists_isMaxOn ⟨_,sub p0⟩ (U.mul V).continuousOn
  have radius(z:Plane)(hz:z∈Ωπ):0<orbitRadius F z:=mul_pos (S.positive _ hz).1 (S.positive _ hz).2
  have maxpos:0<orbitRadius F p:=(radius _ p0).trans_le (maxp (sub p0))
  have pO:p∈Ωπ:=by by_contra h;exact maxpos.ne' (rz p hp h)
  let C:=Real.log (orbitRadius F p)
  have eq(z:Plane)(hz:z∈Ωπ):orbitSigma F C z=C-Real.log (orbitRadius F z):=by
    obtain ⟨u,v⟩:=S.positive _ hz
    unfold orbitSigma orbitRadius;rw [Real.log_mul u.ne' v.ne'];ring
  refine ⟨p,pO,C,?_,?_⟩
  · rw [eq p pO];unfold C;ring
  · intro z hz;rw [eq z hz];exact sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn (radius z hz) maxpos (maxp (sub hz)))

theorem orbitSpinSq_eq_div (μ:ℝ)(F:Fields)(p:Plane):
    orbitSpinSq μ F p=rotationSq μ F p/Real.exp (2*F.conformal p):=by
  unfold orbitSpinSq scale
  rw [show (-2:ℝ)*F.conformal p=-(2*F.conformal p) by ring,Real.exp_neg]
  ring

theorem native_density_gap {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {μ Λ M C:ℝ}(hm:0<μ)(Λ0:0<Λ)(M0:0<M)(M1:M≤Λ/100)
    (S:F.Solves μ Λ Ωπ)(twist:F.IsShift μ shift Ωπ)
    (every:∀z∈Ωπ,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (U:ContDiff ℝ ∞ F.lapse)(V:ContDiff ℝ ∞ F.axial)(A:ContDiff ℝ ∞ F.conformal)
    (even:∀x y,F.conformal (-x,y)=F.conformal (x,y)∧F.conformal (2*Real.pi-x,y)=F.conformal (x,y)∧
      F.conformal (x,-y)=F.conformal (x,y)∧F.conformal (x,2*Real.pi-y)=F.conformal (x,y))
    (spin:∀z∈Ωπ,orbitSpinSq μ F z≤4*M)
    (floor:∀z∈Ωπ, -(21/1000:ℝ)*Λ-2*M-(41/10:ℝ)*M*orbitSigma F C z≤orbitRealWeyl μ Λ F z)
    {p0:Plane}(pO:p0∈Ωπ)(σ0:orbitSigma F C p0=0)
    (σnon:∀z∈Ωπ,0≤orbitSigma F C z)
    {p:Plane}(hp:p∈Ωπ):
    Λ*orbitSigma F C p/(Λ+(3/4:ℝ)*gradSq μ F.conformal (orbitSigma F C) p)≤gapN (M/Λ):=by
  let a:=F.conformal
  let W:=orbitMetricFields a
  let r:=finiteAreaDistance μ W Dπ p0 p
  let σ:=orbitSigma F C
  let θ:=M/Λ
  let w:=Real.sqrt ((41/10:ℝ)*M)
  let G:=Real.sqrt (gradSq μ a σ p)
  have θ0:0≤θ:=div_nonneg M0.le Λ0.le
  have θ1:θ≤1/100:=(div_le_iff₀ Λ0).mpr (by linarith only [M1])
  have lam0:0<Λ-2*M:=by linarith only [M1,Λ0]
  have w0:0<w:=Real.sqrt_pos.2 (by positivity)
  have w2:w^2=(41/10:ℝ)*M:=Real.sq_sqrt (by positivity)
  have GG:0≤gradSq μ a σ p:=by
    rw [orthoNorm_eq];exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have G0:0≤G:=Real.sqrt_nonneg _
  have O:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
  have sub:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have dreg:ContDiffOn ℝ 2 σ Ωπ:=by
    unfold σ orbitSigma
    exact (contDiffOn_const.sub (S.Ureg.log (fun z hz=>(S.positive _ hz).1.ne'))).sub
      (S.Vreg.log (fun z hz=>(S.positive _ hz).2.ne'))
  have σ0':σ p0=0:=σ0
  have sigMin:IsLocalMin σ p0:=by
    filter_upwards [O.mem_nhds pO] with z hz
    change σ p0≤σ z
    rw [σ0']
    exact σnon z hz
  have spinD(z:Plane)(hz:z∈Ωπ):rotationSq μ F z/Real.exp (2*a z)≤4*M:=by
    rw [←orbitSpinSq_eq_div];exact spin z hz
  have diam:=native_orbit_diameter hm lam0 S twist every A even spinD pO hp
  have R2:r^2≤3*Real.pi^2/(Λ-2*M):=diam
  have lamE:Λ*(1-2*θ)=Λ-2*M:=by unfold θ;field_simp [Λ0.ne']
  have goal:(1-gapX θ)*σ p≤(Real.pi*Real.sqrt 3/Real.sqrt (Λ*(1-2*θ)))*G:=by
    by_cases rpos:0<r
    swap
    · have zero:r=0:=le_antisymm (le_of_not_gt rpos) ENNReal.toReal_nonneg
      have C:ContinuousOn (completionDensity W) Dπ:=by
        change ContinuousOn (completionDensity (orbitMetricFields a)) _
        rw [funext (orbitMetricFields_density a)]
        exact (Real.continuous_exp.comp A.continuous).continuousOn
      have reg:completionDensity W p0≠0:=by
        change completionDensity (orbitMetricFields a) p0≠0
        rw [orbitMetricFields_density];exact Real.exp_ne_zero _
      obtain ⟨δ,K,δ0,K0,Q⟩:=regular_areaDistance_controls_coordinates hm
        ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc) C (sub pO) reg
      have E:=Q p (sub hp) (by change r<δ;rw [zero];exact δ0)
      change dist p0 p≤K*r at E
      rw [zero,mul_zero] at E
      have pEq:p0=p:=dist_eq_zero.mp (le_antisymm E dist_nonneg)
      rw [←pEq,σ0',mul_zero]
      positivity
    obtain ⟨γ,J,Jo,inc,gs,e0,er,img,iso,unit,acc⟩:=orbit_h2_minimizing_geodesic hm A even pO hp rpos
    let ψ:=fun t:ℝ=>σ (γ t)
    have preg(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ 2 ψ t:=
      (dreg.contDiffAt (O.mem_nhds (img ht))).comp t ((gs.contDiffAt (Jo.mem_nhds (inc ht))).of_le (by simp))
    have ψ0:ψ 0=0:=by unfold ψ;rw [e0,σ0']
    have ψ'0:deriv ψ 0=0:=by
      have G:=((dreg.contDiffAt (O.mem_nhds pO)).differentiableAt (by norm_num)).hasFDerivAt
      rw [sigMin.fderiv_eq_zero] at G
      have H:HasDerivAt γ (deriv γ 0) 0:=((gs.contDiffAt (Jo.mem_nhds (inc ⟨le_rfl,rpos.le⟩)))).differentiableAt (by simp) |>.hasDerivAt
      rw [←e0] at G
      have E:=G.comp_hasDerivAt 0 H
      change deriv (σ ∘ γ) 0=0
      simpa only [ContinuousLinearMap.zero_apply] using E.deriv
    have σr:ψ r=σ p:=by unfold ψ;rw [er]
    have ode(t':ℝ)(ht:t'∈Icc 0 r):0≤deriv (deriv ψ) t'+w^2*ψ t':=by
      obtain ⟨xt,xe,⟨P⟩⟩:=every _ (img ht)
      have H:=native_orbit_sigma_jets (C:=C) hm A P S twist xe.symm Jo gs (inc ht) (unit t' ht) (acc t' ht)
      dsimp only at H
      change deriv (deriv ψ) t'=_ at H
      have B:=(starRotation_unit_sq hm.ne' (S.positive _ (img ht)).2 (unit t' ht)).trans (spinD _ (img ht))
      have F0:=floor _ (img ht)
      change -(21/1000:ℝ)*Λ-2*M-(41/10:ℝ)*M*ψ t'≤_ at F0
      rw [H,w2]
      linarith only [B,F0,M1,Λ0,sq_nonneg (deriv ψ t'),
        sq_nonneg (scalarSpeed (orbitLogRatio F) (γ t') (deriv γ t').1 (deriv γ t').2)]
    have Xeq:gapX θ=(123/20:ℝ)*Real.pi^2*M/(Λ-2*M):=by
      unfold gapX θ;field_simp [Λ0.ne',lam0.ne']
    have wr:(w*r)^2/2≤gapX θ:=by
      rw [Xeq,mul_pow,w2]
      have E:=mul_le_mul_of_nonneg_left R2 (show 0≤(41/20:ℝ)*M by positivity)
      convert E using 1 <;> ring
    have wr2:(w*r)^2≤2:=by linarith only [wr,(gap_constants θ0 θ1).2.1]
    have endp:=duhamel_endpoint w0 rpos wr2 ψ0 ψ'0 preg (by rw [σr];exact σnon p hp) ode
    rw [σr] at endp
    have Gbound:deriv ψ r≤G:=by
      have Q:HasDerivAt ψ (directional (deriv γ r) σ p) r:=by
        have H:=((dreg.contDiffAt (O.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
        have A:HasDerivAt γ (deriv γ r) r:=((gs.contDiffAt (Jo.mem_nhds (inc ⟨rpos.le,le_rfl⟩)))).differentiableAt (by simp) |>.hasDerivAt
        rw [←er] at H
        have B:HasDerivAt (σ ∘ γ) (fderiv ℝ σ (γ r) (deriv γ r)) r:=H.comp_hasDerivAt r A
        rw [er] at B
        exact B
      have unitp:areaMetric μ W p (deriv γ r) (deriv γ r)=1:=by
        have H:=unit r ⟨rpos.le,le_rfl⟩
        change areaMetric μ W (γ r) (deriv γ r) (deriv γ r)=1 at H
        rw [er] at H;exact H
      have I:=direction_metric_dot hm.ne' unitp σ σ
      rw [←sq,←sq] at I
      have E:conformalDot μ σ σ p/areaScale W p=gradSq μ a σ p:=by
        unfold areaScale gradSq scale W
        rw [orbitMetricFields_k,show (-2:ℝ)*a p=-(2*a p) by ring,Real.exp_neg];ring
      rw [E,←Real.sq_sqrt GG] at I
      have B:(directional (deriv γ r) σ p)^2≤G^2:=by
        change _≤(Real.sqrt (gradSq μ a σ p))^2
        linarith only [I,sq_nonneg (directional (rotateTangent μ (deriv γ r)) σ p)]
      rw [Q.deriv]
      exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) G0).mp (by rw [sq_abs];exact B))
    have R0:0≤Real.pi*Real.sqrt 3/Real.sqrt (Λ-2*M):=by positivity
    have Rr:r≤Real.pi*Real.sqrt 3/Real.sqrt (Λ-2*M):=by
      apply (sq_le_sq₀ rpos.le R0).mp
      rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤3),Real.sq_sqrt lam0.le]
      convert R2 using 1 <;> ring
    rw [lamE]
    calc _≤(1-(w*r)^2/2)*σ p:=mul_le_mul_of_nonneg_right (by linarith only [wr]) (σnon p hp)
         _≤r*deriv ψ r:=endp
         _≤r*G:=mul_le_mul_of_nonneg_left Gbound rpos.le
         _≤_:=mul_le_mul_of_nonneg_right Rr G0
  have final:=gap_sigma_quotient Λ0 θ0 θ1 G0 goal
  dsimp only [G,θ,σ,a] at final
  rw [Real.sq_sqrt GG] at final
  exact final

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
