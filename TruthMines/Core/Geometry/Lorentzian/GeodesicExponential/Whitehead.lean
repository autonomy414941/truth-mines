module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.WhiteheadChart
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Whitehead's convex normal neighborhood theorem

Every point has arbitrarily small open neighborhoods which are normal from
every one of their points, and in which every two points are connected by
exactly one affine geodesic segment lying entirely in the neighborhood.
The endpoint inverse is the actual normalized tangent-connection spray,
with a star-shaped velocity domain over each point. The competing segment
does not have to satisfy a small-velocity assumption.

The auxiliary inner product is only on the Euclidean model, not on the
tangent connection or any given Lorentzian metric.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- The joint normal exponential chart over a convex region. Its first
coordinate is the base point; its second is the unit-time endpoint of the
actual affine geodesic. The representation in the chosen ordinary chart
does not restrict which smooth curves can be competitors. -/
structure ConvexNormalFamily (D : Conn) (c : OpenPartialHomeomorph M E) (B : Set E) where
  endpoints : OpenPartialHomeomorph (E × E) (E × E)
  target_eq : endpoints.target = B ×ˢ B
  smooth_endpoints : ContDiffOn ℝ ∞ (endpoints : E × E → E × E) endpoints.source
  smooth_inverse : ContDiffOn ℝ ∞ (endpoints.symm : E × E → E × E) endpoints.target
  base : ∀ z ∈ endpoints.source, (endpoints z).1 = z.1
  zero : ∀ x ∈ B, (x,0) ∈ endpoints.source ∧ endpoints (x,0) = (x,x)
  derivative_zero : ∀ x ∈ B, HasFDerivAt (fun v : E => (endpoints (x,v)).2)
    (ContinuousLinearMap.id ℝ E) 0
  star : ∀ z ∈ endpoints.source, ∀ s ∈ Icc (0:ℝ) 1, (z.1,s • z.2) ∈ endpoints.source
  interpolation : ℝ × (E × E) → E
  radial : ∀ z ∈ endpoints.source, ∀ s ∈ Icc (0:ℝ) 1,
    (endpoints (z.1,s • z.2)).2 = interpolation (s,endpoints z)
  smooth_interpolation : ContDiffOn ℝ ∞ interpolation (Ioo (-2:ℝ) 2 ×ˢ (B ×ˢ B))
  smooth_actual : ContMDiffOn 𝓘(ℝ,ℝ × (E × E)) I₀ ∞ (fun q => c.symm (interpolation q))
    (Ioo (-2:ℝ) 2 ×ˢ (B ×ˢ B))
  chart_domain : ∀ x ∈ B, ∀ y ∈ B, ∀ t ∈ Ioo (-2:ℝ) 2, interpolation (t,(x,y)) ∈ c.target
  segment : ∀ x ∈ B, ∀ y ∈ B,
    let γ : ℝ → M := fun t => c.symm (interpolation (t,(x,y)))
    IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧ γ 0 = c.symm x ∧ γ 1 = c.symm y ∧
      chartVelocity c γ 0 = (endpoints.symm (x,y)).2 ∧
      (∀ t ∈ Icc (0:ℝ) 1, interpolation (t,(x,y)) ∈ B) ∧
      ∀ (a b : ℝ), a < 0 → 1 < b → ∀ η : ℝ → M, IsGeodesicOn D η (Ioo a b) →
        η 0 = c.symm x → η 1 = c.symm y →
        (∀ t ∈ Icc (0:ℝ) 1, η t ∈ c.source ∧ c (η t) ∈ B) → EqOn η γ (Icc (0:ℝ) 1)

omit [FiniteDimensional ℝ E] in
/-- The curve determined by a point of a star-shaped velocity domain scales
exactly with affine time. This is the existing spray homogeneity, transported
to normalized endpoint coordinates. -/
private theorem scaled_endpoint {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {U : Set E} {x₀ : E} (F : SprayFlow Γ U x₀)
    (o : IsOpen U) (sm : ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ (univ : Set E)))
    {τ : ℝ} (hτ : τ ∈ Ioo (-F.δ) F.δ) {z : E × E} (hz : z ∈ F.endpointDomain τ)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hsz : (z.1,s • z.2) ∈ F.endpointDomain τ) :
    F.endpoint τ z.1 (s • z.2) = (F.flow (τ*s) (z.1,τ⁻¹ • z.2)).1 := by
  let u : E × E := (z.1,τ⁻¹ • z.2)
  have hu : u ∈ ball (x₀,0) F.r := hz
  have su : scalePhase s u = (z.1,τ⁻¹ • (s • z.2)) := by
    ext <;> simp [scalePhase,u,smul_smul,mul_comm]
  have ha : scalePhase s u ∈ ball (x₀,0) F.r := su ▸ hsz
  have h := F.scale_flow o sm hu (show |s| ≤ 1 by rw [abs_of_nonneg hs.1]; exact hs.2) ha hτ
  rw [su] at h
  simpa [SprayFlow.endpoint,scalePhase,u,mul_comm τ s] using congrArg Prod.fst h

/-- Whitehead's theorem for any smooth tangent connection on an actual
finite-dimensional smooth manifold, in arbitrarily prescribed open
neighborhoods. A single joint, smooth normal exponential parametrizes all
pairs; for each center its velocity domain is open and star-shaped. The
unique segment among *all* affine geodesic segments confined to this region
is the actual normalized spray solution. -/
theorem whitehead_convex_normal_neighborhood (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (p : M) {P : Set M} (oP : IsOpen P) (pP : p ∈ P) :
    ∃ (c : OpenPartialHomeomorph M E) (r : ℝ),
      c ∈ IsManifold.maximalAtlas I₀ ∞ M ∧ p ∈ c.source ∧ 0 < r ∧
      ball (c p) r ⊆ c.target ∧ IsOpen (c.symm '' ball (c p) r) ∧
      p ∈ c.symm '' ball (c p) r ∧ c.symm '' ball (c p) r ⊆ P ∧
      Nonempty (ConvexNormalFamily D c (ball (c p) r)) := by
  classical
  let b := Module.finBasis ℝ E
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have pc : p ∈ c.source := mem_chart_source E p
  let x₀ := c p
  have x₀t : x₀ ∈ c.target := c.map_source pc
  let Γ := fun y => AtlasChart.connectionSymbol b c D (c.symm y)
  have sm : ContDiffOn ℝ ∞ (spray Γ) (c.target ×ˢ (univ : Set E)) := chartSpray_smooth b c hc D hreg
  obtain ⟨R,K,Rpos,Kpos,hKR,Rsub,Kbound⟩ := chartAcceleration_bound c.open_target x₀t sm
  obtain ⟨F⟩ := exists_sprayFlow c.open_target sm x₀t
  let τ := F.δ/4
  have τpos : 0 < τ := by dsimp [τ]; linarith [F.δ_pos]
  have time : 2*τ < F.δ := by dsimp [τ]; linarith [F.δ_pos]
  have htτ : τ ∈ Ioo (-F.δ) F.δ := ⟨by linarith [F.δ_pos],by linarith⟩
  have ht (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) : τ*t ∈ Ioo (-F.δ) F.δ := by
    constructor <;> nlinarith [mul_lt_mul_of_pos_left h.1 τpos,mul_lt_mul_of_pos_left h.2 τpos]
  obtain ⟨e,he,e0,et0,edomain,esm,einv⟩ :=
    F.endpointPair_local_diffeomorphism c.open_target sm htτ τpos.ne'
  let Q (q : (E × E) × ℝ) := (F.flow (τ*q.2) (scalePhase (E:=E) τ⁻¹ q.1)).1
  have Qsm : ContDiffOn ℝ ∞ Q (F.endpointDomain τ ×ˢ Ioo (-2:ℝ) 2) := by
    have vpart : ContDiff ℝ ∞ (fun q : (E × E) × ℝ => scalePhase (E:=E) τ⁻¹ q.1) :=
      (scalePhase (E:=E) τ⁻¹).contDiff.comp contDiff_fst
    have inp : ContDiff ℝ ∞ (fun q : (E × E) × ℝ => (τ*q.2,scalePhase (E:=E) τ⁻¹ q.1)) :=
      (contDiff_const.mul contDiff_snd).prodMk vpart
    exact contDiff_fst.comp_contDiffOn
      (F.smooth.comp inp.contDiffOn (fun q h => ⟨ht q.2 h.2,h.1⟩))
  have Q0 (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) : Q ((x₀,0),t) = x₀ := by
    simp [Q,scalePhase,F.zero_velocity c.open_target sm (mem_ball_self F.r_pos) (ht t h)]
  have compact_near : ∀ᶠ z : E × E in 𝓝 (x₀,0),
      ∀ t ∈ Icc (0:ℝ) 1, Q (z,t) ∈ ball x₀ R := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht'
    have ti : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    have base : ((x₀,(0:E)),t) ∈ F.endpointDomain τ ×ˢ Ioo (-2:ℝ) 2 := ⟨F.endpointDomain_zero τ,ti⟩
    have cQ := (Qsm.contDiffAt (((F.endpointDomain_open τ).prod isOpen_Ioo).mem_nhds base)).continuousAt
    have mem : ball x₀ R ∈ 𝓝 (Q ((x₀,0),t)) := by rw [Q0 t ti]; exact ball_mem_nhds x₀ Rpos
    exact cQ.preimage_mem_nhds mem
  let S : Set (E × E) := {z | ∀ t ∈ Icc (0:ℝ) 1, Q (z,t) ∈ ball x₀ R}
  have Sn : S ∈ 𝓝 (x₀,0) := compact_near
  obtain ⟨ρ,ρpos,ρsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds e0) Sn)
  have ee0 : e (x₀,0) = (x₀,x₀) := by
    rw [show e (x₀,0) = F.endpointPair τ (x₀,0) from congrFun he _]
    simp [SprayFlow.endpointPair,F.endpoint_zero c.open_target sm htτ (mem_ball_self F.r_pos)]
  have ei0 : e.symm (x₀,x₀) = (x₀,0) := ee0 ▸ e.left_inv e0
  have eNear : {q : E × E | e.symm q ∈ ball (x₀,0) ρ} ∈ 𝓝 (x₀,x₀) :=
    (e.continuousAt_symm et0).preimage_mem_nhds (ei0 ▸ ball_mem_nhds _ ρpos)
  obtain ⟨s,spos,ssub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds et0) eNear)
  have pNear : {q : E | c.symm q ∈ P} ∈ 𝓝 x₀ :=
    (c.continuousAt_symm x₀t).preimage_mem_nhds (show P ∈ 𝓝 (c.symm x₀) from c.left_inv pc ▸ oP.mem_nhds pP)
  obtain ⟨rP,rPpos,rPsub⟩ := Metric.mem_nhds_iff.mp pNear
  let a := ρ/2
  have apos : 0 < a := by dsimp [a]; positivity
  let σ := min a (K⁻¹/16)
  have σpos : 0 < σ := lt_min apos (div_pos (inv_pos.mpr Kpos) (by norm_num))
  have σa : σ ≤ a := min_le_left _ _
  have Kσ : K*σ ≤ 1/16 := by
    calc
      _ ≤ K*(K⁻¹/16) := mul_le_mul_of_nonneg_left (min_le_right _ _) Kpos.le
      _ = _ := by rw [←mul_div_assoc,mul_inv_cancel₀ Kpos.ne']
  let r := min (min (R/2) rP) (min (s/2) (σ/16))
  have rpos : 0 < r := by dsimp [r]; positivity
  have rR : r ≤ R := by
    have le₁ : r ≤ R/2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have rrP : r ≤ rP := (min_le_left _ _).trans (min_le_right _ _)
  have rs : r < s := by
    have le₁ : r ≤ s/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have rσ : 8*r < σ := by
    have le₁ : r ≤ σ/16 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have rρ : r < ρ := by dsimp [a] at σa; linarith
  let B := ball x₀ r
  have Bsub : B ⊆ c.target := fun z hz => Rsub (mem_closedBall.mpr ((mem_ball.mp hz).le.trans rR))
  have BP : c.symm '' B ⊆ P := by rintro _ ⟨q,hq,rfl⟩; exact rPsub (ball_subset_ball rrP hq)
  have BBs : B ×ˢ B ⊆ ball (x₀,x₀) s := by
    intro q hq
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_ball.mp hq.1).trans rs,(mem_ball.mp hq.2).trans rs⟩
  have BBt : B ×ˢ B ⊆ e.target := fun _ hq => (ssub (BBs hq)).1
  have pairSmall (q : E × E) (hq : q ∈ B ×ˢ B) : e.symm q ∈ ball (x₀,0) ρ := (ssub (BBs hq)).2
  let n := (e.symm.restrOpen (B ×ˢ B) (isOpen_ball.prod isOpen_ball)).symm
  have nt : n.target = B ×ˢ B := by
    change (e.symm.restrOpen (B ×ˢ B) (isOpen_ball.prod isOpen_ball)).source = _
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,inter_eq_right.mpr BBt]
  have ns (z : E × E) (hz : z ∈ n.source) : z ∈ e.source := by
    have nq : n z ∈ B ×ˢ B := nt ▸ n.map_source hz
    have ez : e.symm (n z) = z := n.left_inv hz
    exact ez ▸ e.map_target (BBt nq)
  have inN {z : E × E} (hz : z ∈ e.source) (h : e z ∈ B ×ˢ B) : z ∈ n.source := by
    have hn : e z ∈ n.target := nt.symm ▸ h
    have en : n.symm (e z) = z := e.left_inv hz
    exact en ▸ n.map_target hn
  let interp (q : ℝ × (E × E)) := Q (e.symm q.2,q.1)
  have smi : ContDiffOn ℝ ∞ interp (Ioo (-2:ℝ) 2 ×ˢ (B ×ˢ B)) := by
    have map : ContDiffOn ℝ ∞ (fun q : ℝ × (E × E) => (e.symm q.2,q.1)) (Ioo (-2:ℝ) 2 ×ˢ (B ×ˢ B)) :=
      (einv.comp contDiff_snd.contDiffOn (fun _ h => BBt h.2)).prodMk contDiff_fst.contDiffOn
    exact Qsm.comp map (fun q h => ⟨edomain (e.map_target (BBt h.2)),h.1⟩)
  have Qtarget (z : E × E) (hz : z ∈ e.source) (t : ℝ) (ht' : t ∈ Ioo (-2:ℝ) 2) :
      Q (z,t) ∈ c.target := F.mem_domain (ht t ht') (edomain hz)
  have sactual : ContMDiffOn 𝓘(ℝ,ℝ × (E × E)) I₀ ∞ (fun q => c.symm (interp q))
      (Ioo (-2:ℝ) 2 ×ˢ (B ×ˢ B)) := by
    intro q h
    have ds := (smi q h).contDiffAt ((isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)).mem_nhds h)
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hc
      (Qtarget (e.symm q.2) (e.map_target (BBt h.2)) q.1 h.1)).comp q ds.contMDiffAt).contMDiffWithinAt
  have mapped (q : E × E) (hq : q ∈ B ×ˢ B) :
      (e.symm q).1 = q.1 ∧ F.endpoint τ (e.symm q).1 (e.symm q).2 = q.2 := by
    have H := e.right_inv (BBt hq)
    rw [show e (e.symm q) = F.endpointPair τ (e.symm q) from congrFun he _] at H
    change ((e.symm q).1,F.endpoint τ (e.symm q).1 (e.symm q).2) = q at H
    have fst := congrArg (fun p : E × E => p.1) H
    have snd := congrArg (fun p : E × E => p.2) H
    exact ⟨fst,snd⟩
  have real (q : E × E) (hq : q ∈ B ×ˢ B) :
      let γ : ℝ → M := fun t => c.symm (interp (t,q))
      IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧ γ 0 = c.symm q.1 ∧ γ 1 = c.symm q.2 ∧
        chartVelocity c γ 0 = (e.symm q).2 ∧
        (∀ t ∈ Ioo (-2:ℝ) 2, γ t ∈ c.source) ∧
        ∀ t ∈ Icc (0:ℝ) 1, interp (t,q) ∈ B := by
    let z := e.symm q
    let γ (t : ℝ) := c.symm (Q (z,t))
    have zs : z ∈ e.source := e.map_target (BBt hq)
    have rr := realize_geodesic_explicit b c hc D F τpos time (edomain zs)
    change IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧ γ 0 = c.symm z.1 ∧
      chartVelocity c γ 0 = z.2 ∧ γ 1 = c.symm (F.endpoint τ z.1 z.2) ∧
      (∀ t ∈ Ioo (-2:ℝ) 2, γ t ∈ c.source) at rr
    obtain ⟨geo,g0,gv,g1,gc⟩ := rr
    have mz := mapped q hq
    have g0' : γ 0 = c.symm q.1 := g0.trans (congrArg c.symm mz.1)
    have g1' : γ 1 = c.symm q.2 := g1.trans (congrArg c.symm mz.2)
    have hcharts (t : ℝ) (ht' : t ∈ Ioo (-2:ℝ) 2) : c (γ t) = Q (z,t) :=
      c.right_inv (Qtarget z zs t ht')
    have unitIn : Icc (0:ℝ) 1 ⊆ Ioo (-2:ℝ) 2 := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
    have chartG (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : γ t ∈ c.source := gc t (unitIn h)
    obtain ⟨rate,acc⟩ := chart_unit_segment_rates D c hc (by norm_num : (-2:ℝ)<0) (by norm_num : (1:ℝ)<2) geo chartG
    have large (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : ‖c (γ t)-x₀‖ ≤ R := by
      rw [hcharts t (unitIn h)]
      simpa [dist_eq_norm,z] using (mem_ball.mp ((ρsub (pairSmall q hq)).2 t h)).le
    have accb (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
        ‖-AtlasChart.connectionSymbol b c D (γ t) (chartVelocity c γ t) (chartVelocity c γ t)‖
          ≤ K*‖chartVelocity c γ t‖^2 := by
      rw [norm_neg,←c.left_inv (chartG t h)]
      exact Kbound (c (γ t)) (by rw [mem_closedBall,dist_eq_norm]; exact large t h) _
    have start : ‖c (γ 0)-x₀‖ < r := by
      rw [g0',c.right_inv (Bsub hq.1)]
      simpa [dist_eq_norm] using mem_ball.mp hq.1
    have finish : ‖c (γ 1)-x₀‖ < r := by
      rw [g1',c.right_inv (Bsub hq.2)]
      simpa [dist_eq_norm] using mem_ball.mp hq.2
    have inside := WhiteheadBounds.chart_segment_confined Rpos.le hKR rpos rate acc accb large start finish
    refine ⟨geo,g0',g1',gv,gc,?_⟩
    intro t ht'
    change Q (z,t) ∈ B
    rw [←hcharts t (unitIn ht')]
    exact mem_ball.mpr (by simpa [dist_eq_norm] using inside t ht')
  have nbase (z : E × E) (hz : z ∈ n.source) : (n z).1 = z.1 := by
    change (e z).1 = z.1
    rw [he]
    rfl
  have nzero (x : E) (hx : x ∈ B) : (x,0) ∈ n.source ∧ n (x,0) = (x,x) := by
    have hρ : (x,(0:E)) ∈ ball (x₀,0) ρ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
      exact ⟨(mem_ball.mp hx).trans rρ,ρpos⟩
    have es : (x,(0:E)) ∈ e.source := (ρsub hρ).1
    have db : (x,(0:E)) ∈ ball (x₀,0) F.r := by
      have h := edomain es
      simpa [SprayFlow.endpointDomain,scalePhase] using h
    have ez : e (x,0) = (x,x) := by
      rw [show e (x,0) = F.endpointPair τ (x,0) from congrFun he _]
      simp [SprayFlow.endpointPair,F.endpoint_zero c.open_target sm htτ db]
    exact ⟨inN es (ez.symm ▸ ⟨hx,hx⟩),ez⟩
  have nder (x : E) (hx : x ∈ B) :
      HasFDerivAt (fun v : E => (n (x,v)).2) (ContinuousLinearMap.id ℝ E) 0 := by
    have H := edomain (ns (x,0) (nzero x hx).1)
    have hx' : (x,(0:E)) ∈ ball (x₀,0) F.r := by
      simpa [SprayFlow.endpointDomain,scalePhase] using H
    have eq : (fun v : E => (n (x,v)).2) = F.endpoint τ x := by
      funext v
      change (e (x,v)).2 = _
      rw [he]
      rfl
    rw [eq]
    exact F.endpoint_hasFDerivAt_zero c.open_target sm htτ τpos.ne' hx'
  have nstar (z : E × E) (hz : z ∈ n.source) (t : ℝ) (ht' : t ∈ Icc 0 1) :
      (z.1,t • z.2) ∈ n.source ∧ (n (z.1,t • z.2)).2 = interp (t,n z) := by
    let q := n z
    have qt : q ∈ B ×ˢ B := nt ▸ n.map_source hz
    have zq : e.symm q = z := n.left_inv hz
    have zr : z ∈ ball (x₀,0) ρ := zq ▸ pairSmall q qt
    have scaleR : (z.1,t • z.2) ∈ ball (x₀,0) ρ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht'.1]
      rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] at zr
      exact ⟨zr.1,(mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt zr.2⟩
    have es : (z.1,t • z.2) ∈ e.source := (ρsub scaleR).1
    have eorig : z ∈ e.source := ns z hz
    have hq := (real q qt)
    have ginside := hq.2.2.2.2.2 t ht'
    change Q (e.symm q,t) ∈ B at ginside
    rw [zq] at ginside
    have se := scaled_endpoint F c.open_target sm htτ (edomain eorig) ht' (edomain es)
    change F.endpoint τ z.1 (t • z.2) = Q (z,t) at se
    refine ⟨?_,?_⟩
    · apply inN es
      rw [show e (z.1,t • z.2) = F.endpointPair τ (z.1,t • z.2) from congrFun he _]
      change z.1 ∈ B ∧ F.endpoint τ z.1 (t • z.2) ∈ B
      refine ⟨?_,se.symm ▸ ginside⟩
      rw [← nbase z hz]
      exact qt.1
    · change (e (z.1,t • z.2)).2 = Q (e.symm q,t)
      rw [zq,show e (z.1,t • z.2) = F.endpointPair τ (z.1,t • z.2) from congrFun he _]
      exact se
  have uniqueness (q : E × E) (hq : q ∈ B ×ˢ B)
      (l u : ℝ) (hl : l < 0) (hu : 1 < u) (η : ℝ → M)
      (eta : IsGeodesicOn D η (Ioo l u)) (eta0 : η 0 = c.symm q.1) (eta1 : η 1 = c.symm q.2)
      (conf : ∀ t ∈ Icc 0 1, η t ∈ c.source ∧ c (η t) ∈ B) :
      EqOn η (fun t => c.symm (interp (t,q))) (Icc 0 1) := by
    have rates := chart_unit_segment_rates D c hc hl hu eta (fun t h => (conf t h).1)
    let w := (q.1,chartVelocity c η 0)
    have accb (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
        ‖-AtlasChart.connectionSymbol b c D (η t) (chartVelocity c η t) (chartVelocity c η t)‖
          ≤ K*‖chartVelocity c η t‖^2 := by
      rw [norm_neg,←c.left_inv (conf t h).1]
      exact Kbound (c (η t)) (mem_closedBall.mpr ((mem_ball.mp (conf t h).2).le.trans rR)) _
    have vs := WhiteheadBounds.initialSpeed_lt_of_confined (p:=x₀) Kpos.le apos σpos σa Kσ rσ rates.1 rates.2 accb
      (fun t h => by simpa [dist_eq_norm] using mem_ball.mp (conf t h).2)
    have wr : w ∈ ball (x₀,0) ρ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
      exact ⟨(mem_ball.mp hq.1).trans rρ,vs.trans (by dsimp [a]; linarith)⟩
    have ws : w ∈ e.source := (ρsub wr).1
    let η' (t : ℝ) := c.symm (Q (w,t))
    have rr := realize_geodesic_explicit b c hc D F τpos time (edomain ws)
    change IsGeodesicOn D η' (Ioo (-2:ℝ) 2) ∧ η' 0 = c.symm w.1 ∧
      chartVelocity c η' 0 = w.2 ∧ η' 1 = c.symm (F.endpoint τ w.1 w.2) ∧
      (∀ t ∈ Ioo (-2:ℝ) 2, η' t ∈ c.source) at rr
    obtain ⟨geo,g0,gv,g1,gc⟩ := rr
    have eq := chart_geodesic_eqOn_unit D hreg c hc hl hu (by norm_num : (-2:ℝ)<0) (by norm_num : (1:ℝ)<2)
      eta geo (fun t h => (conf t h).1) (fun t h => gc t ⟨by linarith [h.1],by linarith [h.2]⟩)
      (eta0.trans g0.symm) gv.symm
    have endEq : F.endpoint τ w.1 w.2 = q.2 := by
      have ex : F.endpoint τ w.1 w.2 ∈ c.target := by
        simpa [Q,scalePhase,SprayFlow.endpoint] using Qtarget w ws 1 (by norm_num)
      have end' : c.symm (F.endpoint τ w.1 w.2) = c.symm q.2 :=
        g1.symm.trans ((eq (by norm_num : (1:ℝ)∈Icc 0 1)).symm.trans eta1)
      exact c.symm.injOn ex (Bsub hq.2) end'
    have ew : e w = q := by
      rw [show e w = F.endpointPair τ w from congrFun he _]
      exact Prod.ext rfl endEq
    have wz : w = e.symm q := e.injOn ws (e.map_target (BBt hq)) (ew.trans (e.right_inv (BBt hq)).symm)
    intro t ht'
    change η t = c.symm (Q (e.symm q,t))
    have e' := eq ht'
    change η t = c.symm (Q (w,t)) at e'
    rw [wz] at e'
    exact e'
  have openB : IsOpen (c.symm '' B) := c.symm.isOpen_image_of_subset_source isOpen_ball Bsub
  have pMem : p ∈ c.symm '' B := ⟨x₀,mem_ball_self rpos,c.left_inv pc⟩
  refine ⟨c,r,hc,pc,rpos,Bsub,openB,pMem,BP,⟨{
    endpoints := n
    target_eq := nt
    smooth_endpoints := esm.mono (fun _ h => ns _ h)
    smooth_inverse := einv.mono (nt.symm ▸ BBt)
    base := nbase
    zero := nzero
    derivative_zero := nder
    star := fun z hz t ht => (nstar z hz t ht).1
    interpolation := interp
    radial := fun z hz t ht => (nstar z hz t ht).2
    smooth_interpolation := smi
    smooth_actual := sactual
    chart_domain := fun x hx y hy t ht' => Qtarget (e.symm (x,y)) (e.map_target (BBt ⟨hx,hy⟩)) t ht'
    segment := ?_ }⟩⟩
  intro x hx y hy
  obtain ⟨geo,g0,g1,gv,gc,inside⟩ := real (x,y) ⟨hx,hy⟩
  exact ⟨geo,g0,g1,gv,inside,uniqueness (x,y) ⟨hx,hy⟩⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
