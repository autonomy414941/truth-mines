module

public import TruthMines.Results.StationaryNullConfinement.Family
public import TruthMines.Results.StationaryNullConfinement.Einstein

/-! The two curvature pairings follow by differentiation on the original
leaf. Only the launch point needs a smooth extension of the normal line. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)
  (dim : Module.finrank ℝ E = 4)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)
  (pos : ∀ x ∈ S, 0 < G.form x (T x) (T x))
  (planes : TangentPlanes G.toPseudoRiemannianMetric D hs N S Φ)

open Jacobi
local notation "V" => TangentSpace I₀ p
variable {e : TangentSpace 𝓘(ℝ,E) p}

include met ht hT hk leaf in
theorem generator_pair (hp : p ∈ S) :
    G.form p (curvatureTensor D hs ht p (N p) (T p) (T p)) (N p) = 0 := by
  let u := TotalSpace.mk' E p (N p)
  let γ := maximalGeodesic D hs u
  let B := along D T T
  let J := geodesicTimeDomain D hs u
  have op : IsOpen J := geodesicTimeDomain_open D hs u
  have hz : 0 ∈ J := geodesicTimeDomain_zero D hs u
  have geo := maximalGeodesic_spec D hs u
  have sm := acceleration_smooth hs hT
  have d := velocity_rate met geo.1 op hz B sm
  have er : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t =>
      G.form (γ t) (B (γ t)) (curveVelocity (I := I₀) γ t) := by
    filter_upwards [op.mem_nhds hz] with s ds
    let z := (maximalGeodesicFlow D hs).flow s u
    obtain ⟨mem,v⟩ := (leaf _ hp).2.2.2.2 _ (leaf _ hp).2.1 s ds
    obtain ⟨r,hr⟩ := v (leaf _ hp).2.1
    have inc := incident_original N mem
    have pair := inc.derivative met hT leaf _ (inc.orth hT leaf)
    let f := fun w : TM => G.form w.1 (B w.1) w.2
    change 0 = f (tangentLift (E := E) γ s)
    rw [show tangentLift (E := E) γ s = z from geo.2 ds]
    change 0 = G.form z.1 (D T z.1 (T z.1)) z.2
    rw [show z.2 = r • N z.1 from hr,map_smul,show G.form z.1 (D T z.1 (T z.1))
      (N z.1) = 0 from pair,smul_zero]
  have eq := (d.congr_of_eventuallyEq er).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  let f := fun z : TM => G.form z.1 (D B z.1 z.2) z.2
  change f (tangentLift (E := E) γ 0) = 0 at eq
  rw [show tangentLift (E := E) γ 0 = u from maximalGeodesic_initial D hs u] at eq
  change G.form p (D (along D T T) p (N p)) (N p) = 0 at eq
  obtain ⟨a,ha⟩ := (incident_original N hp).eigen met ht hT hk leaf (leaf _ hp).1
  rw [acceleration_curvature met hs ht hT hk,map_sub,sub_apply,eq,ha,map_smul,ha]
  simp only [map_smul,smul_apply,(leaf _ hp).2.1,smul_zero,sub_zero]

include met ht hT hk leaf planes in
theorem horizontal_pair (hp : p ∈ S) (ne : G.form p (N p) e = 0) :
    G.form p (curvatureTensor D hs ht p (T p) e e) (N p) = 0 := by
  let u := TotalSpace.mk' E p e
  let γ := maximalGeodesic D hs u
  let J := geodesicTimeDomain D hs u
  let v := curveVelocity (I := I₀) γ
  have op : IsOpen J := geodesicTimeDomain_open D hs u
  have hz : 0 ∈ J := geodesicTimeDomain_zero D hs u
  have geo := maximalGeodesic_spec D hs u
  have sm := geo.1.1.contMDiffAt (op.mem_nhds hz)
  have init : tangentLift (E := E) γ 0 = u := maximalGeodesic_initial D hs u
  have start : γ 0 = p := congrArg (fun z : TM => z.1) init
  obtain ⟨W,hW,w0,stay⟩ := (leaf p hp).2.2.2.1
  obtain ⟨⟨a,ha⟩,near⟩ := stay e ne
  have sw : SmoothAt γ (fun t => W (γ t)) 0 :=
    (show ContMDiffAt I₀ (I₀).tangent ∞ (fun q => TotalSpace.mk' E q (W q)) (γ 0)
      from start.symm ▸ hW).comp 0 sm
  have d := metric_along_deriv g₀ D met sm (smooth_killing_rate (hs := hs) hT sm) sw
  rw [killing_rate met ht hT hk hs geo.1 op hz,
    section_rate D W sm (by rw [show maximalGeodesic D hs u 0 = p from start]; exact hW)] at d
  have er : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t =>
      G.form (γ t) (D T (γ t) (v t)) (W (γ t)) := by
    filter_upwards [op.mem_nhds hz,near] with s ds h
    obtain ⟨r,hr⟩ := h
    let z := (maximalGeodesicFlow D hs).flow s u
    have mem : z.1 ∈ S := ((leaf _ hp).2.2.2.2 _ ne s ds).1
    have tang : G.form z.1 (N z.1) z.2 = 0 := (planes _ hp _ ne).1 s ds
    have pair := (incident_original N mem).derivative met hT leaf z.2 tang
    let f := fun w : TM => G.form w.1 (D T w.1 w.2) (W w.1)
    change 0 = f (tangentLift (E := E) γ s)
    rw [show tangentLift (E := E) γ s = z from geo.2 ds]
    change 0 = G.form z.1 (D T z.1 z.2) (W z.1)
    rw [show W z.1 = r • N z.1 from hr,map_smul,pair,smul_zero]
  have eq := (d.congr_of_eventuallyEq er).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  let f := fun z : TM =>
    G.form z.1 (-curvatureTensor D hs ht z.1 (T z.1) z.2 z.2) (W z.1) +
    G.form z.1 (D T z.1 z.2) (D W z.1 z.2)
  change f (tangentLift (E := E) γ 0) = 0 at eq
  rw [init] at eq
  change G.form p (-curvatureTensor D hs ht p (T p) e e) (W p) +
    G.form p (D T p e) (D W p e) = 0 at eq
  simpa only [w0,ha,map_neg,neg_apply,map_smul,
    (incident_original N hp).derivative met hT leaf e ne,smul_zero,add_zero,neg_eq_zero] using eq

/-! The screen Jacobi coefficient doubles as the missing trace term in
the logarithmic derivative of the Killing norm. All data here are on the leaf. -/

variable {z : TangentBundle 𝓘(ℝ,E) M}

include met ht hT hk leaf dim pos in
theorem screen_square (sc : Screen g₀ T N S z) :
    square g₀ (action D T z) = normT g₀ T z.1 * (logRate g₀ D T z)^2 := by
  obtain ⟨mem,ne,te,unit⟩ := sc
  obtain ⟨b,fr⟩ := screen_at G dim (leaf _ mem).1 (leaf _ mem).2.1 ne
    (by rw [unit]; exact one_pos)
  have ae := (incident_original N mem).derivative met hT leaf z.2 ne
  have aa : G.form z.1 (D T z.1 z.2) z.2 = 0 := by linarith only [skew met ht hk z.2 z.2]
  have sq := transverse_square fr (leaf _ mem).2.2.1 te ae aa
  have eq : -G.form z.1 (along D T T z.1) z.2 =
      G.form z.1 (D T z.1 z.2) (T z.1) := by
    unfold along
    linarith only [skew met ht hk z.2 (T z.1)]
  have nn := (pos _ mem).ne'
  change G.form z.1 (D T z.1 z.2) (D T z.1 z.2) =
    G.form z.1 (T z.1) (T z.1) * (-G.form z.1 (along D T T z.1) z.2 /
      G.form z.1 (T z.1) (T z.1))^2
  rw [eq,div_pow,sq]
  field_simp

include met ht hT hk leaf dim pos ein planes in
theorem normal_line (sc : Screen g₀ T N S z) :
    curvatureTensor D hs ht z.1 (normal N τ z.1) z.2 z.2 =
      normalRate g₀ D hs ht T Λ z • normal N τ z.1 := by
  obtain ⟨mem,ne,te,unit⟩ := sc
  obtain ⟨b,fr⟩ := screen_at G dim (leaf _ mem).1 (leaf _ mem).2.1 ne
    (by rw [unit]; exact one_pos)
  have pt := pos _ mem
  obtain ⟨P,line,eq⟩ := transverse_einstein met ht fr unit (leaf _ mem).2.2.1 te pt ein
    (generator_pair met ht hT hk leaf mem) (horizontal_pair met ht hT hk leaf planes mem ne)
  have rate : normalRate g₀ D hs ht T Λ z = P := by
    unfold normalRate normT
    rw [eq,mul_div_cancel_left₀ _ pt.ne']
    ring
  unfold normal
  rw [rate,map_smul,smul_apply,smul_apply,line,smul_comm]

include met ht hT hk leaf dim pos in
theorem screen_acceleration (hscr : Screen g₀ T N S z) :
    G.form z.1 (D (along D T T) z.1 z.2) z.2 =
      normT g₀ T z.1 * ((Λ - 2 * normalRate g₀ D hs ht T Λ z) - logRate g₀ D T z ^ 2) := by
  have sq : G.form z.1 (D T z.1 z.2) (D T z.1 z.2) =
      normT g₀ T z.1 * (logRate g₀ D T z)^2 :=
    screen_square met ht hT hk leaf dim pos hscr
  have h := congrArg (fun v => G.form z.1 v z.2) (acceleration_curvature met hs ht hT hk z.2)
  simp only [map_sub,sub_apply] at h
  have cross := skew met ht hk (D T z.1 z.2) z.2
  have nz : normT g₀ T z.1 ≠ 0 := (pos _ hscr.1).ne'
  unfold normalRate
  rw [h,mul_sub (normT g₀ T z.1) (Λ - _),← sq]
  field_simp
  linarith only [cross]

end TruthMines.Results.StationaryNullConfinement
