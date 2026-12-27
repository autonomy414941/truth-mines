module

public import TruthMines.Results.StationaryNullConfinement.TidalLimit
public import TruthMines.Results.StationaryNullConfinement.Riccati
public import TruthMines.Results.StationaryNullConfinement.Comparison

/-! A common positive time on the actual geodesics of nearby phases.
Reversing a unit tangent yields the second half of the slope bound. -/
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
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (dim : Module.finrank ℝ E = 4)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)

variable {z : TangentBundle 𝓘(ℝ,E) M} {K : Set M} {u : ℕ → TangentBundle 𝓘(ℝ,E) M}

include split met ht hT hk dim ein in
theorem window_near (K : Set M) (zero : normT g₀ T z.1 = 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ y in 𝓝 z, Confined g₀ D hs T τ Φ K y →
      Icc 0 b ⊆ geodesicTimeDomain D hs y ∧
      Window (fun t => normT g₀ T (orbit D hs y t).1)
        (fun t => logRate g₀ D T (orbit D hs y t)) b
        (-(Λ - 2*(polar D hs ht T τ z + δ))) := by
  have pn := tidal_near split met ht hT hk dim ein K zero hd
  obtain ⟨b,hb,near⟩ := near_zero pn D hs
  refine ⟨b,hb,?_⟩
  filter_upwards [near] with y hy cy
  refine ⟨fun _ h => (hy _ h).1,?_⟩
  intro t dt
  have ds := (hy t dt).1
  have conf := along_leaf met ht hT hk cy ds
  have bd := (hy t dt).2 conf
  obtain ⟨dw,dx⟩ := actual_ode met ht hT hk dim (Λ := Λ) cy ds
  refine ⟨conf.positive,dx,_,?_,dw⟩
  linarith only [bd]

include split met ht hT hk dim ein in
theorem floor_near (K : Set M) (zero : normT g₀ T z.1 = 0) :
    ∃ m : ℝ, ∀ᶠ y in 𝓝 z, Confined g₀ D hs T τ Φ K y → m ≤ logRate g₀ D T y := by
  obtain ⟨b,hb,wn⟩ := window_near split met ht hT hk dim ein K zero (δ := 1) one_pos
  refine ⟨-(b^2*|-(Λ - 2*(polar D hs ht T τ z + 1))|+1)/b,?_⟩
  filter_upwards [wn] with y hy cy
  have l := (hy cy).2.floor hb
  simpa only [orbit_zero] using l

theorem reverse_confined (h : Confined g D hs T τ Φ K z) :
    Confined g D hs T τ Φ K (scaleVector (-1) z) := by
  obtain ⟨N,S,l,pl,iv,sub,ps,m,a,b,c⟩ := h
  refine ⟨N,S,l,pl,iv,sub,ps,m,?_,?_,?_⟩
  · change g.form z.1 (N z.1) ((-1 : ℝ) • z.2) = 0
    rw [map_smul,a,smul_zero]
  · change g.form z.1 (T z.1) ((-1 : ℝ) • z.2) = 0
    rw [map_smul,b,smul_zero]
  · change g.form z.1 ((-1 : ℝ) • z.2) ((-1 : ℝ) • z.2) = 1
    rw [map_smul,map_smul,smul_apply,c,smul_eq_mul,smul_eq_mul]
    norm_num

include split met ht hT hk dim ein in
theorem rate_cluster (h : ∀ n, Confined g₀ D hs T τ Φ K (u n))
    (tu : Tendsto u atTop (𝓝 z)) (zero : normT g₀ T z.1 = 0) :
    ∃ (r : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => logRate g₀ D T (u (φ n))) atTop (𝓝 r) := by
  obtain ⟨l,low⟩ := floor_near split met ht hT hk dim ein K zero
  obtain ⟨q,high⟩ := floor_near split met ht hT hk dim ein K (z := scaleVector (-1) z) zero
  have tv : Over (fun n => (u n).1) z.1 (fun n => (u n).2) z.2 := tu
  have neg : Tendsto (fun n => scaleVector (-1) (u n)) atTop (𝓝 (scaleVector (-1) z)) :=
    tv.smul (tendsto_const_nhds (x := (-1 : ℝ)))
  have e : ∀ᶠ n in atTop, logRate g₀ D T (u n) ∈ Icc l (-q) := by
    filter_upwards [tu.eventually low,neg.eventually high] with n hn hr
    have lq := hr (reverse_confined (h n))
    have eq : logRate g₀ D T (scaleVector (-1) (u n)) = -logRate g₀ D T (u n) := by
      unfold logRate scaleVector
      dsimp only
      rw [map_smul,smul_eq_mul]
      ring
    exact ⟨hn (h n),le_neg.mpr (by rwa [eq] at lq)⟩
  obtain ⟨r,_,φ,m,c⟩ := isCompact_Icc.tendsto_subseq' (x := fun n => logRate g₀ D T (u n))
    e.frequently
  exact ⟨r,φ,m,c⟩

/-! The second Riccati slope comes from a smooth pairing with a transverse
test vector. It avoids differentiating a normal field on the closure. -/

open Jacobi

/- Along the limiting geodesic the ratio can be differentiated even
before knowing whether its denominator stays nonzero globally. -/
include met ht hT hk in
omit [T2Space M] in
theorem ratio_rate {γ : ℝ → M} {J : Set ℝ} (geo : IsGeodesicOn D γ J)
    (op : IsOpen J) (t : ℝ) (dt : t ∈ J)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (W : Field) (hW : ContMDiffAt I₀ (I₀).tangent ∞
      (fun q => TotalSpace.mk' E q (W q)) (γ t))
    (unit : G.form (γ t) (T (γ t)) (W (γ t)) = 1)
    {P a : ℝ}
    (ev : G.form (γ t) (curvatureTensor D hs ht (γ t) (T (γ t)) (curveVelocity (I := I₀) γ t)
      (curveVelocity (I := I₀) γ t)) (W (γ t)) = P)
    (line : D T (γ t) (curveVelocity (I := I₀) γ t) = a • T (γ t)) :
    HasDerivAt (fun s => G.form (γ s) (D T (γ s) (curveVelocity (I := I₀) γ s)) (W (γ s)) /
      G.form (γ s) (T (γ s)) (W (γ s))) (-P-a^2) t := by
  have hg := geo.1.contMDiffAt (op.mem_nhds dt)
  have num := metric_along_deriv g₀ D met hg (smooth_killing_rate (hs := hs) hT hg)
    (W := fun t => W (γ t)) (hW.comp t hg)
  rw [killing_rate met ht hT hk hs geo op dt, section_rate D W hg hW] at num
  have den := pairing_rate met hg (hT _) hW
  convert num.div den (by rw [unit]; exact one_ne_zero) using 1
  rw [line]
  simp only [map_neg,neg_apply,ev,map_smul,smul_apply,smul_eq_mul,unit]
  ring

include split met ht hT hk in
theorem limiting_slope {P : ℝ}
    (ev : curvatureTensor D hs ht z.1 (T z.1) z.2 z.2 = P • T z.1)
    (line : D T z.1 z.2 = pivot D T τ z • T z.1)
    (zero : normT g₀ T z.1 = 0) {C : ℝ} (c : C < 2*P) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), let y := orbit D hs z t
      D T y.1 y.2 = pivot D T τ y • T y.1 →
      C*t + 2 * pivot D T τ y < 2 * pivot D T τ z := by
  let γ := maximalGeodesic D hs z
  let α := tangentLift (E := E) γ
  have geo := maximalGeodesic_spec D hs z
  have op := geodesicTimeDomain_open D hs z
  have dt := geodesicTimeDomain_zero D hs z
  have init : α 0 = z := maximalGeodesic_initial D hs z
  have nt : T (γ 0) ≠ 0 := by
    intro e
    have tt := clock_unit split (γ 0)
    rw [e,map_zero] at tt
    exact zero_ne_one tt
  have null : G.form (γ 0) (T (γ 0)) (T (γ 0)) = 0 := by
    change normT g₀ T (α 0).1 = 0
    rw [init,zero]
  obtain ⟨v,_,pair⟩ := dual_timelike G nt null
  let W := extend E v
  have unit : G.form (γ 0) (T (γ 0)) (W (γ 0)) = 1 := by
    simpa only [W,extend_apply_self] using pair
  have r : curvatureTensor D hs ht (α 0).1 (T (α 0).1) (α 0).2 (α 0).2 = P • T (α 0).1 :=
    by rw [init,ev]
  let a := pivot D T τ z
  have l : D T (α 0).1 (α 0).2 = a • T (α 0).1 := by rw [init]; exact line
  have hw := contMDiffAt_extend (k := ∞) I₀ E v
  have pairR : G.form (α 0).1 (curvatureTensor D hs ht (α 0).1 (T (α 0).1)
      (α 0).2 (α 0).2) (W (α 0).1) = P := by
    rw [r,map_smul,smul_apply,show G.form (α 0).1 (T (α 0).1) (W (α 0).1) = 1 from unit,
      smul_eq_mul,mul_one]
  have d := ratio_rate met ht hT hk geo.1 op 0 dt hs W hw unit (P := P) (a := a) pairR l
  let f := fun u : TM => G.form u.1 (D T u.1 u.2) (W u.1) / G.form u.1 (T u.1) (W u.1)
  let b := fun u : TM => G.form u.1 (T u.1) (W u.1)
  have f0 : f (α 0) = a := by
    unfold f
    rw [l,map_smul,smul_apply,smul_eq_mul,
      show G.form (α 0).1 (T (α 0).1) (W (α 0).1) = 1 from unit,mul_one,div_one]
  have ds : HasDerivAt (fun t => C*t + 2*f (α t)) (C*1 + 2*(-P-a^2)) 0 :=
    ((hasDerivAt_id' 0).const_mul C).add (d.const_mul 2)
  have nd : C*1 + 2*(-P-a^2) < 0 := by linarith only [c,sq_nonneg a]
  have cc : ContinuousAt (fun t => b (α t)) 0 :=
    (pairing_rate met (geo.1.1.contMDiffAt (op.mem_nhds dt)) (hT _) hw).continuousAt
  have nz : b (α 0) ≠ 0 := unit.trans_ne one_ne_zero
  filter_upwards [ds.tendsto_slope_zero_right.eventually (gt_mem_nhds nd),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (op.mem_nhds dt),
    (cc.eventually_ne nz).filter_mono nhdsWithin_le_nhds] with t neg tp mem ne
  have ht' : 0 < t := tp
  have atT : orbit D hs z t = α t := (geo.2 mem).symm
  rw [atT]
  dsimp only
  intro hy
  have fy : f (α t) = pivot D T τ (α t) := by
    unfold f
    rw [hy,map_smul,smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ ne]
  simp only [zero_add,mul_zero,f0,fy,smul_eq_mul] at neg
  exact sub_neg.mp (neg_of_mul_neg_right neg (inv_pos.mpr ht').le)

end TruthMines.Results.StationaryNullConfinement
