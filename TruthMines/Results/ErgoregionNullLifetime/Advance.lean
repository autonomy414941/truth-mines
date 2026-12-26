module

public import TruthMines.Results.ErgoregionNullLifetime.Growth
public import TruthMines.Results.ErgoregionNullLifetime.Along
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A forward affine step along the generator amplifies the launch velocity. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ m : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)
  {k : TangentSpace 𝓘(ℝ,E) p} (dim : Module.finrank ℝ E = 4)
  (lower : ∀ p ∈ closure S, m ≤ G.form p (T p) (T p))
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)
variable {c : ℝ} (pos : 0 < c) (bound : ∀ p ∈ minima G.toPseudoRiemannianMetric T S m,
    c ≤ rate D T τ Λ m p)

include split met ht hT hk leaf dim lower ein pos bound in
theorem advance (hp : p ∈ minima g₀ T S m)
    (v : TangentSpace I₀ p) (nz : v ≠ 0) (inc : Incident N S p v)
    {z : ℝ} (hz : 0 ≤ z) (init : along D T T p = z • v) :
    let u := TotalSpace.mk' E p v
    ∃ d ∈ geodesicTimeDomain D hs u, 0 < d ∧ ∃ a : ℝ, z + c*d ≤ a ∧
      ∃ q ∈ minima g₀ T S m, along D T T q ≠ 0 ∧
        launch D T q = scaleVector a ((maximalGeodesicFlow D hs).flow d u) := by
  let u := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs u
  let V := curveVelocity (I := I₀) γ
  let B := along D T T
  let J := geodesicTimeDomain D hs u
  have geo := maximalGeodesic_spec D hs u
  have op := geodesicTimeDomain_open D hs u
  have start := geodesicTimeDomain_zero D hs u
  have lift : tangentLift (E := E) γ 0 = u := maximalGeodesic_initial D hs u
  have vn : V 0 ≠ 0 := by
    change (fun w : TM => w.2 ≠ 0) (tangentLift (E := E) γ 0)
    rw [lift]
    exact nz
  have alongMin : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ minima g₀ T S m ∧
      Incident N S (γ s) (V s) := generator_minimum met ht hT hk leaf hp inc
  have line : ∀ᶠ t in 𝓝 (0 : ℝ), V t ≠ 0 → ∃ a : ℝ, B (γ t) = a • V t := by
    filter_upwards [alongMin] with t h n
    exact normal_acceleration met ht hT hk leaf lower h.1 h.2 n
  obtain ⟨b,hb⟩ := scalar_factor met geo.1 op start B (acceleration_smooth hs hT) vn line
  have b0 : b 0 = z := by
    have e : B (γ 0) = z • V 0 := by
      change (fun w : TM => B w.1 = z • w.2) (tangentLift (E := E) γ 0)
      rw [lift]
      exact init
    exact smul_left_injective ℝ vn (hb.self_of_nhds.2.1.symm.trans e)
  have localStep : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ J ∧ γ t ∈ minima g₀ T S m ∧
      V t ≠ 0 ∧ B (γ t) = b t • V t ∧ DifferentiableAt ℝ b t ∧ c ≤ deriv b t := by
    filter_upwards [alongMin,hb,op.mem_nhds start] with t h h' dt
    obtain ⟨w,_,unit,growth⟩ :=
      transverse_bound split met ht hT hk leaf dim lower ein h.1 h.2 h'.1
    have rate := (bound _ h.1).trans growth
    change c ≤ G.form (γ t) (D B (γ t) (V t)) w at rate
    rw [h'.2.2.2,map_smul,smul_apply,unit,smul_eq_mul,mul_one] at rate
    exact ⟨dt,h.1,h'.1,h'.2.1,h'.2.2.1,rate⟩
  obtain ⟨l,r,h0,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp localStep
  obtain ⟨d,dp,dr⟩ := exists_between h0.2
  have int : Icc 0 d ⊆ Ioo l r := fun _ h => ⟨h0.1.trans_le h.1,h.2.trans_lt dr⟩
  have diff : ∀ t ∈ Icc 0 d, DifferentiableAt ℝ b t := fun _ h => (sub (int h)).2.2.2.2.1
  obtain ⟨x,hx,slope⟩ := exists_hasDerivAt_eq_slope b (deriv b) dp
    (fun t h => (diff t h).continuousAt.continuousWithinAt)
    (fun t h => (diff t (Ioo_subset_Icc_self h)).hasDerivAt)
  have rate := (sub (int (Ioo_subset_Icc_self hx))).2.2.2.2.2
  rw [slope,b0,sub_zero,le_div_iff₀ dp] at rate
  obtain ⟨dt,hm,nv,mul,_⟩ := sub (int (right_mem_Icc.mpr dp.le))
  refine ⟨d,dt,dp,b d,by linarith only [rate],γ d,hm,?_,?_⟩
  · have bp : 0 < b d := by linarith only [rate,hz,mul_pos pos dp]
    change B (γ d) ≠ 0
    rw [mul]
    exact smul_ne_zero bp.ne' nv
  · rw [← show tangentLift (E := E) γ d = (maximalGeodesicFlow D hs).flow d u from geo.2 dt]
    exact TotalSpace.ext rfl (heq_of_eq mul)

include split met ht hT hk leaf dim lower ein pos bound in
theorem nonzero_launch (ne : (minima g₀ T S m).Nonempty) :
    ∃ q ∈ minima g₀ T S m, along D T T q ≠ 0 := by
  obtain ⟨p,hp⟩ := ne
  by_cases z : along D T T p = 0
  · obtain ⟨k,nk,inc⟩ := exists_incident (N := N) (fun x hx => (leaf x hx).1) hp.1
    obtain ⟨_,_,_,_,_,q,hq,nq,_⟩ := advance split met ht hT hk leaf dim lower ein pos bound
      hp k nk inc (le_refl 0) (by rw [zero_smul]; exact z)
    exact ⟨q,hq,nq⟩
  exact ⟨p,hp,z⟩

end TruthMines.Results.ErgoregionNullLifetime
