module

public import TruthMines.Results.ErgoregionNullLifetime.Statement
import TruthMines.Results.ErgoregionNullLifetime.Focusing
import TruthMines.Results.ErgoregionNullLifetime.Along
import TruthMines.Results.ErgoregionNullLifetime.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A positive minimum forces an incomplete generator in the acceleration scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
variable (met : g.Compatible D) (ht : D.torsion = 0) (hT : CMDiff ∞ (T% T))
  (hk : g.IsIntrinsicKillingOn T univ) (sheet : NullSheet g D hs T N S)
  (lower : ∀ p ∈ S, m ≤ g.form p (T p) (T p))
  (ein : ∀ x, ricciTensor D hs ht x = Λ • g.form x) (pos : 0 < Λ*m/2)

include met ht hT hk sheet lower ein pos in
private theorem advance (hp : p ∈ minima g T S m)
    (v : TangentSpace I₀ p) (nz : v ≠ 0) (normal : ∃ r : ℝ, v = r • N p)
    {z : ℝ} (hz : 0 ≤ z) (init : along D T T p = z • v) :
    let u := TotalSpace.mk' E p v
    ∃ d ∈ geodesicTimeDomain D hs u, 0 < d ∧ ∃ a : ℝ, z + Λ*m/2*d ≤ a ∧
      ∃ q ∈ minima g T S m, along D T T q ≠ 0 ∧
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
  have alongMin : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ minima g T S m ∧
      ∃ a : ℝ, V s = a • N (γ s) := by
    obtain ⟨r,rfl⟩ := normal
    exact generator_minimum met ht hT hk sheet hp r
  have line : ∀ᶠ t in 𝓝 (0 : ℝ), V t ≠ 0 → ∃ a : ℝ, B (γ t) = a • V t := by
    filter_upwards [alongMin] with t h n
    obtain ⟨r,hr⟩ := h.2
    have nr : r ≠ 0 := fun e => n (by rw [hr,e,zero_smul])
    obtain ⟨s,hs'⟩ := normal_acceleration met ht hT hk sheet lower h.1
    exact ⟨s/r,by rw [hr,smul_smul,div_mul_cancel₀ _ nr]; exact hs'⟩
  obtain ⟨b,hb⟩ := scalar_factor met geo.1 op start B (acceleration_smooth hs hT) vn line
  have b0 : b 0 = z := by
    have e : B (γ 0) = z • V 0 := by
      change (fun w : TM => B w.1 = z • w.2) (tangentLift (E := E) γ 0)
      rw [lift]
      exact init
    exact smul_left_injective ℝ vn (hb.self_of_nhds.2.1.symm.trans e)
  have localStep : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ J ∧ γ t ∈ minima g T S m ∧
      V t ≠ 0 ∧ B (γ t) = b t • V t ∧ DifferentiableAt ℝ b t ∧ Λ*m/2 ≤ deriv b t := by
    filter_upwards [alongMin,hb,op.mem_nhds start] with t h h' dt
    exact ⟨dt,h.1,h'.1,h'.2.1,h'.2.2.1,
      growth_rate met ht hT hk sheet lower ein h.1 h'.1 h.2 h'.2.2.2⟩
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

/-- At least one nonzero null launch misses the exact reciprocal endpoint. -/
public theorem lifetime : Claim.lifetime := by
  intro E M _ _ _ _ _ _ _ _ G D hs ht T N S Λ m met hΛ ein hT hk sheet hm lower ne compact
  let g := G.toPseudoRiemannianMetric
  let K := minima g T S m
  let B := along D T T
  let R := launch D T
  have pos : 0 < Λ*m/2 := by positivity
  have nonempty : ∃ q ∈ K, B q ≠ 0 := by
    obtain ⟨p,hp⟩ := ne
    by_cases z : B p = 0
    · obtain ⟨b,hb⟩ := (sheet p hp.1).2.1
      have nz : N p ≠ 0 := hb.1 ▸ b.ne_zero 0
      obtain ⟨_,_,_,_,_,q,hq,nq,_⟩ := advance met ht hT hk sheet lower ein pos hp
        (N p) nz ⟨1,(one_smul ℝ _).symm⟩ (le_refl 0) (by rw [zero_smul]; exact z)
      exact ⟨q,hq,nq⟩
    exact ⟨p,hp,z⟩
  have cont : Continuous R := (acceleration_smooth hs hT).continuous
  have phase : ∃ u ∈ R '' K, u.2 ≠ 0 := by
    obtain ⟨p,hp,nz⟩ := nonempty
    exact ⟨R p,⟨p,hp,rfl⟩,nz⟩
  have step : ∀ u ∈ R '' K, u.2 ≠ 0 →
      ∃ d ∈ geodesicTimeDomain D hs u, 0 < d ∧ ∃ a : ℝ, 1 + Λ*m/2*d ≤ a ∧
        scaleVector a ((maximalGeodesicFlow D hs).flow d u) ∈ R '' K := by
    rintro _ ⟨p,hp,rfl⟩ nz
    obtain ⟨d,hd,dp,a,ha,q,hq,_,eq⟩ := advance met ht hT hk sheet lower ein pos hp (B p) nz
      (normal_acceleration met ht hT hk sheet lower hp) zero_le_one (one_smul ℝ _).symm
    exact ⟨d,hd,dp,a,ha,q,hq,eq⟩
  obtain ⟨_,⟨p,hp,rfl⟩,nz,absent⟩ :=
    compact_lifetime D hs pos (compact.image cont) phase step
  obtain ⟨r,hr⟩ := normal_acceleration met ht hT hk sheet lower hp
  refine ⟨p,hp,⟨r,?_,hr⟩,?_⟩
  · intro e
    exact nz (hr.trans (by rw [e,zero_smul]))
  · rwa [one_div,inv_div] at absent

end TruthMines.Results.ErgoregionNullLifetime
