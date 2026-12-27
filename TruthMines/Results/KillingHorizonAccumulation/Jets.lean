module

public import TruthMines.Results.KillingHorizonAccumulation.Transport
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Tactic.Linarith

/-! Two vanishing jets of the Killing norm at a cluster. The normal
calculation includes the transverse second derivative. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
open TruthMines.Results.StationaryNullConfinement
namespace TruthMines.Results.KillingHorizonAccumulation

/-- Accumulation, including one-sided accumulation, kills the first
two derivatives. No Taylor series or analyticity. -/
private theorem vanishing {f j : ℝ → ℝ} {a : ℝ} (z : f 0 = 0)
    (hit : ∃ᶠ x in 𝓝[≠] (0 : ℝ), f x = 0)
    (d : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (-2 * j x) x) (e : HasDerivAt j a 0) :
    j 0 = 0 ∧ a = 0 := by
  have h : ∃ᶠ x in 𝓝[≠] (0 : ℝ), j x = 0 := by
    rw [frequently_nhdsWithin_iff]
    intro neg
    obtain ⟨l,r,h0,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.and neg)
    let good (t : ℝ) (ht : t ∈ Ioo l r) := sub ht
    have step (x y : ℝ) (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
        (xy : x < y) (eq : f x = f y) : ∃ c ∈ Ioo x y, j c = 0 := by
      have loc := Icc_subset_Ioo hx.1 hy.2
      obtain ⟨c,hc,zc⟩ := exists_deriv_eq_zero xy
        (fun t ht => (good t (loc ht)).1.continuousAt.continuousWithinAt) eq
      rw [(good c (loc (Ioo_subset_Icc_self hc))).1.deriv] at zc
      exact ⟨c,hc,by linarith only [zc]⟩
    obtain ⟨t,⟨zt,nt⟩,ht⟩ := ((frequently_nhdsWithin_iff.mp hit).and_eventually
      (isOpen_Ioo.eventually_mem h0)).exists
    rcases lt_or_gt_of_ne (show t ≠ 0 from nt) with lt|gt
    · obtain ⟨c,hc,jc⟩ := step _ _ ht h0 lt (zt.trans z.symm)
      exact (good c ⟨ht.1.trans hc.1,hc.2.trans h0.2⟩).2 ⟨jc,hc.2.ne⟩
    · obtain ⟨c,hc,jc⟩ := step _ _ h0 ht gt (z.trans zt.symm)
      exact (good c ⟨h0.1.trans hc.1,hc.2.trans ht.2⟩).2 ⟨jc,hc.1.ne'⟩
  have z1 := d.self_of_nhds.deriv.symm.trans (deriv_zero_of_frequently_const hit)
  exact ⟨by linarith only [z1],e.deriv.symm.trans (deriv_zero_of_frequently_const h)⟩

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M}
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (nt : ∀ x, T x ≠ 0)
  (sat : Saturated G.toPseudoRiemannianMetric D hs T S)

local notation "V" => TangentSpace I₀ p

include met ht hT hk nt sat in
theorem jets (hp : p ∈ bad E S) (v : V)
    (tv : G.form p (T p) v = 0 ∨ G.form p (T p) v = 1) :
    G.form p (along D T T p) v = 0 ∧ G.form p (D (along D T T) p v) v = 0 := by
  let z := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs z
  let B := along D T T
  let X := fun t => G.form (γ t) (T (γ t)) (T (γ t))
  let j := fun y : TM => G.form y.1 (B y.1) y.2
  let k := fun y : TM => G.form y.1 (D B y.1 y.2) y.2
  let a := tangentLift (E := E) γ
  have init : a 0 = z := maximalGeodesic_initial D hs z
  have zero : X 0 = 0 := by
    change normT g₀ T (a 0).1 = 0
    rw [init]
    exact null_limit hT sat hp.1
  have geo := (maximalGeodesic_spec D hs z).1
  have op := geodesicTimeDomain_open D hs z
  have d0 := geodesicTimeDomain_zero D hs z
  have hit : ∃ᶠ t in 𝓝[≠] (0 : ℝ), X t = 0 := by
    rcases tv with h|h
    · apply Eventually.frequently
      filter_upwards [(op.eventually_mem d0).filter_mono nhdsWithin_le_nhds] with t dt
      exact (bad_saturated met ht hT hk nt sat _ ((bad_saturated met ht hT hk nt sat p hp).2
        v h t dt)).1
    · exact (transverse_hits met ht hT hk sat hp v h).mono fun _ h => (sat _ h).1
  have dx : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt X (-2*j (a t)) t := by
    filter_upwards [op.eventually_mem d0] with t dt
    exact norm_rate met ht hT hk (geo.1.contMDiffAt (op.mem_nhds dt))
  have dj : HasDerivAt (j ∘ a) (k (a 0)) 0 :=
    velocity_rate met geo op d0 B (acceleration_smooth hs hT)
  have h := vanishing (j := j ∘ a) zero hit dx dj
  change j (a 0) = 0 ∧ k (a 0) = 0 at h
  rw [init] at h
  exact h

include met ht hT hk nt sat in
theorem affine (hp : p ∈ bad E S) : D T p (T p) = 0 := by
  obtain ⟨w,_,tw⟩ := dual_timelike G (nt p) (null_limit hT sat hp.1)
  obtain ⟨r,hr⟩ := normal_of_tests (g := g₀) (w := along D T T p) (nt p)
    (fun v h => (jets met ht hT hk nt sat hp v (Or.inl h)).1)
  have hz := (jets met ht hT hk nt sat hp w (Or.inr tw)).1
  rw [hr,map_smul,smul_apply,smul_eq_mul,tw,mul_one] at hz
  exact hr.trans (by rw [hz,zero_smul])

include met ht hT hk nt sat in
theorem normal_square (hp : p ∈ bad E S) (v : V)
    (tv : G.form p (T p) v = 0 ∨ G.form p (T p) v = 1) :
    G.form p (curvatureTensor D hs ht p v (T p) (T p)) v =
      G.form p (D T p v) (D T p v) := by
  rw [acceleration_curvature met hs ht hT hk,map_sub,sub_apply,
    (jets met ht hT hk nt sat hp v tv).2]
  linarith only [skew met ht hk (D T p v) v]

end TruthMines.Results.KillingHorizonAccumulation
