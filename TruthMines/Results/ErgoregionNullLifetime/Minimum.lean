module

public import TruthMines.Results.ErgoregionNullLifetime.Leaves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! First and second variations along actual tangent geodesics of the leaf. -/
@[expose] public noncomputable section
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

private theorem variations {f b : ℝ → ℝ} {a : ℝ}
    (hf : IsLocalMin f 0) (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (-2*b t) t)
    (hb : HasDerivAt b a 0) : b 0 = 0 ∧ a ≤ 0 := by
  have z : b 0 = 0 := by linarith only [hf.deriv_eq_zero,hd.self_of_nhds.deriv]
  refine ⟨z,?_⟩
  by_contra! ha
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < b t := by
    filter_upwards [self_mem_nhdsWithin,
      hb.tendsto_slope_zero_right.eventually (lt_mem_nhds ha)] with t ht h
    simp only [zero_add,z,sub_zero,smul_eq_mul] at h
    exact pos_of_mul_pos_right h (inv_nonneg.mpr (le_of_lt ht))
  obtain ⟨r,hr,ps⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp pos
  obtain ⟨l,u,h0,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hd.and (show ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t from hf))
  obtain ⟨d,dp,du⟩ := exists_between (lt_min (show 0 < r from hr) h0.2)
  have int : Icc 0 d ⊆ Ioo l u :=
    fun _ h => ⟨h0.1.trans_le h.1,h.2.trans_lt (lt_min_iff.mp du).2⟩
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope f (fun t => -2*b t) dp
    (fun _ h => (sub (int h)).1.continuousAt.continuousWithinAt)
    (fun _ h => (sub (int (Ioo_subset_Icc_self h))).1)
  have bx : 0 < b x := ps ⟨hx.1,hx.2.trans (lt_min_iff.mp du).1⟩
  have fd : f 0 ≤ f d := (sub (int (right_mem_Icc.mpr dp.le))).2
  linarith only [bx,hx',div_nonneg (sub_nonneg.mpr fd) (sub_nonneg.mpr dp.le)]

variable {k : TangentSpace 𝓘(ℝ,E) p} (met : g.Compatible D) (ht : D.torsion = 0)
  (hT : CMDiff ∞ (T% T)) (hk : g.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf g D hs T N S) (lower : ∀ p ∈ closure S, m ≤ g.form p (T p) (T p))

include met ht hT hk leaf lower in
theorem minimum_test (hp : p ∈ minima g T S m) (inc : Incident N S p k)
    (nk : k ≠ 0) (v : TangentSpace I₀ p)
    (hv : g.form p k v = 0) :
    g.form p (along D T T p) v = 0 ∧ g.form p (D (along D T T) p v) v ≤ 0 := by
  let u := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs u
  let B := along D T T
  let f := fun s => g.form (γ s) (T (γ s)) (T (γ s))
  let b := fun s => g.form (γ s) (B (γ s)) (curveVelocity (I := I₀) γ s)
  have init := maximalGeodesic_initial D hs u
  have start : γ 0 = p := congrArg (fun z : TM => z.1) init
  have hf : IsLocalMin f 0 := by
    show ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t
    filter_upwards [tangent_stays leaf inc nk v hv] with t h
    dsimp only [f]
    rw [start,hp.2]
    exact lower _ h
  have geo := (maximalGeodesic_spec D hs u).1
  have op := geodesicTimeDomain_open D hs u
  have hz := geodesicTimeDomain_zero D hs u
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (-2*b t) t := by
    filter_upwards [op.mem_nhds hz] with t h
    exact norm_rate met ht hT hk (geo.1.contMDiffAt (op.mem_nhds h))
  have h := variations hf hd (velocity_rate met geo op hz B (acceleration_smooth hs hT))
  let test := fun z : TM => g.form z.1 (B z.1) z.2 = 0 ∧ g.form z.1 (D B z.1 z.2) z.2 ≤ 0
  change test u
  rw [← init]
  exact h

include met ht hT hk leaf lower in
theorem normal_acceleration (hp : p ∈ minima g T S m) (inc : Incident N S p k) (nk : k ≠ 0) :
    ∃ a : ℝ, along D T T p = a • k :=
  normal_of_tests (g := g) nk (fun v hv =>
    (minimum_test met ht hT hk leaf lower hp inc nk v hv).1)

end TruthMines.Results.ErgoregionNullLifetime
