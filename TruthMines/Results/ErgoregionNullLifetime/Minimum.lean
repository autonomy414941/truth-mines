module

public import TruthMines.Results.ErgoregionNullLifetime.Rates
public import TruthMines.Results.ErgoregionNullLifetime.Frame
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! First and second variations along actual tangent geodesics of the sheet. -/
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

variable (met : g.Compatible D) (ht : D.torsion = 0) (hT : CMDiff ∞ (T% T))
  (hk : g.IsIntrinsicKillingOn T univ) (sheet : NullSheet g D hs T N S)
  (lower : ∀ p ∈ S, m ≤ g.form p (T p) (T p))

include met ht hT hk sheet lower in
theorem minimum_test (hp : p ∈ minima g T S m) (v : TangentSpace I₀ p)
    (hv : g.form p (N p) v = 0) :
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
    filter_upwards [((sheet p hp.1).2.2.1 v hv).2] with t h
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

include sheet in
theorem tangency (hp : p ∈ S) : g.form p (T p) (N p) = 0 := by
  obtain ⟨b,h⟩ := (sheet p hp).2.1
  rw [← h.2.1,← h.1,h.pair]
  rfl

include met hT sheet in
theorem differentiated_tangency (hp : p ∈ S) (v : TangentSpace I₀ p)
    (hv : g.form p (N p) v = 0) : g.form p (D T p v) (N p) = 0 := by
  let u := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs u
  have init := maximalGeodesic_initial D hs u
  have start : γ 0 = p := congrArg (fun z : TM => z.1) init
  have sm := (maximalGeodesic_spec D hs u).1.1.contMDiffAt
    ((geodesicTimeDomain_open D hs u).mem_nhds (geodesicTimeDomain_zero D hs u))
  have hN : CMDiffAt ∞ (T% N) (γ 0) := start.symm ▸ (sheet p hp).1
  have d := pairing_rate met sm (hT _) hN
  obtain ⟨⟨r,hr⟩,stay⟩ := (sheet p hp).2.2.1 v hv
  have z : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => g.form (γ t) (T (γ t)) (N (γ t)) :=
    stay.mono fun _ h => (tangency sheet h).symm
  have eq := (d.congr_of_eventuallyEq z).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  let test := fun w : TM => g.form w.1 (D T w.1 w.2) (N w.1) +
    g.form w.1 (T w.1) (D N w.1 w.2)
  change test (tangentLift (E := E) γ 0) = 0 at eq
  rw [show tangentLift (E := E) γ 0 = u from init] at eq
  change g.form p (D T p v) (N p) + g.form p (T p) (D N p v) = 0 at eq
  simpa only [hr,map_smul,tangency sheet hp,smul_zero,add_zero] using eq

include met ht hT hk sheet in
theorem generator_eigen (hp : p ∈ S) : ∃ a : ℝ, D T p (N p) = a • N p := by
  obtain ⟨b,h⟩ := (sheet p hp).2.1
  have aux (v : TangentSpace I₀ p) (hv : g.form p (N p) v = 0) :
      g.form p (D T p (N p)) v = 0 := by
    linarith only [skew met ht hk (N p) v, differentiated_tangency met hT sheet hp v hv]
  refine ⟨_,h.normal _ (aux _ ?_) (aux _ ?_) (aux _ ?_)⟩
  · rw [← h.1,h.pair]; rfl
  · rw [g.symmetric,tangency sheet hp]
  · rw [← h.1,h.pair]; rfl

include met ht hT hk sheet lower in
theorem normal_acceleration (hp : p ∈ minima g T S m) :
    ∃ a : ℝ, along D T T p = a • N p := by
  obtain ⟨b,h⟩ := (sheet p hp.1).2.1
  have aux (v : TangentSpace I₀ p) (hv : g.form p (N p) v = 0) :=
    (minimum_test met ht hT hk sheet lower hp v hv).1
  refine ⟨_,h.normal _ (aux _ ?_) (aux _ ?_) (aux _ ?_)⟩
  · rw [← h.1,h.pair]; rfl
  · rw [g.symmetric,tangency sheet hp.1]
  · rw [← h.1,h.pair]; rfl

end TruthMines.Results.ErgoregionNullLifetime
