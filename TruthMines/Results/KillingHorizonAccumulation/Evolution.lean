module

public import TruthMines.Results.KillingHorizonAccumulation.Tidal
public import TruthMines.Results.StationaryNullConfinement.ShortArc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import TruthMines.Results.StationaryNullConfinement.Comparison

/-! Differentiating the intrinsic coefficient in a local test frame.
No global section of the complementary null line is required. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
open TruthMines.Results.StationaryNullConfinement
namespace TruthMines.Results.KillingHorizonAccumulation

private theorem angle_bound {w Λ a d : ℝ} (hw : 0 < w) (eq : w^2 = 3*Λ)
    (h : 2*d ≤ -(Λ + 3*a^2)) :
    1 / (1 + (3*a/w)^2) * (3*d/w) ≤ -w/2 := by
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  field_simp
  nlinarith only [h,eq]

private theorem width {I : Set ℝ} {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (ord : I.OrdConnected)
    (df : ∀ x ∈ I, ∃ d : ℝ, HasDerivAt f d x ∧ 2*d ≤ -(Λ + 3*(f x)^2))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (b-a) * Real.sqrt (3*Λ) < 2 * Real.pi := by
  let w := Real.sqrt (3*Λ)
  have hw : 0 < w := by unfold w; positivity
  by_cases h : a ≤ b
  · let F (x : ℝ) := Real.arctan (3*f (a+x)/w)
    have test (x : ℝ) (hx : x ∈ Icc 0 (b-a)) :
        ∃ r ≤ -w/2, HasDerivAt F r x := by
      obtain ⟨d,hd,le⟩ := df (a+x) (ord.out ha hb
        ⟨le_add_of_nonneg_right hx.1,by linarith only [hx.2]⟩)
      have u : HasDerivAt (fun y => f (a+y)) d x := by
        have d0 := hd.comp x ((hasDerivAt_id' x).const_add a)
        rw [mul_one] at d0
        exact d0
      exact ⟨_,angle_bound hw (Real.sq_sqrt (by positivity)) le,
        ((u.const_mul 3).div_const w).arctan⟩
    have up := drop_bound (sub_nonneg.mpr h) test
    have lo : -(Real.pi / 2) < F (b-a) := Real.neg_pi_div_two_lt_arctan _
    have hi : F 0 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    change (b-a)*w < _
    linarith only [up,lo,hi]
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp h).le) hw.le).trans_lt
      (by positivity)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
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
  (dim : Module.finrank ℝ E = 4)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)
  (sat : Saturated G.toPseudoRiemannianMetric D hs T S)

/-- Unit directions at a singular point, with the conserved momentum zero. -/
def Phase (g : PseudoRiemannianMetric I₀ M) (T : Field) (S : Set M) (z : TM) : Prop :=
  z.1 ∈ bad E S ∧ g.form z.1 (T z.1) z.2 = 0 ∧ g.form z.1 z.2 z.2 = 1

variable {z : TangentBundle 𝓘(ℝ,E) M} {s : ℝ}

include met ht hT hk nt sat in
theorem transport (hz : Phase g₀ T S z) (dt : s ∈ geodesicTimeDomain D hs z) :
    Phase g₀ T S (orbit D hs z s) :=
  ⟨(bad_saturated met ht hT hk nt sat z.1 hz.1).2 z.2 hz.2.1 s dt,
    (orbit_momentum met ht hT hk dt).trans hz.2.1,(orbit_square met dt).trans hz.2.2⟩

include met ht hT hk nt dim ein sat in
theorem line (hz : Phase g₀ T S z) :
    D T z.1 z.2 = slope D T z • T z.1 :=
  slope_spec met ht hT hk nt dim ein sat hz.1 hz.2.2 hz.2.1

include met ht hT hk nt dim ein sat in
theorem riccati (hz : Phase g₀ T S z) (ds : s ∈ geodesicTimeDomain D hs z) :
    let a := fun t => slope D T (orbit D hs z t)
    ∃ d : ℝ, HasDerivAt a d s ∧ 2*d ≤ -(Λ + 3*(a s)^2) := by
  let γ := maximalGeodesic D hs z
  let α := tangentLift (E := E) γ
  let a := slope D T (α s)
  have geo := maximalGeodesic_spec D hs z
  have op := geodesicTimeDomain_open D hs z
  have ph (t) (dt : t ∈ geodesicTimeDomain D hs z) : Phase g₀ T S (α t) := by
    rw [show α t = orbit D hs z t from geo.2 dt]
    exact transport met ht hT hk nt sat hz dt
  have y := ph s ds
  obtain ⟨b,fr⟩ := screen_at G dim (nt (α s).1) (null_limit hT sat y.1.1) y.2.1
    (by rw [y.2.2]; exact one_pos)
  let W := extend E (b 1)
  have u : G.form (α s).1 (T (α s).1) (W (α s).1) = 1 := by
    unfold W
    rw [extend_apply_self,← fr.1,fr.pair]
    rfl
  let P := G.form (α s).1 (curvatureTensor D hs ht (α s).1 (T (α s).1)
    (α s).2 (α s).2) (b 1)
  have rate : Λ + a^2 ≤ 2*P := tidal met ht hT hk nt ein sat y.1 fr y.2.2
    (line met ht hT hk nt dim ein sat y)
  have hw := contMDiffAt_extend (k := ∞) I₀ E (b 1)
  have r : G.form (α s).1 (curvatureTensor D hs ht (α s).1 (T (α s).1)
      (α s).2 (α s).2) (W (α s).1) = P := by unfold W; rw [extend_apply_self]
  have d := ratio_rate met ht hT hk geo.1 op s ds hs W hw u (P := P) (a := a) r
    (line met ht hT hk nt dim ein sat y)
  refine ⟨-P-a^2,?_,?_⟩
  · let den := fun t => G.form (α t).1 (T (α t).1) (W (α t).1)
    have cc : ContinuousAt den s :=
      (pairing_rate met (geo.1.1.contMDiffAt (op.mem_nhds ds)) (hT _) hw).continuousAt
    apply d.congr_of_eventuallyEq
    filter_upwards [op.eventually_mem ds,cc.eventually_ne (show den s ≠ 0 from
      u.trans_ne one_ne_zero)] with t dt ne
    change slope D T (orbit D hs z t) =
      G.form (α t).1 (D T (α t).1 (α t).2) (W (α t).1) / den t
    rw [← show α t = orbit D hs z t from geo.2 dt,line met ht hT hk nt dim ein sat (ph _ dt),
      map_smul,smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ ne]
  · dsimp only
    rw [← show α s = orbit D hs z s from geo.2 ds]
    change 2*(-P-a^2) ≤ -(Λ+3*a^2)
    linarith only [rate]

include met ht hT hk nt dim ein sat in
theorem span_bound (pos : 0 < Λ) (hz : Phase g₀ T S z) :
    let I := geodesicTimeDomain D hs z
    ∀ a ∈ I, ∀ b ∈ I, (b-a) * Real.sqrt (3*Λ) < 2*Real.pi :=
  fun _ ha _ hb => width pos (geodesicTimeDomain_interval D hs z)
    (fun _ h => riccati met ht hT hk nt dim ein sat hz h) ha hb

end TruthMines.Results.KillingHorizonAccumulation
