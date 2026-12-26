module

public import TruthMines.Results.VacuumSimilarityRigidity.PositiveBulk
import Mathlib.Tactic.Linarith

/-! # One curvature budget for every finite family of patches -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
open NullOptics
variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
variable (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0)
variable (r : Region g D)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht
local notation "J" => current g D hs ht r.observer
local notation "ρ" => energy g D hs ht r.observer

theorem truncate_below {K : Set M} (hk : IsCompact K) (hu : K ⊆ r.domain) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ K, 2*a ≤ r.s p := by
  rcases K.eq_empty_or_nonempty with he | hn
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x, hx, le⟩ := hk.exists_isMinOn hn (r.smooth_s.continuousOn.mono hu)
  refine ⟨r.s x / 2, half_pos (r.s_pos x (hu hx)), ?_⟩
  intro p hp
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact le hp

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]
local notation "μ" => chartMeasure g.toPseudoRiemannianMetric r.chart

include hc in
theorem cost_integrable : Integrable (cost hs ht r) μ := by
  have hcst := (continuous_directional hc ht r.smooth_φ
    (current_smooth g D hs ht _ r.smooth_T)).abs
  have hsub : tsupport (cost hs ht r) ⊆ tsupport (fun p => 1 - r.φ p) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro p hp
    by_contra h
    have hf : r.φ =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [locally_zero h] with q hq
      exact (sub_eq_zero.mp hq).symm
    apply hp
    unfold cost
    rw [same_deriv hf, mvfderiv_const]
    simp
  exact chartMeasure_integrable_of_hasCompactSupport _ r.chart_ok hcst
    (r.base_compact.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub)
    (hsub.trans r.base_in_chart)

include hc in
theorem supply_integral {a : ℝ} (ha : 0 < a) :
    Integrable (fun p => expansion D (cut r a • J) p + cost hs ht r p) μ ∧
    (∫ p, expansion D (cut r a • J) p + cost hs ht r p ∂μ) = ∫ p, cost hs ht r p ∂μ := by
  obtain ⟨hk, hu⟩ := cut_compact r ha
  have dj := current_smooth g D hs ht _ r.smooth_T
  have df := cut_smooth r ha
  have hi := integrable_divergence hc ht r.chart_ok df dj hk (hu.trans r.in_chart)
  have hcost := cost_integrable hs ht hc r
  have hsub := support_times (cut r a) J
  have hX : HasCompactSupport (cut r a • J) :=
    hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub
  refine ⟨hi.add hcost, ?_⟩
  rw [integral_add hi hcost, integral_divergence hc ht r.chart_ok
    (X := cut r a • J) (df.smul_section dj) hX (hsub.trans (hu.trans r.in_chart)), zero_add]

include hc hr in
/-- There is no boundary regularity assumption on the future end. We can
first truncate below any compact set and then discard all other bulk terms. -/
theorem compact_energy_bound {K : Set M} (hk : IsCompact K) (hu : K ⊆ r.domain)
    (hφ : ∀ p ∈ K, r.φ p = 1) :
    IntegrableOn ρ K μ ∧
    (∫ p in K, ρ p ∂μ) ≤ (∫ p, cost hs ht r p ∂μ) / (1 - 12*r.c) := by
  obtain ⟨a,ha,hK⟩ := truncate_below r hk hu
  let B (p : M) := expansion D (cut r a • J) p + cost hs ht r p
  obtain ⟨hi,he⟩ := supply_integral hs ht hc r ha
  have hi' : Integrable B μ := hi
  have hpos : 0 < 1 - 12*r.c := sub_pos.mpr r.rate.2
  have bound (p : M) (hp : p ∈ K) : ρ p ≤ B p / (1 - 12*r.c) := by
    have h := bulk_bound hs ht hc hr r ha (hu hp)
    rw [hφ p hp, ramp_one ha (hK p hp), one_mul, one_mul, mul_comm] at h
    exact (le_div_iff₀ hpos).mpr h
  have hb := hi'.div_const (1 - 12*r.c)
  have hs' : IntegrableOn ρ K μ := by
    refine (hb.integrableOn (s := K)).mono'
      (energy_smooth g D hs ht _ r.smooth_T).continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with p hp
    rw [Real.norm_of_nonneg (energy_nonneg hs ht hc hr r (hu hp))]
    exact bound p hp
  refine ⟨hs', ?_⟩
  calc
    _ ≤ ∫ p in K, B p / (1 - 12*r.c) ∂μ :=
      setIntegral_mono_on hs' hb.integrableOn hk.measurableSet bound
    _ ≤ ∫ p, B p / (1 - 12*r.c) ∂μ :=
      setIntegral_le_integral hb (Eventually.of_forall fun p =>
        div_nonneg (nonneg_supply hs ht hc hr r ha p) hpos.le)
    _ = _ := by rw [integral_div, show (∫ p, B p ∂μ) = _ from he]

end TruthMines.Results.VacuumSimilarityRigidity
