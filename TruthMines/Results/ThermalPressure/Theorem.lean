module

public import TruthMines.Results.ThermalPressure.Gap
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Decay

/-!
# A thermal pressure lower bound with vanishing weak-coupling exponent

The result `thermal_pressure` applies to the original four-dimensional
isotropic SU(2) Wilson measure. This is an upper bound on the rate of
decay of the pressure. Proving a positive lower bound in physical units
remains open here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## Slow pressure decay from the nonstationary plaquette spectrum
-/

section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.YangMills4DPlaquetteCorrelationLength
open Filter Topology

private theorem rate_test {A : ℕ → ℝ} {M a B : ℝ} (hp : ∀ n, a < A n)
    (hm : Tendsto (fun n : ℕ => -Real.log (A n - a) / n) atTop (𝓝 M))
    (h : ∀ n : ℕ, A n - a ≤ Real.exp (-B)^n * (A 0-a)) :
    B ≤ M := by
  have ht : Tendsto (fun n : ℕ => B - Real.log (A 0-a) / (n:ℝ)) atTop (𝓝 B) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := Real.log (A 0-a))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub B
  apply le_of_tendsto_of_tendsto ht hm
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hz := Real.log_le_log (sub_pos.mpr (hp n)) (h n)
  rw [Real.log_mul (by positivity) (sub_pos.mpr (hp 0)).ne', Real.log_pow, Real.log_exp] at hz
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (show (0:ℝ) < n by positivity)]
  linarith

/-- A bound on the nonstationary rate in *every* periodic limit forces
a thermal pressure lower bound at each strictly larger exponent. -/
theorem tail_of_rate {β c a B : ℝ} (hβ : 0 < β) (hb : 0 < B) (ha : a < B)
    (h : ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig 2)}, IsEvenTimePeriodicLimit 2 β μ →
      Mesoscopic.DecayBound β μ c a) :
    LowerTail β B := by
  by_contra h0
  obtain ⟨μ,hμ,hg⟩ := pressure_gap hβ hb h0
  obtain ⟨x,M,_,_,ht,hp,_,_,hle,hm⟩ := h hμ
  let ν := Mesoscopic.plaquetteMeasure hμ hβ.le
  have he : x = ν.real {1} := by
    have hu := (Mesoscopic.tending_to_zero ν).add_const (ν.real {1})
    rw [zero_add] at hu
    refine tendsto_nhds_unique ht (hu.congr' ?_)
    exact Eventually.of_forall fun i => (split_correlator hβ.le hμ i).symm
  apply ha.not_ge
  refine le_trans (rate_test hp hm ?_) hle
  intro n
  rw [he]
  simpa only [zero_add] using delay_contraction hβ.le hμ hg 0 n

theorem weak_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop, 0 < β →
      0 < K * Mesoscopic.inverseScale β ∧ LowerTail β (K * Mesoscopic.inverseScale β) := by
  obtain ⟨c,K,_,hk,h⟩ := Mesoscopic.nonstationary_rate (N := 2) (by decide)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (Real.exp 1)] with β hb h1
  intro hβ
  have hi : 0 < Mesoscopic.inverseScale β := Real.rpow_pos_of_pos
    (Mesoscopic.rate_positive h1) _
  exact ⟨by positivity, tail_of_rate hβ (by positivity) (by linarith [mul_pos hk hi] :
    K * Mesoscopic.inverseScale β < 2*K * Mesoscopic.inverseScale β) hb⟩

end

/-!
## An extensive thermal pressure bound with vanishing rate
-/

section

open TruthMines.YangMills4DPlaquetteCorrelationLength
open Filter Topology

/-- On all sufficiently large spatial cubes and at all sufficiently long
periods, independently, the logarithm of the Wilson partition function
ratio Z(t)²/Z(2t) is at least c L³ exp(-t E(β)). The exponent can be taken
to vanish at weak coupling. The prefactor and the two size thresholds
can depend on β. This bounds the bulk activation energy from above. -/
theorem thermal_pressure :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop, E β = K * Mesoscopic.inverseScale β) ∧
      ∀ β : ℝ, 0 < β → Extensive β (E β) := by
  obtain ⟨K,hK,h⟩ := weak_tail
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  let E (β : ℝ) := if hβ : 0 < β then
    if B ≤ β then 2*K * Mesoscopic.inverseScale β else (extensive_exists hβ).choose
    else 1
  have he : ∀ᶠ β : ℝ in atTop, E β = 2*K * Mesoscopic.inverseScale β := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop B] with β hβ h'
    simp only [E,dite_eq_left hβ,ite_eq_left h']
  refine ⟨E,?_,⟨2*K,by positivity,he⟩,?_⟩
  · have ht := Mesoscopic.inverseScale_zero.const_mul (2*K)
    rw [mul_zero] at ht
    exact ht.congr' (EventuallyEq.symm he)
  intro β hβ
  simp only [E,dite_eq_left hβ]
  split
  next hb =>
    obtain ⟨ha,hw⟩ := hB β hb hβ
    rw [mul_assoc]
    exact extensive_of_tail ha hw
  exact (extensive_exists hβ).choose_spec

end

end TruthMines.ThermalPressure
