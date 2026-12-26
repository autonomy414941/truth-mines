module
public import TruthMines.Results.WilsonAdjointEdge.LogBounds
public import TruthMines.Results.WilsonAdjointEdge.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Lower exponential rate and eventual positivity from a fixed family of windows. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


open Gibbs Real

variable {L : ℕ → ℕ+} {E β : ℕ → ℝ} {B M a : ℝ}

def scaled (L : ℕ+) (β E : ℝ) := log (density L β E) * E^2 / |log E|

theorem near_ball (hm : ballConstant < M) :
    ∃ ρ lam K : ℝ, 0 < ρ ∧ ballEigenvalue < lam ∧ unitVolume * ρ^4 < M ∧
      0 < K ∧ lam/ρ^2 + 4*K^2 ≤ 1 := by
  have hv := unitVolume_pos
  have hb := ballEigenvalue_pos
  change unitVolume * ballEigenvalue^2 < M at hm
  have hg : ballEigenvalue < √(M/unitVolume) := by
    rw [lt_sqrt hb.le]
    exact (lt_div_iff₀ hv).mpr (by rwa [mul_comm])
  obtain ⟨t,ht,ht'⟩ := exists_between hg
  obtain ⟨lam,hl,hl'⟩ := exists_between ht
  have ht0 := hb.trans ht
  have hh : 0 < (1-lam/t)/4 := by
    have h1 : lam/t < 1 := (div_lt_one ht0).mpr hl'
    positivity
  refine ⟨√t,lam,√((1-lam/t)/4),sqrt_pos.mpr ht0,hl,?_,sqrt_pos.mpr hh,?_⟩
  · rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt ht0.le,mul_comm]
    exact (lt_div_iff₀ hv).mp ((lt_sqrt ht0.le).mp ht')
  · rw [sq_sqrt ht0.le,sq_sqrt hh.le]
    linarith

theorem eventual_lower (hb : ∀ j, β j ∈ Icc 0 B) (he : ∀ j, 0 < E j)
    (he' : Tendsto E atTop (𝓝 0))
    (hl : Tendsto (fun j => ((L j).val : ℝ)^2 * E j) atTop atTop)
    (ha : a < -3*ballConstant) :
    ∀ᶠ j in atTop, 0 < density (L j) (β j) (E j) ∧ a < scaled (L j) (β j) (E j) := by
  obtain ⟨M,hm,ha'⟩ := exists_between (show ballConstant < -a/3 by linarith)
  obtain ⟨ρ,lam,K,hρ,hlam,hvol,hk,hk'⟩ := near_ball hm
  have hs : Tendsto (fun j => 2*(K*√(E j))) atTop (𝓝 0) := by
    simpa using ((he'.sqrt.const_mul K).const_mul 2)
  have hr : Tendsto (fun j => ((log (lowerRate B K)-32)*reciprocalLog (E j)-3)*M)
      atTop (𝓝 (-3*M)) := by
    simpa using ((((limit_reciprocal he he').const_mul (log (lowerRate B K)-32)).sub_const 3).mul_const M)
  filter_upwards [admits_eventually he he' hl hρ hlam hvol,
    hs.eventually_lt_const zero_lt_one, he'.eventually_lt_const zero_lt_one,
    (limit_log he he').eventually (eventually_lt_atBot (-log (lowerRate B K)/3)),
    hr.eventually_const_lt (show a < -3*M by linarith)] with j hw h1 h2 h3 h4
  obtain ⟨s,b,h,ho,hpos,hu,hf,hc⟩ := hw
  have hej := he j
  have hbound : free s b + 4*(K*√(E j))^2 ≤ E j := by
    rw [mul_pow K,sq_sqrt hej.le]
    nlinarith [mul_le_mul_of_nonneg_right hk' hej.le]
  have hd := h.lower_density ho hpos hu hbound (by positivity) h1.le (hb j)
  have hh := scaled_lower hej h2 hk (Finset.card_pos.mpr (nonempty_of_unit hu)) hc
    (by rw [lower_log B hk hej]; linarith) hd
  exact ⟨hh.1,h4.trans_le hh.2⟩

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
