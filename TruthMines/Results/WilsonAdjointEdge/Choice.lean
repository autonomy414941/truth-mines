module
public import TruthMines.Results.WilsonAdjointEdge.Loss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choosing the window, amplitude, cap, and level constants before taking the limit. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


open Real

theorem choose_delta {a : ℝ} (ha : -3*ballConstant < a) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < 1-3*δ ∧
      -3*(ballConstant * (1-3*δ)^2 / (1+δ)^2) < a := by
  let f : ℝ → ℝ := fun d => -3*(ballConstant * (1-3*d)^2 / (1+d)^2)
  have hf : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1/3 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))
  obtain ⟨d,hd,hs,h⟩ := (hpos.and (hsmall.and
    (ht.eventually_lt_const (by simpa [f] using ha : f 0 < a)))).exists
  exact ⟨d,hd,by linarith,h⟩

theorem choose_window {δ : ℝ} (hd : 0 < δ) :
    ∃ ρ lam M t : ℝ, 0 < ρ ∧ ballEigenvalue < lam ∧ unitVolume*ρ^4 < M ∧ 0 < M ∧
      1+4*(lam/ρ^2) ≤ 1+δ ∧ 0 < t ∧ M*(2*t)^2 ≤ δ^2 := by
  let lam := ballEigenvalue+1
  have hv := unitVolume_pos
  have hl : 0 < lam := add_pos ballEigenvalue_pos zero_lt_one
  let ρ := √(4*lam/δ)
  let M := unitVolume * ρ^4 + 1
  have hm : 0 < M := by unfold M; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,lam,M,δ/(2*√M),hr,lt_add_one _,lt_add_one _,hm,?_,by positivity,?_⟩
  · apply le_of_eq
    unfold ρ
    rw [sq_sqrt (by positivity)]
    field_simp
  · have he : 2*(δ/(2*√M)) = δ/√M := by field_simp
    rw [he,div_pow,sq_sqrt hm.le,mul_div_cancel₀ _ hm.ne']

theorem choose_cost {δ q M t a : ℝ} (hq : 0 < q) (hm : 0 < M) (ht : 0 < t)
    (ha : -3*(ballConstant*(1-3*δ)^2/q^2) < a) :
    ∃ (n : ℕ) (K z : ℝ), 0 < n ∧ 0 < K ∧ 16*q/(t*K)^2 = z ∧
      -3*retained q δ z 0 + (z + 16*M/n) < a := by
  let z := (a - (-3*(ballConstant*(1-3*δ)^2/q^2)))/8
  have hz : 0 < z := div_pos (sub_pos.mpr ha) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (16*M/z)
  have hn' := lt_trans (show 0 < 16*M/z by positivity) hn
  have hne : 0 < n := by exact_mod_cast hn'
  refine ⟨n,√(16*q/z)/t,z,hne,by positivity,?_,?_⟩
  · rw [mul_div_cancel₀ _ ht.ne',sq_sqrt (by positivity)]
    field_simp
  · have hh : 16*M/n < z := by
      rw [div_lt_iff₀ hn']
      rw [div_lt_iff₀ hz,mul_comm (n:ℝ)] at hn
      exact hn
    simp only [retained,mul_zero,zero_div,sub_zero]
    unfold z at *
    linarith

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
