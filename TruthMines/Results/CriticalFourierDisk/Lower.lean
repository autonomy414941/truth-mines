module

public import TruthMines.Results.CriticalFourierDisk.Examples

/-!
# Necessity of the square-root logarithm and the tail summability index
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical

/-- For every sufficiently small discrepancy budget there are examples with a common family of
at least `depth D / B` doubling thresholds. Every plan has a large tail at every one of them
and incurs the full square-root logarithmic loss. -/
theorem lower (d : ℕ) [NeZero d] {h : ℝ} (hh : 0 < h) (hp : 1 < h + loss d) :
    ∃ B a c : ℝ, 1 ≤ B ∧ 0 < a ∧ 0 < c ∧
    ∀ D : ℝ, 0 < D → B ≤ depth D →
    ∃ (μ ν : Measure (Space d)) (N : ℕ) (v : ℕ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Inside μ 1 ∧ Inside ν 1 ∧ Uniform μ ν h D ∧
      depth D / B ≤ N ∧ (N:ℝ) ≤ depth D ∧ (∀ i, 0 < v i) ∧ (∀ i, 2*v i ≤ v (i+1)) ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        (∀ i < N, a * D / √N ≤ tail γ (h + loss d) (v i)) ∧
        Integrable (fun z => dist z.1 z.2 ^ (h + loss d)) γ ∧
        c * D * √(depth D) ≤ ∫ z, dist z.1 z.2 ^ (h + loss d) ∂γ := by
  let b := min h 1
  let q := (h+loss d)/b
  let B := 4 * Examples.rate q h
  let a := Examples.constant d (h+loss d) q
  have hb : 0 < b := lt_min hh zero_lt_one
  have hq : 0 < q := div_pos (zero_lt_one.trans hp) hb
  have hr := Examples.rate_gt hq hh
  have hB : 1 ≤ B := by unfold B; linarith
  have hBp := zero_lt_one.trans_le hB
  have ha : 0 < a := Examples.constant_pos d _ hq
  refine ⟨B,a,a / (2 * √B),hB,ha,by positivity,?_⟩
  intro D hD hd
  let N := FourierCritical.Examples.length (Examples.rate q h) D
  obtain ⟨μ,ν,v,hμ,hν,hi,hj,hf,hv,hg,he⟩ :=
    Examples.construct d hh hp hb (min_le_right ..) (min_le_left ..) hD hd
  have hl : depth D / B ≤ N := FourierCritical.Examples.length_ge hr hd
  have hn : (N:ℝ) ≤ depth D := FourierCritical.Examples.length_cap hr (hBp.le.trans hd)
  refine ⟨μ,ν,N,v,hμ,hν,hi,hj,hf,hl,hn,hv,hg,?_⟩
  intro γ hγ h1 h2
  obtain ⟨ht,hc,hcost⟩ := he γ hγ h1 h2
  refine ⟨ht,hc,le_trans ?_ hcost⟩
  have hu := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_div (hBp.le.trans hd)] at hu
  calc
    _ = a * D * (√(depth D) / √B) / 2 := by ring
    _ ≤ a * D * √N / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num)

end TruthMines.CriticalFourierDisk
