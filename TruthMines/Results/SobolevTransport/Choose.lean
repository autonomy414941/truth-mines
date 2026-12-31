module

public import TruthMines.Results.SobolevTransport.Swap
public import TruthMines.Results.SobolevTransport.Amplitude

/-!
# Choosing a separated pair within the discrepancy budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness
open TruthMines.WeightedFourier

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Examples

variable {d N n : ℕ} [NeZero d] {h p D L s b u : ℝ} {U : ℕ → Pair d}
  {t r : ℕ → ℝ} {W : WeightedFourier.Profile}

theorem orient_energy (H : Pattern U (h+loss d) r N) (hh : 0 < h) (hp : 0 < p)
    (ht : ∀ i, t i ∈ Icc (0:ℝ) 1) (hD : 0 < D)
    (he : energyFactor d h * (∑ i ∈ range N,
      amplitude (loss d) h (mass p i * t i) (r i) i ^ 2) ≤ D^2) :
    ∃ V : ℕ → Pair d, Pattern V (h+loss d) r N ∧
      Energy (law (fun i => (V i).l) p t N) (law (fun i => (V i).r) p t N) h D := by
  let f i := signal h (mass p i * t i) i (U i)
  have hi (i : ℕ) (hi : i < N) := signal_energy H hh hi (mass p i * t i)
  obtain ⟨e,hε,hj,hb⟩ := signs f N (fun i => signal_meas ..)
    (fun i hi' => (hi i hi').1)
  refine ⟨_,orient_pattern H e,hD.le,?_,?_⟩
  · rw [orient_density U N h hp ht hε]
    exact hj
  rw [orient_density U N h hp ht hε]
  rw [mul_sum] at he
  exact hb.trans ((sum_le_sum fun i hi' => (hi i (mem_range.mp hi')).2).trans he)

lemma attenuation (d : ℕ) (h : ℝ) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ energyFactor d h * L^2 ≤ 1 := by
  let K := energyFactor d h
  have hk : 0 ≤ K := energyFactor_nn d h
  have hs : 1 ≤ 1+K := by linarith
  refine ⟨(1+K)⁻¹,by positivity,inv_le_one_of_one_le₀ hs,?_⟩
  rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
  change K ≤ (1+K)^2
  nlinarith

theorem choose_pair (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hh : 0 < h) (hs : 0 < s)
    (hL : L ∈ Icc (0:ℝ) 1) (hc : energyFactor d h * L^2 ≤ 1)
    (hg : 0 < u) (hb : b+h=p) (hu : loss d+h=p*(1+u)) (hD : 0 < D)
    (hs' : s * W.atLevel n ≤ 1) (hz : s^(2*(1+u)) ≤ D^2 * squares W b u (n+1)) :
    ∃ V : ℕ → Pair d, Pattern V (h+loss d) (W.pitch p s) (n+1) ∧
      Energy (law (fun i => (V i).l) p (takePart W b u L n) (n+1))
        (law (fun i => (V i).r) p (takePart W b u L n) (n+1)) h D := by
  have hp' := zero_lt_one.trans_le hp
  have ha : 1 ≤ h + loss d := by
    nlinarith
  obtain ⟨U,H⟩ := W.select_order d ha hp' hs hs'
  refine orient_energy H hh hp' (takePart_mem W b u hL n) hD ?_
  refine (mul_le_mul_of_nonneg_left (sum_amplitudes hp' hs hb hu hz L)
    (energyFactor_nn _ _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) hc

end Examples

end TruthMines.SobolevTransport
