module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismPairPayment
import Mathlib.Tactic

/-!
# Subtracting an arbitrary lower rank-one kernel

Peel off a trial vector before estimating any loss of information
from the observation. Only the residual has to pay for that loss.
The sixth power comes from the actual, unprojected slab.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

variable {K : Form X} {l : ℝ}

theorem positive_step (h : Sym K) (p : Positive μ K)
    (hl : 0 ≤ l) (hs : sixth μ K ≤ l^6) (u : C(X, ℝ)) :
    dot μ u (act μ K (act μ K u)) ≤ l * dot μ u (act μ K u) := by
  have hu := p u
  rw [evaluate] at hu
  have hc := pos_quad μ h p u (act μ K u)
  have he := rayleigh μ h hl hs (act μ K u)
  rw [transpose μ h u (act μ K u)] at hc ⊢
  by_contra! hb
  have hpos := (mul_nonneg hl hu).trans_lt hb
  have ha := mul_le_mul_of_nonneg_left he hu
  have ht := mul_lt_mul_of_pos_right hb hpos
  linarith only [hc,ha,ht]

theorem rank_energy (u f : C(X, ℝ)) :
    energy μ (rank u u) f = dot μ u f ^ 2 := by
  rw [evaluate, act_rank, dot_comm, dot_smul, sq]

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem rank_sym (u : C(X, ℝ)) : Sym (rank u u) := by
  intro x y
  rw [rank_apply, rank_apply, mul_comm]

theorem peeled_gap {u : C(X, ℝ)} (h : Sym K) (p : Positive μ K)
    (g : Positive μ (K-rank u u)) (hl : 0 ≤ l) (hs : sixth μ K ≤ l^6) :
    dot μ u u ≤ l ∧ cube μ K + (l-dot μ u u)^3 ≤ l^3 + cube μ (K-rank u u) := by
  have hq := g u
  rw [energy_sub, rank_energy, evaluate] at hq
  have ht := rayleigh μ h hl hs u
  have hle : dot μ u u ≤ l := by
    by_contra! hc
    have hd := mul_lt_mul_of_pos_right hc (hl.trans_lt hc)
    linarith only [hq,ht,hd]
  have hab := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hle)
  refine ⟨hle, ?_⟩
  rw [peel]
  linarith only [hab,positive_step μ h p hl hs u]

theorem peeled_ratio {u : C(X, ℝ)} {w : ℝ} (h : Sym K) (p : Positive μ K)
    (g : Positive μ (K-rank u u)) (hw : 0 ≤ w) (hh : 0 < sixth μ K)
    (hk : 0 ≤ cube μ K) (hc : cube μ (K-rank u u) ≤ w * dot μ u u ^ 3) :
    cube μ K ^ 2 / sixth μ K ≤ (1+w)^2 := by
  let t := (sixth μ K)^((1:ℝ)/6)
  have ht : 0 ≤ t := Real.rpow_nonneg hh.le _
  have he : t^6 = sixth μ K := by
    unfold t
    rw [← Real.rpow_mul_natCast hh.le]
    norm_num
  obtain ⟨hle,hg⟩ := peeled_gap μ h p g ht he.ge
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dot_nn μ u) hle 3) hw
  have hd := pow_nonneg (sub_nonneg.mpr hle) 3
  have hv : cube μ K ≤ (1+w) * t^3 := by linarith only [hg,hc,hq,hd]
  have hp := pow_le_pow_left₀ hk hv 2
  rw [mul_pow, ← pow_mul, show 3*2=6 by decide, he] at hp
  exact (div_le_iff₀ hh).mpr hp


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
