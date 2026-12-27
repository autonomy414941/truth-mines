module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedPeeled
import Mathlib.Tactic

/-!
# The residual based on a visible trial

A single positive-energy trial removes a rank-one operator.
On that trial the residual vanishes. At the constant trial it
is bounded in quadratic form order by the centered kernel.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

variable {K : Form X} {g : C(X, ℝ)}

def fit (K : Form X) (g : C(X, ℝ)) : C(X, ℝ) :=
  (Real.sqrt (energy μ K g))⁻¹ • act μ K g

def rest (K : Form X) (g : C(X, ℝ)) := K - rank (fit μ K g) (fit μ K g)

theorem fit_dot (K : Form X) (g f : C(X, ℝ)) :
    dot μ (fit μ K g) f =
      (Real.sqrt (energy μ K g))⁻¹ * dot μ f (act μ K g) := by
  rw [fit, dot_smul, dot_comm]

theorem fit_squared (ha : 0 < energy μ K g) (f : C(X, ℝ)) :
    energy μ K g * dot μ (fit μ K g) f ^ 2 = dot μ f (act μ K g) ^ 2 := by
  rw [fit_dot, mul_pow, inv_pow, Real.sq_sqrt ha.le, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

theorem trial_fit (ha : 0 < energy μ K g) (hg : dot μ g g = 1) :
    energy μ K g ≤ dot μ (fit μ K g) (fit μ K g) := by
  have h := fit_squared μ ha g
  rw [← evaluate] at h
  have hq := dot_cs μ (fit μ K g) g
  rw [hg, mul_one] at hq
  exact le_trans (le_of_mul_le_mul_left (by nlinarith only [h]) ha) hq

theorem rest_positive (h : Sym K) (p : Positive μ K) (ha : 0 < energy μ K g) :
    Positive μ (rest μ K g) := by
  intro f
  rw [rest, energy_sub, rank_energy, sub_nonneg]
  apply le_of_mul_le_mul_left _ ha
  rw [fit_squared μ ha, mul_comm _ (energy μ K f), evaluate, evaluate]
  exact pos_quad μ h p f g

theorem rest_sym (h : Sym K) (g : C(X, ℝ)) : Sym (rest μ K g) :=
  h.sub (rank_sym _)

theorem rest_vanish (ha : 0 < energy μ K g) : act μ (rest μ K g) g = 0 := by
  rw [rest, act_sub, act_rank, fit_dot, ← evaluate, fit, smul_smul]
  have hs := Real.sqrt_pos.mpr ha
  have he : ((Real.sqrt (energy μ K g))⁻¹ * energy μ K g) *
      (Real.sqrt (energy μ K g))⁻¹ = 1 := by
    field_simp
    nlinarith only [Real.sq_sqrt ha.le]
  rw [he, one_smul, sub_self]

theorem rest_dominated (ha : 0 < energy μ K 1) :
    Positive μ (center μ K - rest μ K 1) := by
  intro f
  have ht := fit_squared μ ha f
  rw [energy_sub, center_energy, rest, energy_sub, rank_energy]
  rw [dot_comm μ f 1, dot_comm μ (act μ K 1) f]
  have hs := sq_nonneg (energy μ K 1 * dot μ 1 f - dot μ f (act μ K 1))
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [hs, ht]


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
