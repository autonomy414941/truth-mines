module

public import TruthMines.Results.VacuumHarmonicContinuation.PastAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The vertical trace and its mean without differentiating a cutoff -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

/-- Lengths of the field and its normal derivative, the trace and a scalar
pairing. The two inhomogeneous terms are spatial and second order. -/
structure Arc where
  Y : ℝ → ℝ
  K : ℝ → ℝ
  H : ℝ → ℝ
  P : ℝ → ℝ
  A : ℝ → ℝ
  q : ℝ → ℝ
  r : ℝ → ℝ

def Arc.f (u : Arc) (x : ℝ) := u.A x ^ 2 / u.r x

def Arc.z (u : Arc) (a t : ℝ) := peak a u.f t + peak a u.q t

structure Control (u : Arc) (a t C h : ℝ) : Prop where
  ct : a ≤ t
  big : 1 ≤ C
  hc : 0 < h
  cY : ContinuousOn u.Y (Icc a t)
  cK : ContinuousOn u.K (Icc a t)
  cH : ContinuousOn u.H (Icc a t)
  cP : ContinuousOn u.P (Icc a t)
  cA : ContinuousOn u.A (Icc a t)
  cq : ContinuousOn u.q (Icc a t)
  cr : ContinuousOn u.r (Icc a t)
  nY : ∀ x ∈ Icc a t, 0 ≤ u.Y x
  nK : ∀ x ∈ Icc a t, 0 ≤ u.K x
  nA : ∀ x ∈ Icc a t, 0 ≤ u.A x
  nq : ∀ x ∈ Icc a t, 0 ≤ u.q x
  nr : ∀ x ∈ Icc a t, 0 < u.r x
  Yle : ∀ x ∈ Icc a t, u.Y x ≤ C * u.r x
  Ple : ∀ x ∈ Icc a t, |u.P x| ≤ C * u.Y x * u.K x
  budget : ∀ l ∈ Icc 0 (t-a), avg (fun x => u.r x - u.H x) t l ≤ h - u.H t
  trace : ∀ x ∈ Ioo a t, ∃ v, HasDerivAt u.H v x ∧ |v| ≤ C * u.A x
  slow : ∀ x ∈ Ioo a t, ∃ v, HasDerivAt (fun x => u.Y x ^ 2) v x ∧
    |v| ≤ u.Y x * (C * (u.K x + u.A x))
  fast : ∀ x ∈ Ioo a t, ∃ v, HasDerivAt (fun x => u.K x ^ 2) v x ∧
    |v| ≤ u.K x * (C * u.q x)
  pair : ∀ x ∈ Ioo a t, ∃ v, HasDerivAt u.P v x ∧
    u.K x^2 - C * u.K x * u.A x - C * u.Y x * u.q x ≤ v

def value (C h z l : ℝ) := h + C^2 * l^2 * z

variable {u : Arc} {a t C h l m s : ℝ}

theorem back_subset (hl : l ≤ t-a) : Icc (t-l) t ⊆ Icc a t :=
  Icc_subset_Icc_left (by linarith)

namespace Control

variable (b : Control u a t C h)
include b

theorem Cp : 0 < C := by linarith only [b.big]

theorem cf : ContinuousOn u.f (Icc a t) :=
  (b.cA.pow 2).div b.cr fun x hx => (b.nr x hx).ne'

theorem rt : u.r t ≤ h := by
  have he := b.budget 0 ⟨le_rfl,sub_nonneg.mpr b.ct⟩
  rw [avg_zero] at he
  linarith

theorem fpos : 0 ≤ peak a u.f t := by
  have ht := right_mem_Icc.mpr b.ct
  exact le_trans (div_nonneg (sq_nonneg _) (b.nr t ht).le) (peak_self b.cf ht)

theorem qpos : 0 ≤ peak a u.q t := by
  have ht := right_mem_Icc.mpr b.ct
  exact (b.nq t ht).trans (peak_self b.cq ht)

theorem zpos : 0 ≤ u.z a t := add_nonneg b.fpos b.qpos

theorem cost (l : ℝ) : h ≤ value C h (u.z a t) l :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) b.zpos)

theorem fle (hl : 0 < l) (hh : l ≤ t-a) : avg u.f t l ≤ u.z a t :=
  (avg_le b.cf (right_mem_Icc.mpr b.ct) ⟨hl.le,hh⟩).trans (le_add_of_nonneg_right b.qpos)

theorem qle (hl : 0 < l) (hh : l ≤ t-a) : avg u.q t l ≤ u.z a t :=
  (avg_le b.cq (right_mem_Icc.mpr b.ct) ⟨hl.le,hh⟩).trans (le_add_of_nonneg_left b.fpos)

theorem mean_trace (hl : 0 < l) (hh : l ≤ t-a) :
    avg u.r t l ≤ h + C*l * avg u.A t l := by
  have he := back_subset hh
  have hr := b.budget l ⟨hl.le,hh⟩
  rw [avg_sub hl (b.cr.mono he) (b.cH.mono he)] at hr
  have ht : t ∈ Icc (t-l) t := right_mem_Icc.mpr (sub_le_self _ hl.le)
  have hb : avg u.H t l ≤ u.H t + C*l * avg u.A t l := by
    apply avg_max hl (b.cH.mono he)
    intro s hs
    have hd := swing (b.cH.mono he) (continuousOn_const.mul (b.cA.mono he))
      (fun x hx => mul_nonneg b.Cp.le (b.nA x (he hx)))
      (fun x hx => b.trace x (Ioo_subset_Ioo (show a ≤ t-l by linarith) le_rfl hx)) ht hs
    simp only [Pi.mul_apply,avg_expand _ _ hl,avg_scale] at hd
    linarith only [hd]
  linarith only [hr,hb]

end Control

end Past

end TruthMines.Results.VacuumHarmonicContinuation
