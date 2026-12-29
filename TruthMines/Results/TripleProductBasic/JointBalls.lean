/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Radii
public import TruthMines.Results.TripleProductBasic.AngleReduction

/-!
# Joint additive balls on each Iwasawa frame
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

open IsUltrametricDist

variable (x : Base) (w : Angles v) (n : ℤ)

@[expose] public def window : Set (Free v) :=
  {z | joint v x w z.1 z.2 ∈ lattice v (orderAt x n)}

public lemma in_window (z : Free v) :
    z ∈ window v x w n ↔ ‖joint v x w z.1 z.2‖ ≤ v.step ^ orderAt x n :=
  mem_lattice_iff v _ _

public lemma window_phase (z : Free v) :
    z ∈ window v x w n ↔
      ‖power v (orderAt x n) * joint v x w z.1 z.2‖ ≤ 1 := by
  rw [in_window,norm_mul,norm_power,zpow_neg,← div_eq_inv_mul,
    div_le_iff₀ (zpow_pos v.step_pos _),one_mul]

public lemma chart_clopen :
    IsClopen {a : Domain v | a.2 ∈ window v x a.1 n} := by
  change IsClopen ((fun a : Domain v => joint v x a.1 a.2.1 a.2.2) ⁻¹'
    (lattice v (orderAt x n) : Set (LocalField v)))
  rw [lattice_eq_ball]
  exact (isClopen_closedBall _ (zpow_pos v.step_pos _).ne').preimage (joint_continuous v x)

public lemma window_clopen : IsClopen (window v x w n) :=
  (chart_clopen v x n).preimage (continuous_const.prodMk continuous_id)

variable {n}

public lemma window_mono {m : ℤ} (hm : m ≤ n) :
    window v x w m ⊆ window v x w n := by
  intro z hz
  rw [in_window] at hz ⊢
  exact hz.trans ((step_cmp v _ _).mpr (by unfold orderAt; omega))

public lemma window_max (hn : upperBound x ≤ n) :
    rectangle v x.b ⊆ window v x w n := by
  intro z hz
  obtain ⟨hy,hd⟩ := (rectangle_mem v x.b z).mp hz
  obtain ⟨hn,ht⟩ := upper_iff.mp hn
  rw [in_window,joint]
  apply (norm_add_le_max _ _).trans
  refine max_le (hd.trans (one_le_zpow₀ v.one_lt_step.le (by unfold orderAt; omega))) ?_
  apply norm_sum_le_of_forall_le_of_nonneg (zpow_pos v.step_pos _).le
  intro i _
  rw [norm_mul,norm_fiber]
  apply (mul_le_mul_of_nonneg_left (hy i) (zpow_pos v.step_pos _).le).trans
  rw [← zpow_natCast,← zpow_add₀ v.step_pos.ne',step_cmp]
  have := ht i
  unfold orderAt
  omega

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
