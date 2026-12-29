module

public import TruthMines.Results.VacuumHarmonicContinuation.CriticalFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive margin in the lapse derivative along every causal direction -/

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
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

variable {R Λ σ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)
  (hs : 0 ≤ σ) (hc : criticalBound g p σ)

namespace Patch
include b hp hc

theorem critical_direction {v : Direction} (hv : v 0 = 1) (hf : causal (g p) v) :
    BGL.mass (second g p) - 9*σ ≤ 4 * slope v (logN g) p := by
  let x : BGL.Triple := fun i => frameVec g p v i.succ
  have hn := b.lapse_pos hp
  have he := b.geo.inChart_norm (b.mem hp) (frameVec g p v)
  rw [rebuild b.geo (b.mem hp),b.primary hp hv] at he
  have hx : (∑ i, x i ^ 2) ≤ (admLapse4 g p)^2 := by
    unfold x
    linarith only [he,hf.2]
  have hd := BGL.direction (block_eval b.geo (b.mem hp) hc) hn hx
  have ht : admLapse4 g p * slope v (logN g) p =
      admLapse4 g p * BGL.mass (second g p) + ∑ i, x i * accel g p i := by
    rw [slope_frame b.geo (b.mem hp),Finset.mul_sum]
    simp_rw [mul_left_comm (admLapse4 g p) (frameVec g p v _),
      scaled_rate b.geo (b.mem hp) hn]
    rw [Fin.sum_univ_succ,b.primary hp hv,second_mass b.geo (b.mem hp) b.wave]
    rfl
  apply le_of_mul_le_mul_left _ hn
  linarith only [hd,ht]

include hs

theorem clock_entries (i j : Idx) :
    |scaled g p i j| ≤ BGL.mass (second g p) + 6*σ := by
  have he := block_eval b.geo (b.mem hp) hc
  have hn := BGL.trace_pos he
  have ha (i : J) : |scaled g p i.succ 0| ≤ BGL.mass (second g p) + 6*σ :=
    (BGL.couple he i).trans (by linarith only [(BGL.axis_bounds he i).2,hn,hs])
  refine Fin.cases ?_ (fun u => ?_) i
  · rw [scaled_sym b.geo (b.mem hp)]
    refine Fin.cases ?_ ha j
    rw [second_mass b.geo (b.mem hp) b.wave]
    exact abs_le.mpr ⟨by linarith only [hs,hn],by linarith only [hs]⟩
  exact Fin.cases (ha u) (fun v => BGL.abs_matrix he hs
    (fun _ _ => scaled_sym b.geo (b.mem hp) _ _) u v |>.trans (by linarith only [hs])) j

theorem observed_clock :
    (admLapse4 g p)^2 * mag g 2 p ≤ 4*(BGL.mass (second g p) + 6*σ) := by
  let n := admLapse4 g p
  have hn : 0 < n := b.lapse_pos hp
  have hfit : Fits (T g 2 p) ((BGL.mass (second g p)+6*σ)/n^2) := by
    apply fits_cons
    intro i
    apply fits_cons
    intro j I
    have hi : I = Fin.elim0 := Subsingleton.elim _ _
    rw [hi,le_div_iff₀ (by positivity),mul_comm]
    have he := b.clock_entries hp hs hc i j
    rw [scaled,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)] at he
    exact he
  have hm := hfit.size_le
  rw [show (2:ℝ)^2=4 by norm_num,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm] at hm
  exact hm

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
