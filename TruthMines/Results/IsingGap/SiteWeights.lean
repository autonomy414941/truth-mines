module

public import TruthMines.Results.IsingGap.Correlations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Regularize the slow-mode moments before extending them to spin products. No
lower bound on a nonzero moment, or on a nonzero coupling, will be
needed. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable [Nonempty V] {J : Bonds V} {f : Obs V}

theorem Slow.some_positive (hf : Slow J f) (hJ : Ferromagnetic J) :
    ∃ i, 0 < signal J f i := by
  by_contra! h
  have hd (i : V) : diff i f = 0 := by
    have hh := hf.signal_identity hJ i
    rw [le_antisymm (h i) (hf.signal_nonneg hJ i), mul_zero] at hh
    have hv (x : State V) : 0 < variance J i x := by
      change 0 < 1 - bias J i x * bias J i x
      obtain ⟨hl, hu⟩ := abs_lt.mp (bias_abs J i x)
      nlinarith
    unfold pairing at hh
    have hg (x : State V) : 0 ≤ gibbs J x * (1 : Obs V) x * (variance J i * diff i f) x := by
      rw [Pi.one_apply, mul_one, Pi.mul_apply]
      exact mul_nonneg (gibbs_pos _ _).le (mul_nonneg (hv x).le (hf.increasing _ _))
    ext x
    have he := (sum_eq_zero_iff_of_nonneg (fun z _ => hg z)).mp hh x (mem_univ x)
    rw [Pi.one_apply, mul_one, Pi.mul_apply, ← mul_assoc] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_pos (gibbs_pos _ _) (hv x)).ne'
  have hg : generator J f = 0 := by
    apply sum_eq_zero
    intro i _
    ext x; simp [residual_apply, hd]
  rw [hf.eigen] at hg
  exact hf.nonzero ((smul_eq_zero.mp hg).resolve_left (gap_pos hJ).ne')

theorem Slow.gap_bound (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J) :
    1 - gap J ≤ 1 / 512 := by
  obtain ⟨i, _, hmax⟩ := exists_max_image univ (signal J f) univ_nonempty
  obtain ⟨k, hk⟩ := hf.some_positive hJ
  have hi := hk.trans_le (hmax k (mem_univ k))
  have hb : ∑ j, strength J i j * signal J f j ≤
      (∑ j, strength J i j) * signal J f i := by
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (hJ.strength_nonneg _ _)
  apply (mul_le_mul_iff_left₀ hi).mp
  linarith [(hf.signal_bounds hJ h i).2, mul_le_mul_of_nonneg_right (h i) hi.le]

def site (J : Bonds V) (f : Obs V) (e : ℝ) (i : V) := signal J f i + e

variable {e : ℝ}

theorem Slow.site_pos (hf : Slow J f) (hJ : Ferromagnetic J) (he : 0 < e) (i : V) :
    0 < site J f e i := add_pos_of_nonneg_of_pos (hf.signal_nonneg hJ i) he

theorem Slow.transport (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (he : 0 < e) (i : V) :
    (∑ j, strength J i j * site J f e j) ≤ 1 / 128 * site J f e i := by
  simp only [site, mul_add, sum_add_distrib, ← sum_mul]
  have ha := mul_le_mul_of_nonneg_right (hf.gap_bound hJ h) (hf.signal_nonneg hJ i)
  have hb := mul_le_mul_of_nonneg_right (h i) he.le
  linarith [(hf.signal_bounds hJ h i).1]

theorem Slow.flow (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (he : 0 < e) (i : V) :
    (∑ k, strength J k i * site J f e k) ≤ 1 / 128 * site J f e i := by
  have hs (k : V) : strength J k i = strength J i k := by unfold strength; rw [hJ.symm k i]
  simp only [hs]
  exact hf.transport hJ h he i

end TruthMines.Results.IsingGap
