module

public import TruthMines.Results.MetricVoting.GroupScores.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# A lottery supported on maximizers of continuous scores

We use a continuous update on the full vector space. Its image lies in the
simplex, and at a fixed point all candidates with positive weight have equal
maximal score. The fixed point premise is discharged by Brouwer in Main.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

def CubeFP (C : Type) : Prop :=
  ∀ G : (C → ℝ) → C → ℝ, Continuous G → (∀ x i, |G x i| ≤ 1) → ∃ x, G x = x

variable {C : Type} [Fintype C] [Nonempty C]

omit [Nonempty C] in
private theorem normalize (fp : CubeFP C) (y : (C → ℝ) → C → ℝ)
    (hy : ∀ i, Continuous fun x => y x i) (hn : ∀ x i, 0 ≤ y x i)
    (hpos : ∀ x, 0 < ∑ i, y x i) :
    ∃ p : Lottery C, ∀ i, y p.prob i = p.prob i * ∑ j, y p.prob j := by
  let G (x : C → ℝ) (i : C) := y x i / ∑ j, y x j
  have hc : Continuous G := continuous_pi fun i =>
    (hy i).div (continuous_finsetSum univ fun j _ => hy j) fun x => (hpos x).ne'
  have hg (x : C → ℝ) (i : C) : 0 ≤ G x i := div_nonneg (hn x i) (hpos x).le
  have hb (x : C → ℝ) (i : C) : |G x i| ≤ 1 := by
    rw [abs_of_nonneg (hg x i)]
    exact (div_le_one (hpos x)).mpr (single_le_sum (fun j _ => hn x j) (mem_univ i))
  obtain ⟨x, hx⟩ := fp G hc hb
  have hs : ∑ i, G x i = 1 := by
    unfold G
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (hpos x).ne'
  have hp : ∀ i, 0 ≤ x i := hx ▸ hg x
  refine ⟨⟨x, hp, hx ▸ hs⟩, fun i => ?_⟩
  exact (div_eq_iff (hpos x).ne').mp (congrFun hx i)

/-- The score of a candidate with positive probability dominates every score. -/
theorem supported_max (fp : CubeFP C) (g : (C → ℝ) → C → ℝ)
    (hc : ∀ i, Continuous fun x => g x i) :
    ∃ p : Lottery C, ∀ i, 0 < p.prob i → ∀ j, g p.prob j ≤ g p.prob i := by
  let avg (x : C → ℝ) := ∑ i, x i * g x i
  let y (x : C → ℝ) (i : C) :=
    max (x i) 0 + max (1 - ∑ j, x j) 0 + max (g x i - avg x) 0
  have ca : Continuous avg :=
    continuous_finsetSum univ fun i _ => (continuous_apply i).mul (hc i)
  have cy (i : C) : Continuous fun x => y x i :=
    (((continuous_apply i).max continuous_const).add
      ((continuous_const.sub (continuous_finsetSum univ
        (fun j _ => continuous_apply j))).max continuous_const)).add
        (((hc i).sub ca).max continuous_const)
  have hy (x : C → ℝ) (i : C) : 0 ≤ y x i :=
    add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hpos (x : C → ℝ) : 0 < ∑ i, y x i := by
    by_cases h : 0 < ∑ i, x i
    · exact lt_of_lt_of_le h (sum_le_sum fun i _ =>
        le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_max_left _ _)
          (le_max_right _ _)) (le_max_right _ _))
    · obtain ⟨i⟩ := ‹Nonempty C›
      refine sum_pos' (fun j _ => hy x j) ⟨i, mem_univ _, ?_⟩
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (le_max_right _ _)
        (lt_of_lt_of_le (by linarith : 0 < 1 - ∑ j, x j) (le_max_left _ _))) (le_max_right _ _)
  obtain ⟨p, hp⟩ := normalize fp y cy hy hpos
  let a := avg p.prob
  let t := ∑ i, y p.prob i
  have he (i : C) : p.prob i + max (g p.prob i - a) 0 = p.prob i * t := by
    have h := hp i
    unfold y at h
    simpa only [max_eq_left (p.nonneg i), p.total, sub_self, max_self, add_zero, a, t, y] using h
  have hsum : ∑ i, p.prob i * (g p.prob i - a) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul, a, avg, sub_self]
  have hgt (i : C) (hi : 0 < p.prob i) (ht : 1 < t) : a < g p.prob i := by
    have hlt : p.prob i < p.prob i * t := by simpa using mul_lt_mul_of_pos_left ht hi
    by_contra! h
    have hh := he i
    rw [max_eq_right (sub_nonpos.mpr h), add_zero] at hh
    exact hlt.ne hh
  have ht : t ≤ 1 := by
    by_contra! h
    have hn (i : C) (_ : i ∈ univ) : 0 ≤ p.prob i * (g p.prob i - a) := by
      rcases (p.nonneg i).eq_or_lt with hh | hh
      · rw [← hh, zero_mul]
      · exact (mul_pos hh (sub_pos.mpr (hgt i hh h))).le
    have hex : ∃ i, 0 < p.prob i := by
      by_contra! ha
      have := sum_nonpos (s := univ) fun i _ => ha i
      linarith [p.total]
    obtain ⟨i, hi⟩ := hex
    exact hsum.not_gt (sum_pos' hn ⟨i,mem_univ _,mul_pos hi (sub_pos.mpr (hgt i hi h))⟩)
  have hu (i : C) : g p.prob i ≤ a := by
    have hh := mul_le_mul_of_nonneg_left ht (p.nonneg i)
    have h := he i
    linarith [le_max_left (g p.prob i - a) 0]
  have hzero := (sum_eq_zero_iff_of_nonpos
    (fun i (_ : i ∈ univ) => mul_nonpos_of_nonneg_of_nonpos (p.nonneg i)
      (sub_nonpos.mpr (hu i)))).mp hsum
  refine ⟨p, fun i hi j => (hu j).trans ?_⟩
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (hzero i (mem_univ i))).resolve_left hi.ne')).symm.le

end TruthMines.MetricVoting.GroupScores
