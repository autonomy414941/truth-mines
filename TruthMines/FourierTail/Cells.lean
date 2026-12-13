module

public import TruthMines.FourierTail.Packing

/-!
# One configuration for all the prescribed radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

variable {d : ℕ} {R : ℕ → ℝ} {a b k : ℝ} {M : Budget a b} {t g : ℕ → ℝ}

structure Cells (c : ℕ → Space d) (L : ℕ → ℝ) : Prop where
  inside : ∀ i, ‖c i‖ ≤ 1/2
  pos : ∀ i, 0 < L i
  cap : ∀ i, L i ≤ 1/2
  away : ∀ i, 4 * L i ≤ dist (c i) 0
  apart : ∀ i j, i ≠ j → 4 * L i ≤ dist (c i) (c j)

lemma pack_countable (d : ℕ) (hR : ∀ i, 0 < R i)
    (hs : ∀ N, ∑ i ∈ range (N+1), (4 * R i) ^ d < (1/2:ℝ)^d)
    (hu : ∀ i, R i ≤ 1/2) :
    ∃ c : ℕ → Space d, Cells c R := by
  choose v hv using fun N => pack d (R := fun i => 4 * R i)
    (fun i => mul_pos (by norm_num) (hR i)) (hs N)
  have hc : IsCompact {c : ℕ → Space d | ∀ i, c i ∈ closedBall 0 (1/2)} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall ..)
  obtain ⟨c,hc,φ,hφ,ht⟩ := hc.tendsto_subseq (x := v) (fun n i =>
    mem_closedBall_zero_iff.mpr ((hv n).inside i))
  have he (i : ℕ) := tendsto_pi_nhds.mp ht i
  refine ⟨c,fun i => mem_closedBall_zero_iff.mp (hc i),hR,hu,?_,?_⟩
  · intro i
    refine ge_of_tendsto ((he i).dist tendsto_const_nhds) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
    exact (hv _).away i (mem_range.mpr (Nat.lt_succ_of_le hn))
  intro i j hij
  refine ge_of_tendsto ((he i).dist (he j)) ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i),
    hφ.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hi hj
  exact (hv _).apart i (mem_range.mpr (Nat.lt_succ_of_le hi))
    j (mem_range.mpr (Nat.lt_succ_of_le hj)) hij

theorem Admissible.cells [NeZero d] (A : Admissible M d t g) (T : Grid t)
    (hk : 0 < k) (hu : k ≤ 1/64) :
    ∃ c : ℕ → Space d, Cells c (fun i => k * side M d t g i) := by
  refine pack_countable d (fun i => mul_pos hk (side_pos M d g T i)) (fun N => ?_)
    (fun i => (mul_le_of_le_one_right hk.le (A.side_cap T i)).trans (by linarith))
  simp only [← mul_assoc,mul_pow (4*k),← Finset.mul_sum]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (A.volume_cap T N)
    (by positivity : 0 ≤ (4*k)^d)) ?_
  have hh : (3:ℝ) ≤ 3^d := le_self_pow₀ (by norm_num) (NeZero.ne d)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4*k)^d)) ?_
  rw [← mul_pow]
  exact pow_lt_pow_left₀ (by linarith) (by positivity) (NeZero.ne d)

end TruthMines.FourierTail
