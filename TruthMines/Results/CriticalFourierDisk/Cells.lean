module

public import TruthMines.Results.CriticalFourierDisk.Volume

/-!
# A family of separated balls, also separated from the origin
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

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

variable {d N : ℕ} [NeZero d]

structure Cells (c : ℕ → Space d) (N : ℕ) : Prop where
  pos : 0 < N
  small : ∀ i < N, ‖c i‖ < 1/2
  away : ∀ i < N, 4 * side d N ≤ dist (c i) 0
  apart : ∀ i < N, ∀ j < N, i ≠ j → 4 * side d N ≤ dist (c i) (c j)

lemma progressive (d : ℕ) [NeZero d] (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    ∃ c : ℕ → Space d, c 0 = 0 ∧ (∀ i ≤ k, ‖c i‖ < 1/2) ∧
      ∀ i ≤ k, ∀ j < i, 4 * side d N ≤ dist (c i) (c j) := by
  induction k with
  | zero => exact ⟨fun _ => 0,rfl,by simp,fun _ _ _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨c,hc,hs,ha⟩ := ih (by omega)
    obtain ⟨x,hx,he⟩ := uncovered hN hk c
    let u := fun i => if i = k+1 then x else c i
    refine ⟨u,by simp [u,hc],?_,?_⟩
    · intro i hi
      by_cases h : i = k+1
      · simp only [u,ite_eq_left h,hx]
      simpa only [u,ite_eq_right h] using hs i (by omega)
    intro i hi j hj
    have hu : u j = c j := ite_eq_right (by omega)
    rw [hu]
    by_cases h : i = k+1
    · rw [show u i = x from ite_eq_left h]
      exact he j (by omega)
    rw [show u i = c i from ite_eq_right h]
    exact ha i (by omega) j hj

lemma cells (d : ℕ) [NeZero d] (hN : 0 < N) : ∃ c : ℕ → Space d, Cells c N := by
  obtain ⟨c,hc,hs,ha⟩ := progressive d hN N le_rfl
  refine ⟨fun i => c (i+1),hN,fun i hi => hs _ hi,fun i hi => ?_,fun i hi j hj h => ?_⟩
  · rw [← hc]
    exact ha (i+1) hi 0 (by omega)
  rcases lt_or_gt_of_ne h with h|h
  · rw [dist_comm]
    exact ha _ hj _ (by omega)
  exact ha _ hi _ (by omega)

lemma root_identity (d : ℕ) [NeZero d] (hN : 0 < N) :
    (N:ℝ) * side d N ^ loss d = (1/16:ℝ)^loss d * √N := by
  have hn : 0 < (N:ℝ) := by positivity
  have hl := side_pos d hN
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have he (x : ℝ) (hx : 0 < x) : (x ^ loss d)^2 = x^d := by
    rw [sq,← Real.rpow_add hx,show loss d + loss d = d by unfold TruthMines.Core.Analysis.FourierTransport.loss; ring,Real.rpow_natCast]
  rw [mul_pow,mul_pow,he _ hl,he _ (by norm_num),Real.sq_sqrt hn.le,← volume_identity d hN]
  ring

end Examples

end TruthMines.CriticalFourierDisk
