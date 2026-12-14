module

public import TruthMines.DigitIndependence.Convergence

/-!
# A diagonal representative at all exponential orders
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

variable [Sampling]

private theorem diagonal (f : ℕ → MildSeq)
    (h : ∀ m : ℕ, ∃ g : MildSeq, ∀ i ≤ m,
      ∀ᶠ n in along, ‖(f i).val n - g.val n‖ ≤ scale (-(i:ℝ)) n) :
    ∃ g : MildSeq, ∀ i : ℕ, ∀ᶠ n in along, ‖(f i).val n - g.val n‖ ≤ scale (-(i:ℝ)) n := by
  choose t ht using h
  let P (n m : ℕ) := ∀ i ≤ m, ‖(f i).val n - (t m).val n‖ ≤ scale (-(i:ℝ)) n
  have hp (m : ℕ) : ∀ᶠ n in along, P n m := by
    exact (eventually_all_finite (Set.finite_Iic m)).mpr (fun i hi => ht m i hi)
  let k (n : ℕ) := Nat.findGreatest (P n) n
  let g (n : ℕ) := (t (k n)).val n
  have hg (i : ℕ) : ∀ᶠ n in along, ‖(f i).val n - g n‖ ≤ scale (-(i:ℝ)) n := by
    filter_upwards [hp i,(eventually_ge_atTop i).filter_mono along_le] with n hn hi
    exact Nat.findGreatest_spec hi hn i (Nat.le_findGreatest hi hn)
  have he : samplingScale.Mild (fun n => (f 0).val n - g n) :=
    ⟨0,samplingScale.big_of_eventually (by have h₀ := hg 0; rw [Nat.cast_zero,neg_zero] at h₀; exact h₀)⟩
  have hm := (show samplingScale.Mild (f 0).val from (f 0).property).sub he
  exact ⟨⟨g,hm.congr fun n => sub_sub_cancel ..⟩,hg⟩

theorem complete {u : ℕ → Limit}
    (h : ∀ r : ℝ, ∀ᶠ j in atTop, ∀ᶠ k in atTop, Small r (u j - u k)) :
    ∃ x, Converges u x := by
  choose j hj using fun i : ℕ => (h (-(i:ℝ))).exists
  choose f hf using fun i => samplingScale.residue_surjective ℝ (u (j i))
  have hs (m : ℕ) : ∃ g : MildSeq, ∀ i ≤ m,
      ∀ᶠ n in along, ‖(f i).val n - g.val n‖ ≤ scale (-(i:ℝ)) n := by
    obtain ⟨k,hk⟩ := ((eventually_all_finite (Set.finite_Iic m)).mpr
      (fun i _ => hj i)).exists
    obtain ⟨g,hg⟩ := samplingScale.residue_surjective ℝ (u k)
    refine ⟨g,fun i hi => ?_⟩
    have hu : Small (-(i:ℝ)) (takeSeq (f i - g)) := by
      rw [map_sub, hf, hg]
      exact hk i hi
    exact hu.bound
  obtain ⟨g,hg⟩ := diagonal f hs
  refine ⟨takeSeq g,fun r => ?_⟩
  obtain ⟨i,hi⟩ := exists_nat_gt (-r)
  have hlt : -(i:ℝ) < r := neg_lt.mp hi
  have hu : Small r (u (j i) - takeSeq g) := by
    rw [← hf i,← map_sub]
    exact ⟨_,_,rfl,hlt,hg i⟩
  filter_upwards [hj i] with k hk
  simpa only [sub_sub_sub_cancel_left] using hu.sub (hk.mono hlt.le)

theorem coherent_limit {f : ℕ → ℕ → ℚ} (hm : ∀ j, Moderate (f j))
    (h : coherent realPlace f) : ∃ x, Converges (fun j => value (f j)) x := by
  refine complete fun r => ?_
  filter_upwards [h r] with j hj
  filter_upwards [hj] with k hk
  rw [← value_sub (hm j) (hm k),value_small (moderate_sub (hm j) (hm k))]
  exact hk

end TruthMines.DigitIndependence
