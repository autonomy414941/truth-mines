module

public import TruthMines.NikodymNeighborhoods.Choose

/-!
# One Borel slope field for all the selected scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods

variable {G : ℝ → ℝ} (hG : Tendsto G (𝓝[>] 0) atTop)

lemma chain_half (k : ℕ) : (chain hG (k+1)).A ≤ (chain hG k).A/2 := by
  obtain ⟨n,hn,hs⟩ := chain_step hG k
  rw [hs]
  exact hn.drop

lemma chain_strict : StrictAnti fun k => (chain hG k).A := by
  apply strictAnti_nat_of_succ_lt
  intro k
  exact (chain_half hG k).trans_lt (by linarith [(chain hG k).pos])

lemma chain_zero : Tendsto (fun k => (chain hG k).A) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun k => (chain hG k).pos⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_nhdsWithin_iff.mp dyad_tendsto).1 (fun k => (chain hG k).pos.le)
  intro k
  induction k with
  | zero => rw [dyad_zero]; exact (chain hG 0).le
  | succ k ih =>
    rw [dyad_succ]
    exact (chain_half hG k).trans (by linarith)

lemma chain_change (p : Plane) (k : ℕ) :
    |(chain hG (k+1)).velocity p - (chain hG k).velocity p| ≤ (chain hG k).A := by
  obtain ⟨n,hn,hs⟩ := chain_step hG k
  rw [hs]
  exact Stage.velocity_step _ _ _

lemma chain_tail (p : Plane) {i j : ℕ} (h : i ≤ j) :
    |(chain hG j).velocity p - (chain hG i).velocity p| + 2*(chain hG j).A ≤
      2*(chain hG i).A := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    linarith only [ih,chain_change hG p j,chain_half hG j,
      abs_sub_le ((chain hG (j+1)).velocity p) ((chain hG j).velocity p)
        ((chain hG i).velocity p)]

lemma chain_limit (p : Plane) :
    ∃ a : ℝ, Tendsto (fun k => (chain hG k).velocity p) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' (fun k => 2 * (chain hG k).A)
  · intro i j h
    rw [dist_comm, Real.dist_eq]
    linarith only [chain_tail hG p h,(chain hG j).pos]
  simpa using ((tendsto_nhdsWithin_iff.mp (chain_zero hG)).1.const_mul 2)

def slope (p : Plane) := (chain_limit hG p).choose

lemma slope_measurable : Measurable (slope hG) := by
  apply measurable_of_tendsto_metrizable (f := fun k => (chain hG k).velocity)
  · exact fun k => (chain hG k).meas.snd
  exact tendsto_pi_nhds.mpr fun p => (chain_limit hG p).choose_spec

lemma slope_close (p : Plane) (k : ℕ) :
    |slope hG p - (chain hG k).velocity p| ≤ 2*(chain hG k).A := by
  apply le_of_tendsto (((chain_limit hG p).choose_spec.sub_const
    ((chain hG k).velocity p)).abs)
  filter_upwards [eventually_ge_atTop k] with j hj
  linarith only [chain_tail hG p hj,(chain hG j).pos]

lemma slope_bound (p : Plane) : |slope hG p| ≤ 2 := by
  simpa [chain,Stage.initial,Stage.velocity] using slope_close hG p 0

def scale (k : ℕ) := (chain hG (k+1)).A

lemma scale_strict : StrictAnti (scale hG) := fun _ _ h =>
  chain_strict hG (Nat.succ_lt_succ h)

lemma scale_zero : Tendsto (scale hG) atTop (𝓝[>] 0) :=
  (chain_zero hG).comp (tendsto_add_atTop_nat 1)

lemma scale_pos (k : ℕ) : 0 < scale hG k := (chain hG (k+1)).pos

end TruthMines.NikodymNeighborhoods
