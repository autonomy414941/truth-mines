module

public import TruthMines.Results.NikodymNeighborhoods.Choose
public import TruthMines.Results.NikodymNeighborhoods.Control

/-!
# One Borel slope field for all the selected scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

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

lemma chain_control : Control (fun k => (chain hG k).velocity) (fun k => 2 * (chain hG k).A) where
  measurable k := (chain hG k).meas.snd
  positive k := mul_pos (by norm_num) (chain hG k).pos
  zero := by simpa using ((tendsto_nhdsWithin_iff.mp (chain_zero hG)).1.const_mul 2)
  step p k := by linarith only [chain_change hG p k,chain_half hG k]

lemma chain_tail (p : Plane) {i j : ℕ} (h : i ≤ j) :
    |(chain hG j).velocity p - (chain hG i).velocity p| + 2*(chain hG j).A ≤
      2*(chain hG i).A := (chain_control hG).tail p h

lemma chain_limit (p : Plane) :
    ∃ a : ℝ, Tendsto (fun k => (chain hG k).velocity p) atTop (𝓝 a) :=
  (chain_control hG).converges p

def slope (p : Plane) := (chain_limit hG p).choose

lemma slope_measurable : Measurable (slope hG) := (chain_control hG).measurable_limit

lemma slope_close (p : Plane) (k : ℕ) :
    |slope hG p - (chain hG k).velocity p| ≤ 2*(chain hG k).A :=
  (chain_control hG).close p k

lemma slope_bound (p : Plane) : |slope hG p| ≤ 2 := by
  simpa [chain,Stage.initial,Stage.velocity] using slope_close hG p 0

def scale (k : ℕ) := (chain hG (k+1)).A

lemma scale_strict : StrictAnti (scale hG) := fun _ _ h =>
  chain_strict hG (Nat.succ_lt_succ h)

lemma scale_zero : Tendsto (scale hG) atTop (𝓝[>] 0) :=
  (chain_zero hG).comp (tendsto_add_atTop_nat 1)

lemma scale_pos (k : ℕ) : 0 < scale hG k := (chain hG (k+1)).pos

end TruthMines.Results.NikodymNeighborhoods
