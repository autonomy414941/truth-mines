module

public import TruthMines.Results.VacuumCurvatureContinuation.Tail
import Mathlib.Tactic.Linarith

/-! # A common late interval from finitely many estimates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Time

abbrev edge : Filter ℝ := 𝓝[<] (0:ℝ)

variable {R : ℝ} {P : ℝ → Prop}

theorem on_tail (h : 0 < R) : ∀ᶠ t in edge, t ∈ span R := by
  exact mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨-R,neg_neg_of_pos h,Ioo_subset_Ico_self⟩

theorem close_to_end : ∀ᶠ t in edge, t < 0 ∧ -t ≤ 1 := by
  filter_upwards [on_tail zero_lt_one] with t ht
  exact ⟨ht.2,by linarith [ht.1]⟩

theorem choose_tail (hR : 0 < R) (h : ∀ᶠ t in edge, P t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ t ∈ span r, P t := by
  obtain ⟨v,hv,hv'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt (show v < 0 from hv) (neg_neg_of_pos hR))
  obtain ⟨hl,hb⟩ := max_lt_iff.mp hs
  refine ⟨-s,neg_pos.mpr hs',by linarith,?_⟩
  intro t ht
  exact hv' ⟨hl.trans_le (by simpa only [neg_neg] using ht.1),ht.2⟩

theorem finite_tail {P : ℕ → ℝ → Prop} {j : ℕ}
    (h : ∀ i < j, ∀ᶠ t in edge, P i t) :
    ∀ᶠ t in edge, ∀ i < j, P i t := by
  induction j with
  | zero => exact Eventually.of_forall fun _ i hi => (Nat.not_lt_zero i hi).elim
  | succ j ih =>
    filter_upwards [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h j (by omega)] with t ht he
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hh | hh
    · exact hh.symm ▸ he
    exact ht i hh

end Time

end TruthMines.Results.VacuumCurvatureContinuation
