module

public import TruthMines.Results.EvenSlicing.Gap

/-!
# Variation of the dual envelopes at the local scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

variable {d m : ℕ}

open TruthMines.Core.Analysis.TransportDual

namespace Envelope

variable {P : Gauge} (E : Envelope d m P)

private lemma fee_change {x y : Space d} {R : ℝ} (hR : 0 ≤ R) (hxy : dist x y ≤ R)
    {i : Label d} (hi : radius x i ≤ 16 * R) :
    fee m y i P - fee m x i P ≤ P.slope R / 2 * dist x y := by
  rcases hR.eq_or_lt with rfl | hR
  · rw [dist_le_zero.mp hxy]
    simp
  have ha := radius_nonneg x i
  have h := mul_nonneg (P.slope_pos hR).le (dist_nonneg (x := x) (y := y))
  unfold fee
  rcases le_total (radius y i) (radius x i) with e|e
  · linarith [P.mono (mul_nonneg (by norm_num) (radius_nonneg y i))
      (show 4*radius y i ≤ 4*radius x i by linarith)]
  have he := P.local_change (by positivity : 0 ≤ 4*radius x i)
    (by linarith : 4*radius x i ≤ 4*radius y i)
    (by linarith [radius_add x y i] : 4*radius y i ≤ 68*R)
  have he' := mul_le_mul_of_nonneg_left (radius_add x y i) (P.slope_pos hR).le
  linarith [le_abs_self (P.cost (4*radius y i) - P.cost (4*radius x i))]

private lemma one_side {x y : Space d} {R : ℝ} (hR : 0 ≤ R)
    (hx : E.gap x ≤ P.cost (2*(16*R))) (hxy : dist x y ≤ R) :
    E.U y - E.U x ≤ P.slope R / 2 * dist x y ∧
    E.L x - E.L y ≤ P.slope R / 2 * dist x y := by
  obtain ⟨hl,hu⟩ := E.active (by positivity) hx
  constructor
  · have e := E.U_le y (E.hi x)
    unfold U at e ⊢
    exact (show E.upper y (E.hi y) - E.upper x (E.hi x) ≤
      fee m y (E.hi x) P - fee m x (E.hi x) P by unfold upper at e ⊢; linarith).trans
      (fee_change hR hxy hu)
  · have e := E.le_L y (E.lo x)
    unfold L at e ⊢
    exact (show E.lower x (E.lo x) - E.lower y (E.lo y) ≤
      fee m y (E.lo x) P - fee m x (E.lo x) P by unfold lower at e ⊢; linarith).trans
      (fee_change hR hxy hl)

lemma drift {x y : Space d} {R : ℝ} (hR : 0 ≤ R)
    (hx : E.gap x ≤ P.cost (2*R)) (hxy : dist x y ≤ R) :
    |E.gap x - E.gap y| ≤ P.slope R * dist x y ∧
    |E.midpoint x - E.midpoint y| ≤ P.slope R * dist x y := by
  have a := E.one_side hR (hx.trans (P.mono (by positivity) (by linarith))) hxy
  have hy := E.gap_transfer hR hx hxy
  rw [show 16*(R+R) = 2*(16*R) by ring] at hy
  have b := E.one_side hR hy (y := x) (by rwa [dist_comm])
  rw [dist_comm y x] at b
  unfold gap midpoint
  rw [abs_le, abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [a.1,a.2,b.1,b.2]

private lemma cont_of_local {f : Space d → ℝ} {K : ℝ} (hK : 0 < K)
    (h : ∀ x y, dist x y ≤ 12 → |f x - f y| ≤ K * dist x y) : Continuous f := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨min 12 (ε/K), by positivity, fun y hy => ?_⟩
  have hh := lt_min_iff.mp hy
  rw [Real.dist_eq]
  exact (h _ _ hh.1.le).trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hK).mp hh.2))

lemma gap_cont : Continuous E.gap := by
  apply cont_of_local (P.slope_pos (by norm_num : (0:ℝ) < 12))
  intro x y h
  exact (E.drift (by norm_num) (by norm_num; exact E.gap_ub x) h).1

lemma mid_cont : Continuous E.midpoint := by
  apply cont_of_local (P.slope_pos (by norm_num : (0:ℝ) < 12))
  intro x y h
  exact (E.drift (by norm_num) (by norm_num; exact E.gap_ub x) h).2

def mid : Test d := ⟨E.midpoint, E.mid_cont⟩

lemma mid_vanishes : vanishes E.mid 3 := fun _ h => (E.zero_out h.le).2

end Envelope

end TruthMines.EvenSlicing
