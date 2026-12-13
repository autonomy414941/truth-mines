module

public import TruthMines.EvenSlicing.Gap

/-!
# Variation of the dual envelopes at the local scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

variable {d m : ℕ}

namespace Envelope

variable (E : Envelope d m)

private lemma radius_lip (x y : Space d) (i : Label d) :
    |4*radius y i - 4*radius x i| ≤ 4 * dist x y := by
  have h := radius_add y x i
  rw [dist_comm y x] at h
  rw [abs_le]
  constructor <;> linarith [radius_add x y i]

private lemma fee_change {x y : Space d} {R : ℝ} (hR : 0 ≤ R) (hxy : dist x y ≤ R)
    {i : Label d} (hi : radius x i ≤ 16 * R) :
    fee m y i - fee m x i ≤ 136^(m+1) * R^m * dist x y := by
  have ha := radius_nonneg x i
  have hb := radius_nonneg y i
  have hm : max |4*radius y i| |4*radius x i| ≤ 68 * R := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    apply max_le <;> linarith [radius_add x y i]
  have hn : ((m+1 : ℕ) : ℝ) ≤ 2^(m+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m+1)).le
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le _ _ _).trans ?_)
  rw [Nat.add_sub_cancel]
  calc
    _ ≤ 4 * dist x y * 2^(m+1) * (68*R)^m :=
      mul_le_mul (mul_le_mul (radius_lip x y i) hn (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity)
    _ ≤ 68 * dist x y * 2^(m+1) * (68*R)^m := by gcongr; norm_num
    _ = _ := by
      rw [mul_pow, show (136:ℝ) = 2*68 by norm_num, mul_pow, pow_succ (68:ℝ)]
      ring

private lemma one_side {x y : Space d} {R : ℝ} (hR : 0 ≤ R)
    (hx : E.gap x ≤ (2*(16*R))^(m+1)) (hxy : dist x y ≤ R) :
    E.U y - E.U x ≤ 136^(m+1) * R^m * dist x y ∧
    E.L x - E.L y ≤ 136^(m+1) * R^m * dist x y := by
  obtain ⟨hl,hu⟩ := E.active (by positivity) hx
  constructor
  · have e := E.U_le y (E.hi x)
    unfold U at e ⊢
    exact (show E.upper y (E.hi y) - E.upper x (E.hi x) ≤
      fee m y (E.hi x) - fee m x (E.hi x) by unfold upper at e ⊢; linarith).trans
      (fee_change hR hxy hu)
  · have e := E.le_L y (E.lo x)
    unfold L at e ⊢
    exact (show E.lower x (E.lo x) - E.lower y (E.lo y) ≤
      fee m y (E.lo x) - fee m x (E.lo x) by unfold lower at e ⊢; linarith).trans
      (fee_change hR hxy hl)

lemma drift {x y : Space d} {R : ℝ} (hR : 0 ≤ R)
    (hx : E.gap x ≤ (2*R)^(m+1)) (hxy : dist x y ≤ R) :
    |E.gap x - E.gap y| ≤ 272^(m+1) * R^m * dist x y ∧
    |E.midpoint x - E.midpoint y| ≤ 272^(m+1) * R^m * dist x y := by
  have a := E.one_side hR (hx.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)) hxy
  have hy := E.gap_transfer hR hx hxy
  rw [show 16*(R+R) = 2*(16*R) by ring] at hy
  have b := E.one_side hR hy (y := x) (by rwa [dist_comm])
  rw [dist_comm y x] at b
  have t := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (twice_pow 136 (by norm_num) m) (pow_nonneg hR m))
    (dist_nonneg (x := x) (y := y))
  norm_num at t
  have h : 0 ≤ (136:ℝ)^(m+1) * R^m * dist x y := by positivity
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
  apply cont_of_local (K := 272^(m+1) * 12^m) (by positivity)
  intro x y h
  exact (E.drift (by norm_num) (by norm_num; exact E.gap_ub x) h).1

lemma mid_cont : Continuous E.midpoint := by
  apply cont_of_local (K := 272^(m+1) * 12^m) (by positivity)
  intro x y h
  exact (E.drift (by norm_num) (by norm_num; exact E.gap_ub x) h).2

def mid : Test d := ⟨E.midpoint, E.mid_cont⟩

lemma mid_vanishes : vanishes E.mid 3 := fun _ h => (E.zero_out h.le).2

end Envelope

end TruthMines.EvenSlicing
