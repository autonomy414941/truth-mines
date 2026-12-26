module

public import TruthMines.Results.SubWeyl.Pair
public import TruthMines.Results.SubWeyl.Shift

/-!
# The A-process on a diagonal lattice

Allocate the required loss across the two embeddings in proportion
to the local frequencies. At the selected leading correlation a second
use of the product formula guarantees positive remaining frequency.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology

variable {L : Scale} {B : ℕ → Frame} {A : Angle} {p q m : ℝ}

private theorem losses {x y : ℕ → ℝ} (hb : L.Size (volume B) m)
    (hx : L.Upper x (-p)) (hy : L.Upper y (-q))
    (h : ∀ᶠ n in L.F, 0 < x n ∧ 0 < y n ∧ 1 ≤ x n * y n * volume B n) :
    ∃ s r : ℝ, p ≤ s ∧ q ≤ r ∧ s+r ≤ m ∧ L.Size x (-s) ∧ L.Size y (-r) := by
  have xp := h.mono fun n e => e.1
  have yp := h.mono fun n e => e.2.1
  have hn := hb.pos.mono fun n e => e.le
  have hx' := (hy.mul hb.upper (yp.mono fun n e => e.le) hn).mono
    (g := fun n => (x n)⁻¹) (by
      filter_upwards [h] with n he
      rw [inv_le_iff_one_le_mul₀ he.1, mul_comm _ (x n),← mul_assoc]
      exact he.2.2)
  have hy' := (hx.mul hb.upper (xp.mono fun n e => e.le) hn).mono
    (g := fun n => (y n)⁻¹) (by
      filter_upwards [h] with n he
      rw [inv_le_iff_one_le_mul₀ he.2.1, mul_right_comm]
      exact he.2.2)
  obtain ⟨a,_,ha,sa⟩ := Scale.extract xp hx hx'
  obtain ⟨b,_,hb',sb⟩ := Scale.extract yp hy hy'
  have hh := (L.size_const zero_lt_one).le
    (((sa.mul sb).mul hb).upper.mono (h.mono fun n e => e.2.2))
  exact ⟨-a,-b,by linarith,by linarith,by linarith,by rwa [neg_neg],by rwa [neg_neg]⟩

theorem estimate_diff {U V : Test} {w : Pair} (hw : w.Good)
    (hmild : Mild L U) (hbase : Estimate L A U Pair.root)
    (hdiff : Difference L U V) (hchild : Estimate L A V w) : Estimate L A U w.A := by
  intro u v f g B m hf hg hu hv ht hb hm
  by_cases ht' : (1+w.l)*m ≥ u+v
  · have he := hbase hf hg hu hv ht hb hm
    rw [show Pair.root.cost m (u+v) = (u+v)/2 by unfold Pair.cost Pair.root; ring] at he
    exact he.weaken (Pair.diff_large hw ht')
  rw [Pair.diff_cost w m _ hw]
  let b := w.drop m (u+v)
  by_cases hb' : m ≤ b
  · have he := trivial_bound A hb (hmild hf) (hmild hg)
    rw [max_eq_left hm] at he
    exact he.weaken (by change m ≤ (m+b)/2; linarith)
  have hm' : 0 < m := by
    by_contra! hz
    have h0 : m = 0 := by linarith
    apply hb'
    have hk := hw.k₀
    simp only [b,Pair.drop,Pair.cost,h0,mul_zero,add_zero]
    positivity
  have hmt : m < u+v := by nlinarith [hw.l₀]
  have hbp : 0 < b := Pair.drop_pos hw hm' hmt
  let p := b*u/(u+v)
  let q := b*v/(u+v)
  have hpq : p+q = b := by unfold p q; rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ ht.ne']
  have hp : 0 ≤ p := div_nonneg (mul_nonneg hbp.le hu) ht.le
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hbp.le hv) ht.le
  obtain ⟨h,hh,hgoal⟩ := large_shift A hb (hmild hf) (hmild hg) hp hq (by linarith)
  let x := fun n => (B n).x A (h n)
  let y := fun n => (B n).y A (h n)
  let X := fun n => |x n|
  let Y := fun n => |y n|
  have hx : L.Upper X (-p) := (L.size_X _).upper.mono (hh.mono fun _ e => e.2.1)
  have hy : L.Upper Y (-q) := (L.size_X _).upper.mono (hh.mono fun _ e => e.2.2)
  obtain ⟨s,r,hs,hr,hsr,hs',hr'⟩ := losses hb hx hy (by
    filter_upwards [hh,hb.pos] with n en bn
    exact ⟨abs_pos.mpr (Frame.x_ne A bn en.1),abs_pos.mpr (Frame.y_ne A bn en.1),
      Frame.sep A bn en.1⟩)
  have hf' := hdiff hf hu x s hs' (hp.trans hs) (fun he =>
    (div_pos (mul_pos hbp he) ht).trans_le hs)
  have hg' := hdiff hg hv y r hr' (hq.trans hr) (fun he =>
    (div_pos (mul_pos hbp he) ht).trans_le hr)
  have h₁ : max 0 (u-s) ≤ u-p := by
    apply max_le _ (by linarith)
    unfold p
    rw [sub_nonneg,div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right ((not_le.mp hb').trans hmt).le hu]
  have h₂ : max 0 (v-r) ≤ v-q := by
    apply max_le _ (by linarith)
    unfold q
    rw [sub_nonneg,div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right ((not_le.mp hb').trans hmt).le hv]
  have hc := hchild hf' hg' (le_max_left _ _) (le_max_left _ _)
    (by linarith [le_max_right 0 (u-s),le_max_right 0 (v-r)]) hb hm
  have hc' := hc.weaken (Pair.drop_child hw (t := u+v) (by
    change _ ≤ u+v-b
    linarith))
  rw [hpq] at hgoal
  apply hgoal
  apply hc'.mono
  exact Eventually.of_forall fun n => (congrArg norm (change_weight A B f g h n)).le

end TruthMines.Results.SubWeyl
