module

public import TruthMines.Results.SubWeyl.Ray.Shift

/-!
# Absorbing the full residue norm at the outer process

Write b for the logarithmic index, u,v for the local exponents and
m for the volume exponent. On the short side of the functional
equation we only need an ordinary unweighted pair after one shift.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight

variable {L : Scale} {c : Sequence} {B : ℕ → Frame}
  {m u v b d : ℝ} {f g : Window} {w : Word}

theorem budget {P : Pair} (hg : P.Good) {s y : ℝ} (hm : m ≤ s/2)
    (hd : 2*P.A.central*s ≤ d) (hy : y ≤ s-d) : P.cost m y ≤ d := by
  have hk := hg.k₀
  have he : 2*P.A.central*s = P.drop (s/2) s := by
    unfold Pair.central Pair.A Pair.drop Pair.cost
    field_simp
    ring
  rw [he] at hd
  have ht := Pair.drop_child hg (hu := hy.trans (sub_le_sub_left hd s))
  refine le_trans ?_ (ht.trans hd)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by linarith [hg.l₀,hg.k₁]))

theorem short_strict (hb : L.Size (volume B) m) (hc : L.Size (level c) b)
    (hf : Accept L (.A w) u f) (hg : Accept L (.A w) v g)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ m) (hm' : m ≤ (b+u+v)/2)
    (hbd : b < d) (hd : 2*w.pair.A.central*(b+u+v) ≤ d) :
    L.Upper (fun n => ‖sumAt c B f g n‖) ((m+d)/2) := by
  by_cases hmd : m ≤ d
  · exact (short_bound hb hc hm hf.base.1 hg.base.1).weaken
      (by linarith [max_le hmd hbd.le])
  have ht : 0 < u+v := by linarith [level_nn hc]
  have hb' := small_size hb hc
  have hbp : 0 < d-b := sub_pos.mpr hbd
  let p := (d-b)*u/(u+v)
  let q := (d-b)*v/(u+v)
  have hpq : b+p+q = d := by
    unfold p q
    rw [add_assoc,← add_div,← mul_add,mul_div_cancel_right₀ _ ht.ne']
    ring
  have hp : 0 ≤ p := div_nonneg (mul_nonneg hbp.le hu) ht.le
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hbp.le hv) ht.le
  obtain ⟨h,hh,hgoal⟩ := outer_shift hb hc hf.base.1 hg.base.1 hp hq (by linarith)
  let H := fun n => lat (c n).modl (h n)
  let x := fun n => (B n).x fieldAngle (H n)
  let y := fun n => (B n).y fieldAngle (H n)
  let X := fun n => |x n|
  let Y := fun n => |y n|
  have hx : L.Upper X (-p) := by
    apply (L.size_X _).upper.mono
    filter_upwards [hh] with n e
    unfold X x H
    rw [lat_left]
    exact e.2.1
  have hy : L.Upper Y (-q) := by
    apply (L.size_X _).upper.mono
    filter_upwards [hh] with n e
    unfold Y y H
    rw [lat_right]
    exact e.2.2
  obtain ⟨s,r,hs,hr,hsr,hs',hr'⟩ := losses hb' hx hy (by
    filter_upwards [hh,hb'.pos] with n en bn
    unfold X Y x y H
    rw [lat_left,lat_right]
    exact ⟨abs_pos.mpr (Frame.x_ne fieldAngle bn en.1),abs_pos.mpr (Frame.y_ne fieldAngle bn en.1),
      Frame.sep fieldAngle bn en.1⟩)
  have hf' := hf.2.2 x s hs' (hp.trans hs) (fun he =>
    (div_pos (mul_pos hbp he) ht).trans_le hs)
  have hg' := hg.2.2 y r hr' (hq.trans hr) (fun he =>
    (div_pos (mul_pos hbp he) ht).trans_le hr)
  have hdv : d-b ≤ u+v := by linarith [level_nn hc]
  have h₁ : max 0 (u-s) ≤ u-p := by
    apply max_le _ (by linarith)
    unfold p
    rw [sub_nonneg,div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right hdv hu]
  have h₂ : max 0 (v-r) ≤ v-q := by
    apply max_le _ (by linarith)
    unfold q
    rw [sub_nonneg,div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right hdv hv]
  have ht' : 0 < max 0 (u-s) + max 0 (v-r) := by
    linarith [le_max_right 0 (u-s),le_max_right 0 (v-r),level_nn hc]
  have hc' := iterate_pairs L fieldAngle w hf' hg' (le_max_left _ _) (le_max_left _ _) ht' hb hm
  rw [hpq] at hgoal
  apply hgoal
  apply (hc'.weaken (budget w.good hm' hd (by linarith))).mono
  exact Eventually.of_forall fun n => (congrArg norm (change_weight fieldAngle B f g H n)).le

theorem short_side (hb : L.Size (volume B) m) (hc : L.Size (level c) b)
    (hf : Accept L (.A w) u f) (hg : Accept L (.A w) v g)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ m) (hm' : m ≤ (b+u+v)/2)
    (hbd : b ≤ d) (hd : 2*w.pair.A.central*(b+u+v) ≤ d) :
    L.Upper (fun n => ‖sumAt c B f g n‖) ((m+d)/2) := by
  intro a ha
  obtain ⟨d',h₁,h₂⟩ := exists_between (show d < 2*a-m by linarith)
  exact short_strict hb hc hf hg hu hv hm hm' (hbd.trans_lt h₁)
    (hd.trans h₁.le) a (by linarith)

end TruthMines.Results.SubWeyl.Ray
