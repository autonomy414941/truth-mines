module

public import TruthMines.Results.SubWeyl.Ray.Sizes

/-!
# Selecting an off-diagonal correlation for a moving modulus

The product-formula constraint on this shift uses the smaller frame.
The correlation itself remains on the full lattice.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight

variable {L : Scale} {c : Sequence} {B : ℕ → Frame} {m p q b : ℝ} {f g : Window}

theorem outer_shift (hb : L.Size (volume B) m) (hc : L.Size (level c) b)
    (hf : Tame L f) (hg : Tame L g)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < m-b-p-q) :
    ∃ h : ℕ → Points,
      (∀ᶠ n in L.F, h n ≠ 0 ∧ h n ∈ (small c B n).box fieldAngle (L.X (-p) n) (L.X (-q) n)) ∧
      (L.Upper (fun n => ‖corr (weight fieldAngle (B n) (f n) (g n)) (lat (c n).modl (h n))‖) (b+p+q) →
        L.Upper (fun n => ‖sumAt c B f g n‖) ((m+(b+p+q))/2)) := by
  have hm : 0 ≤ m := by linarith [level_nn hc]
  have hB := small_size hb hc
  have hj := trivial_bound fieldAngle hb (hf.delta (fun _ => 0)) (hg.delta (fun _ => 0))
  rw [max_eq_left hm] at hj
  have he : L.Upper (fun n => ‖corr (weight fieldAngle (B n) (f n) (g n)) 0‖) m := by
    apply hj.mono
    exact Eventually.of_forall fun n => by
      simpa only [map_zero] using
        (congrArg norm (change_weight fieldAngle B f g (fun _ => 0) n)).le
  obtain ⟨r,hr,hfr⟩ := hf
  obtain ⟨s,hs,hgs⟩ := hg
  have ht := charge hb hc (hr.add (L.upper_const 1)) (hs.add (L.upper_const 1))
    (hfr.mono fun n e => by linarith [e.1]) (hgs.mono fun n e => by linarith [e.1])
  rw [max_eq_left (show b ≤ m by linarith)] at ht
  have hv := ((L.size_X (-p)).mul (L.size_X (-q))).mul hB
  have hv' : ∀ᶠ n in L.F, fieldAngle.loss < L.X (-p) n * L.X (-q) n * volume (small c B) n := by
    obtain ⟨a,h₁,h₂⟩ := exists_between (show 0 < -p + -q + (m-b) by linarith)
    filter_upwards [hv.lower h₂,(L.big h₁).eventually_gt_atTop fieldAngle.loss]
      with n hn kn using kn.trans_le hn
  have hu : ∀ᶠ n in L.F, ∃ h : Points, h ≠ 0 ∧
      h ∈ (small c B n).box fieldAngle (L.X (-p) n) (L.X (-q) n) ∧
      ‖sumAt c B f g n‖ ^ 2 ≤ allowance (c n).modl (B n) (r n+1) (s n+1) *
        (‖corr (weight fieldAngle (B n) (f n) (g n)) 0‖ *
          (fieldAngle.loss*(L.X (-p) n*L.X (-q) n*volume (small c B) n)⁻¹) +
            ‖corr (weight fieldAngle (B n) (f n) (g n)) (lat (c n).modl h)‖) := by
    filter_upwards [hb.pos,hfr,hgs,hv',L.pos] with n hn fn gn vn ln
    exact period_shift (c n) hn (zero_le_one.trans fn.1) (zero_le_one.trans gn.1)
      (fun _ => weight_box fn gn) (L.positive _ _) (L.positive _ _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ln.le))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ln.le)) vn
  obtain ⟨h,hgood⟩ := Scale.choose_ev hu
  refine ⟨h, hgood.mono fun n e => ⟨e.1,e.2.1⟩, ?_⟩
  intro hk
  have hi := hv.inv.upper.const_mul fieldAngle.loss fieldAngle.loss_pos.le
  have hd := he.mul hi (Eventually.of_forall fun _ => norm_nonneg _)
    (hv.inv.pos.mono fun _ i => mul_nonneg fieldAngle.loss_pos.le i.le)
  rw [show m + -(-p + -q + (m-b)) = b+p+q by ring] at hd
  have hu' := ht.mul (hd.add hk) (by
    filter_upwards [hfr,hgs,hb.pos] with n fn gn bn
    have hrn := zero_le_one.trans fn.1
    have hsn := zero_le_one.trans gn.1
    exact allowance_nn _ _ (by positivity) (by positivity)) (by
    filter_upwards [hv.inv.pos] with n en
    exact add_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg fieldAngle.loss_pos.le en.le))
      (norm_nonneg _))
  exact Scale.Upper.sq (hu'.mono (hgood.mono fun _ e => e.2.2))

end TruthMines.Results.SubWeyl.Ray
