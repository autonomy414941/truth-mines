module

public import TruthMines.Results.SubWeyl.Ray.Tail

/-!
# The reflected range and all volumes above the conductor

The reflected packets have the same period norm. For volumes exceeding
the conductor the retained dual boxes are empty off the origin.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight

variable {L : Scale} {c : Sequence} {B : ℕ → Frame}
  {m b u v d a : ℝ} {f g : Window} {w : Word}

theorem cut_restore (hb : L.Size (volume B) m) (hc : L.Size (level c) b)
    (hf : Base L u f) (hg : Base L v g) (h : L.Upper (fun n => ‖sumAt c B f g n‖) a)
    (ha : b/2 ≤ a) : L.Upper (fun n => ‖cutSum c B f g n‖) a := by
  obtain ⟨⟨r,hr,hfr⟩,hf'⟩ := hf
  obtain ⟨⟨s,hs,hgs⟩,hg'⟩ := hg
  have hp : ∀ᶠ n in L.F, 0 ≤ r n := hfr.mono fun n e => zero_le_one.trans e.1
  have hq : ∀ᶠ n in L.F, 0 ≤ s n := hgs.mono fun n e => zero_le_one.trans e.1
  have hu := hc.sqrt.upper.mul (hr.product hs hp hq)
    (Eventually.of_forall fun _ => sqrt_nonneg _)
    ((hp.and hq).mono fun _ e => mul_nonneg e.1 e.2)
  rw [add_zero] at hu
  apply (h.add (hu.weaken ha)).mono
  filter_upwards [hb.pos,hfr,hgs,hf',hg'] with n hn fn gn fn' gn'
  have hw := summable_weighted (c n) (summable_weight fieldAngle hn fn' gn')
  have he : cutSum c B f g n =
      sumAt c B f g n - weighted (c n) (B n) (f n) (g n) 0 := by
    rw [sumAt,hw.tsum_eq_add_tsum_ite 0,add_sub_cancel_left]
    refine tsum_congr fun z => ?_
    simp [cutWeight,zeroCut,weighted,ite_mul]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [weighted,norm_mul]
  exact mul_le_mul ((c n).point_bound 0) (weight_norm fn gn 0)
    (norm_nonneg _) (sqrt_nonneg _)

theorem long_side (hb : L.Size (volume B) m) (hc : L.Size (level c) b)
    (hf : Accept L (.B (.A w)) u f) (hg : Accept L (.B (.A w)) v g)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : (b+u+v)/2 ≤ m)
    (hbd : b ≤ d) (hd : 2*w.pair.A.central*(b+u+v) ≤ d)
    (ha : m ≤ b+u+v → (m+d)/2 ≤ a) :
    L.Upper (fun i => ‖excess (c i) (B i) (f i) (g i)‖) a := by
  obtain ⟨p,F,hp,hF,he,_⟩ := hf.2
  obtain ⟨q,G,hq,hG,hu',_⟩ := hg.2
  let D := fun i => other (c i).modl (B i) (p i) (q i)
  let C := fun i => (c i).star
  have hC : L.Size (level C) b := hc
  have hD : L.Size (volume D) (b+u+v-m) := by
    rw [show b+u+v-m = u+v-(m-b) by ring]
    exact dual_size fieldAngle (small_size hb hc) hp hq
  have hs : L.Size (fun i => pref (c i) (B i) (p i) (q i)) (m-(b+u+v)/2) := by
    rw [show m-(b+u+v)/2 = m-b-(u+v)/2+b/2 by ring]
    exact (factor_size fieldAngle (small_size hb hc) hp hq).mul hc.sqrt
  have ht : L.Upper (fun i => ‖cutSum C D F G i‖) (a-(m-(b+u+v)/2)) := by
    rcases le_or_gt m (b+u+v) with hm'|hm'
    · have h := short_side hD hC hF hG hu hv (by linarith) (by linarith) hbd hd
      exact (cut_restore hD hC hF.base hG.base h (by linarith)).weaken (by linarith [ha hm'])
    · exact cut_empty C hD (by linarith) hF.base.1 hG.base.1 _
  have ht' := cut_change hD hC hF.base.1 hG.base.1 he hu' ht
  have h := hs.upper.mul ht' (hs.pos.mono fun _ e => e.le)
    (Eventually.of_forall fun _ => norm_nonneg _)
  rw [add_sub_cancel] at h
  apply h.mono
  filter_upwards [hf.base.2,hg.base.2,hb.pos,hp.pos,hq.pos,he.rapid hF.base.1,hu'.rapid hG.base.1,
    hD.pos,hs.pos] with i fi gi bi pi' qi ei ui di si
  rw [excess_poisson (c i) bi (abs_pos.mp pi') (abs_pos.mp qi) fi gi
    (rapid_product fieldAngle di ei ui).1, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos si]
  simp_rw [cut_eq]
  exact le_rfl

end TruthMines.Results.SubWeyl.Ray
