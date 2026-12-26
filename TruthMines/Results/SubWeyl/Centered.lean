module

public import TruthMines.Results.SubWeyl.Origin

/-!
# The centered lattice bound

The mixed sums are finite additive combinations, so each step is
linear in the local weights. For volume greater than conductor we get
arbitrary power decay after subtraction, including frequency zero.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real MeasureTheory

theorem centered_add_left {A : Angle} {B : Frame} (hb : 0 < B.vol) {f g h : ℝ → ℂ}
    (hf : Smooth f) (hg : Smooth g) (hh : Smooth h) :
    centered A B (f+g) h = centered A B f h + centered A B g h := by
  have he : weight A B (f+g) h = fun z => weight A B f h z + weight A B g h z := by
    ext1 x
    simp only [weight,Pi.add_apply,add_mul]
  simp only [centered,he,(summable_weight A hb hf hh).tsum_add (summable_weight A hb hg hh),
    removed,mean,Pi.add_apply,integral_add hf.int hg.int]
  ring

theorem centered_add_right {A : Angle} {B : Frame} (hb : 0 < B.vol) {f g h : ℝ → ℂ}
    (hf : Smooth f) (hg : Smooth g) (hh : Smooth h) :
    centered A B h (f+g) = centered A B h f + centered A B h g := by
  have he : weight A B h (f+g) = fun z => weight A B h f z + weight A B h g z := by
    ext1 x
    simp only [weight,Pi.add_apply,mul_add]
  simp only [centered,he,(summable_weight A hb hh hf).tsum_add (summable_weight A hb hh hg),
    removed,mean,Pi.add_apply,integral_add hf.int hg.int]
  ring

variable {L : Scale} {A : Angle} {B : ℕ → Frame} {w : Word} {u v m a : ℝ} {f g : Window}

theorem removed_bound (A : Angle) (hb : L.Size (SubWeyl.volume B) m)
    (hf : Accept L (.B .start) u f) (hg : Accept L (.B .start) v g) :
    L.Upper (fun i => ‖removed A (B i) (f i) (g i)‖) (m-(u+v)/2) := by
  obtain ⟨p,F,hp,hF,he,_⟩ := hf.2
  obtain ⟨q,G,hq,hG,hu,_⟩ := hg.2
  have h₁ := (he.origin hF.1).product (hu.origin hG.1)
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => norm_nonneg _)
  have hs := factor_size A hb hp hq
  have h := hs.upper.mul h₁ (hs.pos.mono fun _ e => e.le)
    (Eventually.of_forall fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [add_zero] at h
  apply h.mono
  filter_upwards [hp.pos,hq.pos,hs.pos] with i pi' qi si
  rw [origin_packet _ _ (abs_pos.mp pi') (abs_pos.mp qi),norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos si]
  exact le_rfl

theorem centered_long (A : Angle) (hb : L.Size (SubWeyl.volume B) m)
    (hf : Accept L (.B .start) u f) (hg : Accept L (.B .start) v g)
    (hm : u+v < m) (a : ℝ) :
    L.Upper (fun i => ‖centered A (B i) (f i) (g i)‖) a := by
  obtain ⟨p,F,hp,hF,he,_⟩ := hf.2
  obtain ⟨q,G,hq,hG,hu,_⟩ := hg.2
  have hd := dual_size A hb hp hq
  have hs := factor_size A hb hp hq
  have ht := omitted_small A hd (sub_neg.mpr hm) hF.1 hG.1 he hu (a-(m-(u+v)/2))
  have h := hs.upper.mul ht (hs.pos.mono fun _ e => e.le)
    (Eventually.of_forall fun _ => norm_nonneg _)
  rw [add_sub_cancel] at h
  apply h.mono
  filter_upwards [hf.base.2,hg.base.2,hb.pos,hp.pos,hq.pos,he.rapid hF.1,hu.rapid hG.1,hd.pos,
    hs.pos] with i fi gi bi pi' qi ei ui di si
  rw [centered_poisson A bi (abs_pos.mp pi') (abs_pos.mp qi) fi gi
    (rapid_product A di ei ui).1, norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_pos si]
  exact le_rfl

private theorem leaf_estimate (A : Angle) (hb : L.Size (SubWeyl.volume B) m) (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : m ≤ u+v → w.pair.cost m (u+v) ≤ a)
    (hf : Accept L w u f ∧ Accept L (.B .start) u f)
    (hg : Accept L w v g ∧ Accept L (.B .start) v g) :
    L.Upper (fun i => ‖centered A (B i) (f i) (g i)‖) a := by
  rcases le_or_gt m (u+v) with he|he
  · have h : L.Upper (fun n => ‖total A B f g n‖) (w.pair.cost m (u+v)) := by
      by_cases ht : 0 < u+v
      · exact iterate_pairs L A w hf.1 hg.1 hu hv ht hb hm
      · have h₀ : m = 0 := by linarith
        have h₁ : u+v = 0 := by linarith
        exact (trivial_bound A hb hf.1.base.1 hg.1.base.1).weaken (by simp [Pair.cost,h₀,h₁])
    have hcost : m-(u+v)/2 ≤ w.pair.cost m (u+v) := by
      unfold Pair.cost
      nlinarith [w.good.l₀, mul_nonneg w.good.k₀ (sub_nonneg.mpr he),
        mul_le_mul_of_nonneg_right w.good.l₀ hm]
    exact (((h.add ((removed_bound A hb hf.2 hg.2).weaken hcost)).weaken
      (hc he))).mono (Eventually.of_forall fun _ => norm_sub_le _ _)
  · exact centered_long A hb hf.2 hg.2 he _

theorem mix_estimate (A : Angle) (hb : L.Size (SubWeyl.volume B) m) (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : m ≤ u+v → w.pair.cost m (u+v) ≤ a)
    (hf : Mix L w u f) (hg : Mix L w v g) :
    L.Upper (fun i => ‖centered A (B i) (f i) (g i)‖) a := by
  induction hf with
  | zero => simpa [centered,weight,removed,mean] using L.upper_zero a
  | add h k ih ik =>
    apply (ih.add ik).mono
    filter_upwards [hb.pos,h.smooth,k.smooth,hg.smooth] with i bi fi gi hi
    rw [Pi.add_apply,centered_add_left bi fi gi hi]
    exact norm_add_le _ _
  | congr h e ih =>
    apply ih.mono
    filter_upwards [e] with i ei using by rw [ei]
  | leaf h =>
    induction hg with
    | zero => simpa [centered,weight,removed,mean] using L.upper_zero a
    | add h₁ h₂ ih ik =>
      apply (ih.add ik).mono
      filter_upwards [hb.pos,h₁.smooth,h₂.smooth,h.1.base.2] with i bi fi gi hi
      rw [Pi.add_apply,centered_add_right bi fi gi hi]
      exact norm_add_le _ _
    | congr _ e ih =>
      apply ih.mono
      filter_upwards [e] with i ei using by rw [ei]
    | leaf k => exact leaf_estimate A hb hm hu hv hc h k

end TruthMines.Results.SubWeyl
