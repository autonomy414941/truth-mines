module

public import TruthMines.Results.SubWeyl.Ray.Dual

/-!
# Reassembling the logarithmic phases

Apply either the outer difference or its Fourier reflection. The
choice depends on the volume alone.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight MeasureTheory

theorem excess_add_left {B : Frame} (c : Coeff) (hb : 0 < B.vol) {f g h : ℝ → ℂ}
    (hf : Smooth f) (hg : Smooth g) (hh : Smooth h) :
    excess c B (f+g) h = excess c B f h + excess c B g h := by
  have he : weighted c B (f+g) h = fun z => weighted c B f h z + weighted c B g h z := by
    ext1 x
    simp only [weighted,weight,Pi.add_apply,add_mul,mul_add]
  simp only [excess,he,(summable_weighted c (summable_weight fieldAngle hb hf hh)).tsum_add (summable_weighted c (summable_weight fieldAngle hb hg hh)),
    removed,mean,Pi.add_apply,integral_add hf.int hg.int]
  ring

theorem excess_add_right {B : Frame} (c : Coeff) (hb : 0 < B.vol) {f g h : ℝ → ℂ}
    (hf : Smooth f) (hg : Smooth g) (hh : Smooth h) :
    excess c B h (f+g) = excess c B h f + excess c B h g := by
  have he : weighted c B h (f+g) = fun z => weighted c B h f z + weighted c B h g z := by
    ext1 x
    simp only [weighted,weight,Pi.add_apply,mul_add]
  simp only [excess,he,(summable_weighted c (summable_weight fieldAngle hb hh hf)).tsum_add (summable_weighted c (summable_weight fieldAngle hb hh hg)),
    removed,mean,Pi.add_apply,integral_add hf.int hg.int]
  ring

variable {L : Scale} {B : ℕ → Frame} {w : Word} {u v m b d a : ℝ} {c : Sequence} {f g : Window}

theorem linear_bound (hb : L.Size (SubWeyl.volume B) m)
    (he : ∀ ⦃f g⦄, Accept L w u f → Accept L w v g →
      Accept L (.B .start) u f → Accept L (.B .start) v g →
      L.Upper (fun i => ‖excess (c i) (B i) (f i) (g i)‖) a)
    (hf : Mix L w u f) (hg : Mix L w v g) :
    L.Upper (fun i => ‖excess (c i) (B i) (f i) (g i)‖) a := by
  induction hf with
  | zero => simpa [excess,weighted,weight,removed,mean] using L.upper_zero a
  | add h k ih ik =>
    apply (ih.add ik).mono
    filter_upwards [hb.pos,h.smooth,k.smooth,hg.smooth] with i bi fi gi hi
    rw [Pi.add_apply,excess_add_left (c i) bi fi gi hi]
    exact norm_add_le _ _
  | congr h e ih =>
    apply ih.mono
    filter_upwards [e] with i ei using by rw [ei]
  | leaf h =>
    induction hg with
    | zero => simpa [excess,weighted,weight,removed,mean] using L.upper_zero a
    | add h₁ h₂ ih ik =>
      apply (ih.add ik).mono
      filter_upwards [hb.pos,h₁.smooth,h₂.smooth,h.1.base.2] with i bi fi gi hi
      rw [Pi.add_apply,excess_add_right (c i) bi fi gi hi]
      exact norm_add_le _ _
    | congr _ e ih =>
      apply ih.mono
      filter_upwards [e] with i ei using by rw [ei]
    | leaf k => exact he h.1 k.1 h.2 k.2

theorem adapt (w : Word) : ∃ z : Word, w.pair.central = z.pair.A.central := by
  induction w with
  | start => exact ⟨.start, by norm_num [Word.pair,Pair.central,Pair.A,Pair.easy]⟩
  | A w _ => exact ⟨w,rfl⟩
  | B w h =>
    obtain ⟨z,hz⟩ := h
    refine ⟨z,?_⟩
    rw [← hz,Word.pair]
    unfold Pair.central Pair.B
    ring

theorem mixed (w : Word) (hb : L.Size (SubWeyl.volume B) m)
    (hc : L.Size (level c) b) (hm : 0 ≤ m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : ∀ z, Mix L z u f) (hg : ∀ z, Mix L z v g)
    (hbd : b ≤ d) (hd : 2*w.pair.central*(b+u+v) ≤ d)
    (ha : m ≤ b+u+v → (m+d)/2 ≤ a) :
    L.Upper (fun i => ‖excess (c i) (B i) (f i) (g i)‖) a := by
  obtain ⟨z,hz⟩ := adapt w
  rw [hz] at hd
  rcases le_or_gt m ((b+u+v)/2) with h|h
  · refine linear_bound hb ?_ (hf (.A z)) (hg (.A z))
    intro F G hF hG hF' hG'
    have ht := short_side hb hc hF hG hu hv hm h hbd hd
    have ho := removed_bound fieldAngle hb hF' hG'
    have ho' : L.Upper (fun i => ‖(c i).avg * removed fieldAngle (B i) (F i) (G i)‖) ((m+d)/2) := by
      refine (ho.weaken (by linarith)).mono ?_
      filter_upwards with i
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (c i).avg_bound
    exact ((ht.add ho').weaken (ha (by linarith))).mono (Eventually.of_forall fun _ => norm_sub_le _ _)
  · exact linear_bound hb (fun _ _ hF hG _ _ => long_side hb hc hF hG hu hv h.le hbd hd ha)
      (hf (.B (.A z))) (hg (.B (.A z)))

end TruthMines.Results.SubWeyl.Ray
