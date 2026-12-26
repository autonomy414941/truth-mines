module

public import TruthMines.Results.SubWeyl.Ray.Outer

/-!
# Weighted errors in the dual sum

A rapidly decreasing error can absorb the pointwise square-root
bound for a periodic coefficient. We omit the origin before replacing
either packet, retaining arbitrary power decay in the long range.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight

def zeroCut (c : Coeff) (z : Points) : ℂ := if z = 0 then 0 else c.val z

theorem cut_bound (c : Coeff) (z : Points) : ‖zeroCut c z‖ ≤ √(Q c.modl) := by
  by_cases hz : z = 0
  · simp [zeroCut,hz]
  · rw [zeroCut,ite_eq_right hz]; exact c.point_bound z

def cutWeight (c : Coeff) (B : Frame) (f g : ℝ → ℂ) (z : Points) :=
  zeroCut c z * weight fieldAngle B f g z

def cutSum (c : Sequence) (B : ℕ → Frame) (f g : Window) (i : ℕ) :=
  ∑' z, cutWeight (c i) (B i) (f i) (g i) z

theorem cut_eq (c : Coeff) (B : Frame) (f g : ℝ → ℂ) (z : Points) :
    c.val z * omitted fieldAngle B f g z = cutWeight c B f g z := by
  simp [omitted,cutWeight,zeroCut,ite_mul,mul_ite]

theorem cut_product (c : Coeff) {B : Frame} (hb : 0 < B.vol)
    {f g : ℝ → ℂ} {r s : ℝ} (hf : Rapid f r) (hg : Rapid g s) :
    Summable (cutWeight c B f g) ∧ ‖∑' z, cutWeight c B f g z‖ ≤
      (4*B.vol+2)*(√(Q c.modl)*(r*s))*mass := by
  refine absolute (A := fieldAngle) hb
    (mul_nonneg (sqrt_nonneg _) (mul_nonneg hf.nonneg hg.nonneg)) ?_
  intro z
  rw [cutWeight,norm_mul,mul_assoc]
  refine mul_le_mul (cut_bound c z) ?_
    (mul_nonneg (norm_nonneg _) (mul_nonneg (decay_pos _).le (decay_pos _).le)) (sqrt_nonneg _)
  rw [weight,norm_mul,mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _)
    (mul_nonneg (norm_nonneg _) (decay_pos _).le) hf.nonneg

private theorem cut_error (c : Coeff) {B : Frame} (hb : 0 < B.vol)
    {f g F G : ℝ → ℂ} {r s : ℝ} (hf : Rapid f r) (hg : Rapid g r)
    (hG : Rapid G r) (he : Rapid (F-f) s) (hu : Rapid (G-g) s) :
    ‖∑' z, cutWeight c B F G z‖ ≤ ‖∑' z, cutWeight c B f g z‖ +
      2*((4*B.vol+2)*(√(Q c.modl)*(s*r))*mass) := by
  have hs := (cut_product c hb hf hg).1
  obtain ⟨ht,ht'⟩ := cut_product c hb he hG
  obtain ⟨hv,hv'⟩ := cut_product c hb hf hu
  have hid : (∑' z, cutWeight c B F G z) =
      (∑' z, cutWeight c B f g z) + ((∑' z, cutWeight c B (F-f) G z) +
        (∑' z, cutWeight c B f (G-g) z)) := by
    rw [← ht.tsum_add hv, ← hs.tsum_add (ht.add hv)]
    refine tsum_congr fun z => ?_
    simp only [cutWeight,weight,Pi.sub_apply]
    ring
  rw [hid,two_mul]
  rw [mul_comm r s] at hv'
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ht' hv')))

variable {L : Scale} {c : Sequence} {B : ℕ → Frame}
  {m b a : ℝ} {f g F G : Window}

theorem cut_change (hb : L.Size (volume B) m) (hc : L.Size (level c) b)
    (hf : Tame L f) (hg : Tame L g) (he : Accurate L F f) (hu : Accurate L G g)
    (h : L.Upper (fun i => ‖cutSum c B f g i‖) a) :
    L.Upper (fun i => ‖cutSum c B F G i‖) a := by
  let d := a - max m 0 - b/2 - 1
  have hv := (hb.upper.const_mul 4 (by norm_num)).weaken (le_max_left m 0)
    |>.add ((L.upper_const 2).weaken (le_max_right m 0))
  have hr := hc.sqrt.mul ((L.size_X d).mul (L.size_X 1))
  have hw := hv.mul hr.upper (hb.pos.mono fun _ e => by linarith)
    (hr.pos.mono fun n e => e.le)
  rw [show max m 0 + (b/2 + (d+1)) = a by unfold d; ring] at hw
  have hz := hw.const_mul (2*mass) (mul_nonneg (by norm_num) mass_nonneg)
  refine (h.add hz).mono ?_
  filter_upwards [hb.pos,hf.rapid zero_lt_one,hg.rapid zero_lt_one,hu.rapid hg,
    he d,hu d] with n hn fn gn Gn en un
  refine (cut_error (c n) hn fn gn Gn en un).trans_eq ?_
  congr 1
  unfold volume level
  ring

theorem cut_empty (c : Sequence) (hb : L.Size (volume B) m) (hm : m < 0)
    (hf : Tame L f) (hg : Tame L g) (a : ℝ) :
    L.Upper (fun i => ‖cutSum c B f g i‖) a := by
  apply (L.upper_zero a).mono
  filter_upwards [empty_box fieldAngle hb hm hf hg] with n hn
  have he (z : Points) : cutWeight (c n) (B n) (f n) (g n) z = 0 := by
    by_cases h : z = 0
    · simp [h,cutWeight,zeroCut]
    · rw [cutWeight,hn z h,mul_zero]
  simp [cutSum,he]

end TruthMines.Results.SubWeyl.Ray
