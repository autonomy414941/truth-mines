module

public import TruthMines.Results.SubWeyl.Tail

/-!
# Replacing the exact Fourier packets by their main terms

The discarded functions are bounded to arbitrary order in the reference
parameter with a fourth-power spatial weight. This controls both total
mass and pointwise evaluation, including the origin.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real

def Accurate (L : Scale) (f g : Window) : Prop :=
  ∀ a, ∀ᶠ n in L.F, Rapid (f n - g n) (L.X a n)

variable {L : Scale} {f g F G : Window} {B : ℕ → Frame} {m a : ℝ} {A : Angle}

theorem Rapid.add {f g : ℝ → ℂ} {a b : ℝ} (hf : Rapid f a) (hg : Rapid g b) :
    Rapid (f+g) (a+b) := by
  intro x
  have hd := (decay_pos x).le
  rw [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) hd).trans
    (by rw [add_mul]; exact add_le_add (hf x) (hg x))

theorem Tame.rapid (hf : Tame L f) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in L.F, Rapid (f n) (L.X a n) := by
  obtain ⟨r,hr,hfr⟩ := hf
  have hp := hfr.mono fun n e => zero_le_one.trans e.1
  have hr' := (L.upper_const 1).add hr
  have hp' := hp.mono fun n e => show 0 ≤ 1+r n by linarith
  have h₂ := hr'.product hr' hp' hp'
  have p₂ := hp'.mono fun n e => mul_nonneg e e
  have h₄ := h₂.product h₂ p₂ p₂
  have p₄ := p₂.mono fun n e => mul_nonneg e e
  have hh := hr.product h₄ hp p₄
  filter_upwards [hh a ha,hfr] with n hn fn
  intro x
  by_cases h : f n x = 0
  · simpa [h] using (L.positive a n).le
  refine (mul_le_mul (fn.2.1 _) ?_ (decay_pos _).le (zero_le_one.trans fn.1)).trans hn
  rw [show (1+r n)*(1+r n)*((1+r n)*(1+r n)) = (1+r n)^4 by ring]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (fn.2.2 _ h) _) _

theorem Accurate.rapid (hf : Tame L f) (he : Accurate L F f) :
    ∀ᶠ n in L.F, Rapid (F n) (L.X 1 n) := by
  filter_upwards [he 0,hf.rapid (by norm_num : (0:ℝ) < 1/2),
    ((L.size_X 0).upper.weaken (by norm_num : (0:ℝ) ≤ 1/2) |>.add
      (L.size_X (1/2)).upper) 1 (by norm_num)] with n hn fn kn
  have hu := hn.add fn
  rw [sub_add_cancel] at hu
  exact fun x => (hu x).trans kn

private theorem error_piece (A : Angle) {B : Frame} (hb : 0 < B.vol)
    {f g F G : ℝ → ℂ} {r s : ℝ} (hf : Rapid f r) (hg : Rapid g r)
    (hG : Rapid G r) (he : Rapid (F-f) s) (hu : Rapid (G-g) s) :
    ‖∑' z, weight A B F G z‖ ≤ ‖∑' z, weight A B f g z‖ +
      2*((4*B.vol+2)*(s*r)*mass) := by
  have hs := (rapid_product A hb hf hg).1
  obtain ⟨ht,ht'⟩ := rapid_product A hb he hG
  obtain ⟨hv,hv'⟩ := rapid_product A hb hf hu
  have hid : (∑' z, weight A B F G z) =
      (∑' z, weight A B f g z) + ((∑' z, weight A B (F-f) G z) +
        (∑' z, weight A B f (G-g) z)) := by
    rw [← ht.tsum_add hv, ← hs.tsum_add (ht.add hv)]
    refine tsum_congr fun z => ?_
    simp only [weight,Pi.sub_apply]
    ring
  rw [hid,two_mul]
  rw [mul_comm r s] at hv'
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ht' hv')))

theorem sum_change (A : Angle) (hb : L.Size (volume B) m) (hf : Tame L f) (hg : Tame L g)
    (he : Accurate L F f) (hu : Accurate L G g)
    (h : L.Upper (fun n => ‖total A B f g n‖) a) :
    L.Upper (fun n => ‖total A B F G n‖) a := by
  let d := a - max m 0 - 1
  have hv := (hb.upper.const_mul 4 (by norm_num)).weaken (le_max_left m 0)
    |>.add ((L.upper_const 2).weaken (le_max_right m 0))
  have hr := ((L.size_X d).mul (L.size_X 1))
  have hw := hv.mul hr.upper (hb.pos.mono fun _ e => by linarith)
    (hr.pos.mono fun n e => e.le)
  rw [show max m 0 + (d+1) = a by unfold d; ring] at hw
  have hz := hw.const_mul (2*mass) (mul_nonneg (by norm_num) mass_nonneg)
  refine (h.add hz).mono ?_
  filter_upwards [hb.pos,hf.rapid zero_lt_one,hg.rapid zero_lt_one,hu.rapid hg,
    he d,hu d] with n hn fn gn Gn en un
  refine (error_piece A hn fn gn Gn en un).trans_eq ?_
  congr 1
  unfold volume
  ring

theorem empty_box (A : Angle) (hb : L.Size (volume B) m) (hm : m < 0)
    (hf : Tame L f) (hg : Tame L g) :
    ∀ᶠ i in L.F, ∀ z : Points, z ≠ 0 → weight A (B i) (f i) (g i) z = 0 := by
  obtain ⟨r,hr,hfr⟩ := hf
  obtain ⟨s,hs,hgs⟩ := hg
  have hp := hfr.mono fun n e => zero_le_one.trans e.1
  have hq := hgs.mono fun n e => zero_le_one.trans e.1
  have he := (hr.product hs hp hq).mul hb.upper
    (by filter_upwards [hp,hq] with n en un using mul_nonneg en un) (hb.pos.mono fun n e => e.le)
  rw [zero_add] at he
  filter_upwards [hb.pos,hfr,hgs,he.lt hm] with i hn fn gn en z hz
  by_contra hu
  obtain ⟨h₁,h₂⟩ := weight_box fn gn hu
  rw [Scale.X_zero] at en
  exact en.not_ge ((Frame.sep A hn hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (abs_nonneg _) (zero_le_one.trans fn.1)) hn.le))

theorem long_zero (A : Angle) (hb : L.Size (volume B) m) (hm : m < 0)
    (hf : Tame L f) (hg : Tame L g) (hz : ∀ᶠ n in L.F, f n 0 * g n 0 = 0) (a : ℝ) :
    L.Upper (fun n => ‖total A B f g n‖) a := by
  apply (L.upper_zero a).mono
  filter_upwards [empty_box A hb hm hf hg,hz] with n he zn
  have hw : ∀ z, weight A (B n) (f n) (g n) z = 0 := by
    intro z
    by_cases h : z = 0
    · simpa [weight,h] using zn
    · exact he z h
  simp [total,hw]

end TruthMines.Results.SubWeyl
