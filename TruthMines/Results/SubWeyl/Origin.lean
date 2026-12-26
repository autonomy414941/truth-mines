module

public import TruthMines.Results.SubWeyl.Mix

/-!
# Removing the dual frequency zero

For analytic continuation we remove this term at *every* scale.
The remainder then has arbitrary power decay beyond the conductor
even when neither embedding is oscillating.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real
open scoped FourierTransform

def mean (A : Angle) (f g : ℝ → ℂ) :=
  (∫ x, f x) * (∫ y, g y) / ((2*A.d : ℝ) : ℂ)

def removed (A : Angle) (B : Frame) (f g : ℝ → ℂ) := (B.vol : ℂ) * mean A f g

def centered (A : Angle) (B : Frame) (f g : ℝ → ℂ) :=
  (∑' z, weight A B f g z) - removed A B f g

def omitted (A : Angle) (B : Frame) (f g : ℝ → ℂ) (z : Points) :=
  if z = 0 then (0:ℂ) else weight A B f g z

theorem origin_packet (A : Angle) (B : Frame) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f g : ℝ → ℂ) :
    removed A B f g = (factor A B p q : ℂ) * (packet f p 0 * packet g q 0) := by
  have hp' : (↑(√|p|) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (abs_pos.mpr hp)).ne'
  have hq' : (↑(√|q|) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (abs_pos.mpr hq)).ne'
  have hd := A.pos
  simp only [packet,mul_zero,transform,wave_zero,one_mul,removed,mean,factor]
  push_cast
  field_simp

theorem centered_poisson (A : Angle) {B : Frame} (hb : 0 < B.vol) {p q : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) {f g : ℝ → ℂ} (hf : Smooth f) (hg : Smooth g)
    (hdual : Summable (weight A (dual A B p q) (packet f p) (packet g q))) :
    centered A B f g = (factor A B p q : ℂ) *
      ∑' z, omitted A (dual A B p q) (packet f p) (packet g q) z := by
  rw [centered,scaled_poisson A hb hp hq hf hg hdual,hdual.tsum_eq_add_tsum_ite 0,
    origin_packet A B hp hq]
  simp only [omitted, weight,map_zero,mul_add,add_sub_cancel_left]

variable {A : Angle} {L : Scale} {f g F G : Window} {B : ℕ → Frame} {m t : ℝ}

theorem Accurate.origin (hf : Tame L f) (he : Accurate L F f) :
    L.Upper (fun i => ‖F i 0‖) 0 := by
  obtain ⟨D,hD,hf'⟩ := hf
  apply ((L.upper_const 1).add hD).mono
  filter_upwards [he 0,hf'] with i hi fi
  have hi' := hi 0
  simp only [Pi.sub_apply,decay,abs_zero,add_zero,one_pow,mul_one,Scale.X_zero] at hi'
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hi' (fi.2.1 _))

private theorem Rapid.one_zero {f g F G : ℝ → ℂ} {r s : ℝ}
    (hF : Rapid F r) (hG : Rapid G r) (he : Rapid (F-f) s) (hu : Rapid (G-g) s)
    {x y : ℝ} (hz : f x * g y = 0) :
    ‖F x * G y‖ * (decay x * decay y) ≤ s*r := by
  rw [norm_mul,mul_mul_mul_comm]
  rcases mul_eq_zero.mp hz with h|h
  · have ht := he x
    rw [Pi.sub_apply,h,sub_zero] at ht
    exact mul_le_mul ht (hG y) (mul_nonneg (norm_nonneg _) (decay_pos _).le) he.nonneg
  · have ht := hu y
    rw [Pi.sub_apply,h,sub_zero] at ht
    rw [mul_comm s r]
    exact mul_le_mul (hF x) ht (mul_nonneg (norm_nonneg _) (decay_pos _).le) hF.nonneg

theorem omitted_small (A : Angle) (hb : L.Size (volume B) m) (hm : m < 0)
    (hf : Tame L f) (hg : Tame L g) (he : Accurate L F f) (hu : Accurate L G g) (a : ℝ) :
    L.Upper (fun i => ‖∑' z, omitted A (B i) (F i) (G i) z‖) a := by
  have hv := ((hb.upper.weaken hm.le).const_mul 4 (by norm_num)).add (L.upper_const 2)
  have hr := (L.size_X (a-1)).mul (L.size_X 1)
  have hh := hv.mul hr.upper (hb.pos.mono fun i e => by linarith)
    (hr.pos.mono fun i e => e.le)
  rw [zero_add,sub_add_cancel] at hh
  refine (hh.const_mul mass mass_nonneg).mono ?_
  filter_upwards [hb.pos,empty_box A hb hm hf hg,he.rapid hf,hu.rapid hg,he (a-1),hu (a-1)]
    with i bi zi Fi Gi ei ui
  rw [mul_comm mass]
  refine (absolute (A := A) (B := B i) bi (mul_nonneg (L.positive (a-1) i).le
    (L.positive 1 i).le) ?_).2
  intro z
  by_cases h : z = 0
  · simp only [omitted,h,ite_true,norm_zero,zero_mul]
    exact mul_nonneg (L.positive _ i).le (L.positive _ i).le
  · rw [omitted,ite_eq_right h]
    exact Rapid.one_zero Fi Gi ei ui (zi z h)

end TruthMines.Results.SubWeyl
