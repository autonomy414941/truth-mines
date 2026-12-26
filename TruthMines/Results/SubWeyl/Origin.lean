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

variable {A : Angle} {L : Scale} {f g F G : Window} {B : ℕ → Frame} {m t : ℝ}

theorem Accurate.origin (hf : Tame L f) (he : Accurate L F f) :
    L.Upper (fun i => ‖F i 0‖) 0 := by
  obtain ⟨D,hD,hf'⟩ := hf
  apply ((L.upper_const 1).add hD).mono
  filter_upwards [he 0,hf'] with i hi fi
  have hi' := hi 0
  simp only [Pi.sub_apply,decay,abs_zero,add_zero,one_pow,mul_one,Scale.X_zero] at hi'
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hi' (fi.2.1 _))

variable {u v : ℝ}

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

end TruthMines.Results.SubWeyl
