module

public import TruthMines.Results.Autoconvolution.Bounds

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

variable {w : ℝ → ℝ} {a : ℝ}

lemma addInt (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x + g x) := hf.add hg

lemma plus_sc (hg : Good g) (hh : Good h) (x : ℝ) :
    selfConv (fun t => g t + h t) x = selfConv g x + 2 * conv h g x + selfConv h x := by
  have he : ∀ t, (g t + h t) * (g (x-t)+h (x-t)) =
      (g t*g (x-t) + h t*g (x-t)) + (g t*h (x-t) + h t*h (x-t)) := by
    intro t; ring
  unfold selfConv conv
  simp_rw [he]
  rw [integral_add (addInt (hg.pair hg x) (hh.pair hg x)) (addInt (hg.pair hh x) (hh.pair hh x)),
    integral_add (hg.pair hg x) (hh.pair hg x), integral_add (hg.pair hh x) (hh.pair hh x)]
  change conv g g x + conv h g x + (conv g h x + conv h h x) =
    conv g g x + 2 * conv h g x + conv h h x
  rw [conv_comm g h]
  ring

lemma minus_sc (hg : Good g) (hh : Good h) (x : ℝ) :
    selfConv (fun t => g t - h t) x = selfConv g x - 2 * conv h g x + selfConv h x := by
  have he : ∀ t, (g t - h t) * (g (x-t)-h (x-t)) =
      (g t*g (x-t) - h t*g (x-t)) - (g t*h (x-t) - h t*h (x-t)) := by
    intro t; ring
  unfold selfConv conv
  simp_rw [he]
  rw [integral_sub ((hg.pair hg x).sub' (hh.pair hg x)) ((hg.pair hh x).sub' (hh.pair hh x)),
    integral_sub (hg.pair hg x) (hh.pair hg x), integral_sub (hg.pair hh x) (hh.pair hh x)]
  change conv g g x - conv h g x - (conv g h x - conv h h x) =
    conv g g x - 2 * conv h g x + conv h h x
  rw [conv_comm g h]
  ring

lemma sc_le (hf : Good f) (hg : Good g) (ng : ∀ t, 0 ≤ g t)
    (hu : ∀ t, g t ≤ a * f t) (x : ℝ) :
    selfConv g x ≤ a^2 * selfConv f x := by
  unfold selfConv conv
  rw [← integral_const_mul]
  refine integral_mono (hg.pair hg x) ((hf.pair hf x).const_mul _) ?_
  intro t
  dsimp
  calc
    _ ≤ a * f t * (a * f (x-t)) :=
      mul_le_mul (hu _) (hu _) (ng _) ((ng _).trans (hu _))
    _ = _ := by ring

lemma conv_abs_bound (hh : Good h) (hg : Good g) (hw : Good w) (hf : Good f)
    (lh : ∀ t, |h t| ≤ w t) (ug : ∀ t, |g t| ≤ a * f t) (x : ℝ) :
    |conv h g x| ≤ a * conv w f x := by
  unfold conv
  rw [← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (hh.pair hg x).abs ((hw.pair hf x).const_mul _) ?_
  intro t
  dsimp
  rw [abs_mul, mul_left_comm a]
  exact mul_le_mul (lh _) (ug _) (abs_nonneg _) ((abs_nonneg _).trans (lh _))

/-- Control both signs at once. The envelope f is held fixed across the sequence
of perturbations, while g is allowed to change. -/
structure Change (f g h w : ℝ → ℝ) : Prop where
  gf : Good f
  gg : Good g
  gh : Good h
  gw : Good w
  low : ∀ x, |h x| ≤ g x
  high : ∀ x, g x ≤ 2 * f x
  dom : ∀ x, |h x| ≤ w x
  small : ∀ x, w x ≤ f x

lemma Change.ng (H : Change f g h w) (x : ℝ) : 0 ≤ g x := (abs_nonneg _).trans (H.low x)
lemma Change.nw (H : Change f g h w) (x : ℝ) : 0 ≤ w x := (abs_nonneg _).trans (H.dom x)
lemma Change.nf (H : Change f g h w) (x : ℝ) : 0 ≤ f x := (H.nw x).trans (H.small x)
lemma Change.nplus (H : Change f g h w) (x : ℝ) : 0 ≤ g x + h x := by
  linarith [(abs_le.mp (H.low x)).1]
lemma Change.nminus (H : Change f g h w) (x : ℝ) : 0 ≤ g x - h x :=
  sub_nonneg.mpr (abs_le.mp (H.low x)).2

def cost (p : ℝ) : ℝ := 50 * p * (p-1) * 9 ^ (p-2)

lemma cost_pos (hp : 2 < p) : 0 < cost p := by
  have hp₁ : 0 < p-1 := by linarith
  have hp₀ : 0 < p := by linarith
  unfold cost
  positivity

end TruthMines.Results.Autoconvolution
