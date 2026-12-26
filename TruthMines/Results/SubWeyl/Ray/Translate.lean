module

public import TruthMines.Results.SubWeyl.Ray.Transform
public import TruthMines.Results.SubWeyl.Poisson

/-!
# Translated summation on one residue class

Poisson summation on the principal sublattice produces the finite
pairing, including the sign and both embedding scales.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight MeasureTheory
open scoped FourierTransform

attribute [local instance] finiteRing

def move (f : ℝ → ℂ) (h x : ℝ) := f (x+h)

theorem smooth_move {f : ℝ → ℂ} (hf : Smooth f) (h : ℝ) : Smooth (move f h) :=
  ⟨hf.1.comp (contDiff_id.add contDiff_const),hf.2.comp_homeomorph (Homeomorph.addRight h)⟩

theorem move_packet (f : ℝ → ℂ) (h p t : ℝ) :
    packet (move f h) p t = wave (h*(p*t)) * packet f p t := by
  have he : 𝓕 (move f h) (p*t) = wave (h*(p*t)) * 𝓕 f (p*t) := by
    rw [transform,transform,← integral_const_mul,
      ← integral_add_right_eq_self (fun x => wave (h*(p*t)) * (wave (-x*(p*t)) * f x)) h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [move]
    rw [← mul_assoc (wave _) (wave _),← wave_add,show h*(p*t) + -(x+h)*(p*t) = -x*(p*t) by ring]
  rw [packet,packet,he,mul_left_comm]

variable (q : NonzeroIdeal) {B : Frame} {p t : ℝ}

def other (B : Frame) (p t : ℝ) := dual fieldAngle (reduce q B) p t

theorem phase_sum (hb : 0 < B.vol) (hp : p ≠ 0) (ht : t ≠ 0) (u v : R) :
    B.x fieldAngle (point u) * (p * (other q B p t).x fieldAngle (point v)) +
    B.y fieldAngle (point u) * (t * (other q B p t).y fieldAngle (point v)) =
      offset q (u*v) := by
  have ha := Frame.left_ne hb
  have hb' := Frame.right_ne hb
  have hz := x₁_ne (gen_inside q).ne
  have hw := x₂_ne (gen_inside q).ne
  change line fieldAngle.d (point u) / B.a *
      (p * (line fieldAngle.d (point v) / (2*fieldAngle.d*p/(B.a/x₁ (gen q))))) +
    line (-fieldAngle.d) (point u) / B.b *
      (t * (line (-fieldAngle.d) (point v) / (-2*fieldAngle.d*t/(B.b/x₂ (gen q))))) = _
  rw [point_left,point_left,point_right,point_right,offset,x₁_mul,x₂_mul]
  simp only [fieldAngle]
  field_simp
  ring

def translateX (B : Frame) (r : Res q) := B.x fieldAngle (point (lift q r))
def translateY (B : Frame) (r : Res q) := B.y fieldAngle (point (lift q r))

theorem transform_row (hb : 0 < B.vol) (hp : p ≠ 0) (ht : t ≠ 0)
    (f g : ℝ → ℂ) (r : Res q) (z : Points) :
    weight fieldAngle (other q B p t) (packet (move f (translateX q B r)) p)
      (packet (move g (translateY q B r)) t) z =
    pairing q r (residue q z) * weight fieldAngle (other q B p t) (packet f p) (packet g t) z := by
  obtain ⟨v,rfl⟩ := point.surjective z
  rw [weight,move_packet,move_packet,mul_mul_mul_comm,← wave_add,translateX,translateY,phase_sum q hb hp ht,
    residual,weight]
  congr 1
  exact (show pairing q r (Ideal.Quotient.mk q.val v) = _ by
    simpa only [lift_mk] using pairing_mk q (lift q r) v).symm

theorem summable_scale {ι : Type} {f g : ι → ℂ} (hs : Summable f) (C : ℝ)
    (hg : ∀ i, ‖g i‖ ≤ C) : Summable (fun i => g i * f i) := by
  apply Summable.of_norm_bounded (hs.norm.mul_left C)
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hg i) (norm_nonneg _)

theorem row_sum (hb : 0 < B.vol) (hp : p ≠ 0) (ht : t ≠ 0)
    {f g : ℝ → ℂ} (hf : Smooth f) (hg : Smooth g)
    (hs : Summable (weight fieldAngle (other q B p t) (packet f p) (packet g t)))
    (r : Res q) :
    (∑' z, weight fieldAngle B f g (join q r z)) =
      (factor fieldAngle (reduce q B) p t : ℂ) *
        ∑' z, pairing q r (residue q z) *
          weight fieldAngle (other q B p t) (packet f p) (packet g t) z := by
  have he (z : Points) : weight fieldAngle B f g (join q r z) =
      weight fieldAngle (reduce q B) (move f (translateX q B r)) (move g (translateY q B r)) z := by
    simp only [weight,join,map_add,lat_left,lat_right,translateX,translateY,move,add_comm]
  simp_rw [he]
  rw [scaled_poisson fieldAngle (reduce_pos q hb) hp ht (smooth_move hf _) (smooth_move hg _)]
  · exact congrArg _ (tsum_congr (transform_row q hb hp ht f g r))
  · change Summable (weight fieldAngle (other q B p t) _ _)
    rw [funext (transform_row q hb hp ht f g r)]
    exact summable_scale hs 1 (fun z => (pairing_norm _ _ _).le)

end TruthMines.Results.SubWeyl.Ray
