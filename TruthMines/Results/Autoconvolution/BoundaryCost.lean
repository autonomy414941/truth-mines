module

public import TruthMines.Results.Autoconvolution.Average
public import TruthMines.Results.Autoconvolution.Dilation

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

variable {b K : ℝ}

def loss (p K : ℝ) : ℝ := (2*p + cost p) * K ^ (p-1)

lemma loss_pos (hp : 2 < p) (hK : 0 < K) : 0 < loss p K :=
  mul_pos (add_pos (by linarith) (cost_pos hp)) (Real.rpow_pos_of_pos hK _)

private lemma signed_bound (hp : 2 < p) (hf : Prob f R) (hh : Good h)
    (hK : (∫ x, f x ^ 2) ≤ K) (hm : (∫ x, |h x|) ≤ b) :
    (∫ x, selfConv f x ^ (p-1) * selfConv h x) ≤ K ^ (p-1) * b^2 := by
  have K₀ := (integral_nonneg (fun t => sq_nonneg (f t))).trans hK
  have ah : ∀ t, 0 ≤ |h t| := fun _ => abs_nonneg _
  have B : (∫ x, |h x|) ^ 2 ≤ b^2 :=
    pow_le_pow_left₀ (integral_nonneg ah) hm _
  apply le_trans _ (mul_le_mul_of_nonneg_left B (Real.rpow_nonneg K₀ (p-1)))
  rw [sq, ← conv_mass hh.abs hh.abs, ← integral_const_mul]
  refine integral_mono ((hf.self.rp hf.sc (by linarith : 0 < p-1)).mul hh.self).int
    ((hh.abs.convolve hh.abs).int.const_mul _) ?_
  intro x
  have he : |selfConv h x| ≤ conv (fun t => |h t|) (fun t => |h t|) x := by
    simpa only [one_mul, selfConv] using conv_abs_bound hh hh hh.abs hh.abs
      (fun _ => le_rfl) (a := 1) (fun t => by rw [one_mul]) x
  apply mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (Real.rpow_nonneg (hf.sc x) _)
    |>.trans
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (hf.sc x) ((conv_le_sq hf.toGood x).trans hK) (by linarith))
    (conv_nonneg ah ah x)

private lemma unsigned_bound (hp : 2 < p) (hf : Prob f R) (hh : Good h)
    (hK : (∫ x, f x ^ 2) ≤ K) (hb : 0 < b) (hm : (∫ x, |h x|) ≤ b) :
    (∫ x, selfConv f x ^ (p-2) * conv (fun t => |h t|) f x ^ 2) ≤ K ^ (p-1) * b^2 := by
  have K₀ := (integral_nonneg (fun t => sq_nonneg (f t))).trans hK
  have ah : ∀ t, 0 ≤ |h t| := fun _ => abs_nonneg _
  calc
    _ ≤ ∫ x, K ^ (p-2) * conv (fun t => |h t|) f x ^ 2 := by
      have im := (hh.abs.convolve hf.toGood).sq
      apply integral_mono ((hf.self.rp hf.sc (by linarith : 0 < p-2)).mul im).int
        (im.int.const_mul _)
      intro x
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf.sc x)
        ((conv_le_sq hf.toGood x).trans hK) (by linarith)) (sq_nonneg _)
    _ ≤ K ^ (p-2) * (b^2*K) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((conv_sq_mass hh.abs hf.toGood ah hf.nn hb hm).trans
        (mul_le_mul_of_nonneg_left hK (sq_nonneg _))) (Real.rpow_nonneg K₀ _)
    _ = _ := by
      rw [mul_comm (b^2), ← mul_assoc, show p-2 = p-1-1 by ring, rp_step (by linarith) K₀]

lemma small_change (hp : 2 < p) (hf : Prob f R) (hh : Good h) (hle : ∀ t, |h t| ≤ f t)
    (hK : (∫ x, f x ^ 2) ≤ K) (hb : 0 < b) (hm : (∫ x, |h x|) ≤ b) :
    energy p (fun x => f x + h x) + energy p (fun x => f x - h x) ≤
      2 * energy p f + loss p K * b^2 := by
  have H : Change f f h (fun t => |h t|) := ⟨hf.toGood, hf.toGood, hh, hh.abs, hle,
    fun x => by linarith [hf.nn x], fun _ => le_rfl, hle⟩
  have H₁ := mul_le_mul_of_nonneg_left (signed_bound hp hf hh hK hm)
    (show 0 ≤ 2*p by linarith)
  have H₂ := mul_le_mul_of_nonneg_left (unsigned_bound hp hf hh hK hb hm) (cost_pos hp).le
  unfold loss
  linarith only [H.average hp, H₁, H₂]

end TruthMines.Results.Autoconvolution
