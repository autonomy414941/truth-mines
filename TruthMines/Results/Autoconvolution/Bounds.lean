module

public import TruthMines.Results.Autoconvolution.Power
public import TruthMines.Results.Autoconvolution.Algebra

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

lemma conv_le_sq (hf : Good f) (x : ℝ) : selfConv f x ≤ ∫ t, f t ^ 2 := by
  have hh : Integrable (fun y => f (x-y)^2) := hf.sq.int.comp_sub_left x
  have e := integral_mono ((hf.pair hf x).const_mul 2) (hf.sq.int.add hh)
    (fun y => show 2 * (f y * f (x-y)) ≤ f y ^ 2 + f (x-y)^2 by
      nlinarith [sq_nonneg (f y - f (x-y))])
  change (∫ y, 2 * (f y * f (x-y))) ≤ ∫ y, f y ^ 2 + f (x-y)^2 at e
  rw [integral_const_mul, integral_add hf.sq.int hh,
    integral_sub_left_eq_self (fun y => f y ^ 2) volume x] at e
  unfold selfConv conv
  linarith

lemma conv_point (hp : 1 < p) (hf : Good f) (hg : Good g)
    (nf : ∀ t, 0 ≤ f t) (ng : ∀ t, 0 ≤ g t) (hm : 0 < M) (hM : (∫ t, f t) ≤ M) (x : ℝ) :
    conv f g x ^ p ≤ M ^ (p-1) * conv f (fun t => g t ^ p) x := by
  let a := conv f g x / M
  have ha : 0 ≤ a := div_nonneg (conv_nonneg nf ng x) hm.le
  have eq : conv f g x = M * a := (mul_div_cancel₀ _ hm.ne').symm
  have hh : (∫ t, p * a ^ (p-1) * (f t * g (x-t))) ≤
      ∫ t, (p-1) * a ^ p * f t + f t * g (x-t)^p := by
    refine integral_mono ((hf.pair hg x).const_mul _)
      ((hf.int.const_mul _).add (hf.pair (hg.rp ng (by linarith : 0 < p)) x)) ?_
    intro t
    change p * a ^ (p-1) * (f t * g (x-t)) ≤ (p-1) * a ^ p * f t + f t * g (x-t)^p
    have q := tangent hp ha (ng (x-t))
    rw [mul_sub, mul_assoc p _ a, rp_step hp ha] at q
    linarith only [mul_le_mul_of_nonneg_left q (nf t)]
  rw [integral_const_mul, integral_add (hf.int.const_mul _)
    (hf.pair (hg.rp ng (by linarith : 0 < p)) x), integral_const_mul] at hh
  change p * a ^ (p-1) * conv f g x ≤ (p-1) * a ^ p * (∫ t, f t) +
    conv f (fun t => g t ^ p) x at hh
  rw [eq, show p * a ^ (p-1) * (M*a) = p * M * (a ^ (p-1) * a) by ring, rp_step hp ha] at hh
  have hb : M * a ^ p ≤ conv f (fun t => g t ^ p) x := by
    linarith only [hh, mul_le_mul_of_nonneg_left hM
      (mul_nonneg (sub_nonneg.mpr hp.le) (Real.rpow_nonneg ha p))]
  rw [eq, Real.mul_rpow hm.le ha, ← rp_step hp hm.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hm.le _)

lemma conv_sq_point (hf : Good f) (hg : Good g) (nf : ∀ t, 0 ≤ f t)
    (ng : ∀ t, 0 ≤ g t) (hm : 0 < M) (hM : (∫ t, f t) ≤ M) (x : ℝ) :
    conv f g x ^ 2 ≤ M * conv f (fun t => g t ^ 2) x := by
  simpa only [Real.rpow_two, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one] using
    conv_point (p := 2) (by norm_num) hf hg nf ng hm hM x

lemma conv_sq_mass (hf : Good f) (hg : Good g) (nf : ∀ t, 0 ≤ f t)
    (ng : ∀ t, 0 ≤ g t) (hm : 0 < M) (hM : (∫ t, f t) ≤ M) :
    (∫ x, conv f g x ^ 2) ≤ M^2 * ∫ t, g t ^ 2 := by
  have e := integral_mono (hf.convolve hg).sq.int
    ((hf.convolve hg.sq).int.const_mul M) (conv_sq_point hf hg nf ng hm hM)
  change (∫ x, conv f g x ^ 2) ≤ ∫ x, M * conv f (fun t => g t ^ 2) x at e
  rw [integral_const_mul, conv_mass hf hg.sq] at e
  rw [sq, mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM
    (integral_nonneg (fun _ => sq_nonneg _))) hm.le)

lemma Prob.average (hp : 1 < p) (hf : Prob f R) (hg : Good g)
    (ng : ∀ t, 0 ≤ g t) : (∫ x, conv f g x ^ p) ≤ ∫ x, g x ^ p := by
  have pp : 0 < p := by linarith
  calc
    _ ≤ ∫ x, conv f (fun t => g t ^ p) x := by
      refine integral_mono ((hf.toGood.convolve hg).rp (conv_nonneg hf.nn ng) pp).int
        (hf.toGood.convolve (hg.rp ng pp)).int ?_
      intro x
      simpa only [Real.one_rpow, one_mul] using
        conv_point hp hf.toGood hg hf.nn ng one_pos hf.mass.le x
    _ = _ := by rw [conv_mass hf.toGood (hg.rp ng pp), hf.mass, one_mul]

lemma Prob.smooth (hp : 1 < p) (hf : Prob f R) (hg : Prob g S) :
    energy p (conv f g) ≤ energy p f := by
  have he : selfConv (conv f g) = conv (conv g g) (selfConv f) := by
    unfold selfConv
    rw [conv_assoc hf.toGood hg.toGood (hf.convolve hg).toGood, conv_comm f g,
      ← conv_assoc hg.toGood hg.toGood hf.toGood,
      ← conv_assoc hf.toGood (hg.convolve hg).toGood hf.toGood,
      conv_comm f (conv g g), conv_assoc (hg.convolve hg).toGood hf.toGood hf.toGood]
  unfold energy
  rw [he]
  exact (hg.convolve hg).average hp hf.self hf.sc

end TruthMines.Results.Autoconvolution
