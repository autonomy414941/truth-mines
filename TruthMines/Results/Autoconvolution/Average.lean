module

public import TruthMines.Results.Autoconvolution.Variation

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

variable {w : ℝ → ℝ}

private lemma pair_power {x y z b u v : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hxb : x ≤ 9*b) (hyb : y ≤ 9*b) (hzb : z ≤ 9*b)
    (ey : |y-x| ≤ 5*u) (ez : |z-x| ≤ 5*u) (e : y-x+(z-x) = 2*v) :
    y^p + z^p ≤ 2*x^p + 2*p*(x^(p-1)*v) + cost p * (b^(p-2)*u^2) := by
  have he : (y-x)^2 + (z-x)^2 ≤ 50 * u^2 := by
    have e₁ := pow_le_pow_left₀ (abs_nonneg _) ey 2
    have e₂ := pow_le_pow_left₀ (abs_nonneg _) ez 2
    rw [sq_abs] at e₁ e₂
    linarith only [e₁, e₂]
  have h₀ : 0 ≤ p := by linarith
  have h₁ : 0 ≤ p-1 := by linarith
  have hr := mul_le_mul_of_nonneg_left he
    (show 0 ≤ p * (p-1) * (9*b)^(p-2) by positivity)
  have e₁ := upper_quad hp hx hy hxb hyb
  have e₂ := upper_quad hp hx hz hxb hzb
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) hb] at e₁ e₂ hr
  unfold cost
  linarith only [e₁, e₂, hr, congrArg (fun t => p * x^(p-1) * t) e]

lemma Change.at_point (H : Change f g h w) (hp : 2 < p) (x : ℝ) :
    selfConv (fun t => g t + h t) x ^ p + selfConv (fun t => g t - h t) x ^ p ≤
    2*selfConv g x ^ p + 2*p*(selfConv g x^(p-1)*selfConv h x) +
      cost p * (selfConv f x^(p-2)*conv w f x^2) := by
  have e₁ := conv_abs_bound H.gh H.gg H.gw H.gf H.dom
    (fun t => (abs_of_nonneg (H.ng t)).le.trans (H.high t)) x
  have e₂ : |selfConv h x| ≤ conv w f x := by
    simpa only [one_mul, selfConv] using conv_abs_bound H.gh H.gh H.gw H.gf H.dom
      (a := 1) (fun t => by rw [one_mul]; exact (H.dom _).trans (H.small _)) x
  have e₃ := plus_sc H.gg H.gh x
  have e₄ := minus_sc H.gg H.gh x
  have lo (t : ℝ) := abs_le.mp ((H.dom t).trans (H.small t))
  have bn := conv_nonneg H.nf H.nf x
  apply pair_power (x := selfConv g x) (y := selfConv (fun t => g t + h t) x)
    (z := selfConv (fun t => g t - h t) x) (b := selfConv f x) hp (conv_nonneg H.ng H.ng x) (conv_nonneg H.nplus H.nplus x)
    (conv_nonneg H.nminus H.nminus x) bn
  · have u := sc_le H.gf H.gg H.ng H.high x
    change 0 ≤ selfConv f x at bn
    linarith
  · simpa only [show (3:ℝ)^2 = 9 by norm_num] using
      sc_le H.gf (H.gg.add H.gh) H.nplus (a := 3)
        (fun t => by linarith [(lo t).2, H.high t]) x
  · simpa only [show (3:ℝ)^2 = 9 by norm_num] using
      sc_le H.gf (H.gg.sub H.gh) H.nminus (a := 3)
        (fun t => by linarith [(lo t).1, H.high t]) x
  · rw [e₃, abs_le]
    constructor <;> linarith only [abs_le.mp e₁, abs_le.mp e₂]
  · rw [e₄, abs_le]
    constructor <;> linarith only [abs_le.mp e₁, abs_le.mp e₂]
  · rw [e₃, e₄]
    ring

/-- Integrated second variation with an error bound uniform in the current
density g. The first signed integral is where the saving occurs. -/
lemma Change.average (H : Change f g h w) (hp : 2 < p) :
    energy p (fun t => g t + h t) + energy p (fun t => g t - h t) ≤
    2 * energy p g + 2*p * (∫ x, selfConv g x^(p-1)*selfConv h x) +
      cost p * (∫ x, selfConv f x^(p-2)*conv w f x^2) := by
  have hp₀ : 0 < p := by linarith
  have i₁ := ((H.gg.add H.gh).self.rp (conv_nonneg H.nplus H.nplus) hp₀).int
  have i₂ := ((H.gg.sub H.gh).self.rp (conv_nonneg H.nminus H.nminus) hp₀).int
  have i₃ := (H.gg.self.rp (conv_nonneg H.ng H.ng) hp₀).int
  have i₄ := ((H.gg.self.rp (conv_nonneg H.ng H.ng)
    (by linarith : 0 < p-1)).mul H.gh.self).int
  have i₅ := ((H.gf.self.rp (conv_nonneg H.nf H.nf)
    (by linarith : 0 < p-2)).mul (H.gw.convolve H.gf).sq).int
  unfold energy
  rw [← integral_add i₁ i₂, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i₃.const_mul 2) (i₄.const_mul (2*p)), ← integral_const_mul,
    ← integral_add (addInt (i₃.const_mul 2) (i₄.const_mul (2*p))) (i₅.const_mul _)]
  exact integral_mono (addInt i₁ i₂) (addInt (addInt (i₃.const_mul 2) (i₄.const_mul (2*p)))
    (i₅.const_mul _)) (H.at_point hp)

end TruthMines.Results.Autoconvolution
