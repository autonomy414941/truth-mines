module

public import TruthMines.Results.TwistClusters.Envelope
public import TruthMines.Results.TwistClusters.Damping

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Vertical interpolation after translation of the height center -/

variable {ι : Type*} {g : ι → ℂ → ℂ} {S : Finset ι}
  {B C L l h t a : ℝ} {r : ℕ}

def Edge (g : ι → ℂ → ℂ) (S : Finset ι) (t L a C : ℝ) (r : ℕ) (u : ℝ) :=
  ∀ z : ℂ, z.re = u →
    Real.exp (a*L*(z.re-1/2)) * size S g z ≤ C * (1+|z.im-t|)^r

theorem interpolate (hd : ∀ i ∈ S, Differentiable ℂ (g i))
    (hB : 0 ≤ B) (hC : 0 ≤ C) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hl : 1/8 ≤ l) (hlh : l < h)
    (hcrude : ∀ z : ℂ, 1/8 ≤ z.re → size S g z ≤ B * (1+|z.im-t|)^r)
    (h₁ : Edge g S t L a C r l) (h₂ : Edge g S t L a C r h)
    (z : ℂ) (hz : l ≤ z.re) (hz' : z.re ≤ h) (h₂' : z.re ≤ 2) (ht : |z.im-t| ≤ 1) :
    size S g z ≤ C * 2^r * 4^r * Real.exp (-a*(z.re-1/2)*L) := by
  let f (w : ℂ) := vec S fun i => g i (w + t*I) - 1
  have hf : Differentiable ℂ f := by
    refine vec_diff (f := fun i w => g i (w+t*I) - 1) ?_
    exact fun i hi => ((hd i hi).comp (differentiable_id.add_const _)).sub_const 1
  let w := z - t * I
  have hw : w.re = z.re := by simp [w]
  have hu : w.im = z.im-t := by simp [w]
  have hb (v : ℂ) (hv : l ≤ v.re) (_ : v.re ≤ h) :
      ‖f v‖ ≤ B * (1+|v.im|)^r := by
    simpa [size,f] using hcrude (v+t*I) (by simpa using hl.trans hv)
  have he (v : ℂ) (hv : v.re = l ∨ v.re = h) :
      Real.exp (a*L*(v.re-1/2)) * ‖f v‖ ≤ C * (1+|v.im|)^r := by
    rcases hv with hv|hv
    · simpa [size,f] using h₁ (v+t*I) (by simpa using hv)
    · simpa [size,f] using h₂ (v+t*I) (by simpa using hv)
  have hh := weighted_strip hf (by linarith : 0 ≤ l) hlh (by positivity)
    hB hC hb he (z := w) (by rw [hw];exact hz) (by rw [hw];exact hz')
  have hn : ‖1+w‖ ≤ 4 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [add_re,one_re,add_im,one_im,zero_add,hw,hu,abs_of_pos (by linarith : 0 < 1+z.re)]
    linarith
  rw [hw,show ‖f w‖ = size S g z by simp [f,w,size]] at hh
  rw [show -a*(z.re-1/2)*L = -(a*L*(z.re-1/2)) by ring,
    Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity))

end TruthMines.Results.TwistClusters
