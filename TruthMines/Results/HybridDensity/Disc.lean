module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.PolynomialBound
public import TruthMines.Results.HybridDensity.Sample
import TruthMines.Results.HybridDensity.Detector

/-! # Moving discs inside the uniform approximation region -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff poly)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im)

open HybridDensity Complex Finset

variable {d k : ℕ} {a D ξ T K B A σ v : ℝ} {F : Family d}
variable {p : Parameters d k a D ξ} {S : Finset Mark} {x : Twist}

def center (B T v : ℝ) := line (1 + B / Real.log T) (v / Real.log T)

def radius (B T σ : ℝ) := 1 - σ + B / Real.log T

def peak (a D K B T σ : ℝ) :=
  (K+1) * Real.exp ((D+a+1) * Real.log T * (4 * radius B T σ))

theorem inside_inner (h : Sample F S T σ) (hB : 1 ≤ B)
    {j : Mark} (hj : j ∈ S) (hv : |Real.log T * ordinate j - v| ≤ 1) :
    ‖j.2.1 - center B T v‖ ≤ 2 * radius B T σ := by
  obtain ⟨hl,hu⟩ := h.strip j hj
  unfold abscissa at hl hu
  have hL := Real.log_pos (show 1 < T by linarith [h.height])
  have hb : 0 < B := by linarith
  have hb' : 0 < B/Real.log T := by positivity
  have hi : |ordinate j - v / Real.log T| ≤ 1/Real.log T := by
    rw [show ordinate j - v / Real.log T = (Real.log T * ordinate j - v) / Real.log T
      by field_simp,abs_div,abs_of_pos hL]
    exact div_le_div_of_nonneg_right hv hL.le
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re,sub_im,center,line_re,line_im,abs_of_nonpos (by linarith : j.2.1.re -
    (1 + B / Real.log T) ≤ 0)]
  unfold ordinate at hi
  unfold radius
  linarith [div_le_div_of_nonneg_right hB hL.le]

theorem disc_coordinates (h : Sample F S T σ) (p : Parameters d k a D ξ)
    (hB : 1 ≤ B) (hb : B / Real.log T ≤ ξ/20) (hσ : 1-ξ/20 ≤ σ)
    {j : Mark} (hj : j ∈ S) (hx : j.1 = x)
    (hin : ‖j.2.1 - center B T v‖ ≤ 2 * radius B T σ)
    {z : ℂ} (hz : ‖z - center B T v‖ ≤ 4 * radius B T σ) :
    1-ξ/2 ≤ z.re ∧ z.re ≤ 1+ξ/2 ∧ (x.q:ℝ) * (1 + |z.im|) ≤ 4*T ∧
      1 - 4 * radius B T σ ≤ z.re := by
  have hT := h.height
  have hL := Real.log_pos (show 1 < T by linarith)
  have h0 : 0 < B / Real.log T := div_pos (by linarith) hL
  have hr : radius B T σ ≤ ξ/10 := by unfold radius; linarith
  have hξ := p.xsmall
  have h1 := (abs_re_le_norm (z - center B T v)).trans hz
  rw [sub_re,center,line_re,abs_le] at h1
  refine ⟨by linarith,by linarith,?_,by linarith⟩
  have hi : |z.im-j.2.1.im| ≤ 1 := by
    rw [← sub_im]
    refine (abs_im_le_norm _).trans ?_
    refine (norm_sub_le_norm_sub_add_norm_sub z (center B T v) j.2.1).trans ?_
    rw [norm_sub_rev _ j.2.1]
    linarith
  have he : 1 + |z.im| ≤ 2 * (1 + |ordinate j|) := by
    unfold ordinate
    linarith [abs_sub_abs_le_abs_sub z.im j.2.1.im, abs_nonneg j.2.1.im]
  rw [← hx]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (j.1.q:ℝ))).trans ?_
  rw [mul_left_comm]
  linarith [h.budget j hj]

theorem disc_product (hf : F.Admissible) (r : Ready F p T) (h : Sample F S T σ)
    (hc : controls F p.apos D K) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hb : B / Real.log T ≤ ξ/20) (hσ : 1-ξ/20 ≤ σ)
    (he : K * Real.exp (-(a*B)) ≤ 1/8)
    {j : Mark} (hj : j ∈ S) (hx : j.1 = x)
    (hin : ‖j.2.1 - center B T v‖ ≤ 2 * radius B T σ) :
    1 ≤ peak a D K B T σ ∧
    1/4 ≤ ‖product F p.apos T x (center B T v)‖ ∧
    ∀ z : ℂ, ‖z - center B T v‖ ≤ 4 * radius B T σ →
      ‖product F p.apos T x z‖ ≤ peak a D K B T σ := by
  have hr : 0 ≤ radius B T σ := by linarith [norm_nonneg (j.2.1 - center B T v)]
  have hT := h.height
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith [r.log_ge]
  have ha := p.apos
  have hd := ha.trans_le p.ale
  let U := Real.exp ((D+a+1) * Real.log T * (4 * radius B T σ))
  have hU : 1 ≤ U := Real.one_le_exp (by positivity)
  have hY : T^D ≤ T^(D+a) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hx' : x ∈ F.twists := hx ▸ h.member _ hj
  let P := poly (twist x (coeff F p.apos (Real.log T))) (length a D T) (cutoff k (T^D))
  let c := center B T v
  let G := product F p.apos T x
  have happrox (z : ℂ) (hz : ‖z-c‖ ≤ 4 * radius B T σ) : ‖P z - G z‖ ≤ 1/8 := by
    obtain ⟨hl,hu,ht,_⟩ := disc_coordinates h p hB hb hσ hj hx hin hz
    exact r.approx _ le_rfl hY x hx' z hl hu ht
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) hU,?_,?_⟩
  · have hi := happrox c (by simp [hr])
    let V := cutoff k (T^D) 1
    have hV : 1/2 ≤ V := cutoff_first (Real.one_le_rpow (by linarith) hd.le) r.long
    have hu : ‖P c - (V:ℂ)‖ ≤ 1/8 :=
      (poly_center hf hc r x hB (show c.re = _ from line_re _ _)).trans he
    have hv : ‖(V:ℂ)‖ ≤ ‖P c - V‖ + (‖P c - G c‖ + ‖G c‖) := by
      have h1 := norm_sub_le (P c) (P c - (V:ℂ))
      have h2 := norm_add_le (P c - G c) (G c)
      rw [sub_sub_cancel] at h1
      rw [sub_add_cancel] at h2
      linarith
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ V)] at hv
    change 1/4 ≤ ‖G c‖
    linarith
  · intro z hz
    have hi := happrox z hz
    have hl' := (disc_coordinates h p hB hb hσ hj hx hin hz).2.2.2
    have hu : ‖P z‖ ≤ K * U := poly_max hc r x (by positivity) hl'
    have hn := norm_sub_le (P z) (P z-G z)
    rw [sub_sub_cancel] at hn
    change ‖G z‖ ≤ (K+1)*U
    linarith

end TruthMines.Results.HybridDensity.LogFree
