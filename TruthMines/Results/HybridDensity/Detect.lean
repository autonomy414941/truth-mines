module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Approximation
public import TruthMines.Results.HybridDensity.Aggregate
import TruthMines.Results.HybridDensity.Detector

/-! # Common direction of detection at every marked zero -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff band cutoff_le_one cutoff_vanish poly)

open HybridDensity Complex Finset MeasureTheory

variable {d k : ℕ} {F : Family d} {a D ξ T σ : ℝ} {p : Parameters d k a D ξ}
variable {S : Finset Mark}

theorem tail_identity (hf : F.Admissible) (ha : 0 < a) (hT : 2 ≤ T) (x : Twist)
    {N : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X) (hX' : X ≤ T^a)
    (Y : ℝ) (s : ℂ) :
    poly (twist x (coeff F ha (Real.log T))) N (cutoff k Y) s =
      (cutoff k Y 1 : ℂ) + poly (twist x (tail (coeff F ha (Real.log T)))) N (band k X Y) s := by
  have ht : 0 < T := by linarith
  have hL := Real.log_pos (by linarith : 1 < T)
  have he : (cutoff k Y 1 : ℂ) =
      ∑ n ∈ Icc 1 N, if n = 1 then (cutoff k Y 1 : ℂ) else 0 := by simp [hN]
  rw [he,poly,poly,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hn')
  rcases eq_or_ne n 1 with rfl | h1
  · simp [twist,tail,coeff_one hf ha hL]
  by_cases h : (n:ℝ) ≤ X
  · have hl := Real.log_le_log hn' (h.trans hX')
    rw [Real.log_rpow ht] at hl
    simp [twist,tail,h1, coeff_flat hf ha hL hn0 hl, ArithmeticFunction.one_apply_ne h1]
  · simp [twist,tail,h1,band,cutoff_vanish hk hX (not_le.mp h).le]

theorem detect_point (hf : F.Admissible) (r : Ready F p T) (h : Sample F S T σ)
    (hσ : 1-ξ/20 ≤ σ) {j : Mark} (hj : j ∈ S) :
    ‖poly (twist j.1 (tail (coeff F p.apos (Real.log T)))) (length a D T)
      (test k a D T) j.2.1 + 1‖ ≤ 3/4 := by
  have hT := h.height
  have ht : 0 < T := by linarith
  have hξ := p.xpos
  let c := coeff F p.apos (Real.log T)
  let X := T^(a/2)
  let Y := T^D
  let b := width a T
  let N := length a D T
  have hx : 0 < X := Real.rpow_pos_of_pos ht _
  have hy : 0 < Y := Real.rpow_pos_of_pos ht _
  let f (v : ℝ) := poly (twist j.1 (tail c)) N (band k (dilate X b v) (dilate Y b v)) j.2.1
  have hc : Continuous f := continuous_band_sum k N hx hy b
    (fun n => twist j.1 (tail c) n * (n:ℂ)^(-j.2.1))
  rw [test,poly_averaged k N hx hy b]
  have he : (∫ v in (0:ℝ)..1, f v) + 1 = ∫ v in (0:ℝ)..1, f v + 1 := by
    rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 1) intervalIntegrable_const]
    simp
  rw [he]
  apply norm_average_le
  intro v hv
  obtain ⟨h1,h2,h3,h4⟩ := dilate_scales p.apos p.ale hT hv
  have hz : F.L j.1 j.2.1 = 0 := zero_mark (h.index j hj)
  obtain ⟨hl,hu⟩ := h.strip j hj
  unfold abscissa at hl hu
  have ht' := h.budget j hj
  unfold ordinate at ht'
  have ha := r.approx _ h3 h4 j.1 (h.member j hj) j.2.1
    (by linarith) (by linarith) (by linarith)
  rw [product,Pi.mul_apply,hz,zero_mul,sub_zero,
    tail_identity hf p.apos hT _ (length_ge p.apos p.ale hT)
      (show 1 ≤ k by have := p.large; omega) (zero_lt_one.trans_le h1) h2] at ha
  let V := cutoff k (dilate Y b v) 1
  have hy1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (p.apos.le.trans p.ale)
  have hlV : 1/2 ≤ V := cutoff_first (hy1.trans h3) (r.long.trans h3)
  have huV : V ≤ 1 := cutoff_le_one _ (dilate_pos hy b v).le _
  have hv' : ‖1 - (V:ℂ)‖ ≤ 1/2 := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huV)]
    linarith
  change ‖(V:ℂ) + f v‖ ≤ 1/8 at ha
  rw [show f v + 1 = ((V:ℂ) + f v) + (1 - V) by ring]
  exact (norm_add_le _ _).trans (by linarith)

theorem detect (hf : F.Admissible) (r : Ready F p T) (h : Sample F S T σ)
    (hσ : 1-ξ/20 ≤ σ) :
    (S.card:ℝ)/4 ≤ ‖aggregate S (length a D T) (test k a D T) (coeff F p.apos (Real.log T))‖ := by
  let g (j : Mark) := poly (twist j.1 (tail (coeff F p.apos (Real.log T)))) (length a D T)
    (test k a D T) j.2.1
  have hi : ‖∑ j ∈ S, (g j + 1)‖ ≤ ∑ _j ∈ S, (3/4:ℝ) :=
    norm_sum_le_of_le S (fun j hj => detect_point hf r h hσ hj)
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at hi
  have hn := norm_sub_le ((∑ j ∈ S,g j) + (S.card:ℂ)) (∑ j ∈ S,g j)
  rw [add_sub_cancel_left,Complex.norm_natCast] at hn
  change (S.card:ℝ)/4 ≤ ‖∑ j ∈ S, g j‖
  linarith

end TruthMines.Results.HybridDensity.LogFree
