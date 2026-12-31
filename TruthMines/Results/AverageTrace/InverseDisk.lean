module

public import TruthMines.Results.AverageTrace.Disk

/-!
# Decay after inverting a deletion step
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}

def inverseStep (p : Parameter) (z : ℂ) := (z-p.d)/(rate p:ℂ)

private lemma norm_formula (p : Parameter) (z : ℂ) :
    ‖z-(p.d:ℂ)‖^2 = rate p*‖z‖^2 + p.d*‖1-z‖^2 - p.d*rate p := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,rate]
  ring

lemma Disk.inverse (hz : Disk a δ r z) (ha : 0 < a) (ha' : a ≤ 1) (hr : r*δ ≤ rate p/2) :
    ‖inverseStep p z‖ ≤ exp (-a/8) := by
  have hp := rate_pos p
  have hq := rate_lt p
  have hd := p.pos
  have hnorm := hz.unit ha.le
  have h0 := sub_nonneg.mpr hnorm
  have hv : ‖1-z‖^2 ≤ rate p/2*(1-‖z‖) :=
    hz.angle.trans (mul_le_mul_of_nonneg_right hr h0)
  have he : ‖z-(p.d:ℂ)‖^2 ≤ rate p^2 - rate p/2*(1-‖z‖) := by
    have hu := mul_le_mul_of_nonneg_left hnorm (norm_nonneg z)
    have h1 : p.d ≤ 1 := p.lt.le
    have h2 : rate p + p.d = 1 := by unfold rate; ring
    rw [norm_formula]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,hv,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖1-z‖),congrArg (fun x => rate p*x) h2]
  have hv' : a/2 ≤ 1-‖z‖ := by linarith [hz.decay,(radial_gap ha.le ha').1]
  rw [inverseStep,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (exp _),← exp_add]
  have hh := add_one_le_exp (-a/8 + -a/8)
  linarith only [he,mul_le_mul_of_nonneg_left hv' hp.le,
    mul_le_mul_of_nonneg_right hh (sq_nonneg (rate p)),
    mul_le_mul_of_nonneg_right hq.le (mul_nonneg ha.le hp.le)]

lemma Disk.of_phase (ha : 0 < a) (hu : a ≤ 1) (hz : ‖z‖ = 1) (h : ‖1-z‖ ≤ c)
    (hd : 2*(a+c)^2 ≤ δ*a) :
    Disk a δ 1 ((exp (-a):ℂ)*z) := by
  have he := norm_damped z hz a
  refine ⟨he.le,?_⟩
  have hh := radial_gap ha.le hu
  have hv : ‖1-(exp (-a):ℂ)*z‖ ≤ a+c := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) z ((exp (-a):ℂ)*z)
    rw [show z-(exp (-a):ℂ)*z = ((↑(1-exp (-a):ℝ)):ℂ)*z by push_cast; ring,
      norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at ht
    linarith
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left (by nlinarith [sq_nonneg (a+c)]) ha
  rw [he,Nat.cast_one,one_mul]
  linarith only [hd,pow_le_pow_left₀ (norm_nonneg _) hv 2,
    mul_le_mul_of_nonneg_left hh.1 hδ]

end

end TruthMines.Results.AverageTrace
