module

public import TruthMines.Results.TwistDivisors.Degree.Gamma

/-! # Two-sided growth of the archimedean quotient -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Half the usual degree. -/
def mass (P : List Parameter) : ℝ := (P.map Parameter.w).sum

lemma mass_nonneg (P : List Parameter) : 0 ≤ mass P := by
  induction P with
  | nil => simp [mass]
  | cons p P ih => exact add_nonneg p.pos.le ih

lemma mass_zero {P : List Parameter} (h : mass P = 0) : P = [] := by
  cases P with
  | nil => rfl
  | cons p P => exact ((add_pos_of_pos_of_nonneg p.pos (mass_nonneg P)).ne' h).elim

lemma mass_append (P T : List Parameter) : mass (P++T) = mass P + mass T := by
  simp [mass]

def factor (p : Parameter) (z : ℂ) := (Gamma (p.w*z+p.μ))⁻¹

lemma argument (p : Parameter) (x t : ℝ) :
    p.w * pt x t + p.μ = pt (p.w*x+p.μ.re) (p.w*t+p.μ.im) := by
  apply Complex.ext <;> simp

lemma factor_ne (p : Parameter) (x : ℝ) :
    ∀ᶠ t : ℝ in high, factor p (pt x t) ≠ 0 := by
  filter_upwards [high_scale p.pos p.μ.im] with t ht
  rw [factor,argument]
  exact inv_ne_zero (gamma_ne ht _)

lemma factor_rate (p : Parameter) (x y : ℝ) :
    Rate (fun t => logNorm (factor p (pt x t)) - logNorm (factor p (pt y t)))
      ((y-x)*p.w) := by
  refine (γ_rate (p.w*x+p.μ.re) (p.w*y+p.μ.re) p.pos p.μ.im).congr
    (.of_forall fun t => ?_) (by ring)
  simp only [γ,logNorm,factor,argument,norm_inv,Real.log_inv]
  ring

lemma base_value {Q : ℝ} (hq : 0 < Q) (x t : ℝ) :
    logNorm (inverse Q [] (pt x t)) = Real.log Q * -x := by
  rw [inverse,logNorm]
  simp only [List.map_nil,List.prod_nil,mul_one,norm_cpow_eq_rpow_re_of_pos hq,
    neg_re,pt_re,Real.rpow_def_of_pos hq, Real.log_exp]

lemma high_ne {Q : ℝ} (hq : 0 < Q) (P : List Parameter) (x : ℝ) :
    ∀ᶠ t in high, inverse Q P (pt x t) ≠ 0 := by
  induction P with
  | nil =>
    refine .of_forall fun t => ?_
    simp only [inverse,List.map_nil,List.prod_nil,mul_one]
    exact cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hq.ne'))
  | cons p P ih =>
    filter_upwards [ih,factor_ne p x] with t ht hu
    rw [inverse_cons]
    exact mul_ne_zero hu ht

lemma inverse_rate {Q : ℝ} (hq : 0 < Q) (P : List Parameter) (x y : ℝ) :
    Rate (fun t => logNorm (inverse Q P (pt x t)) - logNorm (inverse Q P (pt y t)))
      ((y-x)*mass P) := by
  induction P with
  | nil =>
    simp only [base_value hq,mass,List.map_nil,List.sum_nil,mul_zero]
    exact Rate.const _
  | cons p P ih =>
    refine ((factor_rate p x y).add ih).congr ?_ (by simp [mass,mul_add])
    filter_upwards [factor_ne p x,factor_ne p y,high_ne hq P x,high_ne hq P y]
      with t h₁ h₂ h₃ h₄
    unfold factor at h₁ h₂ ⊢
    rw [inverse_cons,inverse_cons,logNorm_mul h₁ h₃,logNorm_mul h₂ h₄]
    ring

end TruthMines.Results.TwistDivisors.Selberg
