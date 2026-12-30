-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ZeroFrequencyRegularFactors4
public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceDeterminantSlice4
public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalWeylTrace4
public import TruthMines.Results.GL4BeyondEndoscopy.HeckeShell4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticRationalShell4
public import TruthMines.Core.Combinatorics.GaussianBinomial

/-! # Exact central spectral coefficients of the two Mellin contours -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic

namespace TruthMines.Results.GL4BeyondEndoscopy

open TruthMines.Core.Combinatorics.GaussianBinomial

private theorem qBinom_closed123_4 (x : ℂ) (h₁ : 1-x≠0) (h₂ : 1-x^2≠0) (h₃ : 1-x^3≠0)
    (k : ℕ) :
    qBinom k 1 x=(1-x^(k+1))/(1-x) ∧
    qBinom k 2 x=((1-x^(k+1))/(1-x))*((1-x^(k+2))/(1-x^2)) ∧
    qBinom k 3 x=((1-x^(k+1))/(1-x))*((1-x^(k+2))/(1-x^2))*((1-x^(k+3))/(1-x^3)) := by
  induction k with
  | zero => simp [qBinom_zero_left,div_self h₁,div_self h₂,div_self h₃]
  | succ k ih =>
    have g₁ : qBinom (k+1) 1 x=(1-x^((k+1)+1))/(1-x) := by
      rw [show (1:ℕ)=0+1 by decide,qBinom_succ_succ,qBinom_zero_right,ih.1]
      simp only [pow_succ, pow_zero, one_mul]
      field_simp [h₁]
      ring
    have g₂ : qBinom (k+1) 2 x=((1-x^((k+1)+1))/(1-x))*((1-x^((k+1)+2))/(1-x^2)) := by
      rw [show (2:ℕ)=1+1 by decide,qBinom_succ_succ,g₁,ih.2.1]
      simp only [pow_succ, pow_zero, one_mul, Nat.reduceAdd]
      have h₂' : 1-x*x≠0 := by simpa [pow_two] using h₂
      field_simp [h₁,h₂']
      ring
    refine ⟨g₁,g₂,?_⟩
    rw [show (3:ℕ)=2+1 by decide,qBinom_succ_succ,g₂,ih.2.2]
    simp only [pow_succ,pow_zero,one_mul,Nat.reduceAdd]
    have h₂' : 1-x*x≠0 := by simpa [pow_two] using h₂
    have h₃' : 1-x*x*x≠0 := by simpa [pow_succ,pow_two] using h₃
    field_simp [h₁,h₂',h₃']
    ring

/-- The q-binomial in the exact arithmetic average is precisely the
Gaussian local trace normalization. -/
theorem qBinom_closed3_4 (x : ℂ) (h₁ : 1-x≠0) (h₂ : 1-x^2≠0) (h₃ : 1-x^3≠0)
    (k : ℕ) :
    qBinom k 3 x=∏ j∈Finset.Icc 1 3,(1-x^(k+j))/(1-x^j) := by
  rw [show Finset.Icc (1:ℕ) 3={1,2,3} from by decide,
    Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton,
    (qBinom_closed123_4 x h₁ h₂ h₃ k).2.2]
  simp only [pow_one]
  ring

theorem zeroFreqZetaSeries4_one (p k : ℕ) :
    zeroFreqZetaSeries4 p k 1=qBinom k 3 (p:ℂ)⁻¹ := by
  have h₂ := riemannZeta_ne_zero_of_one_lt_re (s:=(2:ℂ)) (by norm_num)
  have h₃ := riemannZeta_ne_zero_of_one_lt_re (s:=(3:ℂ)) (by norm_num)
  have h₄ := riemannZeta_ne_zero_of_one_lt_re (s:=(4:ℂ)) (by norm_num)
  unfold zeroFreqZetaSeries4
  norm_num [Complex.cpow_neg_one]
  simp [h₂,h₃,h₄]

theorem zeroPrimaryCentralTrace4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (hf : IsAdmissibleArchTest4 f) :
    zeroFreqZetaSeries4 p k 1*(p:ℂ)^(((3:ℝ)/2*(k:ℝ):ℝ):ℂ)*
      archDiscMomentTotal4 f 0=globalTrivialTrace4 p hp k f := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  let x : ℂ := (p:ℂ)⁻¹
  have hx : ‖x‖<1 := by
    dsimp [x]
    rw [norm_inv,Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hp1
  have hxn (j : ℕ) (hj : 0<j) : 1-x^j≠0 := by
    intro h
    have hh : x^j=1 := by linear_combination -h
    have hnorm := congrArg norm hh
    rw [norm_pow,norm_one] at hnorm
    exact (pow_lt_one₀ (norm_nonneg x) hx hj.ne').ne hnorm
  rw [zeroFreqZetaSeries4_one]
  change qBinom k 3 x*_*_=_
  rw [qBinom_closed3_4 x (by simpa using hxn 1 (by decide)) (hxn 2 (by decide)) (hxn 3 (by decide)),
    ←archTrivialTrace4_eq_discMoment_zero f hf,globalTrivialTrace4,
    (multipliable_and_tprod_localTrivialTrace4 p hp k).2,localTrivialTrace4_detShell,
    ratPlaceOfPrime_absNorm4]
  have hpow (j : ℕ) : (p:ℂ)^(-(j:ℤ))=x^j := by
    rw [zpow_neg,zpow_natCast,inv_pow]
  simp_rw [hpow]
  have hscale : (p:ℂ)^(((3:ℝ)/2*(k:ℝ):ℝ):ℂ)=
      ((residueCardSqrt (ratPlaceOfPrime p hp):ℂ)^(3*k)) := by
    change (p:ℂ)^(((3:ℝ)/2*(k:ℝ):ℝ):ℂ)=((Real.sqrt ((ratPlaceOfPrime p hp).asIdeal.absNorm:ℝ):ℂ)^(3*k))
    rw [ratPlaceOfPrime_absNorm4,←Complex.ofReal_pow,←Complex.ofReal_natCast,←Complex.ofReal_cpow hpR.le,
      Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hpR.le]
    congr 2
    push_cast
    ring
  rw [hscale]
  ring

/-- The exact value of the split residue coefficient is −1/4 times
the genuine product principal-series trace. -/
theorem zeroDualCentralTrace4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (hf : IsAdmissibleArchTest4 f) :
    -(6:ℂ)*(Nat.choose (k+3) 3:ℂ)*
      (∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),
        archDiscMomentBySig4 f ε 0 (-1/2))= -((1:ℂ)/4)*globalPrincipalSeriesTrace4 p hp k f := by
  unfold globalPrincipalSeriesTrace4
  rw [(multipliable_and_tprod_localPrincipalSeriesTrace4 p hp k).2,archPrincipalSeriesTrace4_eq_splitOrbital f hf]
  have hS (ε : ℝ) (he : ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ)) :
      archDiscMomentBySig4 f ε 0 (-1/2)=
        ∫ b : Fin 3→ℝ,if IsSplitQuarticPoint b ε then realOrbitalAtCoeff4 f b ε else 0 := by
    unfold archDiscMomentBySig4
    apply MeasureTheory.integral_congr_ae
    filter_upwards with b
    by_cases hs : IsSplitQuarticPoint b ε
    · have hd := hs.1
      have hr : quarticRealSignatureR2 b ε=0 := by simp [quarticRealSignatureR2,hs]
      rw [ite_eq_left hs,ite_eq_left ⟨hr,hd⟩,archNormalizedOrbital4,ite_eq_left hd]
      have hD : 0 < |quarticDiscPoly b ε| := abs_pos.mpr hd
      have hexp : ((-1/2:ℝ):ℂ)=(-1/2:ℂ) := by push_cast; ring
      rw [←hexp,←Complex.ofReal_cpow hD.le,show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hD.le,←Real.sqrt_eq_rpow,Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hD)]
    · have hh : ¬(quarticRealSignatureR2 b ε=0 ∧ quarticDiscPoly b ε≠0) := by
        intro h
        have hz := h.1
        unfold quarticRealSignatureR2 at hz
        rw [ite_eq_right hs] at hz
        split_ifs at hz
      rw [ite_eq_right hs,ite_eq_right hh]
  rw [Finset.sum_congr rfl hS]
  ring

end TruthMines.Results.GL4BeyondEndoscopy
