module

public import TruthMines.Results.PositiveTwists.GammaLog
public import TruthMines.Results.PositiveTwists.System

/-! # Actual shifted archimedean factors for one standard row and both squares -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Infinity

open scoped Classical

variable {ℓ : Nat.Primes} {b : ℕ} {s z : ℂ} {U : ℝ}

theorem plus_re (s : ℂ) (T : ℝ) : (s + T * I).re = s.re := by simp

theorem minus_re (s : ℂ) (T : ℝ) : (s - T * I).re = s.re := by simp

theorem plus_im (s : ℂ) (T : ℝ) : (s + T * I).im = s.im + T := by simp

theorem minus_im (s : ℂ) (T : ℝ) : (s - T * I).im = s.im - T := by simp

theorem plus_conj (s : ℂ) (T : ℝ) : conj (s + T * I) = conj s - T * I := by
  rw [map_add, map_mul, conj_ofReal, conj_I, mul_neg, sub_eq_add_neg]

theorem minus_conj (s : ℂ) (T : ℝ) : conj (s - T * I) = conj s + T * I := by
  rw [map_sub, map_mul, conj_ofReal, conj_I, mul_neg, sub_neg_eq_add]

def fullLog (b : ℕ) (U : ℝ) (i : Idx ℓ) (s : ℂ) :=
  i.1.degree b * conductor i.2.q s +
    i.1.same b * (factor i.2.η (s + i.1.shift U * I) + factor i.2.η (s - i.1.shift U * I)) +
    i.1.mixed b * factor i.2.η s

def fullDeriv (b : ℕ) (U : ℝ) (i : Idx ℓ) (s : ℂ) :=
  i.1.degree b * ((Real.log i.2.q:ℂ)/2) +
    i.1.same b * (psi i.2.η (s + i.1.shift U * I) + psi i.2.η (s - i.1.shift U * I)) +
    i.1.mixed b * psi i.2.η s

variable (b : ℕ) (U : ℝ) (i : Idx ℓ)

theorem full_exp (hs : 0 < s.re) : exp (fullLog b U i s) = i.1.arch b U i.2 s := by
  simp only [fullLog, exp_add, exp_nat_mul, conductor_exp, factor_exp i.2.η hs,
    factor_exp i.2.η ((plus_re s (i.1.shift U)).symm ▸ hs : 0 < (s+i.1.shift U*I).re),
    factor_exp i.2.η ((minus_re s (i.1.shift U)).symm ▸ hs : 0 < (s-i.1.shift U*I).re), Test.arch]

theorem full_deriv (hs : 0 < s.re) : HasDerivAt (fullLog b U i) (fullDeriv b U i s) s := by
  let T := i.1.shift U
  have hp := factor_deriv i.2.η (s := s+T*I) (by rwa [plus_re])
  have hm := factor_deriv i.2.η (s := s-T*I) (by rwa [minus_re])
  have hd := hp.comp_of_eq s ((hasDerivAt_id s).add_const (T*I)) rfl
  have he := hm.comp_of_eq s ((hasDerivAt_id s).sub_const (T*I)) rfl
  rw [mul_one] at hd he
  exact (((conductor_deriv _ _).const_mul (i.1.degree b : ℂ)).add
    ((hd.add he).const_mul (i.1.same b : ℂ))).add
    ((factor_deriv _ hs).const_mul (i.1.mixed b : ℂ))

theorem full_conj (hs : 0 < s.re) :
    fullLog b U (turn i) (conj s) = conj (fullLog b U i s) := by
  let T := i.1.shift U
  have hp := factor_conj i.2.η (s := s+T*I) (by rwa [plus_re])
  have hm := factor_conj i.2.η (s := s-T*I) (by rwa [minus_re])
  rw [plus_conj] at hp
  rw [minus_conj] at hm
  unfold T at hp hm
  simp only [fullLog, map_add, map_mul, map_natCast, ← hp, ← hm, ← factor_conj i.2.η hs,
    ← conductor_conj]
  rw [add_comm (factor i.2.η⁻¹ _)]
  rfl

end Infinity

end TruthMines.Results.PositiveTwists
