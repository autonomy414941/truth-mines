module

public import TruthMines.Results.PositiveTwists.PsiBound

/-! # Counting the large shifted factors and charging for the native denominator -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Infinity

open scoped Classical

variable {ℓ : Nat.Primes} {b : ℕ} {s z : ℂ} {U : ℝ}

def capacity (b : ℕ) := 2*(b*(b+1)) + b*b

theorem capacity_ge (v : Test) (b : ℕ) : v.degree b ≤ capacity b := by
  have h₁ : b ≤ b*(b+1) := Nat.le_mul_of_pos_right b (by omega)
  have h₂ := Nat.mul_le_mul_left b (show b-1 ≤ b+1 by omega)
  cases v <;> simp only [Test.degree, Test.mixed, Test.same, capacity] <;> omega

theorem many (hb : 7 ≤ b) (v : Test) : b ≤ v.same b := by
  have h₁ := Nat.mul_le_mul_left b (show 2 ≤ b+1 by omega)
  have h₂ := Nat.mul_le_mul_left b (show 2 ≤ b-1 by omega)
  cases v <;> simp only [Test.same] <;> omega

theorem shift_le (hu : 0 < U) (v : Test) : U ≤ v.shift U := by
  cases v <;> simp only [Test.shift] <;> linarith

theorem conductor_pos (n : ℕ) [NeZero n] : 0 ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast NeZero.pos n)

variable {P : ℝ} (h : PsiBound P)
include h

theorem PsiBound.pair {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hu : 0 < U) {T : ℝ} (hT : U ≤ T) (ha : 1/4 ≤ s.re) (hb : s.re ≤ 3/4) :
    (Real.log U + ordinate s.im)/4 - 2*P ≤
    (psi χ (s+T*I) + psi χ (s-T*I)).re := by
  have hp := (abs_le.mp (h.approx χ (s+T*I) (by rwa [plus_re]) (by rwa [plus_re]))).1
  have hm := (abs_le.mp (h.approx χ (s-T*I) (by rwa [minus_re]) (by rwa [minus_re]))).1
  rw [plus_im] at hp
  rw [minus_im] at hm
  rw [add_re]
  linarith [pair_log s.im hu hT]

theorem PsiBound.source (Q : Quadratic ℓ) (i : Idx ℓ)
    (ha : 1/4 ≤ s.re) (hb : s.re ≤ 3/4) :
    (sourceDeriv Q i s).re ≤
      Real.log i.2.q / 2 + ordinate s.im / 2 + Real.log ℓ.val / 2 + P := by
  have hℓ := conductor_pos ℓ.val
  have hq := conductor_pos i.2.q
  have hp := h.pos
  have ht := ordinate_pos s.im
  have hu := (abs_le.mp (h.approx i.2.η s ha hb)).2
  have hv := (abs_le.mp (h.approx (joint Q.χ i.2.η) s ha hb)).2
  have he : Real.log (↑(ℓ.val * i.2.q) : ℝ) = Real.log ℓ.val + Real.log i.2.q := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _)]
  unfold sourceDeriv
  cases i.1 <;> simp only [slopeAt, add_re, div_ofNat_re, ofReal_re, zero_re] <;> linarith

end Infinity

end TruthMines.Results.PositiveTwists
