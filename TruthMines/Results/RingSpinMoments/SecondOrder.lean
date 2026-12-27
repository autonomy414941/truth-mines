module

public import TruthMines.Results.RingSpinMoments.PolarFactors
import Mathlib.Tactic.Ring

/-! Terms through degree two in the half-sum T, with smooth
coefficients in the signed coordinate. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


def Taylor2 (p : Pol) (u v w : R) : Prop :=
  p.coeff 0 = u ∧ p.coeff 1 = v ∧ p.coeff 2 = w

variable {p q : Pol} {a b c d e f : R}

lemma Taylor2.mul (hp : Taylor2 p a b c) (hq : Taylor2 q d e f) :
    Taylor2 (p*q) (a*d) (a*e+b*d) (a*f+b*e+c*d) := by
  have h1 : Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  have h2 : Finset.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  simp [Taylor2,coeff_mul,h1,h2,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2]
  ring

lemma Taylor2.add (hp : Taylor2 p a b c) (hq : Taylor2 q d e f) :
    Taylor2 (p+q) (a+d) (b+e) (c+f) := by
  simp [Taylor2,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2]

lemma Taylor2.sub (hp : Taylor2 p a b c) (hq : Taylor2 q d e f) :
    Taylor2 (p-q) (a-d) (b-e) (c-f) := by
  simp [Taylor2,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2]

lemma Taylor2.reduce (hp : Taylor2 p 0 0 c) :
    ∃ s : Pol, p = X^2*s ∧ atT 0 s = c := by
  have hd : X^2 ∣ p := X_pow_dvd_iff.mpr fun i hi => by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl
    · exact hp.1
    exact hp.2.1
  obtain ⟨s,rfl⟩ := hd
  refine ⟨s,rfl,?_⟩
  have hh := hp.2.2
  rw [show 2 = 0 + 2 from rfl, coeff_X_pow_mul, coeff_zero_eq_eval_zero] at hh
  change aeval (0:R) s = c
  rw [aeval_def,Algebra.algebraMap_self]
  exact hh

lemma constant2 (a : R) : Taylor2 (C a) a 0 0 := by simp [Taylor2,coeff_C]

end Chart

end TruthMines.Results.RingSpinMoments
