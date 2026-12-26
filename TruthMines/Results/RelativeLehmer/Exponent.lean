module

public import TruthMines.Results.RelativeLehmer.Estimate
public import TruthMines.Results.RelativeLehmer.Parameters

/-!
# A near-linear relative Lehmer exponent over the totally p-adic field

For fixed p and any ε > 0 we obtain h(x) ≥ c(p,ε) n^(-1-ε)
at relative degree n. The explicit estimate has a loss of order
exp(sqrt(3 log p log n)) in n h(x).

This advances the problem in §5.5 of Dimitrov, *A proof of the
Schinzel-Zassenhaus conjecture on polynomials*.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real Finset

/-- An explicit estimate valid at every prime and every relative degree.
There is no integrality or ramification assumption on x. -/
theorem relative_lehmer_bound_proof (p : Nat.Primes) {x : A} (hx : Nontorsion x) :
    1 / (6 * (p.val:ℝ)^4 * relativeDegree p x *
      exp (√(3 * log p.val * log (relativeDegree p x)))) ≤ height x := by
  have hn := relativeDegree_pos p x
  have hp := p.property.pos
  have hn1 : (1:ℝ) ≤ relativeDegree p x := by exact_mod_cast hn
  have hp2 : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  obtain ⟨m,hm,hl,hu⟩ := choose_layers hp2 hn1
  have H := hl.trans (layer_estimate p hx hm)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (Nat.cast_nonneg (relativeDegree p x)) (height_nonneg x))
  rw [div_le_iff₀ (by positivity)]
  linarith [H.trans hh]

lemma root_bound {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < ε) :
    √(3*a*b) ≤ 3*a/(4*ε) + ε*b := by
  rw [sqrt_le_left (by positivity)]
  have h : 3*a*b = 4*(3*a/(4*ε))*(ε*b) := by field_simp
  nlinarith [sq_nonneg (3*a/(4*ε)-ε*b)]

/-- The exponent in the fixed-prime relative Lehmer bound may be
taken arbitrarily close to −1, with a uniform positive constant for
each choice of p and ε. -/
theorem relative_lehmer_exponent_proof (p : Nat.Primes) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : A, Nontorsion x →
      c / (relativeDegree p x : ℝ)^(1+ε) ≤ height x := by
  have hp := p.property.pos
  refine ⟨1 / (6 * (p.val:ℝ)^4 * exp (3*log p.val/(4*ε))),by positivity,?_⟩
  intro x hx
  have hn := relativeDegree_pos p x
  have hn1 : (1:ℝ) ≤ relativeDegree p x := by exact_mod_cast hn
  have hp1 : (1:ℝ) ≤ p.val := by exact_mod_cast hp
  have ht := exp_le_exp.mpr (root_bound (log_nonneg hp1) (log_nonneg hn1) he)
  rw [exp_add,mul_comm ε (log _)] at ht
  apply le_trans _ (relative_lehmer_bound_proof p hx)
  rw [div_div,Real.rpow_add (by positivity : 0 < (relativeDegree p x:ℝ)),
    Real.rpow_one,Real.rpow_def_of_pos (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6*(p.val:ℝ)^4*relativeDegree p x)).trans_eq
    (by ring)

end TruthMines.Results.RelativeLehmer
