module

public import TruthMines.Results.CyclotomicLehmer.Dichotomy
public import TruthMines.Results.CyclotomicLehmer.Parameters

/-!
# A near-linear Lehmer exponent over the cyclotomic compositum

The relative degree is taken over the full field obtained by adjoining
all roots of unity to the maximal totally p-adic field. This advances
the second relative bound in Dimitrov, §5.5, Theorem 9.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Real
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

private lemma combined (p : Nat.Primes) (hx : Nontorsion x) :
    let n : ℝ := degreeOver (compositum p) x
    ∃ m R : ℝ, 0 ≤ m ∧ 0 ≤ R ∧ m ≤ R*p.val ∧
      m ≤ √(3*log n/log p.val) + 11 ∧
      R ≤ (p.val:ℝ)^10 * exp (√(3*log p.val*log n)) ∧
      1 ≤ 6 * (R*(p.val:ℝ)^2) * m * (n * height x) := by
  let n := degreeOver (compositum p) x
  have hn : (1:ℝ) ≤ n := by exact_mod_cast degreeOver_pos (compositum p) x
  have hp := p.property.pos
  obtain ⟨m,r,hm,hr,h1,h2,h3,h4,h5⟩ := choose_parameters p hn
  have hR : (m:ℝ) ≤ (p.val:ℝ)^(m-1)*p.val := by
    rw [← pow_succ,Nat.sub_add_cancel hm]
    exact_mod_cast (Nat.lt_pow_self p.property.one_lt : m < p.val^m).le
  have hG : ∑ i ∈ range m, (p.val:ℝ)^i ≤ 2*(p.val:ℝ)^(m-1) := by
    have H := RelativeLehmer.geometric (show (2:ℝ) ≤ p.val by exact_mod_cast p.property.two_le) (m-1)
    rwa [Nat.sub_add_cancel hm] at H
  refine ⟨m,(p.val:ℝ)^(m-1),by positivity,by positivity,hR,h1,h2,?_⟩
  apply eliminate (by positivity) (by positivity) (by positivity) h3
    (mul_nonneg (Nat.cast_nonneg _) (height_nonneg x)) hG hR
  rcases dichotomy p hm hr hx with h|h
  · rw [pow_succ (p.val:ℝ) r] at h
    rw [pow_succ (p.val:ℝ) r] at h4
    exact Or.inl (h4.trans (h.trans_eq (by ring)))
  · exact Or.inr (h5.trans h)

/-- Explicit relative lower bound for all nonzero nontorsion points,
with no integrality or ramification restriction. -/
theorem cyclotomic_lehmer_bound_proof (p : Nat.Primes) {x : A} (hx : Nontorsion x) :
    let n : ℝ := degreeOver (compositum p) x
    1 / (6 * (p.val:ℝ)^12 * n * (√(3*log n/log p.val)+11) *
      exp (√(3*log p.val*log n))) ≤ height x := by
  have hp := p.property.pos
  have hn := degreeOver_pos (compositum p) x
  obtain ⟨m,R,hm,hR,_,h1,h2,h3⟩ := combined p hx
  dsimp only
  rw [div_le_iff₀ (by positivity)]
  have hh := height_nonneg x
  have H := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ (p.val:ℝ)^2)) (by norm_num : (0:ℝ) ≤ 6)) h1 hm (by positivity)
  exact h3.trans ((mul_le_mul_of_nonneg_right H
    (show 0 ≤ degreeOver (compositum p) x * height x by positivity)).trans_eq (by ring))

/-- For each prime the relative exponent over the full compositum can
be taken arbitrarily close to −1, with the constant uniform in x. -/
theorem cyclotomic_lehmer_exponent_proof (p : Nat.Primes) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : A, Nontorsion x →
      c / (degreeOver (compositum p) x : ℝ)^(1+ε) ≤ height x := by
  have hp := p.property.pos
  refine ⟨1 / (6 * (p.val:ℝ)^23 * exp (3*log p.val/ε)),by positivity,?_⟩
  intro x hx
  let n : ℝ := degreeOver (compositum p) x
  have hn : 0 < n := Nat.cast_pos.mpr (degreeOver_pos _ _)
  have hn1 : 1 ≤ n := by unfold n; exact_mod_cast degreeOver_pos (compositum p) x
  have hp1 : (1:ℝ) ≤ p.val := by exact_mod_cast hp
  obtain ⟨m,R,hm,hR,hmp,_,h2,h3⟩ := combined p hx
  have hh := height_nonneg x
  have ht := RelativeLehmer.root_bound (log_nonneg hp1) (log_nonneg hn1)
    (show 0 < ε/2 by positivity)
  have hu : 2*√(3*log p.val*log n) ≤ 3*log p.val/ε + log n*ε := by
    rw [show 4*(ε/2)=2*ε by ring] at ht
    rw [show 3*log p.val/ε=2*(3*log p.val/(2*ε)) by field_simp]
    linarith
  have hv := exp_le_exp.mpr hu
  rw [exp_add,two_mul,exp_add] at hv
  have h4 : 1 ≤ 6 * (p.val:ℝ)^23 * (exp (√(3*log p.val*log n))*exp (√(3*log p.val*log n))) *
      (n*height x) := by
    refine h3.trans ?_
    have hb : R ≤ (p.val:ℝ)^10 * exp (√(3*log p.val*log n)) := h2
    have H := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
      (show 0 ≤ (p.val:ℝ)^2 by positivity)) (by norm_num : (0:ℝ) ≤ 6))
      (hmp.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))) hm (by positivity)
    exact (mul_le_mul_of_nonneg_right H (show 0 ≤ n*height x by positivity)).trans_eq (by ring)
  rw [div_div,Real.rpow_add hn,Real.rpow_one,Real.rpow_def_of_pos hn,div_le_iff₀ (by positivity)]
  exact h4.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 6*(p.val:ℝ)^23)) (show 0 ≤ n*height x by positivity)).trans_eq
      (by unfold n; ring))

end TruthMines.Results.CyclotomicLehmer
