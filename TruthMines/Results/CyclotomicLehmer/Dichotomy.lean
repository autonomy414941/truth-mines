module

public import TruthMines.Results.CyclotomicLehmer.Base
public import TruthMines.Results.CyclotomicLehmer.Ramified

/-!
# Combining norm descent and conductor descent

First remove any power collisions within a relative orbit by
norm descent. Each collision across inertia translates then drops
the conductor. Both operations preserve upper bounds for the degree
and for the product of degree and height.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Real
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

private lemma reduce_powers (p : Nat.Primes) (F : Subfield A) (hx : Nontorsion x) :
    ∃ b : A, Nontorsion b ∧ FreePowers p F b ∧ degreeOver F b ≤ degreeOver F x ∧
      degreeOver F b * height b ≤ degreeOver F x * height x := by
  induction hd : degreeOver F x using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases h : FreePowers p F x
    · exact ⟨x,hx,h,hd.le,by rw [hd]⟩
    obtain ⟨b,hb,hlt,hle⟩ := descend_over hx h
    rw [hd] at hlt hle
    obtain ⟨c,hc,hc',h1,h2⟩ := ih _ hlt hb rfl
    exact ⟨c,hc,hc',h1.trans hlt.le,h2.trans hle⟩

private lemma weaken {a B C D d m n : ℝ} (hm : 0 ≤ m) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (h : a - 1 - log (d*m+1) ≤ C*B) (hn : d ≤ n) (hb : B ≤ D) :
    a - 1 - log (n*m+1) ≤ C*D := by
  have hh := log_le_log (show 0 < d*m+1 by positivity)
    (show d*m+1 ≤ n*m+1 by gcongr)
  exact (sub_le_sub_left hh _).trans (h.trans (mul_le_mul_of_nonneg_left hb hC))

private lemma compare_level {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    {t n : ℕ} {B : ℝ} (hx : Nontorsion x) (hn : degreeOver (level p t) x ≤ n)
    (hB : degreeOver (level p t) x * height x ≤ B) :
    ((m:ℝ)^2-1)/3 * log p.val - 1 - log ((p.val:ℝ)^(r+1)*n*m+1) ≤
      2 * (∑ i ∈ range m, (p.val:ℝ)^i) * ((p.val:ℝ)^(r+1)*B) ∨
    ((p.val:ℝ)^r-1) * log p.val - 1 - log (n*(p.val:ℝ)^r+1) ≤
      2 * ((p.val:ℝ)^r)^2 * B := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    by_cases ht : t ≤ r+1
    · left
      obtain ⟨b,hb,hf,hd,hh⟩ := reduce_powers p (base p) hx
      have hw : degreeOver (base p) x ≤ p.val^(r+1) * degreeOver (level p t) x := by
        rw [mul_comm]
        exact (degree_base p t x).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p.property.pos ht))
      refine weaken (by positivity) (by positivity) (by positivity) (base_comparison hb hf hm)
        (by exact_mod_cast hd.trans (hw.trans (Nat.mul_le_mul_left _ hn))) (hh.trans ?_)
      have hl : (degreeOver (base p) x:ℝ) ≤ (p.val:ℝ)^(r+1) * degreeOver (level p t) x :=
        by exact_mod_cast hw
      exact (mul_le_mul_of_nonneg_right hl (height_nonneg x)).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB (by positivity))
    let s := t-r
    have hs : 2 ≤ s := by unfold s; omega
    have he : s+r=t := by unfold s; omega
    rw [← he] at hn hB
    obtain ⟨b,hb,hf,hd,hh⟩ := reduce_powers p (level p (s+r)) hx
    rcases ram_comparison hs hr (show t-1+1=s+r by omega) hb hf with H | ⟨c,hc,hc',hl⟩
    · exact Or.inr (weaken (by positivity) (by positivity) (by positivity) H
        (by exact_mod_cast hd.trans hn) (hh.trans hB))
    · exact ih (t-1) (by omega) hc (hl.trans (hd.trans hn)) (by
        rw [hc']; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (height_nonneg b)).trans
          (hh.trans hB))

theorem dichotomy (p : Nat.Primes) {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hx : Nontorsion x) :
    let n : ℝ := degreeOver (compositum p) x
    ((m:ℝ)^2-1)/3 * log p.val - 1 - log ((p.val:ℝ)^(r+1)*n*m+1) ≤
      2 * (∑ i ∈ range m, (p.val:ℝ)^i) * ((p.val:ℝ)^(r+1)*(n*height x)) ∨
    ((p.val:ℝ)^r-1) * log p.val - 1 - log (n*(p.val:ℝ)^r+1) ≤
      2 * ((p.val:ℝ)^r)^2 * (n*height x) := by
  obtain ⟨t,ht⟩ := exists_level p x
  exact compare_level hm hr hx ht
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (height_nonneg x))

end TruthMines.Results.CyclotomicLehmer
