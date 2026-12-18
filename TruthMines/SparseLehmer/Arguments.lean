module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Argument variation of a sparse polynomial

Along a ray, every crossing of a half-integral multiple of π by an
unwrapped argument gives a positive zero of a single real polynomial.
Descartes' rule therefore bounds the sum of the terminal arguments in terms
of the number of monomials, independently of the exponents and coefficients.
-/

@[expose] public noncomputable section

namespace TruthMines.SparseLehmer

open Real Polynomial Finset
open scoped Classical

private lemma signVariations_le (Q : ℝ[X]) : Q.signVariations ≤ #Q.support := by
  induction hn : #Q.support using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases h : Q = 0
    · simp [h]
    have he := (card_support_eraseLead_add_one h).trans hn
    exact Q.signVariations_le_eraseLead_succ.trans
      ((Nat.add_le_add_right (ih _ (by omega : #Q.eraseLead.support < n) _ rfl) 1).trans he.le)

private def realPart (P : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ P.support, monomial i (P.coeff i).re

private lemma coeff_realPart (P : ℂ[X]) (i : ℕ) :
    (realPart P).coeff i = (P.coeff i).re := by
  rw [realPart, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Complex.zero_re]

private lemma realPart_support (P : ℂ[X]) : (realPart P).support ⊆ P.support := by
  intro i hi
  rw [mem_support_iff, coeff_realPart] at hi
  exact mem_support_iff.mpr fun h ↦ hi (by rw [h, Complex.zero_re])

private lemma eval_realPart (P : ℂ[X]) (x : ℝ) :
    (realPart P).eval x = (P.eval (x : ℂ)).re := by
  rw [realPart, eval_finsetSum]
  conv_rhs => rw [P.as_sum_support]
  simp only [eval_finsetSum, eval_monomial, Complex.re_sum, ← Complex.ofReal_pow,
    Complex.re_mul_ofReal]

private lemma realPart_ne_zero {P : ℂ[X]} (hm : P.Monic) : realPart P ≠ 0 := by
  intro h
  have he := coeff_realPart P P.natDegree
  rw [h, coeff_zero, hm.coeff_natDegree, Complex.one_re] at he
  exact zero_ne_one he

private lemma count_crossings (Q : ℝ[X]) (hQ : Q ≠ 0) (k : ℕ) (hk : #Q.support ≤ k)
    (F : ℝ → ℝ) (hc : ContinuousOn F (Set.Icc 0 1)) (h0 : F 0 = 0)
    (hz : ∀ t ∈ Set.Ioo 0 1, cos (F t) = 0 → Q.eval ((1 - t) / t) = 0) :
    |F 1| ≤ (k + 1 : ℝ) * π := by
  by_contra! h
  have hlevel (i : ℕ) (hi : i ∈ range (k + 1)) :
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, |F t| = π / 2 + i * π := by
    have hle : (i : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hlt : π / 2 + i * π < |F 1| := by nlinarith [Real.pi_pos]
    have hg : |F 0| < π / 2 + i * π := by rw [h0, abs_zero]; positivity
    obtain ⟨t, ⟨ht, ht'⟩, he⟩ := intermediate_value_Icc zero_le_one hc.abs
      (show π / 2 + i * π ∈ Set.Icc |F 0| |F 1| from ⟨hg.le, hlt.le⟩)
    change |F t| = _ at he
    refine ⟨t, ⟨lt_of_le_of_ne ht ?_, lt_of_le_of_ne ht' ?_⟩, he⟩
    · rintro rfl
      exact hg.ne he
    · rintro rfl
      exact hlt.ne he.symm
  choose! t ht he using hlevel
  let R := (Q.roots.filter fun x ↦ 0 < x).toFinset
  have hR : #R ≤ k := by
    have hb := Q.roots_countP_pos_le_signVariations
    rw [Multiset.countP_eq_card_filter] at hb
    exact (Multiset.toFinset_card_le _).trans (hb.trans ((signVariations_le _).trans hk))
  have hin : #(range (k + 1)) ≤ #R := by
    refine card_le_card_of_injOn (fun i ↦ (1 - t i) / t i) (fun i hi ↦ ?_) ?_
    · have hcos : cos (F (t i)) = 0 := by
        rw [← cos_abs, he i hi, cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]
      exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
        ⟨(mem_roots hQ).mpr (hz _ (ht i hi) hcos),
          div_pos (sub_pos.mpr (ht i hi).2) (ht i hi).1⟩)
    · intro i hi j hj hij
      have hh := (div_eq_div_iff (ht i hi).1.ne' (ht j hj).1.ne').mp hij
      have heq : t i = t j := by linarith
      have ha := he i hi
      rw [heq, he j hj] at ha
      exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ Real.pi_ne_zero
        (add_left_cancel ha.symm))
  rw [card_range] at hin
  omega

variable {ι : Type*}

private lemma rotated_product (s : Finset ι) (f : ι → ℂ) (z : ℂ) :
    (∏ x ∈ s, (X - C (f x))).scaleRoots z = ∏ x ∈ s, (X - C (f x * z)) := by
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, ih]

private lemma prod_re_zero (s : Finset ι) (g : ι → ℂ)
    (h : cos (∑ x ∈ s, (g x).arg) = 0) : (∏ x ∈ s, g x).re = 0 := by
  have he : (↑(∏ x ∈ s, ‖g x‖) : ℂ) *
      Complex.exp (↑(∑ x ∈ s, (g x).arg) * Complex.I) = ∏ x ∈ s, g x := by
    rw [Complex.ofReal_prod, Complex.ofReal_sum, sum_mul, Complex.exp_sum,
      ← prod_mul_distrib]
    exact prod_congr rfl fun x _ ↦ Complex.norm_mul_exp_arg_mul_I _
  rw [← he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h, mul_zero]

private def segment (w : ℂ) (t : ℝ) : ℂ := ↑(1 - t) - t * w

private lemma arg_segment {w : ℂ} (hw : w.im ≠ 0) :
    ContinuousOn (fun t ↦ (segment w t).arg) (Set.Icc 0 1) := by
  intro t _
  have hm : segment w t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases ht : t = 0
    · simp [segment, ht]
    · right
      simp [segment, ht, hw]
  exact (Complex.continuousAt_arg hm).comp_continuousWithinAt
    (by unfold segment; fun_prop)

private lemma segment_zeros (s : Finset ι) (g : ι → ℂ) {t : ℝ} (ht : 0 < t)
    (hz : cos (∑ x ∈ s, (segment (g x) t).arg) = 0) :
    (realPart (∏ x ∈ s, (X - C (g x)))).eval ((1 - t) / t) = 0 := by
  have hprod : ∏ x ∈ s, segment (g x) t = (↑(t ^ #s) : ℂ) *
      ∏ x ∈ s, (↑((1 - t) / t) - g x) := by
    rw [Complex.ofReal_pow, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [mul_sub, Complex.ofReal_div, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
    rfl
  have he := prod_re_zero s (fun x ↦ segment (g x) t) hz
  rw [hprod, Complex.re_ofReal_mul] at he
  rw [eval_realPart, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht.ne')

/-- Unwrapped terminal argument bound off the finitely many exceptional lines. -/
theorem sum_arg_le (s : Finset ι) (f : ι → ℂ) (z : ℂ) (k : ℕ)
    (hk : #(∏ x ∈ s, (X - C (f x))).support ≤ k)
    (h : ∀ x ∈ s, (f x * z).im ≠ 0) :
    |∑ x ∈ s, (-(f x * z)).arg| ≤ (k + 1 : ℝ) * π := by
  let Q : ℂ[X] := ∏ x ∈ s, (X - C (f x * z))
  have hQ : #(realPart Q).support ≤ k := by
    apply (card_le_card (realPart_support Q)).trans
    unfold Q
    rw [← rotated_product]
    exact (card_le_card (support_scaleRoots_le _ _)).trans hk
  let F := fun t ↦ ∑ x ∈ s, (segment (f x * z) t).arg
  have hc : ContinuousOn F (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun i hi ↦ arg_segment (h i hi)
  have he := count_crossings (realPart Q) (realPart_ne_zero (monic_prod_X_sub_C _ _)) k hQ F hc
    (by simp [F, segment]) (fun t ht ↦ segment_zeros s (fun x ↦ f x * z) ht.1)
  simpa only [F, segment, sub_self, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_sub]
    using he

end TruthMines.SparseLehmer
