module

public import TruthMines.Results.TorusShaping.Statement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# From periodic tables to real polynomials modulo one

Fermat's theorem and two powers suffice to lift a residue indicator to a prime
power. This coarser version of the prime-power construction of Osaki and Mori
(arXiv:2611.32163, Lemmas 9–10) is used only at fixed precision exponent.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset MvPolynomial TruthMines.Results.TorusPolynomialBounds

variable {n : ℕ}

/-- Natural linear form evaluated on bits. -/
def bitSum (a : Fin n → ℕ) (x : Cube n) : ℕ := ∑ i ∈ onesFinset x, a i

/-- A bounded real table on one prime-order sum. -/
def Atom (q : ℕ) (f : Cube n → ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧ ∃ p : ℕ, q < p ∧ p ≤ 16 * q ∧ p.Prime ∧
    ∃ (a : Fin n → ℕ) (b : ℕ → ℝ), ∀ x, f x = b (bitSum a x % p)

private def amp (p l : ℕ) (t a : ℕ) : ℤ :=
  (1 - (((t : ℤ) - a) ^ (p - 1)) ^ l) ^ l

private lemma amp_mod {p : ℕ} (hp : p.Prime) (l t a : ℕ) (ha : a < p) :
    amp p l t a ≡ (if a = t % p then 1 else 0) [ZMOD (p : ℤ) ^ l] := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold amp
  by_cases h : a = t % p
  · rw [show (if a = t % p then (1 : ℤ) else 0) = 1 by simp [h]]
    have hdt : (p : ℤ) ∣ (t : ℤ) - a := by
      apply Nat.modEq_iff_dvd.mp
      change a % p = t % p
      rw [Nat.mod_eq_of_lt ha, h]
    have hpow : (p : ℤ) ^ l ∣ (((t : ℤ) - a) ^ (p - 1)) ^ l :=
      pow_dvd_pow_of_dvd (hdt.trans (dvd_pow_self _ (by have := hp.two_le; omega))) l
    simpa only [sub_zero, one_pow] using
      ((Int.ModEq.refl (n := (p : ℤ) ^ l) 1).sub (Int.modEq_zero_iff_dvd.mpr hpow)).pow l
  · simp only [h, ↓reduceIte]
    have hne : (((t : ℤ) - a : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      intro hh
      have hm := (ZMod.natCast_eq_natCast_iff t a p).mp (sub_eq_zero.mp hh)
      change t % p = a % p at hm
      exact h ((Nat.mod_eq_of_lt ha).symm.trans hm.symm)
    have hfer : ((t : ℤ) - a) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      rw [Int.cast_pow, Int.cast_one]
      exact ZMod.pow_card_sub_one_eq_one hne
    have hh := hfer.pow l
    rw [one_pow] at hh
    exact Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (Int.modEq_iff_dvd.mp hh) _)

private def linearForm (a : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, C (a i : ℝ) * X i

private lemma linearForm_degree (a : Fin n → ℕ) :
    (linearForm a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private lemma linearForm_eval (a : Fin n → ℕ) (x : Cube n) :
    eval (boolToReal x) (linearForm a) = (bitSum a x : ℝ) := by
  simp [linearForm, bitSum, onesFinset, sum_filter, boolToReal]

private def indPoly (p l : ℕ) (a : Fin n → ℕ) (j : ℕ) : MvPolynomial (Fin n) ℝ :=
  (1 + C (-1 : ℝ) * ((linearForm a + C (-(j : ℝ))) ^ (p - 1)) ^ l) ^ l

private lemma indPoly_degree (p l : ℕ) (a : Fin n → ℕ) (j : ℕ) :
    (indPoly p l a j).totalDegree ≤ p * l ^ 2 := by
  have h₀ : (linearForm a + C (-(j : ℝ))).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (linearForm_degree a) (by rw [totalDegree_C]; decide))
  have h₁ : ((linearForm a + C (-(j : ℝ))) ^ (p - 1)).totalDegree ≤ p :=
    (totalDegree_pow _ _).trans (by simpa only [mul_one] using Nat.mul_le_mul (Nat.sub_le p 1) h₀)
  have h₂ : (((linearForm a + C (-(j : ℝ))) ^ (p - 1)) ^ l).totalDegree ≤ l * p :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h₁)
  unfold indPoly
  refine (totalDegree_pow _ _).trans ?_
  rw [show p * l ^ 2 = l * (l * p) by ring]
  refine Nat.mul_le_mul_left _ ((totalDegree_add _ _).trans (max_le (by simp) ?_))
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h₂)

private lemma indPoly_eval (p l : ℕ) (a : Fin n → ℕ) (j : ℕ) (x : Cube n) :
    eval (boolToReal x) (indPoly p l a j) = (amp p l (bitSum a x) j : ℝ) := by
  simp [indPoly, amp, linearForm_eval, sub_eq_add_neg]

private lemma table_mod {p : ℕ} (hp : p.Prime) (l t : ℕ) (u : ℕ → ℤ) :
    ∃ k : ℤ, ∑ j ∈ range p, u j * amp p l t j = u (t % p) + (p : ℤ) ^ l * k := by
  have he : (∑ j ∈ range p, u j * (if j = t % p then (1 : ℤ) else 0)) = u (t % p) := by
    simp [mul_ite, Nat.mod_lt t hp.pos]
  apply Int.modEq_iff_add_fac.mp
  rw [← he]
  suffices ∀ s : Finset ℕ, s ⊆ range p →
      (∑ j ∈ s, u j * (if j = t % p then (1 : ℤ) else 0)) ≡
      ∑ j ∈ s, u j * amp p l t j [ZMOD (p : ℤ) ^ l] from this _ (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro hs
    rw [sum_insert hj, sum_insert hj]
    exact ((amp_mod hp l t j (mem_range.mp (hs (mem_insert_self _ _)))).symm.mul_left _).add
      (ih ((subset_insert _ _).trans hs))

/-- A table entry is rounded once. Summing the indicator polynomials introduces
no dependence on the number of residues in the approximation error. -/
theorem table_approx {p : ℕ} (hp : p.Prime) (l : ℕ) (a : Fin n → ℕ) (b : ℕ → ℝ) :
    Approximable (fun x => b (bitSum a x % p)) (p * l ^ 2) (1 / (p : ℝ) ^ l) := by
  let u : ℕ → ℤ := fun j => round (b j * (p : ℝ) ^ l)
  let P := ∑ j ∈ range p, C ((u j : ℝ) / (p : ℝ) ^ l) * indPoly p l a j
  refine ⟨P, totalDegree_finsetSum_le (fun j _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact indPoly_degree p l a j)), ?_⟩
  intro x
  obtain ⟨k,hk⟩ := table_mod hp l (bitSum a x) u
  refine ⟨k, ?_⟩
  have hpos : 0 < (p : ℝ) ^ l := pow_pos (by exact_mod_cast hp.pos) l
  have he : eval (boolToReal x) P * (p : ℝ) ^ l =
      (u (bitSum a x % p) : ℝ) + (p : ℝ) ^ l * k := by
    have he' := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at he'
    rw [← he']
    unfold P
    rw [map_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [map_mul, eval_C, indPoly_eval, div_mul_eq_mul_div, div_mul_cancel₀ _ hpos.ne']
  rw [le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, sub_mul, sub_mul, he]
  have hr := abs_sub_round (b (bitSum a x % p) * (p : ℝ) ^ l)
  unfold u
  rw [show ∀ a b c d : ℝ, a + b * c - d - c * b = a - d by intros; ring, abs_sub_comm]
  linarith

theorem Atom.approx {q : ℕ} (hq : 0 < q) {f : Cube n → ℝ} (hf : Atom q f)
    (l : ℕ) (c : ℝ) :
    Approximable (fun x => c * f x) (16 * q * l ^ 2) (1 / (q : ℝ) ^ l) := by
  obtain ⟨_,p,hp,hp',hprime,a,b,hb⟩ := hf
  obtain ⟨P,hP,hA⟩ := table_approx hprime l a (fun j => c * b j)
  refine ⟨P,hP.trans (Nat.mul_le_mul_right _ hp'),fun x => ?_⟩
  obtain ⟨k,hk⟩ := hA x
  refine ⟨k,?_⟩
  simp only [hb]
  exact hk.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp.le) _))

end TruthMines.Results.TorusShaping

end
