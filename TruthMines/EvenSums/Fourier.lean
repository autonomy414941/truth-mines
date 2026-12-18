module

public import TruthMines.EvenSums.Model

/-!
# A Fourier formula for the prefix collision count
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

open scoped ComplexConjugate

variable {A : Type} {s a : ℕ}

def char (w : Word a) (t : Points s a) : ℂ :=
  ∏ i, ζ (t i) ^ (w i).toNat

theorem norm_char (w : Word a) (t : Points s a) : ‖char w t‖ = 1 := by
  simp [char, norm_prod, norm_pow, norm_ζ]

def phase (d : Bool) (z : ℂ) : ℂ := if d then z else conj z

theorem norm_phase (d : Bool) (z : ℂ) : ‖phase d z‖ = ‖z‖ := by
  cases d <;> simp [phase]

def factor (f : A → Word a) (t : Points s a) (i : Slots s) (x : A) :=
  phase i.1 (char (f x) t)

def term (f : A → Word a) (t : Points s a) (u : Tuple s A) :=
  ∏ i, factor f t i (u i)

theorem term_eq (f : A → Word a) (t : Points s a) (u : Tuple s A) :
    term f t u = ∏ i, ζ (t i) ^ row f u true i * conj (ζ (t i) ^ row f u false i) := by
  rw [term, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [factor, phase, ite_true, Bool.false_eq_true, ite_false, ← map_prod, char]
  rw [prod_comm, prod_comm (s := (univ : Finset (Fin s))) (t := (univ : Finset (Fin a))),
    map_prod, ← prod_mul_distrib]
  simp only [row, Finset.prod_pow_eq_pow_sum]

theorem term_sum (f : A → Word a) (u : Tuple s A) :
    ∑ t : Points s a, term f t u = if Match f u then (volume s a : ℂ) else 0 := by
  simp_rw [term_eq]
  rw [← Fintype.prod_sum (fun i (j : Grid s) ↦
    ζ j ^ row f u true i * conj (ζ j ^ row f u false i))]
  have e (i : Fin a) := orthogonal (s := s)
    ((row_le f u true i).trans (by omega)) ((row_le f u false i).trans (by omega))
  simp_rw [e]
  split
  · rename_i h
    simp [h _, volume]
  · rename_i h
    unfold Match at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [Fintype A]

def amp (f : A → Word a) (t : Points s a) := ∑ x, char (f x) t

theorem sum_factor (f : A → Word a) (t : Points s a) (i : Slots s) :
    ∑ x, factor f t i x = phase i.1 (amp f t) := by
  unfold factor phase amp
  split <;> simp

theorem prod_phase (s : ℕ) (z : ℂ) : ∏ i : Slots s, phase i.1 z = (‖z‖ : ℂ)^(2*s) := by
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [prod_const, card_univ, Fintype.card_fin, phase, ite_true, Bool.false_eq_true, ite_false]
  rw [← mul_pow, conj_pair, pow_mul]

theorem term_sum_all (f : A → Word a) (t : Points s a) :
    ∑ u, term f t u = (‖amp f t‖ : ℂ)^(2*s) := by
  unfold term
  rw [← Fintype.prod_sum (factor f t)]
  simp_rw [sum_factor]
  exact prod_phase _ _

theorem weighted (f : A → Word a) (r : Tuple s A → ℝ) :
    volume s a * ∑ u ∈ hits s f, r u =
    ∑ t : Points s a, (∑ u, (r u : ℂ) * term f t u).re := by
  rw [← Complex.re_sum, sum_comm]
  simp_rw [← mul_sum, term_sum, mul_ite, mul_zero]
  rw [← sum_filter, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rfl

theorem fourier (s : ℕ) (f : A → Word a) :
    volume s a * energy s f = ∑ t : Points s a, ‖amp f t‖^(2*s) := by
  have he := weighted f (fun _ : Tuple s A ↦ 1)
  simpa [term_sum_all, energy, ← Complex.ofReal_pow] using he

end TruthMines.EvenSums
