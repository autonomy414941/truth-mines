module

public import TruthMines.Results.TorusShaping.Moments

/-!
# Triangular rounding on the weight axis
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex

open scoped ComplexConjugate

/-- A real unit lower triangular matrix can attain every vector modulo one,
with all input entries in the centered unit interval. -/
theorem triangular_round (n : ℕ) (K : ℕ → ℕ → ℝ)
    (hK : ∀ t i : ℕ, t ≤ i → i ≤ n → K t i = if i = t then 1 else 0)
    (f : ℕ → ℝ) :
    ∃ e : ℕ → ℝ, (∀ i, |e i| ≤ 1) ∧ ∀ t ≤ n, ∃ k : ℤ,
      (∑ i ∈ range (n+1), e i * K t i) - f t = (k : ℝ) := by
  suffices aux : ∀ m ≤ n+1, ∃ e : ℕ → ℝ, (∀ i, |e i| ≤ 1) ∧
      ∀ t < m, ∃ k : ℤ, (∑ i ∈ range m, e i * K t i) - f t = (k : ℝ) by
    obtain ⟨e,hb,he⟩ := aux (n+1) le_rfl
    exact ⟨e,hb,fun t ht => he t (by omega)⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun _ => 0, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨e,hb,he⟩ := ih (by omega)
    let u := f m - ∑ i ∈ range m, e i * K m i
    let e' := fun i => if i = m then u - (round u : ℝ) else e i
    have hsmall : ∀ i, |e' i| ≤ 1 := by
      intro i
      unfold e'
      split
      · exact (abs_sub_round _).trans (by norm_num)
      · exact hb i
    refine ⟨e', hsmall, ?_⟩
    intro t ht
    have hs : ∑ i ∈ range m, e' i * K t i = ∑ i ∈ range m, e i * K t i := by
      apply sum_congr rfl
      intro i hi
      simp [e', (mem_range.mp hi).ne]
    rw [sum_range_succ, hs, hK t m (by omega) (by omega)]
    by_cases h : m = t
    · subst t
      refine ⟨-round u,?_⟩
      simp only [e', ↓reduceIte, mul_one, Int.cast_neg]
      unfold u
      ring
    · simpa only [h, ↓reduceIte, mul_zero, add_zero] using he t (by omega)

private def entry (N : ℕ) (H : ℂ → ℂ) (t i : ℕ) : ℝ :=
  (∑ j ∈ range N, H (pt N j) * pt N j ^ i * conj (pt N j) ^ t).re / (N : ℝ)

/-- Fourier coefficients produced by filtering a bounded real input. -/
def gain (N n : ℕ) (H : ℂ → ℂ) (e : ℕ → ℝ) (j : ℕ) : ℂ :=
  H (pt N j) * (∑ i ∈ range (n+1), (e i : ℂ) * pt N j ^ i) / N

private lemma synthesis (N n : ℕ) (H : ℂ → ℂ) (e : ℕ → ℝ) (t : ℕ) :
    (∑ j ∈ range N, gain N n H e j * conj (pt N j) ^ t).re =
    ∑ i ∈ range (n+1), e i * entry N H t i := by
  have hc : (∑ j ∈ range N, gain N n H e j * conj (pt N j) ^ t) =
      ∑ i ∈ range (n+1), (e i : ℂ) *
       (∑ j ∈ range N, H (pt N j) * pt N j ^ i * conj (pt N j) ^ t) / N := by
    simp only [gain, div_eq_mul_inv, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hc, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  unfold entry
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]

theorem gain_inverts {n d k N : ℕ} {A : ℂ → ℂ} (hA : PositiveFreq d A)
    (hN : n + k*d < N) (f : ℕ → ℝ) :
    ∃ e : ℕ → ℝ, (∀ i, |e i| ≤ 1) ∧ ∀ t ≤ n, ∃ r : ℤ,
      (∑ j ∈ range N, gain N n (fun z => (1 + A z) ^ k) e j *
         conj (pt N j) ^ t).re - f t = (r : ℝ) := by
  let H := fun z => (1 + A z) ^ k
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hK : ∀ t i : ℕ, t ≤ i → i ≤ n → entry N H t i = if i = t then 1 else 0 := by
    intro t i hti hi
    unfold entry H
    rw [hA.triangular hN hti hi]
    split <;> simp [hpos]
  obtain ⟨e,hb,he⟩ := triangular_round n _ hK f
  refine ⟨e,hb,fun t ht => ?_⟩
  rw [synthesis]
  exact he t ht

end TruthMines.Results.TorusShaping

end
