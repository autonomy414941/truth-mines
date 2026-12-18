import TruthMines.AbcSpectrum.Multiplicity

/-!
# Height and gain windows for primitive triples

All logarithms are natural. A triple in the window saves strictly more than
`L` in the logarithm of its radical. The lower height constraint also
counts only newly occurring triples as the parameter grows.
-/

open Finset Real UniqueFactorizationMonoid CrossPacking
  TruthMines.Core.NumberTheory.AbcCounting.PrimeWords
open scoped Classical
noncomputable section

namespace AbcSpectrum

/-- Triples in a logarithmic height interval with logarithmic gain above `L`. -/
def window (h H L : ℝ) : Set Triple :=
  {t | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ t.1.Coprime t.2.1 ∧
    h < log t.2.2 ∧ log t.2.2 ≤ H ∧
    log (radical (t.1 * t.2.1 * t.2.2) : ℕ) + L < log t.2.2}

lemma window_finite (h H L : ℝ) : (window h H L).Finite := by
  let N := ⌈exp H⌉₊
  apply (Set.finite_Iic (N,N,N)).subset
  rintro ⟨a,b,c⟩ ⟨ha,hb,hab,_,_,hu,_⟩
  change 0 < a at ha
  change 0 < b at hb
  change a+b = c at hab
  have hc : 0 < c := by omega
  have hN : c ≤ N := Nat.cast_le (α := ℝ) |>.mp <|
    (log_le_iff_le_exp (by positivity : 0 < (c:ℝ))).mp hu |>.trans (Nat.le_ceil _)
  exact ⟨show a ≤ N by omega, show b ≤ N by omega, hN⟩

private lemma absorb {n m r : ℕ} {s X P L U : ℝ}
    (hscale : log s + 1.99762 = log X + 1.10252)
    (ht : 16 * (n * s^2 + 1) < exp (0.00002 * n))
    (hm : (2 : ℝ)^m ≤ 4 * exp (P + L + log 2))
    (hU : 0 ≤ U) (hbudget : P + L + U ≤ n * log X + n)
    (hb : exp (n * (log s + 1.99762)) ≤
      ((⌊n * s^2⌋₊ : ℝ) + 1) * 2^m * (r + 1) * exp (0.10250 * n)) :
    exp U < r := by
  by_contra! h
  have h₁ : (r:ℝ) + 1 ≤ 2 * exp U := by linarith [one_le_exp_iff.mpr hU]
  apply hb.not_gt
  calc
    _ ≤ (n * s^2 + 1) * (4 * exp (P + L + log 2)) * (2 * exp U) * exp (0.10250 * n) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = 16 * (n * s^2 + 1) * exp (P + L + U + 0.10250 * n) := by
      rw [exp_add (P+L+U), exp_add (P+L) U, exp_add (P+L) (log 2),
        exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    _ < exp (0.00002 * n) * exp (P + L + U + 0.10250 * n) :=
      mul_lt_mul_of_pos_right ht (exp_pos _)
    _ ≤ _ := by rw [← exp_add, exp_le_exp, hscale]; linarith

variable {ι W : Type} [Fintype ι] [Fintype W] {s X H L U : ℝ} {F : W → ι → ℕ}
  {p : ι → ℕ}

/-- The gain and the logarithm of the number of triples share a single budget.
`P` is the logarithm of the product of the available primes. -/
theorem count_window (h : Good s F) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hodd : ∀ i, 2 < p i)
    (hX : ∀ i, (p i : ℝ) ≤ X) (hx : 1 ≤ X)
    (hscale : log s + 1.99762 = log X + 1.10252)
    (ht : 16 * (Fintype.card ι * s^2 + 1) < exp (0.00002 * Fintype.card ι))
    (hH : 0.85172 * s * Fintype.card ι * log X ≤ H)
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hbudget : ∑ i, log (p i) + L + U ≤ Fintype.card ι * log X + Fintype.card ι) :
    exp U < (window (∑ i, log (p i)) H L).ncard := by
  let P := ∑ i, log (p i)
  have hp₀ : 0 ≤ P :=
    sum_nonneg fun i _ => log_nonneg (by exact_mod_cast (hp i).pos)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨m, _, hm, hm'⟩ := choose_power (u := P + L + log 2) (by linarith)
  rw [Set.ncard_eq_toFinset_card _ (window_finite _ _ _)]
  refine absorb hscale ht hm' hU hbudget (multiplicity (m := m) h hp hinj hodd hX hx _ ?_)
  intro a b c ha hb hab hc hl hu hr
  rw [Set.Finite.mem_toFinset]
  refine ⟨ha, hb, hab, hc, ?_, hu.trans hH, ?_⟩
  · change P < log c
    linarith
  · change log (radical (a * b * c) : ℕ) + L < log c
    unfold P at hm
    linarith

end AbcSpectrum
