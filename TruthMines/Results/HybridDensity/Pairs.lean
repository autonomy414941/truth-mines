module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Scaled
public import TruthMines.Results.HybridDensity.Sample
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ZeroFree

/-! # Summing the scaled ratio correlations over a sample -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (poly)

open HybridDensity Complex Finset
open TruthMines.Core.NumberTheory.Analytic
open scoped ComplexConjugate Classical

def pairPoint (T : ℝ) (p l : Mark) : ℂ :=
  p.2.1 + conj l.2.1 - 2 * (((1 + 1 / Real.log T) / 2 : ℝ) : ℂ)

def spacing (S : Finset Mark) (T : ℝ) (p : Mark) : ℝ :=
  crowd S Prod.fst (fun j => Real.log T * ordinate j) p

theorem pair_bound {d : ℕ} (F : Family d) {a D : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (haD : a ≤ D) {k : ℕ} (hk : 6 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Finset Mark) (T σ : ℝ), Sample F S T σ →
      16 ≤ Real.log T → 31/32 ≤ σ → ∀ M U : ℝ, 1 ≤ U →
      (∀ j ∈ S, spacing S T j ≤ M) →
      ∑ j ∈ S, ∑ l ∈ S,
        ‖poly (rows (quotient j.1 l.1) (U / Real.log T))
          (length a D T) (test k a D T) (pairPoint T j l)‖ ≤
        S.card * (C * (S.card * T^(-(a/32)) + U * T^(2*(D+a)*(1-σ)) * M)) := by
  obtain ⟨C,hC,hc⟩ := scaled_ratio ha ha' haD hk
  refine ⟨C,hC,fun S T σ h hL hσ M U hU hm => ?_⟩
  have hT := h.height
  have ht0 : 0 < T := by linarith
  have hc0 : 0 < C := by linarith
  have hu0 : 0 < U := by linarith
  have hl : 1 / Real.log T ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) hL
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hm j hj) (by positivity))) hc0.le)
  rw [spacing,crowd,← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun l hl' => ?_
  have hq : ((j.1.q * l.1.q : ℕ) : ℝ) ≤ T ^ 2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (h.level_le j hj) (h.level_le l hl') (by positivity) ht0.le
  have hr : (pairPoint T j l).re = abscissa j + abscissa l - (1 + 1/Real.log T) := by
    simp [pairPoint,abscissa]; ring
  have hi : (pairPoint T j l).im = ordinate j - ordinate l := by
    simp [pairPoint,ordinate]; ring
  have hti : |(pairPoint T j l).im| ≤ 2*T := by
    rw [hi]
    linarith [abs_sub (ordinate j) (ordinate l),h.height_le j hj,h.height_le l hl']
  obtain ⟨hb,hb'⟩ := h.strip j hj
  obtain ⟨hd,hd'⟩ := h.strip l hl'
  have he := hc _ (quotient j.1 l.1) (fun _ hw => poleFreeLFunction_ne_zero _ hw)
    T U σ hT hu0 hq (pairPoint T j l) (by linarith) (by linarith) (by linarith) hti
  rw [quotient_one_iff,hi,mul_sub (Real.log T) (ordinate j)] at he
  exact he

end TruthMines.Results.HybridDensity.LogFree
