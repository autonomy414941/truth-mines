module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistDensity.Second
import Mathlib.Algebra.Order.Chebyshev

/-! # Iterating the square step down to any fixed positive power

Only the implied constant depends on the number of squarings. The factor
V is allowed to be arbitrarily large to accommodate the common shift.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open HybridDensity Finset

variable {B : Box} {S : Finset Mark} {u : ArithmeticFunction ℝ}
variable {X Y Z σ W δ r V : ℝ}

private theorem first_of_second {f : Mark → ℝ} (hr : 0 < r) (hv : 1 ≤ V)
    (h : (∑ i ∈ S, f i ^ 2) ≤ r ^ 2 * S.card * V) :
    (∑ i ∈ S, f i) ≤ r * S.card * V := by
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans sq_sum_le_card_mul_sum_sq ?_
  calc
    _ ≤ (S.card : ℝ) * (r ^ 2 * S.card * V) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (r * S.card) ^ 2 * V := by ring
    _ ≤ (r * S.card * V) ^ 2 := by
      rw [mul_pow (r * S.card)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

def first (S : Finset Mark) (a : ArithmeticFunction ℂ) (Y v : ℝ) (b : Mark → ℝ) :=
  ∑ i ∈ S, ‖moll a i.1 Y (line (b i) (ordinate i + v))‖

private theorem long_block (hu : finiteMean u) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : Box} {S : Finset Mark} {W σ X Y V : ℝ}, Population B S W → Balance B σ X Y →
      1 ≤ V → K * W * Y ^ (2 - 2 * σ + 5 * δ) ≤ (S.card : ℝ) * V →
      ∀ {a}, Block u X Y a → ∀ (v : ℝ) {b : Mark → ℝ},
      (∀ i ∈ S, σ ≤ b i ∧ b i ≤ 1) → first S a Y v b ≤ r * S.card * V := by
  obtain ⟨C,hC,hc⟩ := rect_mean
  have hp := envelope_nonneg u δ
  let K := (16 * C * envelope u δ + 1) / r ^ 2
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro B S W σ X Y V g h hv hs a ha v b hb
  apply first_of_second hr hv
  refine (g.second h hδ hu ha v hb hC hc).trans ?_
  have hw := g.nonneg
  have hy := h.start.trans h.order
  have hK : 16 * C * envelope u δ ≤ r ^ 2 * K := by
    unfold K
    rw [mul_div_cancel₀ _ (by positivity : r ^ 2 ≠ 0)]
    linarith
  calc
    _ = 16 * C * envelope u δ * W * Y ^ (2 - 2 * σ + 5 * δ) := by ring
    _ ≤ r ^ 2 * K * W * Y ^ (2 - 2 * σ + 5 * δ) := by gcongr
    _ = r ^ 2 * (K * W * Y ^ (2 - 2 * σ + 5 * δ)) := by ring
    _ ≤ _ := by rw [mul_assoc (r ^ 2) (S.card : ℝ)]; gcongr

theorem powered (k : ℕ) (hu : finiteMean u) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : Box} {S : Finset Mark} {W σ X Y Z V : ℝ}, Population B S W → Balance B σ X Y →
      X ^ 2 ≤ Y → 1 ≤ Z → X ≤ Z ^ (2 ^ k : ℕ) →
      1 ≤ V → K * W * Y ^ (2 - 2 * σ + 5 * δ) ≤ (S.card : ℝ) * V →
      ∀ {a}, Block u Z Y a → ∀ (v : ℝ) {b : Mark → ℝ},
      (∀ i ∈ S, σ ≤ b i ∧ b i ≤ 1) → first S a Y v b ≤ r * S.card * V := by
  induction k generalizing u r with
  | zero =>
    obtain ⟨K,hK,h⟩ := long_block hu hδ hr
    refine ⟨K,hK,?_⟩
    intro B S W σ X Y Z V g hp _ _ hx hv hs a ha v b hb
    simp only [pow_zero,pow_one] at hx
    exact h g hp hv hs ⟨ha.bound,fun n hn =>
      ⟨hx.trans (ha.range n hn).1,(ha.range n hn).2⟩⟩ v hb
  | succ k ih =>
    obtain ⟨K,hK,h⟩ := long_block hu hδ (half_pos hr)
    obtain ⟨L,hL,l⟩ := ih (hu.mul hu) (by positivity : 0 < (r / 2) ^ 2)
    refine ⟨max K L,lt_max_of_lt_left hK,?_⟩
    intro B S W σ X Y Z V g hp hy hz hx hv hs a ha v b hb
    have hw := g.nonneg
    have hy1 := hp.start.trans hp.order
    have sub (c : ℝ) (hc : c ≤ max K L) :
        c * W * Y ^ (2 - 2 * σ + 5 * δ) ≤ (S.card : ℝ) * V :=
      le_trans (by gcongr) hs
    have hhi := h g hp hv (sub K (le_max_left _ _)) (ha.high X) v hb
    have hpow : X ≤ (Z ^ 2) ^ (2 ^ k : ℕ) := by rw [← pow_mul, ← pow_succ']; exact hx
    have hlo := l g hp hy (one_le_pow₀ hz) hpow hv (sub L (le_max_right _ _))
      ((ha.low X).square (by linarith) hy) v hb
    have hl : first S (trunc a X) Y v b ≤ r / 2 * S.card * V := by
      apply first_of_second (half_pos hr) hv
      refine le_trans (sum_le_sum fun i _ => ?_) hlo
      rw [(ha.low X).moll_sq (by linarith) hy hp.order, norm_pow]
    refine le_trans ?_ (show r / 2 * S.card * V + r / 2 * S.card * V = r * S.card * V by ring).le
    refine le_trans ?_ (add_le_add hhi hl)
    unfold first
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [moll_split a _ Y X]
    exact norm_add_le _ _

end TruthMines.Results.TwistDensity
