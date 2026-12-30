module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistDensity.Cost
public import TruthMines.Results.TwistDensity.Rows

/-! # A mean square on the original sample -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open HybridDensity Finset
open scoped Classical

variable {B : Box} {σ X Y δ W : ℝ} {u : ArithmeticFunction ℝ} {a : ArithmeticFunction ℂ}
variable {S : Finset Mark} {b : Mark → ℝ}

private theorem translated_cost (h : Balance B σ X Y) (hδ : 0 < δ) (hu : finiteMean u)
    (ha : Block u X Y a) (v : ℝ) (N : ℕ)
    (c : ℕ → ℂ) (hc : ∀ n : ℕ, 1 ≤ n →
      ‖c n‖ ≤ ‖translate B a v n‖ * (1 + Real.log n) ^ 2)
    (hc0 : c 0 = 0) :
    cost B N σ c ≤ envelope u δ * Y ^ (2 - 2 * σ + 5 * δ) := by
  refine cost_le h hδ hu N c (fun n hn => (hc n hn).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_right ((translate_le B a v n hn).trans (ha.bound _)) (sq_nonneg _)
  · intro n hn
    apply ha.range
    intro he
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun hz => hn (hz.symm ▸ hc0))
    have hp := (norm_pos_iff.mpr hn).trans_le (hc n h1)
    simp [translate,he] at hp

def RectBound (C : ℝ) : Prop :=
  ∀ (B : Box) (N : ℕ) (σ : ℝ), 0 ≤ σ → σ ≤ 1 → ∀ a : ℕ → ℂ,
    (∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      rect B σ (TruthMines.Core.NumberTheory.Analytic.inghamPolynomial χ N a)) ≤
        C * cost B N σ a

theorem Population.second (g : Population B S W) (h : Balance B σ X Y) (hδ : 0 < δ)
    (hu : finiteMean u) (ha : Block u X Y a) (v : ℝ)
    (hb : ∀ i ∈ S, σ ≤ b i ∧ b i ≤ 1) {C : ℝ} (hC : 0 < C) (hc : RectBound C) :
    (∑ i ∈ S, ‖moll a i.1 Y (line (b i) (ordinate i + v))‖ ^ 2) ≤
      16 * W * C * (envelope u δ * Y ^ (2 - 2 * σ + 5 * δ)) := by
  let c := translate B a v
  have he : (∑ i ∈ S, ‖moll a i.1 Y (line (b i) (ordinate i + v))‖ ^ 2) =
      ∑ i ∈ S, ‖eval ⌊Y⌋₊ c (idRow B i) (line (b i) (ordinate i - B.center))‖ ^ 2 :=
    sum_congr rfl fun i hi => by rw [eval_translate (g.member i hi)]
  rw [he]
  have hl (n : ℕ) (hn : 1 ≤ n) : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hz : c 0 = 0 := by simp [c,translate]
  refine (g.grid hb).discrete _ c g.nonneg hC.le (hc B _ σ (by linarith [h.lower]) h.upper)
    (translated_cost h hδ hu ha v _ _ ?_ hz)
    (translated_cost h hδ hu ha v _ _ ?_ (by simp [derivCoeff]))
    (translated_cost h hδ hu ha v _ _ ?_ (by simp [derivCoeff]))
  · intro n hn
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith [hl n hn]))
  · intro n hn
    rw [derivCoeff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hl n hn)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hl n hn]) (norm_nonneg _)
  · intro n hn
    simp only [derivCoeff,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (hl n hn)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hl n hn]) (norm_nonneg _)

end TruthMines.Results.TwistDensity
