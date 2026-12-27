/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Count

/-!
# Absolute convergence on the full chart

The absolute values precede integration. No estimate relies on the
vanishing of a Fourier integral.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Finset
open scoped Classical

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}

public lemma smaller_cone (hc : P.integralCone (rootQ v)) : P.cone (rootQ v) := by
  obtain ⟨hY,r,R,u,θ,hr,hR,hD,hu,ht,hθ,hs,hx,hy,hz⟩ := hc
  have h₁ : u < 1 := lt_of_pow_lt_pow_left₀ 6 zero_le_one
    (by simpa only [one_pow] using hs.trans_lt hθ)
  have h₂ := pow_le_one₀ (n := 3) ht.le hθ.le
  have hX : P.X ≠ 0 := by
    intro he
    rw [he,norm_zero,zero_mul] at hx
    exact (pow_pos hu 6).ne hx
  refine ⟨hX,hY,r,R,hr,hR,hD,hx.trans_lt (hs.trans_lt hθ),?_,?_⟩
  · intro i
    apply (hy i).trans_lt
    exact (mul_le_of_le_one_left (sq_nonneg _) h₂).trans_lt
      (pow_lt_one₀ hu.le h₁ (by decide))
  · intro i
    have he : ‖P.Z (rootQ v) i‖ ≤ ‖P.Z (rootQ v) i‖ * rootQ v :=
      le_mul_of_one_le_right (norm_nonneg _) (rootQ_pos v).le
    exact ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (hz i)).trans_lt
      ((mul_le_of_le_one_left hu.le h₂).trans_lt h₁)

public theorem basic_absolute (A : Weights) (hc : P.integralCone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v χ α W) :
    absolute v (basic v A) P α W := by
  obtain ⟨_,ρ,R,u,θ,hρ,hr,hb,hu,ht,hθ,hs,hx,hy,hz⟩ := hc
  obtain ⟨C,hC,hcost⟩ := expense_bound v hD hw hρ hr hb
  apply Summable.of_nonneg_of_le _ _ ((pooled_series ht hθ).mul_left C)
  · intro t
    exact mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  · rintro ⟨x,p⟩
    apply (mul_le_mul_of_nonneg_left (norm_estimate v A x) (norm_nonneg _)).trans
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro a ha
    have he := (mem_pool x a).mp ha
    subst x
    by_cases hn : weight v P α W a.val.point p = 0
    · rw [hn,norm_zero,zero_mul]
      positivity
    have hd := weight_support v P hw hn
    exact (hcost a.val p A a.property hd).trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by
          unfold Parameters.budget
          have hR := hρ.trans_lt hr
          have hp := root_positive v
          exact mul_nonneg (zpow_nonneg (by positivity) _) (prod_nonneg (fun _ _ => by positivity)))
        (zpow_le_one_of_nonpos₀ (rootQ_pos v).le (by omega))).trans
        (budget_bound v (hρ.trans_lt hr) hu ht hθ hs hx hy hz a.property hd)) hC)

end TruthMines.Results.TripleProductBasic
