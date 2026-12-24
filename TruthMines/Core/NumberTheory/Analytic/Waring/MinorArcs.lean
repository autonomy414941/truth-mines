module

public import TruthMines.Core.NumberTheory.Analytic.Waring.HuaMoment

/-!
# The classical Waring minor-arc estimate

Use the project's existing major arcs at the natural scale `N^k`.
Dirichlet approximation outside those arcs produces a denominator between
the arc cutoff and `N^k` divided by that cutoff. Combining Weyl's inequality
and Hua's full dyadic moment gives a power-saving bound on the whole
minor-arc contribution as soon as `s ≥ 2^k + 1`.
-/

@[expose] public section

open Finset Polynomial Complex MeasureTheory Set
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The uniform Weyl estimate outside the actual major arcs at scale N^k. -/
theorem waring_weyl_minor_arc (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (P α : ℝ), 0 < N → 1 ≤ P → P ≤ N →
      α ∉ majorArcs (N ^ k) P →
      ‖waringExpSum k N α‖ ≤ C * (N : ℝ) ^ (1 + ε) *
        P ^ (-(1 / ((2 ^ (k - 1) : ℕ) : ℝ))) := by
  obtain ⟨D, hD, hweyl⟩ := weyl_inequality k hk ε hε
  let κ : ℝ := 1 / ((2 ^ (k - 1) : ℕ) : ℝ)
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨D * (3 : ℝ) ^ κ, by positivity, ?_⟩
  intro N P α hN hP hPN hα
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hP0 : 0 < P := by linarith
  let M := N ^ k
  have hM0 : 0 < (M : ℝ) := by unfold M; positivity
  have hPM : P ≤ (M : ℝ) := by
    refine hPN.trans ?_
    unfold M
    push_cast
    simpa using pow_le_pow_right₀ hN1 (show 1 ≤ k by omega)
  let B := ⌊(M : ℝ) / P⌋₊
  have hB0 : 0 < B := Nat.floor_pos.2 (by rwa [one_le_div hP0])
  have hB1 : (B : ℝ) ≤ M / P := Nat.floor_le (by positivity)
  have hB2 : (M : ℝ) / P < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨r, hr, hrB⟩ := Real.exists_rat_abs_sub_le_and_den_le α hB0
  have hd : 0 < r.den := r.den_pos
  have hd0 : 0 < (r.den : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (r.den : ℝ) := by exact_mod_cast hd
  have hdb : (r.den : ℝ) ≤ B := by exact_mod_cast hrB
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  rw [Rat.cast_def] at hr
  have happ : |α - r.num / r.den| ≤ 1 / (r.den : ℝ) ^ 2 := by
    refine hr.trans ?_
    rw [sq]
    gcongr
    linarith
  have hlarge : P < r.den := by
    by_contra h
    refine hα ⟨r.num, r.den, hd, not_lt.1 h, hcop, hr.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) hM0, one_mul]
    rw [div_lt_iff₀ hP0] at hB2
    nlinarith
  have hsmall : (r.den : ℝ) ≤ M / P := hdb.trans hB1
  have hdegree : (C α * X ^ k : ℝ[X]).natDegree ≤ k := by
    exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])
  have hcoeff : (C α * X ^ k : ℝ[X]).coeff k = α := by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  have hterm : 1 / (r.den : ℝ) + 1 / (N : ℝ) + (r.den : ℝ) / (N : ℝ) ^ k ≤ 3 / P := by
    have h₁ : 1 / (r.den : ℝ) ≤ 1 / P := one_div_le_one_div_of_le hP0 hlarge.le
    have h₂ : 1 / (N : ℝ) ≤ 1 / P := one_div_le_one_div_of_le hP0 hPN
    have h₃ : (r.den : ℝ) / (N : ℝ) ^ k ≤ 1 / P := by
      apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ k)).2
      unfold M at hsmall
      push_cast at hsmall
      simpa [div_eq_mul_inv, mul_comm] using hsmall
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)
  calc
    _ ≤ D * (N : ℝ) ^ (1 + ε) *
        (1 / (r.den : ℝ) + 1 / (N : ℝ) + (r.den : ℝ) / (N : ℝ) ^ k) ^ κ := by
      unfold waringExpSum κ
      exact hweyl (C α * X ^ k) N r.den r.num hdegree hN hd hcop (by rw [hcoeff]; exact happ)
    _ ≤ D * (N : ℝ) ^ (1 + ε) * (3 / P) ^ κ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hterm hκ.le) (by positivity)
    _ = _ := by
      rw [Real.div_rpow (by norm_num) hP0.le, Real.rpow_neg hP0.le]
      ring

end TruthMines.Core.NumberTheory.Analytic
