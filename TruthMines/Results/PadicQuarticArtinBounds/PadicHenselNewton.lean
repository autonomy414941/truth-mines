module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Quadratic-Newton Hensel Lifting and Dyadic Power Criteria on `ℤ_[p]`

This module formalizes Dumke's quadratic refinement of Hensel's lemma (Dumke 2014, Lemma 4, with
the exact positive-valuation derivative hypothesis `‖F'(a)‖ < 1` on the equality boundary) directly
from Mathlib's `hensels_lemma` via a single explicit Newton step `a₁ = a - F(a)/F'(a)`:

1. **Exact 2nd-order Hasse–Taylor expansion** (`poly_taylor3_decomp`, `eval_add_taylor2`,
   `derivative_eval_add_taylor1`): expanding any `F : Polynomial R` around `a` via `divX` without
   dividing by `2` (valid in all characteristics and over `ℤ_[2]`).
2. **Quadratic-Newton Hensel lemma** (`dumke_hensel_lemma`): if either `‖F(a)‖ < ‖F'(a)‖²`, or
   `‖F(a)‖ = ‖F'(a)‖²` with `0 < ‖F'(a)‖ < 1` and `‖(F(X + a)).coeff 2‖ < 1`, then `F` has an
   exact root `z : ℤ_[p]` with `‖z - a‖ ≤ ‖F'(a)‖`.
3. **Dyadic fourth-power and square lifting** (`exists_pow_four_eq_of_norm_sub_one_le`,
   `exists_sq_eq_of_norm_sub_one_le`): every `u : ℤ_[2]` with `‖u - 1‖ ≤ 1/16` is a fourth power
   in `ℤ_[2]`, and every `u : ℤ_[2]` with `‖u - 1‖ ≤ 1/8` is a square in `ℤ_[2]`.
-/

@[expose] public section

namespace TruthMines.Results.PadicQuarticArtinBounds

open Polynomial

section TaylorExpansion

variable {R : Type*} [CommRing R]

/-- Second-order Taylor decomposition of `G` using `divX` (no division by 2). -/
lemma poly_taylor3_decomp (G : Polynomial R) :
    G = C (G.coeff 0) + C (G.coeff 1) * X + C (G.coeff 2) * X ^ 2 +
      X ^ 3 * G.divX.divX.divX := by
  let G₁ := G.divX
  let G₂ := G₁.divX
  let G₃ := G₂.divX
  have h0 : G = X * G₁ + C (G.coeff 0) := (X_mul_divX_add G).symm
  have h1 : G₁ = X * G₂ + C (G.coeff 1) := by
    have := (X_mul_divX_add G₁).symm
    simpa [G₁, G₂, coeff_divX] using this
  have h2 : G₂ = X * G₃ + C (G.coeff 2) := by
    have := (X_mul_divX_add G₂).symm
    have hc : G₂.coeff 0 = G.coeff 2 := by simp [G₂, G₁, coeff_divX]
    rwa [hc] at this
  calc G = X * G₁ + C (G.coeff 0) := h0
    _ = X * (X * G₂ + C (G.coeff 1)) + C (G.coeff 0) := by rw [h1]
    _ = X * (X * (X * G₃ + C (G.coeff 2)) + C (G.coeff 1)) + C (G.coeff 0) := by rw [h2]
    _ = C (G.coeff 0) + C (G.coeff 1) * X + C (G.coeff 2) * X ^ 2 + X ^ 3 * G₃ := by ring

lemma comp_X_add_C_coeff_zero (F : Polynomial R) (a : R) :
    (F.comp (X + C a)).coeff 0 = F.eval a := by
  let G := F.comp (X + C a)
  have h0 : G.eval 0 = G.coeff 0 := by
    have h := congr_arg (Polynomial.eval 0) (poly_taylor3_decomp G)
    simpa using h
  have h1 : G.eval 0 = F.eval a := by
    simp [G, eval_comp]
  exact h0.symm.trans h1

lemma comp_X_add_C_derivative (F : Polynomial R) (a : R) :
    (F.comp (X + C a)).derivative = F.derivative.comp (X + C a) := by
  rw [derivative_comp]
  simp

lemma comp_X_add_C_coeff_one (F : Polynomial R) (a : R) :
    (F.comp (X + C a)).coeff 1 = F.derivative.eval a := by
  let G := F.comp (X + C a)
  have hG := poly_taylor3_decomp G
  have hder : G.derivative.eval 0 = G.coeff 1 := by
    have hd := congr_arg Polynomial.derivative hG
    have hev := congr_arg (Polynomial.eval 0) hd
    simpa [derivative_pow] using hev
  rw [← hder, comp_X_add_C_derivative, eval_comp, eval_add, eval_X, eval_C, zero_add]

lemma eval_add_taylor2 (F : Polynomial R) (a δ : R) :
    ∃ r : Polynomial R,
      F.eval (a + δ) =
        F.eval a + F.derivative.eval a * δ + (F.comp (X + C a)).coeff 2 * δ ^ 2 +
          δ ^ 3 * r.eval δ := by
  refine ⟨(F.comp (X + C a)).divX.divX.divX, ?_⟩
  have hev : F.eval (a + δ) = (F.comp (X + C a)).eval δ := by
    simp [eval_comp, add_comm]
  rw [hev]
  have hG := congr_arg (Polynomial.eval δ) (poly_taylor3_decomp (F.comp (X + C a)))
  rw [hG, comp_X_add_C_coeff_zero, comp_X_add_C_coeff_one]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]

lemma derivative_eval_add_taylor1 (F : Polynomial R) (a δ : R) :
    ∃ r' : Polynomial R,
      F.derivative.eval (a + δ) =
        F.derivative.eval a + 2 * (F.comp (X + C a)).coeff 2 * δ + δ ^ 2 * r'.eval δ := by
  let G := F.comp (X + C a)
  let G₃ := G.divX.divX.divX
  refine ⟨(3 : R) • G₃ + X * G₃.derivative, ?_⟩
  have hev : F.derivative.eval (a + δ) = G.derivative.eval δ := by
    rw [comp_X_add_C_derivative]
    simp [eval_comp, add_comm]
  rw [hev]
  have hd := congr_arg Polynomial.derivative (poly_taylor3_decomp G)
  have hdev := congr_arg (Polynomial.eval δ) hd
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
    mul_one, derivative_X_pow, eval_add, eval_mul, eval_C, eval_X, eval_pow,
    eval_smul, smul_eq_mul] at hdev ⊢
  rw [hdev, comp_X_add_C_coeff_one]
  ring

end TaylorExpansion

section DumkeHensel

/-- **Dumke's Quadratic Hensel Lemma** (Dumke 2014, Lemma 4):
For `F : Polynomial ℤ_[p]` and `a : ℤ_[p]`, if either `‖F.eval a‖ < ‖F.derivative.eval a‖ ^ 2`
(classical Hensel) or `‖F.eval a‖ = ‖F.derivative.eval a‖ ^ 2` with `0 < ‖F.derivative.eval a‖ < 1`
and `‖(F.comp (X + C a)).coeff 2‖ < 1`, then `F` has a root `z : ℤ_[p]` satisfying
`‖z - a‖ ≤ ‖F.derivative.eval a‖`. -/
theorem dumke_hensel_lemma {p : ℕ} [Fact p.Prime] (F : Polynomial ℤ_[p]) (a : ℤ_[p])
    (h : ‖F.eval a‖ < ‖F.derivative.eval a‖ ^ 2 ∨
      (‖F.eval a‖ = ‖F.derivative.eval a‖ ^ 2 ∧
        0 < ‖F.derivative.eval a‖ ∧
        ‖F.derivative.eval a‖ < 1 ∧
        ‖(F.comp (X + C a)).coeff 2‖ < 1)) :
    ∃ z : ℤ_[p], F.eval z = 0 ∧ ‖z - a‖ ≤ ‖F.derivative.eval a‖ := by
  rcases h with hstrict | ⟨heq, hd_pos, hd_lt_one, hc2_lt_one⟩
  · have hstrict' : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hstrict
    obtain ⟨z, hz0, hzdist, _, _⟩ := hensels_lemma hstrict'
    refine ⟨z, ?_, le_of_lt ?_⟩
    · simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz0
    · simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hzdist
  · have hd_ne : F.derivative.eval a ≠ 0 := fun h0 => by simp [h0] at hd_pos
    have hd_coe_ne : (↑(F.derivative.eval a) : ℚ_[p]) ≠ 0 :=
      fun h0 => hd_ne (Subtype.ext h0)
    have hquot_norm : ‖(↑(F.eval a) : ℚ_[p]) / ↑(F.derivative.eval a)‖ = ‖F.derivative.eval a‖ := by
      rw [norm_div, PadicInt.norm_coe, PadicInt.norm_coe, heq, sq,
        mul_div_cancel_right₀ _ (ne_of_gt hd_pos)]
    have hquot_le_one : ‖(↑(F.eval a) : ℚ_[p]) / ↑(F.derivative.eval a)‖ ≤ 1 := by
      rw [hquot_norm]; exact le_of_lt hd_lt_one
    let z₁ : ℤ_[p] := ⟨(↑(F.eval a) : ℚ_[p]) / ↑(F.derivative.eval a), hquot_le_one⟩
    let δ : ℤ_[p] := -z₁
    have hz₁_coe : (z₁ : ℚ_[p]) = (↑(F.eval a) : ℚ_[p]) / ↑(F.derivative.eval a) := rfl
    have hδ_norm : ‖δ‖ = ‖F.derivative.eval a‖ := by
      rw [norm_neg, ← PadicInt.norm_coe, hz₁_coe, hquot_norm]
    have hcancel : F.eval a + F.derivative.eval a * δ = 0 := by
      apply Subtype.ext
      simp only [δ, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_neg, hz₁_coe, PadicInt.coe_zero]
      rw [mul_neg, mul_div_cancel₀ _ hd_coe_ne, add_neg_cancel]
    obtain ⟨r, hr⟩ := eval_add_taylor2 F a δ
    obtain ⟨r', hr'⟩ := derivative_eval_add_taylor1 F a δ
    let c₂ : ℤ_[p] := (F.comp (X + C a)).coeff 2
    have heval_step : F.eval (a + δ) = c₂ * δ ^ 2 + δ ^ 3 * r.eval δ := by
      have hr0 : F.eval (a + δ) =
          (F.eval a + F.derivative.eval a * δ) + (c₂ * δ ^ 2 + δ ^ 3 * r.eval δ) := by
        rw [hr]; ring
      rw [hr0, hcancel, zero_add]
    have hterm1 : ‖c₂ * δ ^ 2‖ < ‖F.derivative.eval a‖ ^ 2 := by
      rw [norm_mul, norm_pow, hδ_norm]
      have hsq_pos : 0 < ‖F.derivative.eval a‖ ^ 2 := sq_pos_of_pos hd_pos
      nlinarith [norm_nonneg c₂]
    have hterm2 : ‖δ ^ 3 * r.eval δ‖ < ‖F.derivative.eval a‖ ^ 2 := by
      have hr_le : ‖r.eval δ‖ ≤ 1 := PadicInt.norm_le_one _
      rw [norm_mul, norm_pow, hδ_norm]
      have h1 : ‖F.derivative.eval a‖ ^ 3 * ‖r.eval δ‖ ≤ ‖F.derivative.eval a‖ ^ 3 * 1 := by
        gcongr
      have h2 : ‖F.derivative.eval a‖ ^ 3 < ‖F.derivative.eval a‖ ^ 2 := by
        have hsq_pos : 0 < ‖F.derivative.eval a‖ ^ 2 := sq_pos_of_pos hd_pos
        calc ‖F.derivative.eval a‖ ^ 3
            = ‖F.derivative.eval a‖ ^ 2 * ‖F.derivative.eval a‖ := by ring
          _ < ‖F.derivative.eval a‖ ^ 2 * 1 := by gcongr
          _ = ‖F.derivative.eval a‖ ^ 2 := mul_one _
      linarith
    have heval_lt : ‖F.eval (a + δ)‖ < ‖F.derivative.eval a‖ ^ 2 := by
      rw [heval_step]
      exact lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt hterm1 hterm2)
    have hpert_lt : ‖2 * c₂ * δ + δ ^ 2 * r'.eval δ‖ < ‖F.derivative.eval a‖ := by
      have hp1 : ‖2 * c₂ * δ‖ < ‖F.derivative.eval a‖ := by
        rw [norm_mul, norm_mul, hδ_norm]
        have h2_le : ‖(2 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
        have hprod_lt : ‖(2 : ℤ_[p])‖ * ‖c₂‖ < 1 := by
          nlinarith [norm_nonneg (2 : ℤ_[p]), norm_nonneg c₂]
        nlinarith
      have hp2 : ‖δ ^ 2 * r'.eval δ‖ < ‖F.derivative.eval a‖ := by
        rw [norm_mul, norm_pow, hδ_norm]
        have hr'_le : ‖r'.eval δ‖ ≤ 1 := PadicInt.norm_le_one _
        have hsq_lt : ‖F.derivative.eval a‖ ^ 2 < ‖F.derivative.eval a‖ := by
          nlinarith
        nlinarith [norm_nonneg (r'.eval δ)]
      exact lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt hp1 hp2)
    have hderiv_eq : ‖F.derivative.eval (a + δ)‖ = ‖F.derivative.eval a‖ := by
      have hr'0 : F.derivative.eval (a + δ) =
          F.derivative.eval a + (2 * c₂ * δ + δ ^ 2 * r'.eval δ) := by
        rw [hr']; ring
      rw [hr'0, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hpert_lt),
        max_eq_left (le_of_lt hpert_lt)]
    have hhensel : ‖F.aeval (a + δ)‖ < ‖F.derivative.aeval (a + δ)‖ ^ 2 := by
      have : ‖F.eval (a + δ)‖ < ‖F.derivative.eval (a + δ)‖ ^ 2 := by
        rwa [hderiv_eq]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    obtain ⟨z, hz0, hzdist, _, _⟩ := hensels_lemma hhensel
    have hz0' : F.eval z = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz0
    have hzdist' : ‖z - (a + δ)‖ < ‖F.derivative.eval a‖ := by
      have : ‖z - (a + δ)‖ < ‖F.derivative.eval (a + δ)‖ := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hzdist
      rwa [hderiv_eq] at this
    refine ⟨z, hz0', ?_⟩
    calc ‖z - a‖ = ‖(z - (a + δ)) + δ‖ := by ring_nf
      _ ≤ max ‖z - (a + δ)‖ ‖δ‖ := PadicInt.nonarchimedean _ _
      _ ≤ ‖F.derivative.eval a‖ := max_le (le_of_lt hzdist') (le_of_eq hδ_norm)

/-- Every dyadic integer `u : ℤ_[2]` with `‖u - 1‖ ≤ (1 / 16 : ℝ)` (i.e. `u ≡ 1 (mod 16)`) is a
fourth power in `ℤ_[2]`. -/
theorem exists_pow_four_eq_of_norm_sub_one_le (u : ℤ_[2]) (hu : ‖u - 1‖ ≤ (1 / 16 : ℝ)) :
    ∃ z : ℤ_[2], z ^ 4 = u := by
  let F : Polynomial ℤ_[2] := X ^ 4 - C u
  have heval : F.eval 1 = 1 - u := by simp [F]
  have hnorm_eval : ‖F.eval 1‖ ≤ (1 / 16 : ℝ) := by
    rw [heval, norm_sub_rev]
    exact hu
  have hderiv : F.derivative.eval 1 = (4 : ℤ_[2]) := by
    simp [F]; norm_num
  have hnorm2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
    simpa using (PadicInt.norm_p (p := 2))
  have hnorm4 : ‖(4 : ℤ_[2])‖ = (1 / 4 : ℝ) := by
    have h4 : (4 : ℤ_[2]) = (2 : ℤ_[2]) * 2 := by norm_num
    rw [h4, norm_mul, hnorm2]
    norm_num
  have hnorm_deriv_sq : ‖F.derivative.eval 1‖ ^ 2 = (1 / 16 : ℝ) := by
    rw [hderiv, hnorm4]; norm_num
  have hc2 : (F.comp (X + C 1)).coeff 2 = (6 : ℤ_[2]) := by
    have hcomp : F.comp (X + C 1) =
        X ^ 4 + C (4 : ℤ_[2]) * X ^ 3 + C (6 : ℤ_[2]) * X ^ 2 + C (4 : ℤ_[2]) * X + C (1 - u) := by
      simp only [F, sub_comp, pow_comp, X_comp, C_comp, map_sub, map_one]
      have h4 : C (4 : ℤ_[2]) = 4 := map_ofNat C 4
      have h6 : C (6 : ℤ_[2]) = 6 := map_ofNat C 6
      rw [h4, h6]
      ring
    rw [hcomp]
    simp [coeff_X_pow, coeff_one]
  have hc2_lt : ‖(F.comp (X + C 1)).coeff 2‖ < 1 := by
    rw [hc2]
    exact (PadicInt.norm_natCast_lt_one_iff (p := 2) (n := 6)).mpr (by decide)
  have hcond : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 ∨
      (‖F.eval 1‖ = ‖F.derivative.eval 1‖ ^ 2 ∧
        0 < ‖F.derivative.eval 1‖ ∧
        ‖F.derivative.eval 1‖ < 1 ∧
        ‖(F.comp (X + C 1)).coeff 2‖ < 1) := by
    rcases lt_or_eq_of_le (hnorm_eval.trans_eq hnorm_deriv_sq.symm) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_, ?_, hc2_lt⟩
      · rw [hderiv, hnorm4]; norm_num
      · rw [hderiv, hnorm4]; norm_num
  obtain ⟨z, hz, _⟩ := dumke_hensel_lemma F 1 hcond
  refine ⟨z, ?_⟩
  have : z ^ 4 - u = 0 := by simpa [F] using hz
  exact sub_eq_zero.mp this

/-- Every dyadic integer `u : ℤ_[2]` with `‖u - 1‖ ≤ (1 / 8 : ℝ)` (i.e. `u ≡ 1 (mod 8)`) is a
square in `ℤ_[2]`. -/
theorem exists_sq_eq_of_norm_sub_one_le (u : ℤ_[2]) (hu : ‖u - 1‖ ≤ (1 / 8 : ℝ)) :
    ∃ z : ℤ_[2], z ^ 2 = u := by
  let F : Polynomial ℤ_[2] := X ^ 2 - C u
  have heval : ‖F.eval 1‖ ≤ (1 / 8 : ℝ) := by
    have : F.eval 1 = 1 - u := by simp [F]
    rw [this, norm_sub_rev]; exact hu
  have hnorm2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
    simpa using (PadicInt.norm_p (p := 2))
  have hderiv : ‖F.derivative.eval 1‖ ^ 2 = (1 / 4 : ℝ) := by
    have : F.derivative.eval 1 = (2 : ℤ_[2]) := by simp [F]; norm_num
    rw [this, hnorm2]; norm_num
  have hlt : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by linarith
  obtain ⟨z, hz, _⟩ := dumke_hensel_lemma F 1 (Or.inl hlt)
  refine ⟨z, ?_⟩
  have : z ^ 2 - u = 0 := by simpa [F] using hz
  exact sub_eq_zero.mp this

end DumkeHensel

end TruthMines.Results.PadicQuarticArtinBounds
