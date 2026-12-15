/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.CesaroAPBridgeAndPrimePowerRemoval

/-!
# Exceptional-Zero Archimedean Kernel Bounds, Singular-Series Domination & Re-Derived Dyadic Error Budget

This nineteenth module of the `GoldbachConjecture` flagship campaign completes Phase 13 by
analyzing how the retained exceptional real quadratic character `χ_exc` affects the positive
major-arc margin and re-deriving the dyadic error budget of
`VaughanIdentityAndMinorArcBound.lean` (`card_dyadicGoldbachFailures_le_of_fareyAP`) directly
against the three-term exceptional major-arc main term:

1. **Physical-Space & Parseval Bounds on Retained Exceptional Kernels and Local Factors**:
   - `abs_twistedArchimedeanKernel_le_parseval`:
     unconditional Parseval bound
     `|twistedArchimedeanKernel M X H N χ_exc| ≤ (15 / 8) X log X` for all `2 * H + 1 ≤ M`.
   - `abs_crossArchimedeanKernel_sub_sum_le`:
     exact full-spectrum Fourier evaluation of `crossArchimedeanKernel` to
     `∑_{n = 1}^{N - 1} oddVonMangoldt n * (χ_exc n).re` paired with an unconditional
     Cauchy–Schwarz tail bound `≤ √(M / (2 H)) * √((15 / 8) X log X)` across `range M \ 𝒜_H`.
   - `abs_exceptionalDiagLocalFactor_two_mul_le_of_squarefree` &
     `coprimeCutoffSingularSeries_eq_zero_of_lt`:
     proves `|exceptionalDiagLocalFactor χ_exc (2 * m)| ≤ truncatedSingularSeries r (2 * m)` for
     every squarefree odd conductor `r`, and confirms that both exceptional terms vanish
     identically whenever `Q_* < r`.
2. **Linear Factorial-Grid Perturbation & Re-Derived Exceptional-Character Dyadic Error Budget**:
   - `abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_factorial_le`:
     cancels both `X` and `(Q_*!)` on the canonical factorial grid `Q₀ = Q_*!`, `M = 2 Q₀ X`,
     `H = 4 Q_* Q₀`, bounding the deviation from the three-term exceptional major-arc main term
     purely linearly by `400 * Q_*^5 * (1 + log X + E₁ + E_ne)` using **only** `E₁` ($q = 1$) and
     `E_ne` (`nonExceptionalOddAPDiscrepancy`).
   - `card_dyadicGoldbachFailures_le_of_exceptionalFareyAP`:
     re-derives `card_dyadicGoldbachFailures_le_of_fareyAP` for the three-term exceptional
     major-arc main term with explicit exceptional margin reduction `Δ_exc` and remaining net
     positive margin `μ_net > 0` (`μ_net + Δ_exc + 8 √X (1 + log X)^2 + 400 Q_*^5 (ℒ + E₁ + E_ne) ≤ X / 4`),
     yielding
     `(dyadicGoldbachFailures X).card / X ≤
       90100 * (X / μ_net)^2 * (1 + log X)^9 * (1 / Q_* + 1 / (eighthRootReal X)^2)`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped Classical BigOperators ArithmeticFunction.vonMangoldt

/-! ## 1. Exceptional Archimedean Kernel Bounds & Local Singular-Series Domination -/

private lemma modNat_injOn_Icc {M H : ℕ} (hHM : 2 * H + 1 ≤ M) :
    Set.InjOn (modNat M) (Icc (-(H : ℤ)) (H : ℤ) : Set ℤ) := by
  have hM_pos : 0 < M := by omega
  intro h₁ hh₁ h₂ hh₂ heq
  rcases mem_Icc.mp hh₁ with ⟨h1l, h1u⟩
  rcases mem_Icc.mp hh₂ with ⟨h2l, h2u⟩
  have hc := congr_arg (fun n : ℕ => (n : ℤ)) heq
  rw [cast_modNat hM_pos, cast_modNat hM_pos] at hc
  have hdvd : (M : ℤ) ∣ (h₁ - h₂) := by
    have d1 := Int.emod_add_mul_ediv h₁ (M : ℤ)
    have d2 := Int.emod_add_mul_ediv h₂ (M : ℤ)
    exact ⟨h₁ / (M : ℤ) - h₂ / (M : ℤ), by linarith⟩
  rcases hdvd with ⟨c, hc_mul⟩
  have hc0 : c = 0 := by
    by_contra hne
    have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne
    have hMZ_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hge : (M : ℤ) ≤ |h₁ - h₂| := by
      rw [hc_mul, abs_mul, abs_of_pos hMZ_pos]; nlinarith
    have hlt : |h₁ - h₂| < (M : ℤ) := by rw [abs_lt]; omega
    omega
  rw [hc0, mul_zero] at hc_mul
  omega

private lemma twistedExpSum_eq_expSum_modNat {M X r : ℕ} (hM : 0 < M)
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) (h : ℤ) :
    twistedExpSum M X χ_exc h =
      expSum M X (fun n => oddVonMangoldt n * (χ_exc (n : ZMod r)).re) (modNat M h) := by
  unfold twistedExpSum expSum
  refine sum_congr rfl fun n _ => ?_
  have hre := (ofReal_re_apply_of_quadratic hquad (n : ZMod r)).1
  rw [← hre, eChar_modNat_mul hM h (n : ℤ)]
  push_cast; ring

/-- **Unconditional Parseval Upper Bound on `twistedArchimedeanKernel`**:
for every `1 ≤ X`, `X ≤ M`, `2 * H + 1 ≤ M`, `N : ℕ`, and quadratic character `χ_exc` (`χ_exc ^ 2 = 1`),
`|twistedArchimedeanKernel M X H N χ_exc| ≤ (15 / 8) * X * log X`. -/
theorem abs_twistedArchimedeanKernel_le_parseval {M X H : ℕ}
    (hXM : X ≤ M) (hHM : 2 * H + 1 ≤ M) (N : ℕ)
    {r : ℕ} {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) :
    |twistedArchimedeanKernel M X H N χ_exc| ≤
      (15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ) := by
  have hM_pos : 0 < M := by omega
  let w_χ : ℕ → ℝ := fun n => oddVonMangoldt n * (χ_exc (n : ZMod r)).re
  let 𝒜_H : Finset ℕ := (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M)
  have h𝒜_sub : 𝒜_H ⊆ range M := by
    intro freq hfreq
    rcases mem_image.mp hfreq with ⟨h, _, rfl⟩
    exact modNat_mem_range hM_pos h
  unfold twistedArchimedeanKernel
  calc
    |((1 / (M : ℂ)) *
        ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          (twistedExpSum M X χ_exc h) ^ 2 * eChar M (-(h * (N : ℤ)))).re|
        ≤ ‖(1 / (M : ℂ)) *
            ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
              (twistedExpSum M X χ_exc h) ^ 2 * eChar M (-(h * (N : ℤ)))‖ :=
          Complex.abs_re_le_norm _
    _ ≤ (1 / (M : ℝ)) *
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖twistedExpSum M X χ_exc h‖ ^ 2 := by
          rw [norm_mul, one_div, one_div, norm_inv, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
          rw [norm_mul, norm_eChar, mul_one, norm_pow]
    _ = (1 / (M : ℝ)) * ∑ freq ∈ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2 := by
          congr 1
          dsimp only [𝒜_H]
          rw [sum_image (modNat_injOn_Icc hHM)]
          refine sum_congr rfl fun h _ => ?_
          rw [twistedExpSum_eq_expSum_modNat hM_pos hquad h]
    _ ≤ (1 / (M : ℝ)) * ∑ freq ∈ range M, ‖expSum M X w_χ freq‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg h𝒜_sub fun _ _ _ => sq_nonneg _)
            (by positivity)
    _ = ∑ n ∈ Icc 1 (X - 1), (w_χ n) ^ 2 := parseval_expSum_norm_sq hM_pos hXM w_χ
    _ ≤ ∑ n ∈ Icc 1 (X - 1), (oddVonMangoldt n) ^ 2 := by
          refine sum_le_sum fun n _ => ?_
          dsimp only [w_χ]
          rw [mul_pow]
          have hc1 : (χ_exc (n : ZMod r)).re ^ 2 ≤ 1 := by
            have habs := (ofReal_re_apply_of_quadratic hquad (n : ZMod r)).2
            calc
              (χ_exc (n : ZMod r)).re ^ 2 = |(χ_exc (n : ZMod r)).re| ^ 2 := (sq_abs _).symm
              _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ = 1 := one_pow 2
          calc
            oddVonMangoldt n ^ 2 * (χ_exc (n : ZMod r)).re ^ 2
                ≤ oddVonMangoldt n ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left hc1 (sq_nonneg _)
            _ = oddVonMangoldt n ^ 2 := mul_one _
    _ ≤ (15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ) := sum_Icc_oddVonMangoldt_sq_le X

private lemma tail_flatExpSum_norm_sq_le {M X H : ℕ}
    (hH : 1 ≤ H) (hHM : 2 * H + 1 ≤ M) :
    (1 / (M : ℝ)) *
      (∑ freq ∈ range M \ (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M),
        ‖flatExpSum M X (freq : ℤ)‖ ^ 2) ≤
      (M : ℝ) / (2 * (H : ℝ)) := by
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  let 𝒜_H : Finset ℕ := (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M)
  let mapTail : ℕ → ℕ × Bool := fun r =>
    if 2 * r ≤ M then (r, true) else (M - r, false)
  let box : Finset (ℕ × Bool) := Icc (H + 1) (M / 2) ×ˢ ({true, false} : Finset Bool)
  have hmem_box : ∀ r ∈ range M \ 𝒜_H, mapTail r ∈ box ∧
      ‖flatExpSum M X (r : ℤ)‖ ^ 2 ≤ ((M : ℝ) / (2 * ((mapTail r).1 : ℝ))) ^ 2 := by
    intro r hr
    rcases mem_sdiff.mp hr with ⟨hr_range, hr_not⟩
    rw [mem_range] at hr_range
    dsimp [mapTail]
    split_ifs with h2r
    · have hr_gt_H : H + 1 ≤ r := by
        by_contra hlt
        apply hr_not
        refine mem_image.mpr ⟨(r : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        unfold modNat
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        exact Int.toNat_natCast r
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hr_gt_H, by omega⟩, by simp⟩, ?_⟩
      dsimp only
      have hk1 : (1 : ℤ) ≤ |(r : ℤ)| := by rw [abs_of_nonneg (by omega)]; omega
      have hkM : 2 * |(r : ℤ)| ≤ (M : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
      have hfl := norm_flatExpSum_le hM_pos X hk1 hkM
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (r : ℤ))] at hfl
      exact pow_le_pow_left₀ (norm_nonneg _) hfl 2
    · set u : ℕ := M - r
      have hu_gt_H : H + 1 ≤ u := by
        by_contra hlt
        apply hr_not
        refine mem_image.mpr ⟨-(u : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        unfold modNat
        have hmod_neg : (-(u : ℤ)) % (M : ℤ) = ((M - u : ℕ) : ℤ) := by
          have heq_z : -(u : ℤ) = ((M - u : ℕ) : ℤ) + (-1 : ℤ) * (M : ℤ) := by omega
          rw [heq_z, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod_neg, Int.toNat_natCast]
        omega
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu_gt_H, by omega⟩, by simp⟩, ?_⟩
      dsimp only
      have hflat_eq : flatExpSum M X (r : ℤ) = flatExpSum M X (-(u : ℤ)) := by
        unfold flatExpSum
        refine sum_congr rfl fun n _ => ?_
        have h1 : (r : ℤ) * (n : ℤ) = (-(u : ℤ)) * (n : ℤ) + (n : ℤ) * (M : ℤ) := by
          dsimp [u]
          rw [Nat.cast_sub (by omega : r ≤ M)]
          ring
        rw [h1, eChar_add_int_mul M hM_pos]
      rw [hflat_eq]
      have hk1 : (1 : ℤ) ≤ |-(u : ℤ)| := by
        rw [abs_neg, abs_of_nonneg (by omega)]; omega
      have hkM : 2 * |-(u : ℤ)| ≤ (M : ℤ) := by
        rw [abs_neg, abs_of_nonneg (by omega)]; omega
      have hfl := norm_flatExpSum_le hM_pos X hk1 hkM
      rw [abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ (u : ℤ))] at hfl
      exact pow_le_pow_left₀ (norm_nonneg _) hfl 2
  have hinj_tail : Set.InjOn mapTail ((range M \ 𝒜_H : Finset ℕ) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < M := mem_range.mp (mem_sdiff.mp hr₁).1
    have h2 : r₂ < M := mem_range.mp (mem_sdiff.mp hr₂).1
    dsimp [mapTail] at heq
    split_ifs at heq with c1 c2 c2
    · exact (Prod.mk.inj heq).1
    · exfalso; exact Bool.noConfusion (Prod.mk.inj heq).2
    · exfalso; exact Bool.noConfusion (Prod.mk.inj heq).2
    · have := (Prod.mk.inj heq).1; omega
  have himg_sub : (range M \ 𝒜_H).image mapTail ⊆ box := by
    intro p hp
    rcases mem_image.mp hp with ⟨r, hr, rfl⟩
    exact (hmem_box r hr).1
  have hsum_box :
      ∑ r ∈ range M \ 𝒜_H, ‖flatExpSum M X (r : ℤ)‖ ^ 2 ≤
        ∑ p ∈ box, ((M : ℝ) / (2 * (p.1 : ℝ))) ^ 2 := by
    calc
      ∑ r ∈ range M \ 𝒜_H, ‖flatExpSum M X (r : ℤ)‖ ^ 2
          ≤ ∑ r ∈ range M \ 𝒜_H, ((M : ℝ) / (2 * ((mapTail r).1 : ℝ))) ^ 2 :=
            sum_le_sum fun r hr => (hmem_box r hr).2
      _ = ∑ p ∈ (range M \ 𝒜_H).image mapTail, ((M : ℝ) / (2 * (p.1 : ℝ))) ^ 2 :=
            (sum_image (f := fun p : ℕ × Bool => ((M : ℝ) / (2 * (p.1 : ℝ))) ^ 2) hinj_tail).symm
      _ ≤ ∑ p ∈ box, ((M : ℝ) / (2 * (p.1 : ℝ))) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => sq_nonneg _
  have hbox_eval :
      ∑ p ∈ box, ((M : ℝ) / (2 * (p.1 : ℝ))) ^ 2 ≤ (M : ℝ) ^ 2 / (2 * (H : ℝ)) := by
    dsimp [box]
    rw [sum_product]
    have hbool : ∀ u ∈ Icc (H + 1) (M / 2),
        ∑ _b ∈ ({true, false} : Finset Bool), ((M : ℝ) / (2 * (u : ℝ))) ^ 2 =
          ((M : ℝ) ^ 2 / 2) * (1 / ((u : ℝ) ^ 2)) := by
      intro u _
      rw [sum_pair (by decide : true ≠ false)]
      ring
    rw [sum_congr rfl hbool, ← mul_sum]
    -- Telescope `∑ u ∈ Icc (H + 1) (M / 2), 1 / u^2 ≤ 1 / H`.
    have htele : ∑ u ∈ Icc (H + 1) (M / 2), (1 / ((u : ℝ) ^ 2)) ≤ 1 / (H : ℝ) := by
      by_cases hHK : M / 2 < H + 1
      · rw [Icc_eq_empty_iff.mpr (by omega), sum_empty]; positivity
      · set L : ℕ := M / 2 - H
        have hrew : ∑ u ∈ Icc (H + 1) (M / 2), (1 / ((u : ℝ) ^ 2)) =
            ∑ j ∈ range L, (1 / (((H + 1 + j : ℕ) : ℝ) ^ 2)) := by
          refine sum_bij (fun u _ => u - (H + 1)) ?_ ?_ ?_ ?_
          · intro u hu; rcases mem_Icc.mp hu with ⟨_, _⟩; exact mem_range.mpr (by omega)
          · intro u₁ hu₁ u₂ hu₂ heq
            have := (mem_Icc.mp hu₁).1; have := (mem_Icc.mp hu₂).1; omega
          · intro j hj; rw [mem_range] at hj
            exact ⟨H + 1 + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; have := (mem_Icc.mp hu).1
            have hadd : H + 1 + (u - (H + 1)) = u := by omega
            rw [hadd]
        rw [hrew]
        have hterm : ∀ j ∈ range L,
            1 / (((H + 1 + j : ℕ) : ℝ) ^ 2) ≤
              1 / ((H + j : ℕ) : ℝ) - 1 / ((H + (j + 1) : ℕ) : ℝ) := by
          intro j _
          have ha : (0 : ℝ) < ((H + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H + j)
          have hbe : ((H + (j + 1) : ℕ) : ℝ) = ((H + j : ℕ) : ℝ) + 1 := by push_cast; ring
          have hb1 : ((H + 1 + j : ℕ) : ℝ) = ((H + j : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hbe, hb1]
          have hdiff : 1 / ((H + j : ℕ) : ℝ) - 1 / (((H + j : ℕ) : ℝ) + 1) =
              1 / (((H + j : ℕ) : ℝ) * (((H + j : ℕ) : ℝ) + 1)) := by
            field_simp [ha.ne', (by linarith : ((H + j : ℕ) : ℝ) + 1 ≠ 0)]; ring
          rw [hdiff]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
        calc
          ∑ j ∈ range L, (1 / (((H + 1 + j : ℕ) : ℝ) ^ 2))
              ≤ ∑ j ∈ range L, (1 / ((H + j : ℕ) : ℝ) - 1 / ((H + (j + 1) : ℕ) : ℝ)) :=
                sum_le_sum hterm
          _ = -(∑ j ∈ range L, (1 / ((H + (j + 1) : ℕ) : ℝ) - 1 / ((H + j : ℕ) : ℝ))) := by
                rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
          _ = 1 / (H : ℝ) - 1 / ((H + L : ℕ) : ℝ) := by
                rw [sum_range_sub (fun j : ℕ => 1 / ((H + j : ℕ) : ℝ)) L]; simp
          _ ≤ 1 / (H : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((H + L : ℕ) : ℝ) by positivity]
    calc
      ((M : ℝ) ^ 2 / 2) * ∑ u ∈ Icc (H + 1) (M / 2), (1 / ((u : ℝ) ^ 2))
          ≤ ((M : ℝ) ^ 2 / 2) * (1 / (H : ℝ)) :=
            mul_le_mul_of_nonneg_left htele (by positivity)
      _ = (M : ℝ) ^ 2 / (2 * (H : ℝ)) := by ring
  calc
    (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝒜_H, ‖flatExpSum M X (r : ℤ)‖ ^ 2
        ≤ (1 / (M : ℝ)) * ((M : ℝ) ^ 2 / (2 * (H : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_box.trans hbox_eval) (by positivity)
    _ = (M : ℝ) / (2 * (H : ℝ)) := by field_simp [hMR_pos.ne', hHR_pos.ne']

/-- **Exact Physical-Space + Cauchy–Schwarz Tail Approximation for `crossArchimedeanKernel`**:
for every `1 ≤ X`, `2 * X ≤ M`, `1 ≤ H`, `2 * H + 1 ≤ M`, `N ∈ Icc 1 X`, and quadratic character
`χ_exc` (`χ_exc ^ 2 = 1`),
`|crossArchimedeanKernel M X H N χ_exc - ∑_{n = 1}^{N - 1} oddVonMangoldt n * (χ_exc n).re| ≤
  √(M / (2 H)) * √((15 / 8) X log X)`. -/
theorem abs_crossArchimedeanKernel_sub_sum_le {M X H N : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (hH : 1 ≤ H) (hHM : 2 * H + 1 ≤ M)
    (hN : N ∈ Icc 1 X) {r : ℕ} {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) :
    |crossArchimedeanKernel M X H N χ_exc -
        ∑ n ∈ Icc 1 (N - 1), oddVonMangoldt n * (χ_exc (n : ZMod r)).re| ≤
      Real.sqrt ((M : ℝ) / (2 * (H : ℝ))) *
        Real.sqrt ((15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ)) := by
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rcases mem_Icc.mp hN with ⟨hN1, hNX⟩
  let w_χ : ℕ → ℝ := fun n => oddVonMangoldt n * (χ_exc (n : ZMod r)).re
  let 𝒜_H : Finset ℕ := (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M)
  have h𝒜_sub : 𝒜_H ⊆ range M := by
    intro freq hfreq; rcases mem_image.mp hfreq with ⟨h, _, rfl⟩; exact modNat_mem_range hM_pos h
  -- 1. Evaluate the full-spectrum cross sum `(1 / M) ∑_{freq ∈ range M} U(freq) S_{w_χ}(freq) e_M(-freq N)`.
  have hfull_cross :
      ((1 / (M : ℂ)) *
        ∑ freq ∈ range M,
          flatExpSum M X (freq : ℤ) * expSum M X w_χ freq *
            eChar M (-((freq : ℤ) * (N : ℤ)))).re =
        ∑ n ∈ Icc 1 (N - 1), w_χ n := by
    have hexpand : ∀ freq ∈ range M,
        flatExpSum M X (freq : ℤ) * expSum M X w_χ freq * eChar M (-((freq : ℤ) * (N : ℤ))) =
          ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
            (w_χ b : ℂ) * eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) := by
      intro freq _
      unfold flatExpSum expSum
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      have hmul : eChar M ((freq : ℤ) * (a : ℤ)) * ((w_χ b : ℂ) * eChar M ((freq : ℤ) * (b : ℤ))) *
          eChar M (-((freq : ℤ) * (N : ℤ))) =
          (w_χ b : ℂ) * (eChar M ((freq : ℤ) * (a : ℤ)) * eChar M ((freq : ℤ) * (b : ℤ)) *
            eChar M (-((freq : ℤ) * (N : ℤ)))) := by ring
      rw [hmul, ← eChar_add, ← eChar_add]
      congr 2; ring
    rw [sum_congr rfl hexpand, sum_comm]
    have hswap2 :
        ∑ a ∈ Icc 1 (X - 1), ∑ freq ∈ range M, ∑ b ∈ Icc 1 (X - 1),
          (w_χ b : ℂ) * eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) =
        ∑ b ∈ Icc 1 (X - 1), (w_χ b : ℂ) *
          ∑ a ∈ Icc 1 (X - 1), ∑ freq ∈ range M,
            eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) := by
      calc
        ∑ a ∈ Icc 1 (X - 1), ∑ freq ∈ range M, ∑ b ∈ Icc 1 (X - 1),
            (w_χ b : ℂ) * eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))
            = ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
                (w_χ b : ℂ) * ∑ freq ∈ range M,
                  eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) := by
              refine sum_congr rfl fun a _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
        _ = ∑ b ∈ Icc 1 (X - 1), ∑ a ∈ Icc 1 (X - 1),
              (w_χ b : ℂ) * ∑ freq ∈ range M,
                eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) := sum_comm
        _ = ∑ b ∈ Icc 1 (X - 1), (w_χ b : ℂ) *
              ∑ a ∈ Icc 1 (X - 1), ∑ freq ∈ range M,
                eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) :=
              sum_congr rfl fun b _ => (mul_sum _ _ _).symm
    rw [hswap2]
    have hinner_b : ∀ b ∈ Icc 1 (X - 1),
        ∑ a ∈ Icc 1 (X - 1), ∑ freq ∈ range M,
          eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) =
        if b ≤ N - 1 then (M : ℂ) else 0 := by
      intro b hb
      rcases mem_Icc.mp hb with ⟨hb1, hbX1⟩
      have horth : ∀ a ∈ Icc 1 (X - 1),
          ∑ freq ∈ range M, eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) =
            if a = N - b then (M : ℂ) else 0 := by
        intro a ha
        rcases mem_Icc.mp ha with ⟨ha1, haX1⟩
        have habs_lt : |(a : ℤ) + (b : ℤ) - (N : ℤ)| < (M : ℤ) := by
          rw [abs_lt]; omega
        rw [sum_range_eChar hM_pos habs_lt]
        by_cases h0 : (a : ℤ) + (b : ℤ) - (N : ℤ) = 0
        · simp only [h0, ↓reduceIte]
          have ha_eq : a = N - b := by omega
          simp only [eq_true ha_eq, ↓reduceIte]
        · simp only [eq_false h0, ↓reduceIte]
          have ha_ne : a ≠ N - b := by
            intro heq
            by_cases hbN : b ≤ N
            · omega
            · omega
          simp only [eq_false ha_ne, ↓reduceIte]
      rw [sum_congr rfl horth]
      by_cases hbN1 : b ≤ N - 1
      · simp only [eq_true hbN1, ↓reduceIte]
        have hmem : N - b ∈ Icc 1 (X - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← sum_filter]
        have hf : (Icc 1 (X - 1)).filter (fun a => a = N - b) = {N - b} := by
          ext a; simp only [mem_filter, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
        rw [hf, sum_singleton]
      · simp only [eq_false hbN1, ↓reduceIte]
        refine sum_eq_zero fun a ha => ?_
        have ha1 := (mem_Icc.mp ha).1
        have hne : a ≠ N - b := by omega
        simp [hne]
    have hprod_b : ∀ b ∈ Icc 1 (X - 1),
        (w_χ b : ℂ) *
          (∑ a ∈ Icc 1 (X - 1), ∑ freq ∈ range M,
            eChar M ((freq : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))) =
        if b ≤ N - 1 then (w_χ b : ℂ) * (M : ℂ) else 0 := by
      intro b hb; rw [hinner_b b hb]; split_ifs <;> ring
    rw [sum_congr rfl hprod_b, ← sum_filter, ← sum_mul]
    have hfiltN : (Icc 1 (X - 1)).filter (fun b => b ≤ N - 1) = Icc 1 (N - 1) := by
      ext b; simp only [mem_filter, mem_Icc]; omega
    have hMC_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hcancel : (1 / (M : ℂ)) * ((∑ b ∈ Icc 1 (N - 1), (w_χ b : ℂ)) * (M : ℂ)) =
        ((∑ b ∈ Icc 1 (N - 1), w_χ b : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      field_simp [hMC_ne]
    rw [hfiltN, hcancel, Complex.ofReal_re]
  -- 2. Rewrite `crossArchimedeanKernel` over `𝒜_H` and isolate the tail `range M \ 𝒜_H`.
  have hwin_eq :
      crossArchimedeanKernel M X H N χ_exc =
        ((1 / (M : ℂ)) *
          ∑ freq ∈ 𝒜_H,
            flatExpSum M X (freq : ℤ) * expSum M X w_χ freq *
              eChar M (-((freq : ℤ) * (N : ℤ)))).re := by
    unfold crossArchimedeanKernel
    congr 2
    dsimp only [𝒜_H]
    rw [sum_image (modNat_injOn_Icc hHM)]
    refine sum_congr rfl fun h _ => ?_
    have hflat : flatExpSum M X (modNat M h : ℤ) = flatExpSum M X h := by
      unfold flatExpSum
      exact sum_congr rfl fun n _ => eChar_modNat_mul hM_pos h (n : ℤ)
    rw [hflat, ← twistedExpSum_eq_expSum_modNat hM_pos hquad h,
      eChar_neg_modNat_mul hM_pos h (N : ℤ)]
  have hdiff :
      crossArchimedeanKernel M X H N χ_exc - ∑ n ∈ Icc 1 (N - 1), w_χ n =
        -(((1 / (M : ℂ)) *
          ∑ freq ∈ range M \ 𝒜_H,
            flatExpSum M X (freq : ℤ) * expSum M X w_χ freq *
              eChar M (-((freq : ℤ) * (N : ℤ)))).re) := by
    rw [← hfull_cross, hwin_eq]
    have hpart :
        (∑ freq ∈ range M,
          flatExpSum M X (freq : ℤ) * expSum M X w_χ freq * eChar M (-((freq : ℤ) * (N : ℤ)))) =
        (∑ freq ∈ 𝒜_H,
          flatExpSum M X (freq : ℤ) * expSum M X w_χ freq * eChar M (-((freq : ℤ) * (N : ℤ)))) +
        ∑ freq ∈ range M \ 𝒜_H,
          flatExpSum M X (freq : ℤ) * expSum M X w_χ freq * eChar M (-((freq : ℤ) * (N : ℤ))) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset h𝒜_sub]
    rw [hpart, mul_add, Complex.add_re]
    ring
  change |crossArchimedeanKernel M X H N χ_exc - ∑ n ∈ Icc 1 (N - 1), w_χ n| ≤ _
  rw [hdiff, abs_neg]
  -- 3. Bound the tail by Cauchy–Schwarz (`2 a b ≤ λ a^2 + λ⁻¹ b^2`) using `tail_flatExpSum_norm_sq_le` + Parseval.
  set U_bd : ℝ := (M : ℝ) / (2 * (H : ℝ))
  set V_bd : ℝ := (15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ)
  have hU_pos : 0 < U_bd := by dsimp [U_bd]; positivity
  have hV_nn : 0 ≤ V_bd := by
    dsimp [V_bd]
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hX)
    positivity
  have htail_U :
      (1 / (M : ℝ)) * ∑ freq ∈ range M \ 𝒜_H, ‖flatExpSum M X (freq : ℤ)‖ ^ 2 ≤ U_bd :=
    tail_flatExpSum_norm_sq_le hH hHM
  have htail_V :
      (1 / (M : ℝ)) * ∑ freq ∈ range M \ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2 ≤ V_bd := by
    calc
      (1 / (M : ℝ)) * ∑ freq ∈ range M \ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2
          ≤ (1 / (M : ℝ)) * ∑ freq ∈ range M, ‖expSum M X w_χ freq‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _)
              (by positivity)
      _ = ∑ n ∈ Icc 1 (X - 1), (w_χ n) ^ 2 :=
            parseval_expSum_norm_sq hM_pos (by omega : X ≤ M) w_χ
      _ ≤ ∑ n ∈ Icc 1 (X - 1), (oddVonMangoldt n) ^ 2 := by
            refine sum_le_sum fun n _ => ?_
            dsimp only [w_χ]; rw [mul_pow]
            have habs := (ofReal_re_apply_of_quadratic hquad (n : ZMod r)).2
            have hc1 : (χ_exc (n : ZMod r)).re ^ 2 ≤ 1 := by
              calc
                (χ_exc (n : ZMod r)).re ^ 2 = |(χ_exc (n : ZMod r)).re| ^ 2 := (sq_abs _).symm
                _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
                _ = 1 := one_pow 2
            nlinarith [sq_nonneg (oddVonMangoldt n)]
      _ ≤ V_bd := sum_Icc_oddVonMangoldt_sq_le X
  have hraw :
      |((1 / (M : ℂ)) *
        ∑ freq ∈ range M \ 𝒜_H,
          flatExpSum M X (freq : ℤ) * expSum M X w_χ freq *
            eChar M (-((freq : ℤ) * (N : ℤ)))).re| ≤
      (1 / (M : ℝ)) *
        ∑ freq ∈ range M \ 𝒜_H,
          ‖flatExpSum M X (freq : ℤ)‖ * ‖expSum M X w_χ freq‖ := by
    calc
      |((1 / (M : ℂ)) *
          ∑ freq ∈ range M \ 𝒜_H,
            flatExpSum M X (freq : ℤ) * expSum M X w_χ freq *
              eChar M (-((freq : ℤ) * (N : ℤ)))).re|
          ≤ ‖(1 / (M : ℂ)) *
              ∑ freq ∈ range M \ 𝒜_H,
                flatExpSum M X (freq : ℤ) * expSum M X w_χ freq *
                  eChar M (-((freq : ℤ) * (N : ℤ)))‖ := Complex.abs_re_le_norm _
      _ ≤ (1 / (M : ℝ)) *
            ∑ freq ∈ range M \ 𝒜_H,
              ‖flatExpSum M X (freq : ℤ)‖ * ‖expSum M X w_χ freq‖ := by
            rw [norm_mul, one_div, one_div, norm_inv, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (norm_sum_le _ _).trans (sum_le_sum fun freq _ => ?_)
            rw [norm_mul, norm_mul, norm_eChar, mul_one]
  refine hraw.trans ?_
  rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
  · -- `V_bd = 0` (`X = 1`): every `‖expSum M X w_χ freq‖ = 0`.
    rw [← hV0, Real.sqrt_zero, mul_zero]
    rw [← hV0] at htail_V
    have hsum0 : ∑ freq ∈ range M \ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ freq ∈ range M \ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have hle0 : ∑ freq ∈ range M \ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2 ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_left htail_V hMR_pos.le
        have hc : (M : ℝ) * ((1 / (M : ℝ)) * ∑ freq ∈ range M \ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2) =
            ∑ freq ∈ range M \ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2 := by
          field_simp [hMR_pos.ne']
        rwa [hc, mul_zero] at hm
      linarith
    have hall0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0
    have hprod0 : ∑ freq ∈ range M \ 𝒜_H,
        ‖flatExpSum M X (freq : ℤ)‖ * ‖expSum M X w_χ freq‖ = 0 := by
      refine sum_eq_zero fun freq hfreq => ?_
      rw [sq_eq_zero_iff.mp (hall0 freq hfreq), mul_zero]
    rw [hprod0, mul_zero]
  · -- `V_bd > 0`: AM–GM with `λ = √V_bd / √U_bd`.
    have hsU_pos : 0 < Real.sqrt U_bd := Real.sqrt_pos.mpr hU_pos
    have hsV_pos : 0 < Real.sqrt V_bd := Real.sqrt_pos.mpr hV_pos
    set lam : ℝ := Real.sqrt V_bd / Real.sqrt U_bd
    have hlam_pos : 0 < lam := div_pos hsV_pos hsU_pos
    have hpt_amgm : ∀ freq ∈ range M \ 𝒜_H,
        ‖flatExpSum M X (freq : ℤ)‖ * ‖expSum M X w_χ freq‖ ≤
          (lam / 2) * ‖flatExpSum M X (freq : ℤ)‖ ^ 2 +
            (1 / (2 * lam)) * ‖expSum M X w_χ freq‖ ^ 2 := by
      intro freq _
      set a := ‖flatExpSum M X (freq : ℤ)‖
      set b := ‖expSum M X w_χ freq‖
      have hsq : 0 ≤ (lam * a - b) ^ 2 := sq_nonneg _
      have hid : (lam / 2) * a ^ 2 + (1 / (2 * lam)) * b ^ 2 - a * b =
          (1 / (2 * lam)) * (lam * a - b) ^ 2 := by
        field_simp [hlam_pos.ne']; ring
      have hnn : 0 ≤ (1 / (2 * lam)) * (lam * a - b) ^ 2 := by positivity
      linarith
    calc
      (1 / (M : ℝ)) *
          ∑ freq ∈ range M \ 𝒜_H, ‖flatExpSum M X (freq : ℤ)‖ * ‖expSum M X w_χ freq‖
          ≤ (1 / (M : ℝ)) *
              ∑ freq ∈ range M \ 𝒜_H,
                ((lam / 2) * ‖flatExpSum M X (freq : ℤ)‖ ^ 2 +
                  (1 / (2 * lam)) * ‖expSum M X w_χ freq‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hpt_amgm) (by positivity)
      _ = (lam / 2) * ((1 / (M : ℝ)) * ∑ freq ∈ range M \ 𝒜_H, ‖flatExpSum M X (freq : ℤ)‖ ^ 2) +
            (1 / (2 * lam)) * ((1 / (M : ℝ)) * ∑ freq ∈ range M \ 𝒜_H, ‖expSum M X w_χ freq‖ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
            ring
      _ ≤ (lam / 2) * U_bd + (1 / (2 * lam)) * V_bd :=
            add_le_add (mul_le_mul_of_nonneg_left htail_U (by positivity))
              (mul_le_mul_of_nonneg_left htail_V (by positivity))
      _ = Real.sqrt U_bd * Real.sqrt V_bd := by
            set sU : ℝ := Real.sqrt U_bd
            set sV : ℝ := Real.sqrt V_bd
            have hU_eq : U_bd = sU * sU := (Real.mul_self_sqrt hU_pos.le).symm
            have hV_eq : V_bd = sV * sV := (Real.mul_self_sqrt hV_pos.le).symm
            change ((sV / sU) / 2) * U_bd + (1 / (2 * (sV / sU))) * V_bd = sU * sV
            rw [hU_eq, hV_eq]
            field_simp [hsU_pos.ne', hsV_pos.ne']
            ring

/-- Both exceptional terms in the three-term major-arc formula vanish identically whenever the
cutoff `Q_*` is strictly below the exceptional conductor `r` (`Q_* < r`). -/
theorem coprimeCutoffSingularSeries_eq_zero_of_lt {Q_star r : ℕ}
    (hlt : Q_star < r) (N : ℕ) :
    coprimeCutoffSingularSeries Q_star r N = 0 := by
  unfold coprimeCutoffSingularSeries
  have hdiv0 : Q_star / r = 0 := Nat.div_eq_of_lt hlt
  rw [hdiv0]
  have hemp : Icc 1 0 = ∅ := by decide
  rw [hemp, filter_empty, filter_empty, sum_empty]

private lemma abs_ramanujanSum_eq_prod_primeFactors_of_squarefree {r : ℕ}
    (hsq : Squarefree r) (N : ℕ) :
    |ramanujanSum r N| = ∏ p ∈ r.primeFactors, |ramanujanSum p N| := by
  have hprod : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
  conv_lhs => rw [← hprod]
  have hpr : ∀ p ∈ r.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  revert hpr
  generalize r.primeFactors = S
  intro hpr
  induction S using Finset.induction_on with
  | empty => simp [ramanujanSum_one]
  | @insert p T hpT ih =>
    have hp : Nat.Prime p := hpr p (mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hpr q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hT q hq)).mpr fun heq => hpT (heq ▸ hq)
    rw [prod_insert hpT, prod_insert hpT, ramanujanSum_mul_of_coprime hcop, abs_mul, ih hT]

private lemma totient_eq_prod_primeFactors_sqfree {r : ℕ} (hsq : Squarefree r) :
    r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
  have hprod : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
  conv_lhs => rw [← hprod]
  have hpr : ∀ p ∈ r.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  revert hpr
  generalize r.primeFactors = S
  intro hpr
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hp : Nat.Prime p := hpr p (mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hpr q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hT q hq)).mpr fun heq => hpT (heq ▸ hq)
    rw [prod_insert hpT, prod_insert hpT, Nat.totient_mul hcop, Nat.totient_prime hp, ih hT]

/-- **Singular-Series Domination for `exceptionalDiagLocalFactor` at Even Targets**:
for every squarefree odd conductor `r ≠ 0`, quadratic character `χ_exc` (`χ_exc ^ 2 = 1`), and
`m : ℕ`,
`|exceptionalDiagLocalFactor χ_exc (2 * m)| ≤ truncatedSingularSeries r (2 * m)`. -/
theorem abs_exceptionalDiagLocalFactor_two_mul_le_of_squarefree {r : ℕ}
    (hr_ne : r ≠ 0) (hsq : Squarefree r) (hodd : ¬ 2 ∣ r)
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) (m : ℕ) :
    |exceptionalDiagLocalFactor χ_exc (2 * m)| ≤
      truncatedSingularSeries r (2 * m) := by
  have habs_chi : |(χ_exc (-1 : ZMod r)).re| ≤ 1 :=
    (ofReal_re_apply_of_quadratic hquad (-1 : ZMod r)).2
  have hlhs_le :
      |exceptionalDiagLocalFactor χ_exc (2 * m)| ≤
        (r : ℝ) * |ramanujanSum r (2 * m)| / ((r.totient : ℝ) ^ 2) := by
    unfold exceptionalDiagLocalFactor
    rw [abs_mul, abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)),
      abs_of_nonneg (sq_nonneg (r.totient : ℝ))]
    calc
      |(χ_exc (-1 : ZMod r)).re| * ((r : ℝ) * |ramanujanSum r (2 * m)| / ((r.totient : ℝ) ^ 2))
          ≤ 1 * ((r : ℝ) * |ramanujanSum r (2 * m)| / ((r.totient : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right habs_chi (by positivity)
      _ = (r : ℝ) * |ramanujanSum r (2 * m)| / ((r.totient : ℝ) ^ 2) := one_mul _
  have hprod_lhs :
      (r : ℝ) * |ramanujanSum r (2 * m)| / ((r.totient : ℝ) ^ 2) =
        ∏ p ∈ r.primeFactors,
          ((p : ℝ) * |ramanujanSum p (2 * m)| / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
    have hr_cast : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod]
    have hram_cast : |ramanujanSum r (2 * m)| = ∏ p ∈ r.primeFactors, |ramanujanSum p (2 * m)| :=
      abs_ramanujanSum_eq_prod_primeFactors_of_squarefree hsq (2 * m)
    have htot_cast : ((r.totient : ℝ) ^ 2) =
        ∏ p ∈ r.primeFactors, (((p - 1 : ℕ) : ℝ) ^ 2) := by
      rw [totient_eq_prod_primeFactors_sqfree hsq, Nat.cast_prod, ← Finset.prod_pow]
    rw [hr_cast, hram_cast, htot_cast, ← Finset.prod_mul_distrib, Finset.prod_div_distrib]
  rw [hprod_lhs] at hlhs_le
  rw [truncatedSingularSeries_eq_euler_prod hr_ne (2 * m)]
  have hfac : ∀ p ∈ r.primeFactors,
      0 ≤ (p : ℝ) * |ramanujanSum p (2 * m)| / (((p - 1 : ℕ) : ℝ) ^ 2) ∧
        (p : ℝ) * |ramanujanSum p (2 * m)| / (((p - 1 : ℕ) : ℝ) ^ 2) ≤
          1 + ramanujanSum p (2 * m) / (((p - 1 : ℕ) : ℝ) ^ 2) := by
    intro p hp
    refine ⟨by positivity, ?_⟩
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h2 => hodd (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    set u : ℝ := ((p - 1 : ℕ) : ℝ)
    have hu2 : 2 ≤ u := by dsimp [u]; exact_mod_cast (by omega : 2 ≤ p - 1)
    have hu_pos : 0 < u := by linarith
    have hp_eq : (p : ℝ) = u + 1 := by
      dsimp [u]; rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
    rw [ramanujanSum_prime hpr (2 * m)]
    by_cases hd : p ∣ 2 * m
    · simp only [eq_true hd, ↓reduceIte]
      change (p : ℝ) * |u| / u ^ 2 ≤ 1 + u / u ^ 2
      rw [abs_of_pos hu_pos, hp_eq]
      have heq : (u + 1) * u / u ^ 2 = 1 + u / u ^ 2 := by field_simp [hu_pos.ne']
      linarith
    · simp only [eq_false hd, ↓reduceIte]
      change (p : ℝ) * |(-1 : ℝ)| / u ^ 2 ≤ 1 + (-1 : ℝ) / u ^ 2
      rw [abs_neg, abs_one, mul_one, hp_eq]
      have hdiff : 1 + (-1 : ℝ) / u ^ 2 - (u + 1) / u ^ 2 = (u ^ 2 - u - 2) / u ^ 2 := by
        field_simp [hu_pos.ne']; ring
      have hnn : 0 ≤ (u ^ 2 - u - 2) / u ^ 2 :=
        div_nonneg (by nlinarith) (sq_nonneg u)
      linarith
  have hprod_mono : ∀ (S : Finset ℕ),
      (∀ p ∈ S,
        0 ≤ (p : ℝ) * |ramanujanSum p (2 * m)| / (((p - 1 : ℕ) : ℝ) ^ 2) ∧
          (p : ℝ) * |ramanujanSum p (2 * m)| / (((p - 1 : ℕ) : ℝ) ^ 2) ≤
            1 + ramanujanSum p (2 * m) / (((p - 1 : ℕ) : ℝ) ^ 2)) →
      0 ≤ ∏ p ∈ S, ((p : ℝ) * |ramanujanSum p (2 * m)| / (((p - 1 : ℕ) : ℝ) ^ 2)) ∧
        ∏ p ∈ S, ((p : ℝ) * |ramanujanSum p (2 * m)| / (((p - 1 : ℕ) : ℝ) ^ 2)) ≤
          ∏ p ∈ S, (1 + ramanujanSum p (2 * m) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert q T hqT ih =>
      intro hST
      have hq := hST q (mem_insert_self q T)
      have hT := ih (fun p hp => hST p (mem_insert_of_mem hp))
      rw [prod_insert hqT, prod_insert hqT]
      exact ⟨mul_nonneg hq.1 hT.1, mul_le_mul hq.2 hT.2 hT.1 (hq.1.trans hq.2)⟩
  exact hlhs_le.trans (hprod_mono r.primeFactors hfac).2

/-! ## 2. Factorial-Grid Linear Perturbation & Re-Derived Exceptional-Character Error Budget -/

/-- **Linear Factorial-Grid Major-Arc Approximation Retaining the Exceptional Real Character**:
on the canonical factorial grid `Q₀ = Q_*!`, `M = 2 Q₀ X`, `H = 4 Q_* Q₀` (`10 ≤ X`, `2 ≤ Q_*`,
`5 * Q_*^3 ≤ X`), both `X` and `Q₀ = Q_*!` cancel out of `abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_le`,
yielding the purely linear bound `400 * Q_*^5 * (1 + log X + E₁ + E_ne)` governed solely by
`E₁` ($q = 1$ Chebyshev error) and `E_ne` (`nonExceptionalOddAPDiscrepancy`). -/
theorem abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_factorial_le
    {X Q_star N : ℕ} (hX : 10 ≤ X) (hQs : 2 ≤ Q_star) (hQs_cube : 5 * Q_star ^ 3 ≤ X)
    {r : ℕ} [NeZero r] {χ_exc : DirichletCharacter ℂ r}
    (hχ : χ_exc.IsPrimitive) (hquad : χ_exc ^ 2 = 1)
    {E₁ E_ne : ℝ} (hE₁ : 0 ≤ E₁) (hE_ne : 0 ≤ E_ne)
    (hPNT₁ : ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t 1 0 - (t : ℝ)| ≤ E₁)
    (hAP_ne : ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤ E_ne) :
    let Q₀ : ℕ := Nat.factorial Q_star
    let M : ℕ := 2 * Q₀ * X
    let H : ℕ := 4 * Q_star * Q₀
    let ℒ : ℝ := 1 + Real.log (X : ℝ)
    |arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N -
        (cutoffSingularSeries Q_star N * archimedeanKernelIntegral M X H N +
          2 * exceptionalCrossLocalFactor χ_exc N *
            coprimeCutoffSingularSeries Q_star r N * crossArchimedeanKernel M X H N χ_exc +
          exceptionalDiagLocalFactor χ_exc N *
            coprimeCutoffSingularSeries Q_star r N * twistedArchimedeanKernel M X H N χ_exc)| ≤
      400 * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne) := by
  set Q₀ : ℕ := Nat.factorial Q_star
  set M : ℕ := 2 * Q₀ * X
  set H : ℕ := 4 * Q_star * Q₀
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hQ₀R_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr hQ₀_pos
  have hXR_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQs1 : (1 : ℝ) ≤ (Q_star : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hQ₀_pos) (by omega)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hℒ_ge1 : 1 ≤ ℒ := by
    dsimp [ℒ]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
  have hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hqQs⟩
    exact dvd_trans (Nat.dvd_factorial hq1 hqQs) ⟨2 * X, by dsimp [M]; ring⟩
  have hsep : Q_star ^ 2 * (2 * H + 1) ≤ M := by
    dsimp [H, M]
    have h1 : Q_star ^ 2 ≤ Q_star ^ 3 * Q₀ := by
      have ha : Q_star ^ 2 * 1 ≤ Q_star ^ 2 * Q_star :=
        Nat.mul_le_mul_left (Q_star ^ 2) (by omega)
      have hb : Q_star ^ 3 * 1 ≤ Q_star ^ 3 * Q₀ :=
        Nat.mul_le_mul_left (Q_star ^ 3) hQ₀_pos
      have hc : Q_star ^ 2 * Q_star = Q_star ^ 3 := by ring
      omega
    have h3 : 9 * (Q_star ^ 3 * Q₀) ≤ 2 * Q₀ * (5 * Q_star ^ 3) := by
      linarith [show 2 * Q₀ * (5 * Q_star ^ 3) = 10 * (Q_star ^ 3 * Q₀) by ring,
        Nat.mul_le_mul_right (Q_star ^ 3 * Q₀) (by decide : 9 ≤ 10)]
    have h4 : 2 * Q₀ * (5 * Q_star ^ 3) ≤ 2 * Q₀ * X :=
      Nat.mul_le_mul_left (2 * Q₀) hQs_cube
    nlinarith
  have hbase := abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_le
    (X := X) (N := N) (by omega : 1 ≤ Q_star) hdvdM hsep hχ hquad
  -- 1. Bound `((X - 1) + 2 * ∑ oddVonMangoldt) / M ≤ 5 / (2 * Q₀)`.
  have hpref :
      (((X - 1 : ℕ) : ℝ) + 2 * (∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n)) / (M : ℝ) ≤
        5 / (2 * (Q₀ : ℝ)) := by
    have hsum_le : ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n ≤ (15 / 8 : ℝ) * (X : ℝ) := by
      rw [sum_Icc_oddVonMangoldt_eq_psi_sub]
      have h1 := chebyshev_psi_nat_le_fifteen_eighths (X - 1)
      have h2 : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.sub_le X 1)
      have h3 : 0 ≤ (Nat.log 2 (X - 1) : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      linarith
    have hX1_le : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.sub_le X 1)
    have hnum : ((X - 1 : ℕ) : ℝ) + 2 * (∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n) ≤
        5 * (X : ℝ) := by linarith
    calc
      (((X - 1 : ℕ) : ℝ) + 2 * (∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n)) / (M : ℝ)
          ≤ (5 * (X : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right hnum hMR_pos.le
      _ = 5 / (2 * (Q₀ : ℝ)) := by
          dsimp [M]; push_cast; field_simp [hXR_pos.ne', hQ₀R_pos.ne']
  -- 2. Bound each triple error by `17 * Q_*^2 * (ℒ + E₁ + E_ne)`.
  have hpt_triple : ∀ t ∈ fareyMajorArcTriples Q_star H,
      ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
          exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖ ≤
        17 * ((Q_star : ℝ) ^ 2) * (ℒ + E₁ + E_ne) := by
    rintro ⟨q, a, h⟩ ht
    rcases mem_fareyMajorArcTriples.mp ht with ⟨hq_I, ha_mem, hh_mem⟩
    dsimp only at hq_I ha_mem hh_mem ⊢
    rcases mem_Icc.mp hq_I with ⟨hq1, hq_le⟩
    have hcop_a : q.Coprime a := (mem_filter.mp ha_mem).2
    have herr := norm_expSum_sub_exceptionalMajorArcLocalModel_le hM_pos
      (lt_of_lt_of_le zero_lt_one hq1) (hdvdM q hq_I) hcop_a h hquad hE₁ hE_ne
      hPNT₁ (hAP_ne q hq_I)
    have hpf_le : ((q.primeFactors.erase 2).card : ℝ) ≤ (Q_star : ℝ) := by
      have hsub : q.primeFactors.erase 2 ⊆ Icc 1 Q_star := by
        intro p hp
        have hp_mem := mem_of_mem_erase hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_mem).one_le,
          (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_primeFactors hp_mem)).trans hq_le⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact_mod_cast hc
    have hlogX1_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    have hlogX1_le : Real.log ((X - 1 : ℕ) : ℝ) ≤ ℒ := by
      have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < X - 1))
        (Nat.cast_le.mpr (Nat.sub_le X 1))
      dsimp [ℒ]; linarith
    have hram_term :
        3 * ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) ≤
          3 * ((Q_star : ℝ) ^ 2) * ℒ := by
      have hQs_sq : (Q_star : ℝ) ≤ (Q_star : ℝ) ^ 2 := by nlinarith
      have h1 : ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) ≤
          (Q_star : ℝ) * ℒ := mul_le_mul hpf_le hlogX1_le hlogX1_nn hQsR_pos.le
      nlinarith
    have htot_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) :=
      Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1)
    have htot_le : (q.totient : ℝ) ≤ (Q_star : ℝ) :=
      Nat.cast_le.mpr ((Nat.totient_le q).trans hq_le)
    have hap_factor :
        (q.totient : ℝ) * E_ne + E₁ / (q.totient : ℝ) ≤ (Q_star : ℝ) * (E₁ + E_ne) := by
      have h1 : (q.totient : ℝ) * E_ne ≤ (Q_star : ℝ) * E_ne :=
        mul_le_mul_of_nonneg_right htot_le hE_ne
      have h2 : E₁ / (q.totient : ℝ) ≤ E₁ := div_le_self hE₁ htot_ge1
      have h3 : E₁ ≤ (Q_star : ℝ) * E₁ := by nlinarith
      linarith
    have habs_h : ((|h| : ℤ) : ℝ) ≤ (H : ℝ) := by
      rcases mem_Icc.mp hh_mem with ⟨hl, hu⟩
      have habsZ : |h| ≤ (H : ℤ) := abs_le.mpr ⟨hl, hu⟩
      exact_mod_cast habsZ
    have hw_arch :
        1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ) ≤
          17 * (Q_star : ℝ) := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hX1_le : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.sub_le X 1)
      have hnum : 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) ≤
          8 * (H : ℝ) * (X : ℝ) := by
        have h1 : 2 * Real.pi * ((|h| : ℤ) : ℝ) ≤ 8 * (H : ℝ) :=
          mul_le_mul (by linarith) habs_h (by exact_mod_cast abs_nonneg h) (by norm_num)
        exact (mul_le_mul h1 hX1_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
      have hdiv := div_le_div_of_nonneg_right hnum hMR_pos.le
      have hcancel : 8 * (H : ℝ) * (X : ℝ) / (M : ℝ) = 16 * (Q_star : ℝ) := by
        dsimp [H, M]; push_cast; field_simp [hXR_pos.ne', hQ₀R_pos.ne']; ring
      linarith
    have hprod_ap :
        ((q.totient : ℝ) * E_ne + E₁ / (q.totient : ℝ)) *
            (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ)) ≤
          17 * ((Q_star : ℝ) ^ 2) * (E₁ + E_ne) := by
      have hw_nn : 0 ≤ 1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ) := by
        have h0 : (0 : ℝ) ≤ ((|h| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg h
        positivity
      have hm := mul_le_mul hap_factor hw_arch hw_nn (by positivity)
      exact hm.trans_eq (by ring)
    have hcomb :
        3 * ((Q_star : ℝ) ^ 2) * ℒ + 17 * ((Q_star : ℝ) ^ 2) * (E₁ + E_ne) ≤
          17 * ((Q_star : ℝ) ^ 2) * (ℒ + E₁ + E_ne) := by
      have : 0 ≤ ((Q_star : ℝ) ^ 2) * ℒ := by positivity
      linarith
    exact herr.trans ((add_le_add hram_term hprod_ap).trans hcomb)
  -- 3. Bound `(fareyMajorArcTriples Q_star H).card ≤ 9 * Q_*^3 * Q₀`.
  have hcard_triples :
      ((fareyMajorArcTriples Q_star H).card : ℝ) ≤ 9 * ((Q_star : ℝ) ^ 3) * (Q₀ : ℝ) := by
    have hnat : (fareyMajorArcTriples Q_star H).card ≤ 9 * Q_star ^ 3 * Q₀ := by
      unfold fareyMajorArcTriples
      refine (card_biUnion_le).trans ?_
      have hq_card : ∀ q ∈ Icc 1 Q_star,
          (((range q).filter q.Coprime).biUnion fun a =>
            (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)).card ≤
            9 * Q_star ^ 2 * Q₀ := by
        intro q hq
        have hq_le := (mem_Icc.mp hq).2
        refine (card_biUnion_le).trans ?_
        have ha_card : ∀ a ∈ (range q).filter q.Coprime,
            ((Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)).card ≤ 2 * H + 1 := by
          intro a _
          refine card_image_le.trans ?_
          rw [Int.card_Icc]
          omega
        calc
          ∑ a ∈ (range q).filter q.Coprime,
              ((Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)).card
              ≤ ∑ _a ∈ (range q).filter q.Coprime, (2 * H + 1) := sum_le_sum ha_card
          _ = q.totient * (2 * H + 1) := by
                rw [sum_const, smul_eq_mul, ← Nat.totient_eq_card_coprime]
          _ ≤ Q_star * (9 * Q_star * Q₀) := by
                refine Nat.mul_le_mul ((Nat.totient_le q).trans hq_le) ?_
                dsimp [H]
                have h1 : 1 ≤ Q_star * Q₀ := Nat.mul_pos (by omega) hQ₀_pos
                linarith [show 2 * (4 * Q_star * Q₀) = 8 * (Q_star * Q₀) by ring,
                  show 9 * Q_star * Q₀ = 9 * (Q_star * Q₀) by ring]
          _ = 9 * Q_star ^ 2 * Q₀ := by ring
      calc
        ∑ q ∈ Icc 1 Q_star,
            (((range q).filter q.Coprime).biUnion fun a =>
              (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)).card
            ≤ ∑ _q ∈ Icc 1 Q_star, (9 * Q_star ^ 2 * Q₀) := sum_le_sum hq_card
        _ = 9 * Q_star ^ 3 * Q₀ := by
              rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring
    exact_mod_cast hnat
  have hsum_triples :
      ∑ t ∈ fareyMajorArcTriples Q_star H,
        ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
          exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖ ≤
      (9 * ((Q_star : ℝ) ^ 3) * (Q₀ : ℝ)) * (17 * ((Q_star : ℝ) ^ 2) * (ℒ + E₁ + E_ne)) := by
    calc
      ∑ t ∈ fareyMajorArcTriples Q_star H,
          ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
            exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖
          ≤ ∑ _t ∈ fareyMajorArcTriples Q_star H,
              (17 * ((Q_star : ℝ) ^ 2) * (ℒ + E₁ + E_ne)) := sum_le_sum hpt_triple
      _ = ((fareyMajorArcTriples Q_star H).card : ℝ) *
            (17 * ((Q_star : ℝ) ^ 2) * (ℒ + E₁ + E_ne)) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (9 * ((Q_star : ℝ) ^ 3) * (Q₀ : ℝ)) *
            (17 * ((Q_star : ℝ) ^ 2) * (ℒ + E₁ + E_ne)) :=
            mul_le_mul_of_nonneg_right hcard_triples (by positivity)
  refine hbase.trans ?_
  calc
    (((X - 1 : ℕ) : ℝ) + 2 * (∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n)) / (M : ℝ) *
        (∑ t ∈ fareyMajorArcTriples Q_star H,
          ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
            exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖)
        ≤ (5 / (2 * (Q₀ : ℝ))) *
            ((9 * ((Q_star : ℝ) ^ 3) * (Q₀ : ℝ)) *
              (17 * ((Q_star : ℝ) ^ 2) * (ℒ + E₁ + E_ne))) :=
          mul_le_mul hpref hsum_triples
            (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = (765 / 2 : ℝ) * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne) := by
          field_simp [hQ₀R_pos.ne']; ring
    _ ≤ 400 * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne) := by
          have : 0 ≤ ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne) := by positivity
          linarith

private lemma card_dyadicGoldbachFailures_le_of_fareyMajorArc_margin
    {X Q_star M H : ℕ} {μ_net : ℝ}
    (hX : 2048 ≤ X) (hQs : 2 ≤ Q_star) (hM_pos : 0 < M) (h2X_le_M : 2 * X ≤ M)
    (hQs_sq : Q_star ^ 2 ≤ X) (hcover : M ≤ (H + 1) * (X / Q_star))
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M) (hμ_pos : 0 < μ_net)
    (hmaj : ∀ N ∈ Ioc (X / 2) X, 6 ≤ N → Even N →
      μ_net + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N) :
    ((dyadicGoldbachFailures X).card : ℝ) / (X : ℝ) ≤
      90100 * ((X : ℝ) / μ_net) ^ 2 * (1 + Real.log (X : ℝ)) ^ 9 *
        (1 / (Q_star : ℝ) + 1 / (eighthRootReal (X : ℝ)) ^ 2) := by
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hXR_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Minor-arc dispersion with net margin `μ_net > 0`.
  set B : ℝ := 155 * (X : ℝ) * ℒ ^ 4 *
    (1 / Real.sqrt (Q_star : ℝ) + 1 / eighthRootReal (X : ℝ))
  have hfail := card_dyadicGoldbachFailures_mul_sq_le_minorArc_l4
    (by omega : 1 ≤ X) h2X_le_M (fareyMajorArcs_subset_range hM_pos) hμ_pos.le hmaj
  have hsup_sq : ∀ freq ∈ range M \ fareyMajorArcs M Q_star H,
      ‖expSum M X oddVonMangoldt freq‖ ^ 2 ≤ B ^ 2 := by
    intro freq hfreq
    have hle := norm_expSum_oddVonMangoldt_le_on_fareyMinorArcs hM_pos (by omega : 2 ≤ X)
      (by omega : 1 ≤ Q_star) hQs_sq hcover hdvdM hfreq
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hl4 := minorArc_l4_le_sup_mul_sum_sq hM_pos (by omega : X ≤ M)
    oddVonMangoldt (fareyMajorArcs M Q_star H) (sq_nonneg B) hsup_sq
  have hl2 := sum_Icc_oddVonMangoldt_sq_le X
  have hlog_le_ℒ : Real.log (X : ℝ) ≤ ℒ := by dsimp [ℒ]; linarith
  have hcomb1 : ((dyadicGoldbachFailures X).card : ℝ) * μ_net ^ 2 ≤
      (15 / 8 : ℝ) * B ^ 2 * (X : ℝ) * ℒ := by
    have hm1 : (15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ) ≤ (15 / 8 : ℝ) * (X : ℝ) * ℒ :=
      mul_le_mul_of_nonneg_left hlog_le_ℒ (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left (hl2.trans hm1) (sq_nonneg B)
    linarith
  set y : ℝ := eighthRootReal (X : ℝ)
  have hy_pos : 0 < y :=
    lt_of_lt_of_le zero_lt_one (one_le_eighthRootReal (Nat.one_le_cast.mpr (by omega)))
  have hB_sq_le :
      B ^ 2 ≤ 48050 * (X : ℝ) ^ 2 * ℒ ^ 8 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
    have hcs2 : (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 ≤
        2 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
      have hdiff_sq : 0 ≤ (1 / Real.sqrt (Q_star : ℝ) - 1 / y) ^ 2 := sq_nonneg _
      have hsq1 : (1 / Real.sqrt (Q_star : ℝ)) ^ 2 = 1 / (Q_star : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hQsR_pos.le]
      have hsq2 : (1 / y) ^ 2 = 1 / y ^ 2 := by rw [div_pow, one_pow]
      linarith [show (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 +
          (1 / Real.sqrt (Q_star : ℝ) - 1 / y) ^ 2 =
        2 * ((1 / Real.sqrt (Q_star : ℝ)) ^ 2 + (1 / y) ^ 2) by ring]
    have hB_expand : B ^ 2 = (155 ^ 2 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 8 *
        (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 := by
      dsimp [B]; ring
    rw [hB_expand]
    have hm := mul_le_mul_of_nonneg_left hcs2
      (by positivity : (0 : ℝ) ≤ (155 ^ 2 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 8)
    exact hm.trans_eq (by ring)
  have hℒ_nn : 0 ≤ ℒ := by
    dsimp [ℒ]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
  have hmul_B := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB_sq_le (by positivity : (0 : ℝ) ≤ 15 / 8))
    (by positivity : (0 : ℝ) ≤ (X : ℝ) * ℒ)
  have h90100 :
      ((dyadicGoldbachFailures X).card : ℝ) * μ_net ^ 2 ≤
        90100 * (X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
    have hcomb1' : ((dyadicGoldbachFailures X).card : ℝ) * μ_net ^ 2 ≤
        ((15 / 8 : ℝ) * B ^ 2) * ((X : ℝ) * ℒ) := by linarith
    have hcoef : (15 / 8 : ℝ) * 48050 ≤ 90100 := by norm_num
    have hcommon_nn : 0 ≤ (X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) :=
      mul_nonneg (mul_nonneg (pow_nonneg hXR_pos.le 3) (pow_nonneg hℒ_nn 9))
        (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg Q_star))
          (div_nonneg zero_le_one (sq_nonneg y)))
    have hm := mul_le_mul_of_nonneg_right hcoef hcommon_nn
    have hrew : ((15 / 8 : ℝ) * (48050 * (X : ℝ) ^ 2 * ℒ ^ 8 *
        (1 / (Q_star : ℝ) + 1 / y ^ 2))) * ((X : ℝ) * ℒ) =
        ((15 / 8 : ℝ) * 48050) * ((X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2)) := by
      ring
    have hrhs_eq : (90100 : ℝ) * ((X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2)) =
        90100 * (X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by ring
    exact hcomb1'.trans (hmul_B.trans ((le_of_eq hrew).trans (hm.trans_eq hrhs_eq)))
  rw [div_le_iff₀ hXR_pos]
  have hμ_sq_pos : 0 < μ_net ^ 2 := sq_pos_of_pos hμ_pos
  have hdiv_μ := (le_div_iff₀ hμ_sq_pos).mpr h90100
  calc
    ((dyadicGoldbachFailures X).card : ℝ)
        ≤ (90100 * (X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2)) / μ_net ^ 2 := hdiv_μ
    _ = 90100 * ((X : ℝ) / μ_net) ^ 2 * ℒ ^ 9 *
          (1 / (Q_star : ℝ) + 1 / y ^ 2) * (X : ℝ) := by
          field_simp [hμ_pos.ne']

/-- **Re-Derived Dyadic Exceptional-Set Theorem Retaining the Exceptional Real Quadratic Character**
(counterpart of `VaughanIdentityAndMinorArcBound.card_dyadicGoldbachFailures_le_of_fareyAP`):
replaces uniform AP bounds across all characters by `E₁` ($q = 1$) and `E_ne`
(`nonExceptionalOddAPDiscrepancy`, excluding `χ_exc`), while explicitly tracking the exceptional
major-arc margin reduction `Δ_exc` and remaining net positive margin `μ_net > 0`:
`μ_net + Δ_exc + 8 √X (1 + log X)^2 + 400 Q_*^5 (1 + log X + E₁ + E_ne) ≤ X / 4` implies
`(dyadicGoldbachFailures X).card / X ≤
  90100 * (X / μ_net)^2 * (1 + log X)^9 * (1 / Q_* + 1 / (eighthRootReal X)^2)`. -/
theorem card_dyadicGoldbachFailures_le_of_exceptionalFareyAP {X Q_star : ℕ}
    (hX : 2048 ≤ X) (hQs : 2 ≤ Q_star) (hQs_cube : 5 * Q_star ^ 3 ≤ X)
    {r : ℕ} [NeZero r] {χ_exc : DirichletCharacter ℂ r}
    (hχ : χ_exc.IsPrimitive) (hquad : χ_exc ^ 2 = 1)
    {E₁ E_ne Δ_exc μ_net : ℝ}
    (hE₁ : 0 ≤ E₁) (hE_ne : 0 ≤ E_ne) (hμ_pos : 0 < μ_net)
    (hPNT₁ : ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t 1 0 - (t : ℝ)| ≤ E₁)
    (hAP_ne : ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤ E_ne)
    (hexc_margin :
      let Q₀ : ℕ := Nat.factorial Q_star
      let M : ℕ := 2 * Q₀ * X
      let H : ℕ := 4 * Q_star * Q₀
      ∀ m : ℕ, 2 * m ∈ Ioc (X / 2) X →
        -Δ_exc ≤
          2 * exceptionalCrossLocalFactor χ_exc (2 * m) *
            coprimeCutoffSingularSeries Q_star r (2 * m) *
              crossArchimedeanKernel M X H (2 * m) χ_exc +
          exceptionalDiagLocalFactor χ_exc (2 * m) *
            coprimeCutoffSingularSeries Q_star r (2 * m) *
              twistedArchimedeanKernel M X H (2 * m) χ_exc)
    (hbudget :
      let ℒ : ℝ := 1 + Real.log (X : ℝ)
      μ_net + Δ_exc + 8 * Real.sqrt (X : ℝ) * ℒ ^ 2 +
        400 * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne) ≤
      (X : ℝ) / 4) :
    ((dyadicGoldbachFailures X).card : ℝ) / (X : ℝ) ≤
      90100 * ((X : ℝ) / μ_net) ^ 2 * (1 + Real.log (X : ℝ)) ^ 9 *
        (1 / (Q_star : ℝ) + 1 / (eighthRootReal (X : ℝ)) ^ 2) := by
  set Q₀ : ℕ := Nat.factorial Q_star
  set M : ℕ := 2 * Q₀ * X
  set H : ℕ := 4 * Q_star * Q₀
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hQ₀R_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr hQ₀_pos
  have hXR_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hQ₀_pos) (by omega)
  have h2X_le_M : 2 * X ≤ M := by
    dsimp [M]; exact Nat.mul_le_mul_right X (by have := Nat.mul_le_mul_left 2 hQ₀_pos; omega)
  have hH_pos : 1 ≤ H := by dsimp [H]; exact Nat.mul_pos (by omega) hQ₀_pos
  have hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hqQs⟩
    exact dvd_trans (Nat.dvd_factorial hq1 hqQs) ⟨2 * X, by dsimp [M]; ring⟩
  have hsep : Q_star ^ 2 * (2 * H + 1) ≤ M := by
    dsimp [H, M]
    have h1 : Q_star ^ 2 ≤ Q_star ^ 3 * Q₀ := by
      have ha := Nat.mul_le_mul_left (Q_star ^ 2) (by omega : 1 ≤ Q_star)
      have hb := Nat.mul_le_mul_left (Q_star ^ 3) hQ₀_pos
      have hc : Q_star ^ 2 * Q_star = Q_star ^ 3 := by ring
      omega
    have h3 : 9 * (Q_star ^ 3 * Q₀) ≤ 2 * Q₀ * (5 * Q_star ^ 3) := by
      linarith [show 2 * Q₀ * (5 * Q_star ^ 3) = 10 * (Q_star ^ 3 * Q₀) by ring,
        Nat.mul_le_mul_right (Q_star ^ 3 * Q₀) (by decide : 9 ≤ 10)]
    have h4 : 2 * Q₀ * (5 * Q_star ^ 3) ≤ 2 * Q₀ * X :=
      Nat.mul_le_mul_left (2 * Q₀) hQs_cube
    nlinarith
  have hQs_sq : Q_star ^ 2 ≤ X := by
    have : Q_star ^ 2 ≤ 5 * Q_star ^ 3 := by
      have h1 := Nat.mul_le_mul_left (Q_star ^ 2) (by omega : 1 ≤ Q_star)
      have h2 : Q_star ^ 2 * Q_star = Q_star ^ 3 := by ring
      omega
    exact this.trans hQs_cube
  have hcover : M ≤ (H + 1) * (X / Q_star) := by
    set Q : ℕ := X / Q_star
    have hQs_le_X : Q_star ≤ X :=
      (Nat.le_mul_of_pos_right Q_star (by omega : 0 < Q_star)).trans (by simpa [sq] using hQs_sq)
    have hQ1 : 1 ≤ Q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hQs_le_X)
    have hX_lt : X < Q_star * (Q + 1) := by
      have hdiv := Nat.div_add_mod X Q_star
      have hmod := Nat.mod_lt X (by omega : 0 < Q_star)
      change Q_star * Q + X % Q_star = X at hdiv
      nlinarith
    have hX_le : X ≤ 2 * Q_star * Q := by
      have h2Q : Q + 1 ≤ 2 * Q := by omega
      have hm := Nat.mul_le_mul_left Q_star h2Q
      have hr : Q_star * (2 * Q) = 2 * Q_star * Q := by ring
      omega
    calc
      M = 2 * Q₀ * X := rfl
      _ ≤ 2 * Q₀ * (2 * Q_star * Q) := Nat.mul_le_mul_left (2 * Q₀) hX_le
      _ = H * Q := by dsimp [H]; ring
      _ ≤ (H + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_succ H)
  -- Establish `hmaj` on `Ioc (X / 2) X` with net margin `μ_net`.
  have hmaj : ∀ N ∈ Ioc (X / 2) X, 6 ≤ N → Even N →
      μ_net + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N := by
    intro N hNI _ hEven
    rcases mem_Ioc.mp hNI with ⟨hgt_half, hleX⟩
    rcases hEven with ⟨m, hm_add⟩
    have hN2m : N = 2 * m := by omega
    have hmI : 2 * m ∈ Icc 1 X := mem_Icc.mpr ⟨by omega, by omega⟩
    have hmIoc : 2 * m ∈ Ioc (X / 2) X := hN2m ▸ hNI
    have h2H1_le_M : 2 * H + 1 ≤ M := by
      have := Nat.mul_le_mul_right (2 * H + 1) (Nat.pow_pos (by omega : 0 < Q_star) : 0 < Q_star ^ 2)
      omega
    have harch := archimedeanKernelIntegral_ge (by omega : 1 ≤ X) h2X_le_M hH_pos h2H1_le_M hmI
    have hMH_le : (M : ℝ) / (2 * (H : ℝ)) ≤ (X : ℝ) / 8 := by
      have hMH_eq : (M : ℝ) / (2 * (H : ℝ)) = (X : ℝ) / (4 * (Q_star : ℝ)) := by
        dsimp [M, H]; push_cast; field_simp [hQsR_pos.ne', hQ₀R_pos.ne']
      rw [hMH_eq]
      refine div_le_div_of_nonneg_left hXR_pos.le (by norm_num) ?_
      have : (2 : ℝ) ≤ (Q_star : ℝ) := Nat.cast_le.mpr hQs
      linarith
    have h2m1_ge : (X : ℝ) / 2 - 1 ≤ ((2 * m - 1 : ℕ) : ℝ) := by
      have hnat : X ≤ 2 * (2 * m - 1) + 2 := by omega
      have hc : (X : ℝ) ≤ ((2 * (2 * m - 1) + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hc; linarith
    have harch_ge : (X : ℝ) / 4 ≤ archimedeanKernelIntegral M X H (2 * m) := by
      have hX2048 : (2048 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
      linarith
    have hss := one_le_cutoffSingularSeries_two_mul hQs m
    have hprinc_ge : (X : ℝ) / 4 ≤
        cutoffSingularSeries Q_star (2 * m) * archimedeanKernelIntegral M X H (2 * m) := by
      have hm := mul_le_mul hss harch_ge (by positivity) (by linarith)
      linarith
    have hexc_ge := hexc_margin m hmIoc
    have herr_abs := abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_factorial_le
      (N := 2 * m) (by omega : 10 ≤ X) hQs hQs_cube hχ hquad hE₁ hE_ne hPNT₁ hAP_ne
    have herr_lo := (abs_le.mp herr_abs).1
    -- Bound `2 * oddProperPrimePowSum N * log(N - 9) ≤ 8 * √X * ℒ^2`.
    have hpp_le : 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
      have h1 := oddProperPrimePowSum_le_natLog_three_mul_psi_sqrt N
      have hlog3 : (Nat.log 3 (N - 1) : ℝ) ≤ 2 * ℒ := by
        have hl2 : Nat.log 3 (N - 1) ≤ Nat.log 2 X := by
          by_cases hN1 : N - 1 = 0
          · rw [hN1]; simp
          · refine (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr ?_
            calc
              2 ^ Nat.log 3 (N - 1) ≤ 3 ^ Nat.log 3 (N - 1) := Nat.pow_le_pow_left (by decide) _
              _ ≤ N - 1 := Nat.pow_log_le_self 3 hN1
              _ ≤ X := by omega
        -- Elementary bound `Nat.log 2 X ≤ 2 * (1 + Real.log X)` via `2 ^ k ≤ X` and `log 2 ≥ 1/2`.
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          rw [← Real.log_exp (1 / 2 : ℝ)]
          exact Real.log_le_log (Real.exp_pos _) hexp
        have hpow2 : ((2 ^ Nat.log 2 X : ℕ) : ℝ) ≤ (X : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
        have hlog_pow := Real.log_le_log (by positivity) hpow2
        rw [Nat.cast_pow, Real.log_pow] at hlog_pow
        norm_num at hlog_pow
        have hk_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (Nat.log 2 X : ℝ) from Nat.cast_nonneg _]
        have hc : (Nat.log 3 (N - 1) : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_le.mpr hl2
        dsimp [ℒ]; linarith
      have hpsi_sqrt :
          Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (15 / 8 : ℝ) * Real.sqrt (X : ℝ) := by
        have hs_le : (Nat.sqrt (N - 1) : ℝ) ≤ Real.sqrt (X : ℝ) := by
          have hn : Nat.sqrt (N - 1) * Nat.sqrt (N - 1) ≤ X :=
            (Nat.sqrt_le (N - 1)).trans (by omega)
          have hc : (Nat.sqrt (N - 1) : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hXR_pos.le]
            have h' : ((Nat.sqrt (N - 1) * Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (X : ℝ) :=
              Nat.cast_le.mpr hn
            simpa [sq, Nat.cast_mul] using h'
          nlinarith [Real.sqrt_nonneg (X : ℝ), show (0 : ℝ) ≤ (Nat.sqrt (N - 1) : ℝ) by positivity]
        exact (chebyshev_psi_nat_le_fifteen_eighths _).trans
          (mul_le_mul_of_nonneg_left hs_le (by positivity))
      have hlogN9 : Real.log ((N - 9 : ℕ) : ℝ) ≤ ℒ := by
        by_cases hN9 : N - 9 = 0
        · rw [hN9]; simp; dsimp [ℒ]
          linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
        · have hl := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hN9))
            (Nat.cast_le.mpr (by omega : N - 9 ≤ X))
          dsimp [ℒ]; linarith
      have hpp_nn : 0 ≤ oddProperPrimePowSum N :=
        sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hpsi_nn : 0 ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hℒ_nn : 0 ≤ ℒ := by
        dsimp [ℒ]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
      have hpp_prod : oddProperPrimePowSum N ≤ (15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ := by
        have hm := mul_le_mul hlog3 hpsi_sqrt hpsi_nn (by positivity)
        exact h1.trans (hm.trans_eq (by ring))
      have h2 : oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
          ((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ := by
        by_cases hlog_nn : 0 ≤ Real.log ((N - 9 : ℕ) : ℝ)
        · exact mul_le_mul hpp_prod hlogN9 hlog_nn (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos hpp_nn (le_of_not_ge hlog_nn)).trans (by positivity)
      have h3 : 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) ≤
          8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
        have : 0 ≤ Real.sqrt (X : ℝ) * ℒ ^ 2 := by positivity
        linarith [show 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) =
          (15 / 2 : ℝ) * (Real.sqrt (X : ℝ) * ℒ ^ 2) by ring]
      linarith
    rw [hN2m] at hpp_le ⊢
    change -Δ_exc ≤
      2 * exceptionalCrossLocalFactor χ_exc (2 * m) *
        coprimeCutoffSingularSeries Q_star r (2 * m) *
          crossArchimedeanKernel M X H (2 * m) χ_exc +
      exceptionalDiagLocalFactor χ_exc (2 * m) *
        coprimeCutoffSingularSeries Q_star r (2 * m) *
          twistedArchimedeanKernel M X H (2 * m) χ_exc at hexc_ge
    change -(400 * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne)) ≤
      arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) (2 * m) -
        (cutoffSingularSeries Q_star (2 * m) * archimedeanKernelIntegral M X H (2 * m) +
          2 * exceptionalCrossLocalFactor χ_exc (2 * m) *
            coprimeCutoffSingularSeries Q_star r (2 * m) *
              crossArchimedeanKernel M X H (2 * m) χ_exc +
          exceptionalDiagLocalFactor χ_exc (2 * m) *
            coprimeCutoffSingularSeries Q_star r (2 * m) *
              twistedArchimedeanKernel M X H (2 * m) χ_exc) at herr_lo
    change μ_net + Δ_exc + 8 * Real.sqrt (X : ℝ) * ℒ ^ 2 +
      400 * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne) ≤ (X : ℝ) / 4 at hbudget
    linarith
  exact card_dyadicGoldbachFailures_le_of_fareyMajorArc_margin hX hQs hM_pos h2X_le_M hQs_sq hcover hdvdM hμ_pos hmaj

end TruthMines.GoldbachConjecture

end
