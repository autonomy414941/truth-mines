module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Scale
public import TruthMines.Results.HybridDensity.AveragedRatio

/-! # Logarithmic spacing of the pair correlations -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (poly)

open HybridDensity Complex DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical

variable {a D T L U σ : ℝ} {s : ℂ}

private theorem pole_distance (hL : 0 < L) (hs : 1/L ≤ 1 - s.re) :
    1 + |L * s.im| ≤ 2 * (L * ‖1-s‖) := by
  have hr := Complex.re_le_norm (1-s)
  have hi := Complex.abs_im_le_norm (1-s)
  rw [sub_re,one_re] at hr
  rw [sub_im,one_im,zero_sub,abs_neg] at hi
  have h := (div_le_iff₀ hL).mp (hs.trans hr)
  rw [abs_mul,abs_of_pos hL]
  linarith [mul_le_mul_of_nonneg_left hi hL.le]

private theorem pole_power (ha : 0 < a) (haD : a ≤ D) (hT : 2 ≤ T)
    (hs : 1/L ≤ 1-s.re) (hl : L = Real.log T)
    (hs' : 1-s.re ≤ 2*(1-σ) + 1/L) :
    (T^D * Real.exp (width a T))^(1-s.re) ≤ Real.exp (D+a) * T^(2*(D+a)*(1-σ)) := by
  have ht : 0 < T := by linarith
  have ht' : 1 ≤ T := by linarith
  have hL : 0 < L := hl.symm ▸ Real.log_pos (by linarith : 1 < T)
  have he : T^((D+a)*(1/L)) = Real.exp (D+a) := by
    rw [Real.rpow_def_of_pos ht,← hl]
    congr 1
    field_simp
  obtain ⟨_,_,hy,_⟩ := scale_bounds ha haD hT
  refine (Real.rpow_le_rpow (by positivity) hy ((by positivity : 0 ≤ 1/L).trans hs)).trans ?_
  rw [← Real.rpow_mul ht.le,← he,← Real.rpow_add ht]
  exact Real.rpow_le_rpow_of_exponent_le ht' (by
    nlinarith [mul_le_mul_of_nonneg_left hs' (by linarith : 0 ≤ D+a)])

theorem scaled_pole (ha : 0 < a) (haD : a ≤ D) (hT : 2 ≤ T) (hU : 0 < U)
    (hs : 1 / Real.log T ≤ 1-s.re)
    (hs' : 1-s.re ≤ 2 * (1-σ) + 1 / Real.log T) :
    U / Real.log T * (T^D * Real.exp (width a T))^(1-s.re) /
      (width a T * ‖1-s‖^2) ≤
        8 * Real.exp (D+a) / a * (U * T^(2*(D+a)*(1-σ)) *
          (1 / (1 + |Real.log T * s.im|)^2)) := by
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have ht : 0 < T := by linarith
  have hz := pole_distance hL hs
  have hn : 0 < ‖1-s‖ := by
    have h := Complex.re_le_norm (1-s)
    rw [sub_re,one_re] at h
    exact lt_of_lt_of_le (by positivity : 0 < 1/Real.log T) (hs.trans h)
  have hp := pole_power ha haD hT hs rfl hs'
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_nonneg (width_pos ha hT).le (sq_nonneg _))).trans ?_
  calc
    _ = 8 * Real.exp (D+a) / a * (U * T^(2*(D+a)*(1-σ)) *
        (1 / (2 * (Real.log T * ‖1-s‖))^2)) := by
      unfold width
      field_simp
      ring
    _ ≤ _ := by gcongr

theorem scaled_ratio (ha : 0 < a) (ha' : a ≤ 1) (haD : a ≤ D) {k : ℕ} (hk : 6 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (∀ w : ℂ, 1 / 2 < w.re → poleFreeLFunction χ w ≠ 0) →
      ∀ (T U σ : ℝ), 2 ≤ T → 0 < U → (q:ℝ) ≤ T^2 →
      ∀ s : ℂ, 7/8 ≤ s.re → 1 / Real.log T ≤ 1-s.re →
        1-s.re ≤ 2 * (1-σ) + 1 / Real.log T → |s.im| ≤ 2*T →
        ‖poly (rows χ (U / Real.log T)) (length a D T) (test k a D T) s‖ ≤
          C * (T^(-(a/32)) + U * T^(2*(D+a)*(1-σ)) *
            (if χ = 1 then 1 / (1 + |Real.log T * s.im|)^2 else 0)) := by
  obtain ⟨A,hA,he⟩ := averaged_ratio (ε := a/32) (by positivity) (by linarith) hk
  let B := max 1 (8 * Real.exp (D+a) / a)
  have hb : 1 ≤ B := le_max_left _ _
  have hc : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA hb
  refine ⟨A * B,hc,?_⟩
  intro q _ χ hne T U σ hT hU hq s hs hz hz' ht
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have ht0 : 0 < T := by linarith
  have hs' : s.re < 1 := by linarith [show 0 < 1 / Real.log T by positivity]
  obtain ⟨hx,hxy,hy,hn⟩ := scale_bounds ha haD hT
  refine (he q χ hne _ _ _ _ _ _ (div_pos hU hL) hT hq hx hxy (width_pos ha hT)
    (hy.trans hn) s hs hs' ht).trans ?_
  rw [mul_assoc A, mul_add B]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  refine add_le_add ?_ ?_
  · rw [← Real.rpow_mul ht0.le,← Real.rpow_add ht0,
      show a / 2 * (-(1/8)) + a / 32 = -(a/32) by ring]
    exact le_mul_of_one_le_left (by positivity) hb
  · split
    · exact (scaled_pole ha haD hT hU hz hz').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · simp

end TruthMines.Results.HybridDensity.LogFree
