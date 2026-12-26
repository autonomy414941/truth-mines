module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Integral
public import TruthMines.Results.FesenkoCentralZeros.DedekindBound

/-!
# Pre-division precludes an absolutely convergent continuous-scale calculation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open Complex TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped FourierTransform

variable {J : ℕ} {q : Fin J → ℕ} {s : ℂ}

private theorem component_bound (hq : ∀ i, 1 < q i) (hs : s.re = 4) :
    components q s ≠ 0 ∧ ‖components q s‖ ≤ (2 : ℝ)^J := by
  have h i : ‖(q i : ℂ)^(1-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hq i)), sub_re, one_re, hs]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq i) (by norm_num)
  unfold components
  constructor
  · refine prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr ?_
    intro he
    simpa [← he] using h i
  · rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin J, (2 : ℝ) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦
          (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h i]))
      _ = _ := by simp

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}
  {c A : ℝ} {F : ℂ → ℂ}

private theorem weight_ne (K : Type) [Field K] [NumberField K]
    (ha : 0 < A) (hs : s.re = 4) : completionWeight K A s ≠ 0 := by
  refine mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ha.ne')))
    (pow_ne_zero _ (div_ne_zero (Gamma_ne_zero_of_re_pos (by linarith))
      (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ?_)))))
  positivity

private theorem lower_vertical (hc : 0 < c) (ha : 0 < A) (hf : IsCompletion W A F)
    (hq : ∀ i, 1 < q i) (hs : s.re = 4) :
    let B := (2 : ℝ)^(2 * Module.finrank ℚ K)
    c^(1 - (4 : ℝ)) * ((1 / B) / (2^J * B))^2 * (1 / B)^2 ≤
      ‖vertical K c A q F s‖ := by
  obtain ⟨h₁, h₂⟩ := series_estimates W (s := s) (by linarith)
  have hn : W.LSeries s ≠ 0 := by rintro h; norm_num [h] at h₂
  have hne := weight_ne K ha hs
  have he :
      (meromorphicZeta (poleCleared K) s * completionWeight K A s) /
          (components q s * (completionWeight K A s * W.LSeries s)) =
      meromorphicZeta (poleCleared K) s / (components q s * W.LSeries s) := by
    rw [mul_left_comm (components q s), mul_comm _ (completionWeight K A s),
      mul_div_mul_left _ _ hne]
  rw [vertical, unitCorrected, hf.2.1 s (by linarith), eulerCompletion, he,
    norm_mul, norm_mul, norm_pow, norm_pow, norm_div, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hc, sub_re, one_re, hs]
  obtain ⟨hu, hv⟩ := component_bound hq hs
  have hd := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hn)
  dsimp only
  gcongr
  · exact zeta_lower_bound K (by linarith)
  · exact zeta_lower_bound K (by rw [sub_re, one_re, hs]; norm_num)

theorem no_log_density (hc : 0 < c) (ha : 0 < A) (hf : IsCompletion W A F)
    (hq : ∀ i, 1 < q i) : ¬hasLogDensity (vertical K c A q F) := by
  rintro ⟨g, -, hg⟩
  let B := (2 : ℝ)^(2 * Module.finrank ℚ K)
  have h : c^(1 - (4 : ℝ)) * ((1 / B) / (2^J * B))^2 * (1 / B)^2 ≤ ‖(0 : ℂ)‖ := by
    refine ge_of_tendsto (Real.zero_at_infty_fourier g).norm (Eventually.of_forall fun t ↦ ?_)
    rw [hg]
    exact lower_vertical hc ha hf hq (by simp)
  rw [norm_zero] at h
  exact (by unfold B; positivity : 0 < c^(1 - (4 : ℝ)) * ((1 / B) / (2^J * B))^2 *
    (1 / B)^2).not_ge h

end TruthMines.Results.FesenkoCentralZeros
