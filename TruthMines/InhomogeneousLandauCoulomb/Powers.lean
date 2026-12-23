import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TruthMines.InhomogeneousLandauCoulomb.Decay

/-!
# Powers of positive decaying functions
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

variable {k : ℝ}

/-! ### Powers -/

lemma partialD_rpow {h : V → ℝ} (hh : ContDiff ℝ 2 h) (hpos : ∀ v, 0 < h v) (q : ℝ) (v : V)
    (i : Fin 3) :
    partialD (fun v => h v ^ q) v i = q * h v ^ (q - 1) * partialD h v i := by
  have h1 := ((hh.differentiable (by norm_num) v).hasFDerivAt.rpow_const
    (p := q) (Or.inl (hpos v).ne')).fderiv
  simp only [partialD]
  rw [h1]
  simp

lemma fderiv_rpow {h : V → ℝ} (hh : ContDiff ℝ 2 h) (hpos : ∀ v, 0 < h v) (q : ℝ) :
    (fderiv ℝ fun v => h v ^ q) = fun v => (q * h v ^ (q - 1)) • fderiv ℝ h v := by
  funext v
  exact ((hh.differentiable (by norm_num) v).hasFDerivAt.rpow_const
    (p := q) (Or.inl (hpos v).ne')).fderiv

lemma fderiv2_rpow {h : V → ℝ} (hh : ContDiff ℝ 2 h) (hpos : ∀ v, 0 < h v) (q : ℝ) (v : V) :
    fderiv ℝ (fderiv ℝ fun v => h v ^ q) v = (q * h v ^ (q - 1)) • fderiv ℝ (fderiv ℝ h) v
      + ((q * (q - 1) * h v ^ (q - 2)) • fderiv ℝ h v).smulRight (fderiv ℝ h v) := by
  have d1 := (hh.differentiable (by norm_num) v).hasFDerivAt
  have d2 := (((hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) v).hasFDerivAt
  have h1 := (d1.rpow_const (p := q - 1) (Or.inl (hpos v).ne')).const_mul q
  rw [fderiv_rpow hh hpos]
  refine (h1.smul d2).fderiv.trans ?_
  congr 2
  rw [smul_smul]
  congr 1
  rw [show q - 1 - 1 = q - 2 by ring]
  ring

lemma hess_rpow {h : V → ℝ} (hh : ContDiff ℝ 2 h) (hpos : ∀ v, 0 < h v) (q : ℝ) (v : V)
    (i j : Fin 3) :
    hess (fun v => h v ^ q) v i j = q * h v ^ (q - 1) * hess h v i j
      + q * (q - 1) * h v ^ (q - 2) * (partialD h v i * partialD h v j) := by
  simp only [hess, partialD]
  rw [fderiv2_rpow hh hpos]
  simp
  ring

lemma Decays.rpow (hk : 0 ≤ k) {h : V → ℝ} (hh : Decays k h) (hpos : ∀ v, 0 < h v) {q : ℝ}
    (hq : 2 ≤ q) : Decays k fun v => h v ^ q := by
  obtain ⟨C, hC, hb⟩ := hh.bound
  have hJ := fun z => japanese_le_one hk z
  have hle : ∀ v, h v ≤ C := fun v => (le_abs_self _).trans ((hb v).1.trans
    (mul_le_of_le_one_right hC (hJ v)))
  have hpow : ∀ v {r : ℝ}, 0 ≤ r → h v ^ r ≤ C ^ r := fun v r hr =>
    Real.rpow_le_rpow (hpos v).le (hle v) hr
  refine ⟨hh.smooth.rpow_const_of_ne fun v => (hpos v).ne',
    C ^ (q - 1) * C + q * C ^ (q - 1) * C + q * (q - 1) * C ^ (q - 2) * C * C, ?_, fun v => ?_⟩
  · have : 0 ≤ q - 1 := by linarith
    positivity
  have hq1 : 0 ≤ q - 1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hJ0 : 0 ≤ (1 + ‖v‖) ^ (-k) := by positivity
  have a1 : 0 ≤ C ^ (q - 1) * C * (1 + ‖v‖) ^ (-k) := by positivity
  have a2 : 0 ≤ q * C ^ (q - 1) * C * (1 + ‖v‖) ^ (-k) := by positivity
  have a3 : 0 ≤ q * (q - 1) * C ^ (q - 2) * C * C * (1 + ‖v‖) ^ (-k) := by positivity
  have hv := (hpos v).le
  have b2 : ‖(q * h v ^ (q - 1)) • fderiv ℝ h v‖ ≤ q * C ^ (q - 1) * C * (1 + ‖v‖) ^ (-k) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ (q * C ^ (q - 1)) * (C * (1 + ‖v‖) ^ (-k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow v hq1) hq0) (hb v).2.1 (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    have h1 : h v ^ q = h v ^ (q - 1) * h v := by
      rw [← Real.rpow_add_one (hpos v).ne']; congr 1; ring
    have h2 : h v ^ q ≤ C ^ (q - 1) * (C * (1 + ‖v‖) ^ (-k)) := by
      rw [h1]
      exact mul_le_mul (hpow v hq1) ((le_abs_self _).trans (hb v).1) hv (by positivity)
    nlinarith
  · rw [fderiv_rpow hh.smooth hpos]
    nlinarith
  · rw [fderiv2_rpow hh.smooth hpos]
    have b3 : ‖(q * h v ^ (q - 1)) • fderiv ℝ (fderiv ℝ h) v‖
        ≤ q * C ^ (q - 1) * C * (1 + ‖v‖) ^ (-k) := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc _ ≤ (q * C ^ (q - 1)) * (C * (1 + ‖v‖) ^ (-k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hpow v hq1) hq0) (hb v).2.2
              (ContinuousLinearMap.opNorm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have b4 : ‖((q * (q - 1) * h v ^ (q - 2)) • fderiv ℝ h v).smulRight (fderiv ℝ h v)‖
        ≤ q * (q - 1) * C ^ (q - 2) * C * C * (1 + ‖v‖) ^ (-k) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      calc _ ≤ (q * (q - 1) * C ^ (q - 2)) * (C * 1) * (C * (1 + ‖v‖) ^ (-k)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hpow v (by linarith))
              (by positivity)) ((hb v).2.1.trans (mul_le_mul_of_nonneg_left (hJ v) hC))
              (norm_nonneg _) (by positivity)) (hb v).2.1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have := norm_add_le ((q * h v ^ (q - 1)) • fderiv ℝ (fderiv ℝ h) v)
      (((q * (q - 1) * h v ^ (q - 2)) • fderiv ℝ h v).smulRight (fderiv ℝ h v))
    nlinarith

/-- `h^{p-2} ∂ᵢh ∂ⱼh` decays for `p ≥ 2`. -/
lemma Decays.dec_dissipation (hk : 0 ≤ k) {h : V → ℝ} (hh : Decays k h) (hpos : ∀ v, 0 < h v)
    {p : ℝ} (hp : 2 ≤ p) (i j : Fin 3) :
    Dec k fun v => h v ^ (p - 2) * (partialD h v i * partialD h v j) := by
  obtain ⟨C, hC, hb⟩ := hh.dec.bound
  have h1 := (hh.dec_partial i).mul hk (hh.dec_partial j)
  obtain ⟨C', hC', hb'⟩ := h1.bound
  refine ⟨(hh.smooth.continuous.rpow_const fun v => Or.inl (hpos v).ne').mul h1.cont,
    C ^ (p - 2) * C', by positivity, fun v => ?_⟩
  have hv := (hpos v).le
  have hle : h v ≤ C := (le_abs_self _).trans ((hb v).trans
    (mul_le_of_le_one_right hC (japanese_le_one hk v)))
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ C ^ (p - 2) * (C' * (1 + ‖v‖) ^ (-k)) :=
        mul_le_mul (Real.rpow_le_rpow hv hle (by linarith)) (hb' v) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end TruthMines.LandauCoulomb
