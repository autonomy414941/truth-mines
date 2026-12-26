module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AzimuthalStages

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! ##### 6B.2c-3. Exact North/South Uniformized Helicity Formulas and Smooth Pole Factorization on `[-1, 1]` -/

def cylKerrSdet (b : ℝ) : ℝ :=
  4 / (1 + b ^ 2)

private lemma cylKerrG22_mul_G33 (b : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    cylKerrG22_1D b z * cylKerrG33_1D b z = (cylKerrSdet b) ^ 2 := by
  have hb2 : 1 + b ^ 2 ≠ 0 := by positivity
  have h1mz2 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have hSig : 1 + b ^ 2 * z ^ 2 ≠ 0 := by positivity
  unfold cylKerrG22_1D cylKerrG33_1D cylKerrSdet
  field_simp [hb2, h1mz2, hSig]

private def cylThetaExp (b : ℝ) (c : Bool) (z : ℝ) : ℝ :=
  Real.exp (thetaSpinCoeff b * poleSign c * z)

private def cylHelicityPrefactor (b : ℝ) (c : Bool) (z : ℝ) : ℝ :=
  (cylThetaExp b c z) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2 /
    (8 * (1 + poleSign c * z) ^ 2 *
      ((1 + poleSign c * z) + (cylThetaExp b c z) ^ 2 * (1 - poleSign c * z)) ^ 2)

private def cylOmegaPrefactor (b : ℝ) (c : Bool) (z : ℝ) : ℝ :=
  -((cylThetaExp b c z) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2 /
    ((1 + poleSign c * z) + (cylThetaExp b c z) ^ 2 * (1 - poleSign c * z)) ^ 4)

private lemma cylHelicity_and_omega_eval (b : ℝ)
    (W₀ : Sym2KillingL) (g₀ : SmoothSphereFn)
    (hW_ch : ∀ (c : Bool) (d e : Fin 3) (q : Pt2),
      let W22 := fun q' => (1 / 2 : ℝ) *
        (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
         planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
      let W23 := planar23OfKilling c (fun a m => (W₀ a m).chart c)
      (W₀ d e).chart c q =
        killingChartOfPlanar c W22 W23 (fun q' => -W22 q') d e q)
    (c : Bool) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let H := unifPullSym2Smooth b W₀
    let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
    let w := mkVec4 0 1 z φ
    let W22 : Pt2 → ℝ := fun q' => (1 / 2 : ℝ) *
      (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
       planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
    let W23 : Pt2 → ℝ := planar23OfKilling c (fun a m => (W₀ a m).chart c)
    let r_c : ℝ := cylThetaExp b c z * cylRho c z
    let p_c : Pt2 := (r_c * Real.cos φ, r_c * Real.sin φ)
    let uH : ℝ := (cylKerrG22_1D b z)⁻¹ * cylPullH22 H true w
    let vH : ℝ := (cylKerrSdet b)⁻¹ * cylPullH23 H true w
    cylPullOmega ω_in true w = cylOmegaPrefactor b c z * g₀.chart c p_c ∧
    (((uH : ℂ) - Complex.I * (vH : ℂ)) / 2 =
      (cylHelicityPrefactor b c z : ℂ) *
        Complex.exp (-2 * (poleSign c : ℂ) * Complex.I * (φ : ℂ)) *
        ((W22 p_c : ℂ) + (poleSign c : ℂ) * Complex.I * (W23 p_c : ℂ))) ∧
    (((uH : ℂ) + Complex.I * (vH : ℂ)) / 2 =
      (cylHelicityPrefactor b c z : ℂ) *
        Complex.exp (2 * (poleSign c : ℂ) * Complex.I * (φ : ℂ)) *
        ((W22 p_c : ℂ) - (poleSign c : ℂ) * Complex.I * (W23 p_c : ℂ))) := by
  intro H ω_in w W22 W23 r_c p_c uH vH
  have hz_abs : |z| < 1 := abs_lt.mpr hz
  have hw_band : |w 2| < 1 := by simpa [w, mkVec4_two] using hz_abs
  obtain ⟨ec22, ec23, _, ecω⟩ := cylPullH_eq_true_on_band H ω_in c hw_band
  let p : Pt2 := ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)
  set ε := poleSign c with hε_def
  set ρ := cylRho c z with hρ_def
  set E := cylThetaExp b c z with hE_def
  have hε2 : ε ^ 2 = 1 := by cases c <;> simp [hε_def, poleSign]
  have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := h1mz2.ne'
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * z ^ 2 ≠ 0 := by positivity
  have h1pez_pos : 0 < 1 + ε * z := by cases c <;> simp [hε_def, poleSign] <;> linarith [hz.1, hz.2]
  have h1mez_pos : 0 < 1 - ε * z := by cases c <;> simp [hε_def, poleSign] <;> linarith [hz.1, hz.2]
  have h1pez_ne : 1 + ε * z ≠ 0 := h1pez_pos.ne'
  have h1mez_ne : 1 - ε * z ≠ 0 := h1mez_pos.ne'
  have hE_pos : 0 < E := by unfold E cylThetaExp; exact Real.exp_pos _
  have hE_ne : E ≠ 0 := hE_pos.ne'
  have hden_pos : 0 < (1 + ε * z) + E ^ 2 * (1 - ε * z) := by positivity
  have hden_ne : (1 + ε * z) + E ^ 2 * (1 - ε * z) ≠ 0 := hden_pos.ne'
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos h1mez_pos h1pez_pos)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_sq : ρ ^ 2 = (1 - ε * z) / (1 + ε * z) :=
    Real.sq_sqrt (div_pos h1mez_pos h1pez_pos).le
  have hp_eq : p = (ρ * Real.cos φ, ρ * Real.sin φ) := rfl
  have hcs := Real.cos_sq_add_sin_sq φ
  have hnorm_p : normSq2 p = ρ ^ 2 := by
    rw [hp_eq]; unfold normSq2; dsimp only; linear_combination (ρ ^ 2) * hcs
  have h1p_ne : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hquot_p : (1 - normSq2 p) / (1 + normSq2 p) = ε * z := by
    rw [hnorm_p, hρ_sq]; field_simp [h1pez_ne]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1] <;> ring
  have hexp_p : thetaExpFactor b (normSq2 p) = E := by
    unfold thetaExpFactor E cylThetaExp
    congr 1
    have h1 : thetaSpinCoeff b * (1 - normSq2 p) / (1 + normSq2 p) =
        thetaSpinCoeff b * ((1 - normSq2 p) / (1 + normSq2 p)) := mul_div_assoc _ _ _
    rw [h1, hquot_p]; ring
  have htf_eq : thetaFwd b p = p_c := by
    unfold thetaFwd; rw [hexp_p, hp_eq]; ext <;> (dsimp [p_c, r_c]; ring)
  have hnorm_tf : normSq2 p_c = E ^ 2 * ρ ^ 2 := by
    dsimp [p_c, r_c, normSq2]; linear_combination (E ^ 2 * ρ ^ 2) * hcs
  have hW_p : unitKerrW b p = 1 + b ^ 2 * z ^ 2 := by
    unfold unitKerrW; rw [hquot_p]
    have hez : (ε * z) ^ 2 = z ^ 2 := by linear_combination (z ^ 2) * hε2
    rw [hez]
  have hconf_p : thetaConfFactor b p =
      ((1 + ε * z) + E ^ 2 * (1 - ε * z)) ^ 2 / ((1 + b ^ 2 * z ^ 2) * E ^ 2) := by
    unfold thetaConfFactor
    rw [htf_eq, hnorm_tf, hW_p, hexp_p, hnorm_p, hρ_sq]
    field_simp [h1pez_ne, hSig_ne, hE_ne]
    ring
  have hω_eval : cylPullOmega ω_in true w = cylOmegaPrefactor b c z * g₀.chart c p_c := by
    rw [← ecω]
    unfold cylPullOmega cylOmegaPrefactor
    change ((2 : ℝ) • unifPullScalarSmooth b g₀).chart c p = _
    unfold unifPullScalarSmooth
    simp only [SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, thetaPullSmooth_chart]
    change 2 * ((-1 / 2 : ℝ) * (((thetaConfFactor b p)⁻¹ * (thetaConfFactor b p)⁻¹) *
      g₀.chart c (thetaFwd b p))) = _
    rw [htf_eq, hconf_p, ← hε_def, ← hE_def]
    field_simp [hden_ne, hSig_ne, hE_ne]
  -- Planar representation of `H = unifPullSym2Smooth b W₀` at `p`:
  have hH_chart : ∀ (d e : Fin 3),
      (H d e).chart c p =
        let J11 := dThetaFwd11 b p
        let J12 := dThetaFwd12 b p
        let J22 := dThetaFwd22 b p
        killingChartOfPlanar c
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 ^ 2 * W22 p_c + 2 * J11 * J12 * W23 p_c - J12 ^ 2 * W22 p_c))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 * J12 * W22 p_c + (J11 * J22 + J12 ^ 2) * W23 p_c - J12 * J22 * W22 p_c))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J12 ^ 2 * W22 p_c + 2 * J12 * J22 * W23 p_c - J22 ^ 2 * W22 p_c))
          d e p := by
    intro d e
    have hinv_c : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
    have hpull_c : ∀ i j : Fin 3, (thetaPullMatSmooth b i j).chart c p = thetaPullMatChart b i j c p :=
      fun _ _ => rfl
    have hW_at : ∀ a m : Fin 3, (W₀ a m).chart c (thetaFwd b p) =
        killingChartOfPlanar c W22 W23 (fun q' => -W22 q') a m (thetaFwd b p) :=
      fun a m => hW_ch c a m (thetaFwd b p)
    have hsum_eq :
        (H d e).chart c p =
          (thetaConfFactor b p)⁻¹ *
            ∑ a : Fin 3, ∑ m : Fin 3,
              thetaPullMatChart b d a c p * thetaPullMatChart b e m c p *
                killingChartOfPlanar c W22 W23 (fun q' => -W22 q') a m (thetaFwd b p) := by
      dsimp [H]; unfold unifPullSym2Smooth
      simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, thetaPullSmooth_chart,
        hinv_c, hpull_c, hW_at]
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_eq, sum_thetaPullMat_killingChartOfPlanar, htf_eq]
    unfold killingChartOfPlanar; dsimp only; ring
  obtain ⟨hH22, hH23, hH33⟩ :
      planar22OfKilling c (fun a d => (H a d).chart c) p =
        (thetaConfFactor b p)⁻¹ *
          ((dThetaFwd11 b p) ^ 2 * W22 p_c + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 p_c -
           (dThetaFwd12 b p) ^ 2 * W22 p_c) ∧
      planar23OfKilling c (fun a d => (H a d).chart c) p =
        (thetaConfFactor b p)⁻¹ *
          (dThetaFwd11 b p * dThetaFwd12 b p * W22 p_c +
           (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 p_c -
           dThetaFwd12 b p * dThetaFwd22 b p * W22 p_c) ∧
      planar33OfKilling c (fun a d => (H a d).chart c) p =
        (thetaConfFactor b p)⁻¹ *
          ((dThetaFwd12 b p) ^ 2 * W22 p_c + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 p_c -
           (dThetaFwd22 b p) ^ 2 * W22 p_c) := by
    have hp := planarOfKilling_killingChartOfPlanar c
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd11 b p) ^ 2 * W22 p_c + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 p_c -
         (dThetaFwd12 b p) ^ 2 * W22 p_c))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        (dThetaFwd11 b p * dThetaFwd12 b p * W22 p_c +
         (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 p_c -
         dThetaFwd12 b p * dThetaFwd22 b p * W22 p_c))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd12 b p) ^ 2 * W22 p_c + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 p_c -
         (dThetaFwd22 b p) ^ 2 * W22 p_c)) p
    unfold planar22OfKilling planar23OfKilling planar33OfKilling at hp ⊢
    simp_rw [hH_chart _ _]
    exact hp
  -- Composite Jacobian `(D Θ_b(p)) · (D cylToStereo4_c(w))`:
  have hdr_eq : cylDrho c z = -ε * ρ / (1 - z ^ 2) := by
    unfold cylDrho
    rw [← hε_def, ← hρ_def]
    apply eq_of_sub_eq_zero
    field_simp [h1pez_ne, hρ_ne, h1mz2_ne]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1] <;> ring
  let α_z : ℝ := -ε * (1 + b ^ 2 * z ^ 2) / ((1 + b ^ 2) * (1 - z ^ 2))
  have hM11 : dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w =
      α_z * (E * ρ) * Real.cos φ := by
    unfold dThetaFwd11 dThetaFwd12 dThetaFwdCoeff cylJac22 cylJac32
    simp only [w, mkVec4_two, mkVec4_three]
    rw [hexp_p, hnorm_p, hdr_eq, hp_eq]
    dsimp only [α_z]
    have h1pr2 : 1 + ρ ^ 2 ≠ 0 := by positivity
    field_simp [hb2_ne, h1mz2_ne, h1pr2]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1]
    · linear_combination (4 * Real.cos φ * b ^ 2 * (1 - z ^ 2)) * hcs
    · linear_combination (-4 * Real.cos φ * b ^ 2 * (1 - z ^ 2)) * hcs
  have hM21 : dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w =
      α_z * (E * ρ) * Real.sin φ := by
    unfold dThetaFwd12 dThetaFwd22 dThetaFwdCoeff cylJac22 cylJac32
    simp only [w, mkVec4_two, mkVec4_three]
    rw [hexp_p, hnorm_p, hdr_eq, hp_eq]
    dsimp only [α_z]
    have h1pr2 : 1 + ρ ^ 2 ≠ 0 := by positivity
    field_simp [hb2_ne, h1mz2_ne, h1pr2]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1]
    · linear_combination (4 * Real.sin φ * b ^ 2 * (1 - z ^ 2)) * hcs
    · linear_combination (-4 * Real.sin φ * b ^ 2 * (1 - z ^ 2)) * hcs
  have hM12 : dThetaFwd11 b p * cylJac23 c w + dThetaFwd12 b p * cylJac33 c w =
      -(E * ρ) * Real.sin φ := by
    unfold dThetaFwd11 dThetaFwd12 cylJac23 cylJac33
    simp only [w, mkVec4_two, mkVec4_three]
    rw [hexp_p, ← hρ_def, hp_eq]; dsimp only; ring
  have hM22 : dThetaFwd12 b p * cylJac23 c w + dThetaFwd22 b p * cylJac33 c w =
      (E * ρ) * Real.cos φ := by
    unfold dThetaFwd12 dThetaFwd22 cylJac23 cylJac33
    simp only [w, mkVec4_two, mkVec4_three]
    rw [hexp_p, ← hρ_def, hp_eq]; dsimp only; ring
  have huH_eq : uH = 2 * cylHelicityPrefactor b c z *
      ((Real.cos φ ^ 2 - Real.sin φ ^ 2) * W22 p_c + 2 * Real.cos φ * Real.sin φ * W23 p_c) := by
    dsimp only [uH]
    rw [← ec22]
    unfold cylPullH22 cylPullSym22
    change (cylKerrG22_1D b z)⁻¹ *
      ((cylJac22 c w) ^ 2 * planar22OfKilling c (fun a d => (H a d).chart c) p +
        2 * cylJac22 c w * cylJac32 c w * planar23OfKilling c (fun a d => (H a d).chart c) p +
        (cylJac32 c w) ^ 2 * planar33OfKilling c (fun a d => (H a d).chart c) p) = _
    rw [hH22, hH23, hH33]
    have hfac :
        (cylJac22 c w) ^ 2 *
          ((thetaConfFactor b p)⁻¹ *
            ((dThetaFwd11 b p) ^ 2 * W22 p_c + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 p_c -
             (dThetaFwd12 b p) ^ 2 * W22 p_c)) +
        2 * cylJac22 c w * cylJac32 c w *
          ((thetaConfFactor b p)⁻¹ *
            (dThetaFwd11 b p * dThetaFwd12 b p * W22 p_c +
             (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 p_c -
             dThetaFwd12 b p * dThetaFwd22 b p * W22 p_c)) +
        (cylJac32 c w) ^ 2 *
          ((thetaConfFactor b p)⁻¹ *
            ((dThetaFwd12 b p) ^ 2 * W22 p_c + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 p_c -
             (dThetaFwd22 b p) ^ 2 * W22 p_c)) =
        (thetaConfFactor b p)⁻¹ *
          (((dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w) ^ 2 -
            (dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w) ^ 2) * W22 p_c +
           2 * (dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w) *
             (dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w) * W23 p_c) := by ring
    rw [hfac, hM11, hM21, hconf_p]
    unfold cylKerrG22_1D cylHelicityPrefactor
    dsimp only [α_z]
    rw [← hε_def, ← hE_def]
    have h1m_fac : 1 - z ^ 2 = (1 + ε * z) * (1 - ε * z) := by linear_combination (z ^ 2) * hε2
    field_simp [hSig_ne, hb2_ne, h1mz2_ne, hden_ne, h1pez_ne, hE_ne]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rw [h1m_fac, hε2]
    ring
  have hvH_eq : vH = 2 * ε * cylHelicityPrefactor b c z *
      (2 * Real.cos φ * Real.sin φ * W22 p_c - (Real.cos φ ^ 2 - Real.sin φ ^ 2) * W23 p_c) := by
    dsimp only [vH]
    rw [← ec23]
    unfold cylPullH23 cylPullSym23
    change (cylKerrSdet b)⁻¹ *
      (cylJac22 c w * cylJac23 c w * planar22OfKilling c (fun a d => (H a d).chart c) p +
        (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
          planar23OfKilling c (fun a d => (H a d).chart c) p +
        cylJac32 c w * cylJac33 c w * planar33OfKilling c (fun a d => (H a d).chart c) p) = _
    rw [hH22, hH23, hH33]
    have hfac :
        cylJac22 c w * cylJac23 c w *
          ((thetaConfFactor b p)⁻¹ *
            ((dThetaFwd11 b p) ^ 2 * W22 p_c + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 p_c -
             (dThetaFwd12 b p) ^ 2 * W22 p_c)) +
        (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
          ((thetaConfFactor b p)⁻¹ *
            (dThetaFwd11 b p * dThetaFwd12 b p * W22 p_c +
             (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 p_c -
             dThetaFwd12 b p * dThetaFwd22 b p * W22 p_c)) +
        cylJac32 c w * cylJac33 c w *
          ((thetaConfFactor b p)⁻¹ *
            ((dThetaFwd12 b p) ^ 2 * W22 p_c + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 p_c -
             (dThetaFwd22 b p) ^ 2 * W22 p_c)) =
        (thetaConfFactor b p)⁻¹ *
          (((dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w) *
              (dThetaFwd11 b p * cylJac23 c w + dThetaFwd12 b p * cylJac33 c w) -
            (dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w) *
              (dThetaFwd12 b p * cylJac23 c w + dThetaFwd22 b p * cylJac33 c w)) * W22 p_c +
           ((dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w) *
              (dThetaFwd12 b p * cylJac23 c w + dThetaFwd22 b p * cylJac33 c w) +
            (dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w) *
              (dThetaFwd11 b p * cylJac23 c w + dThetaFwd12 b p * cylJac33 c w)) * W23 p_c) := by
      ring
    rw [hfac, hM11, hM21, hM12, hM22, hconf_p]
    unfold cylKerrSdet cylHelicityPrefactor
    dsimp only [α_z]
    rw [← hε_def, ← hE_def]
    have h1m_fac : 1 - z ^ 2 = (1 + ε * z) * (1 - ε * z) := by linear_combination (z ^ 2) * hε2
    field_simp [hSig_ne, hb2_ne, h1mz2_ne, hden_ne, h1pez_ne, hE_ne]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rw [h1m_fac]
    ring
  have hexp_pm : ∀ s : ℝ, s ^ 2 = 1 →
      Complex.exp ((2 * (s : ℂ)) * Complex.I * (φ : ℂ)) =
        ((Real.cos φ ^ 2 - Real.sin φ ^ 2 : ℝ) : ℂ) +
          (s : ℂ) * Complex.I * ((2 * Real.cos φ * Real.sin φ : ℝ) : ℂ) := by
    intro s hs2
    have h1 : (2 * (s : ℂ)) * Complex.I * (φ : ℂ) = (((2 * s * φ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, sub_zero, add_zero]
      rcases sq_eq_one_iff.mp hs2 with rfl | rfl
      · rw [mul_one, Real.cos_two_mul]; linear_combination Real.cos_sq_add_sin_sq φ
      · have hneg : 2 * (-1 : ℝ) * φ = -(2 * φ) := by ring
        rw [hneg, Real.cos_neg, Real.cos_two_mul]; linear_combination Real.cos_sq_add_sin_sq φ
    · rw [Complex.exp_ofReal_mul_I_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, add_zero]
      rcases sq_eq_one_iff.mp hs2 with rfl | rfl
      · rw [mul_one, Real.sin_two_mul]; ring
      · have hneg : 2 * (-1 : ℝ) * φ = -(2 * φ) := by ring
        rw [hneg, Real.sin_neg, Real.sin_two_mul]; ring
  have hexp_neg : Complex.exp (-2 * (ε : ℂ) * Complex.I * (φ : ℂ)) =
      ((Real.cos φ ^ 2 - Real.sin φ ^ 2 : ℝ) : ℂ) -
        (ε : ℂ) * Complex.I * ((2 * Real.cos φ * Real.sin φ : ℝ) : ℂ) := by
    have he := hexp_pm (-ε) (by rw [neg_sq]; exact hε2)
    have hlhs : (2 * ((-ε : ℝ) : ℂ)) * Complex.I * (φ : ℂ) =
        -2 * (ε : ℂ) * Complex.I * (φ : ℂ) := by push_cast; ring
    rw [← hlhs, he]; push_cast; ring
  have hexp_pos : Complex.exp (2 * (ε : ℂ) * Complex.I * (φ : ℂ)) =
      ((Real.cos φ ^ 2 - Real.sin φ ^ 2 : ℝ) : ℂ) +
        (ε : ℂ) * Complex.I * ((2 * Real.cos φ * Real.sin φ : ℝ) : ℂ) :=
    hexp_pm ε hε2
  refine ⟨hω_eval, ?_, ?_⟩
  · rw [huH_eq, hvH_eq, hexp_neg]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1] <;>
      (apply Complex.ext <;> simp <;> ring)
  · rw [huH_eq, hvH_eq, hexp_pos]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1] <;>
      (apply Complex.ext <;> simp <;> ring)


private lemma contDiff_int01_mul {η g : ℝ → ℝ}
    (hη : Continuous η) (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (fun r : ℝ => ∫ t in (0 : ℝ)..1, η t * g (t * r)) := by
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero h2pi_ne
  let η' : ℝ → ℝ := fun τ => η (τ * c)
  have hη'_cont : Continuous η' := hη.comp (continuous_id.mul continuous_const)
  let F : ℝ → Vec4 → ℝ := fun τ w => g ((τ * c) * w 0)
  have hF_ps : ParamSmoothOnCyl Set.univ F := by
    have harg : ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => (q.1.1 * c) * q.2 0) :=
      ((contDiff_fst.comp contDiff_fst).mul contDiff_const).mul
        ((coordCLM4 0).contDiff.comp contDiff_snd)
    exact (hg.comp harg).contDiffOn
  have havg_cd : ContDiff ℝ smoothOrder (avgPhi η' F) :=
    contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hη'_cont hF_ps)
  let emb : ℝ → Vec4 := fun r => r • basisVec4 0
  have hemb_cd : ContDiff ℝ smoothOrder emb := contDiff_id.smul contDiff_const
  have hfn : (fun r : ℝ => ∫ t in (0 : ℝ)..1, η t * g (t * r)) =
      fun r : ℝ => c * avgPhi η' F (emb r) := by
    ext r
    have hc_int := intervalIntegral.integral_comp_mul_right
      (fun t : ℝ => η t * g (t * r)) (a := 0) (b := 2 * Real.pi) hc_ne
    have ha : (0 : ℝ) * c = 0 := zero_mul c
    have hb : (2 * Real.pi) * c = 1 := mul_inv_cancel₀ h2pi_ne
    rw [ha, hb, smul_eq_mul] at hc_int
    have hmul : ∀ I : ℝ, I = c * (c⁻¹ * I) := fun I => by field_simp [hc_ne]
    rw [hmul (∫ t in (0 : ℝ)..1, η t * g (t * r)), ← hc_int]
    congr 1
    unfold avgPhi
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp [η', F, emb, basisVec4_apply]
  rw [hfn]
  exact contDiff_const.mul (havg_cd.comp hemb_cd)

private def polarFourier (n : ℤ) (A B : Pt2 → ℝ) (r : ℝ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
      ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
        Complex.I * (B (r * Real.cos φ, r * Real.sin φ) : ℂ))

private lemma polarFourier_cd_and_deriv (n : ℤ) {A B : Pt2 → ℝ}
    (hA : ContDiff ℝ smoothOrder A) (hB : ContDiff ℝ smoothOrder B) :
    ContDiff ℝ smoothOrder (fun r => (polarFourier n A B r).re) ∧
    ContDiff ℝ smoothOrder (fun r => (polarFourier n A B r).im) ∧
    ∀ r : ℝ,
      HasDerivAt (polarFourier n A B)
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
            (((Real.cos φ * pderivX A (r * Real.cos φ, r * Real.sin φ) +
                Real.sin φ * pderivY A (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ) +
              Complex.I *
                ((Real.cos φ * pderivX B (r * Real.cos φ, r * Real.sin φ) +
                  Real.sin φ * pderivY B (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ))) r := by
  let FA : ℝ → Vec4 → ℝ := fun φ w => A (w 0 * Real.cos φ, w 0 * Real.sin φ)
  let FB : ℝ → Vec4 → ℝ := fun φ w => B (w 0 * Real.cos φ, w 0 * Real.sin φ)
  have hps : ∀ {G : Pt2 → ℝ}, ContDiff ℝ smoothOrder G →
      ParamSmoothOnCyl Set.univ (fun φ w => G (w 0 * Real.cos φ, w 0 * Real.sin φ)) := by
    intro G hG
    have hpt : ContDiff ℝ smoothOrder
        (fun q : Pt2 × Vec4 => (q.2 0 * Real.cos q.1.1, q.2 0 * Real.sin q.1.1)) :=
      (((coordCLM4 0).contDiff.comp contDiff_snd).mul
        (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_fst))).prodMk
        (((coordCLM4 0).contDiff.comp contDiff_snd).mul
          (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_fst)))
    exact (hG.comp hpt).contDiffOn
  have hFA_ps := hps hA
  have hFB_ps := hps hB
  let ηc : ℝ → ℝ := fun φ => Real.cos ((n : ℝ) * φ)
  let ηs : ℝ → ℝ := fun φ => Real.sin ((n : ℝ) * φ)
  have hηc : Continuous ηc := by fun_prop
  have hηs : Continuous ηs := by fun_prop
  let emb : ℝ → Vec4 := fun r => r • basisVec4 0
  have hemb_cd : ContDiff ℝ smoothOrder emb := contDiff_id.smul contDiff_const
  have hemb0 : ∀ r : ℝ, (emb r) 0 = r := fun r => by simp [emb, basisVec4_apply]
  have hpderiv_pt : ∀ {G : Pt2 → ℝ}, ContDiff ℝ smoothOrder G → ∀ (φ r : ℝ),
      pderiv4 0 (fun w : Vec4 => G (w 0 * Real.cos φ, w 0 * Real.sin φ)) (emb r) =
        Real.cos φ * pderivX G (r * Real.cos φ, r * Real.sin φ) +
          Real.sin φ * pderivY G (r * Real.cos φ, r * Real.sin φ) := by
    intro G hG φ r
    have hdG : DifferentiableAt ℝ G (r * Real.cos φ, r * Real.sin φ) :=
      (hG.differentiable (by simp [smoothOrder])).differentiableAt
    let L : Vec4 →L[ℝ] Pt2 :=
      ((Real.cos φ) • coordCLM4 0).prod ((Real.sin φ) • coordCLM4 0)
    have hL : HasFDerivAt (fun w : Vec4 => (w 0 * Real.cos φ, w 0 * Real.sin φ)) L (emb r) := by
      have h1 : HasFDerivAt (fun w : Vec4 => w 0 * Real.cos φ) ((Real.cos φ) • coordCLM4 0) (emb r) := by
        have h0 := (coordCLM4 0).hasFDerivAt (x := emb r)
        simpa [mul_comm] using h0.const_mul (Real.cos φ)
      have h2 : HasFDerivAt (fun w : Vec4 => w 0 * Real.sin φ) ((Real.sin φ) • coordCLM4 0) (emb r) := by
        have h0 := (coordCLM4 0).hasFDerivAt (x := emb r)
        simpa [mul_comm] using h0.const_mul (Real.sin φ)
      exact h1.prodMk h2
    have hpt_eq : ((emb r) 0 * Real.cos φ, (emb r) 0 * Real.sin φ) =
        (r * Real.cos φ, r * Real.sin φ) := by rw [hemb0]
    have hdG' : DifferentiableAt ℝ G ((emb r) 0 * Real.cos φ, (emb r) 0 * Real.sin φ) := by
      rwa [hpt_eq]
    have hcomp : HasFDerivAt (fun w : Vec4 => G (w 0 * Real.cos φ, w 0 * Real.sin φ))
        ((fderiv ℝ G ((emb r) 0 * Real.cos φ, (emb r) 0 * Real.sin φ)).comp L) (emb r) :=
      hdG'.hasFDerivAt.comp (emb r) hL
    unfold pderiv4
    rw [hcomp.fderiv]
    change fderiv ℝ G ((emb r) 0 * Real.cos φ, (emb r) 0 * Real.sin φ) (L (basisVec4 0)) = _
    rw [hpt_eq, fderiv_pt2_apply]
    have hLb : L (basisVec4 0) = (Real.cos φ, Real.sin φ) := by
      ext <;> simp [L, coordCLM4_apply, basisVec4_apply]
    rw [hLb]
  have hint_exp : ∀ (r : ℝ) (fA fB : ℝ → ℝ),
      Continuous fA → Continuous fB →
      IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((fA φ : ℂ) + Complex.I * (fB φ : ℂ)))
        volume 0 (2 * Real.pi) := fun _ _ _ hcA hcB =>
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((Complex.continuous_ofReal.comp hcA).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hcB)))).intervalIntegrable _ _
  have hexp_re_im : ∀ (φ a b : ℝ),
      (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ))).re =
        ηc φ * a + ηs φ * b ∧
      (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ))).im =
        ηc φ * b - ηs φ * a := by
    intro φ a b
    have h1 : -Complex.I * (n : ℂ) * (φ : ℂ) = (((-(n : ℝ) * φ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1]
    have hc : Real.cos (-(n : ℝ) * φ) = ηc φ := by
      have hn : -(n : ℝ) * φ = -((n : ℝ) * φ) := by ring
      rw [hn, Real.cos_neg]
    have hs : Real.sin (-(n : ℝ) * φ) = -ηs φ := by
      have hn : -(n : ℝ) * φ = -((n : ℝ) * φ) := by ring
      rw [hn, Real.sin_neg]
    constructor
    · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
      simp
    · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
      simp; ring
  have hre_eq : ∀ r : ℝ,
      (polarFourier n A B r).re = avgPhi ηc FA (emb r) + avgPhi ηs FB (emb r) := by
    intro r
    unfold polarFourier
    have hcA : Continuous (fun φ : ℝ => A (r * Real.cos φ, r * Real.sin φ)) :=
      hA.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
    have hcB : Continuous (fun φ : ℝ => B (r * Real.cos φ, r * Real.sin φ)) :=
      hB.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hint_exp r _ _ hcA hcB)
    dsimp [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
            Complex.I * (B (r * Real.cos φ, r * Real.sin φ) : ℂ))).re) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (ηc φ * FA φ (emb r) + ηs φ * FB φ (emb r)) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp [FA, FB]; rw [hemb0]; exact (hexp_re_im φ _ _).1
    rw [h1]
    exact intervalIntegral.integral_add
      (paramSmooth_integrable hηc hFA_ps trivial)
      (paramSmooth_integrable hηs hFB_ps trivial)
  have him_eq : ∀ r : ℝ,
      (polarFourier n A B r).im = avgPhi ηc FB (emb r) - avgPhi ηs FA (emb r) := by
    intro r
    unfold polarFourier
    have hcA : Continuous (fun φ : ℝ => A (r * Real.cos φ, r * Real.sin φ)) :=
      hA.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
    have hcB : Continuous (fun φ : ℝ => B (r * Real.cos φ, r * Real.sin φ)) :=
      hB.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hint_exp r _ _ hcA hcB)
    dsimp [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
            Complex.I * (B (r * Real.cos φ, r * Real.sin φ) : ℂ))).im) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (ηc φ * FB φ (emb r) - ηs φ * FA φ (emb r)) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp [FA, FB]; rw [hemb0]; exact (hexp_re_im φ _ _).2
    rw [h1]
    exact intervalIntegral.integral_sub
      (paramSmooth_integrable hηc hFB_ps trivial)
      (paramSmooth_integrable hηs hFA_ps trivial)
  have hcA_avg := (contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hηc hFA_ps)).comp hemb_cd
  have hsB_avg := (contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hηs hFB_ps)).comp hemb_cd
  have hcB_avg := (contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hηc hFB_ps)).comp hemb_cd
  have hsA_avg := (contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hηs hFA_ps)).comp hemb_cd
  have hre_cd : ContDiff ℝ smoothOrder (fun r => (polarFourier n A B r).re) := by
    rw [show (fun r => (polarFourier n A B r).re) = _ from funext hre_eq]
    exact hcA_avg.add hsB_avg
  have him_cd : ContDiff ℝ smoothOrder (fun r => (polarFourier n A B r).im) := by
    rw [show (fun r => (polarFourier n A B r).im) = _ from funext him_eq]
    exact hcB_avg.sub hsA_avg
  refine ⟨hre_cd, him_cd, fun r => ?_⟩
  have havg_hd : ∀ (η : ℝ → ℝ) (hη : Continuous η) (F : ℝ → Vec4 → ℝ) (hF : ParamSmoothOnCyl Set.univ F),
      HasDerivAt (fun x : ℝ => avgPhi η F (emb x))
        (avgPhi η (fun φ => pderiv4 0 (F φ)) (emb r)) r := by
    intro η hη F hF
    have hcd_F : ContDiff ℝ smoothOrder (avgPhi η F) :=
      contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hη hF)
    have hd_F : DifferentiableAt ℝ (avgPhi η F) (emb r) :=
      (hcd_F.differentiable (by simp [smoothOrder])).differentiableAt
    have hemb_hd : HasDerivAt emb (basisVec4 0) r := by
      simpa [one_smul] using (hasDerivAt_id r).smul_const (basisVec4 0)
    have hc := hd_F.hasFDerivAt.comp_hasDerivAt r hemb_hd
    rwa [show fderiv ℝ (avgPhi η F) (emb r) (basisVec4 0) = pderiv4 0 (avgPhi η F) (emb r) from rfl,
         pderiv4_avgPhi_eqOn isOpen_univ hη hF 0 (Set.mem_univ _)] at hc
  have hd_re : HasDerivAt (fun x : ℝ => (polarFourier n A B x).re)
      (avgPhi ηc (fun φ => pderiv4 0 (FA φ)) (emb r) +
        avgPhi ηs (fun φ => pderiv4 0 (FB φ)) (emb r)) r := by
    rw [show (fun x => (polarFourier n A B x).re) = _ from funext hre_eq]
    exact (havg_hd ηc hηc FA hFA_ps).add (havg_hd ηs hηs FB hFB_ps)
  have hd_im : HasDerivAt (fun x : ℝ => (polarFourier n A B x).im)
      (avgPhi ηc (fun φ => pderiv4 0 (FB φ)) (emb r) -
        avgPhi ηs (fun φ => pderiv4 0 (FA φ)) (emb r)) r := by
    rw [show (fun x => (polarFourier n A B x).im) = _ from funext him_eq]
    exact (havg_hd ηc hηc FB hFB_ps).sub (havg_hd ηs hηs FA hFA_ps)
  have hfn_c : polarFourier n A B =
      fun x : ℝ => ((polarFourier n A B x).re : ℂ) + ((polarFourier n A B x).im : ℂ) * Complex.I :=
    funext fun x => (Complex.re_add_im _).symm
  have hd_c : HasDerivAt
      (fun x : ℝ => ((polarFourier n A B x).re : ℂ) + ((polarFourier n A B x).im : ℂ) * Complex.I)
      (((avgPhi ηc (fun φ => pderiv4 0 (FA φ)) (emb r) +
          avgPhi ηs (fun φ => pderiv4 0 (FB φ)) (emb r) : ℝ) : ℂ) +
        ((avgPhi ηc (fun φ => pderiv4 0 (FB φ)) (emb r) -
          avgPhi ηs (fun φ => pderiv4 0 (FA φ)) (emb r) : ℝ) : ℂ) * Complex.I) r :=
    (hd_re.ofReal_comp).add ((hd_im.ofReal_comp).mul_const Complex.I)
  rw [← hfn_c] at hd_c
  refine hd_c.congr_deriv ?_
  have hc_dA : Continuous (fun φ : ℝ =>
      Real.cos φ * pderivX A (r * Real.cos φ, r * Real.sin φ) +
        Real.sin φ * pderivY A (r * Real.cos φ, r * Real.sin φ)) :=
    (Real.continuous_cos.mul ((contDiff_smooth_pderivX hA).continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)))).add
    (Real.continuous_sin.mul ((contDiff_smooth_pderivY hA).continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin))))
  have hc_dB : Continuous (fun φ : ℝ =>
      Real.cos φ * pderivX B (r * Real.cos φ, r * Real.sin φ) +
        Real.sin φ * pderivY B (r * Real.cos φ, r * Real.sin φ)) :=
    (Real.continuous_cos.mul ((contDiff_smooth_pderivX hB).continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)))).add
    (Real.continuous_sin.mul ((contDiff_smooth_pderivY hB).continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin))))
  have hint_rhs := hint_exp r _ _ hc_dA hc_dB
  have hcomm_re := Complex.reCLM.intervalIntegral_comp_comm hint_rhs
  have hcomm_im := Complex.imCLM.intervalIntegral_comp_comm hint_rhs
  dsimp [Complex.reCLM_apply] at hcomm_re
  dsimp [Complex.imCLM_apply] at hcomm_im
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
    unfold avgPhi
    rw [← hcomm_re,
        ← intervalIntegral.integral_add
          (paramSmooth_integrable hηc (paramSmooth_pderiv4 isOpen_univ 0 hFA_ps) trivial)
          (paramSmooth_integrable hηs (paramSmooth_pderiv4 isOpen_univ 0 hFB_ps) trivial)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [(hexp_re_im φ _ _).1, hpderiv_pt hA φ r, hpderiv_pt hB φ r]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    unfold avgPhi
    rw [← hcomm_im,
        ← intervalIntegral.integral_sub
          (paramSmooth_integrable hηc (paramSmooth_pderiv4 isOpen_univ 0 hFB_ps) trivial)
          (paramSmooth_integrable hηs (paramSmooth_pderiv4 isOpen_univ 0 hFA_ps) trivial)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [(hexp_re_im φ _ _).2, hpderiv_pt hA φ r, hpderiv_pt hB φ r]

private lemma polarFourier_succ (m : ℕ) {A B : Pt2 → ℝ}
    (hA : ContDiff ℝ smoothOrder A) (hB : ContDiff ℝ smoothOrder B) (r : ℝ) :
    let A' : Pt2 → ℝ := fun p => pderivX A p + pderivY B p
    let B' : Pt2 → ℝ := fun p => pderivX B p - pderivY A p
    polarFourier ((m + 1 : ℕ) : ℤ) A B r =
      (r : ℂ) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r) := by
  intro A' B'
  let n : ℤ := ((m + 1 : ℕ) : ℤ)
  have hA' : ContDiff ℝ smoothOrder A' :=
    (contDiff_smooth_pderivX hA).add (contDiff_smooth_pderivY hB)
  have hB' : ContDiff ℝ smoothOrder B' :=
    (contDiff_smooth_pderivX hB).sub (contDiff_smooth_pderivY hA)
  obtain ⟨hre_cd, him_cd, hderiv⟩ := polarFourier_cd_and_deriv n hA hB
  obtain ⟨hre'_cd, him'_cd, _⟩ := polarFourier_cd_and_deriv (m : ℤ) hA' hB'
  -- Step 1: `r * Φ_n'(s) + n * Φ_n(s) = s * Φ_m(A', B')(s)` for all `s : ℝ`:
  have hode : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (m + 1) * polarFourier n A B x)
        ((s : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' s) s := by
    intro s
    -- Periodic FTC in `φ` on `[0, 2π]`:
    let hφ : ℝ → ℂ := fun φ =>
      Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
        ((A (s * Real.cos φ, s * Real.sin φ) : ℂ) +
          Complex.I * (B (s * Real.cos φ, s * Real.sin φ) : ℂ))
    let hφ' : ℝ → ℂ := fun φ =>
      (-Complex.I * (n : ℂ)) * hφ φ +
        (s : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          (((-Real.sin φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
              Real.cos φ * pderivY A (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) +
            Complex.I *
              ((-Real.sin φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
                Real.cos φ * pderivY B (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ))
    have hhφ_deriv : ∀ φ : ℝ, HasDerivAt hφ (hφ' φ) φ := by
      intro φ
      have hex : HasDerivAt (fun ψ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (ψ : ℂ)))
          ((-Complex.I * (n : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) φ := by
        have hlin : HasDerivAt (fun ψ : ℝ => -Complex.I * (n : ℂ) * (ψ : ℂ))
            (-Complex.I * (n : ℂ)) φ := by
          simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (-Complex.I * (n : ℂ))
        simpa [mul_comm] using hlin.cexp
      have hpt_hd : HasDerivAt (fun ψ : ℝ => (s * Real.cos ψ, s * Real.sin ψ))
          (-s * Real.sin φ, s * Real.cos φ) φ := by
        have h1 : HasDerivAt (fun ψ : ℝ => s * Real.cos ψ) (-s * Real.sin φ) φ := by
          simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos φ).const_mul s
        have h2 : HasDerivAt (fun ψ : ℝ => s * Real.sin ψ) (s * Real.cos φ) φ :=
          (Real.hasDerivAt_sin φ).const_mul s
        exact h1.prodMk h2
      have hG_hd : ∀ {G : Pt2 → ℝ}, ContDiff ℝ smoothOrder G →
          HasDerivAt (fun ψ : ℝ => (G (s * Real.cos ψ, s * Real.sin ψ) : ℂ))
            (((-Real.sin φ * pderivX G (s * Real.cos φ, s * Real.sin φ) +
                Real.cos φ * pderivY G (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) * (s : ℂ)) φ := by
        intro G hG
        have hdG : DifferentiableAt ℝ G (s * Real.cos φ, s * Real.sin φ) :=
          (hG.differentiable (by simp [smoothOrder])).differentiableAt
        have hc := (hdG.hasFDerivAt.comp_hasDerivAt φ hpt_hd).ofReal_comp
        refine hc.congr_deriv ?_
        rw [fderiv_pt2_apply]; dsimp only; push_cast; ring
      have hAB : HasDerivAt
          (fun ψ : ℝ => (A (s * Real.cos ψ, s * Real.sin ψ) : ℂ) +
            Complex.I * (B (s * Real.cos ψ, s * Real.sin ψ) : ℂ))
          (((-Real.sin φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
              Real.cos φ * pderivY A (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) * (s : ℂ) +
            Complex.I *
              (((-Real.sin φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
                  Real.cos φ * pderivY B (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) * (s : ℂ))) φ :=
        (hG_hd hA).add ((hG_hd hB).const_mul Complex.I)
      refine (hex.mul hAB).congr_deriv ?_
      dsimp only [hφ, hφ']; ring
    have hhφ'_cont : Continuous hφ' := by
      have hc_pt : Continuous (fun φ : ℝ => (s * Real.cos φ, s * Real.sin φ)) :=
        (continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)
      have hc_exp : Continuous (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hc_hφ : Continuous hφ :=
        hc_exp.mul ((Complex.continuous_ofReal.comp (hA.continuous.comp hc_pt)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp (hB.continuous.comp hc_pt))))
      have hc_dA : Continuous (fun φ : ℝ =>
          -Real.sin φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
            Real.cos φ * pderivY A (s * Real.cos φ, s * Real.sin φ)) :=
        (Real.continuous_sin.neg.mul ((contDiff_smooth_pderivX hA).continuous.comp hc_pt)).add
          (Real.continuous_cos.mul ((contDiff_smooth_pderivY hA).continuous.comp hc_pt))
      have hc_dB : Continuous (fun φ : ℝ =>
          -Real.sin φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
            Real.cos φ * pderivY B (s * Real.cos φ, s * Real.sin φ)) :=
        (Real.continuous_sin.neg.mul ((contDiff_smooth_pderivX hB).continuous.comp hc_pt)).add
          (Real.continuous_cos.mul ((contDiff_smooth_pderivY hB).continuous.comp hc_pt))
      exact (continuous_const.mul hc_hφ).add ((continuous_const.mul hc_exp).mul
        ((Complex.continuous_ofReal.comp hc_dA).add
          (continuous_const.mul (Complex.continuous_ofReal.comp hc_dB))))
    have hftc_phi : ∫ φ in (0 : ℝ)..(2 * Real.pi), hφ' φ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hhφ_deriv φ)
            (hhφ'_cont.intervalIntegrable _ _)]
      dsimp [hφ]
      have hex2pi : Complex.exp (-Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have h1 : -Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            (((-n : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
        rw [h1, Complex.exp_int_mul_two_pi_mul_I (-n)]
      rw [hex2pi, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
      simp
    have hpow_hd : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (s : ℂ) ^ m) s := by
      have hreal : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * s ^ m) s := by
        simpa using hasDerivAt_pow (m + 1) s
      have hc := hreal.ofReal_comp
      have hfn : (fun x : ℝ => ((x ^ (m + 1) : ℝ) : ℂ)) = fun x : ℝ => (x : ℂ) ^ (m + 1) := by
        ext x; exact Complex.ofReal_pow x (m + 1)
      rw [hfn] at hc
      exact hc.congr_deriv (by push_cast; rfl)
    refine (hpow_hd.mul (hderiv s)).congr_deriv ?_
    have hn_eq : (((m + 1 : ℕ) : ℂ)) = (n : ℂ) := by dsimp [n]; norm_cast
    rw [hn_eq]
    -- Combine `(n * s^m) * Φ_n(s) + s^(m+1) * Φ_n'(s) - I * s^m * ∫ hφ' = s^(m+1) * Φ_m(A', B')(s)`:
    have hzero_term : Complex.I * (s : ℂ) ^ m * (∫ φ in (0 : ℝ)..(2 * Real.pi), hφ' φ) = 0 := by
      rw [hftc_phi, mul_zero]
    rw [← sub_zero ((n : ℂ) * (s : ℂ) ^ m * polarFourier n A B s + _), ← hzero_term]
    unfold polarFourier
    have hc_pt : Continuous (fun φ : ℝ => (s * Real.cos φ, s * Real.sin φ)) :=
      (continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)
    have hc_exp : Continuous (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hi1 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((A (s * Real.cos φ, s * Real.sin φ) : ℂ) +
            Complex.I * (B (s * Real.cos φ, s * Real.sin φ) : ℂ)))
        volume 0 (2 * Real.pi) :=
      (hc_exp.mul ((Complex.continuous_ofReal.comp (hA.continuous.comp hc_pt)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hB.continuous.comp hc_pt))))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          (((Real.cos φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
              Real.sin φ * pderivY A (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) +
            Complex.I *
              ((Real.cos φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
                Real.sin φ * pderivY B (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ)))
        volume 0 (2 * Real.pi) := by
      have h1 : Continuous (fun φ : ℝ =>
          Real.cos φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
            Real.sin φ * pderivY A (s * Real.cos φ, s * Real.sin φ)) :=
        (Real.continuous_cos.mul ((contDiff_smooth_pderivX hA).continuous.comp hc_pt)).add
          (Real.continuous_sin.mul ((contDiff_smooth_pderivY hA).continuous.comp hc_pt))
      have h2 : Continuous (fun φ : ℝ =>
          Real.cos φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
            Real.sin φ * pderivY B (s * Real.cos φ, s * Real.sin φ)) :=
        (Real.continuous_cos.mul ((contDiff_smooth_pderivX hB).continuous.comp hc_pt)).add
          (Real.continuous_sin.mul ((contDiff_smooth_pderivY hB).continuous.comp hc_pt))
      exact (hc_exp.mul ((Complex.continuous_ofReal.comp h1).add
        (continuous_const.mul (Complex.continuous_ofReal.comp h2)))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable hφ' volume 0 (2 * Real.pi) := hhφ'_cont.intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
        ← intervalIntegral.integral_sub ((hi1.const_mul _).add (hi2.const_mul _)) (hi3.const_mul _)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [hφ', hφ, A', B']
    have hexp_shift : Complex.exp (-Complex.I * ((m : ℤ) : ℂ) * (φ : ℂ)) =
        Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) := by
      have he : ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) =
          Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [he, ← Complex.exp_add]
      congr 1; dsimp [n]; push_cast; ring
    rw [hexp_shift, pow_succ' (s : ℂ) m]
    generalize Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) = E_φ
    generalize (s : ℂ) ^ m = S_m
    apply Complex.ext <;> simp <;> ring
  -- Step 2: Integrate `t ↦ (t * r)^(m + 1) * Φ_n(t * r)` on `[0, 1]` and cancel `(r : ℂ)^(m + 1)`:
  by_cases hr : r = 0
  · subst hr
    simp only [Complex.ofReal_zero, zero_mul]
    unfold polarFourier
    simp only [zero_mul]
    have hn_ne : -Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
      exact_mod_cast Nat.succ_ne_zero m
    let c0 : ℂ := (A (0, 0) : ℂ) + Complex.I * (B (0, 0) : ℂ)
    have hfn : (fun φ : ℝ =>
        Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (φ : ℂ)) *
          ((A (0, 0) : ℂ) + Complex.I * (B (0, 0) : ℂ))) =
        fun φ : ℝ => c0 * Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (φ : ℂ)) := by
      ext φ; dsimp [c0]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    have hprim : ∀ φ : ℝ,
        HasDerivAt (fun ψ : ℝ =>
          Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (ψ : ℂ)) /
            (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ)))
          (Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (φ : ℂ))) φ := fun φ => by
      have h0 : HasDerivAt (fun ψ : ℝ => (ψ : ℂ)) 1 φ := by
        simpa using (hasDerivAt_id φ).ofReal_comp
      have h1 := (h0.const_mul (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ))).cexp.div_const
        (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ))
      refine h1.congr_deriv ?_
      field_simp [hn_ne]
    have hint_e : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hprim φ) hint_e]
    have hex : Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have h1 : -Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ((-(((m + 1 : ℕ) : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    rw [hex]; simp
  · have hΦ'_cont : Continuous (polarFourier (m : ℤ) A' B') := by
      have hfn : polarFourier (m : ℤ) A' B' =
          fun x : ℝ => ((polarFourier (m : ℤ) A' B' x).re : ℂ) +
            ((polarFourier (m : ℤ) A' B' x).im : ℂ) * Complex.I :=
        funext fun x => (Complex.re_add_im _).symm
      rw [hfn]
      exact (Complex.continuous_ofReal.comp hre'_cd.continuous).add
        ((Complex.continuous_ofReal.comp him'_cd.continuous).mul continuous_const)
    let g_t : ℝ → ℂ := fun t => ((t * r : ℝ) : ℂ) ^ (m + 1) * polarFourier n A B (t * r)
    let g_t' : ℝ → ℂ := fun t =>
      (r : ℂ) * (((t * r : ℝ) : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r))
    have hgt_hd : ∀ t : ℝ, HasDerivAt g_t (g_t' t) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s * r) r t := by
        simpa [one_mul] using (hasDerivAt_id t).mul_const r
      have hc := HasDerivAt.scomp t (hode (t * r)) hlin
      exact hc.congr_deriv (by dsimp [g_t'])
    have hgt'_cont : Continuous g_t' :=
      continuous_const.mul
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).pow (m + 1)).mul
          (hΦ'_cont.comp (continuous_id.mul continuous_const)))
    have hftc_t := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hgt_hd t) (hgt'_cont.intervalIntegrable 0 1)
    dsimp [g_t] at hftc_t
    simp only [one_mul, zero_mul, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero m),
      zero_mul, sub_zero] at hftc_t
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hr_pow_ne : (r : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hr_ne
    apply mul_left_cancel₀ hr_pow_ne
    rw [← hftc_t]
    dsimp [g_t']
    have hpull : (∫ t in (0 : ℝ)..1,
        (r : ℂ) * (((t * r : ℝ) : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r))) =
        (r : ℂ) ^ (m + 1) * ((r : ℂ) * ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r)) := by
      have hfn : (fun t : ℝ =>
          (r : ℂ) * (((t * r : ℝ) : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r))) =
          fun t : ℝ => ((r : ℂ) ^ (m + 1) * (r : ℂ)) *
            ((t : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r)) := by
        ext t; push_cast; ring
      rw [hfn, intervalIntegral.integral_const_mul, mul_assoc]
    exact hpull

private lemma polarFourier_nat_factor (m : ℕ) :
    ∀ {A B : Pt2 → ℝ},
      ContDiff ℝ smoothOrder A → ContDiff ℝ smoothOrder B →
      ∃ ψ : ℝ → ℂ,
        ContDiff ℝ smoothOrder (fun r => (ψ r).re) ∧
        ContDiff ℝ smoothOrder (fun r => (ψ r).im) ∧
        ∀ r : ℝ, polarFourier (m : ℤ) A B r = (r : ℂ) ^ m * ψ r := by
  induction m with
  | zero =>
      intro A B hA hB
      obtain ⟨hre, him, _⟩ := polarFourier_cd_and_deriv 0 hA hB
      exact ⟨polarFourier 0 A B, hre, him, fun r => by rw [Nat.cast_zero, pow_zero, one_mul]⟩
  | succ m ih =>
      intro A B hA hB
      let A' : Pt2 → ℝ := fun p => pderivX A p + pderivY B p
      let B' : Pt2 → ℝ := fun p => pderivX B p - pderivY A p
      have hA' : ContDiff ℝ smoothOrder A' :=
        (contDiff_smooth_pderivX hA).add (contDiff_smooth_pderivY hB)
      have hB' : ContDiff ℝ smoothOrder B' :=
        (contDiff_smooth_pderivX hB).sub (contDiff_smooth_pderivY hA)
      obtain ⟨ψ₀, hre₀, him₀, hfac₀⟩ := ih hA' hB'
      let ψ : ℝ → ℂ := fun r => ∫ t in (0 : ℝ)..1, ((t ^ (2 * m + 1) : ℝ) : ℂ) * ψ₀ (t * r)
      have hη : Continuous (fun t : ℝ => t ^ (2 * m + 1)) := by fun_prop
      have hψ_cont : Continuous ψ₀ := by
        have hfn : ψ₀ = fun x : ℝ => ((ψ₀ x).re : ℂ) + ((ψ₀ x).im : ℂ) * Complex.I :=
          funext fun x => (Complex.re_add_im _).symm
        rw [hfn]
        exact (Complex.continuous_ofReal.comp hre₀.continuous).add
          ((Complex.continuous_ofReal.comp him₀.continuous).mul continuous_const)
      have hint : ∀ r : ℝ,
          IntervalIntegrable (fun t : ℝ => ((t ^ (2 * m + 1) : ℝ) : ℂ) * ψ₀ (t * r)) volume 0 1 :=
        fun r => ((Complex.continuous_ofReal.comp hη).mul
          (hψ_cont.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
      have hre_eq : (fun r => (ψ r).re) =
          fun r => ∫ t in (0 : ℝ)..1, t ^ (2 * m + 1) * (ψ₀ (t * r)).re := by
        ext r; dsimp [ψ]
        have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hint r)
        dsimp [Complex.reCLM_apply] at hcomm
        rw [← hcomm]
        exact intervalIntegral.integral_congr fun t _ => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have him_eq : (fun r => (ψ r).im) =
          fun r => ∫ t in (0 : ℝ)..1, t ^ (2 * m + 1) * (ψ₀ (t * r)).im := by
        ext r; dsimp [ψ]
        have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hint r)
        dsimp [Complex.imCLM_apply] at hcomm
        rw [← hcomm]
        exact intervalIntegral.integral_congr fun t _ => by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      refine ⟨ψ, hre_eq ▸ contDiff_int01_mul hη hre₀,
        him_eq ▸ contDiff_int01_mul hη him₀, fun r => ?_⟩
      have hm1 : (↑(m + 1) : ℤ) = ((m + 1 : ℕ) : ℤ) := rfl
      rw [polarFourier_succ m hA hB r]
      dsimp only [A', B'] at hfac₀
      dsimp only [ψ]
      simp_rw [hfac₀]
      have hpull : (∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (m + 1) * (((t * r : ℝ) : ℂ) ^ m * ψ₀ (t * r))) =
          (r : ℂ) ^ m * ∫ t in (0 : ℝ)..1, ((t ^ (2 * m + 1) : ℝ) : ℂ) * ψ₀ (t * r) := by
        have hfn : (fun t : ℝ => (t : ℂ) ^ (m + 1) * (((t * r : ℝ) : ℂ) ^ m * ψ₀ (t * r))) =
            fun t : ℝ => (r : ℂ) ^ m * (((t ^ (2 * m + 1) : ℝ) : ℂ) * ψ₀ (t * r)) := by
          ext t
          have ht : ((t ^ (2 * m + 1) : ℝ) : ℂ) = (t : ℂ) ^ (2 * m + 1) :=
            Complex.ofReal_pow t (2 * m + 1)
          have htr : ((t * r : ℝ) : ℂ) ^ m = (t : ℂ) ^ m * (r : ℂ) ^ m := by
            rw [Complex.ofReal_mul, mul_pow]
          rw [ht, htr]
          have h2m1 : 2 * m + 1 = (m + 1) + m := by omega
          rw [h2m1, pow_add]
          ring
        rw [hfn, intervalIntegral.integral_const_mul]
      rw [hpull]; ring

private lemma polarEvenFourier_factor (d : ℤ) {A B : Pt2 → ℝ}
    (hA : ContDiff ℝ smoothOrder A) (hB : ContDiff ℝ smoothOrder B)
    (hA_ht : ∀ p : Pt2, A (halfTurn2 p) = A p)
    (hB_ht : ∀ p : Pt2, B (halfTurn2 p) = B p) :
    ∃ ψ : ℝ → ℂ,
      ContDiff ℝ smoothOrder (fun r => (ψ r).re) ∧
      ContDiff ℝ smoothOrder (fun r => (ψ r).im) ∧
      (∀ r : ℝ, ψ (-r) = ψ r) ∧
      ∀ r : ℝ, polarFourier (2 * d) A B r = (r : ℂ) ^ (2 * d.natAbs) * ψ r := by
  have heven_Φ : ∀ (n : ℤ) (r : ℝ), polarFourier n A B (-r) = polarFourier n A B r := by
    intro n r
    unfold polarFourier
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hpt : (-r * Real.cos φ, -r * Real.sin φ) = halfTurn2 (r * Real.cos φ, r * Real.sin φ) := by
      ext <;> (dsimp [halfTurn2]; ring)
    rw [hpt, hA_ht, hB_ht]
  have hraw : ∃ ψ₀ : ℝ → ℂ,
      ContDiff ℝ smoothOrder (fun r => (ψ₀ r).re) ∧
      ContDiff ℝ smoothOrder (fun r => (ψ₀ r).im) ∧
      ∀ r : ℝ, polarFourier (2 * d) A B r = (r : ℂ) ^ (2 * d.natAbs) * ψ₀ r := by
    by_cases hd : 0 ≤ d
    · have hd_eq : 2 * d = ((2 * d.natAbs : ℕ) : ℤ) := by omega
      rw [hd_eq]
      exact polarFourier_nat_factor (2 * d.natAbs) hA hB
    · push Not at hd
      have hd_eq : 2 * d = -(((2 * d.natAbs : ℕ) : ℤ)) := by omega
      obtain ⟨ψ₁, hre₁, him₁, hfac₁⟩ :=
        polarFourier_nat_factor (2 * d.natAbs) hA hB.neg
      have hconj : ∀ r : ℝ,
          polarFourier (2 * d) A B r = starRingEnd ℂ (polarFourier ((2 * d.natAbs : ℕ) : ℤ) A (fun p => -B p) r) := by
        intro r
        rw [hd_eq]
        unfold polarFourier
        have hc_pt : Continuous (fun φ : ℝ => (r * Real.cos φ, r * Real.sin φ)) :=
          (continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)
        have hint : IntervalIntegrable
            (fun φ : ℝ => Complex.exp (-Complex.I * (((2 * d.natAbs : ℕ) : ℤ) : ℂ) * (φ : ℂ)) *
              ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
                Complex.I * ((-B (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ)))
            volume 0 (2 * Real.pi) :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            ((Complex.continuous_ofReal.comp (hA.continuous.comp hc_pt)).add
              (continuous_const.mul
                (Complex.continuous_ofReal.comp (hB.neg.continuous.comp hc_pt))))).intervalIntegrable _ _
        have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
        change (∫ φ in (0 : ℝ)..(2 * Real.pi),
            starRingEnd ℂ (Complex.exp (-Complex.I * (((2 * d.natAbs : ℕ) : ℤ) : ℂ) * (φ : ℂ)) *
              ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
                Complex.I * ((-B (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ)))) =
          starRingEnd ℂ (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (((2 * d.natAbs : ℕ) : ℤ) : ℂ) * (φ : ℂ)) *
              ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
                Complex.I * ((-B (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ))) at hcomm
        rw [← hcomm]
        refine intervalIntegral.integral_congr fun φ _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        congr 1
        · congr 1
          simp only [map_mul, map_neg, Complex.conj_I, map_intCast, map_natCast,
            Complex.conj_ofReal, neg_neg]; push_cast; ring
        · apply Complex.ext <;> simp
      refine ⟨fun r => starRingEnd ℂ (ψ₁ r), ?_, ?_, fun r => ?_⟩
      · simpa using hre₁
      · simpa using him₁.neg
      · rw [hconj r, hfac₁ r, map_mul, map_pow, Complex.conj_ofReal]
  obtain ⟨ψ₀, hre₀, him₀, hfac₀⟩ := hraw
  let ψ : ℝ → ℂ := fun r => ((1 / 2 : ℝ) : ℂ) * (ψ₀ r + ψ₀ (-r))
  have hneg_cd : ContDiff ℝ smoothOrder (fun r : ℝ => -r) := contDiff_id.neg
  have hre_cd : ContDiff ℝ smoothOrder (fun r => (ψ r).re) := by
    have hfn : (fun r => (ψ r).re) = fun r => (1 / 2 : ℝ) * ((ψ₀ r).re + (ψ₀ (-r)).re) := by
      ext r; dsimp [ψ]; simp [Complex.mul_re]
    rw [hfn]; exact contDiff_const.mul (hre₀.add (hre₀.comp hneg_cd))
  have him_cd : ContDiff ℝ smoothOrder (fun r => (ψ r).im) := by
    have hfn : (fun r => (ψ r).im) = fun r => (1 / 2 : ℝ) * ((ψ₀ r).im + (ψ₀ (-r)).im) := by
      ext r; dsimp [ψ]; simp [Complex.mul_im]
    rw [hfn]; exact contDiff_const.mul (him₀.add (him₀.comp hneg_cd))
  refine ⟨ψ, hre_cd, him_cd, fun r => by dsimp [ψ]; rw [neg_neg, add_comm], fun r => ?_⟩
  have h1 := hfac₀ r
  have h2 := hfac₀ (-r)
  rw [heven_Φ (2 * d) r] at h2
  have hpow_even : ((-r : ℝ) : ℂ) ^ (2 * d.natAbs) = (r : ℂ) ^ (2 * d.natAbs) := by
    rw [pow_mul, pow_mul]; push_cast; rw [neg_sq]
  rw [hpow_even] at h2
  dsimp [ψ]
  push_cast
  linear_combination ((1 / 2 : ℂ)) * h1 + ((1 / 2 : ℂ)) * h2

private lemma hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {a b : ℝ}
    {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hg' : ContinuousOn g' (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) :
    ∀ x ∈ Set.Icc a b, HasDerivWithinAt g (g' x) (Set.Icc a b) x := by
  have hftc : ∀ z ∈ Set.Icc a b, g z = g a + ∫ t in a..z, g' t := by
    intro z hz
    have hc : ContinuousOn g (Set.uIcc a z) := by
      rw [Set.uIcc_of_le hz.1]; exact hg.mono (Set.Icc_subset_Icc_right hz.2)
    have hdz : ∀ t ∈ Set.Ioo (min a z) (max a z), HasDerivWithinAt g (g' t) (Set.Ioi t) t := by
      rw [min_eq_left hz.1, max_eq_right hz.1]
      exact fun t ht => (hd t ⟨ht.1, lt_of_lt_of_le ht.2 hz.2⟩).hasDerivWithinAt
    have hi : IntervalIntegrable g' MeasureTheory.volume a z :=
      (hg'.mono (by rw [Set.uIcc_of_le hz.1]; exact Set.Icc_subset_Icc_right hz.2)).intervalIntegrable
    linarith [intervalIntegral.integral_eq_sub_of_hasDeriv_right hc hdz hi]
  intro x hx
  rw [hasDerivWithinAt_iff_tendsto]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousWithinAt_iff.mp (hg' x hx) (ε / 2) hε2
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  by_cases hyx : y = x
  · subst hyx; simp [hε]
  · have hsub : g y - g x - (y - x) • g' x = ∫ t in x..y, (g' t - g' x) := by
      have hi1 : IntervalIntegrable g' MeasureTheory.volume a x :=
        (hg'.mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
      have hi2 : IntervalIntegrable g' MeasureTheory.volume x y :=
        (hg'.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hconst : ∫ _ in x..y, g' x = (y - x) * g' x := by simp
      rw [hftc y hy, hftc x hx, smul_eq_mul,
          intervalIntegral.integral_sub hi2 intervalIntegrable_const, hconst]
      linarith
    have hle : ∀ t ∈ Set.uIoc x y, ‖g' t - g' x‖ ≤ ε / 2 := fun t ht => by
      have ht_Icc : t ∈ Set.Icc a b := Set.uIcc_subset_Icc hx hy (Set.uIoc_subset_uIcc ht)
      have htd : dist t x < δ := by
        rw [Real.dist_eq] at hxy ⊢
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_lt] at hxy ⊢; exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
        · rw [abs_lt] at hxy ⊢; exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
      exact le_of_lt (by simpa [Real.dist_eq] using hosc ht_Icc htd)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hle
    have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    rw [hsub]
    calc ‖y - x‖⁻¹ * ‖∫ t in x..y, (g' t - g' x)‖
        ≤ ‖y - x‖⁻¹ * ((ε / 2) * |y - x|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (norm_nonneg _))
      _ = ε / 2 := by rw [← Real.norm_eq_abs]; field_simp [hne]
      _ < ε := half_lt_self hε

private lemma evenSmooth_divR_props {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ smoothOrder ψ) (hev : ∀ x : ℝ, ψ (-x) = ψ x) :
    ∃ ψ₁ : ℝ → ℝ,
      ContDiff ℝ smoothOrder ψ₁ ∧
      (∀ x : ℝ, ψ₁ (-x) = ψ₁ x) ∧
      ∀ x : ℝ, deriv ψ x = x * ψ₁ x := by
  have hd1_cd : ContDiff ℝ smoothOrder (deriv ψ) := by
    have h := (contDiffOn_univ.mpr hψ).derivWithin uniqueDiffOn_univ
      (m := smoothOrder) (by simp [smoothOrder])
    rw [derivWithin_univ] at h
    exact contDiffOn_univ.mp h
  have hd2_cd : ContDiff ℝ smoothOrder (deriv (deriv ψ)) := by
    have h := (contDiffOn_univ.mpr hd1_cd).derivWithin uniqueDiffOn_univ
      (m := smoothOrder) (by simp [smoothOrder])
    rw [derivWithin_univ] at h
    exact contDiffOn_univ.mp h
  have hd1_odd : ∀ y : ℝ, deriv ψ (-y) = -deriv ψ y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => ψ (-x)) (-deriv ψ (-y)) y := by
      have hc := HasDerivAt.comp (h₂ := ψ) (h := fun x : ℝ => -x) y
        ((hψ.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt)
        (hasDerivAt_id y).neg
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => ψ (-x)) (deriv ψ y) y := by
      rw [show (fun x : ℝ => ψ (-x)) = ψ from funext hev]
      exact (hψ.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt
    linarith [h1.unique h2]
  have hd1_zero : deriv ψ 0 = 0 := by
    have h0 := hd1_odd 0; rw [neg_zero] at h0; linarith
  have hd2_even : ∀ y : ℝ, deriv (deriv ψ) (-y) = deriv (deriv ψ) y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => deriv ψ (-x)) (-deriv (deriv ψ) (-y)) y := by
      have hc := HasDerivAt.comp (h₂ := deriv ψ) (h := fun x : ℝ => -x) y
        ((hd1_cd.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt)
        (hasDerivAt_id y).neg
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => deriv ψ (-x)) (-deriv (deriv ψ) y) y := by
      rw [show (fun x : ℝ => deriv ψ (-x)) = fun x => -deriv ψ x from funext hd1_odd]
      exact ((hd1_cd.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt).neg
    linarith [h1.unique h2]
  let ψ₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, deriv (deriv ψ) (t * x)
  have hψ₁_cd : ContDiff ℝ smoothOrder ψ₁ := by
    have hfn : ψ₁ = fun x => ∫ t in (0 : ℝ)..1, (1 : ℝ) * deriv (deriv ψ) (t * x) := by
      ext x; simp [ψ₁]
    rw [hfn]; exact contDiff_int01_mul continuous_const hd2_cd
  refine ⟨ψ₁, hψ₁_cd, fun x => ?_, fun x => ?_⟩
  · dsimp [ψ₁]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_neg, hd2_even]
  · dsimp [ψ₁]
    rw [← intervalIntegral.integral_const_mul]
    have hhd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => deriv ψ (s * x))
        (x * deriv (deriv ψ) (t * x)) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s * x) x t := by
        simpa [one_mul] using (hasDerivAt_id t).mul_const x
      have hc := HasDerivAt.comp (h₂ := deriv ψ) (h := fun s : ℝ => s * x) t
        ((hd1_cd.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt) hlin
      exact hc.congr_deriv (by ring)
    have hcont : Continuous (fun t : ℝ => x * deriv (deriv ψ) (t * x)) :=
      continuous_const.mul (hd2_cd.continuous.comp (continuous_id.mul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hhd t)
          (hcont.intervalIntegrable 0 1)]
    simp [hd1_zero]

private lemma contDiffOn_even_comp_sqrt_right {a b : ℝ} (hab : a < b)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ smoothOrder u U)
    (hu_pos : ∀ z ∈ Set.Ico a b, 0 < u z) :
    ∀ {ψ : ℝ → ℝ}, ContDiff ℝ smoothOrder ψ → (∀ x : ℝ, ψ (-x) = ψ x) →
      ContDiffOn ℝ smoothOrder (fun z => ψ (Real.sqrt (u z))) (Set.Icc a b) := by
  have hU_uniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hdu_cd : ContDiffOn ℝ smoothOrder (deriv u) U :=
    (hu.derivWithin hU.uniqueDiffOn (m := smoothOrder) (by simp [smoothOrder])).congr
      fun z hz => (derivWithin_of_isOpen hU hz).symm
  have hnat : ∀ (n : ℕ) {ψ : ℝ → ℝ}, ContDiff ℝ smoothOrder ψ → (∀ x : ℝ, ψ (-x) = ψ x) →
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun z => ψ (Real.sqrt (u z))) (Set.Icc a b) := by
    intro n
    induction n with
    | zero =>
        intro ψ hψ _
        rw [Nat.cast_zero, contDiffOn_zero]
        exact hψ.continuous.comp_continuousOn
          (Real.continuous_sqrt.comp_continuousOn (hu.continuousOn.mono hsub))
    | succ n ih =>
        intro ψ hψ hev
        obtain ⟨ψ₁, hψ₁_cd, hψ₁_ev, hψ₁_eq⟩ := evenSmooth_divR_props hψ hev
        let g : ℝ → ℝ := fun z => ψ (Real.sqrt (u z))
        let g' : ℝ → ℝ := fun z => ((1 / 2 : ℝ) * deriv u z) * ψ₁ (Real.sqrt (u z))
        have hg_cont : ContinuousOn g (Set.Icc a b) :=
          hψ.continuous.comp_continuousOn
            (Real.continuous_sqrt.comp_continuousOn (hu.continuousOn.mono hsub))
        have hg'_cd : ContDiffOn ℝ (n : WithTop ℕ∞) g' (Set.Icc a b) :=
          ((contDiffOn_const.mul (hdu_cd.mono hsub)).of_le
            (WithTop.coe_le_coe.mpr le_top)).mul (ih hψ₁_cd hψ₁_ev)
        have hd_ioo : ∀ z ∈ Set.Ioo a b, HasDerivAt g (g' z) z := by
          intro z hz
          have hpos : 0 < u z := hu_pos z ⟨le_of_lt hz.1, hz.2⟩
          have hr_ne : Real.sqrt (u z) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have hdu_z : HasDerivAt u (deriv u z) z :=
            ((hu.contDiffAt (hU.mem_nhds (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩))).differentiableAt
              (by simp [smoothOrder])).hasDerivAt
          have hsqrt_z : HasDerivAt (fun y => Real.sqrt (u y))
              (deriv u z / (2 * Real.sqrt (u z))) z := hdu_z.sqrt hpos.ne'
          have hc := ((hψ.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt).comp z hsqrt_z
          refine hc.congr_deriv ?_
          rw [hψ₁_eq (Real.sqrt (u z))]
          dsimp [g']; field_simp [hr_ne]
        have hd_icc := hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hg_cont hg'_cd.continuousOn hd_ioo
        have hcast : (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 := by norm_cast
        rw [hcast, contDiffOn_succ_iff_derivWithin hU_uniq]
        refine ⟨fun z hz => (hd_icc z hz).differentiableWithinAt,
          fun htop => absurd htop (by simp), ?_⟩
        exact hg'_cd.congr fun z hz => (hd_icc z hz).derivWithin (hU_uniq z hz)
  intro ψ hψ hev
  exact contDiffOn_infty.mpr fun n => hnat n hψ hev

private lemma contDiffOn_even_comp_cylRadius (b : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ smoothOrder ψ) (hev : ∀ x : ℝ, ψ (-x) = ψ x) :
    ContDiffOn ℝ smoothOrder
      (fun z => ψ (cylThetaExp b true z * cylRho true z)) (Set.Icc (-1 / 2 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder
      (fun z => ψ (cylThetaExp b false z * cylRho false z)) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
  let uN : ℝ → ℝ := fun z => (cylThetaExp b true z) ^ 2 * (1 - z) / (1 + z)
  have huN_cd : ContDiffOn ℝ smoothOrder uN (Set.Ioo (-1 : ℝ) 2) := by
    have hex : ContDiff ℝ smoothOrder (cylThetaExp b true) := by
      unfold cylThetaExp; fun_prop
    exact (((hex.pow 2).mul (by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ => 1 - z)).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ => 1 + z).contDiffOn)
      fun z hz => by linarith [hz.1]
  have huN_pos : ∀ z ∈ Set.Ico (-1 / 2 : ℝ) 1, 0 < uN z := fun z hz => by
    dsimp [uN]
    have hE : 0 < cylThetaExp b true z := Real.exp_pos _
    have h1 : 0 < 1 - z := by linarith [hz.2]
    have h2 : 0 < 1 + z := by linarith [hz.1]
    positivity
  have hN_eq : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) 1,
      Real.sqrt (uN z) = cylThetaExp b true z * cylRho true z := by
    intro z hz
    dsimp [uN, cylRho, poleSign]
    have hE : 0 ≤ (cylThetaExp b true z) ^ 2 := sq_nonneg _
    have hE_pos : 0 ≤ cylThetaExp b true z := (Real.exp_pos _).le
    rw [one_mul, mul_div_assoc, Real.sqrt_mul hE, Real.sqrt_sq hE_pos]
  have hN : ContDiffOn ℝ smoothOrder
      (fun z => ψ (cylThetaExp b true z * cylRho true z)) (Set.Icc (-1 / 2 : ℝ) 1) :=
    (contDiffOn_even_comp_sqrt_right (by norm_num) isOpen_Ioo
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) huN_cd huN_pos hψ hev).congr
      fun z hz => congrArg ψ (hN_eq z hz).symm
  -- South pole `z ∈ [-1, 1/2]` via `y = -z ∈ [-1/2, 1]`:
  let uS_flip : ℝ → ℝ := fun y => (cylThetaExp b false (-y)) ^ 2 * (1 - y) / (1 + y)
  have huS_cd : ContDiffOn ℝ smoothOrder uS_flip (Set.Ioo (-1 : ℝ) 2) := by
    have hex : ContDiff ℝ smoothOrder (fun y : ℝ => cylThetaExp b false (-y)) := by
      unfold cylThetaExp; fun_prop
    exact (((hex.pow 2).mul (by fun_prop : ContDiff ℝ smoothOrder fun y : ℝ => 1 - y)).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun y : ℝ => 1 + y).contDiffOn)
      fun y hy => by linarith [hy.1]
  have huS_pos : ∀ y ∈ Set.Ico (-1 / 2 : ℝ) 1, 0 < uS_flip y := fun y hy => by
    dsimp [uS_flip]
    have hE : 0 < cylThetaExp b false (-y) := Real.exp_pos _
    have h1 : 0 < 1 - y := by linarith [hy.2]
    have h2 : 0 < 1 + y := by linarith [hy.1]
    positivity
  have hS_flip := contDiffOn_even_comp_sqrt_right (by norm_num) isOpen_Ioo
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) huS_cd huS_pos hψ hev
  have hneg_maps : MapsTo (fun z : ℝ => -z) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) (Set.Icc (-1 / 2 : ℝ) 1) :=
    fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hS : ContDiffOn ℝ smoothOrder
      (fun z => ψ (cylThetaExp b false z * cylRho false z)) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
    refine (hS_flip.comp contDiff_id.neg.contDiffOn hneg_maps).congr fun z _ => ?_
    change ψ (cylThetaExp b false z * cylRho false z) = ψ (Real.sqrt (uS_flip (-z)))
    congr 1
    dsimp [uS_flip, cylRho, poleSign]
    rw [neg_neg]
    have hE : 0 ≤ (cylThetaExp b false z) ^ 2 := sq_nonneg _
    have hE_pos : 0 ≤ cylThetaExp b false z := (Real.exp_pos _).le
    have h1 : 1 - -1 * z = 1 - -z := by ring
    have h2 : 1 + -1 * z = 1 + -z := by ring
    rw [h1, h2, mul_div_assoc, Real.sqrt_mul hE, Real.sqrt_sq hE_pos]
  exact ⟨hN, hS⟩

private lemma contDiffOn_Icc_glue_zero {qS qN : ℝ → ℂ}
    (hS : ContDiffOn ℝ smoothOrder qS (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)))
    (hN : ContDiffOn ℝ smoothOrder qN (Set.Icc (-1 / 2 : ℝ) 1))
    (heq : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), qS z = qN z) :
    let q : ℝ → ℂ := fun z => if z ≤ 0 then qS z else qN z
    ContDiffOn ℝ smoothOrder q (Set.Icc (-1 : ℝ) 1) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, (z ≤ 0 → q z = qS z) ∧ (0 ≤ z → q z = qN z)) := by
  intro q
  refine ⟨fun x hx => ?_, fun z _ => ⟨fun hle => by dsimp [q]; split_ifs; rfl, fun hge => ?_⟩⟩
  · by_cases hx_lt : x < (1 / 4 : ℝ)
    · have hx_S : x ∈ Set.Icc (-1 : ℝ) (1 / 2 : ℝ) := ⟨hx.1, by linarith⟩
      have hnhds_sub : Set.Icc (-1 : ℝ) 1 ∩ Set.Iio (1 / 4 : ℝ) ⊆ Set.Icc (-1 : ℝ) (1 / 2 : ℝ) :=
        fun z hz => ⟨hz.1.1, by linarith [Set.mem_Iio.mp hz.2]⟩
      have hmem : Set.Icc (-1 : ℝ) 1 ∩ Set.Iio (1 / 4 : ℝ) ∈ 𝓝[Set.Icc (-1 : ℝ) 1] x :=
        inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hx_lt)
      have hev : q =ᶠ[𝓝[Set.Icc (-1 : ℝ) 1] x] qS := by
        filter_upwards [hmem] with z hz
        dsimp [q]
        split_ifs with hle
        · rfl
        · push Not at hle
          exact (heq z ⟨by linarith, by linarith [Set.mem_Iio.mp hz.2]⟩).symm
      exact ((hS x hx_S).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem hnhds_sub)).congr_of_eventuallyEq hev (by
          dsimp [q]; split_ifs with hle
          · rfl
          · push Not at hle; exact (heq x ⟨by linarith, by linarith⟩).symm)
    · have hx_gt : (-1 / 4 : ℝ) < x := by linarith
      have hx_N : x ∈ Set.Icc (-1 / 2 : ℝ) 1 := ⟨by linarith, hx.2⟩
      have hnhds_sub : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioi (-1 / 4 : ℝ) ⊆ Set.Icc (-1 / 2 : ℝ) 1 :=
        fun z hz => ⟨by linarith [Set.mem_Ioi.mp hz.2], hz.1.2⟩
      have hmem : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioi (-1 / 4 : ℝ) ∈ 𝓝[Set.Icc (-1 : ℝ) 1] x :=
        inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hx_gt)
      have hev : q =ᶠ[𝓝[Set.Icc (-1 : ℝ) 1] x] qN := by
        filter_upwards [hmem] with z hz
        dsimp [q]
        split_ifs with hle
        · exact heq z ⟨by linarith [Set.mem_Ioi.mp hz.2], by linarith⟩
        · rfl
      exact ((hN x hx_N).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem hnhds_sub)).congr_of_eventuallyEq hev (by
          dsimp [q]; split_ifs with hle
          · exact heq x ⟨by linarith, by linarith⟩
          · rfl)
  · dsimp [q]
    split_ifs with hle
    · have hz0 : z = 0 := le_antisymm hle hge
      subst hz0
      exact heq 0 ⟨by norm_num, by norm_num⟩
    · rfl

private lemma contDiffOn_complex_of_re_im {s : Set ℝ} {f : ℝ → ℂ}
    (hre : ContDiffOn ℝ smoothOrder (fun z => (f z).re) s)
    (him : ContDiffOn ℝ smoothOrder (fun z => (f z).im) s) :
    ContDiffOn ℝ smoothOrder f s := by
  have hfn : f = fun z => ((f z).re : ℂ) + ((f z).im : ℂ) * Complex.I :=
    funext fun z => (Complex.re_add_im _).symm
  rw [hfn]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hre).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn him).mul contDiffOn_const)

/-- **Global `C^∞([-1, 1])` Pole Factorization of All Azimuthal Helicity and Scalar Modes (`m = 2k`)**:
For any `halfTurn2`-even `f₁, f₂, g₀ : SmoothSphereFn`, `b ∈ (-1, 1)`, and `k : ℤ` (`m = 2k`),
the `m`-th azimuthal Fourier modes of `uH = g22⁻¹ Hc22`, `vH = sdet⁻¹ Hc23` (`ap = (uH - i vH)/2`,
`am = (uH + i vH)/2`), and `ωc` factor across `(-1, 1)` with globally `C^∞([-1, 1])` quotients
`q_p, q_m, q_ω : ℝ → ℂ`:
- `ap(z) = (1 - z)^{|k + 1|} (1 + z)^{|k - 1|} q_p(z)`,
- `am(z) = (1 - z)^{|k - 1|} (1 + z)^{|k + 1|} q_m(z)`,
- `cω(z) = (1 - z²)^{|k|} q_ω(z)`. -/
lemma cylMode1D_helicity_and_omega_pole_factor (b : ℝ)
    (W₀ : Sym2KillingL) (g₀ : SmoothSphereFn)
    (hW_ht : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (W₀ a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • W₀ a d)
    (hW_ch : ∀ (c : Bool) (d e : Fin 3) (q : Pt2),
      let W22 := fun q' => (1 / 2 : ℝ) *
        (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
         planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
      let W23 := planar23OfKilling c (fun a m => (W₀ a m).chart c)
      (W₀ d e).chart c q =
        killingChartOfPlanar c W22 W23 (fun q' => -W22 q') d e q)
    (hg₀ : SmoothSphereFn.halfTurnLinear g₀ = g₀)
    (k : ℤ) :
    let H := unifPullSym2Smooth b W₀
    let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
    let m : ℤ := 2 * k
    let c22 := cylMode1D m (cylPullH22 H true)
    let c23 := cylMode1D m (cylPullH23 H true)
    let cω := cylMode1D m (cylPullOmega ω_in true)
    let ap : ℝ → ℂ := fun z =>
      (((cylKerrG22_1D b z : ℂ))⁻¹ * c22 z - Complex.I * (((cylKerrSdet b : ℂ))⁻¹ * c23 z)) / 2
    let am : ℝ → ℂ := fun z =>
      (((cylKerrG22_1D b z : ℂ))⁻¹ * c22 z + Complex.I * (((cylKerrSdet b : ℂ))⁻¹ * c23 z)) / 2
    ∃ (q_p q_m q_ω : ℝ → ℂ),
      ContDiffOn ℝ smoothOrder q_p (Set.Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ smoothOrder q_m (Set.Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ smoothOrder q_ω (Set.Icc (-1 : ℝ) 1) ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        ap z = ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z ∧
        am z = ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z ∧
        cω z = ((1 - z ^ 2 : ℝ) : ℂ) ^ k.natAbs * q_ω z) := by
  intro H ω_in m c22 c23 cω ap am
  -- Smoothness and `halfTurn2`-evenness of `(W22 c, W23 c)` and `g₀.chart c`:
  let W22 : Bool → Pt2 → ℝ := fun c q' => (1 / 2 : ℝ) *
    (planar22OfKilling c (fun a d => (W₀ a d).chart c) q' -
     planar33OfKilling c (fun a d => (W₀ a d).chart c) q')
  let W23 : Bool → Pt2 → ℝ := fun c => planar23OfKilling c (fun a d => (W₀ a d).chart c)
  have hW_cd : ∀ c : Bool, ContDiff ℝ smoothOrder (W22 c) ∧ ContDiff ℝ smoothOrder (W23 c) := by
    intro c
    have hcd := fun a d => (W₀ a d).smooth c
    have hwt : ContDiff ℝ smoothOrder (fun q : Pt2 => 16 / (1 + normSq2 q) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun q => pow_ne_zero 4 (one_add_normSq2_ne_zero q)
    have hp22 : ContDiff ℝ smoothOrder (planar22OfKilling c (fun a d => (W₀ a d).chart c)) :=
      hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d))
    have hp23 : ContDiff ℝ smoothOrder (planar23OfKilling c (fun a d => (W₀ a d).chart c)) :=
      hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d))
    have hp33 : ContDiff ℝ smoothOrder (planar33OfKilling c (fun a d => (W₀ a d).chart c)) :=
      hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))
    exact ⟨contDiff_const.mul (hp22.sub hp33), hp23⟩
  have hW_even : ∀ (c : Bool) (p : Pt2),
      W22 c (halfTurn2 p) = W22 c p ∧ W23 c (halfTurn2 p) = W23 c p := by
    intro c p
    obtain ⟨e22, e23, e33⟩ := planarOfKilling_halfTurn2 c W₀ hW_ht p
    exact ⟨by dsimp [W22]; rw [e22, e33], e23⟩
  have hg₀_even : ∀ (c : Bool) (p : Pt2), g₀.chart c (halfTurn2 p) = g₀.chart c p := fun c p => by
    change (SmoothSphereFn.halfTurnLinear g₀).chart c p = g₀.chart c p
    rw [hg₀]
  have hcd_pull := contDiffOn_cylPullH_and_omega le_rfl H ω_in true
  -- Integral representations of `ap z`, `am z`, `cω z` on `(-1, 1)`:
  have hap_am_int : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      ap z = ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((((cylKerrG22_1D b z)⁻¹ * cylPullH22 H true (mkVec4 0 1 z φ) : ℝ) : ℂ) -
            Complex.I * (((cylKerrSdet b)⁻¹ * cylPullH23 H true (mkVec4 0 1 z φ) : ℝ) : ℂ)) / 2 ∧
      am z = ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((((cylKerrG22_1D b z)⁻¹ * cylPullH22 H true (mkVec4 0 1 z φ) : ℝ) : ℂ) +
            Complex.I * (((cylKerrSdet b)⁻¹ * cylPullH23 H true (mkVec4 0 1 z φ) : ℝ) : ℂ)) / 2 := by
    intro z hz
    have hz_abs : |z| < 1 := abs_lt.mpr hz
    have hcont : ∀ F : Vec4 → ℝ, ContDiffOn ℝ smoothOrder F cylBand4 →
        IntervalIntegrable
          (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (F (mkVec4 0 1 z φ) : ℂ))
          volume 0 (2 * Real.pi) := by
      intro F hF
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => F (mkVec4 0 1 z φ)) =
          fun φ : ℝ => F (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      have hcF : Continuous (fun φ : ℝ => F (mkVec4 0 1 z φ)) := by
        rw [hfn]; exact hF.continuousOn.comp_continuous hlin fun _ => by
          change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1
          simpa [mkVec4, basisVec4_apply] using hz_abs
      exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp hcF)).intervalIntegrable _ _
    have hi22 := hcont _ hcd_pull.1
    have hi23 := hcont _ hcd_pull.2.1
    dsimp only [ap, am, c22, c23, cylMode1D, azimCoeff]
    refine ⟨?_, ?_⟩
    · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hi22.const_mul _) ((hi23.const_mul _).const_mul _),
          ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun φ _ => by push_cast; ring
    · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hi22.const_mul _) ((hi23.const_mul _).const_mul _),
          ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun φ _ => by push_cast; ring
  -- Prefactor smoothness on `[-1/2, 1]` (`c = true`) and `[-1, 1/2]` (`c = false`):
  have hpreN_cd : ContDiffOn ℝ smoothOrder (cylHelicityPrefactor b true) (Set.Icc (-1 / 2 : ℝ) 1) := by
    unfold cylHelicityPrefactor cylThetaExp; dsimp [poleSign]
    refine (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        8 * (1 + 1 * z) ^ 2 *
          ((1 + 1 * z) + (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 2 * (1 - 1 * z)) ^ 2).contDiffOn)
      fun z hz => ?_)
    have h1 : 0 < 1 + 1 * z := by linarith [hz.1]
    have h2 : 0 ≤ (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 2 * (1 - 1 * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.2])
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1.ne'))
      (pow_ne_zero 2 (by linarith))
  have hpreS_cd : ContDiffOn ℝ smoothOrder (cylHelicityPrefactor b false) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
    unfold cylHelicityPrefactor cylThetaExp; dsimp [poleSign]
    refine (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        8 * (1 + -1 * z) ^ 2 *
          ((1 + -1 * z) + (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 2 * (1 - -1 * z)) ^ 2).contDiffOn)
      fun z hz => ?_)
    have h1 : 0 < 1 + -1 * z := by linarith [hz.2]
    have h2 : 0 ≤ (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 2 * (1 - -1 * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.1])
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1.ne'))
      (pow_ne_zero 2 (by linarith))
  have homN_cd : ContDiffOn ℝ smoothOrder (cylOmegaPrefactor b true) (Set.Icc (-1 / 2 : ℝ) 1) := by
    unfold cylOmegaPrefactor cylThetaExp; dsimp [poleSign]
    refine (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        ((1 + 1 * z) + (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 2 * (1 - 1 * z)) ^ 4).contDiffOn)
      fun z hz => ?_).neg
    have h1 : 0 < 1 + 1 * z := by linarith [hz.1]
    have h2 : 0 ≤ (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 2 * (1 - 1 * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.2])
    exact pow_ne_zero 4 (by linarith)
  have homS_cd : ContDiffOn ℝ smoothOrder (cylOmegaPrefactor b false) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
    unfold cylOmegaPrefactor cylThetaExp; dsimp [poleSign]
    refine (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        ((1 + -1 * z) + (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 2 * (1 - -1 * z)) ^ 4).contDiffOn)
      fun z hz => ?_).neg
    have h1 : 0 < 1 + -1 * z := by linarith [hz.2]
    have h2 : 0 ≤ (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 2 * (1 - -1 * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.1])
    exact pow_ne_zero 4 (by linarith)
  -- Helper building a single glued `C^∞([-1, 1])` quotient given North/South `polarEvenFourier` data:
  have hbuild : ∀ (aN aS : ℕ) (f : ℝ → ℂ)
      (preN preS : ℝ → ℝ)
      (hpreN : ContDiffOn ℝ smoothOrder preN (Set.Icc (-1 / 2 : ℝ) 1))
      (hpreS : ContDiffOn ℝ smoothOrder preS (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)))
      (ψN ψS : ℝ → ℂ)
      (hψN_re : ContDiff ℝ smoothOrder (fun r => (ψN r).re))
      (hψN_im : ContDiff ℝ smoothOrder (fun r => (ψN r).im))
      (hψN_ev : ∀ r, ψN (-r) = ψN r)
      (hψS_re : ContDiff ℝ smoothOrder (fun r => (ψS r).re))
      (hψS_im : ContDiff ℝ smoothOrder (fun r => (ψS r).im))
      (hψS_ev : ∀ r, ψS (-r) = ψS r)
      (hfN : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        f z = (preN z : ℂ) * ((cylThetaExp b true z * cylRho true z : ℝ) : ℂ) ^ (2 * aN) *
          ψN (cylThetaExp b true z * cylRho true z))
      (hfS : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        f z = (preS z : ℂ) * ((cylThetaExp b false z * cylRho false z : ℝ) : ℂ) ^ (2 * aS) *
          ψS (cylThetaExp b false z * cylRho false z)),
      ∃ q : ℝ → ℂ,
        ContDiffOn ℝ smoothOrder q (Set.Icc (-1 : ℝ) 1) ∧
        ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
          f z = ((1 - z : ℝ) : ℂ) ^ aN * ((1 + z : ℝ) : ℂ) ^ aS * q z := by
    intro aN aS f preN preS hpreN hpreS ψN ψS hψN_re hψN_im hψN_ev hψS_re hψS_im hψS_ev hfN hfS
    let wN : ℝ → ℝ := fun z =>
      preN z * (cylThetaExp b true z) ^ (2 * aN) / ((1 + z) ^ aN * (1 + z) ^ aS)
    let wS : ℝ → ℝ := fun z =>
      preS z * (cylThetaExp b false z) ^ (2 * aS) / ((1 - z) ^ aS * (1 - z) ^ aN)
    have hwN_cd : ContDiffOn ℝ smoothOrder wN (Set.Icc (-1 / 2 : ℝ) 1) := by
      dsimp [wN]; unfold cylThetaExp
      exact (hpreN.mul ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          (Real.exp (thetaSpinCoeff b * poleSign true * z)) ^ (2 * aN)).contDiffOn)).div
        ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ => (1 + z) ^ aN * (1 + z) ^ aS).contDiffOn)
        fun z hz => mul_ne_zero (pow_ne_zero aN (by linarith [hz.1]))
          (pow_ne_zero aS (by linarith [hz.1]))
    have hwS_cd : ContDiffOn ℝ smoothOrder wS (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
      dsimp [wS]; unfold cylThetaExp
      exact (hpreS.mul ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          (Real.exp (thetaSpinCoeff b * poleSign false * z)) ^ (2 * aS)).contDiffOn)).div
        ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ => (1 - z) ^ aS * (1 - z) ^ aN).contDiffOn)
        fun z hz => mul_ne_zero (pow_ne_zero aS (by linarith [hz.2]))
          (pow_ne_zero aN (by linarith [hz.2]))
    let qN : ℝ → ℂ := fun z => (wN z : ℂ) * ψN (cylThetaExp b true z * cylRho true z)
    let qS : ℝ → ℂ := fun z => (wS z : ℂ) * ψS (cylThetaExp b false z * cylRho false z)
    have hqN_cd : ContDiffOn ℝ smoothOrder qN (Set.Icc (-1 / 2 : ℝ) 1) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hwN_cd).mul
        (contDiffOn_complex_of_re_im
          (contDiffOn_even_comp_cylRadius b hψN_re (fun x => congrArg Complex.re (hψN_ev x))).1
          (contDiffOn_even_comp_cylRadius b hψN_im (fun x => congrArg Complex.im (hψN_ev x))).1)
    have hqS_cd : ContDiffOn ℝ smoothOrder qS (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hwS_cd).mul
        (contDiffOn_complex_of_re_im
          (contDiffOn_even_comp_cylRadius b hψS_re (fun x => congrArg Complex.re (hψS_ev x))).2
          (contDiffOn_even_comp_cylRadius b hψS_im (fun x => congrArg Complex.im (hψS_ev x))).2)
    have hN_fac : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        f z = ((1 - z : ℝ) : ℂ) ^ aN * ((1 + z : ℝ) : ℂ) ^ aS * qN z := by
      intro z hz
      rw [hfN z hz]
      have h1pz_pos : 0 < 1 + z := by linarith [hz.1]
      have h1mz_pos : 0 < 1 - z := by linarith [hz.2]
      have hρN_sq : (cylRho true z) ^ 2 = (1 - z) / (1 + z) := by
        unfold cylRho; dsimp [poleSign]; rw [one_mul]; exact Real.sq_sqrt (div_pos h1mz_pos h1pz_pos).le
      have hpowN : ((cylThetaExp b true z * cylRho true z : ℝ) : ℂ) ^ (2 * aN) =
          ((cylThetaExp b true z : ℂ)) ^ (2 * aN) * ((1 - z : ℝ) : ℂ) ^ aN /
            ((1 + z : ℝ) : ℂ) ^ aN := by
        have hr : (cylThetaExp b true z * cylRho true z) ^ (2 * aN) =
            (cylThetaExp b true z) ^ (2 * aN) * (1 - z) ^ aN / (1 + z) ^ aN := by
          rw [mul_pow, pow_mul (cylRho true z) 2 aN, hρN_sq, div_pow, mul_div_assoc]
        calc ((cylThetaExp b true z * cylRho true z : ℝ) : ℂ) ^ (2 * aN)
            = (((cylThetaExp b true z * cylRho true z) ^ (2 * aN) : ℝ) : ℂ) :=
                (Complex.ofReal_pow _ _).symm
          _ = (((cylThetaExp b true z) ^ (2 * aN) * (1 - z) ^ aN / (1 + z) ^ aN : ℝ) : ℂ) :=
                congrArg _ hr
          _ = _ := by
                rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
                  Complex.ofReal_pow, Complex.ofReal_pow]
      have hwN_c : (wN z : ℂ) =
          (preN z : ℂ) * ((cylThetaExp b true z : ℂ)) ^ (2 * aN) /
            (((1 + z : ℝ) : ℂ) ^ aN * ((1 + z : ℝ) : ℂ) ^ aS) := by
        dsimp [wN]
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
      rw [hpowN]; dsimp only [qN]; rw [hwN_c]
      have h1p_ne : ((1 + z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1pz_pos.ne'
      field_simp [h1p_ne]
    have hS_fac : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        f z = ((1 - z : ℝ) : ℂ) ^ aN * ((1 + z : ℝ) : ℂ) ^ aS * qS z := by
      intro z hz
      rw [hfS z hz]
      have h1pz_pos : 0 < 1 + z := by linarith [hz.1]
      have h1mz_pos : 0 < 1 - z := by linarith [hz.2]
      have hρS_sq : (cylRho false z) ^ 2 = (1 + z) / (1 - z) := by
        unfold cylRho; dsimp [poleSign]
        have h1 : 1 - -1 * z = 1 + z := by ring
        have h2 : 1 + -1 * z = 1 - z := by ring
        rw [h1, h2]; exact Real.sq_sqrt (div_pos h1pz_pos h1mz_pos).le
      have hpowS : ((cylThetaExp b false z * cylRho false z : ℝ) : ℂ) ^ (2 * aS) =
          ((cylThetaExp b false z : ℂ)) ^ (2 * aS) * ((1 + z : ℝ) : ℂ) ^ aS /
            ((1 - z : ℝ) : ℂ) ^ aS := by
        have hr : (cylThetaExp b false z * cylRho false z) ^ (2 * aS) =
            (cylThetaExp b false z) ^ (2 * aS) * (1 + z) ^ aS / (1 - z) ^ aS := by
          rw [mul_pow, pow_mul (cylRho false z) 2 aS, hρS_sq, div_pow, mul_div_assoc]
        calc ((cylThetaExp b false z * cylRho false z : ℝ) : ℂ) ^ (2 * aS)
            = (((cylThetaExp b false z * cylRho false z) ^ (2 * aS) : ℝ) : ℂ) :=
                (Complex.ofReal_pow _ _).symm
          _ = (((cylThetaExp b false z) ^ (2 * aS) * (1 + z) ^ aS / (1 - z) ^ aS : ℝ) : ℂ) :=
                congrArg _ hr
          _ = _ := by
                rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
                  Complex.ofReal_pow, Complex.ofReal_pow]
      have hwS_c : (wS z : ℂ) =
          (preS z : ℂ) * ((cylThetaExp b false z : ℂ)) ^ (2 * aS) /
            (((1 - z : ℝ) : ℂ) ^ aS * ((1 - z : ℝ) : ℂ) ^ aN) := by
        dsimp [wS]
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
      rw [hpowS]; dsimp only [qS]; rw [hwS_c]
      have h1m_ne : ((1 - z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mz_pos.ne'
      field_simp [h1m_ne]
    have hq_eq : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), qS z = qN z := by
      intro z hz
      have hz1 : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h1m_ne : ((1 - z : ℝ) : ℂ) ^ aN ≠ 0 :=
        pow_ne_zero aN (Complex.ofReal_ne_zero.mpr (by linarith [hz.2]))
      have h1p_ne : ((1 + z : ℝ) : ℂ) ^ aS ≠ 0 :=
        pow_ne_zero aS (Complex.ofReal_ne_zero.mpr (by linarith [hz.1]))
      have heq := (hS_fac z hz1).symm.trans (hN_fac z hz1)
      exact mul_left_cancel₀ (mul_ne_zero h1m_ne h1p_ne) heq
    obtain ⟨hq_cd, hq_side⟩ := contDiffOn_Icc_glue_zero hqS_cd hqN_cd hq_eq
    refine ⟨fun z => if z ≤ 0 then qS z else qN z, hq_cd, fun z hz => ?_⟩
    by_cases hle : z ≤ 0
    · rw [(hq_side z hz).1 hle]; exact hS_fac z hz
    · push Not at hle; rw [(hq_side z hz).2 hle.le]; exact hN_fac z hz
  -- Apply `polarEvenFourier_factor` to the 6 chart modes:
  obtain ⟨ψpN, hpN_re, hpN_im, hpN_ev, hpN_fac⟩ := polarEvenFourier_factor (k + 1)
    (hW_cd true).1 (hW_cd true).2 (fun p => (hW_even true p).1) (fun p => (hW_even true p).2)
  obtain ⟨ψpS, hpS_re, hpS_im, hpS_ev, hpS_fac⟩ := polarEvenFourier_factor (k - 1)
    (hW_cd false).1 (hW_cd false).2.neg
    (fun p => (hW_even false p).1) (fun p => congrArg Neg.neg (hW_even false p).2)
  obtain ⟨ψmN, hmN_re, hmN_im, hmN_ev, hmN_fac⟩ := polarEvenFourier_factor (k - 1)
    (hW_cd true).1 (hW_cd true).2.neg
    (fun p => (hW_even true p).1) (fun p => congrArg Neg.neg (hW_even true p).2)
  obtain ⟨ψmS, hmS_re, hmS_im, hmS_ev, hmS_fac⟩ := polarEvenFourier_factor (k + 1)
    (hW_cd false).1 (hW_cd false).2 (fun p => (hW_even false p).1) (fun p => (hW_even false p).2)
  obtain ⟨ψoN, hoN_re, hoN_im, hoN_ev, hoN_fac⟩ := polarEvenFourier_factor k
    (g₀.smooth true) (contDiff_const (c := (0 : ℝ)))
    (hg₀_even true) (fun _ => rfl)
  obtain ⟨ψoS, hoS_re, hoS_im, hoS_ev, hoS_fac⟩ := polarEvenFourier_factor k
    (g₀.smooth false) (contDiff_const (c := (0 : ℝ)))
    (hg₀_even false) (fun _ => rfl)
  -- Build `q_p`, `q_m`, `q_ω`:
  obtain ⟨q_p, hqp_cd, hqp_fac⟩ := hbuild (k + 1).natAbs (k - 1).natAbs ap
    (cylHelicityPrefactor b true) (cylHelicityPrefactor b false) hpreN_cd hpreS_cd
    ψpN ψpS hpN_re hpN_im hpN_ev hpS_re hpS_im hpS_ev
    (fun z hz => by
      rw [(hap_am_int z hz).1, mul_assoc, ← hpN_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hev := (cylHelicity_and_omega_eval b W₀ g₀ hW_ch true hz φ).2.1
      dsimp only [poleSign, ↓reduceIte] at hev
      have hdiv : ((((cylKerrG22_1D b z)⁻¹ * cylPullH22 H true (mkVec4 0 1 z φ) : ℝ) : ℂ) -
          Complex.I * (((cylKerrSdet b)⁻¹ * cylPullH23 H true (mkVec4 0 1 z φ) : ℝ) : ℂ)) / 2 =
          (cylHelicityPrefactor b true z : ℂ) * Complex.exp (-2 * (1 : ℂ) * Complex.I * (φ : ℂ)) *
            ((W22 true (cylThetaExp b true z * cylRho true z * Real.cos φ,
                cylThetaExp b true z * cylRho true z * Real.sin φ) : ℂ) +
              (1 : ℂ) * Complex.I *
                (W23 true (cylThetaExp b true z * cylRho true z * Real.cos φ,
                  cylThetaExp b true z * cylRho true z * Real.sin φ) : ℂ)) := hev
      rw [mul_div_assoc, hdiv]
      have hex : Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((cylHelicityPrefactor b true z : ℂ) * Complex.exp (-2 * (1 : ℂ) * Complex.I * (φ : ℂ))) =
          (cylHelicityPrefactor b true z : ℂ) *
            Complex.exp (-Complex.I * (((2 * (k + 1) : ℤ) : ℂ)) * (φ : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [m]; push_cast; ring
      rw [← mul_assoc, hex]; ring)
    (fun z hz => by
      rw [(hap_am_int z hz).1, mul_assoc, ← hpS_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hev := (cylHelicity_and_omega_eval b W₀ g₀ hW_ch false hz φ).2.1
      rw [mul_div_assoc, hev]
      simp only [poleSign, Bool.false_eq_true, ↓reduceIte]
      have hex : Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((cylHelicityPrefactor b false z : ℂ) * Complex.exp (-2 * ((-1 : ℝ) : ℂ) * Complex.I * (φ : ℂ))) =
          (cylHelicityPrefactor b false z : ℂ) *
            Complex.exp (-Complex.I * (((2 * (k - 1) : ℤ) : ℂ)) * (φ : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [m]; push_cast; ring
      rw [← mul_assoc, hex]; dsimp [W22, W23]; push_cast; ring)
  obtain ⟨q_m, hqm_cd, hqm_fac⟩ := hbuild (k - 1).natAbs (k + 1).natAbs am
    (cylHelicityPrefactor b true) (cylHelicityPrefactor b false) hpreN_cd hpreS_cd
    ψmN ψmS hmN_re hmN_im hmN_ev hmS_re hmS_im hmS_ev
    (fun z hz => by
      rw [(hap_am_int z hz).2, mul_assoc, ← hmN_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hev := (cylHelicity_and_omega_eval b W₀ g₀ hW_ch true hz φ).2.2
      rw [mul_div_assoc, hev]
      simp only [poleSign, ↓reduceIte]
      have hex : Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((cylHelicityPrefactor b true z : ℂ) * Complex.exp (2 * ((1 : ℝ) : ℂ) * Complex.I * (φ : ℂ))) =
          (cylHelicityPrefactor b true z : ℂ) *
            Complex.exp (-Complex.I * (((2 * (k - 1) : ℤ) : ℂ)) * (φ : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [m]; push_cast; ring
      rw [← mul_assoc, hex]; dsimp [W22, W23]; push_cast; ring)
    (fun z hz => by
      rw [(hap_am_int z hz).2, mul_assoc, ← hmS_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hev := (cylHelicity_and_omega_eval b W₀ g₀ hW_ch false hz φ).2.2
      rw [mul_div_assoc, hev]
      simp only [poleSign, Bool.false_eq_true, ↓reduceIte]
      have hex : Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((cylHelicityPrefactor b false z : ℂ) * Complex.exp (2 * ((-1 : ℝ) : ℂ) * Complex.I * (φ : ℂ))) =
          (cylHelicityPrefactor b false z : ℂ) *
            Complex.exp (-Complex.I * (((2 * (k + 1) : ℤ) : ℂ)) * (φ : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [m]; push_cast; ring
      rw [← mul_assoc, hex]; dsimp [W22, W23]; push_cast; ring)
  obtain ⟨q_ω, hqω_cd, hqω_fac⟩ := hbuild k.natAbs k.natAbs cω
    (cylOmegaPrefactor b true) (cylOmegaPrefactor b false) homN_cd homS_cd
    ψoN ψoS hoN_re hoN_im hoN_ev hoS_re hoS_im hoS_ev
    (fun z hz => by
      dsimp only [cω, cylMode1D, azimCoeff]
      rw [mul_assoc, ← hoN_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [(cylHelicity_and_omega_eval b W₀ g₀ hW_ch true hz φ).1]
      dsimp [m]; push_cast; ring)
    (fun z hz => by
      dsimp only [cω, cylMode1D, azimCoeff]
      rw [mul_assoc, ← hoS_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [(cylHelicity_and_omega_eval b W₀ g₀ hW_ch false hz φ).1]
      dsimp [m]; push_cast; ring)
  refine ⟨q_p, q_m, q_ω, hqp_cd, hqm_cd, hqω_cd, fun z hz => ⟨hqp_fac z hz, hqm_fac z hz, ?_⟩⟩
  rw [hqω_fac z hz]
  congr 1
  rw [← mul_pow]
  congr 1; push_cast; ring

end TruthMines.SubextremalKerrHorizonGluing
