module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrMeasurements

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-- Smooth uniformization pullbacks `unifPullSym2Smooth` and `unifPullScalarSmooth`. -/
def unifPullSym2Smooth (b : ℝ) (W : Sym2KillingL) : Sym2KillingL :=
  fun d e => ∑ a : Fin 3, ∑ m : Fin 3,
    (thetaConfInvSmooth b * thetaPullMatSmooth b d a * thetaPullMatSmooth b e m) *
      thetaPullSmooth b (W a m)

def unifPullScalarSmooth (b : ℝ) (g₀ : SmoothSphereFn) : SmoothSphereFn :=
  (-1 / 2 : ℝ) • ((thetaConfInvSmooth b * thetaConfInvSmooth b) * thetaPullSmooth b g₀)

lemma unifPullSym2CLM_smooth (b : ℝ) (hb : |b| < 1) (r : ℕ) (W : Sym2KillingL) :
    unifPullSym2CLM b hb r (smoothToSym2KillingH r W) =
      smoothToSym2KillingH r (unifPullSym2Smooth b W) := by
  ext d e
  unfold unifPullSym2CLM unifPullSym2Smooth
  simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    projKillingMatCLM_apply, smoothToSym2KillingH, thetaPullbackCLM_smooth, mulSmoothCLM_smooth]
  change (∑ a : Fin 3, ∑ m : Fin 3, smoothToSphereHLM r _) = smoothToSphereHLM r _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => (map_sum (smoothToSphereHLM r) _ _).symm

lemma unifPullScalarCLM_smooth (b : ℝ) (hb : |b| < 1) (r : ℕ) (g₀ : SmoothSphereFn) :
    unifPullScalarCLM b hb r (smoothToSphereH r g₀) =
      smoothToSphereH r (unifPullScalarSmooth b g₀) := by
  unfold unifPullScalarCLM unifPullScalarSmooth
  simp [thetaPullbackCLM_smooth, mulSmoothCLM_smooth, smoothToSphereH_smul, thetaPullSmooth]

lemma halfTurnLinear_thetaPullSmooth (b : ℝ) (g : SmoothSphereFn) :
    SmoothSphereFn.halfTurnLinear (thetaPullSmooth b g) =
      thetaPullSmooth b (SmoothSphereFn.halfTurnLinear g) := by
  ext c p
  change g.chart c (thetaFwd b (halfTurn2 p)) = g.chart c (halfTurn2 (thetaFwd b p))
  rw [thetaFwd_halfTurn2]

lemma halfTurnLinear_unifPullSym2Smooth (b : ℝ) (W : Sym2KillingL)
    (hht : ∀ a m : Fin 3, SmoothSphereFn.halfTurnLinear (W a m) =
      (killHalfTurnSign a * killHalfTurnSign m) • W a m) :
    ∀ d e : Fin 3, SmoothSphereFn.halfTurnLinear (unifPullSym2Smooth b W d e) =
      (killHalfTurnSign d * killHalfTurnSign e) • unifPullSym2Smooth b W d e := by
  intro d e
  unfold unifPullSym2Smooth
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have htp : thetaPullSmooth b ((killHalfTurnSign a * killHalfTurnSign m) • W a m) =
      (killHalfTurnSign a * killHalfTurnSign m) • thetaPullSmooth b (W a m) := by
    ext c p; rfl
  simp only [SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_thetaConfInvSmooth,
    halfTurnLinear_thetaPullMatSmooth, halfTurnLinear_thetaPullSmooth, hht a m, htp]
  ext c p
  simp only [SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart]
  have hsa := killHalfTurnSign_sq a
  have hsm := killHalfTurnSign_sq m
  linear_combination
    (killHalfTurnSign d * killHalfTurnSign e * killHalfTurnSign m ^ 2 *
      (thetaConfInvSmooth b).chart c p * (thetaPullMatSmooth b d a).chart c p *
      (thetaPullMatSmooth b e m).chart c p * (thetaPullSmooth b (W a m)).chart c p) * hsa +
    (killHalfTurnSign d * killHalfTurnSign e *
      (thetaConfInvSmooth b).chart c p * (thetaPullMatSmooth b d a).chart c p *
      (thetaPullMatSmooth b e m).chart c p * (thetaPullSmooth b (W a m)).chart c p) * hsm

lemma halfTurnLinear_unifPullScalarSmooth (b : ℝ) (g₀ : SmoothSphereFn)
    (hg₀ : SmoothSphereFn.halfTurnLinear g₀ = g₀) :
    SmoothSphereFn.halfTurnLinear (unifPullScalarSmooth b g₀) = unifPullScalarSmooth b g₀ := by
  unfold unifPullScalarSmooth
  rw [map_smul, SmoothSphereFn.halfTurnLinear_mul, SmoothSphereFn.halfTurnLinear_mul,
      halfTurnLinear_thetaConfInvSmooth, halfTurnLinear_thetaPullSmooth, hg₀]

/-- Explicit planar representation, `g_ℋ(b)`-tracefreeness, and injectivity of `unifPullSym2Smooth b W₀`
for `W₀ = roundSpin2SynthSmooth f₁ f₂`. -/
lemma planar_unifPullSym2Smooth_tracefree_and_inj (b : ℝ) (hb : |b| < 1)
    (f₁ f₂ : SmoothSphereFn)
    (hf₁ : SmoothSphereFn.halfTurnLinear f₁ = f₁)
    (hf₂ : SmoothSphereFn.halfTurnLinear f₂ = f₂) :
    let W₀ := roundSpin2SynthSmooth f₁ f₂
    let H := unifPullSym2Smooth b W₀
    let H22 := fun c => planar22OfKilling c (fun a d => (H a d).chart c)
    let H23 := fun c => planar23OfKilling c (fun a d => (H a d).chart c)
    let H33 := fun c => planar33OfKilling c (fun a d => (H a d).chart c)
    (∀ (c : Bool) (p : Pt2),
      H22 c (halfTurn2 p) = H22 c p ∧
      H23 c (halfTurn2 p) = H23 c p ∧
      H33 c (halfTurn2 p) = H33 c p) ∧
    (∀ (c : Bool) (p : Pt2),
      unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
        unitKerrHorInv33 b p * H33 c p = 0) ∧
    ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0) →
      ∀ a d : Fin 3, W₀ a d = 0) := by
  intro W₀ H H22 H23 H33
  obtain ⟨_, _, _, hW_ht, hW_ch⟩ := roundSpin2SynthSmooth_props f₁ f₂ hf₁ hf₂
  have hH_ht := halfTurnLinear_unifPullSym2Smooth b W₀ hW_ht
  let W22 : Bool → Pt2 → ℝ := fun c q' =>
    (1 / 2 : ℝ) *
      (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
       planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
  let W23 : Bool → Pt2 → ℝ := fun c => planar23OfKilling c (fun a m => (W₀ a m).chart c)
  have hH_chart : ∀ (c : Bool) (d e : Fin 3) (p : Pt2),
      (H d e).chart c p =
        let q := thetaFwd b p
        let J11 := dThetaFwd11 b p
        let J12 := dThetaFwd12 b p
        let J22 := dThetaFwd22 b p
        killingChartOfPlanar c
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 ^ 2 * W22 c q + 2 * J11 * J12 * W23 c q - J12 ^ 2 * W22 c q))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 * J12 * W22 c q + (J11 * J22 + J12 ^ 2) * W23 c q - J12 * J22 * W22 c q))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J12 ^ 2 * W22 c q + 2 * J12 * J22 * W23 c q - J22 ^ 2 * W22 c q))
          d e p := by
    intro c d e p
    have hinv_c : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
    have hpull_c : ∀ i j : Fin 3, (thetaPullMatSmooth b i j).chart c p = thetaPullMatChart b i j c p :=
      fun _ _ => rfl
    have hW_at_q : ∀ a m : Fin 3, (W₀ a m).chart c (thetaFwd b p) =
        killingChartOfPlanar c (W22 c) (W23 c) (fun q' => -W22 c q') a m (thetaFwd b p) :=
      fun a m => hW_ch c a m (thetaFwd b p)
    have hsum_eq :
        (H d e).chart c p =
          (thetaConfFactor b p)⁻¹ *
            ∑ a : Fin 3, ∑ m : Fin 3,
              thetaPullMatChart b d a c p * thetaPullMatChart b e m c p *
                killingChartOfPlanar c (W22 c) (W23 c) (fun q' => -W22 c q') a m (thetaFwd b p) := by
      dsimp [H]; unfold unifPullSym2Smooth
      simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, thetaPullSmooth_chart,
        hinv_c, hpull_c, hW_at_q]
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_eq, sum_thetaPullMat_killingChartOfPlanar]
    unfold killingChartOfPlanar; dsimp only; ring
  have hH_planar : ∀ (c : Bool) (p : Pt2),
      let q := thetaFwd b p
      let J11 := dThetaFwd11 b p
      let J12 := dThetaFwd12 b p
      let J22 := dThetaFwd22 b p
      H22 c p = (thetaConfFactor b p)⁻¹ *
        (J11 ^ 2 * W22 c q + 2 * J11 * J12 * W23 c q - J12 ^ 2 * W22 c q) ∧
      H23 c p = (thetaConfFactor b p)⁻¹ *
        (J11 * J12 * W22 c q + (J11 * J22 + J12 ^ 2) * W23 c q - J12 * J22 * W22 c q) ∧
      H33 c p = (thetaConfFactor b p)⁻¹ *
        (J12 ^ 2 * W22 c q + 2 * J12 * J22 * W23 c q - J22 ^ 2 * W22 c q) := by
    intro c p
    have hp := planarOfKilling_killingChartOfPlanar c
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd11 b p) ^ 2 * W22 c (thetaFwd b p) +
         2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 c (thetaFwd b p) -
         (dThetaFwd12 b p) ^ 2 * W22 c (thetaFwd b p)))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        (dThetaFwd11 b p * dThetaFwd12 b p * W22 c (thetaFwd b p) +
         (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 c (thetaFwd b p) -
         dThetaFwd12 b p * dThetaFwd22 b p * W22 c (thetaFwd b p)))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd12 b p) ^ 2 * W22 c (thetaFwd b p) +
         2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 c (thetaFwd b p) -
         (dThetaFwd22 b p) ^ 2 * W22 c (thetaFwd b p))) p
    dsimp [H22, H23, H33]
    unfold planar22OfKilling planar23OfKilling planar33OfKilling at hp ⊢
    simp_rw [hH_chart c _ _ p]
    exact hp
  refine ⟨fun c p => planarOfKilling_halfTurn2 c H hH_ht p, fun c p => ?_, fun hzero => ?_⟩
  · obtain ⟨e0, e1, e2⟩ := hH_planar c p
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    rw [e0, e1, e2]
    unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
    rw [hg22, hg23, hg33, hgdet]
    field_simp [hΦ, hγq, hdet]
    unfold dThetaFwdDet; ring
  · have hH_zero : ∀ d e : Fin 3, H d e = 0 := by
      intro d e
      refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
      obtain ⟨e0, e1, e2⟩ := hH_planar c p
      obtain ⟨z0, z1, z2⟩ := hzero c p hp
      rw [hH_chart c d e p]
      dsimp only
      rw [← e0, ← e1, ← e2, z0, z1, z2]
      unfold killingChartOfPlanar; rw [SmoothSphereFn.zero_chart]; ring
    intro a d
    ext c q
    rw [hW_ch c a d q, SmoothSphereFn.zero_chart]
    let p := thetaInv b q
    have hpq : thetaFwd b p = q := thetaFwd_thetaInv hb q
    have hHp : H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0 := by
      dsimp [H22, H23, H33]
      simp [hH_zero, planar22OfKilling, planar23OfKilling, planar33OfKilling]
    obtain ⟨e0, e1, e2⟩ := hH_planar c p
    rw [hpq, hHp.1] at e0
    rw [hpq, hHp.2.1] at e1
    rw [hpq, hHp.2.2] at e2
    have hΦ : (thetaConfFactor b p)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (thetaConfFactor_pos b p))
    have m0 : (dThetaFwd11 b p) ^ 2 * W22 c q + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 c q -
        (dThetaFwd12 b p) ^ 2 * W22 c q = 0 := (mul_eq_zero.mp e0.symm).resolve_left hΦ
    have m1 : dThetaFwd11 b p * dThetaFwd12 b p * W22 c q +
        (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 c q -
        dThetaFwd12 b p * dThetaFwd22 b p * W22 c q = 0 := (mul_eq_zero.mp e1.symm).resolve_left hΦ
    have m2 : (dThetaFwd12 b p) ^ 2 * W22 c q + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 c q -
        (dThetaFwd22 b p) ^ 2 * W22 c q = 0 := (mul_eq_zero.mp e2.symm).resolve_left hΦ
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    have hdet2 : (dThetaFwdDet b p) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    have hw22 : W22 c q = 0 := by
      apply mul_left_cancel₀ hdet2
      rw [mul_zero]
      unfold dThetaFwdDet
      linear_combination
        ((dThetaFwd22 b p) ^ 2) * m0 -
        (2 * dThetaFwd22 b p * dThetaFwd12 b p) * m1 +
        ((dThetaFwd12 b p) ^ 2) * m2
    have hw23 : W23 c q = 0 := by
      apply mul_left_cancel₀ hdet2
      rw [mul_zero]
      unfold dThetaFwdDet
      linear_combination
        (-dThetaFwd12 b p * dThetaFwd22 b p) * m0 +
        (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * m1 -
        (dThetaFwd11 b p * dThetaFwd12 b p) * m2
    unfold killingChartOfPlanar
    dsimp only [W22, W23, W₀] at hw22 hw23 ⊢
    rw [hw22, hw23]; ring

lemma eq_zero_of_unifPullScalarSmooth_disk4_eq_zero (b : ℝ) (hb : |b| < 1)
    (g₀ : SmoothSphereFn)
    (hzero : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      ((2 : ℝ) • unifPullScalarSmooth b g₀).chart c p = 0) :
    g₀ = 0 := by
  have h1 : (2 : ℝ) • unifPullScalarSmooth b g₀ = 0 :=
    SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => by
      rw [hzero c p hp, SmoothSphereFn.zero_chart]
  ext c q
  let p := thetaInv b q
  have hev := congrFun (congrArg (fun g => g.chart c) h1) p
  simp only [unifPullScalarSmooth, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart,
    thetaPullSmooth_chart, SmoothSphereFn.zero_chart, p, thetaFwd_thetaInv hb q] at hev
  have hinv_c : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
  rw [hinv_c] at hev
  have hp_ne : (thetaConfFactor b p)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (thetaConfFactor_pos b p))
  have hrew : 2 * ((-1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ * (thetaConfFactor b p)⁻¹ * g₀.chart c q)) =
      -((thetaConfFactor b p)⁻¹ * ((thetaConfFactor b p)⁻¹ * g₀.chart c q)) := by ring
  rw [hrew, neg_eq_zero] at hev
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left hp_ne)).resolve_left hp_ne

/-- If `roundSpin2SynthSmooth f₁ f₂ = 0` for smooth representatives `(f₁, f₂)` of
`u₁, u₂ : SphereEvenL2H (r + 4)`, then `u₁ = 0 ∧ u₂ = 0`. -/
lemma eq_zero_of_roundSpin2SynthSmooth_eq_zero {r : ℕ}
    (u₁ u₂ : SphereEvenL2H (r + 4)) (f₁ f₂ : SmoothSphereFn)
    (hu₁ : u₁.1.1 = smoothToSphereH (r + 4) f₁)
    (hu₂ : u₂.1.1 = smoothToSphereH (r + 4) f₂)
    (hW0 : ∀ a d : Fin 3, roundSpin2SynthSmooth f₁ f₂ a d = 0) :
    u₁ = 0 ∧ u₂ = 0 := by
  have hW_H : roundSpin2SynthH (r + 2) (u₁.1.1, u₂.1.1) = 0 := by
    rw [hu₁, hu₂, roundSpin2SynthH_smooth (r + 2) f₁ f₂]
    ext a d
    simp [smoothToSym2KillingH, hW0 a d]
  have hb1 : biharmonicSpin2H r u₁.1.1 = 0 := by
    rw [← divDivKillingH_roundSpin2SynthH r u₁.1.1 u₂.1.1, hW_H, map_zero]
  have hb2 : biharmonicSpin2H r u₂.1.1 = 0 := by
    rw [← curlDivKillingH_roundSpin2SynthH r u₁.1.1 u₂.1.1, hW_H, map_zero]
  have hL1 : biharmonicSpin2L2CLM r u₁ = 0 :=
    Subtype.ext (Subtype.ext (by simpa [biharmonicSpin2L2CLM] using hb1))
  have hL2 : biharmonicSpin2L2CLM r u₂ = 0 :=
    Subtype.ext (Subtype.ext (by simpa [biharmonicSpin2L2CLM] using hb2))
  exact ⟨ker_biharmonicSpin2L2CLM r u₁ hL1, ker_biharmonicSpin2L2CLM r u₂ hL2⟩

private lemma pderiv4_one_comp_halfTurnPolar4 {f : Vec4 → ℝ} {p : Vec4}
    (hf : DifferentiableAt ℝ f (halfTurnPolar4 p)) :
    pderiv4 1 (fun w => f (halfTurnPolar4 w)) p = pderiv4 1 f (halfTurnPolar4 p) := by
  have hd_ht : DifferentiableAt ℝ halfTurnPolar4 p :=
    (contDiff_halfTurnPolar4 (r := (1 : WithTop ℕ∞))).differentiable one_ne_zero p
  have hshift : ∀ s : ℝ,
      halfTurnPolar4 (p + s • basisVec4 1) = halfTurnPolar4 p + s • basisVec4 1 := by
    intro s; ext m; fin_cases m <;> simp [halfTurnPolar4, basisVec4_apply]
  have hline : HasDerivAt (fun s : ℝ => f (halfTurnPolar4 (p + s • basisVec4 1)))
      (pderiv4 1 f (halfTurnPolar4 p)) 0 := by
    simp_rw [hshift]
    have hfd : HasFDerivAt f (fderiv ℝ f (halfTurnPolar4 p))
        (halfTurnPolar4 p + (0 : ℝ) • basisVec4 1) := by simpa using hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (halfTurnPolar4 p) 1 0)
  exact pderiv4_eq_of_hasDerivAt (hf.comp p hd_ht) hline

private lemma linStage_curv_halfTurn_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ))
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_sm : JetSmoothOn4 J)
    (hJ_eq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) J (halfTurnJetData4 J))
    {p : Vec4} (hp : p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) (hp0 : p 0 = 0) :
    let hp_pt := halfTurnPolar4 p
    (ricci4 (jetDoubleNullMetric4 J) p 1 2 = -ricci4 (jetDoubleNullMetric4 J) hp_pt 1 2 ∧
     ricci4 (jetDoubleNullMetric4 J) p 1 3 = -ricci4 (jetDoubleNullMetric4 J) hp_pt 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J) p 2 2 = ricci4 (jetDoubleNullMetric4 J) hp_pt 2 2 ∧
     ricci4 (jetDoubleNullMetric4 J) p 2 3 = ricci4 (jetDoubleNullMetric4 J) hp_pt 2 3 ∧
     ricci4 (jetDoubleNullMetric4 J) p 3 3 = ricci4 (jetDoubleNullMetric4 J) hp_pt 3 3) ∧
    (linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 1 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 1 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 1 2 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 1 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 1 3 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 2 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 3 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 2 2 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 2 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 2 3 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 2 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 3 3 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 3 3) ∧
    (pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 2) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 2) hp_pt ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 3) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 3) hp_pt ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 3 3) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 3 3) hp_pt) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_open : IsOpen Wc := isOpen_cylH4 _ _
  have hWc_sub : Wc ⊆ cylH4 0 2 := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun w hw => projH4_mem_cylH4.mpr hw
  obtain ⟨hU_open, hH_mem, hg_cd, hg_det, hg_symm⟩ :=
    unitKerrStage_domain_and_smooth b hb c J hJ_m hJ_0
  let U' := {y ∈ Wc ∩ jetDoubleNullDomain4 0 2 J |
    halfTurnPolar4 y ∈ jetDoubleNullDomain4 0 2 J}
  have hU'_open : IsOpen U' :=
    (hWc_open.inter hU_open).inter
      (hU_open.preimage (contDiff_halfTurnPolar4 (r := (1 : WithTop ℕ∞))).continuous)
  have hp_U' : p ∈ U' :=
    ⟨⟨hp, hH_mem p (hWc_sub hp) hp0⟩,
     hH_mem (halfTurnPolar4 p) (halfTurnPolar4_mem_cylH4.mpr (hWc_sub hp))
       (by simp [halfTurnPolar4, hp0])⟩
  have hpb₀ : ∀ y ∈ U',
      jetDoubleNullMetric4 J y =
        pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J) y := fun y hy => by
    rw [pullback_halfTurnPolar4_jetDoubleNullMetric4_eq]
    exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hWc_proj hJ_eq y hy.1.1
  have hpb₁ : ∀ y ∈ U',
      linJetMetric4 J δJ y =
        pullbackSym2_4 halfTurnPolar4 (linJetMetric4 J δJ) y := fun y hy => by
    rw [pullback_halfTurnPolar4_linJetMetric4_eq]
    have h1 := linJetMetric4_eq_on_of_jetDataEqOn4 hWc_proj J heq y hy.1.1
    have h2 : linJetMetric4 J (halfTurnJetData4 δJ) y =
        linJetMetric4 (halfTurnJetData4 J) (halfTurnJetData4 δJ) y := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
        hJ_eq (projH4 y) (hWc_proj y hy.1.1)
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    exact h1.trans h2
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h2le : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hg_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J z r s) (jetDoubleNullDomain4 0 2 J) :=
    fun r s => ((hg_cd r s).of_le h4le).mono fun _ hw => hw.1
  have hg'_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J z r s) U' :=
    fun r s => ((hg_cd r s).of_le h4le).mono fun _ hw => hw.1.2.1
  have hh_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J δJ z r s) (jetDoubleNullDomain4 0 2 J) :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm hδJ r s).of_le h4le).mono
      fun _ hw => hw.1
  have hh'_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J δJ z r s) U' :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm hδJ r s).of_le h4le).mono
      fun _ hw => hw.1.2.1
  have hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 halfTurnPolar4 y).det := fun y _ => by
    rw [det_jacobianMat4_halfTurnPolar4]; exact isUnit_one
  have hshift0 : ∀ y : Vec4, ∀ s : ℝ,
      halfTurnPolar4 (y + s • basisVec4 0) = halfTurnPolar4 y + s • basisVec4 0 := by
    intro y s; ext m; fin_cases m <;> simp [halfTurnPolar4, basisVec4_apply]
  have hric_pb : ∀ a d : Fin 4,
      ricci4 (jetDoubleNullMetric4 J) p a d =
        ∑ r : Fin 4, ∑ s : Fin 4,
          ricci4 (jetDoubleNullMetric4 J) (halfTurnPolar4 p) r s *
            jacobianMat4 halfTurnPolar4 p r a * jacobianMat4 halfTurnPolar4 p s d := by
    intro a d
    rw [(ricci4_and_pderiv4_eq_on_open hU'_open hpb₀).1 p hp_U' a d,
        ricci4_pullback_on hU'_open hU_open (fun _ hy => hy.2)
          (contDiff_halfTurnPolar4 (r := (3 : WithTop ℕ∞))).contDiffOn
          (fun r s => ((hg_cd r s).of_le h2le).mono fun _ hw => hw.1)
          hg_symm hp_U' (hJ_unit p hp_U') (isUnit_iff_ne_zero.mpr (hg_det _ hp_U'.2)) a d]
  have hlin_pb := fun a d : Fin 4 =>
    linRicci4_and_pderiv4_zero_pullback_on hU'_open hU_open (fun _ hy => hy.2)
      (contDiff_halfTurnPolar4 (r := (4 : WithTop ℕ∞))).contDiffOn
      hJ_unit hshift0
      (fun y _ _ _ => by simp only [jacobianMat4_halfTurnPolar4])
      hg_cd4 hh_cd4 hg'_cd4 hh'_cd4 hg_symm
      (fun z _ => isSymm_linJetMetric4 J δJ z)
      hg_det (fun y hy => hg_det y hy.1.2) hpb₀ hpb₁ hp_U' a d
  have hcontract : ∀ (R : Fin 4 → Fin 4 → ℝ),
      let S := fun a d : Fin 4 =>
        ∑ r : Fin 4, ∑ s : Fin 4,
          R r s * jacobianMat4 halfTurnPolar4 p r a * jacobianMat4 halfTurnPolar4 p s d
      S 0 1 = R 0 1 ∧ S 1 2 = -R 1 2 ∧ S 1 3 = -R 1 3 ∧ S 0 2 = -R 0 2 ∧ S 0 3 = -R 0 3 ∧
      S 2 2 = R 2 2 ∧ S 2 3 = R 2 3 ∧ S 3 3 = R 3 3 := by
    intro R S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [S]
       simp only [jacobianMat4_halfTurnPolar4 p, Fin.sum_univ_four, Fin.isValue,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
       ring)
  have hc_ric := hcontract (fun r s => ricci4 (jetDoubleNullMetric4 J) (halfTurnPolar4 p) r s)
  have hc_lin := hcontract (fun r s =>
    linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) (halfTurnPolar4 p) r s)
  have hc_d0 := hcontract (fun r s =>
    pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w r s) (halfTurnPolar4 p))
  exact ⟨⟨(hric_pb 1 2).trans hc_ric.2.1, (hric_pb 1 3).trans hc_ric.2.2.1,
          (hric_pb 2 2).trans hc_ric.2.2.2.2.2.1, (hric_pb 2 3).trans hc_ric.2.2.2.2.2.2.1,
          (hric_pb 3 3).trans hc_ric.2.2.2.2.2.2.2⟩,
         ⟨(hlin_pb 0 1).1.trans hc_lin.1, (hlin_pb 1 2).1.trans hc_lin.2.1,
          (hlin_pb 1 3).1.trans hc_lin.2.2.1, (hlin_pb 0 2).1.trans hc_lin.2.2.2.1,
          (hlin_pb 0 3).1.trans hc_lin.2.2.2.2.1, (hlin_pb 2 2).1.trans hc_lin.2.2.2.2.2.1,
          (hlin_pb 2 3).1.trans hc_lin.2.2.2.2.2.2.1, (hlin_pb 3 3).1.trans hc_lin.2.2.2.2.2.2.2⟩,
         ⟨(hlin_pb 2 2).2.trans hc_d0.2.2.2.2.2.1, (hlin_pb 2 3).2.trans hc_d0.2.2.2.2.2.2.1,
          (hlin_pb 3 3).2.trans hc_d0.2.2.2.2.2.2.2⟩⟩

private lemma linStage_deriv1_halfTurn_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ))
    {p : Vec4} (hp : p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) p =
      pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g22 p = pderiv4 1 δJ.g22 (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g23 p = pderiv4 1 δJ.g23 (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g33 p = pderiv4 1 δJ.g33 (halfTurnPolar4 p) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_open : IsOpen Wc := isOpen_cylH4 _ _
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  have hp_ht_cyl : halfTurnPolar4 p ∈ cylH4 0 2 :=
    halfTurnPolar4_mem_cylH4.mpr ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hbg_ht := ((unitKerrVacJet_compat b hb).1 c).2
  obtain ⟨h_Ω, h_22, h_23, h_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ
  obtain ⟨hbg_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  have hΩ_ne : ∀ u ∈ cylH4 0 2, (unitKerrVacJet b hb c).Ω₀ u ≠ 0 := fun u _ =>
    ne_of_gt (by
      dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
      exact collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 u))
  have hdiv_diff : DifferentiableAt ℝ (fun u => 2 * δJ.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u)
      (halfTurnPolar4 p) :=
    (((contDiffOn_const.mul h_Ω).div hbg_Ω hΩ_ne).contDiffAt
      (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd22 : DifferentiableAt ℝ δJ.g22 (halfTurnPolar4 p) :=
    (h_22.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd23 : DifferentiableAt ℝ δJ.g23 (halfTurnPolar4 p) :=
    (h_23.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd33 : DifferentiableAt ℝ δJ.g33 (halfTurnPolar4 p) :=
    (h_33.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hev_Ω : (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) =ᶠ[𝓝 p]
      (fun w => 2 * δJ.Ω₀ (halfTurnPolar4 w) / (unitKerrVacJet b hb c).Ω₀ (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw
    rw [(heq w hw).1, (hbg_ht w hw).1]; rfl
  have hev_22 : δJ.g22 =ᶠ[𝓝 p] (fun w => δJ.g22 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.1
  have hev_23 : δJ.g23 =ᶠ[𝓝 p] (fun w => δJ.g23 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.2.1
  have hev_33 : δJ.g33 =ᶠ[𝓝 p] (fun w => δJ.g33 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) p =
        pderiv4 1 (fun w => (fun u => 2 * δJ.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_Ω.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hdiv_diff)
  · have h1 : pderiv4 1 δJ.g22 p = pderiv4 1 (fun w => δJ.g22 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_22.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd22)
  · have h1 : pderiv4 1 δJ.g23 p = pderiv4 1 (fun w => δJ.g23 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_23.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd23)
  · have h1 : pderiv4 1 δJ.g33 p = pderiv4 1 (fun w => δJ.g33 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_33.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd33)

/-- `halfTurnPolar4` covariance of all 5 linearized collar stages on `cylH4 (1 / 2) (3 / 2)`. -/
lemma linStages_halfTurn_on (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ)) :
    let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
    JetDataEqOn4 Wc (linStage1Step μ_div b hb c δJ)
      (halfTurnJetData4 (linStage1Step μ_div b hb c δJ)) ∧
    (∀ z ∈ Wc, ∀ i : Fin 3,
      linStage2RHS b hb c δJ (halfTurnPolar4 z) i = linStage2RHS b hb c δJ z i) ∧
    JetDataEqOn4 Wc (linStage2Step b hb c δJ)
      (halfTurnJetData4 (linStage2Step b hb c δJ)) ∧
    JetDataEqOn4 Wc (linStage3Step b hb c δJ)
      (halfTurnJetData4 (linStage3Step b hb c δJ)) ∧
    JetDataEqOn4 Wc (linStage4Step b hb c δJ)
      (halfTurnJetData4 (linStage4Step b hb c δJ)) ∧
    (∀ z ∈ Wc, ∀ i : Fin 3,
      linStage5SymRHS b hb c δJ (halfTurnPolar4 z) i = linStage5SymRHS b hb c δJ z i) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun w hw => projH4_mem_cylH4.mpr hw
  have hbg_ht := ((unitKerrVacJet_compat b hb).1 c).2
  set J_bg := unitKerrVacJet b hb c with hJbg_def
  obtain ⟨_, h0_f, h1_f, h2_f, h3_f, h4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hbg_st0 : JetDataEqOn4 Wc J_bg.toStage0 (halfTurnJetData4 J_bg.toStage0) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl⟩
  have hbg_st1 : JetDataEqOn4 Wc J_bg.toStage1 (halfTurnJetData4 J_bg.toStage1) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4], rfl⟩
  have hbg_st2 : JetDataEqOn4 Wc J_bg.toStage2 (halfTurnJetData4 J_bg.toStage2) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, rfl,
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl⟩
  have hbg_st3 : JetDataEqOn4 Wc J_bg.toStage3 (halfTurnJetData4 J_bg.toStage3) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4], rfl⟩
  have hbg_st4 : JetDataEqOn4 Wc J_bg.toStage4 (halfTurnJetData4 J_bg.toStage4) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage4, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage4, halfTurnJetData4], rfl⟩
  have hRHS2 : ∀ z ∈ Wc, ∀ i : Fin 3,
      linStage2RHS b hb c δJ (halfTurnPolar4 z) i = linStage2RHS b hb c δJ z i := by
    intro z hz i
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hpp : projH4 p = p := projH4_idem z
    obtain ⟨hR1, hL1, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage1
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl h1_f hbg_st1 hp hp0
    obtain ⟨_, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, ek0, ek1, ek2, _⟩ := hbg_ht p hp
    obtain ⟨dΩ, _⟩ := heq p hp
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 ek0 ek1 ek2 dΩ
    unfold linStage2RHS linStage2Mat4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hpp]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tanPairA, tanPairB,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,
        eΩ, eg22, eg23, eg33, ek0, ek1, ek2, dΩ, d22, d23, d33,
        hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2,
        hL1.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2]
       try ring)
  refine ⟨?_, hRHS2, ?_, ?_, ?_, ?_⟩
  · -- Stage 1:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨hR0, hL0, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage0
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl h0_f hbg_st0 hp hp0
    obtain ⟨dΩ1, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, _⟩ := hbg_ht p hp
    obtain ⟨dΩ, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, _⟩ := heq z hz
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eb12 eb13 dΩ dg22 dg23 dg33
    refine ⟨dzΩ, dz22, dz23, dz33, ?_, ?_, rfl, rfl, rfl, rfl,
      by simp [linStage1Step, halfTurnJetData4], by simp [linStage1Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage1Step, halfTurnJetData4], by simp [linStage1Step, halfTurnJetData4], rfl⟩
    · unfold linStage1Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb12, eb13, dΩ, dg22, dg23, dg33,
          dΩ1, d22, d23, d33, hR0.1, hR0.2.1, hL0.2.1, hL0.2.2.1]
      ring
    · unfold linStage1Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb12, eb13, dΩ, dg22, dg23, dg33,
          dΩ1, d22, d23, d33, hR0.1, hR0.2.1, hL0.2.1, hL0.2.2.1]
      ring
  · -- Stage 2 step:
    intro z hz
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, ?_, ?_, ?_, rfl,
      by simp [linStage2Step, halfTurnJetData4], by simp [linStage2Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage2Step, halfTurnJetData4], by simp [linStage2Step, halfTurnJetData4], rfl⟩
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 0]
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 1]
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 2]
  · -- Stage 3 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨_, hL2, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage2
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl h2_f hbg_st2 hp hp0
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, ?_,
      by simp [linStage3Step, halfTurnJetData4], by simp [linStage3Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage3Step, halfTurnJetData4], by simp [linStage3Step, halfTurnJetData4], rfl⟩
    unfold linStage3Step halfTurnJetData4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hL2.1, zero_mul]
  · -- Stage 4 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨_, hL3, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage3
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl h3_f hbg_st3 hp hp0
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, eb22, eb23, _⟩ := hbg_ht p hp
    obtain ⟨_, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, _⟩ := heq z hz
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eb22 eb23 dg22 dg23 dg33
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, ?_, ?_,
      rfl, rfl, rfl, rfl,
      by simp [linStage4Step, halfTurnJetData4], by simp [linStage4Step, halfTurnJetData4], rfl⟩
    · unfold linStage4Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb22, eb23, dg22, dg23, dg33,
          hL3.2.2.2.1, hL3.2.2.2.2.1]
      ring
    · unfold linStage4Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb22, eb23, dg22, dg23, dg33,
          hL3.2.2.2.1, hL3.2.2.2.2.1]
      ring
  · -- Stage 5 RHS:
    intro z hz i
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hpp : projH4 p = p := projH4_idem z
    obtain ⟨_, _, hD4⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage4
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl h4_f hbg_st4 hp hp0
    obtain ⟨_, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, _, _, eh0, eh1, eh2, _⟩ := hbg_ht p hp
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eh0 eh1 eh2
    unfold linStage5SymRHS linStage2Mat4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hpp]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tanPairA, tanPairB,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,
        eΩ, eg22, eg23, eg33, eh0, eh1, eh2, d22, d23, d33,
        hD4.1, hD4.2.1, hD4.2.2]
       try ring)

/-- `halfTurn2` invariance on `stereoDisk2 4` of `kerrF2Sym2Pointwise`, `kerrF2OmegaPointwise`,
and `kerrF5Pointwise` on `halfTurn2`-even smooth inputs. -/
lemma kerrF2_and_kerrF5_halfTurn2_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {H22 H23 H33 ω_in : Pt2 → ℝ}
    (hH22_cd : ContDiff ℝ smoothOrder H22)
    (hH23_cd : ContDiff ℝ smoothOrder H23)
    (hH33_cd : ContDiff ℝ smoothOrder H33)
    (hω_cd : ContDiff ℝ smoothOrder ω_in)
    (hH22_ht : ∀ q : Pt2, H22 (halfTurn2 q) = H22 q)
    (hH23_ht : ∀ q : Pt2, H23 (halfTurn2 q) = H23 q)
    (hH33_ht : ∀ q : Pt2, H33 (halfTurn2 q) = H33 q)
    (hω_ht : ∀ q : Pt2, ω_in (halfTurn2 q) = ω_in q)
    {p : Pt2} (hp : p ∈ stereoDisk2 4) (i : Fin 3) :
    kerrF2Sym2Pointwise b hb c H22 H23 H33 i (halfTurn2 p) =
      kerrF2Sym2Pointwise b hb c H22 H23 H33 i p ∧
    kerrF2OmegaPointwise b hb c ω_in i (halfTurn2 p) =
      kerrF2OmegaPointwise b hb c ω_in i p ∧
    kerrF5Pointwise b hb c H22 H23 H33 i (halfTurn2 p) =
      kerrF5Pointwise b hb c H22 H23 H33 i p := by
  have hsl : slicePt4 (halfTurn2 p) = halfTurnPolar4 (slicePt4 p) := by
    ext m; fin_cases m <;> simp [slicePt4, halfTurn2, halfTurnPolar4]
  have hz : slicePt4 p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) :=
    (slicePt4_mem_cylH4_of_disk4 hp).2
  have hpt : ∀ z : Vec4, (-z 2, -z 3) = halfTurn2 (z 2, z 3) := fun _ => rfl
  have lift_sm : ∀ {f : Pt2 → ℝ}, ContDiff ℝ smoothOrder f →
      ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => f q.2) :=
    fun hf => hf.comp contDiff_snd
  -- 1. `kerrF2Sym2Pointwise`:
  have hJq0 : JetSmoothOn4 (qShearSym2InitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm hH22_cd) (lift_sm hH23_cd) (lift_sm hH33_cd)
  have heq_q0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (qShearSym2InitJet b H22 H23 H33)
      (halfTurnJetData4 (qShearSym2InitJet b H22 H23 H33)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [qShearSym2InitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hH22_ht, hH23_ht, hH33_ht]
  have hJq1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hJq0
  have heq_q1 := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJq0 heq_q0).1
  have hF2_sym := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJq1 heq_q1).2.1 (slicePt4 p) hz i
  -- 2. `kerrF2OmegaPointwise`:
  have hJo0 : JetSmoothOn4 (qShearOmegaInitJet b ω_in) :=
    jetFamilySmoothOn4_qShearOmega b (lift_sm hω_cd)
  have heq_o0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (qShearOmegaInitJet b ω_in)
      (halfTurnJetData4 (qShearOmegaInitJet b ω_in)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [qShearOmegaInitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hω_ht]
  have hJo1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hJo0
  have heq_o1 := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJo0 heq_o0).1
  have hF2_om := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJo1 heq_o1).2.1 (slicePt4 p) hz i
  -- 3. `kerrF5Pointwise`:
  have hJp0 : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm hH22_cd) (lift_sm hH23_cd) (lift_sm hH33_cd)
  have heq_p0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (pSubInitJet b H22 H23 H33)
      (halfTurnJetData4 (pSubInitJet b H22 H23 H33)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [pSubInitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hH22_ht, hH23_ht, hH33_ht]
  have hJp1 := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJp0
  have heq_p1 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp0 heq_p0).1
  have hJp2 := jetSmoothOn4_linStage2Step b hb c hJp1
  have heq_p2 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp1 heq_p1).2.2.1
  have hJp3 := jetSmoothOn4_linStage3Step b hb c hJp2
  have heq_p3 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp2 heq_p2).2.2.2.1
  have hJp4 := jetSmoothOn4_linStage4Step b hb c hJp3
  have heq_p4 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp3 heq_p3).2.2.2.2.1
  have hF5 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp4 heq_p4).2.2.2.2.2 (slicePt4 p) hz i
  unfold kerrF2Sym2Pointwise kerrF2OmegaPointwise kerrF5Pointwise
  rw [hsl]
  exact ⟨hF2_sym, hF2_om, hF5⟩

/-- Smooth pushforward `unifPushWeightedTracefreeSmooth` and `unifPushTraceSmooth`, and pointwise
extraction of `g_ℋ(b)`-tracefree / full vanishing on `stereoDisk2 4`. -/
lemma unifPush_vanishing_of_disk4_planar (k : ℕ) (b : ℝ) (hb : |b| < 1)
    (F : Sym2KillingL) (F22 F23 F33 : Bool → Pt2 → ℝ)
    (hF_disk : ∀ (c : Bool) (a d : Fin 3), ∀ p ∈ stereoDisk2 4,
      (F a d).chart c p = killingChartOfPlanar c (F22 c) (F23 c) (F33 c) a d p)
    (hF_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      F22 c (halfTurn2 p) = F22 c p ∧
      F23 c (halfTurn2 p) = F23 c p ∧
      F33 c (halfTurn2 p) = F33 c p)
    (hdiv : retractEvenL2CLM 0 (evenRetractCLM 0
      (divDivKillingH 0 (unifPushWeightedTracefreeCLM k b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)))) = 0)
    (hcurl : retractEvenL2CLM 0 (evenRetractCLM 0
      (curlDivKillingH 0 (unifPushWeightedTracefreeCLM k b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)))) = 0) :
    (∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      let tr := unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
        unitKerrHorInv33 b p * F33 c p
      F22 c p - (1 / 2 : ℝ) * tr * unitKerrHorG22 b p = 0 ∧
      F23 c p - (1 / 2 : ℝ) * tr * unitKerrHorG23 b p = 0 ∧
      F33 c p - (1 / 2 : ℝ) * tr * unitKerrHorG33 b p = 0) ∧
    (evenRetractCLM (0 + 2) (unifPushTraceCLM b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)) = 0 →
      ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        F22 c p = 0 ∧ F23 c p = 0 ∧ F33 c p = 0) := by
  have h : Correction.DiskTensor (s := 2) le_rfl (smoothToSym2KillingH 2 F) F22 F23 F33 := by
    refine ⟨?_,hF_ht⟩
    intro c p hp a d
    rw [Correction.readMat,smoothToSym2KillingH,Superposition.eval_smooth,hF_disk c a d p hp]
    rfl
  have hz : Correction.hodge 0 (unifPushWeightedTracefreeCLM k b hb 2 (smoothToSym2KillingH 2 F)) = 0 :=
    by
      rw [Correction.hodge_apply,Correction.compress]
      simp only [ContinuousLinearMap.comp_apply,hdiv,hcurl]
      rfl
  exact ⟨h.tracefree hz,h.full hz⟩

private lemma subextremalPSubCLM_apply_eq_zero (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (y : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (V : Sym2KillingH (s + 2))
    (hV : kerrF5CLM b hb (s + 2) (unifPullSym2CLM b hb (s + 6)
      (roundSpin2SynthH (s + 6) (y.1.1.1, y.2.1.1))) = V)
    (hy : subextremalPSubCLM b hb s y = 0) :
    retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 ∧
    retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 := by
  simp only [subextremalPSubCLM,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',_root_.smul_apply,
    Submodule.subtypeL_apply,hV] at hy
  have h₁ := congrArg Prod.fst hy
  have h₂ := congrArg Prod.snd hy
  dsimp only [Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  exact ⟨(smul_eq_zero.mp h₁).resolve_left (by norm_num),
    (smul_eq_zero.mp h₂).resolve_left (by norm_num)⟩

private lemma subextremalQShearCLM_apply_eq_zero (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (y : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (V : Sym2KillingH (s + 2))
    (hV : kerrF2Sym2CLM b hb (s + 2)
        (unifPullSym2CLM b hb (s + 4) (roundSpin2SynthH (s + 4) (y.1.1.1.1, y.1.2.1.1))) +
      kerrF2OmegaCLM b hb (s + 2) ((2 : ℝ) • unifPullScalarCLM b hb (s + 4) y.2.1) = V)
    (hy : subextremalQShearCLM b hb s y = 0) :
    retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 ∧
    retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 ∧
    evenRetractCLM (s + 2) (unifPushTraceCLM b hb (s + 2) V) = 0 := by
  simp only [subextremalQShearCLM,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',_root_.smul_apply,
    _root_.add_apply,Submodule.subtypeL_apply,hV] at hy
  have h₁ := congrArg (fun z => z.1.1) hy
  have h₂ := congrArg (fun z => z.1.2) hy
  have h₃ := congrArg Prod.snd hy
  dsimp only [Prod.fst_zero,Prod.snd_zero] at h₁ h₂ h₃
  exact ⟨(smul_eq_zero.mp h₁).resolve_left (by norm_num),
    (smul_eq_zero.mp h₂).resolve_left (by norm_num),
    (smul_eq_zero.mp h₃).resolve_left (by norm_num)⟩

set_option backward.isDefEq.respectTransparency true in
/-- **Complete Smooth Pointwise Horizon Reduction of `ker (subextremalPSubCLM)`**:
Every `x ∈ ker (subextremalPSubCLM b hb s)` arises from smooth `R_π`-even potentials `f₁, f₂`
(`⊥ {1, ω₂}`) whose `g_ℋ(b)`-tracefree horizon tensor `H₂ = unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)`
satisfies the pointwise tracefree `kerrF5Pointwise` equation on `stereoDisk2 4` in both charts
`c ∈ {true, false}`; and vanishing of `H₂`'s planar components on `stereoDisk2 4` implies `x = 0`. -/
theorem ker_subextremalPSubCLM_pointwise (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (hx : subextremalPSubCLM b hb s x = 0) :
    ∃ (f₁ f₂ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1 = smoothToSphereH (s + 8) f₁ ∧
      x.2.1.1 = smoothToSphereH (s + 8) f₂ ∧
      let H₂ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let H22 := fun c => planar22OfKilling c (fun a d => (H₂ a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (H₂ a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (H₂ a d).chart c)
      (∀ (c : Bool) (p : Pt2),
        H22 c (halfTurn2 p) = H22 c p ∧
        H23 c (halfTurn2 p) = H23 c p ∧
        H33 c (halfTurn2 p) = H33 c p) ∧
      (∀ (c : Bool) (p : Pt2),
        unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
          unitKerrHorInv33 b p * H33 c p = 0) ∧
      (∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        let F0 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p
        let F1 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p
        let F2 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p
        let tr := unitKerrHorInv22 b p * F0 + 2 * unitKerrHorInv23 b p * F1 +
          unitKerrHorInv33 b p * F2
        F0 - (1 / 2 : ℝ) * tr * unitKerrHorG22 b p = 0 ∧
        F1 - (1 / 2 : ℝ) * tr * unitKerrHorG23 b p = 0 ∧
        F2 - (1 / 2 : ℝ) * tr * unitKerrHorG33 b p = 0) ∧
      ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0) → x = 0) := by
  obtain ⟨f₁, f₂, x₀, hf₁, hf₂, ho1, hw1, ho2, hw2, hx1, hx2, hx0_1, hx0_2, hx0⟩ :=
    exists_smooth_of_ker_subextremalPSubCLM b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  let H₂ := unifPullSym2Smooth b W₀
  let H22 := fun c => planar22OfKilling c (fun a d => (H₂ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₂ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₂ a d).chart c)
  obtain ⟨hH_ht, hH_tr, hH_inj⟩ :=
    planar_unifPullSym2Smooth_tracefree_and_inj b hb f₁ f₂ hf₁ hf₂
  obtain ⟨F5, hF5_eq, hF5_ch⟩ := (kerrLiftedCLMs_smooth_eval b hb).2.2 (0 + 2) H₂
  have hH_cd : ∀ c : Bool,
      ContDiff ℝ smoothOrder (H22 c) ∧
      ContDiff ℝ smoothOrder (H23 c) ∧
      ContDiff ℝ smoothOrder (H33 c) := fun c => by
    have hcd := fun a d => (H₂ a d).smooth c
    have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    refine ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
  have hF5_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p ∧
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p ∧
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := fun c p hp =>
    ⟨(kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 0).2.2,
     (kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 1).2.2,
     (kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 2).2.2⟩
  have hF5_V :
      kerrF5CLM b hb (0 + 2) (unifPullSym2CLM b hb (0 + 6)
        (roundSpin2SynthH (0 + 6) (x₀.1.1.1, x₀.2.1.1))) =
      smoothToSym2KillingH (0 + 2) F5 := by
    have e1 : x₀.1.1.1 = smoothToSphereH ((0 + 6) + 2) f₁ := hx0_1
    have e2 : x₀.2.1.1 = smoothToSphereH ((0 + 6) + 2) f₂ := hx0_2
    have e3 : smoothToSym2KillingH (0 + 6) H₂ = smoothToSym2KillingH ((0 + 2) + 4) H₂ := rfl
    rw [e1, e2, roundSpin2SynthH_smooth (0 + 6) f₁ f₂,
        unifPullSym2CLM_smooth b hb (0 + 6) W₀, e3, hF5_eq]
  obtain ⟨hdiv0, hcurl0⟩ :=
    subextremalPSubCLM_apply_eq_zero b hb 0 x₀ (smoothToSym2KillingH (0 + 2) F5) hF5_V hx0
  have hpt := (unifPush_vanishing_of_disk4_planar 3 b hb F5
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2)
    hF5_ch hF5_ht hdiv0 hcurl0).1
  refine ⟨f₁, f₂, hf₁, hf₂, ho1, hw1, ho2, hw2, hx1, hx2, hH_ht, hH_tr, hpt, fun hH0 => ?_⟩
  obtain ⟨hu1, hu2⟩ := eq_zero_of_roundSpin2SynthSmooth_eq_zero (r := s + 4)
    x.1 x.2 f₁ f₂ hx1 hx2 (hH_inj hH0)
  exact Prod.ext hu1 hu2

set_option backward.isDefEq.respectTransparency true in
/-- **Complete Smooth Pointwise Horizon Reduction of `ker (subextremalQShearCLM)`**:
Every `x ∈ ker (subextremalQShearCLM b hb s)` arises from smooth `R_π`-even potentials `f₁, f₂, g₀`
(`f₁, f₂ ⊥ {1, ω₂}`) whose `g_ℋ(b)`-tracefree horizon tensor `H₁` and lapse scalar `ω_in` satisfy
`kerrF2Sym2Pointwise + kerrF2OmegaPointwise = 0` on `stereoDisk2 4` in both charts `c ∈ {true, false}`;
and vanishing of `H₁` and `ω_in` on `stereoDisk2 4` implies `x = 0`. -/
theorem ker_subextremalQShearCLM_pointwise (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (hx : subextremalQShearCLM b hb s x = 0) :
    ∃ (f₁ f₂ g₀ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      SmoothSphereFn.halfTurnLinear g₀ = g₀ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1.1 = smoothToSphereH (s + 6) f₁ ∧
      x.1.2.1.1 = smoothToSphereH (s + 6) f₂ ∧
      x.2.1 = smoothToSphereH (s + 4) g₀ ∧
      let H₁ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
      let H22 := fun c => planar22OfKilling c (fun a d => (H₁ a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (H₁ a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (H₁ a d).chart c)
      (∀ (c : Bool) (p : Pt2),
        H22 c (halfTurn2 p) = H22 c p ∧
        H23 c (halfTurn2 p) = H23 c p ∧
        H33 c (halfTurn2 p) = H33 c p ∧
        ω_in.chart c (halfTurn2 p) = ω_in.chart c p) ∧
      (∀ (c : Bool) (p : Pt2),
        unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
          unitKerrHorInv33 b p * H33 c p = 0) ∧
      (∀ (c : Bool) (i : Fin 3), ∀ p ∈ stereoDisk2 4,
        kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) i p +
          kerrF2OmegaPointwise b hb c (ω_in.chart c) i p = 0) ∧
      ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0 ∧ ω_in.chart c p = 0) → x = 0) := by
  obtain ⟨f₁, f₂, g₀, x₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2,
    hx1, hx2, hxG, hx0_1, hx0_2, hx0_G, hx0⟩ :=
    exists_smooth_of_ker_subextremalQShearCLM b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  let H₁ := unifPullSym2Smooth b W₀
  let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
  let H22 := fun c => planar22OfKilling c (fun a d => (H₁ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₁ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₁ a d).chart c)
  obtain ⟨hH_ht, hH_tr, hH_inj⟩ :=
    planar_unifPullSym2Smooth_tracefree_and_inj b hb f₁ f₂ hf₁ hf₂
  have hω_ev : SmoothSphereFn.halfTurnLinear ω_in = ω_in := by
    dsimp [ω_in]; rw [map_smul, halfTurnLinear_unifPullScalarSmooth b g₀ hg₀]
  have hω_ht : ∀ (c : Bool) (p : Pt2), ω_in.chart c (halfTurn2 p) = ω_in.chart c p := fun c p =>
    congrFun (congrArg (fun g => g.chart c) hω_ev) p
  obtain ⟨F2s, hF2s_eq, hF2s_ch⟩ := ((kerrLiftedCLMs_smooth_eval b hb).1 (0 + 2) H₁).1
  obtain ⟨F2o, hF2o_eq, hF2o_ch⟩ := ((kerrLiftedCLMs_smooth_eval b hb).2.1 (0 + 2) ω_in).1
  let F2 : Sym2KillingL := fun a d => F2s a d + F2o a d
  let F2_fn : Fin 3 → Bool → Pt2 → ℝ := fun i c p =>
    kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) i p +
      kerrF2OmegaPointwise b hb c (ω_in.chart c) i p
  have hF2_ch : ∀ (c : Bool) (a d : Fin 3), ∀ p ∈ stereoDisk2 4,
      (F2 a d).chart c p =
        killingChartOfPlanar c (F2_fn 0 c) (F2_fn 1 c) (F2_fn 2 c) a d p := by
    intro c a d p hp
    change (F2s a d).chart c p + (F2o a d).chart c p = _
    rw [hF2s_ch c a d p hp, hF2o_ch c a d p hp]
    dsimp [F2_fn]
    unfold killingChartOfPlanar; ring
  have hH_cd : ∀ c : Bool,
      ContDiff ℝ smoothOrder (H22 c) ∧
      ContDiff ℝ smoothOrder (H23 c) ∧
      ContDiff ℝ smoothOrder (H33 c) := fun c => by
    have hcd := fun a d => (H₁ a d).smooth c
    have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    refine ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
  have hF2_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      F2_fn 0 c (halfTurn2 p) = F2_fn 0 c p ∧
      F2_fn 1 c (halfTurn2 p) = F2_fn 1 c p ∧
      F2_fn 2 c (halfTurn2 p) = F2_fn 2 c p := by
    intro c p hp
    have ht_i := fun i : Fin 3 =>
      kerrF2_and_kerrF5_halfTurn2_on b hb c (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        (ω_in.smooth c) (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (hω_ht c) hp i
    exact ⟨by dsimp [F2_fn]; rw [(ht_i 0).1, (ht_i 0).2.1],
           by dsimp [F2_fn]; rw [(ht_i 1).1, (ht_i 1).2.1],
           by dsimp [F2_fn]; rw [(ht_i 2).1, (ht_i 2).2.1]⟩
  have hF2_V :
      kerrF2Sym2CLM b hb (0 + 2)
        (unifPullSym2CLM b hb (0 + 4) (roundSpin2SynthH (0 + 4) (x₀.1.1.1.1, x₀.1.2.1.1))) +
      kerrF2OmegaCLM b hb (0 + 2) ((2 : ℝ) • unifPullScalarCLM b hb (0 + 4) x₀.2.1) =
      smoothToSym2KillingH (0 + 2) F2 := by
    have e1 : x₀.1.1.1.1 = smoothToSphereH ((0 + 4) + 2) f₁ := hx0_1
    have e2 : x₀.1.2.1.1 = smoothToSphereH ((0 + 4) + 2) f₂ := hx0_2
    have eG : x₀.2.1 = smoothToSphereH (0 + 4) g₀ := hx0_G
    have e3 : smoothToSym2KillingH (0 + 4) H₁ = smoothToSym2KillingH ((0 + 2) + 2) H₁ := rfl
    have e4 : smoothToSphereH (0 + 4) ω_in = smoothToSphereH ((0 + 2) + 2) ω_in := rfl
    rw [e1, e2, eG, roundSpin2SynthH_smooth (0 + 4) f₁ f₂,
        unifPullSym2CLM_smooth b hb (0 + 4) W₀, e3, hF2s_eq,
        unifPullScalarCLM_smooth b hb (0 + 4) g₀, ← smoothToSphereH_smul, e4, hF2o_eq]
    ext a d; simp [F2, smoothToSym2KillingH, smoothToSphereH_add]
  obtain ⟨hdiv0, hcurl0, htr0⟩ :=
    subextremalQShearCLM_apply_eq_zero b hb 0 x₀ (smoothToSym2KillingH (0 + 2) F2) hF2_V hx0
  have hpt := (unifPush_vanishing_of_disk4_planar 2 b hb F2
    (F2_fn 0) (F2_fn 1) (F2_fn 2) hF2_ch hF2_ht hdiv0 hcurl0).2 htr0
  refine ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2, hx1, hx2, hxG,
    fun c p => ⟨(hH_ht c p).1, (hH_ht c p).2.1, (hH_ht c p).2.2, hω_ht c p⟩,
    hH_tr, fun c i p hp => by
      fin_cases i
      · exact (hpt c p hp).1
      · exact (hpt c p hp).2.1
      · exact (hpt c p hp).2.2,
    fun hzero => ?_⟩
  obtain ⟨hu1, hu2⟩ := eq_zero_of_roundSpin2SynthSmooth_eq_zero (r := s + 2)
    x.1.1 x.1.2 f₁ f₂ hx1 hx2
    (hH_inj fun c p hp => ⟨(hzero c p hp).1, (hzero c p hp).2.1, (hzero c p hp).2.2.1⟩)
  have hg0_zero : g₀ = 0 :=
    eq_zero_of_unifPullScalarSmooth_disk4_eq_zero b hb g₀ fun c p hp => (hzero c p hp).2.2.2
  have hG_zero : x.2 = 0 := by
    apply Subtype.ext
    rw [hxG, hg0_zero, smoothToSphereH_zero, Submodule.coe_zero]
  exact Prod.ext (Prod.ext hu1 hu2) hG_zero

end TruthMines.SubextremalKerrHorizonGluing
