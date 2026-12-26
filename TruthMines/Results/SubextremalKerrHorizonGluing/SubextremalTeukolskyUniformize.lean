module

public import TruthMines.Results.SubextremalKerrHorizonGluing.UniformizedSymbol

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-- **Block (2)**: `+1` Sobolev smoothing of
`unifPushTraceCLM ∘ kerrF2Sym2CLM ∘ unifPullSym2CLM ∘ roundTanTracefreeCLM`
against `(-4 : ℝ) • (divDivKillingH ∘ roundTanTracefreeCLM)`. -/
theorem factorsThroughSphereIncl_unifTrace_kerrF2Sym2_sub (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSphereIncl r
      ((unifPushTraceCLM b hb r).comp
        ((kerrF2Sym2CLM b hb r).comp
          ((unifPullSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2)))) -
       (-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2)))) := by
  have hsum_slots :
      (unifPushTraceCLM b hb r).comp
        ((kerrF2Sym2CLM b hb r).comp
          ((unifPullSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2)))) -
       (-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2))) =
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        ((((unifPushTraceCLM b hb r).comp
          ((kerrF2Sym2CLM b hb r).comp
            ((unifPullSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2)))) -
         (-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2))))).comp
          (singleSym2KillingCLM (r + 2) a₁ d₁)).comp (projKillingMatCLM (r + 2) a₁ d₁) := by
    have hslot_id : ∀ (F : Sym2KillingH (r + 2) →L[ℝ] SphereH r),
        F = ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
          (F.comp (singleSym2KillingCLM (r + 2) a₁ d₁)).comp (projKillingMatCLM (r + 2) a₁ d₁) := by
      intro F; ext T
      conv_lhs => rw [sym2KillingH_eq_sum_single (r + 2) T]
      rw [map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum, _root_.sum_apply]
      exact Finset.sum_congr rfl fun d₁ _ => rfl
    exact hslot_id _
  rw [hsum_slots]
  refine FactorsThroughSphereIncl.finset_sum Finset.univ fun a₁ _ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun d₁ _ => ?_
  refine (factorsThroughSphereIncl_of_thetaConj b hb r ?_).comp_right _
  have hout : (thetaPullbackCLM b hb r).comp (unifPushTraceCLM b hb r) =
      ∑ a₂ : Fin 3, ∑ d₂ : Fin 3,
        (mulSmoothCLM ((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b a₂ d₂) r).comp
          (projKillingMatCLM r a₂ d₂) := by
    apply clm_eq_of_singleSym2KillingCLM_eq; intro a₀ d₀
    apply clm_eq_of_smoothToSphereH_eq; intro f
    have hc := congrFun (congrArg DFunLike.coe
      (thetaPullbackCLM_comp_thetaPushforwardCLM b hb r))
      (mulSmoothCLM ((thetaConfSmooth b) ^ 3) r
        (kerrHorTraceCLM b r (singleSym2KillingCLM r a₀ d₀ (smoothToSphereH r f))))
    dsimp [unifPushTraceCLM] at hc ⊢; rw [hc]
    simp only [kerrHorTraceCLM, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      projKillingMatCLM_apply, singleSym2KillingCLM, mkSym2KillingCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases h : a₂ = a₀ ∧ d₂ = d₀
    · simp [h, mulSmoothCLM_smooth, mul_assoc]
    · simp [h, _root_.zero_apply]
  have hkerr_eq :
      (thetaPullbackCLM b hb r).comp
        ((((unifPushTraceCLM b hb r).comp
          ((kerrF2Sym2CLM b hb r).comp
            ((unifPullSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2))))).comp
          (singleSym2KillingCLM (r + 2) a₁ d₁)).comp (thetaPushforwardCLM b hb (r + 2))) =
      ∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM ((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).1)
            dirs2 dirs2_length_le).comp
            (mulSmoothCLM (unifPullTfInWeight b d e a₁ d₁) (r + 2))) := by
    ext u
    have e2 := congrFun (congrArg DFunLike.coe hout)
      (kerrF2Sym2CLM b hb r
        (unifPullSym2CLM b hb (r + 2)
          (roundTanTracefreeCLM (r + 2)
            (singleSym2KillingCLM (r + 2) a₁ d₁ (thetaPushforwardCLM b hb (r + 2) u)))))
    dsimp at e2 ⊢; rw [e2]
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply,
      kerrF2Sym2CLM, mkSym2KillingCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    have e1 := congrFun (congrArg DFunLike.coe
      (proj_unifPull_roundTanTracefree_single_push b hb (r + 2) d e a₁ d₁)) u
    dsimp at e1; rw [e1]
  have hdiv_comm :
      FactorsThroughSphereIncl r
        ((thetaPullbackCLM b hb r).comp
          ((((-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2)))).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁)).comp (thetaPushforwardCLM b hb (r + 2))) -
         ∑ m : Fin 3, ∑ n : Fin 3,
          (thetaPullbackCLM b hb r).comp
            (((mulSmoothCLM ((-4 : ℝ) • roundTanTracefreeWeight m n a₁ d₁) r).comp
              ((killLH m r).comp (killLH n (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2)))) := by
    have h1 : (((-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2)))).comp
          (singleSym2KillingCLM (r + 2) a₁ d₁)) -
        (∑ m : Fin 3, ∑ n : Fin 3,
          (mulSmoothCLM ((-4 : ℝ) • roundTanTracefreeWeight m n a₁ d₁) r).comp
            ((killLH m r).comp (killLH n (r + 1)))) =
        ∑ m : Fin 3, ∑ n : Fin 3,
          ((killWordLH [m, n] r).comp
            (mulSmoothCLM ((-4 : ℝ) • roundTanTracefreeWeight m n a₁ d₁) (r + [m, n].length)) -
           (mulSmoothCLM ((-4 : ℝ) • roundTanTracefreeWeight m n a₁ d₁) r).comp
            (killWordLH [m, n] r)) := by
      apply clm_eq_of_smoothToSphereH_eq; intro f
      have hsingle : ∀ m n : Fin 3,
          (roundTanTracefreeCLM (r + 2)
            (singleSym2KillingCLM (r + 2) a₁ d₁ (smoothToSphereH (r + 2) f))) m n =
          smoothToSphereH (r + 2) (roundTanTracefreeWeight m n a₁ d₁ * f) := by
        intro m n
        simp only [roundTanTracefreeCLM, singleSym2KillingCLM, mkSym2KillingCLM_apply,
          _root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single d₁]
          · simp [mulSmoothCLM_smooth]
          · intro d' _ hd'; simp [hd', hd'.symm, _root_.zero_apply]
          · intro hd; exact False.elim (hd (Finset.mem_univ d₁))
        · intro a' _ ha'; simp [ha', ha'.symm, _root_.zero_apply]
        · intro ha; exact False.elim (ha (Finset.mem_univ a₁))
      simp only [_root_.sub_apply, _root_.smul_apply, _root_.sum_apply,
        ContinuousLinearMap.comp_apply, divDivKillingH, projKillingMatCLM_apply, hsingle,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      simp [killWordLH, sphereIncl_smooth, mulSmoothCLM_smooth, killLH_smooth,
        ← smoothToSphereH_smul, smul_mul_assoc]
      exact (map_neg (smoothToSphereHLM r) _).symm
    have hrew :
        (thetaPullbackCLM b hb r).comp
          ((((-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2)))).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁)).comp (thetaPushforwardCLM b hb (r + 2))) -
         (∑ m : Fin 3, ∑ n : Fin 3,
          (thetaPullbackCLM b hb r).comp
            (((mulSmoothCLM ((-4 : ℝ) • roundTanTracefreeWeight m n a₁ d₁) r).comp
              ((killLH m r).comp (killLH n (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2)))) =
        (thetaPullbackCLM b hb r).comp
          (((((-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2)))).comp
              (singleSym2KillingCLM (r + 2) a₁ d₁)) -
            (∑ m : Fin 3, ∑ n : Fin 3,
              (mulSmoothCLM ((-4 : ℝ) • roundTanTracefreeWeight m n a₁ d₁) r).comp
                ((killLH m r).comp (killLH n (r + 1))))).comp
            (thetaPushforwardCLM b hb (r + 2))) := by
      ext u; simp [map_sum]
    rw [hrew, h1]
    exact ((FactorsThroughSphereIncl.finset_sum Finset.univ fun m _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun n _ =>
        factorsThroughSphereIncl_killWordLH_mulSmooth_sub [m, n] _ r).comp_right _).comp_left_of_comm
      (thetaPullbackCLM_comp_sphereIncl b hb (r + 1) r (by omega))
  let Idx4 := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)
  let CK : Idx4 → Bool → Fin 6 → Pt2 → ℝ := fun x c l p =>
    (((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b x.1.1 x.1.2).chart c p *
      (unifPullTfInWeight b x.2.1 x.2.2 a₁ d₁).chart c p) *
      kerrF2Sym2SlotCoeff b hb x.2.1 x.2.2 x.1.1 x.1.2 c l p
  have hCK : ∀ x c l, ContDiffOn ℝ smoothOrder (CK x c l) (stereoDisk2 4) := fun x c l =>
    ((((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b x.1.1 x.1.2).smooth c).contDiffOn.mul
      ((unifPullTfInWeight b x.2.1 x.2.2 a₁ d₁).smooth c).contDiffOn).mul
      (((contDiffOn_kerrSlotCoeffs b hb).1 x.2.1 x.2.2 x.1.1 x.1.2 c l).1)
  let CR : Fin 3 × Fin 3 → Bool → Fin 6 → Pt2 → ℝ := fun y =>
    so3SecondOrderCoeff (roundConjKill2Weight b ((-4 : ℝ) • roundTanTracefreeWeight y.1 y.2 a₁ d₁) y.1 y.2)
  have hCR : ∀ y c l, ContDiffOn ℝ smoothOrder (CR y c l) (stereoDisk2 4) := fun y c l =>
    (contDiff_so3SecondOrderCoeff _ c l).contDiffOn
  have hk_red : FactorsThroughSphereIncl r
      ((∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM ((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).1)
            dirs2 dirs2_length_le).comp
            (mulSmoothCLM (unifPullTfInWeight b d e a₁ d₁) (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Idx4, CK x c l p)
        (fun c l => ContDiffOn.sum fun x _ => hCK x c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CK hCK dirs2 dirs2_length_le]
    dsimp only [Idx4]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun d' _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun e' _ =>
        FactorsThroughSphereIncl.finset_sum Finset.univ fun d _ =>
          FactorsThroughSphereIncl.finset_sum Finset.univ fun e _ =>
            factorsThroughSphereIncl_mul_extendChartDiffOpCLM_mul 2 6 r _
              (unifPullTfInWeight b d e a₁ d₁) (kerrF2Sym2SlotCoeff b hb d e d' e')
              _ dirs2 dirs2_length_le
  have hr_red : FactorsThroughSphereIncl r
      ((∑ m : Fin 3, ∑ n : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM ((-4 : ℝ) • roundTanTracefreeWeight m n a₁ d₁) r).comp
            ((killLH m r).comp (killLH n (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ y : Fin 3 × Fin 3, CR y c l p)
        (fun c l => ContDiffOn.sum fun y _ => hCR y c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CR hCR dirs2 dirs2_length_le,
        Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun m _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun n _ =>
        factorsThroughSphereIncl_thetaConj_mul_kill2_sub b hb _ m n r
  have htop : ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      (∑ x : Idx4, CK x c l p) = (∑ y : Fin 3 × Fin 3, CR y c l p) := by
    intro l hl c p hp
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    obtain ⟨hs22_in, hs23_in, hs33_in⟩ := sum_slotPlanar_unifPullTfInWeight b c a₁ d₁ p
    let q := thetaFwd b p
    let J11 := dThetaFwd11 b p; let J12 := dThetaFwd12 b p; let J22 := dThetaFwd22 b p
    let W22 := slotTf22 c a₁ d₁ q; let W23 := slotTf23 c a₁ d₁ q
    let H22 := (thetaConfFactor b p)⁻¹ * (J11 ^ 2 * W22 + 2 * J11 * J12 * W23 - J12 ^ 2 * W22)
    let H23 := (thetaConfFactor b p)⁻¹ * (J11 * J12 * W22 + (J11 * J22 + J12 ^ 2) * W23 - J12 * J22 * W22)
    let H33 := (thetaConfFactor b p)⁻¹ * (J12 ^ 2 * W22 + 2 * J12 * J22 * W23 - J22 ^ 2 * W22)
    let dxx : ℝ := if l = 3 then 1 else 0
    let dxy : ℝ := if l = 4 then 1 else 0
    let dyy : ℝ := if l = 5 then 1 else 0
    let g22 := unitKerrHorG22 b p; let g23 := unitKerrHorG23 b p; let g33 := unitKerrHorG33 b p
    let Δ₀ := g22 * g33 - g23 ^ 2
    let F0_val := (2 * g23 * (H22 * dxy) + g22 * (H22 * dyy) - 2 * g23 * (H23 * dxx) -
      4 * g22 * (H23 * dxy) + 3 * g22 * (H33 * dxx)) / Δ₀
    let F1_val := (g33 * (H22 * dxy) + 2 * g23 * (H22 * dyy) - g33 * (H23 * dxx) -
      4 * g23 * (H23 * dxy) - g22 * (H23 * dyy) + 2 * g23 * (H33 * dxx) +
      g22 * (H33 * dxy)) / Δ₀
    let F2_val := (3 * g33 * (H22 * dyy) - 4 * g33 * (H23 * dxy) - 2 * g23 * (H23 * dyy) +
      g33 * (H33 * dxx) + 2 * g23 * (H33 * dxy)) / Δ₀
    have hsum_de : ∀ d' e' : Fin 3,
        (∑ d : Fin 3, ∑ e : Fin 3,
          (unifPullTfInWeight b d e a₁ d₁).chart c p *
            kerrF2Sym2SlotCoeff b hb d e d' e' c l p) =
        killingChartOfPlanar c (fun _ => F0_val) (fun _ => F1_val) (fun _ => F2_val) d' e' p := by
      intro d' e'
      have hslot : ∀ d e : Fin 3,
          kerrF2Sym2SlotCoeff b hb d e d' e' c l p =
          killingChartOfPlanar c
            (fun _ => (2 * g23 * (slotPlanar22 c d e p * dxy) + g22 * (slotPlanar22 c d e p * dyy) -
              2 * g23 * (slotPlanar23 c d e p * dxx) - 4 * g22 * (slotPlanar23 c d e p * dxy) +
              3 * g22 * (slotPlanar33 c d e p * dxx)) / Δ₀)
            (fun _ => (g33 * (slotPlanar22 c d e p * dxy) + 2 * g23 * (slotPlanar22 c d e p * dyy) -
              g33 * (slotPlanar23 c d e p * dxx) - 4 * g23 * (slotPlanar23 c d e p * dxy) -
              g22 * (slotPlanar23 c d e p * dyy) + 2 * g23 * (slotPlanar33 c d e p * dxx) +
              g22 * (slotPlanar33 c d e p * dxy)) / Δ₀)
            (fun _ => (3 * g33 * (slotPlanar22 c d e p * dyy) - 4 * g33 * (slotPlanar23 c d e p * dxy) -
              2 * g23 * (slotPlanar23 c d e p * dyy) + g33 * (slotPlanar33 c d e p * dxx) +
              2 * g23 * (slotPlanar33 c d e p * dxy)) / Δ₀) d' e' p := by
        intro d e
        obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c d e
        obtain ⟨⟨eF0, eF1, eF2⟩, _⟩ :=
          (kerrStage12_pointwise_top_eval b hb c hp l hl).2 hs22 hs23 hs33
        unfold kerrF2Sym2SlotCoeff killingChartOfPlanar
        dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy] at eF0 eF1 eF2 ⊢
        rw [eF0, eF1, eF2]
      simp_rw [hslot]
      dsimp only [F0_val, F1_val, F2_val, H22, H23, H33, q, J11, J12, J22, W22, W23]
      rw [← hs22_in, ← hs23_in, ← hs33_in]
      unfold killingChartOfPlanar; simp only [Fin.sum_univ_three]; ring
    have hpow3 := thetaConfSmooth_pow_chart b 3 c p
    have htr_c : ∀ i j : Fin 3, (kerrHorTraceCoeffSmooth b i j).chart c p = kerrHorTraceCoeffChart b i j c p :=
      fun _ _ => rfl
    have hCK_sum :
        (∑ x : Idx4, CK x c l p) =
        (thetaConfFactor b p) ^ 3 *
          (∑ d' : Fin 3, ∑ e' : Fin 3,
            kerrHorTraceCoeffChart b d' e' c p *
              killingChartOfPlanar c (fun _ => F0_val) (fun _ => F1_val) (fun _ => F2_val) d' e' p) := by
      dsimp only [Idx4]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e' _ => ?_
      rw [← hsum_de d' e', ← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [CK]; simp only [SmoothSphereFn.mul_chart, hpow3, htr_c]; ring
    rw [hCK_sum, kerrHorTrace_killingChartOfPlanar]
    obtain ⟨hpW22, hpW23, hpW33⟩ := planarOfKilling_killingChartOfPlanar c
      (slotTf22 c a₁ d₁) (slotTf23 c a₁ d₁) (fun r_pt => -slotTf22 c a₁ d₁ r_pt) q
    have hCR_sum :
        (∑ y : Fin 3 × Fin 3, CR y c l p) =
        (-4 : ℝ) * ((1 + normSq2 q) ^ 4 / 16) *
          (W22 * roundConjQXX b l p + 2 * W23 * roundConjQXY b l p - W22 * roundConjQYY b l p) := by
      rw [Fintype.sum_prod_type]
      dsimp only [CR]
      simp_rw [so3SecondOrderCoeff_roundConjKill2Weight_top b _ _ _ c l hl p,
        SmoothSphereFn.smul_chart, roundTanTracefreeWeight_chart_eq]
      dsimp only [W22, W23]
      rw [← hpW22, ← hpW23]
      have hexp :
          (∑ m : Fin 3, ∑ n : Fin 3,
            ((-4 : ℝ) * killingChartOfPlanar c (slotTf22 c a₁ d₁) (slotTf23 c a₁ d₁)
              (fun r_pt => -slotTf22 c a₁ d₁ r_pt) m n q) *
            killingChartOfPlanar c (fun _ => roundConjQXX b l p)
              (fun _ => roundConjQXY b l p) (fun _ => roundConjQYY b l p) m n q) =
          (-4 : ℝ) * ((1 + normSq2 q) ^ 4 / 16) *
            (roundConjQXX b l p * planar22OfKilling c (killingChartOfPlanar c (slotTf22 c a₁ d₁)
                (slotTf23 c a₁ d₁) (fun r_pt => -slotTf22 c a₁ d₁ r_pt)) q +
             2 * roundConjQXY b l p * planar23OfKilling c (killingChartOfPlanar c (slotTf22 c a₁ d₁)
                (slotTf23 c a₁ d₁) (fun r_pt => -slotTf22 c a₁ d₁ r_pt)) q +
             roundConjQYY b l p * planar33OfKilling c (killingChartOfPlanar c (slotTf22 c a₁ d₁)
                (slotTf23 c a₁ d₁) (fun r_pt => -slotTf22 c a₁ d₁ r_pt)) q) := by
        unfold planar22OfKilling planar23OfKilling planar33OfKilling killingChartOfPlanar
        dsimp only [q] at h1q ⊢
        simp only [Fin.sum_univ_three]
        field_simp [h1q]; ring
      rw [hexp, hpW22, hpW23, hpW33]; ring
    rw [hCR_sum]
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    have hΔ_eq : g22 * g33 - g23 ^ 2 =
        (thetaConfFactor b p) ^ 2 * (4 / (1 + normSq2 (thetaFwd b p)) ^ 2) ^ 2 *
          (dThetaFwdDet b p) ^ 2 :=
      (unitKerrHor_det_eq b p).trans hgdet
    dsimp only [F0_val, F1_val, F2_val, Δ₀]
    rw [hΔ_eq]
    dsimp only [g22, g23, g33, H22, H23, H33, q, J11, J12, J22, W22, W23, dxx, dxy, dyy]
    unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
      roundConjQXX roundConjQXY roundConjQYY
    rw [hg22, hg23, hg33, hgdet]
    unfold dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22
    dsimp only
    field_simp [hΦ, h1q, hγq, hdet]
    unfold dThetaFwdDet; ring
  have hmid := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (fun c l p => ∑ x : Idx4, CK x c l p)
    (fun c l p => ∑ y : Fin 3 × Fin 3, CR y c l p)
    (fun c l => ContDiffOn.sum fun x _ => hCK x c l)
    (fun c l => ContDiffOn.sum fun y _ => hCR y c l)
    (htop 3 (Or.inl rfl)) (htop 4 (Or.inr (Or.inl rfl))) (htop 5 (Or.inr (Or.inr rfl)))
  have hsub_eq :
      (thetaPullbackCLM b hb r).comp
        (((((unifPushTraceCLM b hb r).comp
          ((kerrF2Sym2CLM b hb r).comp
            ((unifPullSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2)))) -
         (-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2))))).comp
          (singleSym2KillingCLM (r + 2) a₁ d₁)).comp (thetaPushforwardCLM b hb (r + 2))) =
      (∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM ((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).1)
            dirs2 dirs2_length_le).comp
            (mulSmoothCLM (unifPullTfInWeight b d e a₁ d₁) (r + 2)))) -
      (thetaPullbackCLM b hb r).comp
        ((((-4 : ℝ) • ((divDivKillingH r).comp (roundTanTracefreeCLM (r + 2)))).comp
          (singleSym2KillingCLM (r + 2) a₁ d₁)).comp (thetaPushforwardCLM b hb (r + 2))) := by
    rw [← hkerr_eq]; ext u; simp
  rw [hsub_eq]
  have halg : ∀ (X X' Y Y₁ Y₂ : SphereH (r + 2) →L[ℝ] SphereH r),
      X - Y = (X - X') + (X' - Y₂) - (Y - Y₁) - (Y₁ - Y₂) := fun _ _ _ _ _ => by abel
  rw [halg _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Idx4, CK x c l p) _ dirs2 dirs2_length_le)
      _ (∑ m : Fin 3, ∑ n : Fin 3,
          (thetaPullbackCLM b hb r).comp
            (((mulSmoothCLM ((-4 : ℝ) • roundTanTracefreeWeight m n a₁ d₁) r).comp
              ((killLH m r).comp (killLH n (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2))))
      (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ y : Fin 3 × Fin 3, CR y c l p) _ dirs2 dirs2_length_le)]
  exact (((hk_red.add hmid).sub hdiv_comm).sub hr_red)

/-- **Block (1)**: `+1` Sobolev smoothing of
`unifPushWeightedTracefreeCLM 2 ∘ kerrF2Sym2CLM ∘ unifPullSym2CLM ∘ roundTanTracefreeCLM`
against `(-1 : ℝ) • (roundTanTracefreeCLM ∘ sym2KillingLapH)`. -/
theorem factorsThroughSym2KillingIncl_unifTf_kerrF2Sym2_sub (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r
      ((unifPushWeightedTracefreeCLM 2 b hb r).comp
        ((kerrF2Sym2CLM b hb r).comp
          ((unifPullSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2)))) -
       (-1 : ℝ) • ((roundTanTracefreeCLM r).comp (sym2KillingLapH r))) := by
  refine factorsThroughSym2KillingIncl_of_slots_single fun a₁ d₁ a₂ d₂ => ?_
  apply factorsThroughSphereIncl_of_thetaConj b hb r
  have hkerr_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          (((unifPushWeightedTracefreeCLM 2 b hb r).comp
            ((kerrF2Sym2CLM b hb r).comp
              ((unifPullSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2))))).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁))).comp (thetaPushforwardCLM b hb (r + 2))) =
      ∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 2 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).1)
            dirs2 dirs2_length_le).comp
            (mulSmoothCLM (unifPullTfInWeight b d e a₁ d₁) (r + 2))) := by
    have hout := thetaPullback_proj_unifPushWeightedTracefreeCLM 2 b hb r a₂ d₂
    ext u
    have e2 := congrFun (congrArg DFunLike.coe hout)
      (kerrF2Sym2CLM b hb r
        (unifPullSym2CLM b hb (r + 2)
          (roundTanTracefreeCLM (r + 2)
            (singleSym2KillingCLM (r + 2) a₁ d₁ (thetaPushforwardCLM b hb (r + 2) u)))))
    dsimp at e2 ⊢; rw [e2]
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply,
      kerrF2Sym2CLM, mkSym2KillingCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    have e1 := congrFun (congrArg DFunLike.coe
      (proj_unifPull_roundTanTracefree_single_push b hb (r + 2) d e a₁ d₁)) u
    dsimp at e1; rw [e1]
  have hround_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          (((-1 : ℝ) • ((roundTanTracefreeCLM r).comp (sym2KillingLapH r))).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁))).comp (thetaPushforwardCLM b hb (r + 2))) =
      ∑ m : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM ((-1 : ℝ) • roundTanTracefreeWeight a₂ d₂ a₁ d₁) r).comp
            ((killLH m r).comp (killLH m (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2))) := by
    have hlap :
        (projKillingMatCLM r a₂ d₂).comp
          (((-1 : ℝ) • ((roundTanTracefreeCLM r).comp (sym2KillingLapH r))).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁)) =
        ∑ m : Fin 3,
          (mulSmoothCLM ((-1 : ℝ) • roundTanTracefreeWeight a₂ d₂ a₁ d₁) r).comp
            ((killLH m r).comp (killLH m (r + 1))) := by
      apply clm_eq_of_smoothToSphereH_eq; intro f
      have hsingle :
          ((roundTanTracefreeCLM r)
            (sym2KillingLapH r (singleSym2KillingCLM (r + 2) a₁ d₁ (smoothToSphereH (r + 2) f))))
            a₂ d₂ =
          smoothToSphereH r (roundTanTracefreeWeight a₂ d₂ a₁ d₁ * sphereLap f) := by
        simp only [roundTanTracefreeCLM, sym2KillingLapH, singleSym2KillingCLM,
          mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
          projKillingMatCLM_apply]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single d₁]
          · simp [sphereLapH_smooth, mulSmoothCLM_smooth]
          · intro m' _ hm'; simp [hm', hm'.symm, _root_.zero_apply]
          · intro hd; exact False.elim (hd (Finset.mem_univ d₁))
        · intro a' _ ha'; simp [ha', ha'.symm, _root_.zero_apply]
        · intro ha; exact False.elim (ha (Finset.mem_univ a₁))
      simp only [ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, _root_.smul_apply,
        Pi.smul_apply, hsingle, ← smoothToSphereH_smul, _root_.sum_apply, killLH_smooth,
        mulSmoothCLM_smooth]
      simp only [Fin.sum_univ_three, ← smoothToSphereH_add]
      congr 1; ext ch p
      simp only [sphereLap_apply, SmoothSphereFn.sum_chart, SmoothSphereFn.add_chart,
        SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, Fin.sum_univ_three]; ring
    rw [hlap]; ext u; simp [map_sum]
  let Idx4 := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)
  let CK : Idx4 → Bool → Fin 6 → Pt2 → ℝ := fun x c l p =>
    ((unifTfOutWeight 2 b a₂ d₂ x.1.1 x.1.2).chart c p *
      (unifPullTfInWeight b x.2.1 x.2.2 a₁ d₁).chart c p) *
      kerrF2Sym2SlotCoeff b hb x.2.1 x.2.2 x.1.1 x.1.2 c l p
  have hCK : ∀ x c l, ContDiffOn ℝ smoothOrder (CK x c l) (stereoDisk2 4) := fun x c l =>
    (((unifTfOutWeight 2 b a₂ d₂ x.1.1 x.1.2).smooth c).contDiffOn.mul
      ((unifPullTfInWeight b x.2.1 x.2.2 a₁ d₁).smooth c).contDiffOn).mul
      (((contDiffOn_kerrSlotCoeffs b hb).1 x.2.1 x.2.2 x.1.1 x.1.2 c l).1)
  let CR : Fin 3 → Bool → Fin 6 → Pt2 → ℝ := fun m =>
    so3SecondOrderCoeff (roundConjKill2Weight b ((-1 : ℝ) • roundTanTracefreeWeight a₂ d₂ a₁ d₁) m m)
  have hCR : ∀ m c l, ContDiffOn ℝ smoothOrder (CR m c l) (stereoDisk2 4) := fun m c l =>
    (contDiff_so3SecondOrderCoeff _ c l).contDiffOn
  have hk_red : FactorsThroughSphereIncl r
      ((∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 2 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).1)
            dirs2 dirs2_length_le).comp
            (mulSmoothCLM (unifPullTfInWeight b d e a₁ d₁) (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Idx4, CK x c l p)
        (fun c l => ContDiffOn.sum fun x _ => hCK x c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CK hCK dirs2 dirs2_length_le]
    dsimp only [Idx4]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun d' _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun e' _ =>
        FactorsThroughSphereIncl.finset_sum Finset.univ fun d _ =>
          FactorsThroughSphereIncl.finset_sum Finset.univ fun e _ =>
            factorsThroughSphereIncl_mul_extendChartDiffOpCLM_mul 2 6 r _
              (unifPullTfInWeight b d e a₁ d₁) (kerrF2Sym2SlotCoeff b hb d e d' e')
              _ dirs2 dirs2_length_le
  have hr_red : FactorsThroughSphereIncl r
      ((∑ m : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM ((-1 : ℝ) • roundTanTracefreeWeight a₂ d₂ a₁ d₁) r).comp
            ((killLH m r).comp (killLH m (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ m : Fin 3, CR m c l p)
        (fun c l => ContDiffOn.sum fun m _ => hCR m c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CR hCR dirs2 dirs2_length_le,
        ← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun m _ =>
      factorsThroughSphereIncl_thetaConj_mul_kill2_sub b hb _ m m r
  have htop : ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      (∑ x : Idx4, CK x c l p) = (∑ m : Fin 3, CR m c l p) := by
    intro l hl c p hp
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    obtain ⟨hXX_q, hXY_q, hYY_q⟩ := sum_killVec_orthog c (thetaFwd b p)
    obtain ⟨hs22_in, hs23_in, hs33_in⟩ := sum_slotPlanar_unifPullTfInWeight b c a₁ d₁ p
    let q := thetaFwd b p
    let J11 := dThetaFwd11 b p; let J12 := dThetaFwd12 b p; let J22 := dThetaFwd22 b p
    let W22 := slotTf22 c a₁ d₁ q; let W23 := slotTf23 c a₁ d₁ q
    let H22 := (thetaConfFactor b p)⁻¹ * (J11 ^ 2 * W22 + 2 * J11 * J12 * W23 - J12 ^ 2 * W22)
    let H23 := (thetaConfFactor b p)⁻¹ * (J11 * J12 * W22 + (J11 * J22 + J12 ^ 2) * W23 - J12 * J22 * W22)
    let H33 := (thetaConfFactor b p)⁻¹ * (J12 ^ 2 * W22 + 2 * J12 * J22 * W23 - J22 ^ 2 * W22)
    let dxx : ℝ := if l = 3 then 1 else 0
    let dxy : ℝ := if l = 4 then 1 else 0
    let dyy : ℝ := if l = 5 then 1 else 0
    let g22 := unitKerrHorG22 b p; let g23 := unitKerrHorG23 b p; let g33 := unitKerrHorG33 b p
    let Δ₀ := g22 * g33 - g23 ^ 2
    let F0_val := (2 * g23 * (H22 * dxy) + g22 * (H22 * dyy) - 2 * g23 * (H23 * dxx) -
      4 * g22 * (H23 * dxy) + 3 * g22 * (H33 * dxx)) / Δ₀
    let F1_val := (g33 * (H22 * dxy) + 2 * g23 * (H22 * dyy) - g33 * (H23 * dxx) -
      4 * g23 * (H23 * dxy) - g22 * (H23 * dyy) + 2 * g23 * (H33 * dxx) +
      g22 * (H33 * dxy)) / Δ₀
    let F2_val := (3 * g33 * (H22 * dyy) - 4 * g33 * (H23 * dxy) - 2 * g23 * (H23 * dyy) +
      g33 * (H33 * dxx) + 2 * g23 * (H33 * dxy)) / Δ₀
    have hsum_de : ∀ d' e' : Fin 3,
        (∑ d : Fin 3, ∑ e : Fin 3,
          (unifPullTfInWeight b d e a₁ d₁).chart c p *
            kerrF2Sym2SlotCoeff b hb d e d' e' c l p) =
        killingChartOfPlanar c (fun _ => F0_val) (fun _ => F1_val) (fun _ => F2_val) d' e' p := by
      intro d' e'
      have hslot : ∀ d e : Fin 3,
          kerrF2Sym2SlotCoeff b hb d e d' e' c l p =
          killingChartOfPlanar c
            (fun _ => (2 * g23 * (slotPlanar22 c d e p * dxy) + g22 * (slotPlanar22 c d e p * dyy) -
              2 * g23 * (slotPlanar23 c d e p * dxx) - 4 * g22 * (slotPlanar23 c d e p * dxy) +
              3 * g22 * (slotPlanar33 c d e p * dxx)) / Δ₀)
            (fun _ => (g33 * (slotPlanar22 c d e p * dxy) + 2 * g23 * (slotPlanar22 c d e p * dyy) -
              g33 * (slotPlanar23 c d e p * dxx) - 4 * g23 * (slotPlanar23 c d e p * dxy) -
              g22 * (slotPlanar23 c d e p * dyy) + 2 * g23 * (slotPlanar33 c d e p * dxx) +
              g22 * (slotPlanar33 c d e p * dxy)) / Δ₀)
            (fun _ => (3 * g33 * (slotPlanar22 c d e p * dyy) - 4 * g33 * (slotPlanar23 c d e p * dxy) -
              2 * g23 * (slotPlanar23 c d e p * dyy) + g33 * (slotPlanar33 c d e p * dxx) +
              2 * g23 * (slotPlanar33 c d e p * dxy)) / Δ₀) d' e' p := by
        intro d e
        obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c d e
        obtain ⟨⟨eF0, eF1, eF2⟩, _⟩ :=
          (kerrStage12_pointwise_top_eval b hb c hp l hl).2 hs22 hs23 hs33
        unfold kerrF2Sym2SlotCoeff killingChartOfPlanar
        dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy] at eF0 eF1 eF2 ⊢
        rw [eF0, eF1, eF2]
      simp_rw [hslot]
      dsimp only [F0_val, F1_val, F2_val, H22, H23, H33, q, J11, J12, J22, W22, W23]
      rw [← hs22_in, ← hs23_in, ← hs33_in]
      unfold killingChartOfPlanar; simp only [Fin.sum_univ_three]; ring
    have hCK_sum :
        (∑ x : Idx4, CK x c l p) =
        ∑ d' : Fin 3, ∑ e' : Fin 3,
          (unifTfOutWeight 2 b a₂ d₂ d' e').chart c p *
            killingChartOfPlanar c (fun _ => F0_val) (fun _ => F1_val) (fun _ => F2_val) d' e' p := by
      dsimp only [Idx4]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => ?_
      rw [← hsum_de d' e', Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by dsimp [CK]; ring
    rw [hCK_sum, sum_unifTfOutWeight_killingChartOfPlanar]
    simp_rw [show ∀ m : Fin 3, CR m c l p = _ from
      fun m => so3SecondOrderCoeff_roundConjKill2Weight_top b _ m m c l hl p]
    have hCR_sum :
        (∑ m : Fin 3,
          ((-1 : ℝ) • roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q *
            killingChartOfPlanar c (fun _ => roundConjQXX b l p)
              (fun _ => roundConjQXY b l p) (fun _ => roundConjQYY b l p) m m q) =
        -(roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q *
          ((1 + normSq2 q) ^ 2 / 4) * (roundConjQXX b l p + roundConjQYY b l p) := by
      unfold killingChartOfPlanar
      simp only [Fin.sum_univ_three, SmoothSphereFn.smul_chart] at hXX_q hXY_q hYY_q ⊢
      linear_combination
        -(roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q * roundConjQXX b l p * hXX_q -
        2 * (roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q * roundConjQXY b l p * hXY_q -
        (roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q * roundConjQYY b l p * hYY_q
    rw [hCR_sum, roundTanTracefreeWeight_chart_eq]
    have hΔ_eq : g22 * g33 - g23 ^ 2 =
        (thetaConfFactor b p) ^ 2 * (4 / (1 + normSq2 (thetaFwd b p)) ^ 2) ^ 2 *
          (dThetaFwdDet b p) ^ 2 :=
      (unitKerrHor_det_eq b p).trans hgdet
    have hlin_l : ∀ (s0 : ℝ) (A0 A1 A2 : ℝ),
        s0 * killingChartOfPlanar c (fun _ => A0) (fun _ => A1) (fun _ => A2) a₂ d₂ (thetaFwd b p) =
          killingChartOfPlanar c (fun _ => s0 * A0) (fun _ => s0 * A1) (fun _ => s0 * A2)
            a₂ d₂ (thetaFwd b p) := fun _ _ _ _ => by unfold killingChartOfPlanar; ring
    have hlin_r : ∀ (s0 : ℝ) (A0 A1 A2 : Pt2 → ℝ),
        -(killingChartOfPlanar c A0 A1 A2 a₂ d₂ q) * ((1 + normSq2 q) ^ 2 / 4) * s0 =
          killingChartOfPlanar c (fun _ => -(A0 q * ((1 + normSq2 q) ^ 2 / 4) * s0))
            (fun _ => -(A1 q * ((1 + normSq2 q) ^ 2 / 4) * s0))
            (fun _ => -(A2 q * ((1 + normSq2 q) ^ 2 / 4) * s0)) a₂ d₂ (thetaFwd b p) :=
      fun _ _ _ _ => by unfold killingChartOfPlanar; dsimp only [q]; ring
    rw [hlin_l ((thetaConfFactor b p) ^ 2), hlin_r (roundConjQXX b l p + roundConjQYY b l p)]
    apply killingChartOfPlanar_const_eq
    all_goals
      dsimp only [F0_val, F1_val, F2_val, Δ₀]
      rw [hΔ_eq]
      dsimp only [g22, g23, g33, H22, H23, H33, q, J11, J12, J22, W22, W23, dxx, dxy, dyy]
      dsimp only [roundConjQXX, roundConjQXY, roundConjQYY]
      rw [hg22, hg23, hg33]
      dsimp only [dThetaFwdInv11, dThetaFwdInv12, dThetaFwdInv22]
      field_simp [hΦ, h1q, hγq, hdet]
      dsimp only [dThetaFwdDet]; ring
  have hmid := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (fun c l p => ∑ x : Idx4, CK x c l p)
    (fun c l p => ∑ m : Fin 3, CR m c l p)
    (fun c l => ContDiffOn.sum fun x _ => hCK x c l)
    (fun c l => ContDiffOn.sum fun m _ => hCR m c l)
    (htop 3 (Or.inl rfl)) (htop 4 (Or.inr (Or.inl rfl))) (htop 5 (Or.inr (Or.inr rfl)))
  have hsub_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          (((unifPushWeightedTracefreeCLM 2 b hb r).comp
            ((kerrF2Sym2CLM b hb r).comp
              ((unifPullSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2)))) -
           (-1 : ℝ) • ((roundTanTracefreeCLM r).comp (sym2KillingLapH r))).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁))).comp (thetaPushforwardCLM b hb (r + 2))) =
      (∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 2 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).1)
            dirs2 dirs2_length_le).comp
            (mulSmoothCLM (unifPullTfInWeight b d e a₁ d₁) (r + 2)))) -
      (∑ m : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM ((-1 : ℝ) • roundTanTracefreeWeight a₂ d₂ a₁ d₁) r).comp
            ((killLH m r).comp (killLH m (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2)))) := by
    rw [← hkerr_eq, ← hround_eq]; ext u; simp
  rw [hsub_eq]
  have halg : ∀ (X X' Y Y' : SphereH (r + 2) →L[ℝ] SphereH r),
      X - Y = (X - X') + (X' - Y') - (Y - Y') := fun _ _ _ _ => by abel
  rw [halg _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Idx4, CK x c l p) _ dirs2 dirs2_length_le)
      _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ m : Fin 3, CR m c l p) _ dirs2 dirs2_length_le)]
  exact (hk_red.add hmid).sub hr_red

/-- **Block (5a)**: `+1` Sobolev smoothing of
`unifPushWeightedTracefreeCLM 3 ∘ kerrBSubKOnlyCLM ∘ unifPullWeightedSym2CLM ∘ roundTanTracefreeCLM`
against `roundTanTracefreeCLM ∘ sym2KillingLapH`. -/
theorem factorsThroughSym2KillingIncl_unifTf_kerrBSubKOnly_tf_sub
    (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r
      ((unifPushWeightedTracefreeCLM 3 b hb r).comp
        ((kerrBSubKOnlyCLM b hb r).comp
          ((unifPullWeightedSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2)))) -
       (roundTanTracefreeCLM r).comp (sym2KillingLapH r)) := by
  refine factorsThroughSym2KillingIncl_of_slots_single fun a₁ d₁ a₂ d₂ => ?_
  apply factorsThroughSphereIncl_of_thetaConj b hb r
  let InW : Fin 3 → Fin 3 → SmoothSphereFn := fun d e =>
    thetaConfInvSmooth b * unifPullTfInWeight b d e a₁ d₁
  have hin : ∀ d e : Fin 3,
      (projKillingMatCLM (r + 2) d e).comp
        (((unifPullWeightedSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2))).comp
          ((singleSym2KillingCLM (r + 2) a₁ d₁).comp (thetaPushforwardCLM b hb (r + 2)))) =
      mulSmoothCLM (InW d e) (r + 2) := by
    intro d e
    have h1 := proj_unifPull_roundTanTracefree_single_push b hb (r + 2) d e a₁ d₁
    apply clm_eq_of_smoothToSphereH_eq; intro f
    have e1 := congrFun (congrArg DFunLike.coe h1) (smoothToSphereH (r + 2) f)
    dsimp [unifPullWeightedSym2CLM, InW] at e1 ⊢
    rw [e1, mulSmoothCLM_smooth, mulSmoothCLM_smooth, mulSmoothCLM_smooth, mul_assoc]
  have hkerr_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          (((unifPushWeightedTracefreeCLM 3 b hb r).comp
            ((kerrBSubKOnlyCLM b hb r).comp
              ((unifPullWeightedSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2))))).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁))).comp (thetaPushforwardCLM b hb (r + 2))) =
      ∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 3 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrBSubKOnlySlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).2.2.2)
            dirs2 dirs2_length_le).comp (mulSmoothCLM (InW d e) (r + 2))) := by
    have hout := thetaPullback_proj_unifPushWeightedTracefreeCLM 3 b hb r a₂ d₂
    ext u
    have e2 := congrFun (congrArg DFunLike.coe hout)
      (kerrBSubKOnlyCLM b hb r
        (unifPullWeightedSym2CLM b hb (r + 2)
          (roundTanTracefreeCLM (r + 2)
            (singleSym2KillingCLM (r + 2) a₁ d₁ (thetaPushforwardCLM b hb (r + 2) u)))))
    dsimp at e2 ⊢; rw [e2]
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply,
      kerrBSubKOnlyCLM, mkSym2KillingCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    have e1 := congrFun (congrArg DFunLike.coe (hin d e)) u
    dsimp at e1; rw [e1]
  have hround_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          (((roundTanTracefreeCLM r).comp (sym2KillingLapH r)).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁))).comp (thetaPushforwardCLM b hb (r + 2))) =
      ∑ m : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM (roundTanTracefreeWeight a₂ d₂ a₁ d₁) r).comp
            ((killLH m r).comp (killLH m (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2))) := by
    have hlap :
        (projKillingMatCLM r a₂ d₂).comp
          (((roundTanTracefreeCLM r).comp (sym2KillingLapH r)).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁)) =
        ∑ m : Fin 3,
          (mulSmoothCLM (roundTanTracefreeWeight a₂ d₂ a₁ d₁) r).comp
            ((killLH m r).comp (killLH m (r + 1))) := by
      apply clm_eq_of_smoothToSphereH_eq; intro f
      have hsingle :
          ((roundTanTracefreeCLM r)
            (sym2KillingLapH r (singleSym2KillingCLM (r + 2) a₁ d₁ (smoothToSphereH (r + 2) f))))
            a₂ d₂ =
          smoothToSphereH r (roundTanTracefreeWeight a₂ d₂ a₁ d₁ * sphereLap f) := by
        simp only [roundTanTracefreeCLM, sym2KillingLapH, singleSym2KillingCLM,
          mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
          projKillingMatCLM_apply]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single d₁]
          · simp [sphereLapH_smooth, mulSmoothCLM_smooth]
          · intro m' _ hm'; simp [hm', hm'.symm, _root_.zero_apply]
          · intro hd; exact False.elim (hd (Finset.mem_univ d₁))
        · intro a' _ ha'; simp [ha', ha'.symm, _root_.zero_apply]
        · intro ha; exact False.elim (ha (Finset.mem_univ a₁))
      simp only [ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, hsingle,
        _root_.sum_apply, killLH_smooth, mulSmoothCLM_smooth]
      simp only [Fin.sum_univ_three, ← smoothToSphereH_add]
      congr 1; ext ch p
      simp only [sphereLap_apply, SmoothSphereFn.sum_chart, SmoothSphereFn.add_chart,
        SmoothSphereFn.mul_chart, Fin.sum_univ_three]
      ring
    rw [hlap]; ext u; simp [map_sum]
  let Idx4 := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)
  let CK : Idx4 → Bool → Fin 6 → Pt2 → ℝ := fun x c l p =>
    ((unifTfOutWeight 3 b a₂ d₂ x.1.1 x.1.2).chart c p * (InW x.2.1 x.2.2).chart c p) *
      kerrBSubKOnlySlotCoeff b hb x.2.1 x.2.2 x.1.1 x.1.2 c l p
  have hCK : ∀ x c l, ContDiffOn ℝ smoothOrder (CK x c l) (stereoDisk2 4) := fun x c l =>
    (((unifTfOutWeight 3 b a₂ d₂ x.1.1 x.1.2).smooth c).contDiffOn.mul
      ((InW x.2.1 x.2.2).smooth c).contDiffOn).mul
      (((contDiffOn_kerrSlotCoeffs b hb).1 x.2.1 x.2.2 x.1.1 x.1.2 c l).2.2.2)
  let CR : Fin 3 → Bool → Fin 6 → Pt2 → ℝ := fun m =>
    so3SecondOrderCoeff (roundConjKill2Weight b (roundTanTracefreeWeight a₂ d₂ a₁ d₁) m m)
  have hCR : ∀ m c l, ContDiffOn ℝ smoothOrder (CR m c l) (stereoDisk2 4) := fun m c l =>
    (contDiff_so3SecondOrderCoeff _ c l).contDiffOn
  have hk_red : FactorsThroughSphereIncl r
      ((∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 3 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrBSubKOnlySlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).2.2.2)
            dirs2 dirs2_length_le).comp (mulSmoothCLM (InW d e) (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Idx4, CK x c l p)
        (fun c l => ContDiffOn.sum fun x _ => hCK x c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CK hCK dirs2 dirs2_length_le]
    dsimp only [Idx4]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun d' _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun e' _ =>
        FactorsThroughSphereIncl.finset_sum Finset.univ fun d _ =>
          FactorsThroughSphereIncl.finset_sum Finset.univ fun e _ =>
            factorsThroughSphereIncl_mul_extendChartDiffOpCLM_mul 2 6 r _ (InW d e)
              (kerrBSubKOnlySlotCoeff b hb d e d' e') _ dirs2 dirs2_length_le
  have hr_red : FactorsThroughSphereIncl r
      ((∑ m : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM (roundTanTracefreeWeight a₂ d₂ a₁ d₁) r).comp
            ((killLH m r).comp (killLH m (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ m : Fin 3, CR m c l p)
        (fun c l => ContDiffOn.sum fun m _ => hCR m c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CR hCR dirs2 dirs2_length_le,
        ← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun m _ =>
      factorsThroughSphereIncl_thetaConj_mul_kill2_sub b hb _ m m r
  have htop : ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      (∑ x : Idx4, CK x c l p) = (∑ m : Fin 3, CR m c l p) := by
    intro l hl c p hp
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    obtain ⟨hXX_q, hXY_q, hYY_q⟩ := sum_killVec_orthog c (thetaFwd b p)
    obtain ⟨hs22_in, hs23_in, hs33_in⟩ := sum_slotPlanar_unifPullTfInWeight b c a₁ d₁ p
    let q := thetaFwd b p
    let J11 := dThetaFwd11 b p; let J12 := dThetaFwd12 b p; let J22 := dThetaFwd22 b p
    let W22 := slotTf22 c a₁ d₁ q; let W23 := slotTf23 c a₁ d₁ q
    let K22 := (thetaConfFactor b p)⁻¹ * ((thetaConfFactor b p)⁻¹ *
      (J11 ^ 2 * W22 + 2 * J11 * J12 * W23 - J12 ^ 2 * W22))
    let K23 := (thetaConfFactor b p)⁻¹ * ((thetaConfFactor b p)⁻¹ *
      (J11 * J12 * W22 + (J11 * J22 + J12 ^ 2) * W23 - J12 * J22 * W22))
    let K33 := (thetaConfFactor b p)⁻¹ * ((thetaConfFactor b p)⁻¹ *
      (J12 ^ 2 * W22 + 2 * J12 * J22 * W23 - J22 ^ 2 * W22))
    let dxx : ℝ := if l = 3 then 1 else 0
    let dxy : ℝ := if l = 4 then 1 else 0
    let dyy : ℝ := if l = 5 then 1 else 0
    let g22 := unitKerrHorG22 b p; let g23 := unitKerrHorG23 b p; let g33 := unitKerrHorG33 b p
    let Δ₀ := g22 * g33 - g23 ^ 2
    let B0_val := (g22 * (K22 * dyy) - g22 * (K33 * dxx) + 2 * g23 * (K23 * dxx) -
      2 * g23 * (K22 * dxy)) / Δ₀
    let B1_val := (g22 * (K23 * dyy) - g22 * (K33 * dxy) + g33 * (K23 * dxx) -
      g33 * (K22 * dxy)) / Δ₀
    let B2_val := (2 * g23 * (K23 * dyy) - 2 * g23 * (K33 * dxy) - g33 * (K22 * dyy) +
      g33 * (K33 * dxx)) / Δ₀
    have hInW_c : ∀ d e : Fin 3,
        (InW d e).chart c p = (thetaConfFactor b p)⁻¹ * (unifPullTfInWeight b d e a₁ d₁).chart c p :=
      fun _ _ => rfl
    have hsum_de : ∀ d' e' : Fin 3,
        (∑ d : Fin 3, ∑ e : Fin 3,
          (InW d e).chart c p * kerrBSubKOnlySlotCoeff b hb d e d' e' c l p) =
        killingChartOfPlanar c (fun _ => B0_val) (fun _ => B1_val) (fun _ => B2_val) d' e' p := by
      intro d' e'
      have hslot : ∀ d e : Fin 3,
          kerrBSubKOnlySlotCoeff b hb d e d' e' c l p =
          killingChartOfPlanar c
            (fun _ => (g22 * (slotPlanar22 c d e p * dyy) - g22 * (slotPlanar33 c d e p * dxx) +
              2 * g23 * (slotPlanar23 c d e p * dxx) - 2 * g23 * (slotPlanar22 c d e p * dxy)) / Δ₀)
            (fun _ => (g22 * (slotPlanar23 c d e p * dyy) - g22 * (slotPlanar33 c d e p * dxy) +
              g33 * (slotPlanar23 c d e p * dxx) - g33 * (slotPlanar22 c d e p * dxy)) / Δ₀)
            (fun _ => (2 * g23 * (slotPlanar23 c d e p * dyy) - 2 * g23 * (slotPlanar33 c d e p * dxy) -
              g33 * (slotPlanar22 c d e p * dyy) + g33 * (slotPlanar33 c d e p * dxx)) / Δ₀) d' e' p := by
        intro d e
        obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c d e
        obtain ⟨eB0, eB1, eB2⟩ :=
          (kerrBSub_pointwise_top_eval b hb c hp l hl).2 hs22 hs23 hs33
        unfold kerrBSubKOnlySlotCoeff killingChartOfPlanar
        dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy] at eB0 eB1 eB2 ⊢
        rw [eB0, eB1, eB2]
      simp_rw [hInW_c, hslot]
      dsimp only [B0_val, B1_val, B2_val, K22, K23, K33, q, J11, J12, J22, W22, W23]
      rw [← hs22_in, ← hs23_in, ← hs33_in]
      unfold killingChartOfPlanar; simp only [Fin.sum_univ_three]; ring
    have hCK_sum :
        (∑ x : Idx4, CK x c l p) =
        ∑ d' : Fin 3, ∑ e' : Fin 3,
          (unifTfOutWeight 3 b a₂ d₂ d' e').chart c p *
            killingChartOfPlanar c (fun _ => B0_val) (fun _ => B1_val) (fun _ => B2_val) d' e' p := by
      dsimp only [Idx4]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => ?_
      rw [← hsum_de d' e', Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by dsimp [CK]; ring
    rw [hCK_sum, sum_unifTfOutWeight_killingChartOfPlanar]
    simp_rw [show ∀ m : Fin 3, CR m c l p = _ from
      fun m => so3SecondOrderCoeff_roundConjKill2Weight_top b _ m m c l hl p]
    have hCR_sum :
        (∑ m : Fin 3,
          (roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q *
            killingChartOfPlanar c (fun _ => roundConjQXX b l p)
              (fun _ => roundConjQXY b l p) (fun _ => roundConjQYY b l p) m m q) =
        (roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q *
          ((1 + normSq2 q) ^ 2 / 4) * (roundConjQXX b l p + roundConjQYY b l p) := by
      unfold killingChartOfPlanar
      simp only [Fin.sum_univ_three] at hXX_q hXY_q hYY_q ⊢
      linear_combination
        (roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q * roundConjQXX b l p * hXX_q +
        2 * (roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q * roundConjQXY b l p * hXY_q +
        (roundTanTracefreeWeight a₂ d₂ a₁ d₁).chart c q * roundConjQYY b l p * hYY_q
    rw [hCR_sum, roundTanTracefreeWeight_chart_eq]
    have hΔ_eq : g22 * g33 - g23 ^ 2 =
        (thetaConfFactor b p) ^ 2 * (4 / (1 + normSq2 (thetaFwd b p)) ^ 2) ^ 2 *
          (dThetaFwdDet b p) ^ 2 :=
      (unitKerrHor_det_eq b p).trans hgdet
    have hlin_l : ∀ (s0 : ℝ) (A0 A1 A2 : ℝ),
        s0 * killingChartOfPlanar c (fun _ => A0) (fun _ => A1) (fun _ => A2) a₂ d₂ (thetaFwd b p) =
          killingChartOfPlanar c (fun _ => s0 * A0) (fun _ => s0 * A1) (fun _ => s0 * A2)
            a₂ d₂ (thetaFwd b p) := fun _ _ _ _ => by unfold killingChartOfPlanar; ring
    have hlin_r : ∀ (s0 : ℝ) (A0 A1 A2 : Pt2 → ℝ),
        killingChartOfPlanar c A0 A1 A2 a₂ d₂ q * ((1 + normSq2 q) ^ 2 / 4) * s0 =
          killingChartOfPlanar c (fun _ => A0 q * ((1 + normSq2 q) ^ 2 / 4) * s0)
            (fun _ => A1 q * ((1 + normSq2 q) ^ 2 / 4) * s0)
            (fun _ => A2 q * ((1 + normSq2 q) ^ 2 / 4) * s0) a₂ d₂ (thetaFwd b p) :=
      fun _ _ _ _ => by unfold killingChartOfPlanar; dsimp only [q]; ring
    rw [hlin_l ((thetaConfFactor b p) ^ 3), hlin_r (roundConjQXX b l p + roundConjQYY b l p)]
    apply killingChartOfPlanar_const_eq
    all_goals
      dsimp only [B0_val, B1_val, B2_val, Δ₀]
      rw [hΔ_eq]
      dsimp only [g22, g23, g33, K22, K23, K33, q, J11, J12, J22, W22, W23, dxx, dxy, dyy]
      dsimp only [roundConjQXX, roundConjQXY, roundConjQYY]
      rw [hg22, hg23, hg33]
      dsimp only [dThetaFwdInv11, dThetaFwdInv12, dThetaFwdInv22]
      field_simp [hΦ, h1q, hγq, hdet]
      dsimp only [dThetaFwdDet]; ring
  have hmid := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (fun c l p => ∑ x : Idx4, CK x c l p)
    (fun c l p => ∑ m : Fin 3, CR m c l p)
    (fun c l => ContDiffOn.sum fun x _ => hCK x c l)
    (fun c l => ContDiffOn.sum fun m _ => hCR m c l)
    (htop 3 (Or.inl rfl)) (htop 4 (Or.inr (Or.inl rfl))) (htop 5 (Or.inr (Or.inr rfl)))
  have hsub_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          (((unifPushWeightedTracefreeCLM 3 b hb r).comp
            ((kerrBSubKOnlyCLM b hb r).comp
              ((unifPullWeightedSym2CLM b hb (r + 2)).comp (roundTanTracefreeCLM (r + 2)))) -
           (roundTanTracefreeCLM r).comp (sym2KillingLapH r)).comp
            (singleSym2KillingCLM (r + 2) a₁ d₁))).comp (thetaPushforwardCLM b hb (r + 2))) =
      (∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 3 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrBSubKOnlySlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).2.2.2)
            dirs2 dirs2_length_le).comp (mulSmoothCLM (InW d e) (r + 2)))) -
      (∑ m : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM (roundTanTracefreeWeight a₂ d₂ a₁ d₁) r).comp
            ((killLH m r).comp (killLH m (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2)))) := by
    rw [← hkerr_eq, ← hround_eq]; ext u; simp
  rw [hsub_eq]
  have halg : ∀ (X X' Y Y' : SphereH (r + 2) →L[ℝ] SphereH r),
      X - Y = (X - X') + (X' - Y') - (Y - Y') := fun _ _ _ _ => by abel
  rw [halg _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Idx4, CK x c l p) _ dirs2 dirs2_length_le)
      _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ m : Fin 3, CR m c l p) _ dirs2 dirs2_length_le)]
  exact (hk_red.add hmid).sub hr_red

/-- **Exact Uniformized Tracefree + Pure-Trace Reconstruction of `kerrKFullCLM`**:
`kerrKFullCLM b hb r = unifPullWeightedSym2CLM (unifPushWeightedTracefreeCLM 2 (kerrKFullCLM)) +
unifPullPureTraceCLM (unifPushTraceCLM (kerrKFullCLM))`. -/
theorem kerrKFullCLM_decomp (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    kerrKFullCLM b hb r =
      (unifPullWeightedSym2CLM b hb r).comp
        ((unifPushWeightedTracefreeCLM 2 b hb r).comp (kerrKFullCLM b hb r)) +
      (unifPullPureTraceCLM b hb r).comp
        ((unifPushTraceCLM b hb r).comp (kerrKFullCLM b hb r)) := by
  have hsum_tan_planar : ∀ (c : Bool) (A0 A1 A2 : Pt2 → ℝ) (d e : Fin 3) (p : Pt2),
      (∑ d₁ : Fin 3, ∑ e₁ : Fin 3,
        (sphereTanProjSmooth d d₁).chart c p * (sphereTanProjSmooth e e₁).chart c p *
          killingChartOfPlanar c A0 A1 A2 d₁ e₁ p) =
      killingChartOfPlanar c A0 A1 A2 d e p := by
    intro c A0 A1 A2 d e p
    have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c p
    simp only [sphereTanProjSmooth_chart]
    unfold killingChartOfPlanar
    simp only [Fin.sum_univ_three] at hXX hXY hYY ⊢
    have hfact :
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 0 p + killVecY c d p * killVecY c 0 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 0 p + killVecY c e p * killVecY c 0 p)) * (killVecX c 0 p * killVecX c 0 p * A0 p + (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * A1 p + killVecY c 0 p * killVecY c 0 p * A2 p) +
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 0 p + killVecY c d p * killVecY c 0 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 1 p + killVecY c e p * killVecY c 1 p)) * (killVecX c 0 p * killVecX c 1 p * A0 p + (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * A1 p + killVecY c 0 p * killVecY c 1 p * A2 p) +
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 0 p + killVecY c d p * killVecY c 0 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 2 p + killVecY c e p * killVecY c 2 p)) * (killVecX c 0 p * killVecX c 2 p * A0 p + (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * A1 p + killVecY c 0 p * killVecY c 2 p * A2 p) +
        ((4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 1 p + killVecY c d p * killVecY c 1 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 0 p + killVecY c e p * killVecY c 0 p)) * (killVecX c 1 p * killVecX c 0 p * A0 p + (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * A1 p + killVecY c 1 p * killVecY c 0 p * A2 p) +
         (4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 1 p + killVecY c d p * killVecY c 1 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 1 p + killVecY c e p * killVecY c 1 p)) * (killVecX c 1 p * killVecX c 1 p * A0 p + (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * A1 p + killVecY c 1 p * killVecY c 1 p * A2 p) +
         (4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 1 p + killVecY c d p * killVecY c 1 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 2 p + killVecY c e p * killVecY c 2 p)) * (killVecX c 1 p * killVecX c 2 p * A0 p + (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * A1 p + killVecY c 1 p * killVecY c 2 p * A2 p)) +
        ((4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 2 p + killVecY c d p * killVecY c 2 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 0 p + killVecY c e p * killVecY c 0 p)) * (killVecX c 2 p * killVecX c 0 p * A0 p + (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * A1 p + killVecY c 2 p * killVecY c 0 p * A2 p) +
         (4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 2 p + killVecY c d p * killVecY c 2 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 1 p + killVecY c e p * killVecY c 1 p)) * (killVecX c 2 p * killVecX c 1 p * A0 p + (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * A1 p + killVecY c 2 p * killVecY c 1 p * A2 p) +
         (4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * killVecX c 2 p + killVecY c d p * killVecY c 2 p) * ((4 / (1 + normSq2 p) ^ 2) * (killVecX c e p * killVecX c 2 p + killVecY c e p * killVecY c 2 p)) * (killVecX c 2 p * killVecX c 2 p * A0 p + (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * A1 p + killVecY c 2 p * killVecY c 2 p * A2 p)) =
        (4 / (1 + normSq2 p) ^ 2) ^ 2 *
          ((killVecX c d p * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) +
            killVecY c d p * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p)) *
           (killVecX c e p * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) +
            killVecY c e p * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p)) * A0 p +
           ((killVecX c d p * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) +
             killVecY c d p * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p)) *
            (killVecX c e p * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) +
             killVecY c e p * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2)) +
            (killVecX c d p * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) +
             killVecY c d p * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2)) *
            (killVecX c e p * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) +
             killVecY c e p * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p))) * A1 p +
           (killVecX c d p * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) +
            killVecY c d p * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2)) *
           (killVecX c e p * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) +
            killVecY c e p * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2)) * A2 p) := by
      ring
    rw [hfact, hXX, hXY, hYY]; field_simp [h1p]; ring
  have hL_rec :
      (unifPullWeightedSym2CLM b hb r).comp (unifPushWeightedTracefreeCLM 2 b hb r) +
        (unifPullPureTraceCLM b hb r).comp (unifPushTraceCLM b hb r) =
      mkSym2KillingCLM fun d e =>
        ∑ d₁ : Fin 3, ∑ e₁ : Fin 3,
          (mulSmoothCLM (sphereTanProjSmooth d d₁ * sphereTanProjSmooth e e₁) r).comp
            (projKillingMatCLM r d₁ e₁) := by
    apply clm_eq_of_singleSym2KillingCLM_eq; intro d₀ e₀
    apply clm_eq_of_smoothToSphereH_eq; intro f; ext d e
    have htf_part :
        (unifPullWeightedSym2CLM b hb r
          (unifPushWeightedTracefreeCLM 2 b hb r
            (singleSym2KillingCLM r d₀ e₀ (smoothToSphereH r f)))) d e =
        smoothToSphereH r
          ((∑ a : Fin 3, ∑ m : Fin 3,
            thetaConfInvSmooth b *
              (thetaConfInvSmooth b * thetaPullMatSmooth b d a * thetaPullMatSmooth b e m) *
              unifTfOutWeight 2 b a m d₀ e₀) * f) := by
      simp only [unifPullWeightedSym2CLM, unifPullSym2CLM, mkSym2KillingCLM_apply,
        ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, _root_.sum_apply]
      have hslot : ∀ a m : Fin 3,
          thetaPullbackCLM b hb r
            (unifPushWeightedTracefreeCLM 2 b hb r
              (singleSym2KillingCLM r d₀ e₀ (smoothToSphereH r f)) a m) =
          smoothToSphereH r (unifTfOutWeight 2 b a m d₀ e₀ * f) := by
        intro a m
        have e := congrFun (congrArg DFunLike.coe
          (thetaPullback_proj_unifPushWeightedTracefreeCLM 2 b hb r a m))
          (singleSym2KillingCLM r d₀ e₀ (smoothToSphereH r f))
        dsimp at e ⊢; rw [e]
        simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply,
          singleSym2KillingCLM, mkSym2KillingCLM_apply]
        rw [Finset.sum_eq_single d₀]
        · rw [Finset.sum_eq_single e₀]
          · simp [mulSmoothCLM_smooth]
          · intro e' _ he'; simp [he', he'.symm, _root_.zero_apply]
          · intro he; exact False.elim (he (Finset.mem_univ e₀))
        · intro d' _ hd'; simp [hd', hd'.symm, _root_.zero_apply]
        · intro hd; exact False.elim (hd (Finset.mem_univ d₀))
      simp_rw [hslot, mulSmoothCLM_smooth, map_sum, mulSmoothCLM_smooth]
      simp only [Fin.sum_univ_three, ← smoothToSphereH_add]; congr 1; ext ch p
      simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.add_chart, SmoothSphereFn.mul_chart,
        Fin.sum_univ_three]; ring
    have htr_part :
        (unifPullPureTraceCLM b hb r
          (unifPushTraceCLM b hb r
            (singleSym2KillingCLM r d₀ e₀ (smoothToSphereH r f)))) d e =
        smoothToSphereH r
          ((1 / 2 : ℝ) •
            ((kerrHorMetricSym2Smooth b d e * (thetaConfInvSmooth b) ^ 3) *
             ((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b d₀ e₀)) * f) := by
      simp only [unifPullPureTraceCLM, unifPushTraceCLM, mkSym2KillingCLM_apply,
        ContinuousLinearMap.comp_apply, _root_.smul_apply]
      have hc := congrFun (congrArg DFunLike.coe
        (thetaPullbackCLM_comp_thetaPushforwardCLM b hb r))
        (mulSmoothCLM ((thetaConfSmooth b) ^ 3) r
          (kerrHorTraceCLM b r (singleSym2KillingCLM r d₀ e₀ (smoothToSphereH r f))))
      dsimp at hc; rw [hc]
      have htr0 :
          kerrHorTraceCLM b r (singleSym2KillingCLM r d₀ e₀ (smoothToSphereH r f)) =
          smoothToSphereH r (kerrHorTraceCoeffSmooth b d₀ e₀ * f) := by
        simp only [kerrHorTraceCLM, singleSym2KillingCLM, _root_.sum_apply,
          ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, mkSym2KillingCLM_apply]
        rw [Finset.sum_eq_single d₀]
        · rw [Finset.sum_eq_single e₀]
          · simp [mulSmoothCLM_smooth]
          · intro e' _ he'; simp [he', he'.symm, _root_.zero_apply]
          · intro he; exact False.elim (he (Finset.mem_univ e₀))
        · intro d' _ hd'; simp [hd', hd'.symm, _root_.zero_apply]
        · intro hd; exact False.elim (hd (Finset.mem_univ d₀))
      rw [htr0, mulSmoothCLM_smooth, mulSmoothCLM_smooth, ← smoothToSphereH_smul]
      congr 1; ext ch p; simp only [SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart]; ring
    have hrhs :
        (∑ d₁ : Fin 3, ∑ e₁ : Fin 3,
          mulSmoothCLM (sphereTanProjSmooth d d₁ * sphereTanProjSmooth e e₁) r
            ((singleSym2KillingCLM r d₀ e₀ (smoothToSphereH r f)) d₁ e₁)) =
        smoothToSphereH r ((sphereTanProjSmooth d d₀ * sphereTanProjSmooth e e₀) * f) := by
      simp only [singleSym2KillingCLM, mkSym2KillingCLM_apply]
      rw [Finset.sum_eq_single d₀]
      · rw [Finset.sum_eq_single e₀]
        · simp [mulSmoothCLM_smooth]
        · intro e' _ he'; simp [he', he'.symm, _root_.zero_apply]
        · intro he; exact False.elim (he (Finset.mem_univ e₀))
      · intro d' _ hd'; simp [hd', hd'.symm, _root_.zero_apply]
      · intro hd; exact False.elim (hd (Finset.mem_univ d₀))
    dsimp only [ContinuousLinearMap.comp_apply]
    simp only [_root_.add_apply, Pi.add_apply, mkSym2KillingCLM_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, htf_part, htr_part, hrhs,
      ← smoothToSphereH_add]
    congr 1; ext ch p
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have hinv_c : (thetaConfInvSmooth b).chart ch p = (thetaConfFactor b p)⁻¹ := rfl
    have hpow2 := thetaConfSmooth_pow_chart b 2 ch p
    have hpow3 := thetaConfSmooth_pow_chart b 3 ch p
    have hipow3 := thetaConfInvSmooth_pow_chart b 3 ch p
    have hMN_d := sum_thetaPullMat_thetaPushMat b ch d d₀ p
    have hMN_e := sum_thetaPullMat_thetaPushMat b ch e e₀ p
    have hMN_g :
        (∑ a : Fin 3, ∑ m : Fin 3,
          thetaPullMatChart b d a ch p * thetaPullMatChart b e m ch p *
            (∑ d' : Fin 3, ∑ e' : Fin 3,
              thetaPushMatChart b a d' ch p * thetaPushMatChart b m e' ch p *
                (kerrHorMetricSym2Smooth b d' e').chart ch p)) =
        (kerrHorMetricSym2Smooth b d e).chart ch p := by
      have hreord :
          (∑ a : Fin 3, ∑ m : Fin 3,
            thetaPullMatChart b d a ch p * thetaPullMatChart b e m ch p *
              (∑ d' : Fin 3, ∑ e' : Fin 3,
                thetaPushMatChart b a d' ch p * thetaPushMatChart b m e' ch p *
                  (kerrHorMetricSym2Smooth b d' e').chart ch p)) =
          ∑ d' : Fin 3, ∑ e' : Fin 3,
            (∑ a : Fin 3, thetaPullMatChart b d a ch p * thetaPushMatChart b a d' ch p) *
            (∑ m : Fin 3, thetaPullMatChart b e m ch p * thetaPushMatChart b m e' ch p) *
            killingChartOfPlanar ch (unitKerrHorG22 b) (unitKerrHorG23 b) (unitKerrHorG33 b) d' e' p := by
        change _ = ∑ d' : Fin 3, ∑ e' : Fin 3, _ * _ * (kerrHorMetricSym2Smooth b d' e').chart ch p
        simp only [Fin.sum_univ_three]; ring
      rw [hreord]
      simp_rw [sum_thetaPullMat_thetaPushMat]
      exact hsum_tan_planar ch (unitKerrHorG22 b) (unitKerrHorG23 b) (unitKerrHorG33 b) d e p
    have hpull_c : ∀ i j : Fin 3, (thetaPullMatSmooth b i j).chart ch p = thetaPullMatChart b i j ch p :=
      fun _ _ => rfl
    have hpush_c : ∀ i j : Fin 3, (thetaPushMatSmooth b i j).chart ch p = thetaPushMatChart b i j ch p :=
      fun _ _ => rfl
    have htr_c : ∀ i j : Fin 3, (kerrHorTraceCoeffSmooth b i j).chart ch p = kerrHorTraceCoeffChart b i j ch p :=
      fun _ _ => rfl
    unfold unifTfOutWeight
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
      SmoothSphereFn.smul_chart, SmoothSphereFn.sum_chart, hinv_c, hpow2, hpow3, hipow3,
      hpull_c, hpush_c, htr_c]
    have hsplit_am :
        (∑ a : Fin 3, ∑ m : Fin 3,
          (thetaConfFactor b p)⁻¹ *
            ((thetaConfFactor b p)⁻¹ * thetaPullMatChart b d a ch p * thetaPullMatChart b e m ch p) *
            ((thetaConfFactor b p) ^ 2 *
              (thetaPushMatChart b a d₀ ch p * thetaPushMatChart b m e₀ ch p -
               (1 / 2 : ℝ) * kerrHorTraceCoeffChart b d₀ e₀ ch p *
                ∑ d' : Fin 3, ∑ e' : Fin 3,
                  thetaPushMatChart b a d' ch p * thetaPushMatChart b m e' ch p *
                    (kerrHorMetricSym2Smooth b d' e').chart ch p))) =
        ((thetaConfFactor b p)⁻¹ ^ 2 * (thetaConfFactor b p) ^ 2) *
          ((∑ a : Fin 3, thetaPullMatChart b d a ch p * thetaPushMatChart b a d₀ ch p) *
           (∑ m : Fin 3, thetaPullMatChart b e m ch p * thetaPushMatChart b m e₀ ch p) -
           (1 / 2 : ℝ) * kerrHorTraceCoeffChart b d₀ e₀ ch p *
            (∑ a : Fin 3, ∑ m : Fin 3,
              thetaPullMatChart b d a ch p * thetaPullMatChart b e m ch p *
                (∑ d' : Fin 3, ∑ e' : Fin 3,
                  thetaPushMatChart b a d' ch p * thetaPushMatChart b m e' ch p *
                    (kerrHorMetricSym2Smooth b d' e').chart ch p))) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hsplit_am, hMN_d, hMN_e, hMN_g]
    field_simp [hΦ]; ring
  have hcomp :
      ((unifPullWeightedSym2CLM b hb r).comp
        ((unifPushWeightedTracefreeCLM 2 b hb r).comp (kerrKFullCLM b hb r)) +
      (unifPullPureTraceCLM b hb r).comp
        ((unifPushTraceCLM b hb r).comp (kerrKFullCLM b hb r))) =
      (((unifPullWeightedSym2CLM b hb r).comp (unifPushWeightedTracefreeCLM 2 b hb r) +
        (unifPullPureTraceCLM b hb r).comp (unifPushTraceCLM b hb r))).comp (kerrKFullCLM b hb r) := by
    ext T d e; rfl
  rw [hcomp, hL_rec]
  apply clm_eq_of_singleSym2KillingCLM_eq; intro a₀ m₀
  apply clm_eq_of_smoothToSphereH_eq; intro f; ext d e
  simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, _root_.sum_apply,
    projKillingMatCLM_apply, kerrKFullCLM, singleSym2KillingCLM]
  have hinner : ∀ d₁ e₁ : Fin 3,
      (∑ a₁ : Fin 3, ∑ m₁ : Fin 3,
        extendChartDiffOpCLM 2 6 r (kerrKFullSlotCoeff b hb a₁ m₁ d₁ e₁)
          (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ m₁ d₁ e₁ c l).2.1)
          dirs2 dirs2_length_le
          ((if a₁ = a₀ ∧ m₁ = m₀ then ContinuousLinearMap.id ℝ (SphereH (r + 2)) else 0)
            (smoothToSphereH (r + 2) f))) =
      extendChartDiffOpCLM 2 6 r (kerrKFullSlotCoeff b hb a₀ m₀ d₁ e₁)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₀ m₀ d₁ e₁ c l).2.1)
        dirs2 dirs2_length_le (smoothToSphereH (r + 2) f) := by
    intro d₁ e₁
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single m₀]
      · simp
      · intro m₁ _ hm₁; simp [hm₁, hm₁.symm, _root_.zero_apply]
      · intro hm; exact False.elim (hm (Finset.mem_univ m₀))
    · intro a₁ _ ha₁; simp [ha₁, ha₁.symm, _root_.zero_apply]
    · intro ha; exact False.elim (ha (Finset.mem_univ a₀))
  simp_rw [hinner]
  symm
  unfold extendChartDiffOpCLM
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, sphereIncl_smooth,
    killWordLH_smooth, mulSmoothCLM_smooth, map_sum]
  have hcomm2 : ∀ {α β : Type} [AddCommMonoid β] (s : Finset α)
      (F : Fin 3 → Fin 3 → α → β),
      (∑ d₁ : Fin 3, ∑ e₁ : Fin 3, ∑ i ∈ s, F d₁ e₁ i) =
        ∑ i ∈ s, ∑ d₁ : Fin 3, ∑ e₁ : Fin 3, F d₁ e₁ i := by
    intro α β _ s F
    trans (∑ d₁ : Fin 3, ∑ i ∈ s, ∑ e₁ : Fin 3, F d₁ e₁ i)
    · exact Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hcomm2]; refine Finset.sum_congr rfl fun c₀ _ => ?_
  rw [hcomm2]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [hcomm2]; refine Finset.sum_congr rfl fun k _ => ?_
  change (∑ d₁ : Fin 3, ∑ e₁ : Fin 3, smoothToSphereH r _) = smoothToSphereH r _
  have hsum9 : ∀ (F : Fin 3 → Fin 3 → SmoothSphereFn),
      (∑ d₁ : Fin 3, ∑ e₁ : Fin 3, smoothToSphereH r (F d₁ e₁)) =
        smoothToSphereH r (∑ d₁ : Fin 3, ∑ e₁ : Fin 3, F d₁ e₁) := by
    intro F; simp only [Fin.sum_univ_three, smoothToSphereH_add]
  rw [hsum9]; congr 1
  ext b₁ p
  simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  by_cases hb1 : b₁ = c₀
  · subst hb1
    simp only [mulPsiLift_chart_same]
    have heq_q := hsum_tan_planar b₁
      (fun q => kerrKFullPointwise b hb b₁
        (fun r_pt => slotPlanar22 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt)
        (fun r_pt => slotPlanar23 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt)
        (fun r_pt => slotPlanar33 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt) 0 q)
      (fun q => kerrKFullPointwise b hb b₁
        (fun r_pt => slotPlanar22 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt)
        (fun r_pt => slotPlanar23 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt)
        (fun r_pt => slotPlanar33 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt) 1 q)
      (fun q => kerrKFullPointwise b hb b₁
        (fun r_pt => slotPlanar22 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt)
        (fun r_pt => slotPlanar23 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt)
        (fun r_pt => slotPlanar33 b₁ a₀ m₀ r_pt * taylorMon2 l p r_pt) 2 q) d e p
    unfold kerrKFullSlotCoeff
    rw [← heq_q]
    simp only [Fin.sum_univ_three]; ring
  · have hb1_opp : b₁ = !c₀ := by cases b₁ <;> cases c₀ <;> simp_all
    subst hb1_opp
    simp only [mulPsiLift_chart_opp]
    split_ifs with h13
    · have hp0 : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      have htr_f : ∀ (g : SmoothSphereFn),
          g.chart (!c₀) p = g.chart c₀ (stereoTransition2 p) := by
        intro g; cases c₀
        · exact (g.transition p hp0).symm
        · exact (g.transition_symm hp0).symm
      simp_rw [htr_f]
      let q₀ := stereoTransition2 p
      have heq_q := hsum_tan_planar c₀
        (fun q => kerrKFullPointwise b hb c₀
          (fun r_pt => slotPlanar22 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt)
          (fun r_pt => slotPlanar23 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt)
          (fun r_pt => slotPlanar33 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt) 0 q)
        (fun q => kerrKFullPointwise b hb c₀
          (fun r_pt => slotPlanar22 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt)
          (fun r_pt => slotPlanar23 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt)
          (fun r_pt => slotPlanar33 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt) 1 q)
        (fun q => kerrKFullPointwise b hb c₀
          (fun r_pt => slotPlanar22 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt)
          (fun r_pt => slotPlanar23 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt)
          (fun r_pt => slotPlanar33 c₀ a₀ m₀ r_pt * taylorMon2 l q₀ r_pt) 2 q) d e q₀
      unfold kerrKFullSlotCoeff
      dsimp only [q₀] at heq_q
      rw [← heq_q]
      simp only [Fin.sum_univ_three]; ring
    · simp

end TruthMines.SubextremalKerrHorizonGluing
