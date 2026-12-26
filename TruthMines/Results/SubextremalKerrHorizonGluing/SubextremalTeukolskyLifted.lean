module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OperatorCovariance

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 4. Smooth Chart Evaluation Theorems & Sobolev Inclusion Commutation -/
private lemma kerrSlot2_comp_incl {s r : ℕ} (hrs : r ≤ s)
    (C : Fin 3 → Fin 3 → Bool → Fin 6 → Pt2 → ℝ)
    (hC : ∀ a₁ d₁ c l, ContDiffOn ℝ smoothOrder (C a₁ d₁ c l) (stereoDisk2 4))
    (T : Sym2KillingH (s + 2)) :
    (∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      extendChartDiffOpCLM 2 6 r (C a₁ d₁) (hC a₁ d₁) dirs2 dirs2_length_le
        (sphereIncl (s + 2) (r + 2) (by omega) (T a₁ d₁))) =
    sphereIncl s r hrs (∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      extendChartDiffOpCLM 2 6 s (C a₁ d₁) (hC a₁ d₁) dirs2 dirs2_length_le (T a₁ d₁)) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ => ?_
  exact congrFun (congrArg DFunLike.coe
    (extendChartDiffOpCLM_comp_sphereIncl 2 6 s r hrs (C a₁ d₁) (hC a₁ d₁) dirs2 dirs2_length_le))
    (T a₁ d₁)

private lemma kerrLiftedCLMs_comp_incl_part1 (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (kerrF2Sym2CLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF2Sym2CLM b hb s) ∧
    (kerrF2OmegaCLM b hb r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF2OmegaCLM b hb s) ∧
    (kerrKFullCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrKFullCLM b hb s) ∧
    (kerrW1RawCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (kerrW1RawCLM b hb s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext T a₂ d₂
    exact kerrSlot2_comp_incl hrs (fun a₁ d₁ => kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂)
      (fun a₁ d₁ c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1) T
  · ext u a₂ d₂
    exact congrFun (congrArg DFunLike.coe
      (extendChartDiffOpCLM_comp_sphereIncl 2 6 s r hrs (kerrF2OmegaCoeff b hb a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).1) dirs2 dirs2_length_le)) u
  · ext T a₂ d₂
    exact kerrSlot2_comp_incl hrs (fun a₁ d₁ => kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂)
      (fun a₁ d₁ c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1) T
  · ext T
    exact kerrSlot2_comp_incl hrs (fun a₁ d₁ => kerrW1RawSlotCoeff b hb a₁ d₁)
      (fun a₁ d₁ c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ 0 0 c l).2.2.1) T

private lemma kerrLiftedCLMs_comp_incl_part2 (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (kerrBSubKOnlyCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrBSubKOnlyCLM b hb s) ∧
    (kerrBSubW1CLM b hb r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrBSubW1CLM b hb s) ∧
    (kerrRSub3CLM b hb r).comp (sym2KillingIncl (s + 4) (r + 4) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrRSub3CLM b hb s) := by
  refine ⟨?_, ?_, ?_⟩
  · ext T a₂ d₂
    exact kerrSlot2_comp_incl hrs (fun a₁ d₁ => kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂)
      (fun a₁ d₁ c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.2.2) T
  · ext u a₂ d₂
    exact congrFun (congrArg DFunLike.coe
      (extendChartDiffOpCLM_comp_sphereIncl 2 6 s r hrs (kerrBSubW1Coeff b hb a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).2) dirs2 dirs2_length_le)) u
  · ext T a₂ d₂
    unfold kerrRSub3CLM
    simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, _root_.sum_apply,
      projKillingMatCLM_apply, sym2KillingIncl_apply, map_sum]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun d₁ _ =>
      congrFun (congrArg DFunLike.coe
        (extendChartDiffOpCLM_comp_sphereIncl 4 10 s r hrs (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂)
          (fun c l => (contDiffOn_kerrSlotCoeffs b hb).2.2 a₁ d₁ a₂ d₂ c l) dirs3 _)) (T a₁ d₁)

lemma kerrLiftedCLMs_comp_incl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (kerrF2Sym2CLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF2Sym2CLM b hb s) ∧
    (kerrF2OmegaCLM b hb r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF2OmegaCLM b hb s) ∧
    (kerrKFullCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrKFullCLM b hb s) ∧
    (kerrW1RawCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (kerrW1RawCLM b hb s) ∧
    (kerrBSubKOnlyCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrBSubKOnlyCLM b hb s) ∧
    (kerrBSubW1CLM b hb r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrBSubW1CLM b hb s) ∧
    (kerrRSub3CLM b hb r).comp (sym2KillingIncl (s + 4) (r + 4) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrRSub3CLM b hb s) ∧
    (kerrF5CLM b hb r).comp (sym2KillingIncl (s + 4) (r + 4) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF5CLM b hb s) := by
  obtain ⟨h1, h2, h3, h4⟩ := kerrLiftedCLMs_comp_incl_part1 b hb s r hrs
  obtain ⟨h5, h6, h7⟩ := kerrLiftedCLMs_comp_incl_part2 b hb s r hrs
  obtain ⟨_, _, h3', h4'⟩ := kerrLiftedCLMs_comp_incl_part1 b hb (s + 2) (r + 2) (by omega)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  unfold kerrF5CLM
  have cK := congrArg (fun L => (kerrBSubKOnlyCLM b hb r).comp L) h3'
  have cW := congrArg (fun L => (kerrBSubW1CLM b hb r).comp L) h4'
  ext T a₂ d₂
  simp only [Pi.add_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, sym2KillingIncl_apply, map_add]
  have e1 := congrFun (congrFun (congrArg DFunLike.coe cK) T) a₂ |> fun h => congrFun h d₂
  have e1' := congrFun (congrFun (congrArg DFunLike.coe h5) (kerrKFullCLM b hb (s + 2) T)) a₂
    |> fun h => congrFun h d₂
  have e2 := congrFun (congrFun (congrArg DFunLike.coe cW) T) a₂ |> fun h => congrFun h d₂
  have e2' := congrFun (congrFun (congrArg DFunLike.coe h6) (kerrW1RawCLM b hb (s + 2) T)) a₂
    |> fun h => congrFun h d₂
  have e3 := congrFun (congrFun (congrArg DFunLike.coe h7) T) a₂ |> fun h => congrFun h d₂
  dsimp at e1 e1' e2 e2' e3
  rw [e1, e1', e2, e2', e3]

private lemma killingChartOfPlanar_add (c : Bool) (A0 A1 A2 B0 B1 B2 : Pt2 → ℝ)
    (a₂ d₂ : Fin 3) (p : Pt2) :
    killingChartOfPlanar c (fun q => A0 q + B0 q) (fun q => A1 q + B1 q)
        (fun q => A2 q + B2 q) a₂ d₂ p =
      killingChartOfPlanar c A0 A1 A2 a₂ d₂ p + killingChartOfPlanar c B0 B1 B2 a₂ d₂ p := by
  unfold killingChartOfPlanar; ring

private lemma killingChartOfPlanar_const_mul (c : Bool) (r : ℝ) (A0 A1 A2 : Pt2 → ℝ)
    (a₂ d₂ : Fin 3) (p : Pt2) :
    killingChartOfPlanar c (fun q => r * A0 q) (fun q => r * A1 q)
        (fun q => r * A2 q) a₂ d₂ p =
      r * killingChartOfPlanar c A0 A1 A2 a₂ d₂ p := by
  unfold killingChartOfPlanar; ring

private lemma killingChartOfPlanar_zero (c : Bool) (a₂ d₂ : Fin 3) (p : Pt2) :
    killingChartOfPlanar c (fun _ => 0) (fun _ => 0) (fun _ => 0) a₂ d₂ p = 0 := by
  unfold killingChartOfPlanar; ring
private lemma kerrPlanarOps_stereoTransition2 (b : ℝ) (hb : |b| < 1)
    (S : Sym2KillingL) {p : Pt2} (h14 : (1 / 4 : ℝ) < normSq2 p) (hp4 : normSq2 p < 4) :
    let S22 := fun c => planar22OfKilling c (fun a d => (S a d).chart c)
    let S23 := fun c => planar23OfKilling c (fun a d => (S a d).chart c)
    let S33 := fun c => planar33OfKilling c (fun a d => (S a d).chart c)
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrF2Sym2Pointwise b hb false (S22 false) (S23 false) (S33 false) 0)
        (kerrF2Sym2Pointwise b hb false (S22 false) (S23 false) (S33 false) 1)
        (kerrF2Sym2Pointwise b hb false (S22 false) (S23 false) (S33 false) 2) a₂ d₂
        (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrF2Sym2Pointwise b hb true (S22 true) (S23 true) (S33 true) 0)
        (kerrF2Sym2Pointwise b hb true (S22 true) (S23 true) (S33 true) 1)
        (kerrF2Sym2Pointwise b hb true (S22 true) (S23 true) (S33 true) 2) a₂ d₂ p) ∧
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrKFullPointwise b hb false (S22 false) (S23 false) (S33 false) 0)
        (kerrKFullPointwise b hb false (S22 false) (S23 false) (S33 false) 1)
        (kerrKFullPointwise b hb false (S22 false) (S23 false) (S33 false) 2) a₂ d₂
        (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrKFullPointwise b hb true (S22 true) (S23 true) (S33 true) 0)
        (kerrKFullPointwise b hb true (S22 true) (S23 true) (S33 true) 1)
        (kerrKFullPointwise b hb true (S22 true) (S23 true) (S33 true) 2) a₂ d₂ p) ∧
    (kerrW1RawPointwise b hb false (S22 false) (S23 false) (S33 false) (stereoTransition2 p) =
      kerrW1RawPointwise b hb true (S22 true) (S23 true) (S33 true) p) ∧
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrBSubKOnlyPointwise b hb false (S22 false) (S23 false) (S33 false) 0)
        (kerrBSubKOnlyPointwise b hb false (S22 false) (S23 false) (S33 false) 1)
        (kerrBSubKOnlyPointwise b hb false (S22 false) (S23 false) (S33 false) 2) a₂ d₂
        (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrBSubKOnlyPointwise b hb true (S22 true) (S23 true) (S33 true) 0)
        (kerrBSubKOnlyPointwise b hb true (S22 true) (S23 true) (S33 true) 1)
        (kerrBSubKOnlyPointwise b hb true (S22 true) (S23 true) (S33 true) 2) a₂ d₂ p) ∧
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrRSub3Pointwise b hb false (S22 false) (S23 false) (S33 false) 0)
        (kerrRSub3Pointwise b hb false (S22 false) (S23 false) (S33 false) 1)
        (kerrRSub3Pointwise b hb false (S22 false) (S23 false) (S33 false) 2) a₂ d₂
        (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrRSub3Pointwise b hb true (S22 true) (S23 true) (S33 true) 0)
        (kerrRSub3Pointwise b hb true (S22 true) (S23 true) (S33 true) 1)
        (kerrRSub3Pointwise b hb true (S22 true) (S23 true) (S33 true) 2) a₂ d₂ p) := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have hp_ne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
  have hS_cd : ∀ c : Bool,
      ContDiff ℝ smoothOrder (planar22OfKilling c (fun a d => (S a d).chart c)) ∧
      ContDiff ℝ smoothOrder (planar23OfKilling c (fun a d => (S a d).chart c)) ∧
      ContDiff ℝ smoothOrder (planar33OfKilling c (fun a d => (S a d).chart c)) := fun c => by
    have heq := sym2KillingL_eq_sum_single S c
    have e1 : planar22OfKilling c (fun a d => (S a d).chart c) =
        fun q => ∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar22 c a₁ d₁ q * (S a₁ d₁).chart c q :=
      funext fun q => (heq q).1
    have e2 : planar23OfKilling c (fun a d => (S a d).chart c) =
        fun q => ∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar23 c a₁ d₁ q * (S a₁ d₁).chart c q :=
      funext fun q => (heq q).2.1
    have e3 : planar33OfKilling c (fun a d => (S a d).chart c) =
        fun q => ∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar33 c a₁ d₁ q * (S a₁ d₁).chart c q :=
      funext fun q => (heq q).2.2
    rw [e1, e2, e3]
    exact ⟨ContDiff.sum fun a₁ _ => ContDiff.sum fun d₁ _ =>
        (contDiff_slotPlanar c a₁ d₁).1.mul ((S a₁ d₁).smooth c),
      ContDiff.sum fun a₁ _ => ContDiff.sum fun d₁ _ =>
        (contDiff_slotPlanar c a₁ d₁).2.1.mul ((S a₁ d₁).smooth c),
      ContDiff.sum fun a₁ _ => ContDiff.sum fun d₁ _ =>
        (contDiff_slotPlanar c a₁ d₁).2.2.mul ((S a₁ d₁).smooth c)⟩
  have hsl_Wa : slicePt4 p ∈ Wa :=
    ⟨(slicePt4_mem_cylH4_of_disk4 hp4).2, by simpa [slicePt4, normSq2] using h14⟩
  have hsl_st : stereoTransition4 (slicePt4 p) = slicePt4 (stereoTransition2 p) := by
    ext m; fin_cases m <;> simp [stereoTransition4, stereoTransition2, slicePt4, normSq2]
  have hjac_sl : ∀ {q : Pt2}, normSq2 q ≠ 0 →
      stereoJac22 (slicePt4 q) = stereoJac2D11 q ∧
      stereoJac23 (slicePt4 q) = stereoJac2D12 q ∧
      stereoJac33 (slicePt4 q) = -stereoJac2D11 q := fun _ => by
    refine ⟨by simp [stereoJac22, stereoJac2D11, slicePt4, normSq2], by simp [stereoJac23, stereoJac2D12, slicePt4, normSq2], by simp [stereoJac33, stereoJac2D11, slicePt4, normSq2]; ring⟩
  have hpul_S : ∀ z ∈ Wa,
      let q : Pt2 := (z 2, z 3)
      let sq : Pt2 := ((stereoTransition4 z) 2, (stereoTransition4 z) 3)
      sq = stereoTransition2 q ∧
      stereoJac22 z = stereoJac2D11 q ∧
      stereoJac23 z = stereoJac2D12 q ∧
      stereoJac33 z = -stereoJac2D11 q ∧
      kerrExpWeight b (-1) (stereoTransition4 z) = kerrExpWeight b (-1) z ∧
      kerrExpWeight b (-2) (stereoTransition4 z) = kerrExpWeight b (-2) z := fun z _ =>
    ⟨by ext <;> simp [stereoTransition4, stereoTransition2, normSq2],
     by simp [stereoJac22, stereoJac2D11, normSq2],
     by simp [stereoJac23, stereoJac2D12, normSq2],
     by simp [stereoJac33, stereoJac2D11, normSq2]; ring,
     by simp [kerrExpWeight, stereoTransition4],
     by simp [kerrExpWeight, stereoTransition4]⟩
  have hJqN : JetSmoothOn4 (qShearSym2InitJet b
      (planar22OfKilling true (fun a d => (S a d).chart true))
      (planar23OfKilling true (fun a d => (S a d).chart true))
      (planar33OfKilling true (fun a d => (S a d).chart true))) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm (hS_cd true).1) (lift_sm (hS_cd true).2.1)
      (lift_sm (hS_cd true).2.2)
  have hJqS : JetSmoothOn4 (qShearSym2InitJet b
      (planar22OfKilling false (fun a d => (S a d).chart false))
      (planar23OfKilling false (fun a d => (S a d).chart false))
      (planar33OfKilling false (fun a d => (S a d).chart false))) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm (hS_cd false).1) (lift_sm (hS_cd false).2.1)
      (lift_sm (hS_cd false).2.2)
  have heq_Jq : JetDataEqOn4 Wa
      (qShearSym2InitJet b
        (planar22OfKilling true (fun a d => (S a d).chart true))
        (planar23OfKilling true (fun a d => (S a d).chart true))
        (planar33OfKilling true (fun a d => (S a d).chart true)))
      (stereoPullbackJetData4 (qShearSym2InitJet b
        (planar22OfKilling false (fun a d => (S a d).chart false))
        (planar23OfKilling false (fun a d => (S a d).chart false))
        (planar33OfKilling false (fun a d => (S a d).chart false)))) := fun z hz => by
    have hq_ne : normSq2 ((z 2, z 3) : Pt2) ≠ 0 :=
      ne_of_gt (by simpa [normSq2] using (by linarith [hz.2] : (0 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2))
    obtain ⟨hsq, j22, j23, j33, ew1, _⟩ := hpul_S z hz
    obtain ⟨tr22, tr23, tr33⟩ := planarOfKilling_stereoTransition2 S hq_ne
    dsimp only [qShearSym2InitJet, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
      stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
    rw [hsq, j22, j23, j33, ew1, ← tr22, ← tr23, ← tr33]
    exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      rfl, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
  have h1_Jq := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJqN hJqS heq_Jq).1
  have h2_Jq := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
    (jetSmoothOn4_linStage1Step _ b hb true hJqN)
    (jetSmoothOn4_linStage1Step _ b hb false hJqS) h1_Jq).2.1 (slicePt4 p) hsl_Wa
  have hJpN : JetSmoothOn4 (pSubInitJet b
      (planar22OfKilling true (fun a d => (S a d).chart true))
      (planar23OfKilling true (fun a d => (S a d).chart true))
      (planar33OfKilling true (fun a d => (S a d).chart true))) :=
    jetFamilySmoothOn4_pSub b (lift_sm (hS_cd true).1) (lift_sm (hS_cd true).2.1)
      (lift_sm (hS_cd true).2.2)
  have hJpS : JetSmoothOn4 (pSubInitJet b
      (planar22OfKilling false (fun a d => (S a d).chart false))
      (planar23OfKilling false (fun a d => (S a d).chart false))
      (planar33OfKilling false (fun a d => (S a d).chart false))) :=
    jetFamilySmoothOn4_pSub b (lift_sm (hS_cd false).1) (lift_sm (hS_cd false).2.1)
      (lift_sm (hS_cd false).2.2)
  have heq_Jp : JetDataEqOn4 Wa
      (pSubInitJet b
        (planar22OfKilling true (fun a d => (S a d).chart true))
        (planar23OfKilling true (fun a d => (S a d).chart true))
        (planar33OfKilling true (fun a d => (S a d).chart true)))
      (stereoPullbackJetData4 (pSubInitJet b
        (planar22OfKilling false (fun a d => (S a d).chart false))
        (planar23OfKilling false (fun a d => (S a d).chart false))
        (planar33OfKilling false (fun a d => (S a d).chart false)))) := fun z hz => by
    have hq_ne : normSq2 ((z 2, z 3) : Pt2) ≠ 0 :=
      ne_of_gt (by simpa [normSq2] using (by linarith [hz.2] : (0 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2))
    obtain ⟨hsq, j22, j23, j33, _, ew2⟩ := hpul_S z hz
    obtain ⟨tr22, tr23, tr33⟩ := planarOfKilling_stereoTransition2 S hq_ne
    dsimp only [pSubInitJet, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
      stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
    rw [hsq, j22, j23, j33, ew2, ← tr22, ← tr23, ← tr33]
    exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      rfl, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
  have hp1N := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb true hJpN
  have hp1S := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb false hJpS
  have heq_p1 := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hJpN hJpS heq_Jp).1
  have hp2N := jetSmoothOn4_linStage2Step b hb true hp1N
  have hp2S := jetSmoothOn4_linStage2Step b hb false hp1S
  have heq_p2 := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hp1N hp1S heq_p1).2.2.1
  have hp3N := jetSmoothOn4_linStage3Step b hb true hp2N
  have hp3S := jetSmoothOn4_linStage3Step b hb false hp2S
  have heq_p3 := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hp2N hp2S heq_p2).2.2.2.1
  have hp4N := jetSmoothOn4_linStage4Step b hb true hp3N
  have hp4S := jetSmoothOn4_linStage4Step b hb false hp3S
  have heq_p4 := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hp3N hp3S heq_p3).2.2.2.2.1
  have h5_Jp := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hp4N hp4S heq_p4).2.2.2.2.2
    (slicePt4 p) hsl_Wa
  have hBK_pull : ∀ {K0N K1N K2N K0S K1S K2S : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder K0N (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K1N (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K2N (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K0S (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K1S (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K2S (stereoDisk2 4) →
      (∀ z ∈ Wa,
        let q : Pt2 := (z 2, z 3)
        let sq := stereoTransition2 q
        K0N q = (stereoJac2D11 q) ^ 2 * K0S sq + 2 * stereoJac2D11 q * stereoJac2D12 q * K1S sq +
          (stereoJac2D12 q) ^ 2 * K2S sq ∧
        K1N q = stereoJac2D11 q * stereoJac2D12 q * K0S sq +
          ((stereoJac2D12 q) ^ 2 - (stereoJac2D11 q) ^ 2) * K1S sq -
          stereoJac2D11 q * stereoJac2D12 q * K2S sq ∧
        K2N q = (stereoJac2D12 q) ^ 2 * K0S sq - 2 * stereoJac2D11 q * stereoJac2D12 q * K1S sq +
          (stereoJac2D11 q) ^ 2 * K2S sq) →
      kerrBSubKOnlyPointwise b hb true K0N K1N K2N 0 p =
        (stereoJac2D11 p) ^ 2 * kerrBSubKOnlyPointwise b hb false K0S K1S K2S 0 (stereoTransition2 p) +
        2 * stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 1 (stereoTransition2 p) +
        (stereoJac2D12 p) ^ 2 * kerrBSubKOnlyPointwise b hb false K0S K1S K2S 2 (stereoTransition2 p) ∧
      kerrBSubKOnlyPointwise b hb true K0N K1N K2N 1 p =
        stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 0 (stereoTransition2 p) +
        ((stereoJac2D12 p) ^ 2 - (stereoJac2D11 p) ^ 2) *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 1 (stereoTransition2 p) -
        stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 2 (stereoTransition2 p) ∧
      kerrBSubKOnlyPointwise b hb true K0N K1N K2N 2 p =
        (stereoJac2D12 p) ^ 2 * kerrBSubKOnlyPointwise b hb false K0S K1S K2S 0 (stereoTransition2 p) -
        2 * stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 1 (stereoTransition2 p) +
        (stereoJac2D11 p) ^ 2 * kerrBSubKOnlyPointwise b hb false K0S K1S K2S 2 (stereoTransition2 p) := by
    intro K0N K1N K2N K0S K1S K2S c0N c1N c2N c0S c1S c2S hKtr
    have lo : ∀ {F : Pt2 → ℝ}, ContDiffOn ℝ smoothOrder F (stereoDisk2 4) →
        ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F q.2) (Set.univ ×ˢ stereoDisk2 4) :=
      fun hF => hF.comp contDiff_snd.contDiffOn fun _ hq => hq.2
    have hJKN := jetFamilySmoothOn4_pSubKOnly_on b (F22 := fun _ q => K0N q) (F23 := fun _ q => K1N q) (F33 := fun _ q => K2N q) (lo c0N) (lo c1N) (lo c2N)
    have hJKS := jetFamilySmoothOn4_pSubKOnly_on b (F22 := fun _ q => K0S q) (F23 := fun _ q => K1S q) (F33 := fun _ q => K2S q) (lo c0S) (lo c1S) (lo c2S)
    have heq_JK : JetDataEqOn4 Wa (pSubKOnlyJet3 b K0N K1N K2N)
        (stereoPullbackJetData4 (pSubKOnlyJet3 b K0S K1S K2S)) := fun z hz => by
      obtain ⟨hsq, j22, j23, j33, ew1, _⟩ := hpul_S z hz
      obtain ⟨t0, t1, t2⟩ := hKtr z hz
      dsimp only [pSubKOnlyJet3, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
        stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
      rw [hsq, j22, j23, j33, ew1, t0, t1, t2]
      exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
        rfl, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
    have h4 := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJKN hJKS heq_JK).2.2.2.2.1
    have h5 := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
      (jetSmoothOn4_linStage4Step b hb true hJKN)
      (jetSmoothOn4_linStage4Step b hb false hJKS) h4).2.2.2.2.2 (slicePt4 p) hsl_Wa
    obtain ⟨jp22, jp23, jp33⟩ := hjac_sl hp_ne
    unfold kerrBSubKOnlyPointwise
    rw [h5.1, h5.2.1, h5.2.2]; unfold stereoPullSym22 stereoPullSym23 stereoPullSym33
    rw [hsl_st, jp22, jp23, jp33]; exact ⟨by ring, by ring, by ring⟩
  have hBW_pull : ∀ {WN WS : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder WN (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder WS (stereoDisk2 4) →
      (∀ z ∈ Wa, WN (z 2, z 3) = WS (stereoTransition2 (z 2, z 3))) →
      kerrBSubW1Pointwise b hb true WN 0 p =
        (stereoJac2D11 p) ^ 2 * kerrBSubW1Pointwise b hb false WS 0 (stereoTransition2 p) +
        2 * stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubW1Pointwise b hb false WS 1 (stereoTransition2 p) +
        (stereoJac2D12 p) ^ 2 * kerrBSubW1Pointwise b hb false WS 2 (stereoTransition2 p) ∧
      kerrBSubW1Pointwise b hb true WN 1 p =
        stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubW1Pointwise b hb false WS 0 (stereoTransition2 p) +
        ((stereoJac2D12 p) ^ 2 - (stereoJac2D11 p) ^ 2) *
          kerrBSubW1Pointwise b hb false WS 1 (stereoTransition2 p) -
        stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubW1Pointwise b hb false WS 2 (stereoTransition2 p) ∧
      kerrBSubW1Pointwise b hb true WN 2 p =
        (stereoJac2D12 p) ^ 2 * kerrBSubW1Pointwise b hb false WS 0 (stereoTransition2 p) -
        2 * stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubW1Pointwise b hb false WS 1 (stereoTransition2 p) +
        (stereoJac2D11 p) ^ 2 * kerrBSubW1Pointwise b hb false WS 2 (stereoTransition2 p) := by
    intro WN WS cWN cWS hWtr
    have lo : ∀ {F : Pt2 → ℝ}, ContDiffOn ℝ smoothOrder F (stereoDisk2 4) →
        ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F q.2) (Set.univ ×ˢ stereoDisk2 4) :=
      fun hF => hF.comp contDiff_snd.contDiffOn fun _ hq => hq.2
    have hJWN := jetFamilySmoothOn4_pSubW1Only_on b (FW := fun _ q => WN q) (lo cWN)
    have hJWS := jetFamilySmoothOn4_pSubW1Only_on b (FW := fun _ q => WS q) (lo cWS)
    have heq_JW : JetDataEqOn4 Wa (pSubW1OnlyJet3 b WN)
        (stereoPullbackJetData4 (pSubW1OnlyJet3 b WS)) := fun z hz => by
      obtain ⟨hsq, _, _, _, ew1, _⟩ := hpul_S z hz
      dsimp only [pSubW1OnlyJet3, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
        stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
      rw [hsq, ew1, hWtr z hz]
      exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
    have h4 := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJWN hJWS heq_JW).2.2.2.2.1
    have h5 := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
      (jetSmoothOn4_linStage4Step b hb true hJWN)
      (jetSmoothOn4_linStage4Step b hb false hJWS) h4).2.2.2.2.2 (slicePt4 p) hsl_Wa
    obtain ⟨jp22, jp23, jp33⟩ := hjac_sl hp_ne
    unfold kerrBSubW1Pointwise
    rw [h5.1, h5.2.1, h5.2.2]; unfold stereoPullSym22 stereoPullSym23 stereoPullSym33
    rw [hsl_st, jp22, jp23, jp33]; exact ⟨by ring, by ring, by ring⟩
  obtain ⟨jp22, jp23, jp33⟩ := hjac_sl hp_ne
  have hK_tr_all : ∀ q : Pt2, (1 / 4 : ℝ) < normSq2 q → normSq2 q < 4 →
      let sq := stereoTransition2 q
      kerrKFullPointwise b hb true (planar22OfKilling true (fun a d => (S a d).chart true))
          (planar23OfKilling true (fun a d => (S a d).chart true))
          (planar33OfKilling true (fun a d => (S a d).chart true)) 0 q =
        (stereoJac2D11 q) ^ 2 *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 0 sq +
        2 * stereoJac2D11 q * stereoJac2D12 q *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 1 sq +
        (stereoJac2D12 q) ^ 2 *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 2 sq ∧
      kerrKFullPointwise b hb true (planar22OfKilling true (fun a d => (S a d).chart true))
          (planar23OfKilling true (fun a d => (S a d).chart true))
          (planar33OfKilling true (fun a d => (S a d).chart true)) 1 q =
        stereoJac2D11 q * stereoJac2D12 q *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 0 sq +
        ((stereoJac2D12 q) ^ 2 - (stereoJac2D11 q) ^ 2) *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 1 sq -
        stereoJac2D11 q * stereoJac2D12 q *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 2 sq ∧
      kerrKFullPointwise b hb true (planar22OfKilling true (fun a d => (S a d).chart true))
          (planar23OfKilling true (fun a d => (S a d).chart true))
          (planar33OfKilling true (fun a d => (S a d).chart true)) 2 q =
        (stereoJac2D12 q) ^ 2 *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 0 sq -
        2 * stereoJac2D11 q * stereoJac2D12 q *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 1 sq +
        (stereoJac2D11 q) ^ 2 *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 2 sq ∧
      kerrW1RawPointwise b hb true (planar22OfKilling true (fun a d => (S a d).chart true))
          (planar23OfKilling true (fun a d => (S a d).chart true))
          (planar33OfKilling true (fun a d => (S a d).chart true)) q =
        kerrW1RawPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
          (planar23OfKilling false (fun a d => (S a d).chart false))
          (planar33OfKilling false (fun a d => (S a d).chart false)) sq := by
    intro q hq1 hq4
    have hq_ne : normSq2 q ≠ 0 := ne_of_gt (by linarith)
    have hq_Wa : slicePt4 q ∈ Wa :=
      ⟨(slicePt4_mem_cylH4_of_disk4 hq4).2, by simpa [slicePt4, normSq2] using hq1⟩
    have hq_st : stereoTransition4 (slicePt4 q) = slicePt4 (stereoTransition2 q) := by
      ext m; fin_cases m <;> simp [stereoTransition4, stereoTransition2, slicePt4, normSq2]
    obtain ⟨jq22, jq23, jq33⟩ := hjac_sl hq_ne
    obtain ⟨_, _, _, _, _, _, ek0, ek1, ek2, _⟩ := heq_p2 (slicePt4 q) hq_Wa
    obtain ⟨_, _, _, _, _, _, _, _, _, ew1, _⟩ := heq_p3 (slicePt4 q) hq_Wa
    dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33] at ek0 ek1 ek2 ew1
    simp only [hq_st, jq22, jq23, jq33] at ek0 ek1 ek2 ew1
    exact ⟨by simpa only [kerrKFullPointwise] using ek0.trans (by ring),
           by simpa only [kerrKFullPointwise] using ek1.trans (by ring),
           by simpa only [kerrKFullPointwise] using ek2.trans (by ring),
           by simpa only [kerrW1RawPointwise] using ew1⟩
  obtain ⟨_, hKN_cd, hWN_cd, _, _⟩ :=
    (contDiffOn_uncurry_kerrPlanarOps b hb true).1
      (lift_sm (hS_cd true).1) (lift_sm (hS_cd true).2.1) (lift_sm (hS_cd true).2.2)
  obtain ⟨_, hKS_cd, hWS_cd, _, _⟩ :=
    (contDiffOn_uncurry_kerrPlanarOps b hb false).1
      (lift_sm (hS_cd false).1) (lift_sm (hS_cd false).2.1) (lift_sm (hS_cd false).2.2)
  have hBK_S := hBK_pull
    (hS_cd true).1.contDiffOn (hS_cd true).2.1.contDiffOn (hS_cd true).2.2.contDiffOn
    (hS_cd false).1.contDiffOn (hS_cd false).2.1.contDiffOn (hS_cd false).2.2.contDiffOn
    fun z hz => by
      have hq_ne : normSq2 ((z 2, z 3) : Pt2) ≠ 0 :=
        ne_of_gt (by simpa [normSq2] using (by linarith [hz.2] : (0 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2))
      obtain ⟨t0, t1, t2⟩ := planarOfKilling_stereoTransition2 S hq_ne
      exact ⟨t0.symm, t1.symm, t2.symm⟩
  have hBK_K := hBK_pull (hKN_cd 0).2 (hKN_cd 1).2 (hKN_cd 2).2
    (hKS_cd 0).2 (hKS_cd 1).2 (hKS_cd 2).2
    fun z hz => by
      have hq := hK_tr_all (z 2, z 3) (by simpa [normSq2] using hz.2)
        (by simpa [stereoDisk2, normSq2] using hz.1.2)
      exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hBW_W := hBW_pull hWN_cd.2 hWS_cd.2 fun z hz =>
    (hK_tr_all (z 2, z 3) (by simpa [normSq2] using hz.2)
      (by simpa [stereoDisk2, normSq2] using hz.1.2)).2.2.2
  refine ⟨fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrF2Sym2Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 0)
      (fun c => kerrF2Sym2Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 1)
      (fun c => kerrF2Sym2Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 2) a₂ d₂ hp_ne ?_ ?_ ?_,
    fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrKFullPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 0)
      (fun c => kerrKFullPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 1)
      (fun c => kerrKFullPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 2) a₂ d₂ hp_ne
      (hK_tr_all p h14 hp4).1 (hK_tr_all p h14 hp4).2.1 (hK_tr_all p h14 hp4).2.2.1,
    (hK_tr_all p h14 hp4).2.2.2.symm,
    fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrBSubKOnlyPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 0)
      (fun c => kerrBSubKOnlyPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 1)
      (fun c => kerrBSubKOnlyPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 2) a₂ d₂ hp_ne
      hBK_S.1 hBK_S.2.1 hBK_S.2.2,
    fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrRSub3Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 0)
      (fun c => kerrRSub3Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 1)
      (fun c => kerrRSub3Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 2) a₂ d₂ hp_ne ?_ ?_ ?_⟩
  · unfold kerrF2Sym2Pointwise; rw [h2_Jq.1]; unfold stereoPullSym22; rw [hsl_st, jp22, jp23]
  · unfold kerrF2Sym2Pointwise; rw [h2_Jq.2.1]; unfold stereoPullSym23; rw [hsl_st, jp22, jp23, jp33]; try ring
  · unfold kerrF2Sym2Pointwise; rw [h2_Jq.2.2]; unfold stereoPullSym33; rw [hsl_st, jp23, jp33]; try ring
  · unfold kerrRSub3Pointwise kerrF5Pointwise; rw [h5_Jp.1, hBK_K.1, hBW_W.1]
    unfold stereoPullSym22; rw [hsl_st, jp22, jp23]; try ring
  · unfold kerrRSub3Pointwise kerrF5Pointwise; rw [h5_Jp.2.1, hBK_K.2.1, hBW_W.2.1]
    unfold stereoPullSym23; rw [hsl_st, jp22, jp23, jp33]; try ring
  · unfold kerrRSub3Pointwise kerrF5Pointwise; rw [h5_Jp.2.2, hBK_K.2.2, hBW_W.2.2]
    unfold stereoPullSym33; rw [hsl_st, jp23, jp33]; try ring

private lemma kerrScalarOps_stereoTransition2 (b : ℝ) (hb : |b| < 1)
    (om : SmoothSphereFn) {p : Pt2} (h14 : (1 / 4 : ℝ) < normSq2 p) (hp4 : normSq2 p < 4) :
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrF2OmegaPointwise b hb false (om.chart false) 0)
        (kerrF2OmegaPointwise b hb false (om.chart false) 1)
        (kerrF2OmegaPointwise b hb false (om.chart false) 2) a₂ d₂ (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrF2OmegaPointwise b hb true (om.chart true) 0)
        (kerrF2OmegaPointwise b hb true (om.chart true) 1)
        (kerrF2OmegaPointwise b hb true (om.chart true) 2) a₂ d₂ p) ∧
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrBSubW1Pointwise b hb false (om.chart false) 0)
        (kerrBSubW1Pointwise b hb false (om.chart false) 1)
        (kerrBSubW1Pointwise b hb false (om.chart false) 2) a₂ d₂ (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrBSubW1Pointwise b hb true (om.chart true) 0)
        (kerrBSubW1Pointwise b hb true (om.chart true) 1)
        (kerrBSubW1Pointwise b hb true (om.chart true) 2) a₂ d₂ p) := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have hp_ne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
  have hsl_Wa : slicePt4 p ∈ Wa :=
    ⟨(slicePt4_mem_cylH4_of_disk4 hp4).2, by simpa [slicePt4, normSq2] using h14⟩
  have hsl_st : stereoTransition4 (slicePt4 p) = slicePt4 (stereoTransition2 p) := by
    ext m; fin_cases m <;> simp [stereoTransition4, stereoTransition2, slicePt4, normSq2]
  have jp22 : stereoJac22 (slicePt4 p) = stereoJac2D11 p := by
    simp [stereoJac22, stereoJac2D11, slicePt4, normSq2]
  have jp23 : stereoJac23 (slicePt4 p) = stereoJac2D12 p := by
    simp [stereoJac23, stereoJac2D12, slicePt4, normSq2]
  have jp33 : stereoJac33 (slicePt4 p) = -stereoJac2D11 p := by
    simp [stereoJac33, stereoJac2D11, slicePt4, normSq2]; ring
  have hom_tr : ∀ z ∈ Wa,
      om.chart false ((stereoTransition4 z) 2, (stereoTransition4 z) 3) = om.chart true (z 2, z 3) := by
    intro z hz
    have hsq : ((stereoTransition4 z) 2, (stereoTransition4 z) 3) = stereoTransition2 (z 2, z 3) := by
      ext <;> simp [stereoTransition4, stereoTransition2, normSq2]
    rw [hsq]
    exact om.transition (z 2, z 3)
      (ne_of_gt (by simpa [normSq2] using (by linarith [hz.2] : (0 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2)))
  have hJomN := jetFamilySmoothOn4_qShearOmega b (lift_sm (om.smooth true))
  have hJomS := jetFamilySmoothOn4_qShearOmega b (lift_sm (om.smooth false))
  have heq_Jom : JetDataEqOn4 Wa (qShearOmegaInitJet b (om.chart true))
      (stereoPullbackJetData4 (qShearOmegaInitJet b (om.chart false))) := fun z hz => by
    dsimp only [qShearOmegaInitJet, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
      stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
    rw [hom_tr z hz, show kerrExpWeight b (-1 / 2) (stereoTransition4 z) = kerrExpWeight b (-1 / 2) z
      by simp [kerrExpWeight, stereoTransition4]]
    exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      rfl, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
  have h1_om := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJomN hJomS heq_Jom).1
  have h2_om := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
    (jetSmoothOn4_linStage1Step _ b hb true hJomN)
    (jetSmoothOn4_linStage1Step _ b hb false hJomS) h1_om).2.1 (slicePt4 p) hsl_Wa
  have hJWN := jetFamilySmoothOn4_pSubW1Only b (lift_sm (om.smooth true))
  have hJWS := jetFamilySmoothOn4_pSubW1Only b (lift_sm (om.smooth false))
  have heq_JW : JetDataEqOn4 Wa (pSubW1OnlyJet3 b (om.chart true))
      (stereoPullbackJetData4 (pSubW1OnlyJet3 b (om.chart false))) := fun z hz => by
    dsimp only [pSubW1OnlyJet3, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
      stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
    rw [hom_tr z hz, show kerrExpWeight b (-1) (stereoTransition4 z) = kerrExpWeight b (-1) z
      by simp [kerrExpWeight, stereoTransition4]]
    exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
  have h4_W := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJWN hJWS heq_JW).2.2.2.2.1
  have h5_W := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
    (jetSmoothOn4_linStage4Step b hb true hJWN)
    (jetSmoothOn4_linStage4Step b hb false hJWS) h4_W).2.2.2.2.2 (slicePt4 p) hsl_Wa
  refine ⟨fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrF2OmegaPointwise b hb c (om.chart c) 0)
      (fun c => kerrF2OmegaPointwise b hb c (om.chart c) 1)
      (fun c => kerrF2OmegaPointwise b hb c (om.chart c) 2) a₂ d₂ hp_ne ?_ ?_ ?_,
    fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrBSubW1Pointwise b hb c (om.chart c) 0)
      (fun c => kerrBSubW1Pointwise b hb c (om.chart c) 1)
      (fun c => kerrBSubW1Pointwise b hb c (om.chart c) 2) a₂ d₂ hp_ne ?_ ?_ ?_⟩
  · unfold kerrF2OmegaPointwise; rw [h2_om.1]; unfold stereoPullSym22; rw [hsl_st, jp22, jp23]
  · unfold kerrF2OmegaPointwise; rw [h2_om.2.1]; unfold stereoPullSym23; rw [hsl_st, jp22, jp23, jp33]; try ring
  · unfold kerrF2OmegaPointwise; rw [h2_om.2.2]; unfold stereoPullSym33; rw [hsl_st, jp23, jp33]; try ring
  · unfold kerrBSubW1Pointwise; rw [h5_W.1]; unfold stereoPullSym22; rw [hsl_st, jp22, jp23]
  · unfold kerrBSubW1Pointwise; rw [h5_W.2.1]; unfold stereoPullSym23; rw [hsl_st, jp22, jp23, jp33]; try ring
  · unfold kerrBSubW1Pointwise; rw [h5_W.2.2]; unfold stereoPullSym33; rw [hsl_st, jp23, jp33]; try ring

private lemma kerrSlotCoeffs_taylor_eq (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4) :
    (∀ (a₁ d₁ : Fin 3) {g : Pt2 → ℝ} (_hg : ContDiff ℝ smoothOrder g),
      let H22 := fun q => slotPlanar22 c a₁ d₁ q * g q
      let H23 := fun q => slotPlanar23 c a₁ d₁ q * g q
      let H33 := fun q => slotPlanar33 c a₁ d₁ q * g q
      (∀ a₂ d₂ : Fin 3,
        (∑ l : Fin 6, kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
          killingChartOfPlanar c (kerrF2Sym2Pointwise b hb c H22 H23 H33 0)
            (kerrF2Sym2Pointwise b hb c H22 H23 H33 1)
            (kerrF2Sym2Pointwise b hb c H22 H23 H33 2) a₂ d₂ p₀) ∧
      (∀ a₂ d₂ : Fin 3,
        (∑ l : Fin 6, kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
          killingChartOfPlanar c (kerrKFullPointwise b hb c H22 H23 H33 0)
            (kerrKFullPointwise b hb c H22 H23 H33 1)
            (kerrKFullPointwise b hb c H22 H23 H33 2) a₂ d₂ p₀) ∧
      ((∑ l : Fin 6, kerrW1RawSlotCoeff b hb a₁ d₁ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
          kerrW1RawPointwise b hb c H22 H23 H33 p₀) ∧
      (∀ a₂ d₂ : Fin 3,
        (∑ l : Fin 6, kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
          killingChartOfPlanar c (kerrBSubKOnlyPointwise b hb c H22 H23 H33 0)
            (kerrBSubKOnlyPointwise b hb c H22 H23 H33 1)
            (kerrBSubKOnlyPointwise b hb c H22 H23 H33 2) a₂ d₂ p₀) ∧
      (∀ a₂ d₂ : Fin 3,
        (∑ l : Fin 10, kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ c l p₀ * iterPDeriv (dirs3 l) g p₀) =
          killingChartOfPlanar c (kerrRSub3Pointwise b hb c H22 H23 H33 0)
            (kerrRSub3Pointwise b hb c H22 H23 H33 1)
            (kerrRSub3Pointwise b hb c H22 H23 H33 2) a₂ d₂ p₀)) ∧
    (∀ {g : Pt2 → ℝ} (_hg : ContDiff ℝ smoothOrder g) (a₂ d₂ : Fin 3),
      (∑ l : Fin 6, kerrF2OmegaCoeff b hb a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
        killingChartOfPlanar c (kerrF2OmegaPointwise b hb c g 0)
          (kerrF2OmegaPointwise b hb c g 1) (kerrF2OmegaPointwise b hb c g 2) a₂ d₂ p₀ ∧
      (∑ l : Fin 6, kerrBSubW1Coeff b hb a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
        killingChartOfPlanar c (kerrBSubW1Pointwise b hb c g 0)
          (kerrBSubW1Pointwise b hb c g 1) (kerrBSubW1Pointwise b hb c g 2) a₂ d₂ p₀) := by
  have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp₀
  have hjz := kerrPlanarOps_jet_zero b hb c hp₀
  refine ⟨fun a₁ d₁ {g} hg => ?_, fun {g} hg a₂ d₂ => ?_⟩
  · obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c a₁ d₁
    have radd : ∀ (u v : Pt2 → ℝ),
        (fun q => slotPlanar22 c a₁ d₁ q * (u q + v q)) =
          (fun q => slotPlanar22 c a₁ d₁ q * u q + slotPlanar22 c a₁ d₁ q * v q) ∧
        (fun q => slotPlanar23 c a₁ d₁ q * (u q + v q)) =
          (fun q => slotPlanar23 c a₁ d₁ q * u q + slotPlanar23 c a₁ d₁ q * v q) ∧
        (fun q => slotPlanar33 c a₁ d₁ q * (u q + v q)) =
          (fun q => slotPlanar33 c a₁ d₁ q * u q + slotPlanar33 c a₁ d₁ q * v q) :=
      fun _ _ => ⟨by ext q; ring, by ext q; ring, by ext q; ring⟩
    have rsm : ∀ (a : ℝ) (u : Pt2 → ℝ),
        (fun q => slotPlanar22 c a₁ d₁ q * (a * u q)) =
          (fun q => a * (slotPlanar22 c a₁ d₁ q * u q)) ∧
        (fun q => slotPlanar23 c a₁ d₁ q * (a * u q)) =
          (fun q => a * (slotPlanar23 c a₁ d₁ q * u q)) ∧
        (fun q => slotPlanar33 c a₁ d₁ q * (a * u q)) =
          (fun q => a * (slotPlanar33 c a₁ d₁ q * u q)) :=
      fun _ _ => ⟨by ext q; ring, by ext q; ring, by ext q; ring⟩
    refine ⟨fun a₂ d₂ => (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c
          (kerrF2Sym2Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 0)
          (kerrF2Sym2Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 1)
          (kerrF2Sym2Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 2)
          a₂ d₂ p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hv) (hs23.mul hv) (hs33.mul hv)).1
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)).2.1 a
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs33 hu hzu)).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm,
      fun a₂ d₂ => (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c
          (kerrKFullPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 0)
          (kerrKFullPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 1)
          (kerrKFullPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 2)
          a₂ d₂ p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hv) (hs23.mul hv) (hs33.mul hv)).2.2.1
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)).2.2.2.1 a
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs33 hu hzu)).2.1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm,
      (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => kerrW1RawPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
          (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          rw [r0, r1, r2]
          exact (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hv) (hs23.mul hv) (hs33.mul hv)).2.2.2.2.1)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          rw [r0, r1, r2]
          exact (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)).2.2.2.2.2.1 a)
        (fun {u} hu hzu =>
          (hjz.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs33 hu hzu)).2.2.1) hg).symm,
      fun a₂ d₂ => (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c
          (kerrBSubKOnlyPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 0)
          (kerrBSubKOnlyPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 1)
          (kerrBSubKOnlyPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 2)
          a₂ d₂ p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i).2.2.1
              (hs22.mul hu).contDiffOn (hs23.mul hu).contDiffOn (hs33.mul hu).contDiffOn
              (hs22.mul hv).contDiffOn (hs23.mul hv).contDiffOn (hs33.mul hv).contDiffOn).1
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i).2.2.1
              (hs22.mul hu).contDiffOn (hs23.mul hu).contDiffOn (hs33.mul hu).contDiffOn
              (hs22.mul hu).contDiffOn (hs23.mul hu).contDiffOn (hs33.mul hu).contDiffOn).2 a
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs33 hu hzu)).2.2.2
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm,
      fun a₂ d₂ => (taylor_expand_dirs3_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c
          (kerrRSub3Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 0)
          (kerrRSub3Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 1)
          (kerrRSub3Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 2)
          a₂ d₂ p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hv) (hs23.mul hv) (hs33.mul hv)).2.2.2.2.2.2.2.2.1
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)).2.2.2.2.2.2.2.2.2 a
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := hjz.2.2 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs3_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs3_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs3_mul_zero hp₀ hs33 hu hzu)
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm⟩
  · exact ⟨(taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c (kerrF2OmegaPointwise b hb c u 0)
          (kerrF2OmegaPointwise b hb c u 1) (kerrF2OmegaPointwise b hb c u 2) a₂ d₂ p₀)
        (fun hu hv => by
          have e := (hlin.2 hu hv).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          have e := (hlin.2 hu hu).2 a
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.2.1 hu hzu).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm,
      (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c (kerrBSubW1Pointwise b hb c u 0)
          (kerrBSubW1Pointwise b hb c u 1) (kerrBSubW1Pointwise b hb c u 2) a₂ d₂ p₀)
        (fun hu hv => by
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i).2.2.2
              hu.contDiffOn hv.contDiffOn).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i).2.2.2
              hu.contDiffOn hu.contDiffOn).2 a
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.2.1 hu hzu).2
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm⟩

/-- Finite-sum linearity helper for any 3-argument planar operator `Op` at `p₀ ∈ stereoDisk2 4`. -/
private lemma planarOp_sum_slots_eq {Op : (Pt2 → ℝ) → (Pt2 → ℝ) → (Pt2 → ℝ) → ℝ}
    (hadd : ∀ {A0 A1 A2 B0 B1 B2 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder A0 → ContDiff ℝ smoothOrder A1 → ContDiff ℝ smoothOrder A2 →
      ContDiff ℝ smoothOrder B0 → ContDiff ℝ smoothOrder B1 → ContDiff ℝ smoothOrder B2 →
      Op (fun q => A0 q + B0 q) (fun q => A1 q + B1 q) (fun q => A2 q + B2 q) =
        Op A0 A1 A2 + Op B0 B1 B2)
    (hzero : Op (fun _ => 0) (fun _ => 0) (fun _ => 0) = 0)
    (c : Bool) (T : Sym2KillingL) :
    Op (planar22OfKilling c (fun a d => (T a d).chart c))
       (planar23OfKilling c (fun a d => (T a d).chart c))
       (planar33OfKilling c (fun a d => (T a d).chart c)) =
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        Op (fun q => slotPlanar22 c a₁ d₁ q * (T a₁ d₁).chart c q)
           (fun q => slotPlanar23 c a₁ d₁ q * (T a₁ d₁).chart c q)
           (fun q => slotPlanar33 c a₁ d₁ q * (T a₁ d₁).chart c q) := by
  have heq := sym2KillingL_eq_sum_single T c
  have h0 : planar22OfKilling c (fun a d => (T a d).chart c) =
      fun q => ∑ x : Fin 3 × Fin 3, slotPlanar22 c x.1 x.2 q * (T x.1 x.2).chart c q := by
    ext q; rw [(heq q).1, ← Finset.sum_product']; rfl
  have h1 : planar23OfKilling c (fun a d => (T a d).chart c) =
      fun q => ∑ x : Fin 3 × Fin 3, slotPlanar23 c x.1 x.2 q * (T x.1 x.2).chart c q := by
    ext q; rw [(heq q).2.1, ← Finset.sum_product']; rfl
  have h2 : planar33OfKilling c (fun a d => (T a d).chart c) =
      fun q => ∑ x : Fin 3 × Fin 3, slotPlanar33 c x.1 x.2 q * (T x.1 x.2).chart c q := by
    ext q; rw [(heq q).2.2, ← Finset.sum_product']; rfl
  rw [h0, h1, h2]
  have hind : ∀ (U : Finset (Fin 3 × Fin 3)),
      Op (fun q => ∑ x ∈ U, slotPlanar22 c x.1 x.2 q * (T x.1 x.2).chart c q)
         (fun q => ∑ x ∈ U, slotPlanar23 c x.1 x.2 q * (T x.1 x.2).chart c q)
         (fun q => ∑ x ∈ U, slotPlanar33 c x.1 x.2 q * (T x.1 x.2).chart c q) =
      ∑ x ∈ U, Op (fun q => slotPlanar22 c x.1 x.2 q * (T x.1 x.2).chart c q)
                  (fun q => slotPlanar23 c x.1 x.2 q * (T x.1 x.2).chart c q)
                  (fun q => slotPlanar33 c x.1 x.2 q * (T x.1 x.2).chart c q) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simpa using hzero
    | @insert x U hx ih =>
      have r0 : (fun q => ∑ y ∈ insert x U, slotPlanar22 c y.1 y.2 q * (T y.1 y.2).chart c q) =
          fun q => slotPlanar22 c x.1 x.2 q * (T x.1 x.2).chart c q +
            ∑ y ∈ U, slotPlanar22 c y.1 y.2 q * (T y.1 y.2).chart c q := by
        ext q; exact Finset.sum_insert hx
      have r1 : (fun q => ∑ y ∈ insert x U, slotPlanar23 c y.1 y.2 q * (T y.1 y.2).chart c q) =
          fun q => slotPlanar23 c x.1 x.2 q * (T x.1 x.2).chart c q +
            ∑ y ∈ U, slotPlanar23 c y.1 y.2 q * (T y.1 y.2).chart c q := by
        ext q; exact Finset.sum_insert hx
      have r2 : (fun q => ∑ y ∈ insert x U, slotPlanar33 c y.1 y.2 q * (T y.1 y.2).chart c q) =
          fun q => slotPlanar33 c x.1 x.2 q * (T x.1 x.2).chart c q +
            ∑ y ∈ U, slotPlanar33 c y.1 y.2 q * (T y.1 y.2).chart c q := by
        ext q; exact Finset.sum_insert hx
      rw [r0, r1, r2, hadd
        ((contDiff_slotPlanar c x.1 x.2).1.mul ((T x.1 x.2).smooth c))
        ((contDiff_slotPlanar c x.1 x.2).2.1.mul ((T x.1 x.2).smooth c))
        ((contDiff_slotPlanar c x.1 x.2).2.2.mul ((T x.1 x.2).smooth c))
        (ContDiff.sum fun y _ => (contDiff_slotPlanar c y.1 y.2).1.mul ((T y.1 y.2).smooth c))
        (ContDiff.sum fun y _ => (contDiff_slotPlanar c y.1 y.2).2.1.mul ((T y.1 y.2).smooth c))
        (ContDiff.sum fun y _ => (contDiff_slotPlanar c y.1 y.2).2.2.mul ((T y.1 y.2).smooth c)),
        ih, Finset.sum_insert hx]
  rw [hind Finset.univ, ← Finset.sum_product']
  rfl
private lemma kerrLiftedCLMs_smooth_eval_sym2 (b : ℝ) (hb : |b| < 1) :
    ∀ (r : ℕ) (T : Sym2KillingL),
      let H22 := fun c => planar22OfKilling c (fun a d => (T a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (T a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (T a d).chart c)
      (∃ F : Sym2KillingL,
        kerrF2Sym2CLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r F ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (F a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ K : Sym2KillingL,
        kerrKFullCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r K ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (K a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ W : SmoothSphereFn,
        kerrW1RawCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSphereH r W ∧
        ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          W.chart c p = kerrW1RawPointwise b hb c (H22 c) (H23 c) (H33 c) p) ∧
      (∃ B : Sym2KillingL,
        kerrBSubKOnlyCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r B ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (B a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ R3 : Sym2KillingL,
        kerrRSub3CLM b hb r (smoothToSym2KillingH (r + 4) T) = smoothToSym2KillingH r R3 ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (R3 a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) := by
    intro r T
    -- Single-slot evaluation via `extendChartDiffOpCLM_smooth_eq_ofDiskSmooth`:
    have hsl_tr (a₁ d₁ : Fin 3) {p : Pt2} (h14 : (1 / 4 : ℝ) < normSq2 p) (hp4 : normSq2 p < 4) :=
      kerrPlanarOps_stereoTransition2 b hb (singleSym2KillingL a₁ d₁ (T a₁ d₁)) h14 hp4
    have hps_eq : ∀ (c : Bool) (a₁ d₁ : Fin 3),
        planar22OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ (T a₁ d₁) a d).chart c) =
          (fun q => slotPlanar22 c a₁ d₁ q * (T a₁ d₁).chart c q) ∧
        planar23OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ (T a₁ d₁) a d).chart c) =
          (fun q => slotPlanar23 c a₁ d₁ q * (T a₁ d₁).chart c q) ∧
        planar33OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ (T a₁ d₁) a d).chart c) =
          (fun q => slotPlanar33 c a₁ d₁ q * (T a₁ d₁).chart c q) :=
      fun c a₁ d₁ => planarOfKilling_singleSym2KillingL c a₁ d₁ (T a₁ d₁)
    -- 1. `kerrF2Sym2CLM`:
    have htr_F2 : ∀ (a₁ d₁ a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ true l p *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).1 a₂ d₂,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).1 a₂ d₂]
      have e := (hsl_tr a₁ d₁ h14 hp4).1 a₂ d₂
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let F2_fn : Sym2KillingL := fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 6, kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l p *
            iterPDeriv (dirs2 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1).mul
              (contDiff_smooth_iterPDeriv (dirs2 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_F2 a₁ d₁ a₂ d₂)
    -- 2. `kerrKFullCLM`:
    have htr_K : ∀ (a₁ d₁ a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ true l p *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).2.1 a₂ d₂,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).2.1 a₂ d₂]
      have e := (hsl_tr a₁ d₁ h14 hp4).2.1 a₂ d₂
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let K_fn : Sym2KillingL := fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 6, kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l p *
            iterPDeriv (dirs2 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1).mul
              (contDiff_smooth_iterPDeriv (dirs2 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_K a₁ d₁ a₂ d₂)
    -- 3. `kerrW1RawCLM`:
    have htr_W : ∀ (a₁ d₁ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrW1RawSlotCoeff b hb a₁ d₁ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrW1RawSlotCoeff b hb a₁ d₁ true l p *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).2.2.1,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).2.2.1]
      have e := (hsl_tr a₁ d₁ h14 hp4).2.2.1
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let W_fn : SmoothSphereFn :=
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 6, kerrW1RawSlotCoeff b hb a₁ d₁ c l p *
            iterPDeriv (dirs2 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ 0 0 c l).2.2.1).mul
              (contDiff_smooth_iterPDeriv (dirs2 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_W a₁ d₁)
    -- 4. `kerrBSubKOnlyCLM`:
    have htr_BK : ∀ (a₁ d₁ a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ true l p *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).2.2.2.1 a₂ d₂,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).2.2.2.1 a₂ d₂]
      have e := (hsl_tr a₁ d₁ h14 hp4).2.2.2.1 a₂ d₂
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let BK_fn : Sym2KillingL := fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 6, kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ c l p *
            iterPDeriv (dirs2 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.2.2).mul
              (contDiff_smooth_iterPDeriv (dirs2 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_BK a₁ d₁ a₂ d₂)
    -- 5. `kerrRSub3CLM`:
    have htr_R3 : ∀ (a₁ d₁ a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 10, kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs3 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 10, kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ true l p *
          iterPDeriv (dirs3 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).2.2.2.2 a₂ d₂,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).2.2.2.2 a₂ d₂]
      have e := (hsl_tr a₁ d₁ h14 hp4).2.2.2.2 a₂ d₂
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let R3_fn : Sym2KillingL := fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 10, kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ c l p *
            iterPDeriv (dirs3 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            ((contDiffOn_kerrSlotCoeffs b hb).2.2 a₁ d₁ a₂ d₂ c l).mul
              (contDiff_smooth_iterPDeriv (dirs3 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_R3 a₁ d₁ a₂ d₂)
    refine ⟨⟨F2_fn, ?_, ?_⟩, ⟨K_fn, ?_, ?_⟩, ⟨W_fn, ?_, ?_⟩, ⟨BK_fn, ?_, ?_⟩, ⟨R3_fn, ?_, ?_⟩⟩
    · ext a₂ d₂
      unfold kerrF2Sym2CLM
      simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r (F2_fn a₂ d₂)
      dsimp only [F2_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂)
          _ dirs2 dirs2_length_le (T a₁ d₁) (htr_F2 a₁ d₁ a₂ d₂)
    · intro c a₂ d₂ p hp
      have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp
      dsimp only [F2_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).1 a₂ d₂]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => killingChartOfPlanar c
          (kerrF2Sym2Pointwise b hb c A0 A1 A2 0) (kerrF2Sym2Pointwise b hb c A0 A1 A2 1)
          (kerrF2Sym2Pointwise b hb c A0 A1 A2 2) a₂ d₂ p)
        (fun c0 c1 c2 d0 d1 d2 => by
          have e := (hlin.1 c0 c1 c2 d0 d1 d2).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (by
          have hc0 : ContDiff ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) := contDiff_const
          have e := (hlin.1 hc0 hc0 hc0 hc0 hc0 hc0).2.1 0
          have z : ∀ i : Fin 3, kerrF2Sym2Pointwise b hb c (fun _ => 0) (fun _ => 0) (fun _ => 0) i p = 0 :=
            fun i => by simpa using e i
          unfold killingChartOfPlanar; rw [z 0, z 1, z 2]; ring) c T).symm
    · ext a₂ d₂
      unfold kerrKFullCLM
      simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r (K_fn a₂ d₂)
      dsimp only [K_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂)
          _ dirs2 dirs2_length_le (T a₁ d₁) (htr_K a₁ d₁ a₂ d₂)
    · intro c a₂ d₂ p hp
      have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp
      dsimp only [K_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).2.1 a₂ d₂]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => killingChartOfPlanar c
          (kerrKFullPointwise b hb c A0 A1 A2 0) (kerrKFullPointwise b hb c A0 A1 A2 1)
          (kerrKFullPointwise b hb c A0 A1 A2 2) a₂ d₂ p)
        (fun c0 c1 c2 d0 d1 d2 => by
          have e := (hlin.1 c0 c1 c2 d0 d1 d2).2.2.1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (by
          have hc0 : ContDiff ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) := contDiff_const
          have e := (hlin.1 hc0 hc0 hc0 hc0 hc0 hc0).2.2.2.1 0
          have z : ∀ i : Fin 3, kerrKFullPointwise b hb c (fun _ => 0) (fun _ => 0) (fun _ => 0) i p = 0 :=
            fun i => by simpa using e i
          unfold killingChartOfPlanar; rw [z 0, z 1, z 2]; ring) c T).symm
    · unfold kerrW1RawCLM
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r W_fn
      dsimp only [W_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrW1RawSlotCoeff b hb a₁ d₁)
          _ dirs2 dirs2_length_le (T a₁ d₁) (htr_W a₁ d₁)
    · intro c p hp
      have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp
      dsimp only [W_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).2.2.1]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => kerrW1RawPointwise b hb c A0 A1 A2 p)
        (fun c0 c1 c2 d0 d1 d2 => (hlin.1 c0 c1 c2 d0 d1 d2).2.2.2.2.1)
        (by
          have hc0 : ContDiff ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) := contDiff_const
          have e := (hlin.1 hc0 hc0 hc0 hc0 hc0 hc0).2.2.2.2.2.1 0
          simpa using e) c T).symm
    · ext a₂ d₂
      unfold kerrBSubKOnlyCLM
      simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r (BK_fn a₂ d₂)
      dsimp only [BK_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂)
          _ dirs2 dirs2_length_le (T a₁ d₁) (htr_BK a₁ d₁ a₂ d₂)
    · intro c a₂ d₂ p hp
      dsimp only [BK_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).2.2.2.1 a₂ d₂]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => killingChartOfPlanar c
          (kerrBSubKOnlyPointwise b hb c A0 A1 A2 0) (kerrBSubKOnlyPointwise b hb c A0 A1 A2 1)
          (kerrBSubKOnlyPointwise b hb c A0 A1 A2 2) a₂ d₂ p)
        (fun c0 c1 c2 d0 d1 d2 => by
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp i).2.2.1
              c0.contDiffOn c1.contDiffOn c2.contDiffOn
              d0.contDiffOn d1.contDiffOn d2.contDiffOn).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (by
          have hc0_on : ContDiffOn ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) (stereoDisk2 4) := contDiffOn_const
          have z : ∀ i : Fin 3, kerrBSubKOnlyPointwise b hb c (fun _ => 0) (fun _ => 0) (fun _ => 0) i p = 0 :=
            fun i => by
              simpa using ((kerrBSub_congr_and_linear_on_disk4 b hb c hp i).2.2.1
                hc0_on hc0_on hc0_on hc0_on hc0_on hc0_on).2 0
          unfold killingChartOfPlanar; rw [z 0, z 1, z 2]; ring) c T).symm
    · ext a₂ d₂
      unfold kerrRSub3CLM
      simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r (R3_fn a₂ d₂)
      dsimp only [R3_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 4 10 r (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂)
          _ dirs3 _ (T a₁ d₁) (htr_R3 a₁ d₁ a₂ d₂)
    · intro c a₂ d₂ p hp
      have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp
      dsimp only [R3_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).2.2.2.2 a₂ d₂]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => killingChartOfPlanar c
          (kerrRSub3Pointwise b hb c A0 A1 A2 0) (kerrRSub3Pointwise b hb c A0 A1 A2 1)
          (kerrRSub3Pointwise b hb c A0 A1 A2 2) a₂ d₂ p)
        (fun c0 c1 c2 d0 d1 d2 => by
          have e := (hlin.1 c0 c1 c2 d0 d1 d2).2.2.2.2.2.2.2.2.1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (by
          have hc0 : ContDiff ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) := contDiff_const
          have e := (hlin.1 hc0 hc0 hc0 hc0 hc0 hc0).2.2.2.2.2.2.2.2.2 0
          have z : ∀ i : Fin 3, kerrRSub3Pointwise b hb c (fun _ => 0) (fun _ => 0) (fun _ => 0) i p = 0 :=
            fun i => by simpa using e i
          unfold killingChartOfPlanar; rw [z 0, z 1, z 2]; ring) c T).symm
private lemma kerrLiftedCLMs_smooth_eval_scalar (b : ℝ) (hb : |b| < 1) :
    ∀ (r : ℕ) (om : SmoothSphereFn),
      (∃ Fom : Sym2KillingL,
        kerrF2OmegaCLM b hb r (smoothToSphereH (r + 2) om) = smoothToSym2KillingH r Fom ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (Fom a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF2OmegaPointwise b hb c (om.chart c) 0)
              (kerrF2OmegaPointwise b hb c (om.chart c) 1)
              (kerrF2OmegaPointwise b hb c (om.chart c) 2) a₂ d₂ p) ∧
      (∃ BW : Sym2KillingL,
        kerrBSubW1CLM b hb r (smoothToSphereH (r + 2) om) = smoothToSym2KillingH r BW ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (BW a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrBSubW1Pointwise b hb c (om.chart c) 0)
              (kerrBSubW1Pointwise b hb c (om.chart c) 1)
              (kerrBSubW1Pointwise b hb c (om.chart c) 2) a₂ d₂ p) := by
    intro r om
    have htr_Fom : ∀ (a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrF2OmegaCoeff b hb a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) (om.chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrF2OmegaCoeff b hb a₂ d₂ true l p *
          iterPDeriv (dirs2 l) (om.chart true) p) := by
      intro a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).2 (om.smooth false) a₂ d₂).1,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).2 (om.smooth true) a₂ d₂).1]
      exact (kerrScalarOps_stereoTransition2 b hb om h14 hp4).1 a₂ d₂
    have htr_BW : ∀ (a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrBSubW1Coeff b hb a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) (om.chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrBSubW1Coeff b hb a₂ d₂ true l p *
          iterPDeriv (dirs2 l) (om.chart true) p) := by
      intro a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).2 (om.smooth false) a₂ d₂).2,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).2 (om.smooth true) a₂ d₂).2]
      exact (kerrScalarOps_stereoTransition2 b hb om h14 hp4).2 a₂ d₂
    let Fom_fn : Sym2KillingL := fun a₂ d₂ =>
      SmoothSphereFn.ofDiskSmooth
        (fun c p => ∑ l : Fin 6, kerrF2OmegaCoeff b hb a₂ d₂ c l p *
          iterPDeriv (dirs2 l) (om.chart c) p)
        (fun c => ContDiffOn.sum fun l _ =>
          (((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).1).mul
            (contDiff_smooth_iterPDeriv (dirs2 l) (om.smooth c)).contDiffOn)
        (htr_Fom a₂ d₂)
    let BW_fn : Sym2KillingL := fun a₂ d₂ =>
      SmoothSphereFn.ofDiskSmooth
        (fun c p => ∑ l : Fin 6, kerrBSubW1Coeff b hb a₂ d₂ c l p *
          iterPDeriv (dirs2 l) (om.chart c) p)
        (fun c => ContDiffOn.sum fun l _ =>
          (((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).2).mul
            (contDiff_smooth_iterPDeriv (dirs2 l) (om.smooth c)).contDiffOn)
        (htr_BW a₂ d₂)
    refine ⟨⟨Fom_fn, ?_, ?_⟩, ⟨BW_fn, ?_, ?_⟩⟩
    · ext a₂ d₂
      unfold kerrF2OmegaCLM; simp only [mkSym2KillingCLM_apply]
      exact extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrF2OmegaCoeff b hb a₂ d₂)
        _ dirs2 dirs2_length_le om (htr_Fom a₂ d₂)
    · intro c a₂ d₂ p hp
      dsimp only [Fom_fn]
      rw [SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
          ((kerrSlotCoeffs_taylor_eq b hb c hp).2 (om.smooth c) a₂ d₂).1]
    · ext a₂ d₂
      unfold kerrBSubW1CLM; simp only [mkSym2KillingCLM_apply]
      exact extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrBSubW1Coeff b hb a₂ d₂)
        _ dirs2 dirs2_length_le om (htr_BW a₂ d₂)
    · intro c a₂ d₂ p hp
      dsimp only [BW_fn]
      rw [SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
          ((kerrSlotCoeffs_taylor_eq b hb c hp).2 (om.smooth c) a₂ d₂).2]

/-- **Exact Smooth Chart Evaluation of All Lifted Global Kerr Operators on `stereoDisk2 4`**:
On any smooth `T : Sym2KillingL` and `ω : SmoothSphereFn`, `kerrF2Sym2CLM`, `kerrF2OmegaCLM`,
`kerrKFullCLM`, `kerrW1RawCLM`, `kerrBSubKOnlyCLM`, `kerrBSubW1CLM`, `kerrRSub3CLM`, and
`kerrF5CLM` evaluate to `SmoothSphereFn` / `Sym2KillingL` elements whose charts on `stereoDisk2 4`
coincide identically with the pointwise linearized Stage 1–5 formulas! -/
theorem kerrLiftedCLMs_smooth_eval (b : ℝ) (hb : |b| < 1) :
    (∀ (r : ℕ) (T : Sym2KillingL),
      let H22 := fun c => planar22OfKilling c (fun a d => (T a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (T a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (T a d).chart c)
      (∃ F : Sym2KillingL,
        kerrF2Sym2CLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r F ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (F a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ K : Sym2KillingL,
        kerrKFullCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r K ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (K a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ W : SmoothSphereFn,
        kerrW1RawCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSphereH r W ∧
        ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          W.chart c p = kerrW1RawPointwise b hb c (H22 c) (H23 c) (H33 c) p) ∧
      (∃ B : Sym2KillingL,
        kerrBSubKOnlyCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r B ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (B a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ R3 : Sym2KillingL,
        kerrRSub3CLM b hb r (smoothToSym2KillingH (r + 4) T) = smoothToSym2KillingH r R3 ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (R3 a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p)) ∧
    (∀ (r : ℕ) (om : SmoothSphereFn),
      (∃ Fom : Sym2KillingL,
        kerrF2OmegaCLM b hb r (smoothToSphereH (r + 2) om) = smoothToSym2KillingH r Fom ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (Fom a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF2OmegaPointwise b hb c (om.chart c) 0)
              (kerrF2OmegaPointwise b hb c (om.chart c) 1)
              (kerrF2OmegaPointwise b hb c (om.chart c) 2) a₂ d₂ p) ∧
      (∃ BW : Sym2KillingL,
        kerrBSubW1CLM b hb r (smoothToSphereH (r + 2) om) = smoothToSym2KillingH r BW ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (BW a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrBSubW1Pointwise b hb c (om.chart c) 0)
              (kerrBSubW1Pointwise b hb c (om.chart c) 1)
              (kerrBSubW1Pointwise b hb c (om.chart c) 2) a₂ d₂ p)) ∧
    (∀ (r : ℕ) (T : Sym2KillingL),
      let H22 := fun c => planar22OfKilling c (fun a d => (T a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (T a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (T a d).chart c)
      ∃ F5 : Sym2KillingL,
        kerrF5CLM b hb r (smoothToSym2KillingH (r + 4) T) = smoothToSym2KillingH r F5 ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (F5 a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) := by
  have h1 := kerrLiftedCLMs_smooth_eval_sym2 b hb
  have h2 := kerrLiftedCLMs_smooth_eval_scalar b hb
  refine ⟨h1, h2, fun r T => ?_⟩
  obtain ⟨_, ⟨K, hK_eq, hK_ch⟩, ⟨W, hW_eq, hW_ch⟩, _, _⟩ := h1 (r + 2) T
  obtain ⟨_, _, _, ⟨BK, hBK_eq, hBK_ch⟩, ⟨R3, hR3_eq, hR3_ch⟩⟩ := h1 r K
  obtain ⟨_, _, _, _, ⟨R3_T, hR3T_eq, hR3T_ch⟩⟩ := h1 r T
  obtain ⟨_, ⟨BW, hBW_eq, hBW_ch⟩⟩ := h2 r W
  refine ⟨fun a₂ d₂ => BK a₂ d₂ + BW a₂ d₂ + R3_T a₂ d₂, ?_, ?_⟩
  · ext a₂ d₂
    unfold kerrF5CLM
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply]
    rw [hK_eq, hBK_eq, hW_eq, hBW_eq, hR3T_eq]
    dsimp [smoothToSym2KillingH]
    rw [smoothToSphereH_add, smoothToSphereH_add]
  · intro c a₂ d₂ p hp
    simp only [SmoothSphereFn.add_chart]
    rw [hBK_ch c a₂ d₂ p hp, hBW_ch c a₂ d₂ p hp, hR3T_ch c a₂ d₂ p hp]
    -- Show `planar..OfKilling c (K.chart c) q = kerrKFullPointwise ... q` on `stereoDisk2 4`:
    have hKp_eq : ∀ q ∈ stereoDisk2 4,
        planar22OfKilling c (fun a d => (K a d).chart c) q =
          kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 0 q ∧
        planar23OfKilling c (fun a d => (K a d).chart c) q =
          kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 1 q ∧
        planar33OfKilling c (fun a d => (K a d).chart c) q =
          kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 2 q := by
      intro q hq
      have hfn : (fun a d => (K a d).chart c q) =
          fun a d => killingChartOfPlanar c
            (kerrKFullPointwise b hb c
              (planar22OfKilling c (fun a d => (T a d).chart c))
              (planar23OfKilling c (fun a d => (T a d).chart c))
              (planar33OfKilling c (fun a d => (T a d).chart c)) 0)
            (kerrKFullPointwise b hb c
              (planar22OfKilling c (fun a d => (T a d).chart c))
              (planar23OfKilling c (fun a d => (T a d).chart c))
              (planar33OfKilling c (fun a d => (T a d).chart c)) 1)
            (kerrKFullPointwise b hb c
              (planar22OfKilling c (fun a d => (T a d).chart c))
              (planar23OfKilling c (fun a d => (T a d).chart c))
              (planar33OfKilling c (fun a d => (T a d).chart c)) 2) a d q := by
        ext a d; exact hK_ch c a d q hq
      have hp_inv := planarOfKilling_killingChartOfPlanar c
        (kerrKFullPointwise b hb c
          (planar22OfKilling c (fun a d => (T a d).chart c))
          (planar23OfKilling c (fun a d => (T a d).chart c))
          (planar33OfKilling c (fun a d => (T a d).chart c)) 0)
        (kerrKFullPointwise b hb c
          (planar22OfKilling c (fun a d => (T a d).chart c))
          (planar23OfKilling c (fun a d => (T a d).chart c))
          (planar33OfKilling c (fun a d => (T a d).chart c)) 1)
        (kerrKFullPointwise b hb c
          (planar22OfKilling c (fun a d => (T a d).chart c))
          (planar23OfKilling c (fun a d => (T a d).chart c))
          (planar33OfKilling c (fun a d => (T a d).chart c)) 2) q
      refine ⟨?_, ?_, ?_⟩
      · unfold planar22OfKilling at hp_inv ⊢; simp_rw [congrFun (congrFun hfn _) _]; exact hp_inv.1
      · unfold planar23OfKilling at hp_inv ⊢; simp_rw [congrFun (congrFun hfn _) _]; exact hp_inv.2.1
      · unfold planar33OfKilling at hp_inv ⊢; simp_rw [congrFun (congrFun hfn _) _]; exact hp_inv.2.2
    have hcK : ∀ i : Fin 3,
        kerrBSubKOnlyPointwise b hb c
          (planar22OfKilling c (fun a d => (K a d).chart c))
          (planar23OfKilling c (fun a d => (K a d).chart c))
          (planar33OfKilling c (fun a d => (K a d).chart c)) i p =
        kerrBSubKOnlyPointwise b hb c
          (kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 0)
          (kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 1)
          (kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 2) i p :=
      fun i => (kerrBSub_congr_and_linear_on_disk4 b hb c hp i).1
        (fun q hq => (hKp_eq q hq).1) (fun q hq => (hKp_eq q hq).2.1) (fun q hq => (hKp_eq q hq).2.2)
    have hcW : ∀ i : Fin 3,
        kerrBSubW1Pointwise b hb c (W.chart c) i p =
        kerrBSubW1Pointwise b hb c
          (kerrW1RawPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c))) i p :=
      fun i => (kerrBSub_congr_and_linear_on_disk4 b hb c hp i).2.1 (hW_ch c)
    unfold killingChartOfPlanar kerrRSub3Pointwise
    rw [hcK 0, hcK 1, hcK 2, hcW 0, hcW 1, hcW 2]
    ring

end TruthMines.SubextremalKerrHorizonGluing
