module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CubicCollar

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Full `C^{r + 4}` smoothness and `projH4`-invariance of `doubleNullCubicCollarPhi4` and
`doubleNullCubicCollarJet4` given `w1_init ∈ C^{r + 11}` and `w2_init ∈ C^{r + 4}`. -/
lemma contDiffOn_doubleNullCubicCollar4 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi)) :
    let Φ := doubleNullCubicCollarPhi4 hS hw1 w2_init
    let J := doubleNullCubicCollarJet4 hS hw1 w2_init
    ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ (cylH4 v_lo v_hi) ∧
    JetDataContDiffOn4 (r + 4) v_lo v_hi J ∧
    JetDataProjInvOn4 (cylH4 v_lo v_hi) J := by
  intro Φ J
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {g : Vec4 → F},
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hle8 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hle11 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  obtain ⟨hq2_11, _, hdeg2_11, hb22_8, hb23_8, hh22_8, hh23_8, hh33_8, h3orth_8, _, hF3_4⟩ :=
    contDiffOn_collarStep3 hS hw1
  have hdeg1_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg1 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p _ hp0 => by simp [collarPhiDeg1, hp0, projH4_eq_self hp0]
  have hdeg2_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg2 hS w1_init p = Φ₀ p :=
    fun p hp hp0 => by simp [collarPhiDeg2, hdeg1_H p hp hp0, hp0]
  have hp2_01_8 := contDiffOn_pderiv0_two_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd
    hS.Φ₀_maps (hdeg2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
    hdeg2_H 0 1
  have hw1_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi) :=
    hw1.of_le hle11
  have hw1_sl := hcd_p (hw1_4.comp (contDiff_collarInitSlice4 v₀).contDiffOn
    (mapsTo_collarInitSlice4 hS.v₀_mem))
  have hw2_sl := hcd_p (hw2.comp (contDiff_collarInitSlice4 v₀).contDiffOn
    (mapsTo_collarInitSlice4 hS.v₀_mem))
  have hΩ_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun u => collarOmega0 v₀ κ (projH4 u)) (cylH4 v_lo v_hi) :=
    hcd_p (contDiff_collarOmega0 v₀ κ).contDiffOn
  have hq3_init_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ3Init hS w1_init w2_init) (cylH4 v_lo v_hi) :=
    (((contDiffOn_const (c := (-4 : ℝ))).mul (hΩ_4.pow 2)).mul
      (((contDiffOn_const (c := (2 : ℝ))).mul (hw1_sl.pow 2)).add hw2_sl)).sub
      (hp2_01_8.of_le hle8)
  have hq3_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ3 hS hw1 w2_init) (cylH4 v_lo v_hi) :=
    (solveConstKappaVODE_spec hS.v₀_mem κ hF3_4 hq3_init_4).1
  have hΦ₁_4 := contDiffOn_nullSlicePhi1 (r + 4) (hS.gK_cd (r + 4)) hS.Φ₀_proj
    (hS.Φ₀_cd (r + 5)) hS.Φ₀_maps (contDiff_collarOmega0 v₀ κ).contDiffOn
    (fun u _ => (collarOmega0_pos v₀ κ u).ne')
    (fun u hu => (hS.det0_pos u hu).ne')
    (fun u hu => (hS.cr_pos u hu).ne')
  have h2Ω_ne : ∀ u ∈ cylH4 v_lo v_hi, 2 * (collarOmega0 v₀ κ (projH4 u)) ^ 2 ≠ 0 :=
    fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (collarOmega0_pos v₀ κ _).ne')
  have h4Ω_ne : ∀ u ∈ cylH4 v_lo v_hi, 4 * (collarOmega0 v₀ κ (projH4 u)) ^ 2 ≠ 0 :=
    fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (collarOmega0_pos v₀ κ _).ne')
  have hΦ3_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhi3 hS hw1 w2_init) (cylH4 v_lo v_hi) :=
    (hcd_p (h3orth_8.of_le hle8)).add
      (((hcd_p hq3_4).neg.div (contDiffOn_const.mul (hΩ_4.pow 2)) h2Ω_ne).smul (hcd_p hΦ₁_4))
  have hΦ_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ (cylH4 v_lo v_hi) :=
    (hdeg2_11.of_le hle11).add
      ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 3)).smul (hcd_p hΦ3_4))
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 (hS.Φ₀_cd (r + 5)) i
  have hΦ₀p_4 := hcd_p (hS.Φ₀_cd (r + 4))
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hS.Φ₀_proj]; exact hS.Φ₀_maps hw
  have hg22_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG22 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 4)) hΦ₀p_4 hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 2))).congr
      fun u _ => by simp [collarG22, slicePair4_projH4]
  have hg23_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG23 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 4)) hΦ₀p_4 hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG23, slicePair4_projH4]
  have hg33_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG33 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 4)) hΦ₀p_4 hΦ₀p_maps (hcd_p (hV_cd 3)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG33, slicePair4_projH4]
  have hΔ_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarDelta0 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (hg22_4.mul hg33_4).sub (hg23_4.pow 2)
  have hΔ_ne : ∀ u ∈ cylH4 v_lo v_hi, collarDelta0 g_K Φ₀ u ≠ 0 :=
    fun u hu => (hS.det0_pos (projH4 u) (projH4_mem_cylH4.mpr hu)).ne'
  have hp1_deg1_4 : ∀ i j : Fin 4,
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun u => pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j)
          (projH4 u)) (cylH4 v_lo v_hi) := fun i j =>
    contDiffOn_pderiv0_pullback_projH4 (r + 4) hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (contDiffOn_collarBase2 hS (r + 6)).1 hdeg1_H i j
  have hb12_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB12 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg33_4.mul (hp1_deg1_4 1 2)).sub (hg23_4.mul (hp1_deg1_4 1 3))).neg.div hΔ_4 hΔ_ne
  have hb13_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB13 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg23_4.neg.mul (hp1_deg1_4 1 2)).add (hg22_4.mul (hp1_deg1_4 1 3))).neg.div hΔ_4 hΔ_ne
  have hW1_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarW1 hS w1_init) (cylH4 v_lo v_hi) :=
    ((hp1_deg1_4 0 1).add (hcd_p (hq2_11.of_le hle11))).neg.div
      (contDiffOn_const.mul (hΩ_4.pow 2)) h4Ω_ne
  have hW2_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarW2 hS hw1 w2_init) (cylH4 v_lo v_hi) :=
    (((hp2_01_8.of_le hle8).add (hcd_p hq3_4)).neg.div
      (contDiffOn_const.mul (hΩ_4.pow 2)) h4Ω_ne).sub
      ((contDiffOn_const (c := (2 : ℝ))).mul (hW1_4.pow 2))
  have hJ_cd : JetDataContDiffOn4 (r + 4) v_lo v_hi J :=
    ⟨hΩ_4, hg22_4, hg23_4, hg33_4, hb12_4, hb13_4,
     hp1_deg1_4 2 2, hp1_deg1_4 2 3, hp1_deg1_4 3 3,
     hW1_4, hb22_8.of_le hle8, hb23_8.of_le hle8,
     hh22_8.of_le hle8, hh23_8.of_le hle8, hh33_8.of_le hle8,
     hW2_4, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hJ_proj : JetDataProjInvOn4 (cylH4 v_lo v_hi) J := by
    intro u _
    dsimp [J, doubleNullCubicCollarJet4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp
    · simp [collarG22]
    · simp [collarG23]
    · simp [collarG33]
    · simp [collarB12, collarG23, collarG33, collarDelta0, collarG22]
    · simp [collarB13, collarG23, collarG33, collarDelta0, collarG22]
    · simp [collarK22]
    · simp [collarK23]
    · simp [collarK33]
    · simp [collarW1]
    · simp [collarB22, collarK22, collarK23, collarK33, collarB12, collarB13,
        collarG22, collarG23, collarG33, collarDelta0]
    · simp [collarB23, collarK22, collarK23, collarK33, collarB12, collarB13,
        collarG22, collarG23, collarG33, collarDelta0]
    · simp [collarH22]
    · simp [collarH23]
    · simp [collarH33]
    · simp [collarW2, collarW1]
  exact ⟨hΦ_4, hJ_cd, hJ_proj⟩

/-- Exact initial-slice values of `w1`, `w2` at `v = v₀` AND zero-derivative algebraic `w1_init`
decomposition `h_{AB} = h_{AB, zero} + 2 w1_init k_{AB}` along `{u = 0}`! -/
theorem doubleNullCubicCollarJet4_at_v0 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi)) :
    let J := doubleNullCubicCollarJet4 hS hw1 w2_init
    let J₀ := doubleNullCubicCollarJet4 (r := r) hS (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0)
    (∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → p 1 = v₀ →
      J.w1 p = w1_init p ∧ J.w2 p = w2_init p) ∧
    (∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 →
      J.h22 p = J₀.h22 p + 2 * w1_init (collarInitSlice4 v₀ p) * J₀.k22 p ∧
      J.h23 p = J₀.h23 p + 2 * w1_init (collarInitSlice4 v₀ p) * J₀.k23 p ∧
      J.h33 p = J₀.h33 p + 2 * w1_init (collarInitSlice4 v₀ p) * J₀.k33 p) := by
  intro J J₀
  have hopen := isOpen_cylH4 v_lo v_hi
  have hdeg1_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg1 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p _ hp0 => by simp [collarPhiDeg1, hp0, projH4_eq_self hp0]
  constructor
  · intro p hp hp0 hp1
    have hpp : projH4 p = p := projH4_eq_self hp0
    have his : collarInitSlice4 v₀ p = p := collarInitSlice4_eq_self hp0 hp1
    have hΩ_ne : collarOmega0 v₀ κ p ≠ 0 := (collarOmega0_pos v₀ κ p).ne'
    have h4Ω_ne : 4 * (collarOmega0 v₀ κ p) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
    -- `J.w1 p = w1_init p`:
    have hp1_01_cd := contDiffOn_pderiv0_pullback_projH4 1 hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (contDiffOn_collarBase2 hS 3).1 hdeg1_H 0 1
    have hq2z_p : collarQ2Zero hS p =
        -pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 0 1) p := by
      have hspec := (solveConstKappaVODE_spec hS.v₀_mem κ
        (contDiffOn_collarBase2 hS 1).2.2.2 hp1_01_cd.neg).2.2.1 p hp hp0 hp1
      simpa [collarQ2Zero, hpp] using hspec
    have hw1_val : J.w1 p = w1_init p := by
      change collarW1 hS w1_init p = w1_init p
      dsimp only [collarW1]
      rw [hpp]
      dsimp only [collarQ2]
      rw [hpp, hq2z_p, his]
      field_simp [h4Ω_ne]; ring
    -- `J.w2 p = w2_init p`:
    obtain ⟨_, _, hdeg2_11, _, _, _, _, _, _, _, hF3_4⟩ := contDiffOn_collarStep3 hS hw1
    have hdeg2_H : ∀ q ∈ cylH4 v_lo v_hi, q 0 = 0 → collarPhiDeg2 hS w1_init q = Φ₀ q :=
      fun q hq hq0 => by simp [collarPhiDeg2, hdeg1_H q hq hq0, hq0]
    have hp2_01_8 := contDiffOn_pderiv0_two_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd
      hS.Φ₀_maps (hdeg2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
      hdeg2_H 0 1
    have hcd_p : ∀ {m : ℕ} {g : Vec4 → ℝ},
        ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
        ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
      hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
    have hle8 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    have hle11 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    have hw1_sl := hcd_p ((hw1.of_le hle11).comp (contDiff_collarInitSlice4 v₀).contDiffOn
      (mapsTo_collarInitSlice4 hS.v₀_mem))
    have hw2_sl := hcd_p (hw2.comp (contDiff_collarInitSlice4 v₀).contDiffOn
      (mapsTo_collarInitSlice4 hS.v₀_mem))
    have hΩ_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun u => collarOmega0 v₀ κ (projH4 u)) (cylH4 v_lo v_hi) :=
      hcd_p (contDiff_collarOmega0 v₀ κ).contDiffOn
    have hq3_init_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (collarQ3Init hS w1_init w2_init) (cylH4 v_lo v_hi) :=
      (((contDiffOn_const (c := (-4 : ℝ))).mul (hΩ_4.pow 2)).mul
        (((contDiffOn_const (c := (2 : ℝ))).mul (hw1_sl.pow 2)).add hw2_sl)).sub
        (hp2_01_8.of_le hle8)
    have hq3_p : collarQ3 hS hw1 w2_init p = collarQ3Init hS w1_init w2_init p :=
      (solveConstKappaVODE_spec hS.v₀_mem κ hF3_4 hq3_init_4).2.2.1 p hp hp0 hp1
    have hw2_val : J.w2 p = w2_init p := by
      have hw1_eq' : collarW1 hS w1_init p = w1_init p := hw1_val
      change collarW2 hS hw1 w2_init p = w2_init p
      dsimp only [collarW2]
      rw [hpp, hq3_p, hw1_eq']
      dsimp only [collarQ3Init]
      rw [hpp, his]
      field_simp [h4Ω_ne]; ring
    exact ⟨hw1_val, hw2_val⟩
  · -- Zero-derivative algebraic `w1_init` shift of `(h22, h23, h33)` along `{p 0 = 0}`:
    intro p hp hp0
    have hpp : projH4 p = p := projH4_eq_self hp0
    let Ω₀ := collarOmega0 v₀ κ
    let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀
    let f_w1 : Vec4 → ℝ := fun u => 2 * w1_init (collarInitSlice4 v₀ u)
    let W_sh : Vec4 → Vec4 := fun u => (f_w1 u) • Φ₁ u
    let Ψ₁ := collarPhiDeg2 hS (fun _ => 0)
    let Ψ₂ := collarPhiDeg2 hS w1_init
    have hΨ₂_eq : Ψ₂ = fun w => Ψ₁ w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W_sh (projH4 w) := by
      ext w α
      dsimp only [Ψ₂, Ψ₁, collarPhiDeg2, collarPhi2, collarQ2, W_sh, f_w1, Φ₁, Ω₀]
      simp only [projH4_idem, collarInitSlice4_projH4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hΩw : collarOmega0 v₀ κ (projH4 w) ≠ 0 := (collarOmega0_pos v₀ κ _).ne'
      have h2Ω : 2 * (collarOmega0 v₀ κ (projH4 w)) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩw)
      field_simp [hΩw, h2Ω]; ring
    have h3_le11 : (3 : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      change (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
      exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    have hΨ₁_cd3 : ContDiffOn ℝ 3 Ψ₁ (cylH4 v_lo v_hi) :=
      (contDiffOn_collarStep3 (r := 0) hS contDiffOn_const).2.2.1.of_le (by norm_num)
    have hΨ₂_cd3 : ContDiffOn ℝ 3 Ψ₂ (cylH4 v_lo v_hi) :=
      (contDiffOn_collarStep3 hS hw1).2.2.1.of_le h3_le11
    have hΦ₁_cd3 : ContDiffOn ℝ 3 Φ₁ (cylH4 v_lo v_hi) :=
      contDiffOn_nullSlicePhi1 3 (hS.gK_cd 3) hS.Φ₀_proj (hS.Φ₀_cd 4) hS.Φ₀_maps
        (contDiff_collarOmega0 v₀ κ).contDiffOn
        (fun u _ => (collarOmega0_pos v₀ κ u).ne')
        (fun u hu => (hS.det0_pos u hu).ne')
        (fun u hu => (hS.cr_pos u hu).ne')
    have hf_cd3 : ContDiffOn ℝ 3 f_w1 (cylH4 v_lo v_hi) :=
      contDiffOn_const.mul
        ((hw1.of_le h3_le11).comp
          (contDiff_collarInitSlice4 v₀).contDiffOn (mapsTo_collarInitSlice4 hS.v₀_mem))
    have hW_cd3 : ContDiffOn ℝ 3 W_sh (cylH4 v_lo v_hi) := hf_cd3.smul hΦ₁_cd3
    let S := {w ∈ cylH4 v_lo v_hi | Ψ₁ w ∈ U_K} ∩ {w ∈ cylH4 v_lo v_hi | Ψ₂ w ∈ U_K}
    have hS_open : IsOpen S :=
      (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hΨ₁_cd3.continuousOn).inter
        (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hΨ₂_cd3.continuousOn)
    have hΨ₁_p : Ψ₁ p = Φ₀ p := by simp [Ψ₁, collarPhiDeg2, collarPhiDeg1, hp0, hpp]
    have hΨ₂_p : Ψ₂ p = Φ₀ p := by simp [Ψ₂, collarPhiDeg2, collarPhiDeg1, hp0, hpp]
    have hp_S : p ∈ S := ⟨⟨hp, hΨ₁_p ▸ hS.Φ₀_maps hp⟩, ⟨hp, hΨ₂_p ▸ hS.Φ₀_maps hp⟩⟩
    -- First derivatives of `collarPhiDeg1` and `Ψ₁` at `p`:
    obtain ⟨hp_deg1_0, hp_deg1_j, _, _⟩ := pullback_deg1_on_H (v₀ := v₀) (κ := κ)
      hS.isOpen_UK (fun α β => hS.gK_cd 2 α β) hS.gK_symm hS.gK_det hS.Φ₀_proj
      (hS.Φ₀_cd 3) hS.Φ₀_maps hS.null_11 hS.null_12 hS.null_13
      (fun u hu => (hS.det0_pos u hu).ne') (fun u hu => (hS.cr_pos u hu).ne') hS.covAccel hp hp0
    let S₁ := {w ∈ cylH4 v_lo v_hi | collarPhiDeg1 v₀ κ g_K Φ₀ w ∈ U_K} ∩
      {w ∈ cylH4 v_lo v_hi | Ψ₁ w ∈ U_K}
    have hS₁_open : IsOpen S₁ :=
      (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK
        (contDiffOn_collarBase2 hS 1).1.continuousOn).inter
        (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hΨ₁_cd3.continuousOn)
    have hp_S₁ : p ∈ S₁ :=
      ⟨⟨hp, (hdeg1_H p hp hp0) ▸ hS.Φ₀_maps hp⟩, ⟨hp, hΨ₁_p ▸ hS.Φ₀_maps hp⟩⟩
    obtain ⟨_, hpΨ₁_0, hpΨ₁_j, _, _, _, _, _⟩ :=
      pullback_add_half_u_sq hS₁_open (fun _ hw => hw.1.1) hS.isOpen_UK hS.convex_UK
        (fun α β => hS.gK_cd 2 α β) hS.gK_symm
        ((contDiffOn_collarBase2 hS 3).1.mono fun _ hw => hw.1.1)
        ((contDiffOn_collarStep3 (r := 0) hS contDiffOn_const).2.1.of_le (by norm_num))
        (fun _ hw => hw.1.2) (fun _ hw => hw.2.2) hp_S₁ hp0
        (hdeg1_H p hp hp0) hp_deg1_0 hp_deg1_j
    have htab := pullback_add_half_u_sq hS_open (fun _ hw => hw.1.1) hS.isOpen_UK hS.convex_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm
      (hΨ₁_cd3.mono fun _ hw => hw.1.1) hW_cd3
      (fun _ hw => hw.1.2) (fun w hw => by rw [← hΨ₂_eq]; exact hw.2.2)
      hp_S hp0 hΨ₁_p hpΨ₁_0 hpΨ₁_j
    have hh2_tab := htab.2.2.2.2.2.2.2
    rw [← hΨ₂_eq] at hh2_tab
    -- Prove that for any `i, j ∈ {2, 3}`, the perturbation equals `f_w1 p * collarK_{ij} p`:
    obtain ⟨_, _, hΦ02, hΦ03⟩ := nullSlicePhi1_pairings
      (by rw [hpp]; exact hS.gK_symm _ (hS.Φ₀_maps hp))
      (collarOmega0_pos v₀ κ _).ne'
      (hS.null_11 p hp) (hS.null_12 p hp) (hS.null_13 p hp)
      (hS.det0_pos p hp).ne' (hS.cr_pos p hp).ne'
    have hsym_p : (g_K (Φ₀ (projH4 p))).IsSymm := by
      rw [hpp]; exact hS.gK_symm _ (hS.Φ₀_maps hp)
    have hΦ_orth : ∀ k : Fin 4, (k = 2 ∨ k = 3) →
        slicePair4 g_K Φ₀ p (Φ₁ p) (sliceTangentVec4 Φ₀ k p) = 0 ∧
        slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ k p) (Φ₁ p) = 0 := by
      intro k hk
      rcases hk with rfl | rfl
      · exact ⟨hΦ02, (slicePair4_symm hsym_p _ _).trans hΦ02⟩
      · exact ⟨hΦ03, (slicePair4_symm hsym_p _ _).trans hΦ03⟩
    have hdf_at : DifferentiableAt ℝ f_w1 p :=
      ((hf_cd3.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hdΦ₁_at : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => Φ₁ u α) p := fun α =>
      (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ₁_cd3.of_le (by norm_num))).contDiffAt
        (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hpW : ∀ (k : Fin 4) (α : Fin 4),
        pderiv4 k (fun u => W_sh u α) p =
          pderiv4 k f_w1 p * Φ₁ p α + f_w1 p * pderiv4 k (fun u => Φ₁ u α) p := fun k α =>
      pderiv4_mul (f₁ := f_w1) (f₂ := fun u => Φ₁ u α) hdf_at (hdΦ₁_at α) k
    -- Also evaluate `pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j) p`:
    have hk_eval : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j) p =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) +
          (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => Φ₁ u β) p)) := by
      intro i j hi hj
      let Φ_d1 := collarPhiDeg1 v₀ κ g_K Φ₀
      have hΦd1_p : Φ_d1 p = Φ₀ p := hdeg1_H p hp hp0
      have hΦd1_cd2 : ContDiffOn ℝ 2 Φ_d1 (cylH4 v_lo v_hi) := (contDiffOn_collarBase2 hS 2).1
      have hd_Φd1 : DifferentiableAt ℝ Φ_d1 p :=
        ((hΦd1_cd2.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
      have hp_d1_k : ∀ w ∈ cylH4 v_lo v_hi, ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
          pderiv4 k (fun z => Φ_d1 z α) w =
            sliceTangentVec4 Φ₀ k (projH4 w) α +
              (w 0) * pderiv4 k (fun u => Φ₁ u α) (projH4 w) := by
        intro w hw k hk α
        have hd0_α : DifferentiableAt ℝ (fun u => Φ₀ u α) (projH4 w) :=
          (((coordCLM4 α).contDiff.comp_contDiffOn (hS.Φ₀_cd 1)).contDiffAt
            (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero
        have hd1_α : DifferentiableAt ℝ (fun u => Φ₁ u α) (projH4 w) :=
          (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ₁_cd3.of_le (by norm_num))).contDiffAt
            (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero
        have hterm_u : (fun z : Vec4 => (z 0) * Φ₁ (projH4 z) α) =
            fun z => (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α := by ext z; ring
        change pderiv4 k (fun z => Φ₀ (projH4 z) α + (z 0) * Φ₁ (projH4 z) α) w = _
        rw [pderiv4_add (f₁ := fun z => Φ₀ (projH4 z) α)
            (f₂ := fun z => (z 0) * Φ₁ (projH4 z) α)
            (hd0_α.comp w projH4CLM.differentiableAt)
            ((differentiableAt_coord4 0 w).mul (hd1_α.comp w projH4CLM.differentiableAt)) k,
          pderiv4_comp_projH4_ne_zero hd0_α hk, hterm_u,
          (pderiv4_u_pow_mul_projH4 (c := 1) (m := 1) le_rfl
            (hΦ₁_cd3.of_le (by norm_num)) hw α).2 k hk]
        simp [sliceTangentVec4]
      have hev_ij : (fun w => pullbackSym2_4 Φ_d1 g_K w i j) =ᶠ[𝓝 p]
          fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ_d1 w) α β *
              (sliceTangentVec4 Φ₀ i (projH4 w) α +
                (w 0) * pderiv4 i (fun u => Φ₁ u α) (projH4 w)) *
              (sliceTangentVec4 Φ₀ j (projH4 w) β +
                (w 0) * pderiv4 j (fun u => Φ₁ u β) (projH4 w)) := by
        filter_upwards [hopen.mem_nhds hp] with w hw
        rw [pullbackSym2_4_apply]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hp_d1_k w hw i hi α, hp_d1_k w hw j hj β]
      rw [pderiv4_eq_of_eventuallyEq hev_ij 0]
      have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun w => g_K (Φ_d1 w) α β) p := fun α β =>
        ((hS.gK_cd 1 α β).contDiffAt
          (hS.isOpen_UK.mem_nhds (by rw [hΦd1_p]; exact hS.Φ₀_maps hp))).differentiableAt
          one_ne_zero |>.comp p hd_Φd1
      have hp_g : ∀ α β : Fin 4,
          pderiv4 0 (fun w => g_K (Φ_d1 w) α β) p =
            ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ := fun α β => by
        have hd_gK : DifferentiableAt ℝ (fun z => g_K z α β) (Φ_d1 p) :=
          ((hS.gK_cd 1 α β).contDiffAt
            (hS.isOpen_UK.mem_nhds (by rw [hΦd1_p]; exact hS.Φ₀_maps hp))).differentiableAt
            one_ne_zero
        rw [pderiv4_comp_vec4 hd_gK hd_Φd1 0, hΦd1_p]
        refine Finset.sum_congr rfl fun μ _ => by
          dsimp only [jacobianMat4]
          have hμ : pderiv4 0 (fun z => Φ_d1 z μ) p = Φ₁ p μ := hp_deg1_0 μ
          rw [hμ, mul_comm]
      let Bi : Fin 4 → Vec4 → ℝ := fun α w =>
        sliceTangentVec4 Φ₀ i (projH4 w) α + (w 0) * pderiv4 i (fun u => Φ₁ u α) (projH4 w)
      let Bj : Fin 4 → Vec4 → ℝ := fun β w =>
        sliceTangentVec4 Φ₀ j (projH4 w) β + (w 0) * pderiv4 j (fun u => Φ₁ u β) (projH4 w)
      have hd_Bk : ∀ (k : Fin 4) (α : Fin 4),
          DifferentiableAt ℝ
            (fun w => sliceTangentVec4 Φ₀ k (projH4 w) α +
              (w 0) * pderiv4 k (fun u => Φ₁ u α) (projH4 w)) p ∧
          pderiv4 0 (fun w => sliceTangentVec4 Φ₀ k (projH4 w) α +
              (w 0) * pderiv4 k (fun u => Φ₁ u α) (projH4 w)) p =
            pderiv4 k (fun u => Φ₁ u α) p := fun k α => by
        have hV_cd1 := contDiffOn_sliceTangentVec4 (hS.Φ₀_cd 2) k
        have h1 : DifferentiableAt ℝ (fun w => sliceTangentVec4 Φ₀ k (projH4 w) α) p :=
          (((coordCLM4 α).contDiff.comp_contDiffOn hV_cd1).contDiffAt
            (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt one_ne_zero |>.comp
            p projH4CLM.differentiableAt
        have hΦ₁α_cd2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun x => Φ₁ x α)
            (cylH4 v_lo v_hi) :=
          (coordCLM4 α).contDiff.comp_contDiffOn (hΦ₁_cd3.of_le (by norm_num))
        have hpΦ₁_cd1 := contDiffOn_pderiv4_of_open 1 k hopen hΦ₁α_cd2
        have h2 : DifferentiableAt ℝ (fun w => pderiv4 k (fun u => Φ₁ u α) (projH4 w)) p :=
          ((hpΦ₁_cd1.contDiffAt (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt
            one_ne_zero).comp p projH4CLM.differentiableAt
        refine ⟨h1.add ((differentiableAt_coord4 0 p).mul h2), ?_⟩
        rw [pderiv4_add (f₁ := fun w => sliceTangentVec4 Φ₀ k (projH4 w) α)
            (f₂ := fun w => (w 0) * pderiv4 k (fun u => Φ₁ u α) (projH4 w))
            h1 ((differentiableAt_coord4 0 p).mul h2) 0,
          pderiv4_comp_projH4_zero (fun u => sliceTangentVec4 Φ₀ k u α) p, zero_add,
          pderiv4_mul (f₁ := fun w : Vec4 => w 0)
            (f₂ := fun w => pderiv4 k (fun u => Φ₁ u α) (projH4 w))
            (differentiableAt_coord4 0 p) h2 0,
          pderiv4_comp_projH4_zero (fun u => pderiv4 k (fun x => Φ₁ x α) u) p,
          pderiv4_coord 0 0 p]
        simp [hp0, hpp]
      change pderiv4 0 (fun w => ∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ_d1 w) α β * Bi α w * Bj β w) p = _
      rw [pderiv4_sum Finset.univ
        (f := fun α w => ∑ β : Fin 4, g_K (Φ_d1 w) α β * Bi α w * Bj β w)
        (fun α _ => DifferentiableAt.fun_sum fun β _ =>
          (((hd_g α β).mul (hd_Bk i α).1).mul (hd_Bk j β).1)) 0]
      have heach : ∀ α : Fin 4,
          pderiv4 0 (fun w => ∑ β : Fin 4, g_K (Φ_d1 w) α β * Bi α w * Bj β w) p =
            ∑ β : Fin 4,
              ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ) *
                sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β +
               g_K (Φ₀ p) α β *
                (pderiv4 i (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ j p β +
                 sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => Φ₁ u β) p)) := by
        intro α
        rw [pderiv4_sum Finset.univ
          (f := fun β w => g_K (Φ_d1 w) α β * Bi α w * Bj β w)
          (fun β _ => (((hd_g α β).mul (hd_Bk i α).1).mul (hd_Bk j β).1)) 0]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hBi_p : Bi α p = sliceTangentVec4 Φ₀ i p α := by simp [Bi, hp0, hpp]
        have hBj_p : Bj β p = sliceTangentVec4 Φ₀ j p β := by simp [Bj, hp0, hpp]
        rw [pderiv4_mul (f₁ := fun w => g_K (Φ_d1 w) α β * Bi α w) (f₂ := Bj β)
            ((hd_g α β).mul (hd_Bk i α).1) (hd_Bk j β).1 0,
          pderiv4_mul (f₁ := fun w => g_K (Φ_d1 w) α β) (f₂ := Bi α)
            (hd_g α β) (hd_Bk i α).1 0,
          hp_g α β, (hd_Bk i α).2, (hd_Bk j β).2, hBi_p, hBj_p, hΦd1_p]
        ring
      simp_rw [heach]
      simp only [Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_mul]
      trans ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
            sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      · exact Finset.sum_comm
    -- Combine `hh2_tab`, `hpW`, `hΦ_orth`, and `hk_eval` for any `i, j ∈ {2, 3}`:
    have hshift_ij : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
        pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ₂ g_K w i j)) p =
          pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ₁ g_K w i j)) p +
            f_w1 p * pderiv4 0
              (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j) p := by
      intro i j hi hj
      have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
      have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
      rw [hh2_tab i j hi0 hj0, hk_eval i j hi0 hj0]
      congr 1
      have hterm1 :
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W_sh p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) =
          f_w1 p * (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by dsimp [W_sh]; ring
      have hterm2 :
          (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => W_sh u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => W_sh u β) p)) =
          pderiv4 i f_w1 p * slicePair4 g_K Φ₀ p (Φ₁ p) (sliceTangentVec4 Φ₀ j p) +
          pderiv4 j f_w1 p * slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ i p) (Φ₁ p) +
          f_w1 p * (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => Φ₁ u β) p)) := by
        simp_rw [hpW i, hpW j]
        unfold slicePair4 bilinForm4
        rw [hpp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp only [ ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [hterm1, hterm2, (hΦ_orth j hj).1, (hΦ_orth i hi).2]
      ring
    refine ⟨?_, ?_, ?_⟩
    · simpa [J, J₀, doubleNullCubicCollarJet4, collarH22, collarK22, Ψ₁, Ψ₂, f_w1, hpp] using
        hshift_ij 2 2 (Or.inl rfl) (Or.inl rfl)
    · simpa [J, J₀, doubleNullCubicCollarJet4, collarH23, collarK23, Ψ₁, Ψ₂, f_w1, hpp] using
        hshift_ij 2 3 (Or.inl rfl) (Or.inr rfl)
    · simpa [J, J₀, doubleNullCubicCollarJet4, collarH33, collarK33, Ψ₁, Ψ₂, f_w1, hpp] using
        hshift_ij 3 3 (Or.inr rfl) (Or.inr rfl)

/-- Pointwise cubic osculation theorem along `{p 0 = 0}`:
at every `p ∈ cylH4 v_lo v_hi` with `p 0 = 0`, `Φ = doubleNullCubicCollarPhi4 hS hw1 w2_init`
agrees with `Φ₀` and its null frame `(Φ₁, V₁, V₂, V₃)` to first order, has positive Jacobian
determinant, and `h_target = pullbackSym2_4 Φ g_K` agrees with `M = jetDoubleNullMetric4 J_end`
through `0, 1, 2` transverse `u`-derivatives of all 16 components PLUS the `3`rd `u`-derivative of
component `(1, 1)`. -/
theorem doubleNullCubicCollar_osculation_at {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi))
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0) :
    let Φ := doubleNullCubicCollarPhi4 hS hw1 w2_init
    let J := doubleNullCubicCollarJet4 hS hw1 w2_init
    let h_t := pullbackSym2_4 Φ g_K
    let M := jetDoubleNullMetric4 J
    Φ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Φ w α) p =
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Φ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    0 < (jacobianMat4 Φ p).det ∧
    (∀ i j : Fin 4, h_t p i j = M p i j) ∧
    (∀ i j : Fin 4, pderiv4 0 (fun w => h_t w i j) p = pderiv4 0 (fun w => M w i j) p) ∧
    (∀ i j : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h_t w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => M w i j)) p) ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h_t w 1 1))) p =
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => M w 1 1))) p := by
  intro Φ J h_t0 M0
  dsimp only [h_t0, M0]
  clear h_t0 M0
  let h_t : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := pullbackSym2_4 Φ g_K
  let M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := jetDoubleNullMetric4 J
  change Φ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Φ w α) p =
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Φ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    0 < (jacobianMat4 Φ p).det ∧
    (∀ i j : Fin 4, h_t p i j = M p i j) ∧
    (∀ i j : Fin 4, pderiv4 0 (fun w => h_t w i j) p = pderiv4 0 (fun w => M w i j) p) ∧
    (∀ i j : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h_t w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => M w i j)) p) ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h_t w 1 1))) p =
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => M w 1 1))) p
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  let Ω₀ := collarOmega0 v₀ κ
  let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀
  let Φ_d1 := collarPhiDeg1 v₀ κ g_K Φ₀
  let Φ_b2 := collarPhiBase2 v₀ κ g_K Φ₀
  let Φ_d2 := collarPhiDeg2 hS w1_init
  let Φ_b3 := collarPhiBase3 hS w1_init
  obtain ⟨hΦ_cd_r4, hJ_cd_r4, _⟩ := contDiffOn_doubleNullCubicCollar4 hS hw1 hw2
  have h4_le_r4 : (4 : WithTop ℕ∞) ≤ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h4_le_r8 : (4 : WithTop ℕ∞) ≤ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h4_le_r11 : (4 : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hΦ_cd4 : ContDiffOn ℝ 4 Φ (cylH4 v_lo v_hi) := hΦ_cd_r4.of_le h4_le_r4
  have hJ_cd3 : JetDataContDiffOn4 3 v_lo v_hi J := hJ_cd_r4.of_le (by omega)
  obtain ⟨hd1_cd4, h2orth_cd4, hb2_cd4, _⟩ := contDiffOn_collarBase2 hS 4
  obtain ⟨hq2_11, hΦ2_11, hd2_11, _, _, _, _, _, h3orth_8, hb3_8, hF3_4⟩ :=
    contDiffOn_collarStep3 hS hw1
  have hd2_cd4 : ContDiffOn ℝ 4 Φ_d2 (cylH4 v_lo v_hi) := hd2_11.of_le h4_le_r11
  have hb3_cd4 : ContDiffOn ℝ 4 Φ_b3 (cylH4 v_lo v_hi) := hb3_8.of_le h4_le_r8
  have h3orth_cd4 : ContDiffOn ℝ 4 (collarPhi3Orth hS w1_init) (cylH4 v_lo v_hi) :=
    h3orth_8.of_le h4_le_r8
  -- Common open neighborhood `S` around `p` where all 5 stage maps land in `U_K`:
  let S := (((({w ∈ cylH4 v_lo v_hi | Φ_d1 w ∈ U_K} ∩
      {w ∈ cylH4 v_lo v_hi | Φ_b2 w ∈ U_K}) ∩
      {w ∈ cylH4 v_lo v_hi | Φ_d2 w ∈ U_K}) ∩
      {w ∈ cylH4 v_lo v_hi | Φ_b3 w ∈ U_K}) ∩
      {w ∈ cylH4 v_lo v_hi | Φ w ∈ U_K})
  have hS_open : IsOpen S :=
    ((((isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hd1_cd4.continuousOn).inter
       (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hb2_cd4.continuousOn)).inter
       (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hd2_cd4.continuousOn)).inter
       (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hb3_cd4.continuousOn)).inter
       (isOpen_inter_preimage_of_continuousOn hopen hS.isOpen_UK hΦ_cd4.continuousOn)
  have hS_sub : S ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1.1.1.1
  have hd1_p : Φ_d1 p = Φ₀ p := by simp [Φ_d1, collarPhiDeg1, hp0, hpp]
  have hb2_p : Φ_b2 p = Φ₀ p := by
    dsimp only [Φ_b2, collarPhiBase2]; change Φ_d1 p + _ = _; simp [hd1_p, hp0]
  have hd2_p : Φ_d2 p = Φ₀ p := by
    dsimp only [Φ_d2, collarPhiDeg2]; change Φ_d1 p + _ = _; simp [hd1_p, hp0]
  have hb3_p : Φ_b3 p = Φ₀ p := by
    dsimp only [Φ_b3, collarPhiBase3]; change Φ_d2 p + _ = _; simp [hd2_p, hp0]
  have hΦ_p_eq : Φ p = Φ₀ p := by
    dsimp only [Φ, doubleNullCubicCollarPhi4]; change Φ_d2 p + _ = _; simp [hd2_p, hp0]
  have hΦ₀_p_mem : Φ₀ p ∈ U_K := hS.Φ₀_maps hp
  have hp_S : p ∈ S :=
    ⟨⟨⟨⟨⟨hp, hd1_p ▸ hΦ₀_p_mem⟩, ⟨hp, hb2_p ▸ hΦ₀_p_mem⟩⟩, ⟨hp, hd2_p ▸ hΦ₀_p_mem⟩⟩,
      ⟨hp, hb3_p ▸ hΦ₀_p_mem⟩⟩, ⟨hp, hΦ_p_eq ▸ hΦ₀_p_mem⟩⟩
  have hsym_p : (g_K (Φ₀ (projH4 p))).IsSymm := by
    rw [hpp]; exact hS.gK_symm _ hΦ₀_p_mem
  have hΩ_ne : ∀ u : Vec4, Ω₀ u ≠ 0 := fun u => (collarOmega0_pos v₀ κ u).ne'
  obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ := nullSlicePhi1_pairings hsym_p (hΩ_ne _)
    (hS.null_11 p hp) (hS.null_12 p hp) (hS.null_13 p hp)
    (hS.det0_pos p hp).ne' (hS.cr_pos p hp).ne'
  -- Step 0: `Φ_d1` on `H`
  have htab0 :=
    pullback_deg1_on_H (v₀ := v₀) (κ := κ) hS.isOpen_UK (fun α β => hS.gK_cd 2 α β)
      hS.gK_symm hS.gK_det hS.Φ₀_proj (hS.Φ₀_cd 3) hS.Φ₀_maps
      hS.null_11 hS.null_12 hS.null_13
      (fun u hu => (hS.det0_pos u hu).ne') (fun u hu => (hS.cr_pos u hu).ne')
      hS.covAccel hp hp0
  dsimp only at htab0
  have hΦ_d1_def :
      (fun w : Vec4 =>
        Φ₀ (projH4 w) +
          w 0 • nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) (projH4 w)) =
        Φ_d1 := rfl
  rw [hΦ_d1_def] at htab0
  obtain ⟨hp_d1_0, hp_d1_j, hd1_val, hp1_d1_11⟩ := htab0
  -- Step 1: `Φ_d1 → Φ_b2` (`+ (1/2) u² • Φ2_orth ∘ projH4`)
  have htab1 :=
    pullback_add_half_u_sq hS_open hS_sub hS.isOpen_UK hS.convex_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm
      ((hd1_cd4.of_le (by norm_num)).mono hS_sub)
      (h2orth_cd4.of_le (by norm_num))
      (fun _ hw => hw.1.1.1.1.2) (fun _ hw => hw.1.1.1.2.2)
      hp_S hp0 hd1_p hp_d1_0 hp_d1_j
  dsimp only at htab1
  have hΦ_b2_def :
      (fun w => collarPhiDeg1 v₀ κ g_K Φ₀ w +
        ((1 / 2 : ℝ) * (w 0) ^ 2) • collarPhi2Orth v₀ κ g_K Φ₀ (projH4 w)) = Φ_b2 := rfl
  rw [hΦ_b2_def, show collarPhiDeg1 v₀ κ g_K Φ₀ = Φ_d1 from rfl] at htab1
  obtain ⟨_, hp_b2_0, hp_b2_j, hb2_eq_d1, hp1_b2_ij, hp1_b2_00, hp1_b2_0j, _⟩ := htab1
  obtain ⟨h2o_0, h2o_1, h2o_2, h2o_3⟩ :=
    gramSolve4_pairings hsym_p (hΩ_ne _)
      (hS.null_11 p hp) (hS.null_12 p hp) (hS.null_13 p hp)
      (hS.det0_pos p hp).ne' (hS.cr_pos p hp).ne'
      (-(1 / 2 : ℝ) * pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 0) p)
      0
      (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 2) p)
      (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 3) p)
  have h2orth_def : collarPhi2Orth v₀ κ g_K Φ₀ p =
      gramSolve4 g_K Φ₀ Ω₀ p
        (-(1 / 2 : ℝ) * pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 0) p)
        0
        (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 2) p)
        (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 3) p) := by
    simp [collarPhi2Orth, hpp, Φ_d1, Ω₀]
  -- Step 2: `Φ_b2 → Φ_d2` (`+ (1/2) u² • W₂ ∘ projH4`, where `W₂ u = (-q₂ u / (2 Ω₀ u²)) • Φ₁ u`)
  let W₂ : Vec4 → Vec4 := fun u =>
    (-collarQ2 hS w1_init u / (2 * (Ω₀ (projH4 u)) ^ 2)) • Φ₁ u
  have hΦ_d2_split : Φ_d2 = fun w => Φ_b2 w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W₂ (projH4 w) := by
    ext w α
    dsimp only [Φ_d2, Φ_b2, collarPhiDeg2, collarPhiBase2, collarPhi2, W₂, Φ₁, Ω₀]
    simp only [projH4_idem, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hΦ₁_cd4 : ContDiffOn ℝ 4 Φ₁ (cylH4 v_lo v_hi) :=
    contDiffOn_nullSlicePhi1 4 (hS.gK_cd 4) hS.Φ₀_proj (hS.Φ₀_cd 5) hS.Φ₀_maps
      (contDiff_collarOmega0 v₀ κ).contDiffOn (fun u _ => hΩ_ne u)
      (fun u hu => (hS.det0_pos u hu).ne') (fun u hu => (hS.cr_pos u hu).ne')
  have hW₂_cd3 : ContDiffOn ℝ 3 W₂ (cylH4 v_lo v_hi) := by
    have hq2_3 : ContDiffOn ℝ 3 (collarQ2 hS w1_init) (cylH4 v_lo v_hi) :=
      hq2_11.of_le ((by norm_num : (3 : WithTop ℕ∞) ≤ 4).trans h4_le_r11)
    have hΩp_3 : ContDiffOn ℝ 3 (fun u => Ω₀ (projH4 u)) (cylH4 v_lo v_hi) :=
      (contDiff_collarOmega0 v₀ κ).contDiffOn.comp contDiff_projH4.contDiffOn
        fun _ hu => projH4_mem_cylH4.mpr hu
    exact (hq2_3.neg.div (contDiffOn_const.mul (hΩp_3.pow 2))
      (fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ_ne _)))).smul
      (hΦ₁_cd4.of_le (by norm_num))
  have htab2 := pullback_add_half_u_sq hS_open hS_sub hS.isOpen_UK hS.convex_UK
    (fun α β => hS.gK_cd 2 α β) hS.gK_symm
    ((hb2_cd4.of_le (by norm_num)).mono hS_sub) hW₂_cd3
    (fun _ hw => hw.1.1.1.2.2) (fun w hw => by rw [← hΦ_d2_split]; exact hw.1.1.2.2)
    hp_S hp0 hb2_p hp_b2_0 hp_b2_j
  dsimp only at htab2
  have hΦ_d2_split' :
      (fun w => collarPhiBase2 v₀ κ g_K Φ₀ w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W₂ (projH4 w)) =
        Φ_d2 := hΦ_d2_split.symm
  rw [hΦ_d2_split', show collarPhiBase2 v₀ κ g_K Φ₀ = Φ_b2 from rfl] at htab2
  obtain ⟨_, hp_d2_0, hp_d2_j, hd2_eq_b2, hp1_d2_ij, hp1_d2_00, hp1_d2_0j, hp2_d2_ij⟩ := htab2
  have hΦ_d2_pt : ∀ w, Φ_b2 w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W₂ (projH4 w) = Φ_d2 w :=
    fun w => (congr_fun hΦ_d2_split w).symm
  simp_rw [hΦ_d2_pt] at hp_d2_0 hp_d2_j
  have hW₂_pair :
      slicePair4 g_K Φ₀ p (W₂ p) (Φ₁ p) = 0 ∧
      slicePair4 g_K Φ₀ p (W₂ p) (sliceTangentVec4 Φ₀ 1 p) = collarQ2 hS w1_init p ∧
      slicePair4 g_K Φ₀ p (W₂ p) (sliceTangentVec4 Φ₀ 2 p) = 0 ∧
      slicePair4 g_K Φ₀ p (W₂ p) (sliceTangentVec4 Φ₀ 3 p) = 0 := by
    have hΩp : Ω₀ p ≠ 0 := hΩ_ne p
    have h2Ωp : 2 * (Ω₀ p) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [W₂]; rw [slicePair4_smul_left, hΦ00, mul_zero]
    · dsimp [W₂]; rw [slicePair4_smul_left, hΦ01, hpp]; field_simp [hΩp, h2Ωp]
    · dsimp [W₂]; rw [slicePair4_smul_left, hΦ02, mul_zero]
    · dsimp [W₂]; rw [slicePair4_smul_left, hΦ03, mul_zero]
  -- Evaluate `∂₀² (h_d2)_{11}(p)` via `covAccel1_pairing_identity4` + `q₂` ODE:
  have hp2_d2_11 :
      pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 1 1)) p =
        2 * (J.g22 p * (J.b12 p) ^ 2 + 2 * J.g23 p * J.b12 p * J.b13 p +
          J.g33 p * (J.b13 p) ^ 2) := by
    have h11_step := hp2_d2_ij 1 1 (by decide) (by decide)
    have hsym_Φp : (g_K (Φ₀ p)).IsSymm := hS.gK_symm _ hΦ₀_p_mem
    have hsw :
        (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β *
            (pderiv4 1 (fun u => W₂ u α) p * sliceTangentVec4 Φ₀ 1 p β +
             sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => W₂ u β) p)) =
        2 * (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β * pderiv4 1 (fun u => W₂ u α) p * sliceTangentVec4 Φ₀ 1 p β) := by
      have h1 : (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => W₂ u β) p) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * pderiv4 1 (fun u => W₂ u α) p * sliceTangentVec4 Φ₀ 1 p β := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hsym_Φp.apply β α]; ring
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]; rw [h1]; ring
    rw [hsw] at h11_step
    have hcov := covAccel1_pairing_identity4 (κ := κ) hS.isOpen_UK
      (fun α β => hS.gK_cd 1 α β) hS.gK_symm hS.gK_det hS.Φ₀_proj (hS.Φ₀_cd 2) hS.Φ₀_maps
      (hW₂_cd3.of_le (by norm_num)) hp hp0 (hS.covAccel p hp hp0)
    dsimp only at hcov
    rw [hcov] at h11_step
    -- On `cylH4 v_lo v_hi`, `⟨W₂ u, V₁ u⟩ = collarQ2 hS w1_init u`:
    have hfW₂_ev : (fun u => slicePair4 g_K Φ₀ u (W₂ u) (sliceTangentVec4 Φ₀ 1 u)) =ᶠ[𝓝 p]
        collarQ2 hS w1_init := by
      filter_upwards [hopen.mem_nhds hp] with u hu
      have h01_u := (nullSlicePhi1_pairings
        (hS.gK_symm _ (hS.Φ₀_maps (projH4_mem_cylH4.mpr hu))) (hΩ_ne _)
        (hS.null_11 u hu) (hS.null_12 u hu) (hS.null_13 u hu)
        (hS.det0_pos u hu).ne' (hS.cr_pos u hu).ne').2.1
      have hΩu : Ω₀ (projH4 u) ≠ 0 := hΩ_ne _
      have h2Ωu : 2 * (Ω₀ (projH4 u)) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩu)
      have hqp : collarQ2 hS w1_init (projH4 u) = collarQ2 hS w1_init u := by
        simp [collarQ2]
      dsimp [W₂]; rw [slicePair4_smul_left, h01_u]
      field_simp [hΩu, h2Ωu]
    have hfW₂_p : slicePair4 g_K Φ₀ p (W₂ p) (sliceTangentVec4 Φ₀ 1 p) =
        collarQ2 hS w1_init p := hW₂_pair.2.1
    rw [pderiv4_eq_of_eventuallyEq hfW₂_ev 1, hfW₂_p] at h11_step
    -- Compute `pderiv4 1 (collarQ2 hS w1_init) p - κ * collarQ2 hS w1_init p = collarF2 p`:
    have hp1_01_cd := contDiffOn_pderiv0_pullback_projH4 2 hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      hd1_cd4 (fun q _ hq0 => by simp [collarPhiDeg1, hq0, projH4_eq_self hq0]) 0 1
    have hq2z_spec := solveConstKappaVODE_spec (s := 2) hS.v₀_mem κ
      (contDiffOn_collarBase2 hS 2).2.2.2 hp1_01_cd.neg
    have hq2z_cd1 : ContDiffOn ℝ 1 (collarQ2Zero hS) (cylH4 v_lo v_hi) :=
      hq2z_spec.1.of_le (by norm_num)
    have hq2z_proj : ∀ u, collarQ2Zero hS (projH4 u) = collarQ2Zero hS u := hq2z_spec.2.1
    have hq2z_ode : pderiv4 1 (collarQ2Zero hS) p =
        κ * collarQ2Zero hS p + collarF2 v₀ κ g_K Φ₀ p :=
      hq2z_spec.2.2.2 (by omega) p hp hp0
    have hq2_fn : collarQ2 hS w1_init = fun u =>
        collarQ2Zero hS u -
          4 * Real.exp (κ * (u 1 - v₀)) * w1_init (collarInitSlice4 v₀ u) := by
      ext u
      have hsq_e : (collarOmega0 v₀ κ (projH4 u)) ^ 2 = Real.exp (κ * (u 1 - v₀)) := by
        dsimp [collarOmega0]; rw [projH4_one, sq, ← Real.exp_add]; congr 1; ring
      dsimp [collarQ2]
      rw [hq2z_proj u, hsq_e, collarInitSlice4_projH4]
    have hd_q2z : DifferentiableAt ℝ (collarQ2Zero hS) p :=
      (hq2z_cd1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hd_exp : DifferentiableAt ℝ (fun u : Vec4 => 4 * Real.exp (κ * (u 1 - v₀))) p :=
      (differentiableAt_const (4 : ℝ)).mul
        (Real.differentiable_exp.differentiableAt.comp p
          ((differentiableAt_const κ).mul
            ((differentiableAt_coord4 1 p).sub (differentiableAt_const v₀))))
    have hp_exp : pderiv4 1 (fun u : Vec4 => 4 * Real.exp (κ * (u 1 - v₀))) p =
        κ * (4 * Real.exp (κ * (p 1 - v₀))) := by
      refine pderiv4_eq_of_hasDerivAt hd_exp ?_
      have hfn : (fun t : ℝ => 4 * Real.exp (κ * ((p + t • basisVec4 1) 1 - v₀))) =
          fun t : ℝ => 4 * Real.exp (κ * (p 1 - v₀ + id t)) := by
        ext t; congr 1; congr 1
        have hb1 : (p + t • basisVec4 1) 1 = p 1 + t := by simp [basisVec4_apply]
        rw [hb1]; dsimp [id]; ring
      rw [hfn]
      exact (HasDerivAt.const_mul (4 : ℝ)
        (HasDerivAt.exp (((hasDerivAt_id (0 : ℝ)).const_add (p 1 - v₀)).const_mul κ))).congr_deriv
        (by dsimp [id]; rw [add_zero]; ring)
    have hw1_cd1 : ContDiffOn ℝ 1 (fun u => w1_init (collarInitSlice4 v₀ u))
        (cylH4 v_lo v_hi) :=
      (hw1.of_le ((by norm_num : (1 : WithTop ℕ∞) ≤ 4).trans h4_le_r11)).comp
        (contDiff_collarInitSlice4 v₀).contDiffOn (mapsTo_collarInitSlice4 hS.v₀_mem)
    have hd_w1s : DifferentiableAt ℝ (fun u => w1_init (collarInitSlice4 v₀ u)) p :=
      (hw1_cd1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hp_w1s : pderiv4 1 (fun u => w1_init (collarInitSlice4 v₀ u)) p = 0 := by
      refine pderiv4_eq_of_hasDerivAt hd_w1s ?_
      have hfn : (fun t : ℝ => w1_init (collarInitSlice4 v₀ (p + t • basisVec4 1))) =
          fun _ => w1_init (collarInitSlice4 v₀ p) := by
        ext t; congr 1; ext i; fin_cases i <;> simp [collarInitSlice4, basisVec4_apply]
      rw [hfn]; exact hasDerivAt_const 0 _
    have hp_q2 : pderiv4 1 (collarQ2 hS w1_init) p - κ * collarQ2 hS w1_init p =
        collarF2 v₀ κ g_K Φ₀ p := by
      rw [hq2_fn,
        pderiv4_sub (f₁ := collarQ2Zero hS)
          (f₂ := fun u => 4 * Real.exp (κ * (u 1 - v₀)) * w1_init (collarInitSlice4 v₀ u))
          hd_q2z (hd_exp.mul hd_w1s) 1,
        pderiv4_mul (f₁ := fun u : Vec4 => 4 * Real.exp (κ * (u 1 - v₀)))
          (f₂ := fun u => w1_init (collarInitSlice4 v₀ u)) hd_exp hd_w1s 1,
        hq2z_ode, hp_exp, hp_w1s]
      ring
    rw [hp_q2] at h11_step
    dsimp only [collarF2, J, doubleNullCubicCollarJet4] at h11_step ⊢
    rw [hpp] at h11_step
    linarith
  -- Step 3: `Φ_d2 → Φ_b3` (`+ (1/6) u³ • Φ3_orth ∘ projH4`)
  have htab3 :=
    pullback_add_sixth_u_cube hS_open hS_sub hS.isOpen_UK hS.convex_UK
      (fun α β => hS.gK_cd 3 α β) hS.gK_symm
      (hd2_cd4.mono hS_sub) h3orth_cd4
      (fun _ hw => hw.1.1.2.2) (fun _ hw => hw.1.2.2)
      hp_S hp0 hd2_p hp_d2_0 hp_d2_j
  dsimp only at htab3
  have hΦ_b3_def :
      (fun w => Φ_d2 w + ((1 / 6 : ℝ) * (w 0) ^ 3) • collarPhi3Orth hS w1_init (projH4 w)) =
        Φ_b3 := rfl
  rw [hΦ_b3_def] at htab3
  obtain ⟨_, hp_b3_0, hp_b3_j, hb3_eq_d2, hp1_b3_eq_d2, hp2_b3_ij, hp2_b3_00, hp2_b3_0j, _⟩ :=
    htab3
  obtain ⟨h3o_0, h3o_1, h3o_2, h3o_3⟩ :=
    gramSolve4_pairings hsym_p (hΩ_ne _)
      (hS.null_11 p hp) (hS.null_12 p hp) (hS.null_13 p hp)
      (hS.det0_pos p hp).ne' (hS.cr_pos p hp).ne'
      (-(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 0)) p)
      0
      (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 2)) p)
      (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 3)) p)
  have h3orth_def : collarPhi3Orth hS w1_init p =
      gramSolve4 g_K Φ₀ Ω₀ p
        (-(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 0)) p)
        0
        (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 2)) p)
        (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 3)) p) := by
    simp [collarPhi3Orth, hpp, Φ_d2, Ω₀]
  -- Step 4: `Φ_b3 → Φ` (`+ (1/6) u³ • W₃ ∘ projH4`, where `W₃ u = (-q₃ u / (2 Ω₀ u²)) • Φ₁ u`)
  let W₃ : Vec4 → Vec4 := fun u =>
    (-collarQ3 hS hw1 w2_init u / (2 * (Ω₀ (projH4 u)) ^ 2)) • Φ₁ u
  have hΦ_split : Φ = fun w => Φ_b3 w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W₃ (projH4 w) := by
    ext w α
    dsimp only [Φ, Φ_b3, doubleNullCubicCollarPhi4, collarPhiBase3, collarPhi3, W₃, Φ₁, Ω₀]
    simp only [projH4_idem, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hp2_01_8 := contDiffOn_pderiv0_two_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd
    hS.Φ₀_maps (hd2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
    (fun q _ hq0 => by simp [collarPhiDeg2, collarPhiDeg1, hq0, projH4_eq_self hq0]) 0 1
  have hle8 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hle11 : (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hcd_p4 : ∀ {g : Vec4 → ℝ},
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) :=
    fun hg => hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hq3_init_r4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ3Init hS w1_init w2_init) (cylH4 v_lo v_hi) :=
    (((contDiffOn_const (c := (-4 : ℝ))).mul
        ((hcd_p4 (contDiff_collarOmega0 v₀ κ).contDiffOn).pow 2)).mul
      (((contDiffOn_const (c := (2 : ℝ))).mul
          ((hcd_p4 ((hw1.of_le hle11).comp (contDiff_collarInitSlice4 v₀).contDiffOn
            (mapsTo_collarInitSlice4 hS.v₀_mem))).pow 2)).add
        (hcd_p4 (hw2.comp (contDiff_collarInitSlice4 v₀).contDiffOn
          (mapsTo_collarInitSlice4 hS.v₀_mem))))).sub (hp2_01_8.of_le hle8)
  have hq3_spec := solveConstKappaVODE_spec hS.v₀_mem κ hF3_4 hq3_init_r4
  have hW₃_cd4 : ContDiffOn ℝ 4 W₃ (cylH4 v_lo v_hi) := by
    have hq3_4 : ContDiffOn ℝ 4 (collarQ3 hS hw1 w2_init) (cylH4 v_lo v_hi) :=
      hq3_spec.1.of_le h4_le_r4
    have hΩp_4 : ContDiffOn ℝ 4 (fun u => Ω₀ (projH4 u)) (cylH4 v_lo v_hi) :=
      (contDiff_collarOmega0 v₀ κ).contDiffOn.comp contDiff_projH4.contDiffOn
        fun _ hu => projH4_mem_cylH4.mpr hu
    exact (hq3_4.neg.div (contDiffOn_const.mul (hΩp_4.pow 2))
      (fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ_ne _)))).smul hΦ₁_cd4
  have htab4 := pullback_add_sixth_u_cube hS_open hS_sub hS.isOpen_UK hS.convex_UK
    (fun α β => hS.gK_cd 3 α β) hS.gK_symm
    (hb3_cd4.mono hS_sub) hW₃_cd4
    (fun _ hw => hw.1.2.2) (fun w hw => by rw [← hΦ_split]; exact hw.2.2)
    hp_S hp0 hb3_p hp_b3_0 hp_b3_j
  dsimp only at htab4
  have hΦ_split' : (fun w => Φ_b3 w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W₃ (projH4 w)) = Φ :=
    hΦ_split.symm
  rw [hΦ_split'] at htab4
  have hh_t_def : (pullbackSym2_4 Φ g_K : Vec4 → Matrix (Fin 4) (Fin 4) ℝ) = h_t := rfl
  rw [hh_t_def] at htab4
  obtain ⟨_, hp_Φ_0, hp_Φ_j, hΦ_eq_b3, hp1_Φ_eq_b3, hp2_Φ_ij, hp2_Φ_00, hp2_Φ_0j, hp3_Φ_11⟩ :=
    htab4
  have hΦ_pt : ∀ w, Φ_b3 w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W₃ (projH4 w) = Φ w :=
    fun w => (congr_fun hΦ_split w).symm
  simp_rw [hΦ_pt] at hp_Φ_0 hp_Φ_j
  have hW₃_pair :
      slicePair4 g_K Φ₀ p (W₃ p) (Φ₁ p) = 0 ∧
      slicePair4 g_K Φ₀ p (W₃ p) (sliceTangentVec4 Φ₀ 1 p) = collarQ3 hS hw1 w2_init p ∧
      slicePair4 g_K Φ₀ p (W₃ p) (sliceTangentVec4 Φ₀ 2 p) = 0 ∧
      slicePair4 g_K Φ₀ p (W₃ p) (sliceTangentVec4 Φ₀ 3 p) = 0 := by
    have hΩp : Ω₀ p ≠ 0 := hΩ_ne p
    have h2Ωp : 2 * (Ω₀ p) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [W₃]; rw [slicePair4_smul_left, hΦ00, mul_zero]
    · dsimp [W₃]; rw [slicePair4_smul_left, hΦ01, hpp]; field_simp [hΩp, h2Ωp]
    · dsimp [W₃]; rw [slicePair4_smul_left, hΦ02, mul_zero]
    · dsimp [W₃]; rw [slicePair4_smul_left, hΦ03, mul_zero]
  -- Positive Jacobian determinant at `p`:
  have hdet_pos : 0 < (jacobianMat4 Φ p).det := by
    rw [det_jacobian_nullSlice_on_H hp0 hp_Φ_0 hp_Φ_j]
    exact mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos (collarOmega0_pos v₀ κ p)))
      (hS.cr_pos p hp)) (hS.orient_pos p hp)
  -- Load the full `u`-Taylor table of `M = jetDoubleNullMetric4 J` at `p`:
  have htabM :=
    jetDoubleNullMetric4_u_taylor_at_zero hJ_cd3 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hp hp0
  dsimp only at htabM
  have hM_def : (jetDoubleNullMetric4 J : Vec4 → Matrix (Fin 4) (Fin 4) ℝ) = M := rfl
  rw [hM_def] at htabM
  obtain ⟨hM_0,
    hM1_00, hM1_02, hM1_03, hM1_20, hM1_30, hM1_01, hM1_10,
    hM1_11, hM1_12, hM1_21, hM1_13, hM1_31, hM1_22, hM1_23, hM1_32, hM1_33,
    hM2_00, hM2_02, hM2_03, hM2_20, hM2_30, hM2_01, hM2_10,
    hM2_11, hM2_12, hM2_21, hM2_13, hM2_31, hM2_22, hM2_23, hM2_32, hM2_33,
    hM3_11⟩ := htabM
  -- Symmetry of `h_t w` on `S` (gives `(j, i)` derivatives from `(i, j)`):
  have hht_symm : ∀ w ∈ S, ∀ a b : Fin 4, h_t w a b = h_t w b a := by
    intro w hw a b
    dsimp [h_t]
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [(hS.gK_symm _ hw.2.2).apply β α]; ring
  have hht_p1_symm : ∀ a b : Fin 4,
      pderiv4 0 (fun w => h_t w a b) p = pderiv4 0 (fun w => h_t w b a) p := fun a b => by
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hS_open.mem_nhds hp_S] with w hw using hht_symm w hw a b
  have hht_p2_symm : ∀ a b : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h_t w a b)) p =
        pderiv4 0 (pderiv4 0 (fun w => h_t w b a)) p := fun a b => by
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hS_open.mem_nhds hp_S] with w hw
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hS_open.mem_nhds hw] with u hu using hht_symm u hu a b
  have hΔ_ne : collarDelta0 g_K Φ₀ p ≠ 0 := by
    dsimp [collarDelta0, collarG22, collarG23, collarG33]
    rw [hpp]
    exact (hS.det0_pos p hp).ne'
  have h4Ω_ne : 4 * (collarOmega0 v₀ κ p) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ_ne p))
  refine ⟨hΦ_p_eq, hp_Φ_0, hp_Φ_j, hdet_pos, ?_, ?_, ?_, ?_⟩
  · -- `0`-jet equality `h_t p i j = M p i j`:
    intro i j
    rw [hΦ_eq_b3 i j, hb3_eq_d2 i j, hd2_eq_b2 i j, hb2_eq_d1 i j,
      congr_fun (congr_fun hd1_val i) j, congr_fun (congr_fun hM_0 i) j]
    fin_cases i <;> fin_cases j <;>
      simp [doubleNullMetric4, J, doubleNullCubicCollarJet4, collarOmega0,
        collarG22, collarG23, collarG33, hpp]
  · -- `1`st `u`-derivative equality `pderiv4 0 (h_t · i j) p = pderiv4 0 (M · i j) p`:
    have hΩp_ne : collarOmega0 v₀ κ p ≠ 0 := hΩ_ne p
    have ht1_00 : pderiv4 0 (fun w => h_t w 0 0) p = 0 := by
      have hw2_0 : slicePair4 g_K Φ₀ p (W₂ p)
          (nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) p) = 0 :=
        hW₂_pair.1
      have h2o_0' : slicePair4 g_K Φ₀ p
          (gramSolve4 g_K Φ₀ Ω₀ p
            (-(1 / 2 : ℝ) * pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 0) p) 0
            (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 2) p)
            (-pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 3) p))
          (nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) p) =
          -(1 / 2 : ℝ) * pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w 0 0) p := h2o_0
      rw [hp1_Φ_eq_b3 0 0, hp1_b3_eq_d2 0 0, hp1_d2_00, hw2_0, hp1_b2_00,
        h2orth_def, h2o_0']; ring
    have ht1_01 : pderiv4 0 (fun w => h_t w 0 1) p = -4 * (J.Ω₀ p) ^ 2 * J.w1 p := by
      rw [hp1_Φ_eq_b3 0 1, hp1_b3_eq_d2 0 1, hp1_d2_0j 1 (by decide), hW₂_pair.2.1,
        hp1_b2_0j 1 (by decide), h2orth_def, h2o_1, add_zero]
      dsimp only [J, doubleNullCubicCollarJet4, collarW1, Φ_d1]
      rw [hpp]; field_simp [hΩp_ne]
    have ht1_02 : pderiv4 0 (fun w => h_t w 0 2) p = 0 := by
      rw [hp1_Φ_eq_b3 0 2, hp1_b3_eq_d2 0 2, hp1_d2_0j 2 (by decide), hW₂_pair.2.2.1,
        hp1_b2_0j 2 (by decide), h2orth_def, h2o_2]; ring
    have ht1_03 : pderiv4 0 (fun w => h_t w 0 3) p = 0 := by
      rw [hp1_Φ_eq_b3 0 3, hp1_b3_eq_d2 0 3, hp1_d2_0j 3 (by decide), hW₂_pair.2.2.2,
        hp1_b2_0j 3 (by decide), h2orth_def, h2o_3]; ring
    have ht1_ij : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
        pderiv4 0 (fun w => h_t w a b) p =
          pderiv4 0 (fun w => pullbackSym2_4 Φ_d1 g_K w a b) p := fun a b ha hb => by
      rw [hp1_Φ_eq_b3 a b, hp1_b3_eq_d2 a b, hp1_d2_ij a b ha hb, hp1_b2_ij a b ha hb]
    have ht1_12 : pderiv4 0 (fun w => h_t w 1 2) p =
        -(J.g22 p * J.b12 p + J.g23 p * J.b13 p) := by
      rw [ht1_ij 1 2 (by decide) (by decide)]
      dsimp only [J, doubleNullCubicCollarJet4, collarB12, collarB13, Φ_d1]
      have hΔ_def : collarDelta0 g_K Φ₀ p =
          collarG22 g_K Φ₀ p * collarG33 g_K Φ₀ p - (collarG23 g_K Φ₀ p) ^ 2 := rfl
      rw [hpp]; field_simp [hΔ_ne]; rw [hΔ_def]; ring
    have ht1_13 : pderiv4 0 (fun w => h_t w 1 3) p =
        -(J.g23 p * J.b12 p + J.g33 p * J.b13 p) := by
      rw [ht1_ij 1 3 (by decide) (by decide)]
      dsimp only [J, doubleNullCubicCollarJet4, collarB12, collarB13, Φ_d1]
      have hΔ_def : collarDelta0 g_K Φ₀ p =
          collarG22 g_K Φ₀ p * collarG33 g_K Φ₀ p - (collarG23 g_K Φ₀ p) ^ 2 := rfl
      rw [hpp]; field_simp [hΔ_ne]; rw [hΔ_def]; ring
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact ht1_00.trans hM1_00.symm
    · exact ht1_01.trans hM1_01.symm
    · exact ht1_02.trans hM1_02.symm
    · exact ht1_03.trans hM1_03.symm
    · rw [hht_p1_symm 1 0, ht1_01, hM1_10]
    · rw [ht1_ij 1 1 (by decide) (by decide), hp1_d1_11, hM1_11]
    · exact ht1_12.trans hM1_12.symm
    · exact ht1_13.trans hM1_13.symm
    · rw [hht_p1_symm 2 0, ht1_02, hM1_20]
    · rw [hht_p1_symm 2 1, ht1_12, hM1_21]
    · rw [ht1_ij 2 2 (by decide) (by decide), hM1_22]; simp [J, doubleNullCubicCollarJet4, collarK22, hpp, Φ_d1]
    · rw [ht1_ij 2 3 (by decide) (by decide), hM1_23]; simp [J, doubleNullCubicCollarJet4, collarK23, hpp, Φ_d1]
    · rw [hht_p1_symm 3 0, ht1_03, hM1_30]
    · rw [hht_p1_symm 3 1, ht1_13, hM1_31]
    · rw [hht_p1_symm 3 2, ht1_ij 2 3 (by decide) (by decide), hM1_32]
      simp [J, doubleNullCubicCollarJet4, collarK23, hpp, Φ_d1]
    · rw [ht1_ij 3 3 (by decide) (by decide), hM1_33]; simp [J, doubleNullCubicCollarJet4, collarK33, hpp, Φ_d1]
  · -- `2`nd `u`-derivative equality `pderiv4 0^[2] (h_t · i j) p = pderiv4 0^[2] (M · i j) p`:
    have hΩp_ne : collarOmega0 v₀ κ p ≠ 0 := hΩ_ne p
    have ht2_00 : pderiv4 0 (pderiv4 0 (fun w => h_t w 0 0)) p = 0 := by
      have hw3_0 : slicePair4 g_K Φ₀ p (W₃ p)
          (nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) p) = 0 :=
        hW₃_pair.1
      have h3o_0' : slicePair4 g_K Φ₀ p
          (gramSolve4 g_K Φ₀ Ω₀ p
            (-(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 0)) p) 0
            (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 2)) p)
            (-pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 3)) p))
          (nullSlicePhi1 g_K Φ₀ (fun u => Real.exp (1 / 2 * κ * (u 1 - v₀))) p) =
          -(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w 0 0)) p := h3o_0
      rw [hp2_Φ_00, hw3_0, hp2_b3_00, h3orth_def, h3o_0']; ring
    have ht2_01 : pderiv4 0 (pderiv4 0 (fun w => h_t w 0 1)) p =
        -4 * (J.Ω₀ p) ^ 2 * (2 * (J.w1 p) ^ 2 + J.w2 p) := by
      rw [hp2_Φ_0j 1 (by decide), hW₃_pair.2.1, hp2_b3_0j 1 (by decide), h3orth_def, h3o_1, add_zero]
      dsimp only [J, doubleNullCubicCollarJet4, collarW2, Φ_d2]
      rw [hpp]; field_simp [hΩp_ne]; ring
    have ht2_02 : pderiv4 0 (pderiv4 0 (fun w => h_t w 0 2)) p = 0 := by
      rw [hp2_Φ_0j 2 (by decide), hW₃_pair.2.2.1, hp2_b3_0j 2 (by decide), h3orth_def, h3o_2]; ring
    have ht2_03 : pderiv4 0 (pderiv4 0 (fun w => h_t w 0 3)) p = 0 := by
      rw [hp2_Φ_0j 3 (by decide), hW₃_pair.2.2.2, hp2_b3_0j 3 (by decide), h3orth_def, h3o_3]; ring
    have ht2_ij : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
        pderiv4 0 (pderiv4 0 (fun w => h_t w a b)) p =
          pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Φ_d2 g_K w a b)) p := fun a b ha hb => by
      rw [hp2_Φ_ij a b ha hb, hp2_b3_ij a b ha hb]
    have ht2_12 : pderiv4 0 (pderiv4 0 (fun w => h_t w 1 2)) p =
        -(J.g22 p * J.b22 p + J.g23 p * J.b23 p +
          2 * (J.k22 p * J.b12 p + J.k23 p * J.b13 p)) := by
      rw [ht2_ij 1 2 (by decide) (by decide)]
      dsimp only [J, doubleNullCubicCollarJet4, collarB22, collarB23, Φ_d2]
      have hΔ_def : collarDelta0 g_K Φ₀ p =
          collarG22 g_K Φ₀ p * collarG33 g_K Φ₀ p - (collarG23 g_K Φ₀ p) ^ 2 := rfl
      rw [hpp]; field_simp [hΔ_ne]; rw [hΔ_def]; ring
    have ht2_13 : pderiv4 0 (pderiv4 0 (fun w => h_t w 1 3)) p =
        -(J.g23 p * J.b22 p + J.g33 p * J.b23 p +
          2 * (J.k23 p * J.b12 p + J.k33 p * J.b13 p)) := by
      rw [ht2_ij 1 3 (by decide) (by decide)]
      dsimp only [J, doubleNullCubicCollarJet4, collarB22, collarB23, Φ_d2]
      have hΔ_def : collarDelta0 g_K Φ₀ p =
          collarG22 g_K Φ₀ p * collarG33 g_K Φ₀ p - (collarG23 g_K Φ₀ p) ^ 2 := rfl
      rw [hpp]; field_simp [hΔ_ne]; rw [hΔ_def]; ring
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact ht2_00.trans hM2_00.symm
    · exact ht2_01.trans hM2_01.symm
    · exact ht2_02.trans hM2_02.symm
    · exact ht2_03.trans hM2_03.symm
    · rw [hht_p2_symm 1 0, ht2_01, hM2_10]
    · rw [ht2_ij 1 1 (by decide) (by decide), hp2_d2_11, hM2_11]
    · exact ht2_12.trans hM2_12.symm
    · exact ht2_13.trans hM2_13.symm
    · rw [hht_p2_symm 2 0, ht2_02, hM2_20]
    · rw [hht_p2_symm 2 1, ht2_12, hM2_21]
    · rw [ht2_ij 2 2 (by decide) (by decide), hM2_22]
      simp [J, doubleNullCubicCollarJet4, collarH22, hpp, Φ_d2]
    · rw [ht2_ij 2 3 (by decide) (by decide), hM2_23]
      simp [J, doubleNullCubicCollarJet4, collarH23, hpp, Φ_d2]
    · rw [hht_p2_symm 3 0, ht2_03, hM2_30]
    · rw [hht_p2_symm 3 1, ht2_13, hM2_31]
    · rw [hht_p2_symm 3 2, ht2_ij 2 3 (by decide) (by decide), hM2_32]
      simp [J, doubleNullCubicCollarJet4, collarH23, hpp, Φ_d2]
    · rw [ht2_ij 3 3 (by decide) (by decide), hM2_33]
      simp [J, doubleNullCubicCollarJet4, collarH33, hpp, Φ_d2]
  · -- `3`rd `u`-derivative equality on `(1, 1)`:
    rw [hp3_Φ_11, hM3_11]
    have hcov := covAccel1_pairing_identity4 (κ := κ) hS.isOpen_UK
      (fun α β => hS.gK_cd 1 α β) hS.gK_symm hS.gK_det hS.Φ₀_proj (hS.Φ₀_cd 2) hS.Φ₀_maps
      (hW₃_cd4.of_le (by norm_num)) hp hp0 (hS.covAccel p hp hp0)
    dsimp only at hcov
    rw [hcov]
    have hfW₃_ev : (fun u => slicePair4 g_K Φ₀ u (W₃ u) (sliceTangentVec4 Φ₀ 1 u)) =ᶠ[𝓝 p]
        collarQ3 hS hw1 w2_init := by
      filter_upwards [hopen.mem_nhds hp] with u hu
      have h01_u := (nullSlicePhi1_pairings
        (hS.gK_symm _ (hS.Φ₀_maps (projH4_mem_cylH4.mpr hu))) (hΩ_ne _)
        (hS.null_11 u hu) (hS.null_12 u hu) (hS.null_13 u hu)
        (hS.det0_pos u hu).ne' (hS.cr_pos u hu).ne').2.1
      have hΩu : Ω₀ (projH4 u) ≠ 0 := hΩ_ne _
      have h2Ωu : 2 * (Ω₀ (projH4 u)) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩu)
      have hq3p : collarQ3 hS hw1 w2_init (projH4 u) = collarQ3 hS hw1 w2_init u :=
        hq3_spec.2.1 u
      dsimp [W₃]; rw [slicePair4_smul_left, h01_u, ← hq3p]
      field_simp [hΩu, h2Ωu]
    rw [pderiv4_eq_of_eventuallyEq hfW₃_ev 1, hW₃_pair.2.1]
    have hq3_ode : pderiv4 1 (collarQ3 hS hw1 w2_init) p =
        κ * collarQ3 hS hw1 w2_init p + collarF3 hS w1_init p :=
      hq3_spec.2.2.2 (by omega) p hp hp0
    rw [hq3_ode]
    dsimp only [collarF3, collarJet11Deriv3, J, doubleNullCubicCollarJet4, Φ_b3]
    rw [hpp]; ring

lemma cut_trace_of_equal {A B : DoubleNullJetData4} {w : Vec4}
    (h : A.b12 w = B.b12 w ∧ A.b13 w = B.b13 w ∧
      A.k22 w = B.k22 w ∧ A.k23 w = B.k23 w ∧ A.k33 w = B.k33 w ∧
      A.w1 w = B.w1 w ∧ A.h22 w = B.h22 w ∧ A.h23 w = B.h23 w ∧ A.w2 w = B.w2 w) :
    A.b12 w = B.b12 w ∧ A.b13 w = B.b13 w ∧
      A.k22 w = B.k22 w ∧ A.k23 w = B.k23 w ∧ A.k33 w = B.k33 w ∧
      A.w1 w = B.w1 w ∧ TraceDeterminesCut A B w ∧ A.w2 w = B.w2 w := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := h
  exact ⟨ha,hb,hc,hd,he,hf,fun _ => ⟨hg,hh⟩,hi⟩

/-- **Master Single-Chart Cubic Collar Two-Jet Matching Theorem**:
Given an `OutgoingNullSliceData4` on `cylH4 v_lo v_hi`, `C^{k + 11}` / `C^{k + 4}` sphere data
`(w1_init, w2_init)` (`k ≥ 3`), and a `C^3` vacuum double-null bridge `J_bridge` on `cylH4 v_lo' v_hi'`
containing `cylH4 (v₀ - δ) (v₀ + δ)` (`0 < δ`, `v_lo ≤ v₀ - δ`, `v₀ + δ ≤ v_hi`) whose Stage-0 data
and initial sphere data at `v = v₀` (up to the constrained trace) match `J_end = doubleNullCubicCollarJet4 hS hw1 w2_init`:
1. `Φ = doubleNullCubicCollarPhi4 hS hw1 w2_init` is an orientation-preserving `C^k` map into `U_K`
   on an open neighborhood `W ⊆ jetDoubleNullDomain4 v_lo' v_hi' J_bridge` of
   `{z | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2)² + (z 3)² < 4}`;
2. `JetDataEqOnStage6_4 (cylH4 (v₀ - δ) (v₀ + δ)) J_bridge J_end` holds;
3. For every `z` with `z 0 = 0`, `|z 1 - v₀| < δ`, `(z 2)² + (z 3)² < 4` and every `j ≤ 2`,
   `iteratedFDeriv ℝ j (jetDoubleNullMetric4 J_bridge · μ ν) z =
    iteratedFDeriv ℝ j (pullbackSym2_4 Φ g_K · μ ν) z`. -/
theorem doubleNullCubicCollar_twoJet_match {k : ℕ} (hk : 3 ≤ k)
    {v_lo v_hi v_lo' v_hi' v₀ δ κ : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₀ - δ) (hhi : v₀ + δ ≤ v_hi)
    (hlo' : v_lo' ≤ v₀ - δ) (hhi' : v₀ + δ ≤ v_hi')
    {U_K : Set Vec4} {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((k + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi))
    {J_bridge : DoubleNullJetData4}
    (hJb_3 : JetDataContDiffOn4 3 v_lo' v_hi' J_bridge)
    (hΩb_pos : ∀ w ∈ cylH4 v_lo' v_hi', 0 < J_bridge.Ω₀ w)
    (hg22b_pos : ∀ w ∈ cylH4 v_lo' v_hi', 0 < J_bridge.g22 w)
    (hdetb_pos : ∀ w ∈ cylH4 v_lo' v_hi',
      0 < J_bridge.g22 w * J_bridge.g33 w - (J_bridge.g23 w) ^ 2)
    (hproj_b : JetDataProjInvOn4 (cylH4 v_lo' v_hi') J_bridge)
    (hRic_b : ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_bridge) w μ ν = 0)
    (hdRic_b : ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 0 1) w = 0)
    (hstage0 : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ),
      let J_end := doubleNullCubicCollarJet4 hS hw1 w2_init
      J_bridge.Ω₀ w = J_end.Ω₀ w ∧ J_bridge.g22 w = J_end.g22 w ∧
      J_bridge.g23 w = J_end.g23 w ∧ J_bridge.g33 w = J_end.g33 w)
    (hinit : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w 1 = v₀ →
      let J_end := doubleNullCubicCollarJet4 hS hw1 w2_init
      J_bridge.b12 w = J_end.b12 w ∧ J_bridge.b13 w = J_end.b13 w ∧
      J_bridge.k22 w = J_end.k22 w ∧ J_bridge.k23 w = J_end.k23 w ∧
      J_bridge.k33 w = J_end.k33 w ∧
      J_bridge.w1 w = J_end.w1 w ∧
      TraceDeterminesCut J_bridge J_end w ∧
      J_bridge.w2 w = J_end.w2 w) :
    let Φ := doubleNullCubicCollarPhi4 hS hw1 w2_init
    let J_end := doubleNullCubicCollarJet4 hS hw1 w2_init
    (∃ W : Set Vec4,
      IsOpen W ∧
      {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ W ∧
      W ⊆ jetDoubleNullDomain4 v_lo' v_hi' J_bridge ∧
      ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) Φ W ∧
      MapsTo Φ W U_K ∧
      (∀ z ∈ W, 0 < (jacobianMat4 Φ z).det)) ∧
    JetDataEqOnStage6_4 (cylH4 (v₀ - δ) (v₀ + δ)) J_bridge J_end ∧
    (∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      ∀ (j : ℕ), j ≤ 2 → ∀ μ ν : Fin 4,
        iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J_bridge w μ ν) z =
          iteratedFDeriv ℝ j (fun w => pullbackSym2_4 Φ g_K w μ ν) z) := by
  intro Φ J_end
  obtain ⟨hΦ_cd_k4, hJe_cd_k4, hJe_proj⟩ := contDiffOn_doubleNullCubicCollar4 hS hw1 hw2
  have hsub_cyl : cylH4 (v₀ - δ) (v₀ + δ) ⊆ cylH4 v_lo v_hi := fun w hw =>
    ⟨⟨lt_of_le_of_lt hlo hw.1.1, lt_of_lt_of_le hw.1.2 hhi⟩, hw.2⟩
  have hsub_cyl' : cylH4 (v₀ - δ) (v₀ + δ) ⊆ cylH4 v_lo' v_hi' := fun w hw =>
    ⟨⟨lt_of_le_of_lt hlo' hw.1.1, lt_of_lt_of_le hw.1.2 hhi'⟩, hw.2⟩
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  -- Open diffeomorphism neighborhood `Ω_Φ ⊆ cylH4 v_lo v_hi`:
  have hdet_cd : ContDiffOn ℝ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => (jacobianMat4 Φ w).det) (cylH4 v_lo v_hi) := by
    have hjac_entry : ∀ α j : Fin 4,
        ContDiffOn ℝ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞)
          (fun w => jacobianMat4 Φ w α j) (cylH4 v_lo v_hi) := fun α j =>
      contDiffOn_pderiv4_of_open (k + 3) j hopen_cyl
        ((coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hΦ_cd_k4))
    have hdet_fn : (fun w => (jacobianMat4 Φ w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) *
            (((jacobianMat4 Φ w (σ 0) 0 * jacobianMat4 Φ w (σ 1) 1) *
              jacobianMat4 Φ w (σ 2) 2) * jacobianMat4 Φ w (σ 3) 3) := by
      ext w
      simp [Matrix.det_apply', Fin.prod_univ_four, mul_assoc]
    rw [hdet_fn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul
        (((hjac_entry (σ 0) 0).mul (hjac_entry (σ 1) 1) |>.mul (hjac_entry (σ 2) 2)).mul
          (hjac_entry (σ 3) 3))
  let Ω_Φ := {w ∈ cylH4 v_lo v_hi | Φ w ∈ U_K} ∩
    {w ∈ cylH4 v_lo v_hi | 0 < (jacobianMat4 Φ w).det}
  have hΩ_Φ_open : IsOpen Ω_Φ := by
    have h1 := isOpen_inter_preimage_of_continuousOn hopen_cyl hS.isOpen_UK hΦ_cd_k4.continuousOn
    have h2 : IsOpen {w ∈ cylH4 v_lo v_hi | 0 < (jacobianMat4 Φ w).det} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hw, hpos⟩
      exact Filter.inter_mem (hopen_cyl.mem_nhds hw)
        ((hdet_cd.continuousOn.continuousAt (hopen_cyl.mem_nhds hw)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hpos))
    exact h1.inter h2
  have hH_in_Ω_Φ : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → p ∈ Ω_Φ := fun p hp hp0 => by
    obtain ⟨hΦp, _, _, hdetp, _, _, _, _⟩ :=
      doubleNullCubicCollar_osculation_at hS hw1 hw2 hp hp0
    have hΦp' : Φ p = Φ₀ p := hΦp
    exact ⟨⟨hp, by rw [hΦp']; exact hS.Φ₀_maps hp⟩, ⟨hp, hdetp⟩⟩
  -- Part 1: Open neighborhood `W := Ω_Φ ∩ jetDoubleNullDomain4 v_lo' v_hi' J_bridge`
  let U_b := jetDoubleNullDomain4 v_lo' v_hi' J_bridge
  have hUb_open : IsOpen U_b := isOpen_jetDoubleNullDomain4 hJb_3
  let W_out := Ω_Φ ∩ U_b
  have hW_part :
      IsOpen W_out ∧
      {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ W_out ∧
      W_out ⊆ U_b ∧
      ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) Φ W_out ∧
      MapsTo Φ W_out U_K ∧
      (∀ z ∈ W_out, 0 < (jacobianMat4 Φ z).det) := by
    refine ⟨hΩ_Φ_open.inter hUb_open, ?_, inter_subset_right, ?_,
      fun _ hz => hz.1.1.2, fun _ hz => hz.1.2.2⟩
    · intro z ⟨hz0, hzv, hzρ⟩
      have habs := abs_lt.mp hzv
      have hz_c : z ∈ cylH4 (v₀ - δ) (v₀ + δ) := ⟨⟨by linarith, by linarith⟩, hzρ⟩
      have hz_b := hsub_cyl' hz_c
      exact ⟨hH_in_Ω_Φ z (hsub_cyl hz_c) hz0,
        mem_jetDoubleNullDomain4_of_zero hz_b hz0 (hg22b_pos z hz_b) (hdetb_pos z hz_b)⟩
    · exact (hΦ_cd_k4.of_le
        (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))).mono
        fun _ hz => hz.1.1.1
  -- Local Hadamard `u³`-osculation neighborhood around ANY `z₀ ∈ cylH4 (v₀ - δ) (v₀ + δ)` (`z₀ 0 = 0`):
  have h1_le_k3 : (1 : WithTop ℕ∞) ≤ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h2_le_k3 : (2 : WithTop ℕ∞) ≤ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h3_le_k3 : (3 : WithTop ℕ∞) ≤ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have h3_le_k4 : (3 : WithTop ℕ∞) ≤ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    change (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  let h_target := pullbackSym2_4 Φ g_K
  have hht_cd_Ω : ∀ a b : Fin 4,
      ContDiffOn ℝ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun w => h_target w a b) Ω_Φ := fun a b => by
    have hΦ_cast : ContDiffOn ℝ (((k + 3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ (cylH4 v_lo v_hi) :=
      hΦ_cd_k4
    exact contDiffOn_pullbackSym2_4_nat (k + 3) hΩ_Φ_open
      (hΦ_cast.mono fun _ hw => hw.1.1)
      (fun _ hw => hw.1.2)
      (fun α β => hS.gK_cd (k + 3) α β) a b
  have hht_symm_Ω : ∀ w ∈ Ω_Φ, (h_target w).IsSymm := fun w hw => by
    ext a b
    dsimp [h_target]
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [(hS.gK_symm _ hw.1.2).apply β α]; ring
  have hht_det_Ω : ∀ w ∈ Ω_Φ, (h_target w).det ≠ 0 := fun w hw => by
    dsimp [h_target, pullbackSym2_4]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hw.2.2) (hS.gK_det _ hw.1.2)) (ne_of_gt hw.2.2)
  have hht_ric_Ω : ∀ w ∈ Ω_Φ, ∀ μ ν : Fin 4, ricci4 h_target w μ ν = 0 := fun w hw μ ν => by
    have hΦ_3 : ContDiffOn ℝ 3 Φ Ω_Φ := (hΦ_cd_k4.of_le h3_le_k4).mono fun _ hu => hu.1.1
    rw [ricci4_pullback_on hΩ_Φ_open hS.isOpen_UK (fun _ hu => hu.1.2) hΦ_3
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm hw
      (isUnit_iff_ne_zero.mpr (ne_of_gt hw.2.2))
      (isUnit_iff_ne_zero.mpr (hS.gK_det _ hw.1.2)) μ ν]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [hS.gK_ric (Φ w) hw.1.2 α β, zero_mul, zero_mul]
  have hlocal_oscul : ∀ z₀ ∈ cylH4 (v₀ - δ) (v₀ + δ), z₀ 0 = 0 →
      ∃ (Ω_loc : Set Vec4) (Rem : Fin 4 → Fin 4 → Vec4 → ℝ),
        IsOpen Ω_loc ∧ z₀ ∈ Ω_loc ∧ Ω_loc ⊆ Ω_Φ ∧ Ω_loc ⊆ cylH4 (v₀ - δ) (v₀ + δ) ∧
        (∀ a b : Fin 4, ContDiffOn ℝ 3 (Rem a b) Ω_loc) ∧
        (∀ a b : Fin 4, ∀ w ∈ Ω_loc,
          h_target w a b - jetDoubleNullMetric4 J_end w a b = (w 0) ^ 3 * Rem a b w) ∧
        (∀ w ∈ Ω_loc, w 0 = 0 → Rem 1 1 w = 0) := by
    intro z₀ hz₀ hz₀0
    have hz₀_abs : |z₀ 1 - v₀| < δ := abs_lt.mpr ⟨by linarith [hz₀.1.1], by linarith [hz₀.1.2]⟩
    let δ' := (|z₀ 1 - v₀| + δ) / 2
    have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
    have hδ'_lt : δ' < δ := by dsimp [δ']; linarith
    have hz₀_δ' : |z₀ 1 - v₀| < δ' := by dsimp [δ']; linarith
    let ρ' := ((z₀ 2) ^ 2 + (z₀ 3) ^ 2 + 4) / 2
    have hρ'_pos : 0 < ρ' := by dsimp [ρ']; nlinarith [sq_nonneg (z₀ 2), sq_nonneg (z₀ 3)]
    have hρ'_lt4 : ρ' < 4 := by dsimp [ρ']; linarith [hz₀.2]
    have hz₀_ρ' : (z₀ 2) ^ 2 + (z₀ 3) ^ 2 < ρ' := by dsimp [ρ']; linarith [hz₀.2]
    let c := Real.sqrt (ρ' / 4)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have h4c2 : 4 * c ^ 2 = ρ' := by
      dsimp [c]; rw [Real.sq_sqrt (by positivity)]; ring
    -- Compact slice `K := {w | w 0 = 0 ∧ w 1 ∈ Icc (v₀ - δ') (v₀ + δ') ∧ (w 2)² + (w 3)² ≤ 4 * c²}`:
    let K : Set Vec4 :=
      {w : Vec4 | w 0 = 0 ∧ w 1 ∈ Icc (v₀ - δ') (v₀ + δ') ∧ (w 2) ^ 2 + (w 3) ^ 2 ≤ 4 * c ^ 2}
    have hK_closed : IsClosed K := by
      have h0 : IsClosed {w : Vec4 | w 0 = 0} :=
        isClosed_eq (coordCLM4 0).continuous continuous_const
      have h1 : IsClosed {w : Vec4 | w 1 ∈ Icc (v₀ - δ') (v₀ + δ')} :=
        isClosed_Icc.preimage (coordCLM4 1).continuous
      have h2 : IsClosed {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≤ 4 * c ^ 2} :=
        isClosed_le (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
          continuous_const
      exact h0.inter (h1.inter h2)
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Vec4)]
      refine ⟨|v₀| + δ' + 4, fun w ⟨hw0, hw1, hwρ⟩ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hv_bd : |w 1| ≤ |v₀| + δ' := by
        have h1 : |w 1 - v₀| ≤ δ' := abs_le.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
        have h2 := abs_add_le (w 1 - v₀) v₀
        rw [sub_add_cancel] at h2
        linarith
      have hnorm_sq : ‖w‖ ^ 2 ≤ (|v₀| + δ' + 4) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hw0]
        have hsq1 : (w 1) ^ 2 ≤ (|v₀| + δ') ^ 2 := by
          nlinarith [sq_abs (w 1), abs_nonneg (w 1), hv_bd]
        nlinarith [h4c2, hρ'_lt4, abs_nonneg v₀, hδ'_pos]
      exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2
    have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    have hK_sub : K ⊆ Ω_Φ := by
      intro w ⟨hw0, hw1, hwρ⟩
      have hw_c : w ∈ cylH4 (v₀ - δ) (v₀ + δ) :=
        ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, by linarith [hwρ, h4c2, hρ'_lt4]⟩
      exact hH_in_Ω_Φ w (hsub_cyl hw_c) hw0
    obtain ⟨ε_u, hε_u, hthick⟩ := hK_compact.exists_thickening_subset_open hΩ_Φ_open hK_sub
    let Ω_loc := scaledSlabCylH4 c ε_u (v₀ - δ') (v₀ + δ')
    have hΩ_loc_open : IsOpen Ω_loc := isOpen_scaledSlabCylH4 c ε_u (v₀ - δ') (v₀ + δ')
    have hz₀_loc : z₀ ∈ Ω_loc := by
      have habs' := abs_lt.mp hz₀_δ'
      exact ⟨by simp [hz₀0, hε_u], ⟨by linarith, by linarith⟩, by rw [h4c2]; exact hz₀_ρ'⟩
    have hΩ_loc_cyl : Ω_loc ⊆ cylH4 (v₀ - δ) (v₀ + δ) := fun w ⟨_, hw1, hwρ⟩ =>
      ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, by linarith [hwρ, h4c2, hρ'_lt4]⟩
    have hΩ_loc_sub : Ω_loc ⊆ Ω_Φ := by
      intro w ⟨hwu, hw1, hwρ⟩
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨projH4 w,
        ⟨projH4_zero w,
          ⟨by simpa using le_of_lt hw1.1, by simpa using le_of_lt hw1.2⟩,
          by simpa using le_of_lt hwρ⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : w - projH4 w = (w 0) • basisVec4 0 := by
        ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]
      have hnb0 : ‖basisVec4 0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_four, basisVec4_apply]
      rw [hdiff, norm_smul, hnb0, mul_one, Real.norm_eq_abs]
      exact hwu
    -- Apply `hadamard_coord0_cube_on_scaled_slab` (`r = k ≥ 3`) to each `(a, b) : Fin 4 × Fin 4`:
    have hJe_k3 : JetDataContDiffOn4 (k + 3) v_lo v_hi J_end := hJe_cd_k4.of_le (by omega)
    have hrem_ab : ∀ a b : Fin 4,
        ∃ R_ab : Vec4 → ℝ,
          ContDiffOn ℝ 3 R_ab Ω_loc ∧
          (∀ w ∈ Ω_loc,
            h_target w a b - jetDoubleNullMetric4 J_end w a b = (w 0) ^ 3 * R_ab w) ∧
          (∀ w ∈ Ω_loc, w 0 = 0 →
            6 * R_ab w = pderiv4 0 (pderiv4 0 (pderiv4 0
              (fun u => h_target u a b - jetDoubleNullMetric4 J_end u a b))) w) := by
      intro a b
      have hF_cd : ContDiffOn ℝ (((k + 3 : ℕ) : ℕ∞) : WithTop ℕ∞)
          (fun w => h_target w a b - jetDoubleNullMetric4 J_end w a b) Ω_loc :=
        ((hht_cd_Ω a b).mono hΩ_loc_sub).sub
          ((contDiffOn_jetDoubleNullMetric4 hJe_k3 a b).mono
            (hΩ_loc_cyl.trans hsub_cyl))
      have hd_ht1 : ∀ w ∈ Ω_loc, DifferentiableAt ℝ (fun u => h_target u a b) w := fun w hw =>
        ((((hht_cd_Ω a b).of_le h1_le_k3).mono
            hΩ_loc_sub).contDiffAt (hΩ_loc_open.mem_nhds hw)).differentiableAt one_ne_zero
      have hd_M1 : ∀ w ∈ Ω_loc, DifferentiableAt ℝ (fun u => jetDoubleNullMetric4 J_end u a b) w :=
        fun w hw =>
          ((((contDiffOn_jetDoubleNullMetric4 hJe_k3 a b).of_le h1_le_k3).mono
              (hΩ_loc_cyl.trans hsub_cyl)).contDiffAt (hΩ_loc_open.mem_nhds hw)).differentiableAt
            one_ne_zero
      have hp1_sub : ∀ w ∈ Ω_loc,
          pderiv4 0 (fun u => h_target u a b - jetDoubleNullMetric4 J_end u a b) w =
            pderiv4 0 (fun u => h_target u a b) w -
              pderiv4 0 (fun u => jetDoubleNullMetric4 J_end u a b) w :=
        fun w hw => pderiv4_sub (hd_ht1 w hw) (hd_M1 w hw) 0
      have hp2_sub : ∀ w ∈ Ω_loc,
          pderiv4 0 (pderiv4 0 (fun u => h_target u a b - jetDoubleNullMetric4 J_end u a b)) w =
            pderiv4 0 (pderiv4 0 (fun u => h_target u a b)) w -
              pderiv4 0 (pderiv4 0 (fun u => jetDoubleNullMetric4 J_end u a b)) w := by
        intro w hw
        have hev : pderiv4 0 (fun u => h_target u a b - jetDoubleNullMetric4 J_end u a b) =ᶠ[𝓝 w]
            fun u => pderiv4 0 (fun z => h_target z a b) u -
              pderiv4 0 (fun z => jetDoubleNullMetric4 J_end z a b) u := by
          filter_upwards [hΩ_loc_open.mem_nhds hw] with u hu using hp1_sub u hu
        have hht_2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => h_target z a b) Ω_loc :=
          ((hht_cd_Ω a b).of_le h2_le_k3).mono hΩ_loc_sub
        have hM_2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
            (fun z => jetDoubleNullMetric4 J_end z a b) Ω_loc :=
          ((contDiffOn_jetDoubleNullMetric4 hJe_k3 a b).of_le h2_le_k3).mono
            (hΩ_loc_cyl.trans hsub_cyl)
        rw [pderiv4_eq_of_eventuallyEq hev 0]
        exact pderiv4_sub
          (((contDiffOn_pderiv4_of_open 1 0 hΩ_loc_open hht_2).contDiffAt
            (hΩ_loc_open.mem_nhds hw)).differentiableAt one_ne_zero)
          (((contDiffOn_pderiv4_of_open 1 0 hΩ_loc_open hM_2).contDiffAt
            (hΩ_loc_open.mem_nhds hw)).differentiableAt one_ne_zero) 0
      obtain ⟨R_ab, hR_cd, hR_eq, hR_0⟩ :=
        hadamard_coord0_cube_on_scaled_slab hk hc_pos hε_u hF_cd
          (fun w hw hw0 => by
            have hosc := (doubleNullCubicCollar_osculation_at hS hw1 hw2
              (hsub_cyl (hΩ_loc_cyl hw)) hw0).2.2.2.2.1 a b
            linarith)
          (fun w hw hw0 => by
            have hosc := (doubleNullCubicCollar_osculation_at hS hw1 hw2
              (hsub_cyl (hΩ_loc_cyl hw)) hw0).2.2.2.2.2.1 a b
            rw [hp1_sub w hw]; linarith)
          (fun w hw hw0 => by
            have hosc := (doubleNullCubicCollar_osculation_at hS hw1 hw2
              (hsub_cyl (hΩ_loc_cyl hw)) hw0).2.2.2.2.2.2.1 a b
            rw [hp2_sub w hw]; linarith)
      exact ⟨R_ab,
        hR_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hk)),
        hR_eq, hR_0⟩
    choose Rem hRem_spec using hrem_ab
    refine ⟨Ω_loc, Rem, hΩ_loc_open, hz₀_loc, hΩ_loc_sub, hΩ_loc_cyl,
      fun a b => (hRem_spec a b).1, fun a b => (hRem_spec a b).2.1, fun w hw hw0 => ?_⟩
    have h6 := (hRem_spec 1 1).2.2 w hw hw0
    -- Compute `pderiv4 0^[3] (h_target · 1 1 - M · 1 1) w = 0`:
    obtain ⟨_, hp3_loc⟩ :=
      metricJet2EqAt4_and_pderiv3_of_sub_coord0_pow3 hΩ_loc_open
        (fun a b => ((hht_cd_Ω a b).of_le h3_le_k3).mono hΩ_loc_sub)
        (fun a b => ((contDiffOn_jetDoubleNullMetric4 hJe_k3 a b).of_le h3_le_k3).mono
          (hΩ_loc_cyl.trans hsub_cyl))
        (fun a b => (hRem_spec a b).1)
        (fun a b u hu => (hRem_spec a b).2.1 u hu)
    have h3_diff := hp3_loc w hw hw0 1 1
    have h3_eq := (doubleNullCubicCollar_osculation_at hS hw1 hw2
      (hsub_cyl (hΩ_loc_cyl hw)) hw0).2.2.2.2.2.2.2
    -- Note `6 * Rem 1 1 w = hp3_loc` directly without needing `h6`:
    rw [h3_eq, sub_self] at h3_diff
    linarith
  -- Deduce `Ric(J_end) = 0` and `∂₀ Ric(J_end) = 0` along `{w 0 = 0}` on `cylH4 (v₀ - δ) (v₀ + δ)`:
  let W_col := cylH4 (v₀ - δ) (v₀ + δ)
  have hW_col_open : IsOpen W_col := isOpen_cylH4 (v₀ - δ) (v₀ + δ)
  have hJe_W3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_end :=
    let h3 := hJe_cd_k4.of_le (by omega)
    ⟨h3.hΩ₀.mono hsub_cyl, h3.hg22.mono hsub_cyl, h3.hg23.mono hsub_cyl, h3.hg33.mono hsub_cyl,
     h3.hb12.mono hsub_cyl, h3.hb13.mono hsub_cyl, h3.hk22.mono hsub_cyl, h3.hk23.mono hsub_cyl,
     h3.hk33.mono hsub_cyl, h3.hw1.mono hsub_cyl, h3.hb22.mono hsub_cyl, h3.hb23.mono hsub_cyl,
     h3.hh22.mono hsub_cyl, h3.hh23.mono hsub_cyl, h3.hh33.mono hsub_cyl, h3.hw2.mono hsub_cyl,
     h3.hb32.mono hsub_cyl, h3.hb33.mono hsub_cyl, h3.htau3.mono hsub_cyl⟩
  have hJb_W3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_bridge :=
    ⟨hJb_3.hΩ₀.mono hsub_cyl', hJb_3.hg22.mono hsub_cyl', hJb_3.hg23.mono hsub_cyl',
     hJb_3.hg33.mono hsub_cyl', hJb_3.hb12.mono hsub_cyl', hJb_3.hb13.mono hsub_cyl',
     hJb_3.hk22.mono hsub_cyl', hJb_3.hk23.mono hsub_cyl', hJb_3.hk33.mono hsub_cyl',
     hJb_3.hw1.mono hsub_cyl', hJb_3.hb22.mono hsub_cyl', hJb_3.hb23.mono hsub_cyl',
     hJb_3.hh22.mono hsub_cyl', hJb_3.hh23.mono hsub_cyl', hJb_3.hh33.mono hsub_cyl',
     hJb_3.hw2.mono hsub_cyl', hJb_3.hb32.mono hsub_cyl', hJb_3.hb33.mono hsub_cyl',
     hJb_3.htau3.mono hsub_cyl'⟩
  have hΩe_pos : ∀ w ∈ W_col, 0 < J_end.Ω₀ w := fun w hw =>
    (hstage0 w hw).1 ▸ hΩb_pos w (hsub_cyl' hw)
  have hg22e_pos : ∀ w ∈ W_col, 0 < J_end.g22 w := fun w hw =>
    (hstage0 w hw).2.1 ▸ hg22b_pos w (hsub_cyl' hw)
  have hdete_pos : ∀ w ∈ W_col, 0 < J_end.g22 w * J_end.g33 w - (J_end.g23 w) ^ 2 := fun w hw => by
    obtain ⟨_, h2, h3, h4⟩ := hstage0 w hw
    rw [← h2, ← h3, ← h4]; exact hdetb_pos w (hsub_cyl' hw)
  let U_e := jetDoubleNullDomain4 (v₀ - δ) (v₀ + δ) J_end
  have hUe_open : IsOpen U_e := isOpen_jetDoubleNullDomain4 hJe_W3
  have hje_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ 3 (fun u => jetDoubleNullMetric4 J_end u a b) U_e :=
    fun a b => (contDiffOn_jetDoubleNullMetric4 hJe_W3 a b).mono fun _ hu => hu.1
  have hRic_and_dRic_e : ∀ w ∈ W_col, w 0 = 0 →
      (∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_end) w μ ν = 0) ∧
      (pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 2 2) w = 0 ∧
       pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 2 3) w = 0 ∧
       pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u 0 1) w = 0) := by
    intro w hw hw0
    obtain ⟨Ω_loc, Rem, hΩ_loc_open, hw_loc, hΩ_loc_sub, _, hRem_cd, hoscul, hRem11_0⟩ :=
      hlocal_oscul w hw hw0
    have hw_Ue : w ∈ U_e :=
      mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22e_pos w hw) (hdete_pos w hw)
    let Ω' := Ω_loc ∩ U_e
    have hΩ'_open : IsOpen Ω' := hΩ_loc_open.inter hUe_open
    have hw_Ω' : w ∈ Ω' := ⟨hw_loc, hw_Ue⟩
    have hht_cd3 : ∀ a b : Fin 4, ContDiffOn ℝ 3 (fun u => h_target u a b) Ω_loc :=
      fun a b => ((hht_cd_Ω a b).of_le h3_le_k3).mono hΩ_loc_sub
    obtain ⟨hjet2_Ω', hp3_Ω'⟩ :=
      metricJet2EqAt4_and_pderiv3_of_sub_coord0_pow3 hΩ'_open
        (fun a b => (hht_cd3 a b).mono inter_subset_left)
        (fun a b => (hje_cd a b).mono inter_subset_right)
        (fun a b => (hRem_cd a b).mono inter_subset_left)
        (fun a b u hu => hoscul a b u hu.1)
    have hric_w : ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_end) w μ ν = 0 := fun μ ν => by
      have hric_eq := ricci4_eq_of_jet2_eq
        (fun a b => ((hht_cd3 a b).contDiffAt (hΩ_loc_open.mem_nhds hw_loc)).of_le (by norm_num))
        (fun a b => ((hje_cd a b).contDiffAt (hUe_open.mem_nhds hw_Ue)).of_le (by norm_num))
        (hht_det_Ω w (hΩ_loc_sub hw_loc)) (hjet2_Ω' w hw_Ω' hw0) μ ν
      exact hric_eq.symm.trans (hht_ric_Ω w (hΩ_loc_sub hw_loc) μ ν)
    have hht_pric0 : ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 h_target u μ ν) w = 0 := by
      intro μ ν
      have hev : (fun u => ricci4 h_target u μ ν) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ_loc_open.mem_nhds hw_loc] with u hu using
          hht_ric_Ω u (hΩ_loc_sub hu) μ ν
      rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_const]
    have htab := fun μ ν => pderiv4_zero_ricci4_sub_of_jet2_eq_on_H hΩ'_open
      (fun a b => (hht_cd3 a b).mono inter_subset_left)
      (fun a b => (hje_cd a b).mono inter_subset_right)
      (fun u hu => hht_symm_Ω u (hΩ_loc_sub hu.1))
      (fun u hu => (isLorentzian_jetDoubleNullMetric4 hΩe_pos u hu.2).isSymm)
      (fun u hu => hht_det_Ω u (hΩ_loc_sub hu.1))
      (fun u hu => det_jetDoubleNullMetric4_ne_zero hΩe_pos hu.2)
      hjet2_Ω' hw_Ω' hw0
      (ne_of_gt (hΩe_pos w hw)) (ne_of_gt (hdete_pos w hw))
      (jetDoubleNullMetric4_at_zero J_end hw0) μ ν
    have h22 := htab 2 2
    have h23 := htab 2 3
    have h01 := htab 0 1
    dsimp only at h22 h23 h01
    simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, and_self, true_or,
      ↓reduceIte, Matrix.of_apply, hht_pric0 2 2, hht_pric0 2 3, hht_pric0 0 1,
      hp3_Ω' w hw_Ω' hw0 1 1, hRem11_0 w hw_loc hw0, mul_zero, neg_zero, zero_div] at h22 h23 h01
    exact ⟨hric_w, by linarith, by linarith, by linarith⟩
  have hv₀_W : v₀ ∈ Ioo (v₀ - δ) (v₀ + δ) := ⟨by linarith, by linarith⟩
  have heq6 : JetDataEqOnStage6_4 W_col J_bridge J_end :=
    unique_twoJet_of_trace hW_col_open Subset.rfl
      (fun _ hu => projH4_mem_cylH4.mpr hu)
      (fun _ hz _ hs => rayToZ4_mem_cylH4 hv₀_W hs hz)
      hJb_W3 hJe_W3
      (fun w hw => hΩb_pos w (hsub_cyl' hw))
      (fun w hw => hg22b_pos w (hsub_cyl' hw))
      (fun w hw => hdetb_pos w (hsub_cyl' hw))
      hΩe_pos hg22e_pos hdete_pos
      (fun w hw => hproj_b w (hsub_cyl' hw))
      (fun w hw => hJe_proj w (hsub_cyl hw))
      hstage0 hinit
      (fun w hw hw0 μ ν => hRic_b w (hsub_cyl' hw) hw0 μ ν)
      (fun w hw hw0 => (hRic_and_dRic_e w hw hw0).1)
      (fun w hw hw0 => hdRic_b w (hsub_cyl' hw) hw0)
      (fun w hw hw0 => (hRic_and_dRic_e w hw hw0).2)
  refine ⟨⟨W_out, hW_part⟩, heq6, fun z hz0 hzv hzρ j hj μ ν => ?_⟩
  have habs := abs_lt.mp hzv
  have hz_W : z ∈ W_col := ⟨⟨by linarith, by linarith⟩, hzρ⟩
  have h1 := iteratedFDeriv_jetDoubleNullMetric4_eq_of_stage6_on_open
    hW_col_open Subset.rfl (fun _ hu => projH4_mem_cylH4.mpr hu)
    (hJb_W3.of_le (by norm_num)) (hJe_W3.of_le (by norm_num)) heq6 hz_W hz0 hj μ ν
  obtain ⟨Ω_loc, Rem, hΩ_loc_open, hz_loc, hΩ_loc_sub, hΩ_loc_W, hRem_cd, hoscul, _⟩ :=
    hlocal_oscul z hz_W hz0
  have h2 := iteratedFDeriv_eq_of_sub_coord0_cube hΩ_loc_open
    (((hht_cd_Ω μ ν).of_le h2_le_k3).mono hΩ_loc_sub)
    ((contDiffOn_jetDoubleNullMetric4 (hJe_W3.of_le (by norm_num)) μ ν).mono hΩ_loc_W)
    ((hRem_cd μ ν).of_le (by norm_num))
    (fun w hw => hoscul μ ν w hw)
    hz_loc hz0 hj
  exact h1.trans h2.symm

end TruthMines.SubextremalKerrHorizonGluing
