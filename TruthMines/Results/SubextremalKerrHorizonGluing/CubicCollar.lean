module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarTaylor

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 2B. Unified Cubic Collar Builder (`doubleNullCubicCollar4`) -/

lemma contDiffOn_nullSlicePhi1 (r : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u)
    (hΦ₀_cd : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi))
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΩ₀_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Ω₀ (cylH4 v_lo v_hi))
    (hΩ₀_ne : ∀ u ∈ cylH4 v_lo v_hi, Ω₀ u ≠ 0)
    (hdet0 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u) *
        slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u) -
        (slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u)) ^ 2 ≠ 0)
    (hcr : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (basisVec4 1) (sliceTangentVec4 Φ₀ 1 u) ≠ 0) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (nullSlicePhi1 g_K Φ₀ Ω₀) (cylH4 v_lo v_hi) := by
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec4 → F},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 hΦ₀_cd i
  have hΦ₀_r : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi) :=
    hΦ₀_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ r)))
  have hΦ₀p_cd := hcd_p hΦ₀_r
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hΦ₀_proj]; exact hΦ₀_maps hw
  have hsp_cd : ∀ {A B : Vec4 → Vec4},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) A (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) B (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun w => slicePair4 g_K Φ₀ (projH4 w) (A (projH4 w)) (B (projH4 w)))
        (cylH4 v_lo v_hi) := fun hA hB => by
    have hc := contDiffOn_slicePair4 hgK_cd hΦ₀p_cd hΦ₀p_maps (hcd_p hA) (hcd_p hB)
    exact hc.congr fun w _ => by simp [slicePair4_projH4]
  have hg22_cd := hsp_cd (hV_cd 2) (hV_cd 2)
  have hg23_cd := hsp_cd (hV_cd 2) (hV_cd 3)
  have hg33_cd := hsp_cd (hV_cd 3) (hV_cd 3)
  have hΔ_cd := (hg22_cd.mul hg33_cd).sub (hg23_cd.pow 2)
  have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
        slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 3 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
        (slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2 ≠ 0 :=
    fun w hw => hdet0 (projH4 w) (projH4_mem_cylH4.mpr hw)
  have her2_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd 2)
  have her3_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd 3)
  have hcr_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd 1)
  have hc2_cd := ((hg33_cd.mul her2_cd).sub (hg23_cd.mul her3_cd)).div hΔ_cd hΔ_ne
  have hc3_cd := ((hg23_cd.neg.mul her2_cd).add (hg22_cd.mul her3_cd)).div hΔ_cd hΔ_ne
  have herp_cd := ((contDiffOn_const (c := basisVec4 1)).sub
    (hc2_cd.smul (hcd_p (hV_cd 2)))).sub (hc3_cd.smul (hcd_p (hV_cd 3)))
  have hΩp_cd := hcd_p hΩ₀_cd
  let Et : Vec4 → Vec4 := fun w =>
    let p := projH4 w
    let V₁ := sliceTangentVec4 Φ₀ 1 p
    let V₂ := sliceTangentVec4 Φ₀ 2 p
    let V₃ := sliceTangentVec4 Φ₀ 3 p
    let g22 := slicePair4 g_K Φ₀ p V₂ V₂
    let g23 := slicePair4 g_K Φ₀ p V₂ V₃
    let g33 := slicePair4 g_K Φ₀ p V₃ V₃
    let Δ₀ := g22 * g33 - g23 ^ 2
    let er := basisVec4 1
    let er2 := slicePair4 g_K Φ₀ p er V₂
    let er3 := slicePair4 g_K Φ₀ p er V₃
    let c2 := (g33 * er2 - g23 * er3) / Δ₀
    let c3 := (-g23 * er2 + g22 * er3) / Δ₀
    let er_perp := er - c2 • V₂ - c3 • V₃
    let cr := slicePair4 g_K Φ₀ p er V₁
    (-2 * (Ω₀ p) ^ 2 / cr) • er_perp
  have hEt_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Et (cylH4 v_lo v_hi) :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul (hΩp_cd.pow 2)).div hcr_cd
      (fun w hw => hcr (projH4 w) (projH4_mem_cylH4.mpr hw))).smul herp_cd
  have hEt_proj : ∀ w : Vec4, Et (projH4 w) = Et w := fun w => by simp [Et]
  have hEt_pair : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun w => slicePair4 g_K Φ₀ (projH4 w) (Et w) (Et w)) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 hgK_cd hΦ₀p_cd hΦ₀p_maps hEt_cd hEt_cd).congr
      fun w _ => by simp [slicePair4_projH4]
  exact hEt_cd.add ((hEt_pair.div (contDiffOn_const.mul (hΩp_cd.pow 2))
    (fun w hw => mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (hΩ₀_ne (projH4 w) (projH4_mem_cylH4.mpr hw))))).smul (hcd_p (hV_cd 1)))

lemma gramSolve4_projH4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (Ω₀ : Vec4 → ℝ)
    (w : Vec4) (a₀ a₁ a₂ a₃ : ℝ) :
    gramSolve4 g_K Φ₀ Ω₀ (projH4 w) a₀ a₁ a₂ a₃ = gramSolve4 g_K Φ₀ Ω₀ w a₀ a₁ a₂ a₃ := by
  simp [gramSolve4]

lemma contDiffOn_gramSolve4 (r : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ a₀ a₁ a₂ a₃ : Vec4 → ℝ}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u)
    (hΦ₀_cd : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi))
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΩ₀_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Ω₀ (cylH4 v_lo v_hi))
    (hΩ₀_ne : ∀ u ∈ cylH4 v_lo v_hi, Ω₀ u ≠ 0)
    (hdet0 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u) *
        slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u) -
        (slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u)) ^ 2 ≠ 0)
    (hcr : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (basisVec4 1) (sliceTangentVec4 Φ₀ 1 u) ≠ 0)
    (ha₀ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) a₀ (cylH4 v_lo v_hi))
    (ha₁ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) a₁ (cylH4 v_lo v_hi))
    (ha₂ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) a₂ (cylH4 v_lo v_hi))
    (ha₃ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) a₃ (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun w => gramSolve4 g_K Φ₀ Ω₀ w (a₀ w) (a₁ w) (a₂ w) (a₃ w)) (cylH4 v_lo v_hi) := by
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec4 → F},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hΦ₁_cd := contDiffOn_nullSlicePhi1 r hgK_cd hΦ₀_proj hΦ₀_cd hΦ₀_maps hΩ₀_cd hΩ₀_ne hdet0 hcr
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 hΦ₀_cd i
  have hΦ₀_r : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi) :=
    hΦ₀_cd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ r)))
  have hΦ₀p_cd := hcd_p hΦ₀_r
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hΦ₀_proj]; exact hΦ₀_maps hw
  have hsp_cd : ∀ {A B : Vec4 → Vec4},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) A (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) B (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun w => slicePair4 g_K Φ₀ (projH4 w) (A (projH4 w)) (B (projH4 w)))
        (cylH4 v_lo v_hi) := fun hA hB => by
    have hc := contDiffOn_slicePair4 hgK_cd hΦ₀p_cd hΦ₀p_maps (hcd_p hA) (hcd_p hB)
    exact hc.congr fun w _ => by simp [slicePair4_projH4]
  have hg22_cd := hsp_cd (hV_cd 2) (hV_cd 2)
  have hg23_cd := hsp_cd (hV_cd 2) (hV_cd 3)
  have hg33_cd := hsp_cd (hV_cd 3) (hV_cd 3)
  have hΔ_cd := (hg22_cd.mul hg33_cd).sub (hg23_cd.pow 2)
  have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
        slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 3 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
        (slicePair4 g_K Φ₀ (projH4 w)
          (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2 ≠ 0 :=
    fun w hw => hdet0 (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hΩp_cd := hcd_p hΩ₀_cd
  have h2Ω_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun w => 2 * (Ω₀ (projH4 w)) ^ 2) (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul (hΩp_cd.pow 2)
  have h2Ω_ne : ∀ w ∈ cylH4 v_lo v_hi, 2 * (Ω₀ (projH4 w)) ^ 2 ≠ 0 := fun w hw =>
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ₀_ne (projH4 w) (projH4_mem_cylH4.mpr hw)))
  exact ((((ha₁.neg.div h2Ω_cd h2Ω_ne).smul (hcd_p hΦ₁_cd)).add
    ((ha₀.neg.div h2Ω_cd h2Ω_ne).smul (hcd_p (hV_cd 1)))).add
    ((((hg33_cd.mul ha₂).sub (hg23_cd.mul ha₃)).div hΔ_cd hΔ_ne).smul (hcd_p (hV_cd 2)))).add
    ((((hg23_cd.neg.mul ha₂).add (hg22_cd.mul ha₃)).div hΔ_cd hΔ_ne).smul (hcd_p (hV_cd 3)))

/-- Constant-drift `Fin 1` linear operator `y ↦ κ • y` for `solveConstKappaVODE`. -/
def constKappaFin1ODE_A4 (κ : ℝ) : Vec4 → ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) :=
  fun _ => κ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

/-- Zero-loss scalar linear `v`-ODE solver on `cylH4 v_lo v_hi` (`v₀ ∈ Ioo v_lo v_hi`):
solves `pderiv4 1 q z = κ * q z + F (projH4 z)` with `q|_{v = v₀} = q0 (projH4 z)`. -/
def solveConstKappaVODE {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi) (κ : ℝ)
    (F : Vec4 → ℝ) (hF : ContinuousOn (fun z => F (projH4 z)) (cylH4 v_lo v_hi))
    (q0 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  have hF_vec : ContinuousOn (fun w (_ : Fin 1) => F (projH4 w)) (cylH4 v_lo v_hi) :=
    continuousOn_pi.mpr fun _ => hF
  solveLinearVODE hv₀ (hA := (continuousOn_const : ContinuousOn (constKappaFin1ODE_A4 κ) _))
    hF_vec (fun w (_ : Fin 1) => q0 (projH4 w)) z 0

lemma solveConstKappaVODE_spec {s : ℕ} {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi) (κ : ℝ)
    {F q0 : Vec4 → ℝ}
    (hF_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) F (cylH4 v_lo v_hi))
    (hq0_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) q0 (cylH4 v_lo v_hi)) :
    let hFp_cont : ContinuousOn (fun z => F (projH4 z)) (cylH4 v_lo v_hi) :=
      (cd_projH4 hF_s).continuousOn
    let q := solveConstKappaVODE hv₀ κ F hFp_cont q0
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) q (cylH4 v_lo v_hi) ∧
    (∀ z : Vec4, q (projH4 z) = q z) ∧
    (∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → z 1 = v₀ → q z = q0 z) ∧
    (1 ≤ s → ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 → pderiv4 1 q z = κ * q z + F z) := by
  intro hFp_cont q
  have hA_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (constKappaFin1ODE_A4 κ) (cylH4 v_lo v_hi) :=
    contDiffOn_const
  have hF_vec_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun w (_ : Fin 1) => F (projH4 w)) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun _ => cd_projH4 hF_s
  have hy0_s : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (fun w (_ : Fin 1) => q0 (projH4 w)) (cylH4 v_lo v_hi) :=
    contDiffOn_vecFinField fun _ => cd_projH4 hq0_s
  let Q := solveLinearVODE hv₀ hA_s.continuousOn hF_vec_s.continuousOn
    (fun w (_ : Fin 1) => q0 (projH4 w))
  have hQ_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) Q (cylH4 v_lo v_hi) :=
    contDiffOn_solveLinearVODE hv₀ hA_s hF_vec_s hy0_s
  refine ⟨contDiffOn_pi.mp hQ_cd 0, ?_, ?_, ?_⟩
  · intro z
    exact congr_fun (solveLinearVODE_projH4 hv₀ hA_s.continuousOn hF_vec_s.continuousOn
      (fun w (_ : Fin 1) => q0 (projH4 w)) z) 0
  · intro z hz hz0 hz1
    have hmz : mkVec4 0 v₀ (z 2) (z 3) = z := by ext i; fin_cases i <;> simp [hz0, hz1]
    have hQv := solveLinearVODE_at_v0 hv₀ hA_s.continuousOn hF_vec_s.continuousOn
      (fun w (_ : Fin 1) => q0 (projH4 w)) hz hz1
    rw [hmz] at hQv
    change Q z 0 = q0 z
    simpa [projH4_eq_self hz0] using congr_fun hQv 0
  · intro hs1 z hz hz0
    have hpQ := pderiv4_one_solveLinearVODE hs1 hv₀ hA_s hF_vec_s hy0_s hz 0
    have hQq : Q z 0 = q z := rfl
    change pderiv4 1 q z = _ at hpQ
    simp only [constKappaFin1ODE_A4, _root_.smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, hQq, projH4_eq_self hz0] at hpQ
    exact hpQ

/-- Continuous linear `(X, Y)`-rescaling `(u, v, X, Y) ↦ (u, v, c * X, c * Y)`. -/
def scaleXY4CLM (c : ℝ) : Vec4 →L[ℝ] Vec4 :=
  (coordCLM4 0).smulRight (basisVec4 0) +
    (coordCLM4 1).smulRight (basisVec4 1) +
    (c • coordCLM4 2).smulRight (basisVec4 2) +
    (c • coordCLM4 3).smulRight (basisVec4 3)

@[simp] lemma scaleXY4CLM_apply (c : ℝ) (w : Vec4) :
    scaleXY4CLM c w = mkVec4 (w 0) (w 1) (c * w 2) (c * w 3) := by
  ext i; fin_cases i <;> simp [scaleXY4CLM, coordCLM4_apply, basisVec4_apply]

/-- Scaled `u`-slab `{w : Vec4 | |w 0| < ε_u ∧ w 1 ∈ Ioo v_lo v_hi ∧ (w 2)² + (w 3)² < 4 * c²}`. -/
def scaledSlabCylH4 (c ε_u v_lo v_hi : ℝ) : Set Vec4 :=
  {w : Vec4 | |w 0| < ε_u ∧ w 1 ∈ Ioo v_lo v_hi ∧ (w 2) ^ 2 + (w 3) ^ 2 < 4 * c ^ 2}

lemma isOpen_scaledSlabCylH4 (c ε_u v_lo v_hi : ℝ) :
    IsOpen (scaledSlabCylH4 c ε_u v_lo v_hi) := by
  have h0 : IsOpen {w : Vec4 | |w 0| < ε_u} :=
    isOpen_lt (continuous_abs.comp (coordCLM4 0).continuous) continuous_const
  have h1 : IsOpen {w : Vec4 | w 1 ∈ Ioo v_lo v_hi} :=
    isOpen_Ioo.preimage (coordCLM4 1).continuous
  have h2 : IsOpen {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 < 4 * c ^ 2} :=
    isOpen_lt (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
      continuous_const
  exact h0.inter (h1.inter h2)

/-- Three-step 1D `u³`-Hadamard division on `scaledSlabCylH4 c ε_u v_lo v_hi` (`0 < c`, `r ≥ 3`). -/
lemma hadamard_coord0_cube_on_scaled_slab {r : ℕ} (hr : 3 ≤ r) {c ε_u v_lo v_hi : ℝ}
    (hc : 0 < c) (hε_u : 0 < ε_u)
    {F : Vec4 → ℝ}
    (hF : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) F (scaledSlabCylH4 c ε_u v_lo v_hi))
    (hF0 : ∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, w 0 = 0 → F w = 0)
    (hF1 : ∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, w 0 = 0 → pderiv4 0 F w = 0)
    (hF2 : ∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, w 0 = 0 → pderiv4 0 (pderiv4 0 F) w = 0) :
    ∃ Rem : Vec4 → ℝ,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) Rem (scaledSlabCylH4 c ε_u v_lo v_hi) ∧
      (∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, F w = (w 0) ^ 3 * Rem w) ∧
      (∀ w ∈ scaledSlabCylH4 c ε_u v_lo v_hi, w 0 = 0 →
        6 * Rem w = pderiv4 0 (pderiv4 0 (pderiv4 0 F)) w) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hmaps_to : MapsTo (scaleXY4CLM c) (slabCylH4 ε_u v_lo v_hi)
      (scaledSlabCylH4 c ε_u v_lo v_hi) := by
    intro w ⟨⟨hv, hρ⟩, hu⟩
    refine ⟨abs_lt.mpr (by simpa using hu), by simpa using hv, ?_⟩
    simp only [scaleXY4CLM_apply, mkVec4_two, mkVec4_three]
    nlinarith [sq_pos_of_pos hc]
  have hmaps_inv : MapsTo (scaleXY4CLM c⁻¹) (scaledSlabCylH4 c ε_u v_lo v_hi)
      (slabCylH4 ε_u v_lo v_hi) := by
    intro z ⟨hu, hv, hρ⟩
    refine ⟨⟨by simpa using hv, ?_⟩, by simpa using abs_lt.mp hu⟩
    simp only [scaleXY4CLM_apply, mkVec4_two, mkVec4_three]
    have h1 : (c⁻¹ * z 2) ^ 2 + (c⁻¹ * z 3) ^ 2 = ((z 2) ^ 2 + (z 3) ^ 2) / c ^ 2 := by
      field_simp [hc_ne]
    rw [h1, div_lt_iff₀ (sq_pos_of_pos hc)]
    exact hρ
  have hleft_inv : ∀ z : Vec4, scaleXY4CLM c (scaleXY4CLM c⁻¹ z) = z := fun z => by
    ext i; fin_cases i <;> simp [scaleXY4CLM_apply, mul_inv_cancel_left₀ hc_ne]
  have hp0_scale : ∀ {G : Vec4 → ℝ} {w : Vec4},
      DifferentiableAt ℝ G (scaleXY4CLM c w) →
      pderiv4 0 (fun u => G (scaleXY4CLM c u)) w = pderiv4 0 G (scaleXY4CLM c w) := by
    intro G w hdG
    unfold pderiv4
    change fderiv ℝ (G ∘ ⇑(scaleXY4CLM c)) w (basisVec4 0) = fderiv ℝ G (scaleXY4CLM c w) (basisVec4 0)
    rw [fderiv_comp w hdG (scaleXY4CLM c).differentiableAt, (scaleXY4CLM c).fderiv]
    have hb0 : scaleXY4CLM c (basisVec4 0) = basisVec4 0 := by
      ext i; fin_cases i <;> simp [scaleXY4CLM_apply, basisVec4_apply]
    simp [hb0]
  have hopen_sc := isOpen_scaledSlabCylH4 c ε_u v_lo v_hi
  let Fc : Vec4 → ℝ := fun w => F (scaleXY4CLM c w)
  have hFc_cd : ContDiffOn ℝ (((r + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) Fc (slabCylH4 ε_u v_lo v_hi) :=
    hF.comp (scaleXY4CLM c).contDiff.contDiffOn hmaps_to
  have hdF : ∀ z ∈ scaledSlabCylH4 c ε_u v_lo v_hi, DifferentiableAt ℝ F z := fun z hz =>
    ((hF.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))).contDiffAt
      (hopen_sc.mem_nhds hz)).differentiableAt one_ne_zero
  have hpF_cd2 : ContDiffOn ℝ 2 (pderiv4 0 F) (scaledSlabCylH4 c ε_u v_lo v_hi) :=
    contDiffOn_pderiv4_of_open 2 0 hopen_sc
      (hF.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
  have hdpF : ∀ z ∈ scaledSlabCylH4 c ε_u v_lo v_hi, DifferentiableAt ℝ (pderiv4 0 F) z :=
    fun z hz => ((hpF_cd2.of_le (by norm_num)).contDiffAt (hopen_sc.mem_nhds hz)).differentiableAt
      one_ne_zero
  have hp2F_cd1 : ContDiffOn ℝ 1 (pderiv4 0 (pderiv4 0 F)) (scaledSlabCylH4 c ε_u v_lo v_hi) :=
    contDiffOn_pderiv4_of_open 1 0 hopen_sc (by simpa using hpF_cd2)
  have hdp2F : ∀ z ∈ scaledSlabCylH4 c ε_u v_lo v_hi,
      DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 F)) z := fun z hz =>
    (hp2F_cd1.contDiffAt (hopen_sc.mem_nhds hz)).differentiableAt one_ne_zero
  have hopen_sl := isOpen_slabCylH4 ε_u v_lo v_hi
  have hp1_Fc : ∀ w ∈ slabCylH4 ε_u v_lo v_hi, pderiv4 0 Fc w = pderiv4 0 F (scaleXY4CLM c w) :=
    fun w hw => hp0_scale (hdF _ (hmaps_to hw))
  have hp2_Fc : ∀ w ∈ slabCylH4 ε_u v_lo v_hi,
      pderiv4 0 (pderiv4 0 Fc) w = pderiv4 0 (pderiv4 0 F) (scaleXY4CLM c w) := by
    intro w hw
    have hev : pderiv4 0 Fc =ᶠ[𝓝 w] fun u => pderiv4 0 F (scaleXY4CLM c u) := by
      filter_upwards [hopen_sl.mem_nhds hw] with u hu using hp1_Fc u hu
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    exact hp0_scale (hdpF _ (hmaps_to hw))
  have hp3_Fc : ∀ w ∈ slabCylH4 ε_u v_lo v_hi,
      pderiv4 0 (pderiv4 0 (pderiv4 0 Fc)) w =
        pderiv4 0 (pderiv4 0 (pderiv4 0 F)) (scaleXY4CLM c w) := by
    intro w hw
    have hev : pderiv4 0 (pderiv4 0 Fc) =ᶠ[𝓝 w]
        fun u => pderiv4 0 (pderiv4 0 F) (scaleXY4CLM c u) := by
      filter_upwards [hopen_sl.mem_nhds hw] with u hu using hp2_Fc u hu
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    exact hp0_scale (hdp2F _ (hmaps_to hw))
  obtain ⟨Rem_c, hRem_c_cd, hRem_c_eq, hRem_c_0⟩ :=
    hadamard_coord0_cube_on_slab hr hε_u hFc_cd
      (fun w hw hw0 => hF0 _ (hmaps_to hw) (by simp [scaleXY4CLM_apply, hw0]))
      (fun w hw hw0 => by
        rw [hp1_Fc w hw]; exact hF1 _ (hmaps_to hw) (by simp [scaleXY4CLM_apply, hw0]))
      (fun w hw hw0 => by
        rw [hp2_Fc w hw]; exact hF2 _ (hmaps_to hw) (by simp [scaleXY4CLM_apply, hw0]))
  refine ⟨fun z => Rem_c (scaleXY4CLM c⁻¹ z),
    hRem_c_cd.comp (scaleXY4CLM c⁻¹).contDiff.contDiffOn hmaps_inv,
    fun z hz => ?_, fun z hz hz0 => ?_⟩
  · have h := hRem_c_eq (scaleXY4CLM c⁻¹ z) (hmaps_inv hz)
    dsimp [Fc] at h
    rw [hleft_inv z] at h
    simpa [scaleXY4CLM_apply] using h
  · have h := hRem_c_0 (scaleXY4CLM c⁻¹ z) (hmaps_inv hz) (by simp [scaleXY4CLM_apply, hz0])
    rw [hp3_Fc (scaleXY4CLM c⁻¹ z) (hmaps_inv hz), hleft_inv z] at h
    exact h

/-- Explicit cofactor formula for the `4 × 4` Jacobian determinant `(jacobianMat4 Ψ p).det` along
`{p 0 = 0}` whenever `∂₀ Ψ(p) = nullSlicePhi1 g_K Φ₀ Ω₀ p` and `∂_j Ψ(p) = sliceTangentVec4 Φ₀ j p`
(`j ∈ {1, 2, 3}`):
`(jacobianMat4 Ψ p).det = (2 * Ω₀(p)² / ⟨e_r, V₁⟩) * det_{(0, 2, 3)} [V₁, V₂, V₃]`. -/
lemma det_jacobian_nullSlice_on_H {g_K : Sym2Field4} {Φ₀ Ψ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ}
    {p : Vec4} (hp0 : p 0 = 0)
    (hp0_Ψ : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ w α) p = nullSlicePhi1 g_K Φ₀ Ω₀ p α)
    (hpj_Ψ : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ w α) p = sliceTangentVec4 Φ₀ j p α) :
    let V₁ := sliceTangentVec4 Φ₀ 1 p
    let V₂ := sliceTangentVec4 Φ₀ 2 p
    let V₃ := sliceTangentVec4 Φ₀ 3 p
    let cr := slicePair4 g_K Φ₀ p (basisVec4 1) V₁
    (jacobianMat4 Ψ p).det =
      (2 * (Ω₀ p) ^ 2 / cr) *
        (V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
         V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
         V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)) := by
  intro V₁ V₂ V₃ cr
  have hpp : projH4 p = p := projH4_eq_self hp0
  let g22 := slicePair4 g_K Φ₀ p V₂ V₂
  let g23 := slicePair4 g_K Φ₀ p V₂ V₃
  let g33 := slicePair4 g_K Φ₀ p V₃ V₃
  let Δ₀ := g22 * g33 - g23 ^ 2
  let er := basisVec4 1
  let er2 := slicePair4 g_K Φ₀ p er V₂
  let er3 := slicePair4 g_K Φ₀ p er V₃
  let c2 := (g33 * er2 - g23 * er3) / Δ₀
  let c3 := (-g23 * er2 + g22 * er3) / Δ₀
  let er_perp := er - c2 • V₂ - c3 • V₃
  let E_tilde := (-2 * (Ω₀ p) ^ 2 / cr) • er_perp
  let lam := slicePair4 g_K Φ₀ p E_tilde E_tilde / (4 * (Ω₀ p) ^ 2)
  have hΦ₁_eq : nullSlicePhi1 g_K Φ₀ Ω₀ p = E_tilde + lam • V₁ := by
    simp only [nullSlicePhi1, hpp]
    rfl
  have hJ : jacobianMat4 Ψ p =
      Matrix.of (fun α j : Fin 4 =>
        if j = 0 then (E_tilde α + lam * V₁ α)
        else if j = 1 then V₁ α
        else if j = 2 then V₂ α
        else V₃ α) := by
    ext α j
    dsimp only [jacobianMat4, Matrix.of_apply]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hp0_Ψ α, hΦ₁_eq, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
    · simp [hpj_Ψ 1 (by decide) α, V₁]
    · simp [hpj_Ψ 2 (by decide) α, V₂]
    · simp [hpj_Ψ 3 (by decide) α, V₃]
  rw [hJ, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.reduceCastSucc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    Fin.isValue, Fin.reduceEq, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, ↓reduceIte,
    E_tilde, er_perp, er, basisVec4_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  norm_num
  ring

/-- Bundled geometric hypotheses on a `C^∞` outgoing characteristic null slice
`Φ₀ : Vec4 → Vec4` in an open convex Einstein-vacuum domain `(U_K, g_K)` along `cylH4 v_lo v_hi`
(`v₀ ∈ Ioo v_lo v_hi`) with constant generator non-affinity `κ : ℝ`. -/
structure OutgoingNullSliceData4
    (v_lo v_hi v₀ κ : ℝ) (U_K : Set Vec4) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) : Prop where
  v₀_mem : v₀ ∈ Ioo v_lo v_hi
  isOpen_UK : IsOpen U_K
  convex_UK : Convex ℝ U_K
  gK_cd : ∀ (s : ℕ) (α β : Fin 4),
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K
  gK_symm : ∀ z ∈ U_K, (g_K z).IsSymm
  gK_det : ∀ z ∈ U_K, (g_K z).det ≠ 0
  gK_ric : ∀ z ∈ U_K, ∀ μ ν : Fin 4, ricci4 g_K z μ ν = 0
  Φ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u
  Φ₀_cd : ∀ s : ℕ, ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi)
  Φ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K
  null_11 : ∀ u ∈ cylH4 v_lo v_hi,
    slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 1 u) = 0
  null_12 : ∀ u ∈ cylH4 v_lo v_hi,
    slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 2 u) = 0
  null_13 : ∀ u ∈ cylH4 v_lo v_hi,
    slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 3 u) = 0
  g22_pos : ∀ u ∈ cylH4 v_lo v_hi,
    0 < slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u)
  det0_pos : ∀ u ∈ cylH4 v_lo v_hi,
    0 < slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u) *
          slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u) -
        (slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u)) ^ 2
  cr_pos : ∀ u ∈ cylH4 v_lo v_hi,
    0 < slicePair4 g_K Φ₀ u (basisVec4 1) (sliceTangentVec4 Φ₀ 1 u)
  orient_pos : ∀ u ∈ cylH4 v_lo v_hi,
    let V₁ := sliceTangentVec4 Φ₀ 1 u
    let V₂ := sliceTangentVec4 Φ₀ 2 u
    let V₃ := sliceTangentVec4 Φ₀ 3 u
    0 < V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
        V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
        V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)
  covAccel : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 →
    covAccel1Vec4 g_K Φ₀ p = κ • sliceTangentVec4 Φ₀ 1 p

lemma isOpen_inter_preimage_of_continuousOn {S U_K : Set Vec4} {Ψ : Vec4 → Vec4}
    (hS : IsOpen S) (hUK : IsOpen U_K) (hΨ : ContinuousOn Ψ S) :
    IsOpen {w ∈ S | Ψ w ∈ U_K} := by
  rw [isOpen_iff_mem_nhds]
  intro w ⟨hwS, hwU⟩
  exact Filter.inter_mem (hS.mem_nhds hwS)
    ((hΨ.continuousAt (hS.mem_nhds hwS)).preimage_mem_nhds (hUK.mem_nhds hwU))

lemma contDiffOn_pderiv0_pullback_projH4 (m : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ Ψ : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ (s : ℕ) (α β : Fin 4),
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΨ_cd : ContDiffOn ℝ (((m + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ (cylH4 v_lo v_hi))
    (hΨ_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Ψ p = Φ₀ p) (i j : Fin 4) :
    ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun u => pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j) (projH4 u))
      (cylH4 v_lo v_hi) := by
  let Ω_Ψ := {w ∈ cylH4 v_lo v_hi | Ψ w ∈ U_K}
  have hΩ_open : IsOpen Ω_Ψ :=
    isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 v_lo v_hi) hUK hΨ_cd.continuousOn
  have hpb_cd : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => pullbackSym2_4 Ψ g_K w i j) Ω_Ψ :=
    contDiffOn_pullbackSym2_4_nat (m + 1) hΩ_open
      (hΨ_cd.mono fun _ hw => hw.1) (fun _ hw => hw.2) (fun α β => hgK_cd (m + 1) α β) i j
  have hp1_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)) Ω_Ψ :=
    contDiffOn_pderiv4_of_open m 0 hΩ_open hpb_cd
  refine hp1_cd.comp contDiff_projH4.contDiffOn fun u hu => ?_
  have hp_mem : projH4 u ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hu
  exact ⟨hp_mem, by rw [hΨ_H (projH4 u) hp_mem (projH4_zero u)]; exact hΦ₀_maps hp_mem⟩

lemma contDiffOn_pderiv0_two_pullback_projH4 (m : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ Ψ : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ (s : ℕ) (α β : Fin 4),
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΨ_cd : ContDiffOn ℝ (((m + 3 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ (cylH4 v_lo v_hi))
    (hΨ_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Ψ p = Φ₀ p) (i j : Fin 4) :
    ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun u => pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)) (projH4 u))
      (cylH4 v_lo v_hi) := by
  let Ω_Ψ := {w ∈ cylH4 v_lo v_hi | Ψ w ∈ U_K}
  have hΩ_open : IsOpen Ω_Ψ :=
    isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 v_lo v_hi) hUK hΨ_cd.continuousOn
  have hpb_cd : ContDiffOn ℝ (((m + 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => pullbackSym2_4 Ψ g_K w i j) Ω_Ψ :=
    contDiffOn_pullbackSym2_4_nat (m + 2) hΩ_open
      (hΨ_cd.mono fun _ hw => hw.1) (fun _ hw => hw.2) (fun α β => hgK_cd (m + 2) α β) i j
  have hp1_cd : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)) Ω_Ψ :=
    contDiffOn_pderiv4_of_open (m + 1) 0 hΩ_open hpb_cd
  have hp2_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j))) Ω_Ψ :=
    contDiffOn_pderiv4_of_open m 0 hΩ_open hp1_cd
  refine hp2_cd.comp contDiff_projH4.contDiffOn fun u hu => ?_
  have hp_mem : projH4 u ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hu
  exact ⟨hp_mem, by rw [hΨ_H (projH4 u) hp_mem (projH4_zero u)]; exact hΦ₀_maps hp_mem⟩

lemma contDiffOn_pderiv0_three_pullback_projH4 (m : ℕ) {v_lo v_hi : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ Ψ : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ (s : ℕ) (α β : Fin 4),
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hΨ_cd : ContDiffOn ℝ (((m + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ (cylH4 v_lo v_hi))
    (hΨ_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → Ψ p = Φ₀ p) (i j : Fin 4) :
    ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun u => pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j))) (projH4 u))
      (cylH4 v_lo v_hi) := by
  let Ω_Ψ := {w ∈ cylH4 v_lo v_hi | Ψ w ∈ U_K}
  have hΩ_open : IsOpen Ω_Ψ :=
    isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 v_lo v_hi) hUK hΨ_cd.continuousOn
  have hpb_cd : ContDiffOn ℝ (((m + 3 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun w => pullbackSym2_4 Ψ g_K w i j) Ω_Ψ :=
    contDiffOn_pullbackSym2_4_nat (m + 3) hΩ_open
      (hΨ_cd.mono fun _ hw => hw.1) (fun _ hw => hw.2) (fun α β => hgK_cd (m + 3) α β) i j
  have hp1_cd : ContDiffOn ℝ (((m + 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)) Ω_Ψ :=
    contDiffOn_pderiv4_of_open (m + 2) 0 hΩ_open hpb_cd
  have hp2_cd : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j))) Ω_Ψ :=
    contDiffOn_pderiv4_of_open (m + 1) 0 hΩ_open hp1_cd
  have hp3_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w i j)))) Ω_Ψ :=
    contDiffOn_pderiv4_of_open m 0 hΩ_open hp2_cd
  refine hp3_cd.comp contDiff_projH4.contDiffOn fun u hu => ?_
  have hp_mem : projH4 u ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hu
  exact ⟨hp_mem, by rw [hΨ_H (projH4 u) hp_mem (projH4_zero u)]; exact hΦ₀_maps hp_mem⟩

/-- Continuous linear map projecting `u : Vec4` to the fixed sphere slice `initSlice4 v₀ u`?
Note `initSlice4 v₀ u = mkVec4 0 v₀ (u 2) (u 3)` is affine (`C^∞`) and maps `cylH4 v_lo v_hi` into
`cylH4 v_lo v_hi` whenever `v₀ ∈ Ioo v_lo v_hi`. -/
def collarInitSlice4 (v₀ : ℝ) (u : Vec4) : Vec4 :=
  mkVec4 0 v₀ (u 2) (u 3)

@[simp] lemma collarInitSlice4_projH4 (v₀ : ℝ) (u : Vec4) :
    collarInitSlice4 v₀ (projH4 u) = collarInitSlice4 v₀ u := by
  ext i; fin_cases i <;> simp [collarInitSlice4]

lemma collarInitSlice4_eq_self {v₀ : ℝ} {p : Vec4} (hp0 : p 0 = 0) (hp1 : p 1 = v₀) :
    collarInitSlice4 v₀ p = p := by
  ext i; fin_cases i <;> simp [collarInitSlice4, hp0, hp1]

lemma contDiff_collarInitSlice4 {s : WithTop ℕ∞} (v₀ : ℝ) :
    ContDiff ℝ s (collarInitSlice4 v₀) := by
  have hfn : collarInitSlice4 v₀ =
      fun u : Vec4 => mkVec4 0 v₀ 0 0 +
        ((coordCLM4 2).smulRight (basisVec4 2) + (coordCLM4 3).smulRight (basisVec4 3)) u := by
    ext u i; fin_cases i <;> simp [collarInitSlice4, coordCLM4_apply, basisVec4_apply]
  rw [hfn]
  exact contDiff_const.add
    (((coordCLM4 2).smulRight (basisVec4 2) + (coordCLM4 3).smulRight (basisVec4 3)).contDiff)

lemma mapsTo_collarInitSlice4 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi) :
    MapsTo (collarInitSlice4 v₀) (cylH4 v_lo v_hi) (cylH4 v_lo v_hi) := by
  intro u hu
  refine ⟨hv₀, ?_⟩
  simpa [collarInitSlice4] using hu.2

/-- Lapse profile `Ω₀(u) = exp((1/2) κ (u₁ - v₀))` for constant non-affinity `κ`. -/
def collarOmega0 (v₀ κ : ℝ) (u : Vec4) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * κ * (u 1 - v₀))

lemma collarOmega0_pos (v₀ κ : ℝ) (u : Vec4) : 0 < collarOmega0 v₀ κ u :=
  Real.exp_pos _

@[simp] lemma collarOmega0_projH4 (v₀ κ : ℝ) (u : Vec4) :
    collarOmega0 v₀ κ (projH4 u) = collarOmega0 v₀ κ u := by
  simp [collarOmega0]

lemma contDiff_collarOmega0 {s : WithTop ℕ∞} (v₀ κ : ℝ) :
    ContDiff ℝ s (collarOmega0 v₀ κ) :=
  Real.contDiff_exp.comp
    (contDiff_const.mul ((coordCLM4 1).contDiff.sub contDiff_const))

/-- Step-1 linear collar map `Φ_deg1(w) = Φ₀(projH4 w) + u • Φ₁(projH4 w)`. -/
def collarPhiDeg1 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) : Vec4 :=
  Φ₀ (projH4 w) + (w 0) • nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) (projH4 w)

/-- Stage-0/1/2 geometric quantities extracted from `(g_K, Φ₀, v₀, κ)` (independent of `w1_init, w2_init`). -/
def collarG22 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ 2 p) (sliceTangentVec4 Φ₀ 2 p)

def collarG23 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ 2 p) (sliceTangentVec4 Φ₀ 3 p)

def collarG33 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  slicePair4 g_K Φ₀ p (sliceTangentVec4 Φ₀ 3 p) (sliceTangentVec4 Φ₀ 3 p)

def collarDelta0 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  collarG22 g_K Φ₀ u * collarG33 g_K Φ₀ u - (collarG23 g_K Φ₀ u) ^ 2

def collarB12 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  let h1 := pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K
  let s2 := pderiv4 0 (fun w => h1 w 1 2) p
  let s3 := pderiv4 0 (fun w => h1 w 1 3) p
  (-(collarG33 g_K Φ₀ u * s2 - collarG23 g_K Φ₀ u * s3)) / collarDelta0 g_K Φ₀ u

def collarB13 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let p := projH4 u
  let h1 := pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K
  let s2 := pderiv4 0 (fun w => h1 w 1 2) p
  let s3 := pderiv4 0 (fun w => h1 w 1 3) p
  (-(-collarG23 g_K Φ₀ u * s2 + collarG22 g_K Φ₀ u * s3)) / collarDelta0 g_K Φ₀ u

def collarK22 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 2 2) (projH4 u)

def collarK23 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 2 3) (projH4 u)

def collarK33 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 3 3) (projH4 u)

/-- Step-2 orthogonal vector `Φ2_orth` killing `∂₀ h_{00}` and `∂₀ h_{0A}` (`A = 2, 3`). -/
def collarPhi2Orth (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : Vec4 :=
  let p := projH4 u
  let h1 := pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K
  gramSolve4 g_K Φ₀ (collarOmega0 v₀ κ) p
    (-(1 / 2 : ℝ) * pderiv4 0 (fun w => h1 w 0 0) p)
    0
    (-pderiv4 0 (fun w => h1 w 0 2) p)
    (-pderiv4 0 (fun w => h1 w 0 3) p)

def collarPhiBase2 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) : Vec4 :=
  collarPhiDeg1 v₀ κ g_K Φ₀ w +
    ((1 / 2 : ℝ) * (w 0) ^ 2) • collarPhi2Orth v₀ κ g_K Φ₀ (projH4 w)

def collarF2 (v₀ κ : ℝ) (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (u : Vec4) : ℝ :=
  let g22 := collarG22 g_K Φ₀ u
  let g23 := collarG23 g_K Φ₀ u
  let g33 := collarG33 g_K Φ₀ u
  let b12 := collarB12 v₀ κ g_K Φ₀ u
  let b13 := collarB13 v₀ κ g_K Φ₀ u
  (g22 * b12 ^ 2 + 2 * g23 * b12 * b13 + g33 * b13 ^ 2) -
    (1 / 2 : ℝ) * pderiv4 0 (pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiBase2 v₀ κ g_K Φ₀) g_K w 1 1)) (projH4 u)

lemma contDiffOn_collarBase2 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀) (s : ℕ) :
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarPhiDeg1 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarPhi2Orth v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarPhiBase2 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarF2 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) := by
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {g : Vec4 → F},
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hΦ₁_all : ∀ m : ℕ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
        (nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ)) (cylH4 v_lo v_hi) := fun m =>
    contDiffOn_nullSlicePhi1 m (hS.gK_cd m) hS.Φ₀_proj (hS.Φ₀_cd (m + 1)) hS.Φ₀_maps
      (contDiff_collarOmega0 v₀ κ).contDiffOn
      (fun u _ => (collarOmega0_pos v₀ κ u).ne')
      (fun u hu => (hS.det0_pos u hu).ne')
      (fun u hu => (hS.cr_pos u hu).ne')
  have hdeg1_all : ∀ m : ℕ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (collarPhiDeg1 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    fun m => (hcd_p (hS.Φ₀_cd m)).add ((contDiffOn_coord4 0 _).smul (hcd_p (hΦ₁_all m)))
  have hdeg1_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg1 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p _ hp0 => by simp [collarPhiDeg1, hp0, projH4_eq_self hp0]
  have hp1_deg1 : ∀ (m : ℕ) (i j : Fin 4),
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
        (fun u => pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j)
          (projH4 u)) (cylH4 v_lo v_hi) := fun m i j =>
    contDiffOn_pderiv0_pullback_projH4 m hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (hdeg1_all (m + 2)) hdeg1_H i j
  have h2orth_all : ∀ m : ℕ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (collarPhi2Orth v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    fun m => by
      have hc := contDiffOn_gramSolve4 m (hS.gK_cd m) hS.Φ₀_proj (hS.Φ₀_cd (m + 1)) hS.Φ₀_maps
        (contDiff_collarOmega0 v₀ κ).contDiffOn
        (fun u _ => (collarOmega0_pos v₀ κ u).ne')
        (fun u hu => (hS.det0_pos u hu).ne')
        (fun u hu => (hS.cr_pos u hu).ne')
        ((contDiffOn_const (c := -(1 / 2 : ℝ))).mul (hp1_deg1 m 0 0))
        (contDiffOn_const (c := (0 : ℝ)))
        (hp1_deg1 m 0 2).neg
        (hp1_deg1 m 0 3).neg
      exact hc.congr fun u _ => by simp [collarPhi2Orth, gramSolve4_projH4]
  have hbase2_all : ∀ m : ℕ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (collarPhiBase2 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    fun m => (hdeg1_all m).add
      ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 2)).smul (hcd_p (h2orth_all m)))
  have hbase2_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiBase2 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p hp hp0 => by simp [collarPhiBase2, hdeg1_H p hp hp0, hp0]
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 (hS.Φ₀_cd (s + 1)) i
  have hΦ₀p_cd := hcd_p (hS.Φ₀_cd s)
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hS.Φ₀_proj]; exact hS.Φ₀_maps hw
  have hg22_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarG22 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd s) hΦ₀p_cd hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 2))).congr
      fun u _ => by simp [collarG22, slicePair4_projH4]
  have hg23_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarG23 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd s) hΦ₀p_cd hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG23, slicePair4_projH4]
  have hg33_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarG33 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd s) hΦ₀p_cd hΦ₀p_maps (hcd_p (hV_cd 3)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG33, slicePair4_projH4]
  have hΔ_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarDelta0 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (hg22_cd.mul hg33_cd).sub (hg23_cd.pow 2)
  have hΔ_ne : ∀ u ∈ cylH4 v_lo v_hi, collarDelta0 g_K Φ₀ u ≠ 0 :=
    fun u hu => (hS.det0_pos (projH4 u) (projH4_mem_cylH4.mpr hu)).ne'
  have hb12_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (collarB12 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg33_cd.mul (hp1_deg1 s 1 2)).sub (hg23_cd.mul (hp1_deg1 s 1 3))).neg.div hΔ_cd hΔ_ne
  have hb13_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞)
      (collarB13 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg23_cd.neg.mul (hp1_deg1 s 1 2)).add (hg22_cd.mul (hp1_deg1 s 1 3))).neg.div hΔ_cd hΔ_ne
  have hp2_base2 := contDiffOn_pderiv0_two_pullback_projH4 s hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
    (hbase2_all (s + 3)) hbase2_H 1 1
  have hF2_cd : ContDiffOn ℝ ((s : ℕ∞) : WithTop ℕ∞) (collarF2 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    (((hg22_cd.mul (hb12_cd.pow 2)).add
      (((contDiffOn_const (c := (2 : ℝ))).mul hg23_cd).mul hb12_cd |>.mul hb13_cd)).add
      (hg33_cd.mul (hb13_cd.pow 2))).sub
      ((contDiffOn_const (c := (1 / 2 : ℝ))).mul hp2_base2)
  exact ⟨hdeg1_all s, h2orth_all s, hbase2_all s, hF2_cd⟩

/-- `C^∞` base solution `q_{2,zero}` of `∂₁ q = κ q + F₂` with `q(v₀) = -∂₀ (h_deg1)_{01}(v₀)`,
completely independent of `(w1_init, w2_init)`. -/
def collarQ2Zero {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀) : Vec4 → ℝ :=
  have hF2 : ContinuousOn (fun z => collarF2 v₀ κ g_K Φ₀ (projH4 z)) (cylH4 v_lo v_hi) :=
    (cd_projH4 (contDiffOn_collarBase2 hS 0).2.2.2).continuousOn
  solveConstKappaVODE hS.v₀_mem κ (collarF2 v₀ κ g_K Φ₀) hF2
    (fun u => -pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 0 1) (projH4 u))

/-- `C^∞` base quadratic coefficient `Φ_{2,zero}(u) = Φ2_orth(u) + (-q_{2,zero}(u) / (2 Ω₀(u)²)) • Φ₁(u)`
corresponding to `w1_init = 0`. -/
def collarPhi2Zero {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀) (u : Vec4) : Vec4 :=
  let p := projH4 u
  collarPhi2Orth v₀ κ g_K Φ₀ p +
    (-collarQ2Zero hS p / (2 * (collarOmega0 v₀ κ p) ^ 2)) •
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p

def collarPhiDeg2Zero {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀) (w : Vec4) : Vec4 :=
  collarPhiDeg1 v₀ κ g_K Φ₀ w +
    ((1 / 2 : ℝ) * (w 0) ^ 2) • collarPhi2Zero hS (projH4 w)

/-- General Step-2 scalar `q₂(u) = q_{2,zero}(u) - 4 Ω₀(u)² w1_init(collarInitSlice4 v₀ u)` and
quadratic vector `Φ₂(u) = Φ_{2,zero}(u) + (2 w1_init(collarInitSlice4 v₀ u)) • Φ₁(u)`. -/
def collarQ2 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  collarQ2Zero hS p - 4 * (collarOmega0 v₀ κ p) ^ 2 * w1_init (collarInitSlice4 v₀ p)

def collarPhi2 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : Vec4 :=
  let p := projH4 u
  collarPhi2Orth v₀ κ g_K Φ₀ p +
    (-collarQ2 hS w1_init p / (2 * (collarOmega0 v₀ κ p) ^ 2)) •
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p

def collarPhiDeg2 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (w : Vec4) : Vec4 :=
  collarPhiDeg1 v₀ κ g_K Φ₀ w +
    ((1 / 2 : ℝ) * (w 0) ^ 2) • collarPhi2 hS w1_init (projH4 w)

/-- Stage-3/4/5 fields extracted from `collarPhiDeg2` (independent of `w2_init` and `Φ₃`). -/
def collarW1 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  (-(pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w 0 1) p +
      collarQ2 hS w1_init p)) / (4 * (collarOmega0 v₀ κ p) ^ 2)

def collarB22 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  let h2 := pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K
  let s2_2 := pderiv4 0 (pderiv4 0 (fun w => h2 w 1 2)) p
  let s2_3 := pderiv4 0 (pderiv4 0 (fun w => h2 w 1 3)) p
  let rhs2 := -s2_2 - 2 * (collarK22 v₀ κ g_K Φ₀ u * collarB12 v₀ κ g_K Φ₀ u +
    collarK23 v₀ κ g_K Φ₀ u * collarB13 v₀ κ g_K Φ₀ u)
  let rhs3 := -s2_3 - 2 * (collarK23 v₀ κ g_K Φ₀ u * collarB12 v₀ κ g_K Φ₀ u +
    collarK33 v₀ κ g_K Φ₀ u * collarB13 v₀ κ g_K Φ₀ u)
  (collarG33 g_K Φ₀ u * rhs2 - collarG23 g_K Φ₀ u * rhs3) / collarDelta0 g_K Φ₀ u

def collarB23 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  let h2 := pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K
  let s2_2 := pderiv4 0 (pderiv4 0 (fun w => h2 w 1 2)) p
  let s2_3 := pderiv4 0 (pderiv4 0 (fun w => h2 w 1 3)) p
  let rhs2 := -s2_2 - 2 * (collarK22 v₀ κ g_K Φ₀ u * collarB12 v₀ κ g_K Φ₀ u +
    collarK23 v₀ κ g_K Φ₀ u * collarB13 v₀ κ g_K Φ₀ u)
  let rhs3 := -s2_3 - 2 * (collarK23 v₀ κ g_K Φ₀ u * collarB12 v₀ κ g_K Φ₀ u +
    collarK33 v₀ κ g_K Φ₀ u * collarB13 v₀ κ g_K Φ₀ u)
  (-collarG23 g_K Φ₀ u * rhs2 + collarG22 g_K Φ₀ u * rhs3) / collarDelta0 g_K Φ₀ u

def collarH22 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  pderiv4 0 (pderiv4 0
    (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 2 2)) (projH4 u)

def collarH23 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  pderiv4 0 (pderiv4 0
    (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 2 3)) (projH4 u)

def collarH33 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  pderiv4 0 (pderiv4 0
    (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 3 3)) (projH4 u)

/-- Step-3 cubic collar vector `Φ₃ = Φ3_orth + (-q₃ / (2 Ω₀²)) • Φ₁` enforcing
`∂₀² h_{00} = ∂₀² h_{0A} = 0`, `∂₀³ h_{11} = ∂₀³ M_{11}`, and `w2(v₀) = w2_init`. -/
def collarPhi3Orth {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : Vec4 :=
  let p := projH4 u
  let h2 := pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K
  gramSolve4 g_K Φ₀ (collarOmega0 v₀ κ) p
    (-(1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 (fun w => h2 w 0 0)) p)
    0
    (-pderiv4 0 (pderiv4 0 (fun w => h2 w 0 2)) p)
    (-pderiv4 0 (pderiv4 0 (fun w => h2 w 0 3)) p)

def collarPhiBase3 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (w : Vec4) : Vec4 :=
  collarPhiDeg2 hS w1_init w +
    ((1 / 6 : ℝ) * (w 0) ^ 3) • collarPhi3Orth hS w1_init (projH4 w)

def collarJet11Deriv3 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let g22 := collarG22 g_K Φ₀ u
  let g23 := collarG23 g_K Φ₀ u
  let g33 := collarG33 g_K Φ₀ u
  let k22 := collarK22 v₀ κ g_K Φ₀ u
  let k23 := collarK23 v₀ κ g_K Φ₀ u
  let k33 := collarK33 v₀ κ g_K Φ₀ u
  let b12 := collarB12 v₀ κ g_K Φ₀ u
  let b13 := collarB13 v₀ κ g_K Φ₀ u
  let b22 := collarB22 hS w1_init u
  let b23 := collarB23 hS w1_init u
  6 * ((k22 * b12 ^ 2 + 2 * k23 * b12 * b13 + k33 * b13 ^ 2) +
       (g22 * b12 * b22 + g23 * (b12 * b23 + b13 * b22) + g33 * b13 * b23))

def collarF3 {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  (1 / 2 : ℝ) * (collarJet11Deriv3 hS w1_init u -
    pderiv4 0 (pderiv4 0 (pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiBase3 hS w1_init) g_K w 1 1))) (projH4 u))

def collarQ3Init {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    (w1_init w2_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  (-4 * (collarOmega0 v₀ κ p) ^ 2 *
      (2 * (w1_init (collarInitSlice4 v₀ p)) ^ 2 + w2_init (collarInitSlice4 v₀ p))) -
    pderiv4 0 (pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 0 1)) p

lemma contDiffOn_collarStep3 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarQ2 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarPhi2 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarPhiDeg2 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarB22 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarB23 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarH22 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarH23 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarH33 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarPhi3Orth hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarPhiBase3 hS w1_init) (cylH4 v_lo v_hi) ∧
    ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarF3 hS w1_init) (cylH4 v_lo v_hi) := by
  have hcd_p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {g : Vec4 → F},
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  obtain ⟨hdeg1_11, h2orth_11, _, hF2_11⟩ := contDiffOn_collarBase2 hS (r + 11)
  have hdeg1_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg1 v₀ κ g_K Φ₀ p = Φ₀ p :=
    fun p _ hp0 => by simp [collarPhiDeg1, hp0, projH4_eq_self hp0]
  have hp1_01_11 := contDiffOn_pderiv0_pullback_projH4 (r + 11) hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
    (contDiffOn_collarBase2 hS (r + 13)).1 hdeg1_H 0 1
  have hq2z_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ2Zero hS) (cylH4 v_lo v_hi) :=
    (solveConstKappaVODE_spec hS.v₀_mem κ hF2_11 hp1_01_11.neg).1
  have hw1_slice : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun u => w1_init (collarInitSlice4 v₀ (projH4 u))) (cylH4 v_lo v_hi) :=
    hcd_p (hw1.comp (contDiff_collarInitSlice4 v₀).contDiffOn (mapsTo_collarInitSlice4 hS.v₀_mem))
  have hΩ_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun u => collarOmega0 v₀ κ (projH4 u)) (cylH4 v_lo v_hi) :=
    hcd_p (contDiff_collarOmega0 v₀ κ).contDiffOn
  have hq2_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarQ2 hS w1_init) (cylH4 v_lo v_hi) :=
    (hcd_p hq2z_11).sub (((contDiffOn_const (c := (4 : ℝ))).mul (hΩ_11.pow 2)).mul hw1_slice)
  have hΦ₁_11 := contDiffOn_nullSlicePhi1 (r + 11) (hS.gK_cd (r + 11)) hS.Φ₀_proj
    (hS.Φ₀_cd (r + 12)) hS.Φ₀_maps (contDiff_collarOmega0 v₀ κ).contDiffOn
    (fun u _ => (collarOmega0_pos v₀ κ u).ne')
    (fun u hu => (hS.det0_pos u hu).ne')
    (fun u hu => (hS.cr_pos u hu).ne')
  have h2Ω_ne : ∀ u ∈ cylH4 v_lo v_hi, 2 * (collarOmega0 v₀ κ (projH4 u)) ^ 2 ≠ 0 :=
    fun u _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (collarOmega0_pos v₀ κ _).ne')
  have hΦ2_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhi2 hS w1_init) (cylH4 v_lo v_hi) :=
    (hcd_p h2orth_11).add
      (((hcd_p hq2_11).neg.div (contDiffOn_const.mul (hΩ_11.pow 2)) h2Ω_ne).smul (hcd_p hΦ₁_11))
  have hdeg2_11 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhiDeg2 hS w1_init) (cylH4 v_lo v_hi) :=
    hdeg1_11.add ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 2)).smul (hcd_p hΦ2_11))
  have hdeg2_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiDeg2 hS w1_init p = Φ₀ p :=
    fun p hp hp0 => by simp [collarPhiDeg2, hdeg1_H p hp hp0, hp0]
  have hp2_deg2 : ∀ i j : Fin 4,
      ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun u => pderiv4 0 (pderiv4 0
          (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w i j)) (projH4 u))
        (cylH4 v_lo v_hi) := fun i j =>
    contDiffOn_pderiv0_two_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (hdeg2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))) hdeg2_H i j
  have hV_cd : ∀ i : Fin 4,
      ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 (hS.Φ₀_cd (r + 9)) i
  have hΦ₀p_8 := hcd_p (hS.Φ₀_cd (r + 8))
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hS.Φ₀_proj]; exact hS.Φ₀_maps hw
  have hg22_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG22 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 8)) hΦ₀p_8 hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 2))).congr
      fun u _ => by simp [collarG22, slicePair4_projH4]
  have hg23_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG23 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 8)) hΦ₀p_8 hΦ₀p_maps (hcd_p (hV_cd 2)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG23, slicePair4_projH4]
  have hg33_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarG33 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (contDiffOn_slicePair4 (hS.gK_cd (r + 8)) hΦ₀p_8 hΦ₀p_maps (hcd_p (hV_cd 3)) (hcd_p (hV_cd 3))).congr
      fun u _ => by simp [collarG33, slicePair4_projH4]
  have hΔ_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞) (collarDelta0 g_K Φ₀) (cylH4 v_lo v_hi) :=
    (hg22_8.mul hg33_8).sub (hg23_8.pow 2)
  have hΔ_ne : ∀ u ∈ cylH4 v_lo v_hi, collarDelta0 g_K Φ₀ u ≠ 0 :=
    fun u hu => (hS.det0_pos (projH4 u) (projH4_mem_cylH4.mpr hu)).ne'
  have hp1_deg1_8 : ∀ i j : Fin 4,
      ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun u => pderiv4 0 (fun w => pullbackSym2_4 (collarPhiDeg1 v₀ κ g_K Φ₀) g_K w i j)
          (projH4 u)) (cylH4 v_lo v_hi) := fun i j =>
    contDiffOn_pderiv0_pullback_projH4 (r + 8) hS.isOpen_UK hS.gK_cd hS.Φ₀_maps
      (contDiffOn_collarBase2 hS (r + 10)).1 hdeg1_H i j
  have hb12_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB12 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg33_8.mul (hp1_deg1_8 1 2)).sub (hg23_8.mul (hp1_deg1_8 1 3))).neg.div hΔ_8 hΔ_ne
  have hb13_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB13 v₀ κ g_K Φ₀) (cylH4 v_lo v_hi) :=
    ((hg23_8.neg.mul (hp1_deg1_8 1 2)).add (hg22_8.mul (hp1_deg1_8 1 3))).neg.div hΔ_8 hΔ_ne
  have hk22_8 := hp1_deg1_8 2 2
  have hk23_8 := hp1_deg1_8 2 3
  have hk33_8 := hp1_deg1_8 3 3
  have hrhs2_8 := (hp2_deg2 1 2).neg.sub
    ((contDiffOn_const (c := (2 : ℝ))).mul ((hk22_8.mul hb12_8).add (hk23_8.mul hb13_8)))
  have hrhs3_8 := (hp2_deg2 1 3).neg.sub
    ((contDiffOn_const (c := (2 : ℝ))).mul ((hk23_8.mul hb12_8).add (hk33_8.mul hb13_8)))
  have hb22_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB22 hS w1_init) (cylH4 v_lo v_hi) :=
    ((hg33_8.mul hrhs2_8).sub (hg23_8.mul hrhs3_8)).div hΔ_8 hΔ_ne
  have hb23_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarB23 hS w1_init) (cylH4 v_lo v_hi) :=
    ((hg23_8.neg.mul hrhs2_8).add (hg22_8.mul hrhs3_8)).div hΔ_8 hΔ_ne
  have h3orth_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhi3Orth hS w1_init) (cylH4 v_lo v_hi) := by
    have hc := contDiffOn_gramSolve4 (r + 8) (hS.gK_cd (r + 8)) hS.Φ₀_proj (hS.Φ₀_cd (r + 9))
      hS.Φ₀_maps (contDiff_collarOmega0 v₀ κ).contDiffOn
      (fun u _ => (collarOmega0_pos v₀ κ u).ne')
      (fun u hu => (hS.det0_pos u hu).ne')
      (fun u hu => (hS.cr_pos u hu).ne')
      ((contDiffOn_const (c := -(1 / 2 : ℝ))).mul (hp2_deg2 0 0))
      (contDiffOn_const (c := (0 : ℝ)))
      (hp2_deg2 0 2).neg
      (hp2_deg2 0 3).neg
    exact hc.congr fun u _ => by simp [collarPhi3Orth, gramSolve4_projH4]
  have hdeg2_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhiDeg2 hS w1_init) (cylH4 v_lo v_hi) :=
    hdeg2_11.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))
  have hbase3_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarPhiBase3 hS w1_init) (cylH4 v_lo v_hi) :=
    hdeg2_8.add ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 3)).smul (hcd_p h3orth_8))
  have hbase3_H : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 → collarPhiBase3 hS w1_init p = Φ₀ p :=
    fun p hp hp0 => by simp [collarPhiBase3, hdeg2_H p hp hp0, hp0]
  have hp3_base3_4 := contDiffOn_pderiv0_three_pullback_projH4 (r + 4) hS.isOpen_UK hS.gK_cd
    hS.Φ₀_maps
    (hbase3_8.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
    hbase3_H 1 1
  have hjet11_8 : ContDiffOn ℝ (((r + 8 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarJet11Deriv3 hS w1_init) (cylH4 v_lo v_hi) :=
    (contDiffOn_const (c := (6 : ℝ))).mul
      ((((hk22_8.mul (hb12_8.pow 2)).add
          (((contDiffOn_const (c := (2 : ℝ))).mul hk23_8).mul hb12_8 |>.mul hb13_8)).add
        (hk33_8.mul (hb13_8.pow 2))).add
       (((hg22_8.mul hb12_8 |>.mul hb22_8).add
         (hg23_8.mul ((hb12_8.mul hb23_8).add (hb13_8.mul hb22_8)))).add
        (hg33_8.mul hb13_8 |>.mul hb23_8)))
  have hjet11_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarJet11Deriv3 hS w1_init) (cylH4 v_lo v_hi) :=
    hjet11_8.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))
  have hF3_4 : ContDiffOn ℝ (((r + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (collarF3 hS w1_init) (cylH4 v_lo v_hi) :=
    (contDiffOn_const (c := (1 / 2 : ℝ))).mul (hjet11_4.sub hp3_base3_4)
  exact ⟨hq2_11, hΦ2_11, hdeg2_11, hb22_8, hb23_8,
    hp2_deg2 2 2, hp2_deg2 2 3, hp2_deg2 3 3, h3orth_8, hbase3_8, hF3_4⟩

/-- Step-3 longitudinal scalar `q₃`, cubic coefficient `Φ₃`, complete cubic collar map
`doubleNullCubicCollarPhi4`, and extracted double-null jet `doubleNullCubicCollarJet4`. -/
def collarQ3 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) : Vec4 → ℝ :=
  have hF3 : ContinuousOn (fun z => collarF3 hS w1_init (projH4 z)) (cylH4 v_lo v_hi) :=
    (cd_projH4 (contDiffOn_collarStep3 hS hw1).2.2.2.2.2.2.2.2.2.2).continuousOn
  solveConstKappaVODE hS.v₀_mem κ (collarF3 hS w1_init) hF3 (collarQ3Init hS w1_init w2_init)

def collarPhi3 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) (u : Vec4) : Vec4 :=
  let p := projH4 u
  collarPhi3Orth hS w1_init p +
    (-collarQ3 hS hw1 w2_init p / (2 * (collarOmega0 v₀ κ p) ^ 2)) •
      nullSlicePhi1 g_K Φ₀ (collarOmega0 v₀ κ) p

def doubleNullCubicCollarPhi4 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) (w : Vec4) : Vec4 :=
  collarPhiDeg2 hS w1_init w +
    ((1 / 6 : ℝ) * (w 0) ^ 3) • collarPhi3 hS hw1 w2_init (projH4 w)

def collarW2 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) (u : Vec4) : ℝ :=
  let p := projH4 u
  ((-(pderiv4 0 (pderiv4 0
      (fun w => pullbackSym2_4 (collarPhiDeg2 hS w1_init) g_K w 0 1)) p +
    collarQ3 hS hw1 w2_init p)) /
    (4 * (collarOmega0 v₀ κ p) ^ 2)) -
    2 * (collarW1 hS w1_init u) ^ 2

/-- Extracted `DoubleNullJetData4` on `cylH4 v_lo v_hi` associated to the cubic collar
`doubleNullCubicCollarPhi4 hS hw1 w2_init`. -/
def doubleNullCubicCollarJet4 {r : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((r + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) : DoubleNullJetData4 where
  Ω₀   := fun u => collarOmega0 v₀ κ (projH4 u)
  g22  := collarG22 g_K Φ₀
  g23  := collarG23 g_K Φ₀
  g33  := collarG33 g_K Φ₀
  b12  := collarB12 v₀ κ g_K Φ₀
  b13  := collarB13 v₀ κ g_K Φ₀
  k22  := collarK22 v₀ κ g_K Φ₀
  k23  := collarK23 v₀ κ g_K Φ₀
  k33  := collarK33 v₀ κ g_K Φ₀
  w1   := collarW1 hS w1_init
  b22  := collarB22 hS w1_init
  b23  := collarB23 hS w1_init
  h22  := collarH22 hS w1_init
  h23  := collarH23 hS w1_init
  h33  := collarH33 hS w1_init
  w2   := collarW2 hS hw1 w2_init
  b32  := fun _ => 0
  b33  := fun _ => 0
  tau3 := fun _ => 0

lemma pderiv4_zero_poly_in_u {v_lo v_hi : ℝ}
    {c₀ c₁ c₂ c₃ F R : Vec4 → ℝ}
    (hF_cd : ContDiffOn ℝ 3 F (cylH4 v_lo v_hi))
    (hc₀_cd : ContDiffOn ℝ 3 c₀ (cylH4 v_lo v_hi))
    (hc₁_cd : ContDiffOn ℝ 3 c₁ (cylH4 v_lo v_hi))
    (hc₂_cd : ContDiffOn ℝ 3 c₂ (cylH4 v_lo v_hi))
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0)
    (hc₃_cont : ContinuousAt (fun w => c₃ (projH4 w)) p)
    (hR_cont : ContinuousAt R p)
    (hF_eq : ∀ w ∈ cylH4 v_lo v_hi,
      F w = c₀ (projH4 w) + (w 0) * c₁ (projH4 w) +
        (1 / 2 : ℝ) * (w 0) ^ 2 * c₂ (projH4 w) +
        (1 / 6 : ℝ) * (w 0) ^ 3 * c₃ (projH4 w) + (w 0) ^ 4 * R w) :
    F p = c₀ p ∧
    pderiv4 0 F p = c₁ p ∧
    pderiv4 0 (pderiv4 0 F) p = c₂ p ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 F)) p = c₃ p := by
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hcd_p : ∀ {g : Vec4 → ℝ}, ContDiffOn ℝ 3 g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 3 (fun w => g (projH4 w)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  let P : Vec4 → ℝ := fun w =>
    c₀ (projH4 w) + (w 0) * c₁ (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * c₂ (projH4 w)
  have hP_cd : ContDiffOn ℝ 3 P (cylH4 v_lo v_hi) :=
    ((hcd_p hc₀_cd).add ((contDiffOn_coord4 0 _).mul (hcd_p hc₁_cd))).add
      ((contDiffOn_const.mul ((contDiffOn_coord4 0 _).pow 2)).mul (hcd_p hc₂_cd))
  have hp1_P : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 P w = c₁ (projH4 w) + (w 0) * c₂ (projH4 w) := by
    intro w hw
    have hd0 : DifferentiableAt ℝ (fun z => c₀ (projH4 z)) w :=
      (((hcd_p hc₀_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hd1 : DifferentiableAt ℝ (fun z => c₁ (projH4 z)) w :=
      (((hcd_p hc₁_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun z => c₂ (projH4 z)) w :=
      (((hcd_p hc₂_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hdu : DifferentiableAt ℝ (fun z : Vec4 => z 0) w := differentiableAt_coord4 0 w
    have hdu2 : DifferentiableAt ℝ (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) w :=
      (differentiableAt_const (1 / 2 : ℝ)).mul (hdu.pow 2)
    have hpu2 : pderiv4 0 (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) w = w 0 := by
      have heq : (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) =
          fun z => (1 / 2 : ℝ) * ((z 0) * (z 0)) := by ext z; ring
      have hd_sq : DifferentiableAt ℝ (fun z : Vec4 => (z 0) * (z 0)) w :=
        DifferentiableAt.mul hdu hdu
      rw [heq, pderiv4_const_mul (f := fun z : Vec4 => (z 0) * (z 0)) hd_sq (1 / 2 : ℝ) 0,
        pderiv4_mul (f₁ := fun z : Vec4 => z 0) (f₂ := fun z : Vec4 => z 0) hdu hdu 0,
        pderiv4_coord 0 0 w]
      simp; ring
    dsimp [P]
    rw [pderiv4_add (f₁ := fun z => c₀ (projH4 z) + (z 0) * c₁ (projH4 z))
        (f₂ := fun z => (1 / 2 : ℝ) * (z 0) ^ 2 * c₂ (projH4 z))
        (hd0.add (hdu.mul hd1)) (hdu2.mul hd2) 0,
      pderiv4_add (f₁ := fun z => c₀ (projH4 z)) (f₂ := fun z => (z 0) * c₁ (projH4 z))
        hd0 (hdu.mul hd1) 0,
      pderiv4_comp_projH4_zero c₀ w, zero_add,
      pderiv4_mul (f₁ := fun z : Vec4 => z 0) (f₂ := fun z => c₁ (projH4 z)) hdu hd1 0,
      pderiv4_comp_projH4_zero c₁ w, pderiv4_coord 0 0 w,
      pderiv4_mul (f₁ := fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2)
        (f₂ := fun z => c₂ (projH4 z)) hdu2 hd2 0,
      pderiv4_comp_projH4_zero c₂ w, hpu2]
    simp
  have hp2_P : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 (pderiv4 0 P) w = c₂ (projH4 w) := by
    intro w hw
    have hev : pderiv4 0 P =ᶠ[𝓝 w] fun z => c₁ (projH4 z) + (z 0) * c₂ (projH4 z) := by
      filter_upwards [hopen.mem_nhds hw] with z hz using hp1_P z hz
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hd1 : DifferentiableAt ℝ (fun z => c₁ (projH4 z)) w :=
      (((hcd_p hc₁_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun z => c₂ (projH4 z)) w :=
      (((hcd_p hc₂_cd).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        one_ne_zero
    have hdu : DifferentiableAt ℝ (fun z : Vec4 => z 0) w := differentiableAt_coord4 0 w
    rw [pderiv4_add (f₁ := fun z => c₁ (projH4 z)) (f₂ := fun z => (z 0) * c₂ (projH4 z))
        hd1 (hdu.mul hd2) 0,
      pderiv4_comp_projH4_zero c₁ w, zero_add,
      pderiv4_mul (f₁ := fun z : Vec4 => z 0) (f₂ := fun z => c₂ (projH4 z)) hdu hd2 0,
      pderiv4_comp_projH4_zero c₂ w, pderiv4_coord 0 0 w]
    simp
  have hp3_P : pderiv4 0 (pderiv4 0 (pderiv4 0 P)) p = 0 := by
    have hev : pderiv4 0 (pderiv4 0 P) =ᶠ[𝓝 p] fun z => c₂ (projH4 z) := by
      filter_upwards [hopen.mem_nhds hp] with z hz using hp2_P z hz
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_comp_projH4_zero c₂ p]
  let Q : Vec4 → ℝ := fun w => c₃ (projH4 w) + 6 * (w 0) * R w
  have hQ_cont : ContinuousAt Q p :=
    hc₃_cont.add (((continuous_const.mul (coordCLM4 0).continuous).continuousAt).mul hR_cont)
  obtain ⟨h0_sub, h1_sub, h2_sub, h3_sub⟩ :=
    pderiv4_zero_three_of_eq_sixth_cube_mul hopen (hF_cd.sub hP_cd) hp hp0 hQ_cont
      (fun w hw => by dsimp [P, Q]; rw [hF_eq w hw]; ring)
  have hd1_sub : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 (fun z => F z - P z) w = pderiv4 0 F w - pderiv4 0 P w := fun w hw =>
    pderiv4_sub
      (((hF_cd.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt one_ne_zero)
      (((hP_cd.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt one_ne_zero) 0
  have hd2_sub : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 (pderiv4 0 (fun z => F z - P z)) w =
        pderiv4 0 (pderiv4 0 F) w - pderiv4 0 (pderiv4 0 P) w := by
    intro w hw
    have hev : pderiv4 0 (fun z => F z - P z) =ᶠ[𝓝 w]
        fun z => pderiv4 0 F z - pderiv4 0 P z := by
      filter_upwards [hopen.mem_nhds hw] with z hz using hd1_sub z hz
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    exact pderiv4_sub
      (((contDiffOn_pderiv4_of_open 2 0 hopen (by simpa using hF_cd)).of_le (by norm_num) |>.contDiffAt
        (hopen.mem_nhds hw)).differentiableAt one_ne_zero)
      (((contDiffOn_pderiv4_of_open 2 0 hopen (by simpa using hP_cd)).of_le (by norm_num) |>.contDiffAt
        (hopen.mem_nhds hw)).differentiableAt one_ne_zero) 0
  have hd3_sub :
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun z => F z - P z))) p =
        pderiv4 0 (pderiv4 0 (pderiv4 0 F)) p - pderiv4 0 (pderiv4 0 (pderiv4 0 P)) p := by
    have hev : pderiv4 0 (pderiv4 0 (fun z => F z - P z)) =ᶠ[𝓝 p]
        fun z => pderiv4 0 (pderiv4 0 F) z - pderiv4 0 (pderiv4 0 P) z := by
      filter_upwards [hopen.mem_nhds hp] with z hz using hd2_sub z hz
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have h2F := contDiffOn_pderiv4_of_open 2 0 hopen (by simpa using hF_cd)
    have h2P := contDiffOn_pderiv4_of_open 2 0 hopen (by simpa using hP_cd)
    exact pderiv4_sub
      ((contDiffOn_pderiv4_of_open 1 0 hopen (by simpa using h2F) |>.contDiffAt
        (hopen.mem_nhds hp)).differentiableAt one_ne_zero)
      ((contDiffOn_pderiv4_of_open 1 0 hopen (by simpa using h2P) |>.contDiffAt
        (hopen.mem_nhds hp)).differentiableAt one_ne_zero) 0
  have hP_p : P p = c₀ p := by simp [P, hp0, hpp]
  have hp1_Pp : pderiv4 0 P p = c₁ p := by simp [hp1_P p hp, hp0, hpp]
  have hp2_Pp : pderiv4 0 (pderiv4 0 P) p = c₂ p := by simp [hp2_P p hp, hpp]
  have hQ_p : Q p = c₃ p := by simp [Q, hp0, hpp]
  rw [hP_p] at h0_sub
  rw [hd1_sub p hp, hp1_Pp] at h1_sub
  rw [hd2_sub p hp, hp2_Pp] at h2_sub
  rw [hd3_sub, hp3_P, hQ_p] at h3_sub
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Complete transverse `u`-Taylor table (`0, 1, 2` derivatives of all 16 entries + `3`rd
derivative of `(1, 1)`) of `jetDoubleNullMetric4 J` at `p ∈ cylH4 v_lo v_hi` (`p 0 = 0`) when
`J.b32 = J.b33 = J.tau3 = 0`. -/
lemma jetDoubleNullMetric4_u_taylor_at_zero {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hb32 : ∀ u, J.b32 u = 0) (hb33 : ∀ u, J.b33 u = 0) (htau3 : ∀ u, J.tau3 u = 0)
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0) :
    let M := jetDoubleNullMetric4 J
    M p = doubleNullMetric4 (fun _ => J.Ω₀ p) (fun _ => 0) (fun _ => 0)
      (fun _ => J.g22 p) (fun _ => J.g23 p) (fun _ => J.g33 p) p ∧
    pderiv4 0 (fun w => M w 0 0) p = 0 ∧
    pderiv4 0 (fun w => M w 0 2) p = 0 ∧
    pderiv4 0 (fun w => M w 0 3) p = 0 ∧
    pderiv4 0 (fun w => M w 2 0) p = 0 ∧
    pderiv4 0 (fun w => M w 3 0) p = 0 ∧
    pderiv4 0 (fun w => M w 0 1) p = -4 * (J.Ω₀ p) ^ 2 * J.w1 p ∧
    pderiv4 0 (fun w => M w 1 0) p = -4 * (J.Ω₀ p) ^ 2 * J.w1 p ∧
    pderiv4 0 (fun w => M w 1 1) p = 0 ∧
    pderiv4 0 (fun w => M w 1 2) p = -(J.g22 p * J.b12 p + J.g23 p * J.b13 p) ∧
    pderiv4 0 (fun w => M w 2 1) p = -(J.g22 p * J.b12 p + J.g23 p * J.b13 p) ∧
    pderiv4 0 (fun w => M w 1 3) p = -(J.g23 p * J.b12 p + J.g33 p * J.b13 p) ∧
    pderiv4 0 (fun w => M w 3 1) p = -(J.g23 p * J.b12 p + J.g33 p * J.b13 p) ∧
    pderiv4 0 (fun w => M w 2 2) p = J.k22 p ∧
    pderiv4 0 (fun w => M w 2 3) p = J.k23 p ∧
    pderiv4 0 (fun w => M w 3 2) p = J.k23 p ∧
    pderiv4 0 (fun w => M w 3 3) p = J.k33 p ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 0 0)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 0 2)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 0 3)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 2 0)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 3 0)) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 0 1)) p =
      -4 * (J.Ω₀ p) ^ 2 * (2 * (J.w1 p) ^ 2 + J.w2 p) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 1 0)) p =
      -4 * (J.Ω₀ p) ^ 2 * (2 * (J.w1 p) ^ 2 + J.w2 p) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 1 1)) p =
      2 * (J.g22 p * (J.b12 p) ^ 2 + 2 * J.g23 p * J.b12 p * J.b13 p +
        J.g33 p * (J.b13 p) ^ 2) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 1 2)) p =
      -(J.g22 p * J.b22 p + J.g23 p * J.b23 p +
        2 * (J.k22 p * J.b12 p + J.k23 p * J.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 2 1)) p =
      -(J.g22 p * J.b22 p + J.g23 p * J.b23 p +
        2 * (J.k22 p * J.b12 p + J.k23 p * J.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 1 3)) p =
      -(J.g23 p * J.b22 p + J.g33 p * J.b23 p +
        2 * (J.k23 p * J.b12 p + J.k33 p * J.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 3 1)) p =
      -(J.g23 p * J.b22 p + J.g33 p * J.b23 p +
        2 * (J.k23 p * J.b12 p + J.k33 p * J.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 2 2)) p = J.h22 p ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 2 3)) p = J.h23 p ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 3 2)) p = J.h23 p ∧
    pderiv4 0 (pderiv4 0 (fun w => M w 3 3)) p = J.h33 p ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => M w 1 1))) p =
      6 * ((J.k22 p * (J.b12 p) ^ 2 + 2 * J.k23 p * J.b12 p * J.b13 p +
              J.k33 p * (J.b13 p) ^ 2) +
           (J.g22 p * J.b12 p * J.b22 p +
              J.g23 p * (J.b12 p * J.b23 p + J.b13 p * J.b22 p) +
              J.g33 p * J.b13 p * J.b23 p)) := by
  intro M
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hM_cd : ∀ i j : Fin 4, ContDiffOn ℝ 3 (fun w => M w i j) (cylH4 v_lo v_hi) :=
    fun i j => contDiffOn_jetDoubleNullMetric4 hJ i j
  have hzero_entry : ∀ {i j : Fin 4}, (∀ w, M w i j = 0) →
      pderiv4 0 (fun w => M w i j) p = 0 ∧ pderiv4 0 (pderiv4 0 (fun w => M w i j)) p = 0 := by
    intro i j h0
    have hfn : (fun w => M w i j) = fun _ => (0 : ℝ) := funext h0
    have hp1 : pderiv4 0 (fun _ : Vec4 => (0 : ℝ)) = fun _ => (0 : ℝ) :=
      funext fun u => pderiv4_const 0 0 u
    rw [hfn, hp1, pderiv4_const]
    exact ⟨rfl, rfl⟩
  have h00 := hzero_entry (i := 0) (j := 0) fun _ => rfl
  have h02 := hzero_entry (i := 0) (j := 2) fun _ => rfl
  have h03 := hzero_entry (i := 0) (j := 3) fun _ => rfl
  have h20 := hzero_entry (i := 2) (j := 0) fun _ => rfl
  have h30 := hzero_entry (i := 3) (j := 0) fun _ => rfl
  -- `(0, 1)` and `(1, 0)` exponential entry:
  have hp1_01_all : ∀ w ∈ cylH4 v_lo v_hi,
      pderiv4 0 (fun z => M z 0 1) w =
        -4 * (J.Ω₀ (projH4 w)) ^ 2 *
          (J.w1 (projH4 w) + (w 0) * J.w2 (projH4 w)) *
          Real.exp (2 * (w 0) * J.w1 (projH4 w) + (w 0) ^ 2 * J.w2 (projH4 w)) := by
    intro w hw
    have hdM : DifferentiableAt ℝ (fun z => M z 0 1) w :=
      (((hM_cd 0 1).of_le (by norm_num)).contDiffAt (hopen.mem_nhds hw)).differentiableAt one_ne_zero
    refine pderiv4_eq_of_hasDerivAt hdM ?_
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    let q := projH4 w
    let u0 := w 0
    have hline : (fun t : ℝ => M (w + t • basisVec4 0) 0 1) =
        fun t : ℝ => -2 * (J.Ω₀ q) ^ 2 *
          Real.exp (2 * (u0 + id t) * J.w1 q + (u0 + id t) ^ 2 * J.w2 q) := by
      ext t
      have hp_sh : projH4 (w + t • basisVec4 0) = q := by
        dsimp only [q]; ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]
      have hu_sh : (w + t • basisVec4 0) 0 = u0 + id t := by simp [u0, basisVec4_apply]
      dsimp only [M, jetDoubleNullMetric4, doubleNullMetric4, jetOmega4]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        hp_sh, hu_sh]
      rw [mul_pow, hsq_exp, ← mul_assoc]
      congr 1; congr 1; ring
    rw [hline]
    have hlin : HasDerivAt (fun t : ℝ => u0 + id t) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add u0).congr_deriv (by ring)
    have harg : HasDerivAt
        (fun t : ℝ => 2 * (u0 + id t) * J.w1 q + (u0 + id t) ^ 2 * J.w2 q)
        (2 * J.w1 q + 2 * u0 * J.w2 q) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * (u0 + id t) * J.w1 q) (2 * 1 * J.w1 q) 0 :=
        (hlin.const_mul 2).mul_const (J.w1 q)
      have h2 : HasDerivAt (fun t : ℝ => (u0 + id t) ^ 2 * J.w2 q)
          ((2 * (u0 + id (0 : ℝ)) ^ 1 * 1) * J.w2 q) 0 :=
        (hlin.pow 2).mul_const (J.w2 q)
      exact (h1.add h2).congr_deriv (by dsimp [id]; ring)
    exact (HasDerivAt.const_mul (-2 * (J.Ω₀ q) ^ 2) harg.exp).congr_deriv
      (by dsimp [q, u0, id]; rw [add_zero]; ring)
  have hp1_01 : pderiv4 0 (fun z => M z 0 1) p = -4 * (J.Ω₀ p) ^ 2 * J.w1 p := by
    rw [hp1_01_all p hp, hp0, hpp]; simp
  have hp2_01 : pderiv4 0 (pderiv4 0 (fun z => M z 0 1)) p =
      -4 * (J.Ω₀ p) ^ 2 * (2 * (J.w1 p) ^ 2 + J.w2 p) := by
    have hev : pderiv4 0 (fun z => M z 0 1) =ᶠ[𝓝 p] fun w =>
        -4 * (J.Ω₀ (projH4 w)) ^ 2 *
          (J.w1 (projH4 w) + (w 0) * J.w2 (projH4 w)) *
          Real.exp (2 * (w 0) * J.w1 (projH4 w) + (w 0) ^ 2 * J.w2 (projH4 w)) := by
      filter_upwards [hopen.mem_nhds hp] with w hw using hp1_01_all w hw
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    let G01 : Vec4 → ℝ := fun w =>
      -4 * (J.Ω₀ (projH4 w)) ^ 2 *
        (J.w1 (projH4 w) + (w 0) * J.w2 (projH4 w)) *
        Real.exp (2 * (w 0) * J.w1 (projH4 w) + (w 0) ^ 2 * J.w2 (projH4 w))
    have hcd_p1 : ∀ {g : Vec4 → ℝ}, ContDiffOn ℝ 3 g (cylH4 v_lo v_hi) →
        ContDiffOn ℝ 1 (fun w => g (projH4 w)) (cylH4 v_lo v_hi) := fun hg =>
      (hg.of_le (by norm_num)).comp contDiff_projH4.contDiffOn fun _ hw =>
        projH4_mem_cylH4.mpr hw
    have hG01_cd : ContDiffOn ℝ 1 G01 (cylH4 v_lo v_hi) :=
      (((contDiffOn_const (c := (-4 : ℝ))).mul ((hcd_p1 hJ.hΩ₀).pow 2)).mul
        ((hcd_p1 hJ.hw1).add ((contDiffOn_coord4 0 _).mul (hcd_p1 hJ.hw2)))).mul
        (Real.contDiff_exp.contDiffOn.comp
          ((((contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_coord4 0 _)).mul (hcd_p1 hJ.hw1)).add
            (((contDiffOn_coord4 0 _).pow 2).mul (hcd_p1 hJ.hw2)))
          (mapsTo_univ _ _))
    have hdG01 : DifferentiableAt ℝ G01 p :=
      (hG01_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    refine pderiv4_eq_of_hasDerivAt hdG01 ?_
    have hline : (fun t : ℝ => G01 (p + t • basisVec4 0)) =
        fun t : ℝ => (-4 * (J.Ω₀ p) ^ 2 * (J.w1 p + id t * J.w2 p)) *
          Real.exp (2 * id t * J.w1 p + (id t) ^ 2 * J.w2 p) := by
      ext t
      have hp_sh : projH4 (p + t • basisVec4 0) = p := by
        calc projH4 (p + t • basisVec4 0) = projH4 p := by
              ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]
          _ = p := hpp
      have hu_sh : (p + t • basisVec4 0) 0 = id t := by simp [hp0, basisVec4_apply]
      dsimp only [G01]; rw [hp_sh, hu_sh]
    rw [hline]
    have hf1 : HasDerivAt (fun t : ℝ => -4 * (J.Ω₀ p) ^ 2 * (J.w1 p + id t * J.w2 p))
        (-4 * (J.Ω₀ p) ^ 2 * J.w2 p) 0 := by
      have ha : HasDerivAt (fun t : ℝ => J.w1 p + id t * J.w2 p) (1 * J.w2 p) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (J.w2 p)).const_add (J.w1 p)
      exact (ha.const_mul (-4 * (J.Ω₀ p) ^ 2)).congr_deriv (by ring)
    have hf2 : HasDerivAt (fun t : ℝ => Real.exp (2 * id t * J.w1 p + (id t) ^ 2 * J.w2 p))
        (2 * J.w1 p) 0 := by
      have hb1 : HasDerivAt (fun t : ℝ => 2 * id t * J.w1 p) (2 * 1 * J.w1 p) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (J.w1 p)
      have hb2 : HasDerivAt (fun t : ℝ => (id t) ^ 2 * J.w2 p)
          ((2 * (id (0 : ℝ)) ^ 1 * 1) * J.w2 p) 0 :=
        ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (J.w2 p)
      exact (hb1.add hb2).exp.congr_deriv (by dsimp [id]; simp)
    exact (hf1.mul hf2).congr_deriv (by dsimp [id]; simp; ring)
  have h10_eq : (fun z => M z 1 0) = fun z => M z 0 1 := funext fun _ => rfl
  -- Polynomial entries via `pderiv4_zero_poly_in_u`:
  have h22 := pderiv4_zero_poly_in_u (c₀ := J.g22) (c₁ := J.k22) (c₂ := J.h22)
    (c₃ := fun _ => 0) (R := fun _ => 0) (hM_cd 2 2) hJ.hg22 hJ.hk22 hJ.hh22 hp hp0
    continuousAt_const continuousAt_const fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma22, htau3]
  have h23 := pderiv4_zero_poly_in_u (c₀ := J.g23) (c₁ := J.k23) (c₂ := J.h23)
    (c₃ := fun _ => 0) (R := fun _ => 0) (hM_cd 2 3) hJ.hg23 hJ.hk23 hJ.hh23 hp hp0
    continuousAt_const continuousAt_const fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma23, htau3]
  have h33 := pderiv4_zero_poly_in_u (c₀ := J.g33) (c₁ := J.k33) (c₂ := J.h33)
    (c₃ := fun _ => 0) (R := fun _ => 0) (hM_cd 3 3) hJ.hg33 hJ.hk33 hJ.hh33 hp hp0
    continuousAt_const continuousAt_const fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma33, htau3]
  have h32_eq : (fun z => M z 3 2) = fun z => M z 2 3 := funext fun _ => rfl
  have hcd_p0 : ∀ {g : Vec4 → ℝ}, ContDiffOn ℝ 3 g (cylH4 v_lo v_hi) →
      ContinuousAt (fun w => g (projH4 w)) p := fun hg =>
    (hg.continuousOn.comp projH4CLM.continuous.continuousOn
      fun _ hw => projH4_mem_cylH4.mpr hw).continuousAt (hopen.mem_nhds hp)
  have h12 := pderiv4_zero_poly_in_u
    (c₀ := fun _ => 0)
    (c₁ := fun u => -(J.g22 u * J.b12 u + J.g23 u * J.b13 u))
    (c₂ := fun u => -(J.g22 u * J.b22 u + J.g23 u * J.b23 u +
      2 * (J.k22 u * J.b12 u + J.k23 u * J.b13 u)))
    (c₃ := fun u => -3 * (J.k22 u * J.b22 u + J.k23 u * J.b23 u +
      J.h22 u * J.b12 u + J.h23 u * J.b13 u))
    (R := fun w => -(1 / 4 : ℝ) *
      (J.h22 (projH4 w) * J.b22 (projH4 w) + J.h23 (projH4 w) * J.b23 (projH4 w)))
    (hM_cd 1 2) contDiffOn_const
    (((hJ.hg22.mul hJ.hb12).add (hJ.hg23.mul hJ.hb13)).neg)
    ((((hJ.hg22.mul hJ.hb22).add (hJ.hg23.mul hJ.hb23)).add
      (contDiffOn_const.mul ((hJ.hk22.mul hJ.hb12).add (hJ.hk23.mul hJ.hb13)))).neg)
    hp hp0
    (continuousAt_const.mul
      (((((hcd_p0 hJ.hk22).mul (hcd_p0 hJ.hb22)).add ((hcd_p0 hJ.hk23).mul (hcd_p0 hJ.hb23))).add
        ((hcd_p0 hJ.hh22).mul (hcd_p0 hJ.hb12))).add ((hcd_p0 hJ.hh23).mul (hcd_p0 hJ.hb13))))
    (continuousAt_const.mul
      (((hcd_p0 hJ.hh22).mul (hcd_p0 hJ.hb22)).add ((hcd_p0 hJ.hh23).mul (hcd_p0 hJ.hb23))))
    (fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma22, jetGamma23,
        jetBeta2, jetBeta3, hb32, hb33, htau3]
      ring)
  have h21_eq : (fun z => M z 2 1) = fun z => M z 1 2 := funext fun _ => rfl
  have h13 := pderiv4_zero_poly_in_u
    (c₀ := fun _ => 0)
    (c₁ := fun u => -(J.g23 u * J.b12 u + J.g33 u * J.b13 u))
    (c₂ := fun u => -(J.g23 u * J.b22 u + J.g33 u * J.b23 u +
      2 * (J.k23 u * J.b12 u + J.k33 u * J.b13 u)))
    (c₃ := fun u => -3 * (J.k23 u * J.b22 u + J.k33 u * J.b23 u +
      J.h23 u * J.b12 u + J.h33 u * J.b13 u))
    (R := fun w => -(1 / 4 : ℝ) *
      (J.h23 (projH4 w) * J.b22 (projH4 w) + J.h33 (projH4 w) * J.b23 (projH4 w)))
    (hM_cd 1 3) contDiffOn_const
    (((hJ.hg23.mul hJ.hb12).add (hJ.hg33.mul hJ.hb13)).neg)
    ((((hJ.hg23.mul hJ.hb22).add (hJ.hg33.mul hJ.hb23)).add
      (contDiffOn_const.mul ((hJ.hk23.mul hJ.hb12).add (hJ.hk33.mul hJ.hb13)))).neg)
    hp hp0
    (continuousAt_const.mul
      (((((hcd_p0 hJ.hk23).mul (hcd_p0 hJ.hb22)).add ((hcd_p0 hJ.hk33).mul (hcd_p0 hJ.hb23))).add
        ((hcd_p0 hJ.hh23).mul (hcd_p0 hJ.hb12))).add ((hcd_p0 hJ.hh33).mul (hcd_p0 hJ.hb13))))
    (continuousAt_const.mul
      (((hcd_p0 hJ.hh23).mul (hcd_p0 hJ.hb22)).add ((hcd_p0 hJ.hh33).mul (hcd_p0 hJ.hb23))))
    (fun w _ => by
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma23, jetGamma33,
        jetBeta2, jetBeta3, hb32, hb33, htau3]
      ring)
  have h31_eq : (fun z => M z 3 1) = fun z => M z 1 3 := funext fun _ => rfl
  let R11 : Vec4 → ℝ := fun w =>
    let q := projH4 w
    let u := w 0
    ((1 / 4 : ℝ) * (J.g22 q * (J.b22 q) ^ 2 + 2 * J.g23 q * J.b22 q * J.b23 q +
        J.g33 q * (J.b23 q) ^ 2) +
     (J.k22 q * J.b12 q * J.b22 q +
        J.k23 q * (J.b12 q * J.b23 q + J.b13 q * J.b22 q) +
        J.k33 q * J.b13 q * J.b23 q) +
     (1 / 2 : ℝ) * (J.h22 q * (J.b12 q) ^ 2 + 2 * J.h23 q * J.b12 q * J.b13 q +
        J.h33 q * (J.b13 q) ^ 2)) +
    u * ((1 / 4 : ℝ) * (J.k22 q * (J.b22 q) ^ 2 + 2 * J.k23 q * J.b22 q * J.b23 q +
            J.k33 q * (J.b23 q) ^ 2) +
         (1 / 2 : ℝ) * (J.h22 q * J.b12 q * J.b22 q +
            J.h23 q * (J.b12 q * J.b23 q + J.b13 q * J.b22 q) +
            J.h33 q * J.b13 q * J.b23 q)) +
    u ^ 2 * ((1 / 8 : ℝ) * (J.h22 q * (J.b22 q) ^ 2 + 2 * J.h23 q * J.b22 q * J.b23 q +
        J.h33 q * (J.b23 q) ^ 2))
  have hR11_cd : ContDiffOn ℝ 3 R11 (cylH4 v_lo v_hi) := by
    have hp3 : ∀ {g : Vec4 → ℝ}, ContDiffOn ℝ 3 g (cylH4 v_lo v_hi) →
        ContDiffOn ℝ 3 (fun w => g (projH4 w)) (cylH4 v_lo v_hi) := fun hg =>
      hg.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
    have hu_cd : ContDiffOn ℝ 3 (fun w : Vec4 => w 0) (cylH4 v_lo v_hi) :=
      contDiffOn_coord4 0 (cylH4 v_lo v_hi)
    exact ((((contDiffOn_const.mul
        (((hp3 hJ.hg22).mul ((hp3 hJ.hb22).pow 2)).add
          (((contDiffOn_const.mul (hp3 hJ.hg23)).mul (hp3 hJ.hb22) |>.mul (hp3 hJ.hb23))) |>.add
          ((hp3 hJ.hg33).mul ((hp3 hJ.hb23).pow 2)))).add
      ((((hp3 hJ.hk22).mul (hp3 hJ.hb12) |>.mul (hp3 hJ.hb22)).add
        ((hp3 hJ.hk23).mul (((hp3 hJ.hb12).mul (hp3 hJ.hb23)).add
          ((hp3 hJ.hb13).mul (hp3 hJ.hb22))))).add
        ((hp3 hJ.hk33).mul (hp3 hJ.hb13) |>.mul (hp3 hJ.hb23)))).add
      (contDiffOn_const.mul
        (((hp3 hJ.hh22).mul ((hp3 hJ.hb12).pow 2)).add
          (((contDiffOn_const.mul (hp3 hJ.hh23)).mul (hp3 hJ.hb12) |>.mul (hp3 hJ.hb13))) |>.add
          ((hp3 hJ.hh33).mul ((hp3 hJ.hb13).pow 2))))).add
      (hu_cd.mul
        ((contDiffOn_const.mul
          (((hp3 hJ.hk22).mul ((hp3 hJ.hb22).pow 2)).add
            (((contDiffOn_const.mul (hp3 hJ.hk23)).mul (hp3 hJ.hb22) |>.mul (hp3 hJ.hb23))) |>.add
            ((hp3 hJ.hk33).mul ((hp3 hJ.hb23).pow 2)))).add
         (contDiffOn_const.mul
          ((((hp3 hJ.hh22).mul (hp3 hJ.hb12) |>.mul (hp3 hJ.hb22)).add
            ((hp3 hJ.hh23).mul (((hp3 hJ.hb12).mul (hp3 hJ.hb23)).add
              ((hp3 hJ.hb13).mul (hp3 hJ.hb22))))).add
            ((hp3 hJ.hh33).mul (hp3 hJ.hb13) |>.mul (hp3 hJ.hb23))))))).add
      ((hu_cd.pow 2).mul
        (contDiffOn_const.mul
          (((hp3 hJ.hh22).mul ((hp3 hJ.hb22).pow 2)).add
            (((contDiffOn_const.mul (hp3 hJ.hh23)).mul (hp3 hJ.hb22) |>.mul (hp3 hJ.hb23))) |>.add
            ((hp3 hJ.hh33).mul ((hp3 hJ.hb23).pow 2)))))
  have h11 := pderiv4_zero_poly_in_u
    (c₀ := fun _ => 0) (c₁ := fun _ => 0)
    (c₂ := fun u => 2 * (J.g22 u * (J.b12 u) ^ 2 + 2 * J.g23 u * J.b12 u * J.b13 u +
      J.g33 u * (J.b13 u) ^ 2))
    (c₃ := fun u => 6 * ((J.k22 u * (J.b12 u) ^ 2 + 2 * J.k23 u * J.b12 u * J.b13 u +
            J.k33 u * (J.b13 u) ^ 2) +
         (J.g22 u * J.b12 u * J.b22 u +
            J.g23 u * (J.b12 u * J.b23 u + J.b13 u * J.b22 u) +
            J.g33 u * J.b13 u * J.b23 u)))
    (R := R11)
    (hM_cd 1 1) contDiffOn_const contDiffOn_const
    (contDiffOn_const.mul
      (((hJ.hg22.mul (hJ.hb12.pow 2)).add
        (((contDiffOn_const.mul hJ.hg23).mul hJ.hb12) |>.mul hJ.hb13)).add
        (hJ.hg33.mul (hJ.hb13.pow 2))))
    hp hp0
    (continuousAt_const.mul
      (((((hcd_p0 hJ.hk22).mul ((hcd_p0 hJ.hb12).pow 2)).add
          (((continuousAt_const.mul (hcd_p0 hJ.hk23)).mul (hcd_p0 hJ.hb12)).mul
            (hcd_p0 hJ.hb13))).add
        ((hcd_p0 hJ.hk33).mul ((hcd_p0 hJ.hb13).pow 2))).add
       ((((hcd_p0 hJ.hg22).mul (hcd_p0 hJ.hb12)).mul (hcd_p0 hJ.hb22)).add
        ((hcd_p0 hJ.hg23).mul (((hcd_p0 hJ.hb12).mul (hcd_p0 hJ.hb23)).add
          ((hcd_p0 hJ.hb13).mul (hcd_p0 hJ.hb22)))) |>.add
        (((hcd_p0 hJ.hg33).mul (hcd_p0 hJ.hb13)).mul (hcd_p0 hJ.hb23)))))
    (hR11_cd.continuousOn.continuousAt (hopen.mem_nhds hp))
    (fun w _ => by
      dsimp [R11]
      simp [M, jetDoubleNullMetric4, doubleNullMetric4, jetGamma22, jetGamma23, jetGamma33,
        jetBeta2, jetBeta3, hb32, hb33, htau3]
      ring)
  refine ⟨jetDoubleNullMetric4_at_zero J hp0,
    h00.1, h02.1, h03.1, h20.1, h30.1, hp1_01, by rw [h10_eq, hp1_01],
    h11.2.1, h12.2.1, by rw [h21_eq, h12.2.1], h13.2.1, by rw [h31_eq, h13.2.1],
    h22.2.1, h23.2.1, by rw [h32_eq, h23.2.1], h33.2.1,
    h00.2, h02.2, h03.2, h20.2, h30.2, hp2_01, by rw [h10_eq, hp2_01],
    h11.2.2.1, h12.2.2.1, by rw [h21_eq, h12.2.2.1], h13.2.2.1, by rw [h31_eq, h13.2.2.1],
    h22.2.2.1, h23.2.2.1, by rw [h32_eq, h23.2.2.1], h33.2.2.1,
    h11.2.2.2⟩

end TruthMines.SubextremalKerrHorizonGluing
