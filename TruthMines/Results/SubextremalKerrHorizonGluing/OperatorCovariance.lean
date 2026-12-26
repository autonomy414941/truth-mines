module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OperatorTaylor

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 2. `stereoTransition4` & `halfTurnPolar4` Covariance of Linearized Stages 1–5 -/

lemma linRicci4_symm_on {U : Set Vec4} (hU : IsOpen U)
    {g₀ g₁ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ 4 (fun z => g₀ z a d) U)
    (hg₁ : ∀ a d : Fin 4, ContDiffOn ℝ 4 (fun z => g₁ z a d) U)
    (hsy₀ : ∀ z ∈ U, (g₀ z).IsSymm)
    (hsy₁ : ∀ z ∈ U, (g₁ z).IsSymm)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0) :
    (∀ w ∈ U, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₁ w ν μ) ∧
    (∀ w ∈ U, ∀ α μ ν : Fin 4,
      pderiv4 α (fun z => linRicci4 g₀ g₁ z μ ν) w =
        pderiv4 α (fun z => linRicci4 g₀ g₁ z ν μ) w) := by
  have hpt : ∀ w ∈ U, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₁ w ν μ := by
    intro w hw μ ν
    let gt : ℝ → Sym2Field4 := fun t z => g₀ z + t • g₁ z
    have hgt_cont : ContinuousOn (fun q : ℝ × Vec4 => (gt q.1 q.2).det) (Set.univ ×ˢ U) := by
      have hfn : (fun q : ℝ × Vec4 => (gt q.1 q.2).det) =
          fun q : ℝ × Vec4 => ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) *
              (gt q.1 q.2 (σ 0) 0 * gt q.1 q.2 (σ 1) 1 *
               gt q.1 q.2 (σ 2) 2 * gt q.1 q.2 (σ 3) 3) := by
        ext q; rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      rw [hfn]
      have he : ∀ i j : Fin 4, ContinuousOn (fun q : ℝ × Vec4 => gt q.1 q.2 i j) (Set.univ ×ˢ U) :=
        fun i j => ((hg₀ i j).continuousOn.comp continuous_snd.continuousOn fun _ hq => hq.2).add
          (continuous_fst.continuousOn.mul
            ((hg₁ i j).continuousOn.comp continuous_snd.continuousOn fun _ hq => hq.2))
      exact continuousOn_finsetSum Finset.univ fun σ _ =>
        continuousOn_const.mul
          ((((he (σ 0) 0).mul (he (σ 1) 1)).mul (he (σ 2) 2)).mul (he (σ 3) 3))
    have hnhds : ∀ᶠ q : ℝ × Vec4 in 𝓝 ((0 : ℝ), w), q.2 ∈ U ∧ (gt q.1 q.2).det ≠ 0 := by
      have h1 : Set.univ ×ˢ U ∈ 𝓝 ((0 : ℝ), w) :=
        (isOpen_univ.prod hU).mem_nhds ⟨trivial, hw⟩
      have h2 := (hgt_cont.continuousAt h1).preimage_mem_nhds
        (isOpen_ne.mem_nhds (by simpa [gt] using hdet₀ w hw))
      filter_upwards [h1, h2] with q hq1 hq2 using ⟨hq1.2, hq2⟩
    rcases mem_nhds_prod_iff.mp hnhds with ⟨S_t, hSt, V_w, hVw, hsub_prod⟩
    rcases mem_nhds_iff.mp hVw with ⟨V, hV_subV, hV_open, hw_V⟩
    have hev_t : (fun t : ℝ => ricci4 (gt t) w μ ν) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => ricci4 (gt t) w ν μ) := by
      filter_upwards [hSt] with t ht
      have hV_sub : V ⊆ {z : Vec4 | z ∈ U ∧ (gt t z).det ≠ 0} := fun z hz =>
        hsub_prod (show (t, z) ∈ S_t ×ˢ V_w from ⟨ht, hV_subV hz⟩)
      exact ricci4_symm_on hV_open
        (fun p q => (((hg₀ p q).of_le (by norm_num)).mono fun _ hz => (hV_sub hz).1).add
          (contDiffOn_const.mul (((hg₁ p q).of_le (by norm_num)).mono fun _ hz => (hV_sub hz).1)))
        (fun z hz => by
          ext i j
          change g₀ z j i + t * g₁ z j i = g₀ z i j + t * g₁ z i j
          rw [(hsy₀ z (hV_sub hz).1).apply i j, (hsy₁ z (hV_sub hz).1).apply i j])
        (fun z hz => (hV_sub hz).2) hw_V μ ν
    have hd1 := (hasDerivAt_ricci4_and_pderiv4 hU hg₀ hg₁ hdet₀ hw μ ν).1
    have hd2 := (hasDerivAt_ricci4_and_pderiv4 hU hg₀ hg₁ hdet₀ hw ν μ).1
    exact (hd1.congr_of_eventuallyEq hev_t.symm).unique hd2
  refine ⟨hpt, fun w hw α μ ν => ?_⟩
  have hev : (fun z => linRicci4 g₀ g₁ z μ ν) =ᶠ[𝓝 w] (fun z => linRicci4 g₀ g₁ z ν μ) := by
    filter_upwards [hU.mem_nhds hw] with z hz using hpt z hz μ ν
  unfold pderiv4
  rw [hev.fderiv_eq]

/-- Pure 2D algebraic covariance of `Δ₀`, Stage-1 drift trace, Stage-1/4 vector inversion, and
Stage-2/5 `linStage2MatEntry` contraction under any invertible `2 × 2` symmetric Jacobian matrix
`M = [[m22, m23], [m23, m33]]` with inverse `N = [[n22, n23], [n23, n33]]`. -/
private lemma linStages_alg_pull2D
    {m22 m23 m33 n22 n23 n33 : ℝ}
    (hmn1 : m22 * n22 + m23 * n23 = 1)
    (hmn2 : m22 * n23 + m23 * n33 = 0)
    (hmn3 : m23 * n22 + m33 * n23 = 0)
    (hmn4 : m23 * n23 + m33 * n33 = 1)
    {g0 g1 g2 : ℝ} (hΔ : g0 * g2 - g1 ^ 2 ≠ 0) :
    let ps0 := fun t0 t1 t2 : ℝ => m22 ^ 2 * t0 + 2 * m22 * m23 * t1 + m23 ^ 2 * t2
    let ps1 := fun t0 t1 t2 : ℝ => m22 * m23 * t0 + (m22 * m33 + m23 ^ 2) * t1 + m23 * m33 * t2
    let ps2 := fun t0 t1 t2 : ℝ => m23 ^ 2 * t0 + 2 * m23 * m33 * t1 + m33 ^ 2 * t2
    let pv2 := fun v2 v3 : ℝ => n22 * v2 + n23 * v3
    let pv3 := fun v2 v3 : ℝ => n23 * v2 + n33 * v3
    let gN0 := ps0 g0 g1 g2
    let gN1 := ps1 g0 g1 g2
    let gN2 := ps2 g0 g1 g2
    let Δ := g0 * g2 - g1 ^ 2
    let ΔN := gN0 * gN2 - gN1 ^ 2
    (∀ dg0 dg1 dg2 : ℝ,
      (gN2 * ps0 dg0 dg1 dg2 + gN0 * ps2 dg0 dg1 dg2 - 2 * gN1 * ps1 dg0 dg1 dg2) / (2 * ΔN) =
        (g2 * dg0 + g0 * dg2 - 2 * g1 * dg1) / (2 * Δ)) ∧
    (∀ δg0 δg1 δg2 b2 b3 : ℝ,
      ps0 δg0 δg1 δg2 * pv2 b2 b3 + ps1 δg0 δg1 δg2 * pv3 b2 b3 =
        m22 * (δg0 * b2 + δg1 * b3) + m23 * (δg1 * b2 + δg2 * b3) ∧
      ps1 δg0 δg1 δg2 * pv2 b2 b3 + ps2 δg0 δg1 δg2 * pv3 b2 b3 =
        m23 * (δg0 * b2 + δg1 * b3) + m33 * (δg1 * b2 + δg2 * b3)) ∧
    (∀ q2 q3 : ℝ,
      -(gN2 * (m22 * q2 + m23 * q3) - gN1 * (m23 * q2 + m33 * q3)) / ΔN =
        pv2 (-(g2 * q2 - g1 * q3) / Δ) (-(-g1 * q2 + g0 * q3) / Δ) ∧
      -(-gN1 * (m22 * q2 + m23 * q3) + gN0 * (m23 * q2 + m33 * q3)) / ΔN =
        pv3 (-(g2 * q2 - g1 * q3) / Δ) (-(-g1 * q2 + g0 * q3) / Δ)) ∧
    (∀ dg0 dg1 dg2 k0 k1 k2 : ℝ,
      let dgN0 := ps0 dg0 dg1 dg2
      let dgN1 := ps1 dg0 dg1 dg2
      let dgN2 := ps2 dg0 dg1 dg2
      let kN : Fin 3 → ℝ := ![ps0 k0 k1 k2, ps1 k0 k1 k2, ps2 k0 k1 k2]
      let kS : Fin 3 → ℝ := ![k0, k1, k2]
      let rS := fun i : Fin 3 => ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 i j * kS j
      (∑ j : Fin 3, linStage2MatEntry gN0 gN1 gN2 dgN0 dgN1 dgN2 0 j * kN j) =
        ps0 (rS 0) (rS 1) (rS 2) ∧
      (∑ j : Fin 3, linStage2MatEntry gN0 gN1 gN2 dgN0 dgN1 dgN2 1 j * kN j) =
        ps1 (rS 0) (rS 1) (rS 2) ∧
      (∑ j : Fin 3, linStage2MatEntry gN0 gN1 gN2 dgN0 dgN1 dgN2 2 j * kN j) =
        ps2 (rS 0) (rS 1) (rS 2)) := by
  intro ps0 ps1 ps2 pv2 pv3 gN0 gN1 gN2 Δ ΔN
  let detM := m22 * m33 - m23 ^ 2
  have hdet_prod : detM * (n22 * n33 - n23 ^ 2) = 1 := by
    dsimp [detM]
    calc (m22 * m33 - m23 ^ 2) * (n22 * n33 - n23 ^ 2)
        = (m22 * n22 + m23 * n23) * (m23 * n23 + m33 * n33) -
          (m22 * n23 + m23 * n33) * (m23 * n22 + m33 * n23) := by ring
      _ = 1 := by rw [hmn1, hmn2, hmn3, hmn4]; ring
  have hdetM_ne : detM ≠ 0 := left_ne_zero_of_mul_eq_one hdet_prod
  have hm33_eq : m33 = detM * n22 := by
    dsimp [detM]; linear_combination -m33 * hmn1 + m23 * hmn3
  have hm23_eq : m23 = -detM * n23 := by
    dsimp [detM]; linear_combination m33 * hmn2 - m23 * hmn4
  have hm22_eq : m22 = detM * n33 := by
    dsimp [detM]; linear_combination -m22 * hmn4 + m23 * hmn2
  have hΔN_eq : ΔN = detM ^ 2 * Δ := by
    dsimp [ΔN, Δ, gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring
  have hΔN_ne : ΔN ≠ 0 := by rw [hΔN_eq]; exact mul_ne_zero (pow_ne_zero 2 hdetM_ne) hΔ
  refine ⟨fun dg0 dg1 dg2 => ?_, fun δg0 δg1 δg2 b2 b3 => ?_,
          fun q2 q3 => ?_, fun dg0 dg1 dg2 k0 k1 k2 => ?_⟩
  · have hnum : gN2 * ps0 dg0 dg1 dg2 + gN0 * ps2 dg0 dg1 dg2 - 2 * gN1 * ps1 dg0 dg1 dg2 =
        detM ^ 2 * (g2 * dg0 + g0 * dg2 - 2 * g1 * dg1) := by
      dsimp [gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring
    rw [hnum, hΔN_eq]; field_simp [hdetM_ne, hΔ]
  · dsimp [ps0, ps1, ps2, pv2, pv3]
    constructor
    · linear_combination
        (m22 * δg0 + m23 * δg1) * b2 * hmn1 + (m22 * δg0 + m23 * δg1) * b3 * hmn2 +
        (m22 * δg1 + m23 * δg2) * b2 * hmn3 + (m22 * δg1 + m23 * δg2) * b3 * hmn4
    · linear_combination
        (m23 * δg0 + m33 * δg1) * b2 * hmn1 + (m23 * δg0 + m33 * δg1) * b3 * hmn2 +
        (m23 * δg1 + m33 * δg2) * b2 * hmn3 + (m23 * δg1 + m33 * δg2) * b3 * hmn4
  · constructor
    · have hnum : gN2 * (m22 * q2 + m23 * q3) - gN1 * (m23 * q2 + m33 * q3) =
          detM * (m33 * (g2 * q2 - g1 * q3) - m23 * (-g1 * q2 + g0 * q3)) := by
        dsimp [gN1, gN2, ps1, ps2, detM]; ring
      rw [hnum, hm33_eq, hm23_eq, hΔN_eq]
      dsimp [pv2]; field_simp [hdetM_ne, hΔ]; ring
    · have hnum : -gN1 * (m22 * q2 + m23 * q3) + gN0 * (m23 * q2 + m33 * q3) =
          detM * (-m23 * (g2 * q2 - g1 * q3) + m22 * (-g1 * q2 + g0 * q3)) := by
        dsimp [gN0, gN1, ps0, ps1, detM]; ring
      rw [hnum, hm23_eq, hm22_eq, hΔN_eq]
      dsimp [pv3]; field_simp [hdetM_ne, hΔ]; ring
  · dsimp only
    have hsum_eq : ∀ (a0 a1 a2 d0 d1 d2 c0 c1 c2 : ℝ), a0 * a2 - a1 ^ 2 ≠ 0 →
        ((4 * (a0 * a2 - a1 ^ 2)) *
          (∑ j : Fin 3, linStage2MatEntry a0 a1 a2 d0 d1 d2 0 j * (![c0, c1, c2] : Fin 3 → ℝ) j) =
          -(a0 * d2 + 2 * a1 * d1 - 2 * a2 * d0) * c0 - (-4 * a0 * d1 + 2 * a1 * d0) * c1 - (a0 * d0) * c2) ∧
        ((4 * (a0 * a2 - a1 ^ 2)) *
          (∑ j : Fin 3, linStage2MatEntry a0 a1 a2 d0 d1 d2 1 j * (![c0, c1, c2] : Fin 3 → ℝ) j) =
          -(2 * a1 * d2 - a2 * d1) * c0 - (-a0 * d2 - a2 * d0) * c1 - (-a0 * d1 + 2 * a1 * d0) * c2) ∧
        ((4 * (a0 * a2 - a1 ^ 2)) *
          (∑ j : Fin 3, linStage2MatEntry a0 a1 a2 d0 d1 d2 2 j * (![c0, c1, c2] : Fin 3 → ℝ) j) =
          -(a2 * d2) * c0 - (2 * a1 * d2 - 4 * a2 * d1) * c1 - (-2 * a0 * d2 + 2 * a1 * d1 + a2 * d0) * c2) := by
      intro a0 a1 a2 d0 d1 d2 c0 c1 c2 ha
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [Fin.sum_univ_three, linStage2MatEntry, Fin.zero_eta, Fin.mk_one,
           Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
         field_simp [ha]; ring)
    have h4ΔN_ne : 4 * ΔN ≠ 0 := mul_ne_zero (by norm_num) hΔN_ne
    obtain ⟨eN0, eN1, eN2⟩ := hsum_eq gN0 gN1 gN2 (ps0 dg0 dg1 dg2) (ps1 dg0 dg1 dg2) (ps2 dg0 dg1 dg2)
      (ps0 k0 k1 k2) (ps1 k0 k1 k2) (ps2 k0 k1 k2) hΔN_ne
    obtain ⟨eS0, eS1, eS2⟩ := hsum_eq g0 g1 g2 dg0 dg1 dg2 k0 k1 k2 hΔ
    change (4 * ΔN) * _ = _ at eN0 eN1 eN2
    change (4 * Δ) * _ = _ at eS0 eS1 eS2
    refine ⟨mul_left_cancel₀ h4ΔN_ne ?_, mul_left_cancel₀ h4ΔN_ne ?_, mul_left_cancel₀ h4ΔN_ne ?_⟩
    · rw [eN0, hΔN_eq]
      have hr : (4 * (detM ^ 2 * Δ)) * ps0
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) =
          detM ^ 2 * ps0 ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) := by
        dsimp [ps0]; ring
      rw [hr, eS0, eS1, eS2]
      dsimp [gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring
    · rw [eN1, hΔN_eq]
      have hr : (4 * (detM ^ 2 * Δ)) * ps1
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) =
          detM ^ 2 * ps1 ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) := by
        dsimp [ps1]; ring
      rw [hr, eS0, eS1, eS2]
      dsimp [gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring
    · rw [eN2, hΔN_eq]
      have hr : (4 * (detM ^ 2 * Δ)) * ps2
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) =
          detM ^ 2 * ps2 ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) := by
        dsimp [ps2]; ring
      rw [hr, eS0, eS1, eS2]
      dsimp [gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring

private lemma pderiv4_one_comp_vShift {Φ : Vec4 → Vec4} {U : Set Vec4} (hU : IsOpen U)
    (hΦ_cd : ContDiffOn ℝ 1 Φ U)
    (hshift : ∀ y : Vec4, ∀ s : ℝ, Φ (y + s • basisVec4 1) = Φ y + s • basisVec4 1)
    {f : Vec4 → ℝ} {y : Vec4} (hy : y ∈ U) (hf : DifferentiableAt ℝ f (Φ y)) :
    pderiv4 1 (fun w => f (Φ w)) y = pderiv4 1 f (Φ y) := by
  have hd_Φ : DifferentiableAt ℝ Φ y :=
    (hΦ_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun s : ℝ => f (Φ (y + s • basisVec4 1))) (pderiv4 1 f (Φ y)) 0 := by
    simp_rw [hshift]
    have hfd : HasFDerivAt f (fderiv ℝ f (Φ y)) (Φ y + (0 : ℝ) • basisVec4 1) := by
      simpa using hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (Φ y) 1 0)
  exact pderiv4_eq_of_hasDerivAt (hf.comp y hd_Φ) hline

private lemma pderiv4_one_stereoPullSym {t22 t23 t33 : Vec4 → ℝ} {y : Vec4}
    (hy : y ∈ annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
    (h22 : DifferentiableAt ℝ t22 (stereoTransition4 y))
    (h23 : DifferentiableAt ℝ t23 (stereoTransition4 y))
    (h33 : DifferentiableAt ℝ t33 (stereoTransition4 y)) :
    pderiv4 1 (stereoPullSym22 t22 t23 t33) y =
      stereoPullSym22 (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y ∧
    pderiv4 1 (stereoPullSym23 t22 t23 t33) y =
      stereoPullSym23 (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y ∧
    pderiv4 1 (stereoPullSym33 t22 t23 t33) y =
      stereoPullSym33 (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have hWa_open : IsOpen Wa := isOpen_annulusCylH4 _ _ _
  have hΦ_cd : ContDiffOn ℝ 1 stereoTransition4 Wa :=
    contDiffOn_stereoTransition4.mono fun z hz => ne_of_gt (by linarith [hz.2])
  have hshift1 : ∀ w : Vec4, ∀ s : ℝ,
      stereoTransition4 (w + s • basisVec4 1) = stereoTransition4 w + s • basisVec4 1 := by
    intro w s; ext m; fin_cases m <;> simp [stereoTransition4, basisVec4_apply]
  have hj_shift : ∀ s : ℝ,
      stereoJac22 (y + s • basisVec4 1) = stereoJac22 y ∧
      stereoJac23 (y + s • basisVec4 1) = stereoJac23 y ∧
      stereoJac33 (y + s • basisVec4 1) = stereoJac33 y := fun s => by
    simp [stereoJac22, stereoJac23, stereoJac33, basisVec4_apply]
  have hd_Φ : DifferentiableAt ℝ stereoTransition4 y :=
    (hΦ_cd.contDiffAt (hWa_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hc2 := contDiffOn_coord4 (n := 1) 2 Wa
  have hc3 := contDiffOn_coord4 (n := 1) 3 Wa
  have hρ_sq := ((hc2.pow 2).add (hc3.pow 2)).pow 2
  have hρ2_ne : ∀ z ∈ Wa, ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (ne_of_gt (by linarith [hz.2]))
  have hd_j22 : DifferentiableAt ℝ stereoJac22 y :=
    ((((hc3.pow 2).sub (hc2.pow 2)).div hρ_sq hρ2_ne).contDiffAt (hWa_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hd_j23 : DifferentiableAt ℝ stereoJac23 y :=
    (((((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3).div hρ_sq hρ2_ne).contDiffAt (hWa_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hd_j33 : DifferentiableAt ℝ stereoJac33 y :=
    ((((hc2.pow 2).sub (hc3.pow 2)).div hρ_sq hρ2_ne).contDiffAt (hWa_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hl22 : HasDerivAt (fun s : ℝ => t22 (stereoTransition4 (y + s • basisVec4 1)))
      (pderiv4 1 t22 (stereoTransition4 y)) 0 := by
    simp_rw [hshift1]
    have hfd : HasFDerivAt t22 (fderiv ℝ t22 (stereoTransition4 y))
        (stereoTransition4 y + (0 : ℝ) • basisVec4 1) := by simpa using h22.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (stereoTransition4 y) 1 0)
  have hl23 : HasDerivAt (fun s : ℝ => t23 (stereoTransition4 (y + s • basisVec4 1)))
      (pderiv4 1 t23 (stereoTransition4 y)) 0 := by
    simp_rw [hshift1]
    have hfd : HasFDerivAt t23 (fderiv ℝ t23 (stereoTransition4 y))
        (stereoTransition4 y + (0 : ℝ) • basisVec4 1) := by simpa using h23.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (stereoTransition4 y) 1 0)
  have hl33 : HasDerivAt (fun s : ℝ => t33 (stereoTransition4 (y + s • basisVec4 1)))
      (pderiv4 1 t33 (stereoTransition4 y)) 0 := by
    simp_rw [hshift1]
    have hfd : HasFDerivAt t33 (fderiv ℝ t33 (stereoTransition4 y))
        (stereoTransition4 y + (0 : ℝ) • basisVec4 1) := by simpa using h33.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (stereoTransition4 y) 1 0)
  refine ⟨pderiv4_eq_of_hasDerivAt
      ((((hd_j22.pow 2).fun_mul (h22.comp y hd_Φ)).fun_add
        ((((differentiableAt_const (2 : ℝ)).fun_mul hd_j22).fun_mul hd_j23).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j23.pow 2).fun_mul (h33.comp y hd_Φ))) ?_,
    pderiv4_eq_of_hasDerivAt
      ((((hd_j22.fun_mul hd_j23).fun_mul (h22.comp y hd_Φ)).fun_add
        (((hd_j22.fun_mul hd_j33).fun_add (hd_j23.pow 2)).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j23.fun_mul hd_j33).fun_mul (h33.comp y hd_Φ))) ?_,
    pderiv4_eq_of_hasDerivAt
      ((((hd_j23.pow 2).fun_mul (h22.comp y hd_Φ)).fun_add
        ((((differentiableAt_const (2 : ℝ)).fun_mul hd_j23).fun_mul hd_j33).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j33.pow 2).fun_mul (h33.comp y hd_Φ))) ?_⟩
  · have hfn : (fun s : ℝ => stereoPullSym22 t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (stereoJac22 y) ^ 2 * t22 (stereoTransition4 (y + s • basisVec4 1))) +
          (fun s : ℝ => (2 * stereoJac22 y * stereoJac23 y) * t23 (stereoTransition4 (y + s • basisVec4 1)))) +
         (fun s : ℝ => (stereoJac23 y) ^ 2 * t33 (stereoTransition4 (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, stereoPullSym22, (hj_shift s).1, (hj_shift s).2.1]
    rw [hfn]; unfold stereoPullSym22
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
  · have hfn : (fun s : ℝ => stereoPullSym23 t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (stereoJac22 y * stereoJac23 y) * t22 (stereoTransition4 (y + s • basisVec4 1))) +
          (fun s : ℝ => (stereoJac22 y * stereoJac33 y + (stereoJac23 y) ^ 2) *
            t23 (stereoTransition4 (y + s • basisVec4 1)))) +
         (fun s : ℝ => (stereoJac23 y * stereoJac33 y) * t33 (stereoTransition4 (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, stereoPullSym23, (hj_shift s).1, (hj_shift s).2.1, (hj_shift s).2.2]
    rw [hfn]; unfold stereoPullSym23
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
  · have hfn : (fun s : ℝ => stereoPullSym33 t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (stereoJac23 y) ^ 2 * t22 (stereoTransition4 (y + s • basisVec4 1))) +
          (fun s : ℝ => (2 * stereoJac23 y * stereoJac33 y) * t23 (stereoTransition4 (y + s • basisVec4 1)))) +
         (fun s : ℝ => (stereoJac33 y) ^ 2 * t33 (stereoTransition4 (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, stereoPullSym33, (hj_shift s).2.1, (hj_shift s).2.2]
    rw [hfn]; unfold stereoPullSym33
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
private lemma linStage_curv_stereoPullback_on (b : ℝ) (hb : |b| < 1)
    {δJ_N δJ_S : DoubleNullJetData4}
    (hN : JetSmoothOn4 δJ_N) (hS : JetSmoothOn4 δJ_S)
    (heq : JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      δJ_N (stereoPullbackJetData4 δJ_S))
    (J_N J_S : DoubleNullJetData4)
    (hJN_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_N)
    (hJS_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_S)
    (hJN_0 : J_N.toStage0 = (unitKerrVacJet b hb true).toStage0)
    (hJS_0 : J_S.toStage0 = (unitKerrVacJet b hb false).toStage0)
    (hJN_sm : JetSmoothOn4 J_N) (hJS_sm : JetSmoothOn4 J_S)
    (hJ_eq : JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      J_N (stereoPullbackJetData4 J_S))
    {p : Vec4} (hp : p ∈ annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)) (hp0 : p 0 = 0) :
    let sp := stereoTransition4 p
    (ricci4 (jetDoubleNullMetric4 J_N) p 1 2 =
      stereoJac22 p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 2 +
        stereoJac23 p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J_N) p 1 3 =
      stereoJac23 p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 2 +
        stereoJac33 p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J_N) p 2 2 =
      stereoPullSym22 (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p ∧
     ricci4 (jetDoubleNullMetric4 J_N) p 2 3 =
      stereoPullSym23 (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p ∧
     ricci4 (jetDoubleNullMetric4 J_N) p 3 3 =
      stereoPullSym33 (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p) ∧
    (linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 0 1 =
      linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 1 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 1 2 =
      stereoJac22 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 2 +
        stereoJac23 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 1 3 =
      stereoJac23 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 2 +
        stereoJac33 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 0 2 =
      stereoJac22 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 2 +
        stereoJac23 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 0 3 =
      stereoJac23 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 2 +
        stereoJac33 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 2 2 =
      stereoPullSym22 (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 2 3 =
      stereoPullSym23 (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 3 3 =
      stereoPullSym33 (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p) ∧
    (pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) w 2 2) p =
      stereoPullSym22
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) w 2 3) p =
      stereoPullSym23
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) w 3 3) p =
      stereoPullSym33
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p) := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have hWa_open : IsOpen Wa := isOpen_annulusCylH4 _ _ _
  have hWa_sub : Wa ⊆ cylH4 0 2 := fun z hz =>
    ⟨⟨by linarith [hz.1.1.1], by linarith [hz.1.1.2]⟩, hz.1.2⟩
  have hWa_proj : ∀ w ∈ Wa, projH4 w ∈ Wa := fun w hw =>
    ⟨projH4_mem_cylH4.mpr hw.1, by simpa [projH4_eq_mkVec4] using hw.2⟩
  have hS_maps : MapsTo stereoTransition4 Wa (cylH4 0 2) := fun z hz => by
    have h1 := (stereoTransition4_mem_cylH4_of_annulus hz).1
    exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
  have hρ_ne : ∀ y ∈ Wa, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
  obtain ⟨hUN_open, hHN_mem, hgN_cd, hgN_det, _⟩ :=
    unitKerrStage_domain_and_smooth b hb true J_N hJN_m hJN_0
  obtain ⟨hUS_open, hHS_mem, hgS_cd, hgS_det, hgS_symm⟩ :=
    unitKerrStage_domain_and_smooth b hb false J_S hJS_m hJS_0
  let U' := {y ∈ Wa ∩ jetDoubleNullDomain4 0 2 J_N |
    stereoTransition4 y ∈ jetDoubleNullDomain4 0 2 J_S}
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨⟨hyWa, hyN⟩, hyS⟩
    have hst_cont : ContinuousAt stereoTransition4 y :=
      (contDiffOn_stereoTransition4 (r := (1 : WithTop ℕ∞)).continuousOn).continuousAt
        ((isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
          continuous_const).mem_nhds (hρ_ne y hyWa))
    exact Filter.inter_mem
      (Filter.inter_mem (hWa_open.mem_nhds hyWa) (hUN_open.mem_nhds hyN))
      (hst_cont.preimage_mem_nhds (hUS_open.mem_nhds hyS))
  have hp_U' : p ∈ U' :=
    ⟨⟨hp, hHN_mem p (hWa_sub hp) hp0⟩,
     hHS_mem (stereoTransition4 p) (hS_maps hp) (by simp [stereoTransition4, hp0])⟩
  have hpb₀ : ∀ y ∈ U',
      jetDoubleNullMetric4 J_N y =
        pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) y := fun y hy => by
    rw [pullback_stereoTransition4_jetDoubleNullMetric4_eq _ (hρ_ne y hy.1.1)]
    exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hWa_proj hJ_eq y hy.1.1
  have hpb₁ : ∀ y ∈ U',
      linJetMetric4 J_N δJ_N y =
        pullbackSym2_4 stereoTransition4 (linJetMetric4 J_S δJ_S) y := fun y hy => by
    rw [pullback_stereoTransition4_linJetMetric4_eq J_S δJ_S (hρ_ne y hy.1.1)]
    have h1 := linJetMetric4_eq_on_of_jetDataEqOn4 hWa_proj J_N heq y hy.1.1
    have h2 : linJetMetric4 J_N (stereoPullbackJetData4 δJ_S) y =
        linJetMetric4 (stereoPullbackJetData4 J_S) (stereoPullbackJetData4 δJ_S) y := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
        hJ_eq (projH4 y) (hWa_proj y hy.1.1)
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    exact h1.trans h2
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h2le : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hgS_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J_S z r s) (jetDoubleNullDomain4 0 2 J_S) :=
    fun r s => ((hgS_cd r s).of_le h4le).mono fun _ hw => hw.1
  have hgN_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J_N z r s) U' :=
    fun r s => ((hgN_cd r s).of_le h4le).mono fun _ hw => hw.1.2.1
  have hhS_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J_S δJ_S z r s) (jetDoubleNullDomain4 0 2 J_S) :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJS_sm hS r s).of_le h4le).mono
      fun _ hw => hw.1
  have hhN_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J_N δJ_N z r s) U' :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJN_sm hN r s).of_le h4le).mono
      fun _ hw => hw.1.2.1
  have hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 stereoTransition4 y).det := fun y hy => by
    rw [det_jacobianMat4_stereoTransition4 (hρ_ne y hy.1.1)]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (by norm_num) (pow_ne_zero 2 (hρ_ne y hy.1.1)))
  have hjac_p : jacobianMat4 stereoTransition4 p =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, stereoJac22 p, stereoJac23 p;
         0, 0, stereoJac23 p, stereoJac33 p] := by
    simpa [stereoJac22, stereoJac23, stereoJac33] using jacobianMat4_stereoTransition4 (hρ_ne p hp)
  have hric_pb : ∀ a d : Fin 4,
      ricci4 (jetDoubleNullMetric4 J_N) p a d =
        ∑ r : Fin 4, ∑ s : Fin 4,
          ricci4 (jetDoubleNullMetric4 J_S) (stereoTransition4 p) r s *
            jacobianMat4 stereoTransition4 p r a * jacobianMat4 stereoTransition4 p s d := by
    intro a d
    rw [(ricci4_and_pderiv4_eq_on_open hU'_open hpb₀).1 p hp_U' a d,
        ricci4_pullback_on hU'_open hUS_open (fun _ hy => hy.2)
          ((contDiffOn_stereoTransition4 (r := (3 : WithTop ℕ∞))).mono fun y hy => hρ_ne y hy.1.1)
          (fun r s => ((hgS_cd r s).of_le h2le).mono fun _ hw => hw.1)
          hgS_symm hp_U' (hJ_unit p hp_U') (isUnit_iff_ne_zero.mpr (hgS_det _ hp_U'.2)) a d]
  have hlin_pb := fun a d : Fin 4 =>
    linRicci4_and_pderiv4_zero_pullback_on hU'_open hUS_open (fun _ hy => hy.2)
      ((contDiffOn_stereoTransition4 (r := (4 : WithTop ℕ∞))).mono fun y hy => hρ_ne y hy.1.1)
      hJ_unit stereoTransition4_shift_basis0
      (fun y hy t ht => by
        rw [jacobianMat4_stereoTransition4 (hρ_ne _ ht.1.1),
            jacobianMat4_stereoTransition4 (hρ_ne _ hy.1.1)]
        simp [basisVec4_apply])
      hgS_cd4 hhS_cd4 hgN_cd4 hhN_cd4 hgS_symm
      (fun z _ => isSymm_linJetMetric4 J_S δJ_S z)
      hgS_det (fun y hy => hgN_det y hy.1.2) hpb₀ hpb₁ hp_U' a d
  have hric_sy : ricci4 (jetDoubleNullMetric4 J_S) (stereoTransition4 p) 3 2 =
      ricci4 (jetDoubleNullMetric4 J_S) (stereoTransition4 p) 2 3 :=
    ricci4_symm_on hUS_open (fun r s => (hgS_cd4 r s).of_le (by norm_num))
      hgS_symm hgS_det hp_U'.2 3 2
  obtain ⟨hlin_sy0, hlin_sy1⟩ := linRicci4_symm_on hUS_open hgS_cd4 hhS_cd4
    hgS_symm (fun z _ => isSymm_linJetMetric4 J_S δJ_S z) hgS_det
  have hls0 := hlin_sy0 (stereoTransition4 p) hp_U'.2 3 2
  have hls1 := hlin_sy1 (stereoTransition4 p) hp_U'.2 0 3 2
  have hcontract : ∀ (R : Fin 4 → Fin 4 → ℝ), R 3 2 = R 2 3 →
      let S := fun a d : Fin 4 =>
        ∑ r : Fin 4, ∑ s : Fin 4,
          R r s * jacobianMat4 stereoTransition4 p r a * jacobianMat4 stereoTransition4 p s d
      S 0 1 = R 0 1 ∧
      S 1 2 = stereoJac22 p * R 1 2 + stereoJac23 p * R 1 3 ∧
      S 1 3 = stereoJac23 p * R 1 2 + stereoJac33 p * R 1 3 ∧
      S 0 2 = stereoJac22 p * R 0 2 + stereoJac23 p * R 0 3 ∧
      S 0 3 = stereoJac23 p * R 0 2 + stereoJac33 p * R 0 3 ∧
      S 2 2 = (stereoJac22 p) ^ 2 * R 2 2 + 2 * stereoJac22 p * stereoJac23 p * R 2 3 +
        (stereoJac23 p) ^ 2 * R 3 3 ∧
      S 2 3 = stereoJac22 p * stereoJac23 p * R 2 2 +
        (stereoJac22 p * stereoJac33 p + (stereoJac23 p) ^ 2) * R 2 3 +
        stereoJac23 p * stereoJac33 p * R 3 3 ∧
      S 3 3 = (stereoJac23 p) ^ 2 * R 2 2 + 2 * stereoJac23 p * stereoJac33 p * R 2 3 +
        (stereoJac33 p) ^ 2 * R 3 3 := by
    intro R hR32
    dsimp only
    simp only [hjac_p, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, hR32]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  obtain ⟨_, cR12, cR13, _, _, cR22, cR23, cR33⟩ :=
    hcontract (ricci4 (jetDoubleNullMetric4 J_S) (stereoTransition4 p)) hric_sy
  obtain ⟨cL01, cL12, cL13, cL02, cL03, cL22, cL23, cL33⟩ :=
    hcontract (linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) (stereoTransition4 p)) hls0
  obtain ⟨_, _, _, _, _, cD22, cD23, cD33⟩ :=
    hcontract (fun r s => pderiv4 0
      (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u r s)
      (stereoTransition4 p)) hls1
  exact ⟨⟨(hric_pb 1 2).trans cR12, (hric_pb 1 3).trans cR13,
    (hric_pb 2 2).trans cR22, (hric_pb 2 3).trans cR23, (hric_pb 3 3).trans cR33⟩,
    ⟨(hlin_pb 0 1).1.trans cL01, (hlin_pb 1 2).1.trans cL12, (hlin_pb 1 3).1.trans cL13,
     (hlin_pb 0 2).1.trans cL02, (hlin_pb 0 3).1.trans cL03,
     (hlin_pb 2 2).1.trans cL22, (hlin_pb 2 3).1.trans cL23, (hlin_pb 3 3).1.trans cL33⟩,
    ⟨(hlin_pb 2 2).2.trans cD22, (hlin_pb 2 3).2.trans cD23, (hlin_pb 3 3).2.trans cD33⟩⟩

private lemma linStage_deriv1_stereoPullback_on (b : ℝ) (hb : |b| < 1)
    {δJ_N δJ_S : DoubleNullJetData4}
    (hS : JetSmoothOn4 δJ_S)
    (heq : JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      δJ_N (stereoPullbackJetData4 δJ_S))
    {p : Vec4} (hp : p ∈ annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)) :
    pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / (unitKerrVacJet b hb true).Ω₀ w) p =
      pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / (unitKerrVacJet b hb false).Ω₀ w) (stereoTransition4 p) ∧
    pderiv4 1 δJ_N.g22 p =
      stereoPullSym22 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
    pderiv4 1 δJ_N.g23 p =
      stereoPullSym23 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
    pderiv4 1 δJ_N.g33 p =
      stereoPullSym33 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have hWa_open : IsOpen Wa := isOpen_annulusCylH4 _ _ _
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  have hS_maps : MapsTo stereoTransition4 Wa (cylH4 0 2) := fun z hz => by
    have h1 := (stereoTransition4_mem_cylH4_of_annulus hz).1
    exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
  have hρ_ne : ∀ y ∈ Wa, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
  have hbg_st := (unitKerrVacJet_compat b hb).2
  obtain ⟨hS_Ω, hS_22, hS_23, hS_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hS
  obtain ⟨hbgS_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb false
  have hsp_cyl : stereoTransition4 p ∈ cylH4 0 2 := hS_maps hp
  have hΩS_ne : ∀ u ∈ cylH4 0 2, (unitKerrVacJet b hb false).Ω₀ u ≠ 0 := fun u _ =>
    ne_of_gt (by dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]; exact collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 u))
  have hdivS_diff : DifferentiableAt ℝ (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb false).Ω₀ u) (stereoTransition4 p) :=
    (((contDiffOn_const.mul hS_Ω).div hbgS_Ω hΩS_ne).contDiffAt
      (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hev_Ω : (fun w => 2 * δJ_N.Ω₀ w / (unitKerrVacJet b hb true).Ω₀ w) =ᶠ[𝓝 p]
      (fun w => 2 * δJ_S.Ω₀ (stereoTransition4 w) / (unitKerrVacJet b hb false).Ω₀ (stereoTransition4 w)) := by
    filter_upwards [hWa_open.mem_nhds hp] with w hw
    rw [(heq w hw).1, (hbg_st w hw).1]; rfl
  have hev_22 : δJ_N.g22 =ᶠ[𝓝 p] stereoPullSym22 δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWa_open.mem_nhds hp] with w hw using (heq w hw).2.1
  have hev_23 : δJ_N.g23 =ᶠ[𝓝 p] stereoPullSym23 δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWa_open.mem_nhds hp] with w hw using (heq w hw).2.2.1
  have hev_33 : δJ_N.g33 =ᶠ[𝓝 p] stereoPullSym33 δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWa_open.mem_nhds hp] with w hw using (heq w hw).2.2.2.1
  have hd22 : DifferentiableAt ℝ δJ_S.g22 (stereoTransition4 p) :=
    (hS_22.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hd23 : DifferentiableAt ℝ δJ_S.g23 (stereoTransition4 p) :=
    (hS_23.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hd33 : DifferentiableAt ℝ δJ_S.g33 (stereoTransition4 p) :=
    (hS_33.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hps := pderiv4_one_stereoPullSym hp hd22 hd23 hd33
  have hshift1 : ∀ w : Vec4, ∀ s : ℝ,
      stereoTransition4 (w + s • basisVec4 1) = stereoTransition4 w + s • basisVec4 1 := by
    intro w s; ext m; fin_cases m <;> simp [stereoTransition4, basisVec4_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / (unitKerrVacJet b hb true).Ω₀ w) p =
        pderiv4 1 (fun w => (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb false).Ω₀ u) (stereoTransition4 w)) p := by
      unfold pderiv4; rw [hev_Ω.fderiv_eq]
    rw [h1]
    exact pderiv4_one_comp_vShift hWa_open
      (contDiffOn_stereoTransition4.mono fun z hz => hρ_ne z hz) hshift1 hp hdivS_diff
  · have h1 : pderiv4 1 δJ_N.g22 p = pderiv4 1 (stereoPullSym22 δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_22.fderiv_eq]
    exact h1.trans hps.1
  · have h1 : pderiv4 1 δJ_N.g23 p = pderiv4 1 (stereoPullSym23 δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_23.fderiv_eq]
    exact h1.trans hps.2.1
  · have h1 : pderiv4 1 δJ_N.g33 p = pderiv4 1 (stereoPullSym33 δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_33.fderiv_eq]
    exact h1.trans hps.2.2

/-- **North-South `stereoTransition4` Covariance of All 5 Linearized Collar Stages**
on `annulusCylH4 (1 / 2) (3 / 2) (1 / 4)`. -/
theorem linStages_stereoPullback_on (μ_div b : ℝ) (hb : |b| < 1)
    {δJ_N δJ_S : DoubleNullJetData4}
    (hN : JetSmoothOn4 δJ_N) (hS : JetSmoothOn4 δJ_S)
    (heq : JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      δJ_N (stereoPullbackJetData4 δJ_S)) :
    let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
    JetDataEqOn4 Wa
      (linStage1Step μ_div b hb true δJ_N)
      (stereoPullbackJetData4 (linStage1Step μ_div b hb false δJ_S)) ∧
    (∀ z ∈ Wa,
      linStage2RHS b hb true δJ_N z 0 =
        stereoPullSym22 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z ∧
      linStage2RHS b hb true δJ_N z 1 =
        stereoPullSym23 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z ∧
      linStage2RHS b hb true δJ_N z 2 =
        stereoPullSym33 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z) ∧
    JetDataEqOn4 Wa
      (linStage2Step b hb true δJ_N)
      (stereoPullbackJetData4 (linStage2Step b hb false δJ_S)) ∧
    JetDataEqOn4 Wa
      (linStage3Step b hb true δJ_N)
      (stereoPullbackJetData4 (linStage3Step b hb false δJ_S)) ∧
    JetDataEqOn4 Wa
      (linStage4Step b hb true δJ_N)
      (stereoPullbackJetData4 (linStage4Step b hb false δJ_S)) ∧
    (∀ z ∈ Wa,
      linStage5SymRHS b hb true δJ_N z 0 =
        stereoPullSym22 (fun w => linStage5SymRHS b hb false δJ_S w 0)
          (fun w => linStage5SymRHS b hb false δJ_S w 1)
          (fun w => linStage5SymRHS b hb false δJ_S w 2) z ∧
      linStage5SymRHS b hb true δJ_N z 1 =
        stereoPullSym23 (fun w => linStage5SymRHS b hb false δJ_S w 0)
          (fun w => linStage5SymRHS b hb false δJ_S w 1)
          (fun w => linStage5SymRHS b hb false δJ_S w 2) z ∧
      linStage5SymRHS b hb true δJ_N z 2 =
        stereoPullSym33 (fun w => linStage5SymRHS b hb false δJ_S w 0)
          (fun w => linStage5SymRHS b hb false δJ_S w 1)
          (fun w => linStage5SymRHS b hb false δJ_S w 2) z) := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have hWa_proj : ∀ w ∈ Wa, projH4 w ∈ Wa := fun w hw =>
    ⟨projH4_mem_cylH4.mpr hw.1, by simpa [projH4_eq_mkVec4] using hw.2⟩
  have hS_maps : MapsTo stereoTransition4 Wa (cylH4 0 2) := fun z hz => by
    have h1 := (stereoTransition4_mem_cylH4_of_annulus hz).1
    exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
  have hρ_ne : ∀ y ∈ Wa, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
  have hbg_st := (unitKerrVacJet_compat b hb).2
  set JN_bg := unitKerrVacJet b hb true with hJN_def
  set JS_bg := unitKerrVacJet b hb false with hJS_def
  have hcurv_pull := fun (J_N J_S : DoubleNullJetData4)
      (hJN_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_N)
      (hJS_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_S)
      (hJN_0 : J_N.toStage0 = JN_bg.toStage0)
      (hJS_0 : J_S.toStage0 = JS_bg.toStage0)
      (hJN_sm : JetSmoothOn4 J_N) (hJS_sm : JetSmoothOn4 J_S)
      (hJ_eq : JetDataEqOn4 Wa J_N (stereoPullbackJetData4 J_S))
      (p : Vec4) (hp : p ∈ Wa) (hp0 : p 0 = 0) =>
    linStage_curv_stereoPullback_on b hb hN hS heq J_N J_S hJN_m hJS_m hJN_0 hJS_0 hJN_sm hJS_sm hJ_eq hp hp0
  have hderiv1_pull : ∀ p ∈ Wa,
      pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p =
        pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) ∧
      pderiv4 1 δJ_N.g22 p =
        stereoPullSym22 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
      pderiv4 1 δJ_N.g23 p =
        stereoPullSym23 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
      pderiv4 1 δJ_N.g33 p =
        stereoPullSym33 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p :=
    fun _ hp => linStage_deriv1_stereoPullback_on b hb hS heq hp
  -- Helper lifting stage truncations of `hbg_st`:
  have hbg_st0 : JetDataEqOn4 Wa JN_bg.toStage0 (stereoPullbackJetData4 JS_bg.toStage0) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, _⟩ := hbg_st z hz
    exact ⟨e1, e2, e3, e4,
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec3],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec3],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec3], rfl⟩
  have hbg_st1 : JetDataEqOn4 Wa JN_bg.toStage1 (stereoPullbackJetData4 JS_bg.toStage1) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := hbg_st z hz
    exact ⟨e1, e2, e3, e4, e5, e6,
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullVec3],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullVec3], rfl⟩
  have hbg_st2 : JetDataEqOn4 Wa JN_bg.toStage2 (stereoPullbackJetData4 JS_bg.toStage2) :=
    jetDataEqOn4_toStage2_stereoPullback hbg_st
  have hbg_st3 : JetDataEqOn4 Wa JN_bg.toStage3 (stereoPullbackJetData4 JS_bg.toStage3) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := hbg_st z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullVec3],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullVec3], rfl⟩
  have hbg_st4 : JetDataEqOn4 Wa JN_bg.toStage4 (stereoPullbackJetData4 JS_bg.toStage4) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _⟩ := hbg_st z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullVec3], rfl⟩
  obtain ⟨_, hN0_f, hN1_f, hN2_f, hN3_f, hN4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb true
  obtain ⟨_, hS0_f, hS1_f, hS2_f, hS3_f, hS4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb false
  have hΔS_ne : ∀ w ∈ cylH4 0 2, JS_bg.g22 w * JS_bg.g33 w - (JS_bg.g23 w) ^ 2 ≠ 0 := fun w _ => by
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) false w
    rw [hJS_def]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hmn : ∀ p ∈ Wa,
      (stereoJac22 p * stereoInvJac22 p + stereoJac23 p * stereoInvJac23 p = 1) ∧
      (stereoJac22 p * stereoInvJac23 p + stereoJac23 p * stereoInvJac33 p = 0) ∧
      (stereoJac23 p * stereoInvJac22 p + stereoJac33 p * stereoInvJac23 p = 0) ∧
      (stereoJac23 p * stereoInvJac23 p + stereoJac33 p * stereoInvJac33 p = 1) := fun p hp => by
    have hz := hρ_ne p hp
    unfold stereoJac22 stereoJac23 stereoJac33 stereoInvJac22 stereoInvJac23 stereoInvJac33
    exact ⟨by field_simp [hz]; ring, by field_simp [hz]; ring,
           by field_simp [hz]; ring, by field_simp [hz]; ring⟩
  have hjac_proj : ∀ z : Vec4,
      stereoJac22 (projH4 z) = stereoJac22 z ∧
      stereoJac23 (projH4 z) = stereoJac23 z ∧
      stereoJac33 (projH4 z) = stereoJac33 z ∧
      stereoInvJac22 (projH4 z) = stereoInvJac22 z ∧
      stereoInvJac23 (projH4 z) = stereoInvJac23 z ∧
      stereoInvJac33 (projH4 z) = stereoInvJac33 z := fun z => by
    simp [stereoJac22, stereoJac23, stereoJac33, stereoInvJac22, stereoInvJac23, stereoInvJac33]
  have hzero_vec : ∀ z : Vec4,
      stereoPullVec2 (fun _ => 0) (fun _ => 0) z = 0 ∧
      stereoPullVec3 (fun _ => 0) (fun _ => 0) z = 0 := fun _ => by
    simp [stereoPullVec2, stereoPullVec3]
  have hzero_sym : ∀ z : Vec4,
      stereoPullSym22 (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 ∧
      stereoPullSym23 (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 ∧
      stereoPullSym33 (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 := fun _ => by
    simp [stereoPullSym22, stereoPullSym23, stereoPullSym33]
  -- Now prove each of the 6 conjuncts cleanly:
  have hst2_rhs : ∀ z ∈ Wa,
      linStage2RHS b hb true δJ_N z 0 =
        stereoPullSym22 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z ∧
      linStage2RHS b hb true δJ_N z 1 =
        stereoPullSym23 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z ∧
      linStage2RHS b hb true δJ_N z 2 =
        stereoPullSym33 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z := by
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (stereoTransition4 z) = stereoTransition4 p := projH4_stereoTransition4 z
    obtain ⟨m1, m2, m3, m4⟩ := hmn p hp
    have halg := linStages_alg_pull2D m1 m2 m3 m4 (hΔS_ne (stereoTransition4 p) (hS_maps hp))
    obtain ⟨hR1, hL1, _⟩ := hcurv_pull JN_bg.toStage1 JS_bg.toStage1
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage1)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage1)
      rfl rfl hN1_f hS1_f hbg_st1 p hp hp0
    obtain ⟨_, hdg22, hdg23, hdg33⟩ := hderiv1_pull p hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, ek0, ek1, ek2, _⟩ := hbg_st p hp
    obtain ⟨dΩ, _⟩ := heq p hp
    obtain ⟨jm22, jm23, jm33, _⟩ := hjac_proj z
    have hmat := halg.2.2.2 (pderiv4 1 δJ_S.g22 (stereoTransition4 p))
      (pderiv4 1 δJ_S.g23 (stereoTransition4 p)) (pderiv4 1 δJ_S.g33 (stereoTransition4 p))
      (JS_bg.k22 (stereoTransition4 p)) (JS_bg.k23 (stereoTransition4 p)) (JS_bg.k33 (stereoTransition4 p))
    have hpp : projH4 p = p := projH4_idem z
    unfold linStage2RHS linStage2Mat4
    dsimp only [tanPairA, tanPairB]
    simp only [← hJN_def, ← hJS_def, hpp, projH4_idem, show projH4 z = p from rfl]
    rw [eg22, eg23, eg33, hdg22, hdg23, hdg33, ek0, ek1, ek2, eΩ, dΩ,
        hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2, hL1.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2]
    dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33]
    rw [hmat.1, hmat.2.1, hmat.2.2]
    simp_rw [hsp_eq, ← jm22, ← jm23, ← jm33]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨?_, hst2_rhs, ?_, ?_, ?_, ?_⟩
  · -- Stage 1:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (stereoTransition4 z) = stereoTransition4 p := projH4_stereoTransition4 z
    obtain ⟨m1, m2, m3, m4⟩ := hmn p hp
    have halg := linStages_alg_pull2D m1 m2 m3 m4 (hΔS_ne (stereoTransition4 p) (hS_maps hp))
    obtain ⟨hR0, hL0, _⟩ := hcurv_pull JN_bg.toStage0 JS_bg.toStage0
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage0)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage0)
      rfl rfl hN0_f hS0_f hbg_st0 p hp hp0
    obtain ⟨hdΩ, hdg22, hdg23, hdg33⟩ := hderiv1_pull p hp
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, _⟩ := hbg_st p hp
    obtain ⟨dΩ, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, _⟩ := heq z hz
    obtain ⟨_, _, _, jn22, jn23, jn33⟩ := hjac_proj z
    have hP_bg := halg.2.1 (JS_bg.g22 (stereoTransition4 p)) (JS_bg.g23 (stereoTransition4 p))
      (JS_bg.g33 (stereoTransition4 p)) (JS_bg.b12 (stereoTransition4 p)) (JS_bg.b13 (stereoTransition4 p))
    have hδg_b := halg.2.1 (δJ_S.g22 (stereoTransition4 p)) (δJ_S.g23 (stereoTransition4 p))
      (δJ_S.g33 (stereoTransition4 p)) (JS_bg.b12 (stereoTransition4 p)) (JS_bg.b13 (stereoTransition4 p))
    have htr := halg.1 (pderiv4 1 δJ_S.g22 (stereoTransition4 p))
      (pderiv4 1 δJ_S.g23 (stereoTransition4 p)) (pderiv4 1 δJ_S.g33 (stereoTransition4 p))
    refine ⟨dzΩ, dz22, dz23, dz33, ?_, ?_,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · unfold linStage1Step stereoPullbackJetData4 stereoPullVec2
      dsimp only
      simp only [← hJN_def, ← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn22, ← jn23]
      have hq2_eq :
          ((pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p -
            (JN_bg.g33 p * pderiv4 1 δJ_N.g22 p + JN_bg.g22 p * pderiv4 1 δJ_N.g33 p -
              2 * JN_bg.g23 p * pderiv4 1 δJ_N.g23 p) /
            (2 * (JN_bg.g22 p * JN_bg.g33 p - (JN_bg.g23 p) ^ 2))) *
            (-(JN_bg.g22 p * JN_bg.b12 p + JN_bg.g23 p * JN_bg.b13 p)) -
            4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage0) (linJetMetric4 JN_bg.toStage0 δJ_N) p 1 2 -
            8 * JN_bg.Ω₀ p * δJ_N.Ω₀ p * ricci4 (jetDoubleNullMetric4 JN_bg.toStage0) p 1 2) / μ_div +
          δJ_N.g22 p * JN_bg.b12 p + δJ_N.g23 p * JN_bg.b13 p =
          stereoJac22 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 2 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 2) / μ_div +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) +
          stereoJac23 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 3 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 3) / μ_div +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) := by
        rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg22, dg23, eΩ, dΩ,
            hR0.1, hL0.2.1]
        dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3]
        rw [htr, hP_bg.1]
        have hb1 := hδg_b.1; dsimp only at hb1
        linear_combination hb1
      have hq3_eq :
          ((pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p -
            (JN_bg.g33 p * pderiv4 1 δJ_N.g22 p + JN_bg.g22 p * pderiv4 1 δJ_N.g33 p -
              2 * JN_bg.g23 p * pderiv4 1 δJ_N.g23 p) /
            (2 * (JN_bg.g22 p * JN_bg.g33 p - (JN_bg.g23 p) ^ 2))) *
            (-(JN_bg.g23 p * JN_bg.b12 p + JN_bg.g33 p * JN_bg.b13 p)) -
            4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage0) (linJetMetric4 JN_bg.toStage0 δJ_N) p 1 3 -
            8 * JN_bg.Ω₀ p * δJ_N.Ω₀ p * ricci4 (jetDoubleNullMetric4 JN_bg.toStage0) p 1 3) / μ_div +
          δJ_N.g23 p * JN_bg.b12 p + δJ_N.g33 p * JN_bg.b13 p =
          stereoJac23 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 2 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 2) / μ_div +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) +
          stereoJac33 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 3 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 3) / μ_div +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) := by
        rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg23, dg33, eΩ, dΩ,
            hR0.2.1, hL0.2.2.1]
        dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3]
        rw [htr, hP_bg.2]
        have hb2 := hδg_b.2; dsimp only at hb2
        linear_combination hb2
      rw [hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).1
    · unfold linStage1Step stereoPullbackJetData4 stereoPullVec3
      dsimp only
      simp only [← hJN_def, ← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn23, ← jn33]
      have hq2_eq :
          ((pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p -
            (JN_bg.g33 p * pderiv4 1 δJ_N.g22 p + JN_bg.g22 p * pderiv4 1 δJ_N.g33 p -
              2 * JN_bg.g23 p * pderiv4 1 δJ_N.g23 p) /
            (2 * (JN_bg.g22 p * JN_bg.g33 p - (JN_bg.g23 p) ^ 2))) *
            (-(JN_bg.g22 p * JN_bg.b12 p + JN_bg.g23 p * JN_bg.b13 p)) -
            4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage0) (linJetMetric4 JN_bg.toStage0 δJ_N) p 1 2 -
            8 * JN_bg.Ω₀ p * δJ_N.Ω₀ p * ricci4 (jetDoubleNullMetric4 JN_bg.toStage0) p 1 2) / μ_div +
          δJ_N.g22 p * JN_bg.b12 p + δJ_N.g23 p * JN_bg.b13 p =
          stereoJac22 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 2 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 2) / μ_div +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) +
          stereoJac23 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 3 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 3) / μ_div +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) := by
        rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg22, dg23, eΩ, dΩ,
            hR0.1, hL0.2.1]
        dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3]
        rw [htr, hP_bg.1]
        have hb1 := hδg_b.1; dsimp only at hb1
        linear_combination hb1
      have hq3_eq :
          ((pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p -
            (JN_bg.g33 p * pderiv4 1 δJ_N.g22 p + JN_bg.g22 p * pderiv4 1 δJ_N.g33 p -
              2 * JN_bg.g23 p * pderiv4 1 δJ_N.g23 p) /
            (2 * (JN_bg.g22 p * JN_bg.g33 p - (JN_bg.g23 p) ^ 2))) *
            (-(JN_bg.g23 p * JN_bg.b12 p + JN_bg.g33 p * JN_bg.b13 p)) -
            4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage0) (linJetMetric4 JN_bg.toStage0 δJ_N) p 1 3 -
            8 * JN_bg.Ω₀ p * δJ_N.Ω₀ p * ricci4 (jetDoubleNullMetric4 JN_bg.toStage0) p 1 3) / μ_div +
          δJ_N.g23 p * JN_bg.b12 p + δJ_N.g33 p * JN_bg.b13 p =
          stereoJac23 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 2 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 2) / μ_div +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) +
          stereoJac33 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 3 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 3) / μ_div +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) := by
        rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg23, dg33, eΩ, dΩ,
            hR0.2.1, hL0.2.2.1]
        dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3]
        rw [htr, hP_bg.2]
        have hb2 := hδg_b.2; dsimp only at hb2
        linear_combination hb2
      rw [hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).2
  · -- Stage 2 step:
    intro z hz
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, _⟩ := heq z hz
    obtain ⟨hr0, hr1, hr2⟩ := hst2_rhs z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, ?_, ?_, ?_, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · dsimp only [linStage2Step, stereoPullbackJetData4, stereoPullSym22]; rw [hr0]; unfold stereoPullSym22; ring
    · dsimp only [linStage2Step, stereoPullbackJetData4, stereoPullSym23]; rw [hr1]; unfold stereoPullSym23; ring
    · dsimp only [linStage2Step, stereoPullbackJetData4, stereoPullSym33]; rw [hr2]; unfold stereoPullSym33; ring
  · -- Stage 3 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨_, hL2, _⟩ := hcurv_pull JN_bg.toStage2 JS_bg.toStage2
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage2)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage2)
      rfl rfl hN2_f hS2_f hbg_st2 p hp hp0
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, ?_,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    unfold linStage3Step stereoPullbackJetData4
    dsimp only
    simp only [← hJN_def, ← hJS_def]
    rw [projH4_stereoTransition4, show projH4 z = p from rfl, hL2.1]; simp
  · -- Stage 4 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (stereoTransition4 z) = stereoTransition4 p := projH4_stereoTransition4 z
    obtain ⟨m1, m2, m3, m4⟩ := hmn p hp
    have halg := linStages_alg_pull2D m1 m2 m3 m4 (hΔS_ne (stereoTransition4 p) (hS_maps hp))
    obtain ⟨_, hL3, _⟩ := hcurv_pull JN_bg.toStage3 JS_bg.toStage3
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage3)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage3)
      rfl rfl hN3_f hS3_f hbg_st3 p hp hp0
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, eb22, eb23, _⟩ := hbg_st p hp
    obtain ⟨_, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, _⟩ := heq z hz
    obtain ⟨_, _, _, jn22, jn23, jn33⟩ := hjac_proj z
    have hδg_b2 := halg.2.1 (δJ_S.g22 (stereoTransition4 p)) (δJ_S.g23 (stereoTransition4 p))
      (δJ_S.g33 (stereoTransition4 p)) (JS_bg.b22 (stereoTransition4 p)) (JS_bg.b23 (stereoTransition4 p))
    have hq2_eq :
        4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage3) (linJetMetric4 JN_bg.toStage3 δJ_N) p 0 2 +
          δJ_N.g22 p * JN_bg.b22 p + δJ_N.g23 p * JN_bg.b23 p =
        stereoJac22 p *
          (4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (stereoTransition4 p) 0 2 +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b22 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b23 (stereoTransition4 p)) +
        stereoJac23 p *
          (4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (stereoTransition4 p) 0 3 +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b22 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b23 (stereoTransition4 p)) := by
      rw [eΩ, hL3.2.2.2.1, dg22, dg23, eb22, eb23]
      dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
        stereoPullVec2, stereoPullVec3]
      have hb1 := hδg_b2.1; dsimp only at hb1
      linear_combination hb1
    have hq3_eq :
        4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage3) (linJetMetric4 JN_bg.toStage3 δJ_N) p 0 3 +
          δJ_N.g23 p * JN_bg.b22 p + δJ_N.g33 p * JN_bg.b23 p =
        stereoJac23 p *
          (4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (stereoTransition4 p) 0 2 +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b22 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b23 (stereoTransition4 p)) +
        stereoJac33 p *
          (4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (stereoTransition4 p) 0 3 +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b22 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b23 (stereoTransition4 p)) := by
      rw [eΩ, hL3.2.2.2.2.1, dg23, dg33, eb22, eb23]
      dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
        stereoPullVec2, stereoPullVec3]
      have hb2 := hδg_b2.2; dsimp only at hb2
      linear_combination hb2
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, ?_, ?_,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · unfold linStage4Step stereoPullbackJetData4 stereoPullVec2
      dsimp only
      simp only [← hJN_def, ← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn22, ← jn23, hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).1
    · unfold linStage4Step stereoPullbackJetData4 stereoPullVec3
      dsimp only
      simp only [← hJN_def, ← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn23, ← jn33, hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).2
  · -- Stage 5 RHS:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (stereoTransition4 z) = stereoTransition4 p := projH4_stereoTransition4 z
    obtain ⟨m1, m2, m3, m4⟩ := hmn p hp
    have halg := linStages_alg_pull2D m1 m2 m3 m4 (hΔS_ne (stereoTransition4 p) (hS_maps hp))
    obtain ⟨_, _, hD4⟩ := hcurv_pull JN_bg.toStage4 JS_bg.toStage4
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage4)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage4)
      rfl rfl hN4_f hS4_f hbg_st4 p hp hp0
    obtain ⟨_, hdg22, hdg23, hdg33⟩ := hderiv1_pull p hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, _, _, eh0, eh1, eh2, _⟩ := hbg_st p hp
    obtain ⟨jm22, jm23, jm33, _⟩ := hjac_proj z
    have hmat := halg.2.2.2 (pderiv4 1 δJ_S.g22 (stereoTransition4 p))
      (pderiv4 1 δJ_S.g23 (stereoTransition4 p)) (pderiv4 1 δJ_S.g33 (stereoTransition4 p))
      (JS_bg.h22 (stereoTransition4 p)) (JS_bg.h23 (stereoTransition4 p)) (JS_bg.h33 (stereoTransition4 p))
    have hpp : projH4 p = p := projH4_idem z
    unfold linStage5SymRHS linStage2Mat4
    dsimp only [tanPairA, tanPairB]
    simp only [← hJN_def, ← hJS_def, hpp, projH4_idem, show projH4 z = p from rfl]
    rw [eg22, eg23, eg33, hdg22, hdg23, hdg33, eh0, eh1, eh2, eΩ,
        hD4.1, hD4.2.1, hD4.2.2]
    dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33]
    rw [hmat.1, hmat.2.1, hmat.2.2]
    simp_rw [hsp_eq, ← jm22, ← jm23, ← jm33]
    exact ⟨by ring, by ring, by ring⟩

/-! #### 3. Single-Slot Taylor Coefficient Families, Global Lifted Operators, and Smooth Evaluation -/

/-- Planar `dirs2` coefficients of `kerrF2Sym2CLM` from input slot `(a₁, d₁)` to output slot `(a₂, d₂)`. -/
def kerrF2Sym2SlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  let H22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon2 l p q
  let H23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon2 l p q
  let H33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon2 l p q
  killingChartOfPlanar c
    (fun q => kerrF2Sym2Pointwise b hb c H22 H23 H33 0 q)
    (fun q => kerrF2Sym2Pointwise b hb c H22 H23 H33 1 q)
    (fun q => kerrF2Sym2Pointwise b hb c H22 H23 H33 2 q) a₂ d₂ p

/-- Planar `dirs2` coefficients of `kerrF2OmegaCLM` to output slot `(a₂, d₂)`. -/
def kerrF2OmegaCoeff (b : ℝ) (hb : |b| < 1) (a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  killingChartOfPlanar c
    (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 0)
    (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 1)
    (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 2) a₂ d₂ p

/-- Planar `dirs2` coefficients of `kerrKFullCLM` from input slot `(a₁, d₁)` to output slot `(a₂, d₂)`. -/
def kerrKFullSlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  let H22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon2 l p q
  let H23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon2 l p q
  let H33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon2 l p q
  killingChartOfPlanar c
    (fun q => kerrKFullPointwise b hb c H22 H23 H33 0 q)
    (fun q => kerrKFullPointwise b hb c H22 H23 H33 1 q)
    (fun q => kerrKFullPointwise b hb c H22 H23 H33 2 q) a₂ d₂ p

/-- Planar `dirs2` coefficients of `kerrW1RawCLM` from input slot `(a₁, d₁)`. -/
def kerrW1RawSlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  let H22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon2 l p q
  let H23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon2 l p q
  let H33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon2 l p q
  kerrW1RawPointwise b hb c H22 H23 H33 p

/-- Planar `dirs2` coefficients of `kerrBSubKOnlyCLM` from input slot `(a₁, d₁)` to output slot `(a₂, d₂)`. -/
def kerrBSubKOnlySlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  let K22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon2 l p q
  let K23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon2 l p q
  let K33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon2 l p q
  killingChartOfPlanar c
    (fun q => kerrBSubKOnlyPointwise b hb c K22 K23 K33 0 q)
    (fun q => kerrBSubKOnlyPointwise b hb c K22 K23 K33 1 q)
    (fun q => kerrBSubKOnlyPointwise b hb c K22 K23 K33 2 q) a₂ d₂ p

/-- Planar `dirs2` coefficients of `kerrBSubW1CLM` to output slot `(a₂, d₂)`. -/
def kerrBSubW1Coeff (b : ℝ) (hb : |b| < 1) (a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  killingChartOfPlanar c
    (kerrBSubW1Pointwise b hb c (taylorMon2 l p) 0)
    (kerrBSubW1Pointwise b hb c (taylorMon2 l p) 1)
    (kerrBSubW1Pointwise b hb c (taylorMon2 l p) 2) a₂ d₂ p

/-- Planar `dirs3` coefficients of `kerrRSub3CLM` from input slot `(a₁, d₁)` to output slot `(a₂, d₂)`. -/
def kerrRSub3SlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 10) (p : Pt2) : ℝ :=
  let H22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon3 l p q
  let H23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon3 l p q
  let H33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon3 l p q
  killingChartOfPlanar c
    (fun q => kerrRSub3Pointwise b hb c H22 H23 H33 0 q)
    (fun q => kerrRSub3Pointwise b hb c H22 H23 H33 1 q)
    (fun q => kerrRSub3Pointwise b hb c H22 H23 H33 2 q) a₂ d₂ p

private lemma contDiffOn_killingChartOfPlanar_diag_on_disk4 (c : Bool) (a₂ d₂ : Fin 3)
    {G0 G1 G2 : Pt2 → Pt2 → ℝ}
    (h0 : ContDiffOn ℝ smoothOrder (fun p => G0 p p) (stereoDisk2 4))
    (h1 : ContDiffOn ℝ smoothOrder (fun p => G1 p p) (stereoDisk2 4))
    (h2 : ContDiffOn ℝ smoothOrder (fun p => G2 p p) (stereoDisk2 4)) :
    ContDiffOn ℝ smoothOrder
      (fun p => killingChartOfPlanar c (G0 p) (G1 p) (G2 p) a₂ d₂ p) (stereoDisk2 4) := by
  unfold killingChartOfPlanar
  have ax : ContDiffOn ℝ smoothOrder (killVecX c a₂) (stereoDisk2 4) := (contDiff_killVecX c a₂).contDiffOn
  have ay : ContDiffOn ℝ smoothOrder (killVecY c a₂) (stereoDisk2 4) := (contDiff_killVecY c a₂).contDiffOn
  have dx : ContDiffOn ℝ smoothOrder (killVecX c d₂) (stereoDisk2 4) := (contDiff_killVecX c d₂).contDiffOn
  have dy : ContDiffOn ℝ smoothOrder (killVecY c d₂) (stereoDisk2 4) := (contDiff_killVecY c d₂).contDiffOn
  exact (((ax.mul dx).mul h0).add (((ax.mul dy).add (ay.mul dx)).mul h1)).add ((ay.mul dy).mul h2)

lemma contDiffOn_kerrSlotCoeffs (b : ℝ) (hb : |b| < 1) :
    (∀ (a₁ d₁ a₂ d₂ : Fin 3) (c : Bool) (l : Fin 6),
      ContDiffOn ℝ smoothOrder (kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l) (stereoDisk2 4) ∧
      ContDiffOn ℝ smoothOrder (kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l) (stereoDisk2 4) ∧
      ContDiffOn ℝ smoothOrder (kerrW1RawSlotCoeff b hb a₁ d₁ c l) (stereoDisk2 4) ∧
      ContDiffOn ℝ smoothOrder (kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ c l) (stereoDisk2 4)) ∧
    (∀ (a₂ d₂ : Fin 3) (c : Bool) (l : Fin 6),
      ContDiffOn ℝ smoothOrder (kerrF2OmegaCoeff b hb a₂ d₂ c l) (stereoDisk2 4) ∧
      ContDiffOn ℝ smoothOrder (kerrBSubW1Coeff b hb a₂ d₂ c l) (stereoDisk2 4)) ∧
    (∀ (a₁ d₁ a₂ d₂ : Fin 3) (c : Bool) (l : Fin 10),
      ContDiffOn ℝ smoothOrder (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ c l) (stereoDisk2 4)) := by
  refine ⟨fun a₁ d₁ a₂ d₂ c l => ?_, fun a₂ d₂ c l => ?_, fun a₁ d₁ a₂ d₂ c l => ?_⟩
  · obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c a₁ d₁
    have hF22 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar22 c a₁ d₁ q * taylorMon2 l p q) :=
      (hs22.comp contDiff_snd).mul (contDiff_uncurry_taylorMon2 l)
    have hF23 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar23 c a₁ d₁ q * taylorMon2 l p q) :=
      (hs23.comp contDiff_snd).mul (contDiff_uncurry_taylorMon2 l)
    have hF33 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar33 c a₁ d₁ q * taylorMon2 l p q) :=
      (hs33.comp contDiff_snd).mul (contDiff_uncurry_taylorMon2 l)
    obtain ⟨hF2, hK, hW, hBK, _⟩ := (contDiffOn_uncurry_kerrPlanarOps b hb c).1 hF22 hF23 hF33
    refine ⟨by unfold kerrF2Sym2SlotCoeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hF2 0).2 (hF2 1).2 (hF2 2).2,
            by unfold kerrKFullSlotCoeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hK 0).2 (hK 1).2 (hK 2).2,
            by unfold kerrW1RawSlotCoeff; exact hW.2,
            by unfold kerrBSubKOnlySlotCoeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hBK 0).2 (hBK 1).2 (hBK 2).2⟩
  · obtain ⟨hFom, hBW⟩ := (contDiffOn_uncurry_kerrPlanarOps b hb c).2 (Fω := taylorMon2 l) (contDiff_uncurry_taylorMon2 l)
    refine ⟨by unfold kerrF2OmegaCoeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hFom 0).2 (hFom 1).2 (hFom 2).2,
            by unfold kerrBSubW1Coeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hBW 0).2 (hBW 1).2 (hBW 2).2⟩
  · obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c a₁ d₁
    have hF22 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar22 c a₁ d₁ q * taylorMon3 l p q) :=
      (hs22.comp contDiff_snd).mul (contDiff_uncurry_taylorMon3 l)
    have hF23 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar23 c a₁ d₁ q * taylorMon3 l p q) :=
      (hs23.comp contDiff_snd).mul (contDiff_uncurry_taylorMon3 l)
    have hF33 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar33 c a₁ d₁ q * taylorMon3 l p q) :=
      (hs33.comp contDiff_snd).mul (contDiff_uncurry_taylorMon3 l)
    obtain ⟨_, _, _, _, hR3⟩ := (contDiffOn_uncurry_kerrPlanarOps b hb c).1 hF22 hF23 hF33
    unfold kerrRSub3SlotCoeff
    exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hR3 0).2 (hR3 1).2 (hR3 2).2

/-- Global lifted Stage-2 symmetric-tensor block `Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒬_shear`. -/
def kerrF2Sym2CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      (extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1)
        dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁)

/-- Global lifted Stage-2 lapse-scalar block `SphereH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒬_shear`. -/
def kerrF2OmegaCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    SphereH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    extendChartDiffOpCLM 2 6 r (kerrF2OmegaCoeff b hb a₂ d₂)
      (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).1)
      dirs2 dirs2_length_le

/-- Global lifted Stage-2 `K` extractor `Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrKFullCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      (extendChartDiffOpCLM 2 6 r (kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1)
        dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁)

/-- Global lifted Stage-3 `W₁` extractor `Sym2KillingH (r + 2) →L[ℝ] SphereH r` for `𝒫_sub`. -/
def kerrW1RawCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 2) →L[ℝ] SphereH r :=
  ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
    (extendChartDiffOpCLM 2 6 r (kerrW1RawSlotCoeff b hb a₁ d₁)
      (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ 0 0 c l).2.2.1)
      dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁)

/-- Global lifted Stage 4–5 pure-`K` operator `Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrBSubKOnlyCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      (extendChartDiffOpCLM 2 6 r (kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.2.2)
        dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁)

/-- Global lifted Stage 4–5 pure-`W₁` operator `SphereH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrBSubW1CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    SphereH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    extendChartDiffOpCLM 2 6 r (kerrBSubW1Coeff b hb a₂ d₂)
      (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).2)
      dirs2 dirs2_length_le

/-- Global lifted order-`≤ 3` remainder `Sym2KillingH (r + 4) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrRSub3CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 4) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      (extendChartDiffOpCLM 4 10 r (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂)
        (fun c l => (contDiffOn_kerrSlotCoeffs b hb).2.2 a₁ d₁ a₂ d₂ c l)
        dirs3 (fun l => le_of_lt (dirs3_length_lt_four l))).comp (projKillingMatCLM (r + 4) a₁ d₁)

/-- Global lifted full Stage 1–5 4th-order cascade `Sym2KillingH (r + 4) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrF5CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 4) →L[ℝ] Sym2KillingH r :=
  (kerrBSubKOnlyCLM b hb r).comp (kerrKFullCLM b hb (r + 2)) +
    (kerrBSubW1CLM b hb r).comp (kerrW1RawCLM b hb (r + 2)) +
    kerrRSub3CLM b hb r

lemma factorsThroughSym2KillingIncl_kerrRSub3CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r (kerrRSub3CLM b hb r) := by
  unfold kerrRSub3CLM
  refine FactorsThroughSym2KillingIncl.of_slots fun a₂ d₂ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun a₁ _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun d₁ _ =>
        (factorsThroughSphereIncl_extendChartDiffOpCLM_lt 4 10 r
          (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂)
          (fun c l => (contDiffOn_kerrSlotCoeffs b hb).2.2 a₁ d₁ a₂ d₂ c l)
          dirs3 dirs3_length_lt_four).comp_right (projKillingMatCLM (r + 4) a₁ d₁)

lemma isCompactOperator_kerrRSub3CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    IsCompactOperator (kerrRSub3CLM b hb r) :=
  (factorsThroughSym2KillingIncl_kerrRSub3CLM b hb r).isCompactOperator

/-- **Operator 2 (`subextremalQShearCLM`)**:
Global continuous linear incoming shear/trace collar operator
`((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]`
`((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2))` across all `b ∈ (-1, 1)`. -/
def subextremalQShearCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) :=
  let fst_u1 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereH (s + 6) :=
    (SphereEvenSubmodule (s + 6)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  let snd_u2 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereH (s + 6) :=
    (SphereEvenSubmodule (s + 6)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  let trd_G : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereH (s + 4) :=
    (SphereEvenSubmodule (s + 4)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  let W0 := (roundSpin2SynthH (s + 4)).comp (fst_u1.prod snd_u2)
  let H1 := (unifPullSym2CLM b hb (s + 4)).comp W0
  let om_in := (2 : ℝ) • ((unifPullScalarCLM b hb (s + 4)).comp trd_G)
  let F2_tot := (kerrF2Sym2CLM b hb (s + 2)).comp H1 + (kerrF2OmegaCLM b hb (s + 2)).comp om_in
  let S2 := (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp F2_tot
  let projL2 := (retractEvenL2CLM s).comp (evenRetractCLM s)
  let out1 := (-1 / 2 : ℝ) • (projL2.comp ((divDivKillingH s).comp S2))
  let out2 := (-1 / 2 : ℝ) • (projL2.comp ((curlDivKillingH s).comp S2))
  let out3 := (-1 / 2 : ℝ) • ((evenRetractCLM (s + 2)).comp ((unifPushTraceCLM b hb (s + 2)).comp F2_tot))
  (out1.prod out2).prod out3

/-- **Operator 1 (`subextremalPSubCLM`)**:
Global continuous linear 4th-order incoming-Bianchi / Teukolsky–Starobinsky collar operator
`(SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] (SphereEvenL2H s × SphereEvenL2H s)`
across all `b ∈ (-1, 1)`. -/
def subextremalPSubCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ]
      (SphereEvenL2H s × SphereEvenL2H s) :=
  let fst_u1 : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] SphereH (s + 8) :=
    (SphereEvenSubmodule (s + 8)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))
  let snd_u2 : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] SphereH (s + 8) :=
    (SphereEvenSubmodule (s + 8)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))
  let W0 := (roundSpin2SynthH (s + 6)).comp (fst_u1.prod snd_u2)
  let H2 := (unifPullSym2CLM b hb (s + 6)).comp W0
  let F5 := (kerrF5CLM b hb (s + 2)).comp H2
  let S5 := (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp F5
  let projL2 := (retractEvenL2CLM s).comp (evenRetractCLM s)
  let out1 := (1 / 2 : ℝ) • (projL2.comp ((divDivKillingH s).comp S5))
  let out2 := (-1 / 2 : ℝ) • (projL2.comp ((curlDivKillingH s).comp S5))
  out1.prod out2

end TruthMines.SubextremalKerrHorizonGluing
