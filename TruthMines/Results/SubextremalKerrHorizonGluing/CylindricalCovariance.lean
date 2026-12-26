module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KernelPointwise

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! ### 6. Two-Chart Cylindrical Pullback, Azimuthal Fourier Completeness, and Teukolsky–Starobinsky Mode Injectivity -/

/-- General `2 × 2` invertible Jacobian `M = [[m22, m23], [m32, m33]]` with inverse
`N = [[n22, n23], [n32, n33]]`: exact algebraic covariance of `Δ₀`, Stage-1 drift trace,
Stage-1/4 shift-vector inversion, and Stage-2/5 `linStage2MatEntry` contraction. -/
lemma linStages_alg_pull2D_gen
    {m22 m23 m32 m33 n22 n23 n32 n33 : ℝ}
    (hmn1 : m22 * n22 + m23 * n32 = 1)
    (hmn2 : m22 * n23 + m23 * n33 = 0)
    (hmn3 : m32 * n22 + m33 * n32 = 0)
    (hmn4 : m32 * n23 + m33 * n33 = 1)
    {g0 g1 g2 : ℝ} (hΔ : g0 * g2 - g1 ^ 2 ≠ 0) :
    let ps0 := fun t0 t1 t2 : ℝ => m22 ^ 2 * t0 + 2 * m22 * m32 * t1 + m32 ^ 2 * t2
    let ps1 := fun t0 t1 t2 : ℝ => m22 * m23 * t0 + (m22 * m33 + m23 * m32) * t1 + m32 * m33 * t2
    let ps2 := fun t0 t1 t2 : ℝ => m23 ^ 2 * t0 + 2 * m23 * m33 * t1 + m33 ^ 2 * t2
    let pv2 := fun v2 v3 : ℝ => n22 * v2 + n23 * v3
    let pv3 := fun v2 v3 : ℝ => n32 * v2 + n33 * v3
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
        m22 * (δg0 * b2 + δg1 * b3) + m32 * (δg1 * b2 + δg2 * b3) ∧
      ps1 δg0 δg1 δg2 * pv2 b2 b3 + ps2 δg0 δg1 δg2 * pv3 b2 b3 =
        m23 * (δg0 * b2 + δg1 * b3) + m33 * (δg1 * b2 + δg2 * b3)) ∧
    (∀ q2 q3 : ℝ,
      -(gN2 * (m22 * q2 + m32 * q3) - gN1 * (m23 * q2 + m33 * q3)) / ΔN =
        pv2 (-(g2 * q2 - g1 * q3) / Δ) (-(-g1 * q2 + g0 * q3) / Δ) ∧
      -(-gN1 * (m22 * q2 + m32 * q3) + gN0 * (m23 * q2 + m33 * q3)) / ΔN =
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
  let detM := m22 * m33 - m23 * m32
  have hdet_prod : detM * (n22 * n33 - n23 * n32) = 1 := by
    dsimp [detM]
    calc (m22 * m33 - m23 * m32) * (n22 * n33 - n23 * n32)
        = (m22 * n22 + m23 * n32) * (m32 * n23 + m33 * n33) -
          (m22 * n23 + m23 * n33) * (m32 * n22 + m33 * n32) := by ring
      _ = 1 := by rw [hmn1, hmn2, hmn3, hmn4]; ring
  have hdetM_ne : detM ≠ 0 := left_ne_zero_of_mul_eq_one hdet_prod
  have hm33_eq : m33 = detM * n22 := by
    dsimp [detM]; linear_combination -m33 * hmn1 + m23 * hmn3
  have hm23_eq : m23 = -detM * n23 := by
    dsimp [detM]; linear_combination m33 * hmn2 - m23 * hmn4
  have hm32_eq : m32 = -detM * n32 := by
    dsimp [detM]; linear_combination m22 * hmn3 - m32 * hmn1
  have hm22_eq : m22 = detM * n33 := by
    dsimp [detM]; linear_combination -m22 * hmn4 + m32 * hmn2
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
        (m22 * δg0 + m32 * δg1) * b2 * hmn1 + (m22 * δg0 + m32 * δg1) * b3 * hmn2 +
        (m22 * δg1 + m32 * δg2) * b2 * hmn3 + (m22 * δg1 + m32 * δg2) * b3 * hmn4
    · linear_combination
        (m23 * δg0 + m33 * δg1) * b2 * hmn1 + (m23 * δg0 + m33 * δg1) * b3 * hmn2 +
        (m23 * δg1 + m33 * δg2) * b2 * hmn3 + (m23 * δg1 + m33 * δg2) * b3 * hmn4
  · constructor
    · have hnum : gN2 * (m22 * q2 + m32 * q3) - gN1 * (m23 * q2 + m33 * q3) =
          detM * (m33 * (g2 * q2 - g1 * q3) - m23 * (-g1 * q2 + g0 * q3)) := by
        dsimp [gN1, gN2, ps1, ps2, detM]; ring
      rw [hnum, hm33_eq, hm23_eq, hΔN_eq]
      dsimp [pv2]; field_simp [hdetM_ne, hΔ]; ring
    · have hnum : -gN1 * (m22 * q2 + m32 * q3) + gN0 * (m23 * q2 + m33 * q3) =
          detM * (-m32 * (g2 * q2 - g1 * q3) + m22 * (-g1 * q2 + g0 * q3)) := by
        dsimp [gN0, gN1, ps0, ps1, detM]; ring
      rw [hnum, hm32_eq, hm22_eq, hΔN_eq]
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

def cylRho (c : Bool) (y : ℝ) : ℝ :=
  Real.sqrt ((1 - poleSign c * y) / (1 + poleSign c * y))

def cylDrho (c : Bool) (y : ℝ) : ℝ :=
  -poleSign c / ((1 + poleSign c * y) ^ 2 * cylRho c y)

def cylJac22 (c : Bool) (x : Vec4) : ℝ := cylDrho c (x 2) * Real.cos (x 3)
def cylJac23 (c : Bool) (x : Vec4) : ℝ := -cylRho c (x 2) * Real.sin (x 3)
def cylJac32 (c : Bool) (x : Vec4) : ℝ := cylDrho c (x 2) * Real.sin (x 3)
def cylJac33 (c : Bool) (x : Vec4) : ℝ := cylRho c (x 2) * Real.cos (x 3)

def cylInvJac22 (c : Bool) (x : Vec4) : ℝ := Real.cos (x 3) / cylDrho c (x 2)
def cylInvJac23 (c : Bool) (x : Vec4) : ℝ := Real.sin (x 3) / cylDrho c (x 2)
def cylInvJac32 (c : Bool) (x : Vec4) : ℝ := -Real.sin (x 3) / cylRho c (x 2)
def cylInvJac33 (c : Bool) (x : Vec4) : ℝ := Real.cos (x 3) / cylRho c (x 2)

def cylPullSym22 (c : Bool) (t22 t23 t33 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  (cylJac22 c x) ^ 2 * t22 sx + 2 * cylJac22 c x * cylJac32 c x * t23 sx +
    (cylJac32 c x) ^ 2 * t33 sx

def cylPullSym23 (c : Bool) (t22 t23 t33 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  cylJac22 c x * cylJac23 c x * t22 sx +
    (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * t23 sx +
    cylJac32 c x * cylJac33 c x * t33 sx

def cylPullSym33 (c : Bool) (t22 t23 t33 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  (cylJac23 c x) ^ 2 * t22 sx + 2 * cylJac23 c x * cylJac33 c x * t23 sx +
    (cylJac33 c x) ^ 2 * t33 sx

def cylPullVec2 (c : Bool) (v2 v3 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  cylInvJac22 c x * v2 sx + cylInvJac23 c x * v3 sx

def cylPullVec3 (c : Bool) (v2 v3 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  cylInvJac32 c x * v2 sx + cylInvJac33 c x * v3 sx

def cylPullbackJetData4 (c : Bool) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   x := J.Ω₀ (cylToStereo4 c x)
  g22    := cylPullSym22 c J.g22 J.g23 J.g33
  g23    := cylPullSym23 c J.g22 J.g23 J.g33
  g33    := cylPullSym33 c J.g22 J.g23 J.g33
  b12    := cylPullVec2 c J.b12 J.b13
  b13    := cylPullVec3 c J.b12 J.b13
  k22    := cylPullSym22 c J.k22 J.k23 J.k33
  k23    := cylPullSym23 c J.k22 J.k23 J.k33
  k33    := cylPullSym33 c J.k22 J.k23 J.k33
  w1   x := J.w1 (cylToStereo4 c x)
  b22    := cylPullVec2 c J.b22 J.b23
  b23    := cylPullVec3 c J.b22 J.b23
  h22    := cylPullSym22 c J.h22 J.h23 J.h33
  h23    := cylPullSym23 c J.h22 J.h23 J.h33
  h33    := cylPullSym33 c J.h22 J.h23 J.h33
  w2   x := J.w2 (cylToStereo4 c x)
  b32    := cylPullVec2 c J.b32 J.b33
  b33    := cylPullVec3 c J.b32 J.b33
  tau3 x := J.tau3 (cylToStereo4 c x)

lemma cylRho_pos_and_drho_ne (c : Bool) {y : ℝ} (hy : |y| < 1) :
    0 < cylRho c y ∧ cylRho c y ≠ 0 ∧ cylDrho c y ≠ 0 ∧ 0 < 1 + poleSign c * y := by
  have hlt := abs_lt.mp hy
  have h1my : 0 < 1 - poleSign c * y := by cases c <;> simp [poleSign] <;> linarith
  have h1py : 0 < 1 + poleSign c * y := by cases c <;> simp [poleSign] <;> linarith
  have hρ : 0 < cylRho c y := Real.sqrt_pos.mpr (div_pos h1my h1py)
  have hε : poleSign c ≠ 0 := by cases c <;> simp [poleSign]
  refine ⟨hρ, ne_of_gt hρ, ?_, h1py⟩
  unfold cylDrho
  exact div_ne_zero (neg_ne_zero.mpr hε) (mul_ne_zero (pow_ne_zero 2 (ne_of_gt h1py)) (ne_of_gt hρ))

lemma cylJac_inv_identities (c : Bool) {x : Vec4} (hx : |x 2| < 1) :
    cylJac22 c x * cylInvJac22 c x + cylJac23 c x * cylInvJac32 c x = 1 ∧
    cylJac22 c x * cylInvJac23 c x + cylJac23 c x * cylInvJac33 c x = 0 ∧
    cylJac32 c x * cylInvJac22 c x + cylJac33 c x * cylInvJac32 c x = 0 ∧
    cylJac32 c x * cylInvJac23 c x + cylJac33 c x * cylInvJac33 c x = 1 := by
  obtain ⟨_, hρ_ne, hdr_ne, _⟩ := cylRho_pos_and_drho_ne c hx
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  unfold cylJac22 cylJac23 cylJac32 cylJac33 cylInvJac22 cylInvJac23 cylInvJac32 cylInvJac33
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hρ_ne, hdr_ne]; linear_combination hcs
  · field_simp [hρ_ne, hdr_ne]; ring
  · field_simp [hρ_ne, hdr_ne]; ring
  · field_simp [hρ_ne, hdr_ne]; linear_combination hcs

lemma projH4_cylToStereo4 (c : Bool) (x : Vec4) :
    projH4 (cylToStereo4 c x) = cylToStereo4 c (projH4 x) := by
  ext i
  fin_cases i <;> simp [cylToStereo4, projH4_zero, projH4_one, projH4_two, projH4_three]

lemma pullback_cylToStereo4_jetDoubleNullMetric4_eq (c : Bool) (J : DoubleNullJetData4)
    {x : Vec4} (hx : |x 2| < 1) :
    pullbackSym2_4 (cylToStereo4 c) (jetDoubleNullMetric4 J) x =
      jetDoubleNullMetric4 (cylPullbackJetData4 c J) x := by
  let J' := cylPullbackJetData4 c J
  let sx := cylToStereo4 c x
  have hx0 : sx 0 = x 0 := by simp [sx, cylToStereo4]
  have hp : projH4 sx = cylToStereo4 c (projH4 x) := projH4_cylToStereo4 c x
  obtain ⟨hmn1, hmn2, hmn3, hmn4⟩ := cylJac_inv_identities c hx
  have hΩ : jetOmega4 J' x = jetOmega4 J sx := by
    simp [J', sx, jetOmega4, cylPullbackJetData4, hx0, hp]
  have hβ2 : jetBeta2 J' x = cylInvJac22 c x * jetBeta2 J sx + cylInvJac23 c x * jetBeta3 J sx := by
    simp only [J', sx, jetBeta2, jetBeta3, cylPullbackJetData4, cylPullVec2,
      cylInvJac22, cylInvJac23, projH4_two, projH4_three, hx0, hp]
    ring
  have hβ3 : jetBeta3 J' x = cylInvJac32 c x * jetBeta2 J sx + cylInvJac33 c x * jetBeta3 J sx := by
    simp only [J', sx, jetBeta2, jetBeta3, cylPullbackJetData4, cylPullVec3,
      cylInvJac32, cylInvJac33, projH4_two, projH4_three, hx0, hp]
    ring
  have hγ22 : jetGamma22 J' x =
      (cylJac22 c x) ^ 2 * jetGamma22 J sx + 2 * cylJac22 c x * cylJac32 c x * jetGamma23 J sx +
        (cylJac32 c x) ^ 2 * jetGamma33 J sx := by
    simp only [J', sx, jetGamma22, jetGamma23, jetGamma33, cylPullbackJetData4, cylPullSym22,
      cylJac22, cylJac32, projH4_two, projH4_three, hx0, hp]
    ring
  have hγ23 : jetGamma23 J' x =
      cylJac22 c x * cylJac23 c x * jetGamma22 J sx +
        (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * jetGamma23 J sx +
        cylJac32 c x * cylJac33 c x * jetGamma33 J sx := by
    simp only [J', sx, jetGamma22, jetGamma23, jetGamma33, cylPullbackJetData4, cylPullSym23,
      cylJac22, cylJac23, cylJac32, cylJac33, projH4_two, projH4_three, hx0, hp]
    ring
  have hγ33 : jetGamma33 J' x =
      (cylJac23 c x) ^ 2 * jetGamma22 J sx + 2 * cylJac23 c x * cylJac33 c x * jetGamma23 J sx +
        (cylJac33 c x) ^ 2 * jetGamma33 J sx := by
    simp only [J', sx, jetGamma22, jetGamma23, jetGamma33, cylPullbackJetData4, cylPullSym33,
      cylJac23, cylJac33, projH4_two, projH4_three, hx0, hp]
    ring
  have hs2 : -(jetGamma22 J' x * jetBeta2 J' x + jetGamma23 J' x * jetBeta3 J' x) =
      cylJac22 c x * (-(jetGamma22 J sx * jetBeta2 J sx + jetGamma23 J sx * jetBeta3 J sx)) +
      cylJac32 c x * (-(jetGamma23 J sx * jetBeta2 J sx + jetGamma33 J sx * jetBeta3 J sx)) := by
    rw [hγ22, hγ23, hβ2, hβ3]
    linear_combination
      -(cylJac22 c x * jetGamma22 J sx + cylJac32 c x * jetGamma23 J sx) * jetBeta2 J sx * hmn1 -
      (cylJac22 c x * jetGamma22 J sx + cylJac32 c x * jetGamma23 J sx) * jetBeta3 J sx * hmn2 -
      (cylJac22 c x * jetGamma23 J sx + cylJac32 c x * jetGamma33 J sx) * jetBeta2 J sx * hmn3 -
      (cylJac22 c x * jetGamma23 J sx + cylJac32 c x * jetGamma33 J sx) * jetBeta3 J sx * hmn4
  have hs3 : -(jetGamma23 J' x * jetBeta2 J' x + jetGamma33 J' x * jetBeta3 J' x) =
      cylJac23 c x * (-(jetGamma22 J sx * jetBeta2 J sx + jetGamma23 J sx * jetBeta3 J sx)) +
      cylJac33 c x * (-(jetGamma23 J sx * jetBeta2 J sx + jetGamma33 J sx * jetBeta3 J sx)) := by
    rw [hγ23, hγ33, hβ2, hβ3]
    linear_combination
      -(cylJac23 c x * jetGamma22 J sx + cylJac33 c x * jetGamma23 J sx) * jetBeta2 J sx * hmn1 -
      (cylJac23 c x * jetGamma22 J sx + cylJac33 c x * jetGamma23 J sx) * jetBeta3 J sx * hmn2 -
      (cylJac23 c x * jetGamma23 J sx + cylJac33 c x * jetGamma33 J sx) * jetBeta2 J sx * hmn3 -
      (cylJac23 c x * jetGamma23 J sx + cylJac33 c x * jetGamma33 J sx) * jetBeta3 J sx * hmn4
  have hq2 : cylJac22 c x * jetBeta2 J' x + cylJac23 c x * jetBeta3 J' x = jetBeta2 J sx := by
    rw [hβ2, hβ3]; linear_combination jetBeta2 J sx * hmn1 + jetBeta3 J sx * hmn2
  have hq3 : cylJac32 c x * jetBeta2 J' x + cylJac33 c x * jetBeta3 J' x = jetBeta3 J sx := by
    rw [hβ2, hβ3]; linear_combination jetBeta2 J sx * hmn3 + jetBeta3 J sx * hmn4
  have hg11 : jetGamma22 J' x * (jetBeta2 J' x) ^ 2 +
      2 * jetGamma23 J' x * jetBeta2 J' x * jetBeta3 J' x +
      jetGamma33 J' x * (jetBeta3 J' x) ^ 2 =
      jetGamma22 J sx * (jetBeta2 J sx) ^ 2 +
        2 * jetGamma23 J sx * jetBeta2 J sx * jetBeta3 J sx +
        jetGamma33 J sx * (jetBeta3 J sx) ^ 2 := by
    calc jetGamma22 J' x * (jetBeta2 J' x) ^ 2 +
          2 * jetGamma23 J' x * jetBeta2 J' x * jetBeta3 J' x +
          jetGamma33 J' x * (jetBeta3 J' x) ^ 2
        = jetGamma22 J sx * (cylJac22 c x * jetBeta2 J' x + cylJac23 c x * jetBeta3 J' x) ^ 2 +
          2 * jetGamma23 J sx * (cylJac22 c x * jetBeta2 J' x + cylJac23 c x * jetBeta3 J' x) *
            (cylJac32 c x * jetBeta2 J' x + cylJac33 c x * jetBeta3 J' x) +
          jetGamma33 J sx * (cylJac32 c x * jetBeta2 J' x + cylJac33 c x * jetBeta3 J' x) ^ 2 := by
          rw [hγ22, hγ23, hγ33]; ring
      _ = _ := by rw [hq2, hq3]
  have hjac : jacobianMat4 (cylToStereo4 c) x =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylJac22 c x, cylJac23 c x;
         0, 0, cylJac32 c x, cylJac33 c x] := by
    simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
      jacobianMat4_cylToStereo4 c hx
  dsimp only [J', sx] at hΩ hs2 hs3 hg11 hγ22 hγ23 hγ33
  ext a d
  unfold pullbackSym2_4
  rw [hjac]
  fin_cases a <;> fin_cases d <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      jetDoubleNullMetric4, doubleNullMetric4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
     try rw [hΩ]
     try linarith [hs2, hs3, hg11, hγ22, hγ23, hγ33])

private lemma pullback_cylToStereo4_linJetMetric4_eq (c : Bool) (J δJ : DoubleNullJetData4)
    {x : Vec4} (hx : |x 2| < 1) :
    pullbackSym2_4 (cylToStereo4 c) (linJetMetric4 J δJ) x =
      linJetMetric4 (cylPullbackJetData4 c J) (cylPullbackJetData4 c δJ) x := by
  have haff : ∀ t : ℝ,
      cylPullbackJetData4 c (addJetData4 J (smulJetData4 t δJ)) =
      addJetData4 (cylPullbackJetData4 c J) (smulJetData4 t (cylPullbackJetData4 c δJ)) := by
    intro t
    cases J; cases δJ
    dsimp only [cylPullbackJetData4, addJetData4, smulJetData4]
    congr 1 <;> (ext w; dsimp [cylPullSym22, cylPullSym23, cylPullSym33,
      cylPullVec2, cylPullVec3]; ring)
  ext a d
  have hlhs : HasDerivAt
      (fun t : ℝ => pullbackSym2_4 (cylToStereo4 c)
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) x a d)
      (pullbackSym2_4 (cylToStereo4 c) (linJetMetric4 J δJ) x a d) 0 := by
    have hfn : (fun t : ℝ => pullbackSym2_4 (cylToStereo4 c)
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) x a d) =
        fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))
            (cylToStereo4 c x) μ ν *
            (jacobianMat4 (cylToStereo4 c) x μ a * jacobianMat4 (cylToStereo4 c) x ν d) := by
      ext t; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
    rw [hfn]
    refine (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ =>
      (hasDerivAt_jetDoubleNullMetric4 J δJ (cylToStereo4 c x) μ ν).mul_const _).congr_deriv ?_
    rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
  have hrhs : HasDerivAt
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (cylPullbackJetData4 c J)
          (smulJetData4 t (cylPullbackJetData4 c δJ))) x a d)
      (linJetMetric4 (cylPullbackJetData4 c J) (cylPullbackJetData4 c δJ) x a d) 0 :=
    hasDerivAt_jetDoubleNullMetric4 _ _ x a d
  have heq : (fun t : ℝ => pullbackSym2_4 (cylToStereo4 c)
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) x a d) =
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (cylPullbackJetData4 c J)
          (smulJetData4 t (cylPullbackJetData4 c δJ))) x a d) := by
    ext t
    rw [pullback_cylToStereo4_jetDoubleNullMetric4_eq c _ hx, haff t]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

/-! #### 6B.1. Cylindrical Chart Slabs, North–South Transition Gluing, and Stage Covariance -/

/-- Open polar cylinder `{x ∈ ℝ⁴ | |x 2| < 1}` avoiding both coordinate poles `z = ±1`. -/
def cylBand4 : Set Vec4 :=
  {x : Vec4 | |x 2| < 1}

/-- Chart-specific open cylindrical slab `{v ∈ (1/2, 3/2)}` with `z ∈ (-3/5, 1)` (`c = true`)
or `z ∈ (-1, 3/5)` (`c = false`), mapped by `cylToStereo4 c` into `cylH4 (1/2) (3/2) ⊆ cylH4 0 2`
and covering `(-1, 1)` across the two charts. -/
def cylSlab4 (c : Bool) : Set Vec4 :=
  if c then
    {x : Vec4 | (1 / 2 : ℝ) < x 1 ∧ x 1 < (3 / 2 : ℝ) ∧ -(3 / 5 : ℝ) < x 2 ∧ x 2 < 1}
  else
    {x : Vec4 | (1 / 2 : ℝ) < x 1 ∧ x 1 < (3 / 2 : ℝ) ∧ -1 < x 2 ∧ x 2 < (3 / 5 : ℝ)}

lemma isOpen_cylBand4 : IsOpen cylBand4 :=
  isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const

lemma isOpen_cylSlab4 (c : Bool) : IsOpen (cylSlab4 c) := by
  unfold cylSlab4
  split_ifs <;>
    exact (isOpen_lt continuous_const (coordCLM4 1).continuous).inter
      ((isOpen_lt (coordCLM4 1).continuous continuous_const).inter
        ((isOpen_lt continuous_const (coordCLM4 2).continuous).inter
          (isOpen_lt (coordCLM4 2).continuous continuous_const)))

lemma cylSlab4_sub_band (c : Bool) : cylSlab4 c ⊆ cylBand4 := by
  intro x hx
  unfold cylSlab4 at hx; change |x 2| < 1
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hx
  · rcases hx with ⟨_, _, h3, h4⟩; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  · rcases hx with ⟨_, _, h3, h4⟩; rw [abs_lt]; exact ⟨by linarith, by linarith⟩

lemma projH4_mem_cylSlab4 (c : Bool) {x : Vec4} (hx : x ∈ cylSlab4 c) :
    projH4 x ∈ cylSlab4 c := by
  unfold cylSlab4 at hx ⊢
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hx ⊢
  · rcases hx with ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa [projH4_one] using h1, by simpa [projH4_one] using h2,
      by simpa [projH4_two] using h3, by simpa [projH4_two] using h4⟩
  · rcases hx with ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa [projH4_one] using h1, by simpa [projH4_one] using h2,
      by simpa [projH4_two] using h3, by simpa [projH4_two] using h4⟩

lemma mapsTo_cylToStereo4_cylSlab4 (c : Bool) :
    MapsTo (cylToStereo4 c) (cylSlab4 c) (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) := by
  intro x hx
  have hband : |x 2| < 1 := cylSlab4_sub_band c hx
  obtain ⟨_, _, _, h1py_pos⟩ := cylRho_pos_and_drho_ne c hband
  have hlt := abs_lt.mp hband
  have h1my_pos : 0 < 1 - poleSign c * x 2 := by
    cases c <;> simp [poleSign] <;> linarith
  have hq_nonneg : 0 ≤ (1 - poleSign c * x 2) / (1 + poleSign c * x 2) :=
    le_of_lt (div_pos h1my_pos h1py_pos)
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  have hsq : ((cylToStereo4 c x) 2) ^ 2 + ((cylToStereo4 c x) 3) ^ 2 =
      (1 - poleSign c * x 2) / (1 + poleSign c * x 2) := by
    simp only [cylToStereo4, mkVec4_two, mkVec4_three]
    calc (Real.sqrt ((1 - poleSign c * x 2) / (1 + poleSign c * x 2)) * Real.cos (x 3)) ^ 2 +
          (Real.sqrt ((1 - poleSign c * x 2) / (1 + poleSign c * x 2)) * Real.sin (x 3)) ^ 2
        = (Real.sqrt ((1 - poleSign c * x 2) / (1 + poleSign c * x 2))) ^ 2 *
            (Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2) := by ring
      _ = (1 - poleSign c * x 2) / (1 + poleSign c * x 2) := by
          rw [hcs, mul_one, Real.sq_sqrt hq_nonneg]
  unfold cylSlab4 at hx
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx
  · rcases hx with ⟨h1, h2, h3, h4⟩
    refine ⟨⟨by simpa [cylToStereo4] using h1, by simpa [cylToStereo4] using h2⟩, ?_⟩
    rw [hsq]; dsimp [poleSign] at h1py_pos ⊢
    rw [div_lt_iff₀ (by linarith : 0 < 1 + -1 * x 2)]; linarith
  · rcases hx with ⟨h1, h2, h3, h4⟩
    refine ⟨⟨by simpa [cylToStereo4] using h1, by simpa [cylToStereo4] using h2⟩, ?_⟩
    rw [hsq]; dsimp [poleSign] at h1py_pos ⊢
    rw [div_lt_iff₀ (by linarith : 0 < 1 + 1 * x 2)]; linarith

lemma mapsTo_cylToStereo4_cylH4_02 (c : Bool) :
    MapsTo (cylToStereo4 c) (cylSlab4 c) (cylH4 0 2) := fun x hx => by
  have h := mapsTo_cylToStereo4_cylSlab4 c hx
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩

lemma contDiffOn_cylRho_and_drho {n : WithTop ℕ∞} (c : Bool) :
    ContDiffOn ℝ n (fun x : Vec4 => cylRho c (x 2)) cylBand4 ∧
    ContDiffOn ℝ n (fun x : Vec4 => cylDrho c (x 2)) cylBand4 ∧
    ContDiffOn ℝ n (cylJac22 c) cylBand4 ∧
    ContDiffOn ℝ n (cylJac23 c) cylBand4 ∧
    ContDiffOn ℝ n (cylJac32 c) cylBand4 ∧
    ContDiffOn ℝ n (cylJac33 c) cylBand4 := by
  have hc2 := contDiffOn_coord4 (n := n) 2 cylBand4
  have hc3 := contDiffOn_coord4 (n := n) 3 cylBand4
  have hnum : ContDiffOn ℝ n (fun x : Vec4 => 1 - poleSign c * x 2) cylBand4 :=
    contDiffOn_const.sub (contDiffOn_const.mul hc2)
  have hden : ContDiffOn ℝ n (fun x : Vec4 => 1 + poleSign c * x 2) cylBand4 :=
    contDiffOn_const.add (contDiffOn_const.mul hc2)
  have hden_ne : ∀ x ∈ cylBand4, 1 + poleSign c * x 2 ≠ 0 :=
    fun x hx => ne_of_gt (cylRho_pos_and_drho_ne c (show |x 2| < 1 from hx)).2.2.2
  have hq : ContDiffOn ℝ n
      (fun x : Vec4 => (1 - poleSign c * x 2) / (1 + poleSign c * x 2)) cylBand4 :=
    hnum.div hden hden_ne
  have hq_ne : ∀ x ∈ cylBand4, (1 - poleSign c * x 2) / (1 + poleSign c * x 2) ≠ 0 := fun x hx => by
    have hband : |x 2| < 1 := hx
    have hlt := abs_lt.mp hband
    have h1 : 0 < 1 - poleSign c * x 2 := by cases c <;> simp [poleSign] <;> linarith
    exact ne_of_gt (div_pos h1 (cylRho_pos_and_drho_ne c hband).2.2.2)
  have hρ : ContDiffOn ℝ n (fun x : Vec4 => cylRho c (x 2)) cylBand4 := hq.sqrt hq_ne
  have hdr : ContDiffOn ℝ n (fun x : Vec4 => cylDrho c (x 2)) cylBand4 :=
    contDiffOn_const.div ((hden.pow 2).mul hρ) fun x hx =>
      mul_ne_zero (pow_ne_zero 2 (hden_ne x hx))
        (cylRho_pos_and_drho_ne c (show |x 2| < 1 from hx)).2.1
  have hcos : ContDiffOn ℝ n (fun x : Vec4 => Real.cos (x 3)) cylBand4 :=
    Real.contDiff_cos.comp_contDiffOn hc3
  have hsin : ContDiffOn ℝ n (fun x : Vec4 => Real.sin (x 3)) cylBand4 :=
    Real.contDiff_sin.comp_contDiffOn hc3
  exact ⟨hρ, hdr, hdr.mul hcos, hρ.neg.mul hsin, hdr.mul hsin, hρ.mul hcos⟩

lemma contDiffOn_cylToStereo4 {n : WithTop ℕ∞} (c : Bool) :
    ContDiffOn ℝ n (cylToStereo4 c) cylBand4 := by
  have heq : cylToStereo4 c = fun x : Vec4 =>
      x 0 • basisVec4 0 + x 1 • basisVec4 1 +
        (cylRho c (x 2) * Real.cos (x 3)) • basisVec4 2 +
        (cylRho c (x 2) * Real.sin (x 3)) • basisVec4 3 := by
    ext x i; fin_cases i <;> simp [cylToStereo4, cylRho, mkVec4, basisVec4_apply]
  rw [heq]
  have hρ := (contDiffOn_cylRho_and_drho (n := n) c).1
  have hc0 := contDiffOn_coord4 (n := n) 0 cylBand4
  have hc1 := contDiffOn_coord4 (n := n) 1 cylBand4
  have hc3 := contDiffOn_coord4 (n := n) 3 cylBand4
  exact (((hc0.smul contDiffOn_const).add (hc1.smul contDiffOn_const)).add
    ((hρ.mul (Real.contDiff_cos.comp_contDiffOn hc3)).smul contDiffOn_const)).add
    ((hρ.mul (Real.contDiff_sin.comp_contDiffOn hc3)).smul contDiffOn_const)

lemma cylToStereo4_shift_basis0 (c : Bool) (x : Vec4) (t : ℝ) :
    cylToStereo4 c (x + t • basisVec4 0) = cylToStereo4 c x + t • basisVec4 0 := by
  ext i; fin_cases i <;> simp [cylToStereo4, basisVec4_apply]

lemma cylToStereo4_shift_basis1 (c : Bool) (x : Vec4) (t : ℝ) :
    cylToStereo4 c (x + t • basisVec4 1) = cylToStereo4 c x + t • basisVec4 1 := by
  ext i; fin_cases i <;> simp [cylToStereo4, basisVec4_apply]

private lemma det_jacobianMat4_cylToStereo4_ne_zero (c : Bool) {x : Vec4} (hx : |x 2| < 1) :
    (jacobianMat4 (cylToStereo4 c) x).det ≠ 0 := by
  obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hx
  have hjac : jacobianMat4 (cylToStereo4 c) x =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylJac22 c x, cylJac23 c x;
         0, 0, cylJac32 c x, cylJac33 c x] := by
    simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
      jacobianMat4_cylToStereo4 c hx
  let J_inv : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, cylInvJac22 c x, cylInvJac23 c x;
       0, 0, cylInvJac32 c x, cylInvJac33 c x]
  have hmul : jacobianMat4 (cylToStereo4 c) x * J_inv = 1 := by
    rw [hjac]
    ext a d
    fin_cases a <;> fin_cases d <;>
      simp [J_inv, Matrix.mul_apply, Fin.sum_univ_four, m1, m2, m3, m4]
  have hdet_mul : (jacobianMat4 (cylToStereo4 c) x).det * J_inv.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet_mul

/-- Exact North–South transition identity `stereoTransition4 (cylToStereo4 false x) = cylToStereo4 true x`
for every `x ∈ cylBand4` (`|x 2| < 1`). -/
private lemma stereoTransition4_cylToStereo4_false {x : Vec4} (hx : |x 2| < 1) :
    stereoTransition4 (cylToStereo4 false x) = cylToStereo4 true x := by
  have hlt := abs_lt.mp hx
  have h1my : 0 < 1 - x 2 := by linarith
  have h1py : 0 < 1 + x 2 := by linarith
  have hqS : 0 < (1 + x 2) / (1 - x 2) := div_pos h1py h1my
  have hqN : 0 < (1 - x 2) / (1 + x 2) := div_pos h1my h1py
  set ρS := Real.sqrt ((1 + x 2) / (1 - x 2))
  set ρN := Real.sqrt ((1 - x 2) / (1 + x 2))
  have hρS_pos : 0 < ρS := Real.sqrt_pos.mpr hqS
  have hρN_pos : 0 < ρN := Real.sqrt_pos.mpr hqN
  have hprod : ρS * ρN = 1 := by
    have hsq : (ρS * ρN) ^ 2 = 1 := by
      calc (ρS * ρN) ^ 2 = ρS ^ 2 * ρN ^ 2 := by ring
        _ = ((1 + x 2) / (1 - x 2)) * ((1 - x 2) / (1 + x 2)) := by
            rw [Real.sq_sqrt hqS.le, Real.sq_sqrt hqN.le]
        _ = 1 := by field_simp [h1my.ne', h1py.ne']
    nlinarith [mul_pos hρS_pos hρN_pos]
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  have hρ2 : (ρS * Real.cos (x 3)) ^ 2 + (ρS * Real.sin (x 3)) ^ 2 = ρS ^ 2 := by
    linear_combination (ρS ^ 2) * hcs
  have hρS_ne : ρS ≠ 0 := hρS_pos.ne'
  ext i
  fin_cases i
  · simp [stereoTransition4, cylToStereo4]
  · simp [stereoTransition4, cylToStereo4]
  · simp only [stereoTransition4, cylToStereo4, poleSign, Bool.false_eq_true, ↓reduceIte,
      neg_one_mul, sub_neg_eq_add, one_mul, mkVec4_two, mkVec4_three]
    change (ρS * Real.cos (x 3)) / ((ρS * Real.cos (x 3)) ^ 2 + (ρS * Real.sin (x 3)) ^ 2) =
      ρN * Real.cos (x 3)
    rw [hρ2]; field_simp [hρS_ne]; linear_combination -(Real.cos (x 3)) * hprod
  · simp only [stereoTransition4, cylToStereo4, poleSign, Bool.false_eq_true, ↓reduceIte,
      neg_one_mul, sub_neg_eq_add, one_mul, mkVec4_two, mkVec4_three]
    change (ρS * Real.sin (x 3)) / ((ρS * Real.cos (x 3)) ^ 2 + (ρS * Real.sin (x 3)) ^ 2) =
      ρN * Real.sin (x 3)
    rw [hρ2]; field_simp [hρS_ne]; linear_combination -(Real.sin (x 3)) * hprod

/-- Generic background Stage-1..5 linearized operators parameterized by `J_bg : DoubleNullJetData4`
(definitionally equal to `linStage1Step..linStage5SymRHS` when `J_bg = unitKerrVacJet b hb c`). -/
def genLinStage1Step (μ_div : ℝ) (J_bg δJ₀ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J₀ := J_bg.toStage0
  let P2_bg := fun z : Vec4 => -(J_bg.g22 z * J_bg.b12 z + J_bg.g23 z * J_bg.b13 z)
  let P3_bg := fun z : Vec4 => -(J_bg.g23 z * J_bg.b12 z + J_bg.g33 z * J_bg.b13 z)
  let Δ₀ := fun z : Vec4 => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2
  let δdrift := fun z : Vec4 =>
    let p := projH4 z
    pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
      (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
        2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) / (2 * Δ₀ p)
  let δP2 := fun z : Vec4 =>
    let p := projH4 z
    (δdrift z * P2_bg p -
      4 * (J_bg.Ω₀ p) ^ 2 *
        linRicci4 (jetDoubleNullMetric4 J₀) (linJetMetric4 J₀ δJ₀) p 1 2 -
      8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 (jetDoubleNullMetric4 J₀) p 1 2) / μ_div
  let δP3 := fun z : Vec4 =>
    let p := projH4 z
    (δdrift z * P3_bg p -
      4 * (J_bg.Ω₀ p) ^ 2 *
        linRicci4 (jetDoubleNullMetric4 J₀) (linJetMetric4 J₀ δJ₀) p 1 3 -
      8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 (jetDoubleNullMetric4 J₀) p 1 3) / μ_div
  let q2 := fun z : Vec4 =>
    let p := projH4 z
    δP2 z + δJ₀.g22 p * J_bg.b12 p + δJ₀.g23 p * J_bg.b13 p
  let q3 := fun z : Vec4 =>
    let p := projH4 z
    δP3 z + δJ₀.g23 p * J_bg.b12 p + δJ₀.g33 p * J_bg.b13 p
  { Ω₀   := δJ₀.Ω₀
    g22  := δJ₀.g22
    g23  := δJ₀.g23
    g33  := δJ₀.g33
    b12  := fun z => -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    b13  := fun z => -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    k22  := fun _ => 0
    k23  := fun _ => 0
    k33  := fun _ => 0
    w1   := fun _ => 0
    b22  := fun _ => 0
    b23  := fun _ => 0
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

def genLinStage2RHS (J_bg δJ₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J₁ := J_bg.toStage1
  let p := projH4 z
  let k_bg : Fin 3 → ℝ := ![J_bg.k22 p, J_bg.k23 p, J_bg.k33 p]
  (∑ j : Fin 3, linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j p * k_bg j) -
    2 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) p (tanPairA i) (tanPairB i) -
    4 * J_bg.Ω₀ p * δJ₁.Ω₀ p *
      ricci4 (jetDoubleNullMetric4 J₁) p (tanPairA i) (tanPairB i)

def genLinStage2Step (μ_k : ℝ) (J_bg δJ₁ : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   := δJ₁.Ω₀
  g22  := δJ₁.g22
  g23  := δJ₁.g23
  g33  := δJ₁.g33
  b12  := δJ₁.b12
  b13  := δJ₁.b13
  k22  := fun z => genLinStage2RHS J_bg δJ₁ z 0 / μ_k
  k23  := fun z => genLinStage2RHS J_bg δJ₁ z 1 / μ_k
  k33  := fun z => genLinStage2RHS J_bg δJ₁ z 2 / μ_k
  w1   := fun _ => 0
  b22  := fun _ => 0
  b23  := fun _ => 0
  h22  := fun _ => 0
  h23  := fun _ => 0
  h33  := fun _ => 0
  w2   := fun _ => 0
  b32  := fun _ => 0
  b33  := fun _ => 0
  tau3 := fun _ => 0

def genLinStage3Step (μ_w : ℝ) (J_bg δJ₂ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J₂ := J_bg.toStage2
  { Ω₀   := δJ₂.Ω₀
    g22  := δJ₂.g22
    g23  := δJ₂.g23
    g33  := δJ₂.g33
    b12  := δJ₂.b12
    b13  := δJ₂.b13
    k22  := δJ₂.k22
    k23  := δJ₂.k23
    k33  := δJ₂.k33
    w1   := fun z =>
      ((1 / 2 : ℝ) *
        linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₂) (projH4 z) 0 1 -
        0 * δJ₂.Ω₀ (projH4 z)) / μ_w
    b22  := fun _ => 0
    b23  := fun _ => 0
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

def genLinStage4Step (J_bg δJ₃ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J₃ := J_bg.toStage3
  let Δ₀ := fun z : Vec4 => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2
  let q2 := fun z : Vec4 =>
    let p := projH4 z
    4 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) p 0 2 +
      δJ₃.g22 p * J_bg.b22 p + δJ₃.g23 p * J_bg.b23 p
  let q3 := fun z : Vec4 =>
    let p := projH4 z
    4 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) p 0 3 +
      δJ₃.g23 p * J_bg.b22 p + δJ₃.g33 p * J_bg.b23 p
  { Ω₀   := δJ₃.Ω₀
    g22  := δJ₃.g22
    g23  := δJ₃.g23
    g33  := δJ₃.g33
    b12  := δJ₃.b12
    b13  := δJ₃.b13
    k22  := δJ₃.k22
    k23  := δJ₃.k23
    k33  := δJ₃.k33
    w1   := δJ₃.w1
    b22  := fun z => -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    b23  := fun z => -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

def genLinStage5SymRHS (J_bg δJ₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J₄ := J_bg.toStage4
  let p := projH4 z
  let h_bg : Fin 3 → ℝ := ![J_bg.h22 p, J_bg.h23 p, J_bg.h33 p]
  (∑ j : Fin 3, linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j p * h_bg j) -
    2 * (J_bg.Ω₀ p) ^ 2 *
      pderiv4 0
        (fun w => linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) w
          (tanPairA i) (tanPairB i)) p

private lemma pderiv4_one_cylPullSym (c : Bool) {t22 t23 t33 : Vec4 → ℝ} {y : Vec4}
    (hy : |y 2| < 1)
    (h22 : DifferentiableAt ℝ t22 (cylToStereo4 c y))
    (h23 : DifferentiableAt ℝ t23 (cylToStereo4 c y))
    (h33 : DifferentiableAt ℝ t33 (cylToStereo4 c y)) :
    pderiv4 1 (cylPullSym22 c t22 t23 t33) y =
      cylPullSym22 c (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y ∧
    pderiv4 1 (cylPullSym23 c t22 t23 t33) y =
      cylPullSym23 c (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y ∧
    pderiv4 1 (cylPullSym33 c t22 t23 t33) y =
      cylPullSym33 c (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y := by
  have hmem := isOpen_cylBand4.mem_nhds hy
  obtain ⟨_, _, hj22_c, hj23_c, hj32_c, hj33_c⟩ := contDiffOn_cylRho_and_drho (n := (1 : WithTop ℕ∞)) c
  have hd_Φ : DifferentiableAt ℝ (cylToStereo4 c) y :=
    ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt hmem).differentiableAt one_ne_zero
  have hd_j22 : DifferentiableAt ℝ (cylJac22 c) y := (hj22_c.contDiffAt hmem).differentiableAt one_ne_zero
  have hd_j23 : DifferentiableAt ℝ (cylJac23 c) y := (hj23_c.contDiffAt hmem).differentiableAt one_ne_zero
  have hd_j32 : DifferentiableAt ℝ (cylJac32 c) y := (hj32_c.contDiffAt hmem).differentiableAt one_ne_zero
  have hd_j33 : DifferentiableAt ℝ (cylJac33 c) y := (hj33_c.contDiffAt hmem).differentiableAt one_ne_zero
  have hj_shift : ∀ s : ℝ,
      cylJac22 c (y + s • basisVec4 1) = cylJac22 c y ∧
      cylJac23 c (y + s • basisVec4 1) = cylJac23 c y ∧
      cylJac32 c (y + s • basisVec4 1) = cylJac32 c y ∧
      cylJac33 c (y + s • basisVec4 1) = cylJac33 c y := fun s => by
    simp [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho, basisVec4_apply]
  have hl : ∀ {t : Vec4 → ℝ}, DifferentiableAt ℝ t (cylToStereo4 c y) →
      HasDerivAt (fun s : ℝ => t (cylToStereo4 c (y + s • basisVec4 1)))
        (pderiv4 1 t (cylToStereo4 c y)) 0 := fun {t} ht => by
    simp_rw [cylToStereo4_shift_basis1]
    have hfd : HasFDerivAt t (fderiv ℝ t (cylToStereo4 c y))
        (cylToStereo4 c y + (0 : ℝ) • basisVec4 1) := by simpa using ht.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (cylToStereo4 c y) 1 0)
  have hl22 := hl h22; have hl23 := hl h23; have hl33 := hl h33
  refine ⟨pderiv4_eq_of_hasDerivAt
      ((((hd_j22.pow 2).fun_mul (h22.comp y hd_Φ)).fun_add
        ((((differentiableAt_const (2 : ℝ)).fun_mul hd_j22).fun_mul hd_j32).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j32.pow 2).fun_mul (h33.comp y hd_Φ))) ?_,
    pderiv4_eq_of_hasDerivAt
      ((((hd_j22.fun_mul hd_j23).fun_mul (h22.comp y hd_Φ)).fun_add
        (((hd_j22.fun_mul hd_j33).fun_add (hd_j23.fun_mul hd_j32)).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j32.fun_mul hd_j33).fun_mul (h33.comp y hd_Φ))) ?_,
    pderiv4_eq_of_hasDerivAt
      ((((hd_j23.pow 2).fun_mul (h22.comp y hd_Φ)).fun_add
        ((((differentiableAt_const (2 : ℝ)).fun_mul hd_j23).fun_mul hd_j33).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j33.pow 2).fun_mul (h33.comp y hd_Φ))) ?_⟩
  · have hfn : (fun s : ℝ => cylPullSym22 c t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (cylJac22 c y) ^ 2 * t22 (cylToStereo4 c (y + s • basisVec4 1))) +
          (fun s : ℝ => (2 * cylJac22 c y * cylJac32 c y) * t23 (cylToStereo4 c (y + s • basisVec4 1)))) +
         (fun s : ℝ => (cylJac32 c y) ^ 2 * t33 (cylToStereo4 c (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, cylPullSym22, (hj_shift s).1, (hj_shift s).2.2.1]
    rw [hfn]; unfold cylPullSym22
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
  · have hfn : (fun s : ℝ => cylPullSym23 c t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (cylJac22 c y * cylJac23 c y) * t22 (cylToStereo4 c (y + s • basisVec4 1))) +
          (fun s : ℝ => (cylJac22 c y * cylJac33 c y + cylJac23 c y * cylJac32 c y) *
            t23 (cylToStereo4 c (y + s • basisVec4 1)))) +
         (fun s : ℝ => (cylJac32 c y * cylJac33 c y) * t33 (cylToStereo4 c (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, cylPullSym23, (hj_shift s).1, (hj_shift s).2.1,
        (hj_shift s).2.2.1, (hj_shift s).2.2.2]
    rw [hfn]; unfold cylPullSym23
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
  · have hfn : (fun s : ℝ => cylPullSym33 c t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (cylJac23 c y) ^ 2 * t22 (cylToStereo4 c (y + s • basisVec4 1))) +
          (fun s : ℝ => (2 * cylJac23 c y * cylJac33 c y) * t23 (cylToStereo4 c (y + s • basisVec4 1)))) +
         (fun s : ℝ => (cylJac33 c y) ^ 2 * t33 (cylToStereo4 c (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, cylPullSym33, (hj_shift s).2.1, (hj_shift s).2.2.2]
    rw [hfn]; unfold cylPullSym33
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))

private lemma contDiffOn_pullbackSym2_4_cylToStereo4 {n : WithTop ℕ∞} (c : Bool)
    {M : Sym2Field4} {V U : Set Vec4}
    (hsub : U ⊆ cylBand4) (hmaps : MapsTo (cylToStereo4 c) U V)
    (hM : ∀ α β : Fin 4, ContDiffOn ℝ n (fun z => M z α β) V) (r s : Fin 4) :
    ContDiffOn ℝ n (fun x => pullbackSym2_4 (cylToStereo4 c) M x r s) U := by
  obtain ⟨_, _, j22, j23, j32, j33⟩ := contDiffOn_cylRho_and_drho (n := n) c
  have hΦ := (contDiffOn_cylToStereo4 (n := n) c).mono hsub
  have hJ : ∀ α k : Fin 4, ContDiffOn ℝ n (fun x => jacobianMat4 (cylToStereo4 c) x α k) U := by
    intro α k
    have heq : EqOn (fun x => jacobianMat4 (cylToStereo4 c) x α k)
        (fun x => (!![1, 0, 0, 0;
                      0, 1, 0, 0;
                      0, 0, cylJac22 c x, cylJac23 c x;
                      0, 0, cylJac32 c x, cylJac33 c x] : Matrix (Fin 4) (Fin 4) ℝ) α k) U := by
      intro x hx
      dsimp only
      rw [show jacobianMat4 (cylToStereo4 c) x =
          !![1, 0, 0, 0; 0, 1, 0, 0;
             0, 0, cylJac22 c x, cylJac23 c x;
             0, 0, cylJac32 c x, cylJac33 c x] by
        simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
          jacobianMat4_cylToStereo4 c (hsub hx)]
    refine (ContDiffOn.congr ?_ heq)
    fin_cases α <;> fin_cases k <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals
      first
      | exact contDiffOn_const
      | exact j22.mono hsub
      | exact j23.mono hsub
      | exact j32.mono hsub
      | exact j33.mono hsub
  have hfn : (fun x => pullbackSym2_4 (cylToStereo4 c) M x r s) =
      fun x => ∑ α : Fin 4, ∑ β : Fin 4,
        M (cylToStereo4 c x) α β *
          jacobianMat4 (cylToStereo4 c) x α r * jacobianMat4 (cylToStereo4 c) x β s := by
    ext x; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => by unfold jacobianMat4; ring
  rw [hfn]
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (((hM α β).comp hΦ hmaps).mul (hJ α r)).mul (hJ β s)

private lemma linStage_curv_cylPullback_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ_S : DoubleNullJetData4} (hS : JetSmoothOn4 δJ_S)
    (J_S : DoubleNullJetData4)
    (hJS_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_S)
    (hJS_0 : J_S.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJS_sm : JetSmoothOn4 J_S)
    {J_C δJ_C : DoubleNullJetData4}
    (hJ_eq : JetDataEqOn4 (cylSlab4 c) J_C (cylPullbackJetData4 c J_S))
    (hδ_eq : JetDataEqOn4 (cylSlab4 c) δJ_C (cylPullbackJetData4 c δJ_S))
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let sp := cylToStereo4 c p
    (ricci4 (jetDoubleNullMetric4 J_C) p 1 2 =
      cylJac22 c p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 2 +
        cylJac32 c p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J_C) p 1 3 =
      cylJac23 c p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 2 +
        cylJac33 c p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J_C) p 2 2 =
      cylPullSym22 c (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p ∧
     ricci4 (jetDoubleNullMetric4 J_C) p 2 3 =
      cylPullSym23 c (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p ∧
     ricci4 (jetDoubleNullMetric4 J_C) p 3 3 =
      cylPullSym33 c (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p) ∧
    (linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 0 1 =
      linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 1 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 1 2 =
      cylJac22 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 2 +
        cylJac32 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 1 3 =
      cylJac23 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 2 +
        cylJac33 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 0 2 =
      cylJac22 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 2 +
        cylJac32 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 0 3 =
      cylJac23 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 2 +
        cylJac33 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 2 2 =
      cylPullSym22 c (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 2 3 =
      cylPullSym23 c (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 3 3 =
      cylPullSym33 c (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p) ∧
    (pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) w 2 2) p =
      cylPullSym22 c
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) w 2 3) p =
      cylPullSym23 c
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) w 3 3) p =
      cylPullSym33 c
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p) := by
  let Wc := cylSlab4 c
  have hWc_open : IsOpen Wc := isOpen_cylSlab4 c
  have hWc_band : Wc ⊆ cylBand4 := cylSlab4_sub_band c
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun _ hw => projH4_mem_cylSlab4 c hw
  have hS_maps : MapsTo (cylToStereo4 c) Wc (cylH4 0 2) := mapsTo_cylToStereo4_cylH4_02 c
  obtain ⟨hUS_open, hHS_mem, hgS_cd, hgS_det, hgS_symm⟩ :=
    unitKerrStage_domain_and_smooth b hb c J_S hJS_m hJS_0
  let U' := {y ∈ Wc | cylToStereo4 c y ∈ jetDoubleNullDomain4 0 2 J_S}
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyWc, hyS⟩
    have hc_at : ContinuousAt (cylToStereo4 c) y :=
      ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).continuousOn).continuousAt
        (isOpen_cylBand4.mem_nhds (hWc_band hyWc))
    exact Filter.inter_mem (hWc_open.mem_nhds hyWc)
      (hc_at.preimage_mem_nhds (hUS_open.mem_nhds hyS))
  have hp_U' : p ∈ U' :=
    ⟨hp, hHS_mem (cylToStereo4 c p) (hS_maps hp) (by simp [cylToStereo4, hp0])⟩
  have hpb₀ : ∀ y ∈ U',
      jetDoubleNullMetric4 J_C y =
        pullbackSym2_4 (cylToStereo4 c) (jetDoubleNullMetric4 J_S) y := fun y hy => by
    rw [pullback_cylToStereo4_jetDoubleNullMetric4_eq c J_S (hWc_band hy.1)]
    exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hWc_proj hJ_eq y hy.1
  have hpb₁ : ∀ y ∈ U',
      linJetMetric4 J_C δJ_C y =
        pullbackSym2_4 (cylToStereo4 c) (linJetMetric4 J_S δJ_S) y := fun y hy => by
    rw [pullback_cylToStereo4_linJetMetric4_eq c J_S δJ_S (hWc_band hy.1)]
    have h1 := linJetMetric4_eq_on_of_jetDataEqOn4 hWc_proj J_C hδ_eq y hy.1
    have h2 : linJetMetric4 J_C (cylPullbackJetData4 c δJ_S) y =
        linJetMetric4 (cylPullbackJetData4 c J_S) (cylPullbackJetData4 c δJ_S) y := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
        hJ_eq (projH4 y) (hWc_proj y hy.1)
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
  have hhS_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J_S δJ_S z r s) (jetDoubleNullDomain4 0 2 J_S) :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJS_sm hS r s).of_le h4le).mono
      fun _ hw => hw.1
  have hU'_band : U' ⊆ cylBand4 := fun _ hy => hWc_band hy.1
  have hU'_maps : MapsTo (cylToStereo4 c) U' (jetDoubleNullDomain4 0 2 J_S) := fun _ hy => hy.2
  have hgC_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J_C z r s) U' := fun r s =>
    (contDiffOn_pullbackSym2_4_cylToStereo4 c hU'_band hU'_maps hgS_cd4 r s).congr
      fun y hy => congr_fun (congr_fun (hpb₀ y hy) r) s
  have hhC_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J_C δJ_C z r s) U' := fun r s =>
    (contDiffOn_pullbackSym2_4_cylToStereo4 c hU'_band hU'_maps hhS_cd4 r s).congr
      fun y hy => congr_fun (congr_fun (hpb₁ y hy) r) s
  have hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 (cylToStereo4 c) y).det := fun y hy =>
    isUnit_iff_ne_zero.mpr (det_jacobianMat4_cylToStereo4_ne_zero c (hU'_band hy))
  have hgC_det : ∀ y ∈ U', (jetDoubleNullMetric4 J_C y).det ≠ 0 := fun y hy => by
    rw [hpb₀ y hy]
    unfold pullbackSym2_4
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero
      (mul_ne_zero (det_jacobianMat4_cylToStereo4_ne_zero c (hU'_band hy)) (hgS_det _ hy.2))
      (det_jacobianMat4_cylToStereo4_ne_zero c (hU'_band hy))
  have hjac_p : jacobianMat4 (cylToStereo4 c) p =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylJac22 c p, cylJac23 c p;
         0, 0, cylJac32 c p, cylJac33 c p] := by
    simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
      jacobianMat4_cylToStereo4 c (hWc_band hp)
  have hric_pb : ∀ a d : Fin 4,
      ricci4 (jetDoubleNullMetric4 J_C) p a d =
        ∑ r : Fin 4, ∑ s : Fin 4,
          ricci4 (jetDoubleNullMetric4 J_S) (cylToStereo4 c p) r s *
            jacobianMat4 (cylToStereo4 c) p r a * jacobianMat4 (cylToStereo4 c) p s d := by
    intro a d
    rw [(ricci4_and_pderiv4_eq_on_open hU'_open hpb₀).1 p hp_U' a d,
        ricci4_pullback_on hU'_open hUS_open hU'_maps
          ((contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).mono hU'_band)
          (fun r s => ((hgS_cd r s).of_le h2le).mono fun _ hw => hw.1)
          hgS_symm hp_U' (hJ_unit p hp_U') (isUnit_iff_ne_zero.mpr (hgS_det _ hp_U'.2)) a d]
  have hlin_pb := fun a d : Fin 4 =>
    linRicci4_and_pderiv4_zero_pullback_on hU'_open hUS_open hU'_maps
      ((contDiffOn_cylToStereo4 (n := (4 : WithTop ℕ∞)) c).mono hU'_band)
      hJ_unit (cylToStereo4_shift_basis0 c)
      (fun y hy t ht => by
        rw [jacobianMat4_cylToStereo4 c (hU'_band ht),
            jacobianMat4_cylToStereo4 c (hU'_band hy)]
        simp [basisVec4_apply])
      hgS_cd4 hhS_cd4 hgC_cd4 hhC_cd4 hgS_symm
      (fun z _ => isSymm_linJetMetric4 J_S δJ_S z)
      hgS_det hgC_det hpb₀ hpb₁ hp_U' a d
  have hric_sy : ricci4 (jetDoubleNullMetric4 J_S) (cylToStereo4 c p) 3 2 =
      ricci4 (jetDoubleNullMetric4 J_S) (cylToStereo4 c p) 2 3 :=
    ricci4_symm_on hUS_open (fun r s => (hgS_cd4 r s).of_le (by norm_num))
      hgS_symm hgS_det hp_U'.2 3 2
  obtain ⟨hlin_sy0, hlin_sy1⟩ := linRicci4_symm_on hUS_open hgS_cd4 hhS_cd4
    hgS_symm (fun z _ => isSymm_linJetMetric4 J_S δJ_S z) hgS_det
  have hls0 := hlin_sy0 (cylToStereo4 c p) hp_U'.2 3 2
  have hls1 := hlin_sy1 (cylToStereo4 c p) hp_U'.2 0 3 2
  have hcontract : ∀ (R : Fin 4 → Fin 4 → ℝ), R 3 2 = R 2 3 →
      let S := fun a d : Fin 4 =>
        ∑ r : Fin 4, ∑ s : Fin 4,
          R r s * jacobianMat4 (cylToStereo4 c) p r a * jacobianMat4 (cylToStereo4 c) p s d
      S 0 1 = R 0 1 ∧
      S 1 2 = cylJac22 c p * R 1 2 + cylJac32 c p * R 1 3 ∧
      S 1 3 = cylJac23 c p * R 1 2 + cylJac33 c p * R 1 3 ∧
      S 0 2 = cylJac22 c p * R 0 2 + cylJac32 c p * R 0 3 ∧
      S 0 3 = cylJac23 c p * R 0 2 + cylJac33 c p * R 0 3 ∧
      S 2 2 = (cylJac22 c p) ^ 2 * R 2 2 + 2 * cylJac22 c p * cylJac32 c p * R 2 3 +
        (cylJac32 c p) ^ 2 * R 3 3 ∧
      S 2 3 = cylJac22 c p * cylJac23 c p * R 2 2 +
        (cylJac22 c p * cylJac33 c p + cylJac23 c p * cylJac32 c p) * R 2 3 +
        cylJac32 c p * cylJac33 c p * R 3 3 ∧
      S 3 3 = (cylJac23 c p) ^ 2 * R 2 2 + 2 * cylJac23 c p * cylJac33 c p * R 2 3 +
        (cylJac33 c p) ^ 2 * R 3 3 := by
    intro R hR32
    dsimp only
    simp only [hjac_p, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, hR32]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  obtain ⟨_, cR12, cR13, _, _, cR22, cR23, cR33⟩ :=
    hcontract (ricci4 (jetDoubleNullMetric4 J_S) (cylToStereo4 c p)) hric_sy
  obtain ⟨cL01, cL12, cL13, cL02, cL03, cL22, cL23, cL33⟩ :=
    hcontract (linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) (cylToStereo4 c p)) hls0
  obtain ⟨_, _, _, _, _, cD22, cD23, cD33⟩ :=
    hcontract (fun r s => pderiv4 0
      (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u r s)
      (cylToStereo4 c p)) hls1
  exact ⟨⟨(hric_pb 1 2).trans cR12, (hric_pb 1 3).trans cR13,
    (hric_pb 2 2).trans cR22, (hric_pb 2 3).trans cR23, (hric_pb 3 3).trans cR33⟩,
    ⟨(hlin_pb 0 1).1.trans cL01, (hlin_pb 1 2).1.trans cL12, (hlin_pb 1 3).1.trans cL13,
     (hlin_pb 0 2).1.trans cL02, (hlin_pb 0 3).1.trans cL03,
     (hlin_pb 2 2).1.trans cL22, (hlin_pb 2 3).1.trans cL23, (hlin_pb 3 3).1.trans cL33⟩,
    ⟨(hlin_pb 2 2).2.trans cD22, (hlin_pb 2 3).2.trans cD23, (hlin_pb 3 3).2.trans cD33⟩⟩

/-- Agreement of the first 15 fields (`Ω₀..h33`, i.e. `toStage4` plus `h22, h23, h33`)
of `J₁` and `J₂` on `W`. -/
def JetDataEqOnStage5_4 (W : Set Vec4) (J₁ J₂ : DoubleNullJetData4) : Prop :=
  ∀ w ∈ W,
    J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w ∧
    J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
    J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
    J₁.w1 w = J₂.w1 w ∧
    J₁.b22 w = J₂.b22 w ∧ J₁.b23 w = J₂.b23 w ∧
    J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧ J₁.h33 w = J₂.h33 w

private lemma linStage_deriv1_cylPullback_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {J_C δJ_C δJ_S : DoubleNullJetData4} (hS : JetSmoothOn4 δJ_S)
    (hJ_eq : JetDataEqOnStage5_4 (cylSlab4 c) J_C (cylPullbackJetData4 c (unitKerrVacJet b hb c)))
    (hδ_eq : JetDataEqOn4 (cylSlab4 c) δJ_C (cylPullbackJetData4 c δJ_S))
    {p : Vec4} (hp : p ∈ cylSlab4 c) :
    pderiv4 1 (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) p =
      pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (cylToStereo4 c p) ∧
    pderiv4 1 δJ_C.g22 p =
      cylPullSym22 c (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
    pderiv4 1 δJ_C.g23 p =
      cylPullSym23 c (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
    pderiv4 1 δJ_C.g33 p =
      cylPullSym33 c (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p := by
  let Wc := cylSlab4 c
  have hWc_open : IsOpen Wc := isOpen_cylSlab4 c
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  have hsp_cyl : cylToStereo4 c p ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hp
  obtain ⟨hS_Ω, hS_22, hS_23, hS_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hS
  obtain ⟨hbgS_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  have hΩS_ne : ∀ u ∈ cylH4 0 2, (unitKerrVacJet b hb c).Ω₀ u ≠ 0 := fun u _ =>
    ne_of_gt (by
      dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
      exact collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 u))
  have hdivS_diff : DifferentiableAt ℝ
      (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c p) :=
    (((contDiffOn_const.mul hS_Ω).div hbgS_Ω hΩS_ne).contDiffAt
      (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hev_Ω : (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) =ᶠ[𝓝 p]
      (fun w => 2 * δJ_S.Ω₀ (cylToStereo4 c w) /
        (unitKerrVacJet b hb c).Ω₀ (cylToStereo4 c w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw
    rw [(hδ_eq w hw).1, (hJ_eq w hw).1]; rfl
  have hev_22 : δJ_C.g22 =ᶠ[𝓝 p] cylPullSym22 c δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (hδ_eq w hw).2.1
  have hev_23 : δJ_C.g23 =ᶠ[𝓝 p] cylPullSym23 c δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (hδ_eq w hw).2.2.1
  have hev_33 : δJ_C.g33 =ᶠ[𝓝 p] cylPullSym33 c δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (hδ_eq w hw).2.2.2.1
  have hd22 : DifferentiableAt ℝ δJ_S.g22 (cylToStereo4 c p) :=
    (hS_22.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hd23 : DifferentiableAt ℝ δJ_S.g23 (cylToStereo4 c p) :=
    (hS_23.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hd33 : DifferentiableAt ℝ δJ_S.g33 (cylToStereo4 c p) :=
    (hS_33.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hps := pderiv4_one_cylPullSym c (cylSlab4_sub_band c hp) hd22 hd23 hd33
  have hd_Φ : DifferentiableAt ℝ (cylToStereo4 c) p :=
    (((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).mono (cylSlab4_sub_band c)).contDiffAt
      (hWc_open.mem_nhds hp)).differentiableAt one_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : pderiv4 1 (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) p =
        pderiv4 1 (fun w => (fun u => 2 * δJ_S.Ω₀ u /
          (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c w)) p := by
      unfold pderiv4; rw [hev_Ω.fderiv_eq]
    rw [h1]
    have hline : HasDerivAt (fun s : ℝ => (fun u => 2 * δJ_S.Ω₀ u /
        (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c (p + s • basisVec4 1)))
        (pderiv4 1 (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c p)) 0 := by
      simp_rw [cylToStereo4_shift_basis1]
      have hfd : HasFDerivAt (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u)
          (fderiv ℝ (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c p))
          (cylToStereo4 c p + (0 : ℝ) • basisVec4 1) := by simpa using hdivS_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (cylToStereo4 c p) 1 0)
    exact pderiv4_eq_of_hasDerivAt (hdivS_diff.comp p hd_Φ) hline
  · have h1 : pderiv4 1 δJ_C.g22 p = pderiv4 1 (cylPullSym22 c δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_22.fderiv_eq]
    exact h1.trans hps.1
  · have h1 : pderiv4 1 δJ_C.g23 p = pderiv4 1 (cylPullSym23 c δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_23.fderiv_eq]
    exact h1.trans hps.2.1
  · have h1 : pderiv4 1 δJ_C.g33 p = pderiv4 1 (cylPullSym33 c δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_33.fderiv_eq]
    exact h1.trans hps.2.2

/-- **Cylindrical Pullback Covariance of All 5 Linearized Collar Stages on `cylSlab4 c`**. -/
lemma linStages_cylPullback_on (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {J_C δJ_C δJ_S : DoubleNullJetData4}
    (hS : JetSmoothOn4 δJ_S)
    (hbg : JetDataEqOnStage5_4 (cylSlab4 c) J_C (cylPullbackJetData4 c (unitKerrVacJet b hb c)))
    (heq : JetDataEqOn4 (cylSlab4 c) δJ_C (cylPullbackJetData4 c δJ_S)) :
    let Wc := cylSlab4 c
    JetDataEqOn4 Wc
      (genLinStage1Step μ_div J_C δJ_C)
      (cylPullbackJetData4 c (linStage1Step μ_div b hb c δJ_S)) ∧
    (∀ z ∈ Wc,
      genLinStage2RHS J_C δJ_C z 0 =
        cylPullSym22 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z ∧
      genLinStage2RHS J_C δJ_C z 1 =
        cylPullSym23 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z ∧
      genLinStage2RHS J_C δJ_C z 2 =
        cylPullSym33 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z) ∧
    JetDataEqOn4 Wc
      (genLinStage2Step (-unitKerrKappa b) J_C δJ_C)
      (cylPullbackJetData4 c (linStage2Step b hb c δJ_S)) ∧
    JetDataEqOn4 Wc
      (genLinStage3Step (-unitKerrKappa b) J_C δJ_C)
      (cylPullbackJetData4 c (linStage3Step b hb c δJ_S)) ∧
    JetDataEqOn4 Wc
      (genLinStage4Step J_C δJ_C)
      (cylPullbackJetData4 c (linStage4Step b hb c δJ_S)) ∧
    (∀ z ∈ Wc,
      genLinStage5SymRHS J_C δJ_C z 0 =
        cylPullSym22 c (fun w => linStage5SymRHS b hb c δJ_S w 0)
          (fun w => linStage5SymRHS b hb c δJ_S w 1)
          (fun w => linStage5SymRHS b hb c δJ_S w 2) z ∧
      genLinStage5SymRHS J_C δJ_C z 1 =
        cylPullSym23 c (fun w => linStage5SymRHS b hb c δJ_S w 0)
          (fun w => linStage5SymRHS b hb c δJ_S w 1)
          (fun w => linStage5SymRHS b hb c δJ_S w 2) z ∧
      genLinStage5SymRHS J_C δJ_C z 2 =
        cylPullSym33 c (fun w => linStage5SymRHS b hb c δJ_S w 0)
          (fun w => linStage5SymRHS b hb c δJ_S w 1)
          (fun w => linStage5SymRHS b hb c δJ_S w 2) z) := by
  let Wc := cylSlab4 c
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun _ hw => projH4_mem_cylSlab4 c hw
  have hS_maps : MapsTo (cylToStereo4 c) Wc (cylH4 0 2) := mapsTo_cylToStereo4_cylH4_02 c
  set JS_bg := unitKerrVacJet b hb c with hJS_def
  obtain ⟨_, hS0_f, hS1_f, hS2_f, hS3_f, hS4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hΔS_ne : ∀ w ∈ cylH4 0 2, JS_bg.g22 w * JS_bg.g33 w - (JS_bg.g23 w) ^ 2 ≠ 0 := fun w _ => by
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c w
    rw [hJS_def]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hbg0 : JetDataEqOn4 Wc J_C.toStage0 (cylPullbackJetData4 c JS_bg.toStage0) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4,
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hbg1 : JetDataEqOn4 Wc J_C.toStage1 (cylPullbackJetData4 c JS_bg.toStage1) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4, e5, e6,
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hbg2 : JetDataEqOn4 Wc J_C.toStage2 (cylPullbackJetData4 c JS_bg.toStage2) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, rfl,
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hbg3 : JetDataEqOn4 Wc J_C.toStage3 (cylPullbackJetData4 c JS_bg.toStage3) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hbg4 : JetDataEqOn4 Wc J_C.toStage4 (cylPullbackJetData4 c JS_bg.toStage4) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hjac_proj : ∀ z : Vec4,
      cylJac22 c (projH4 z) = cylJac22 c z ∧
      cylJac23 c (projH4 z) = cylJac23 c z ∧
      cylJac32 c (projH4 z) = cylJac32 c z ∧
      cylJac33 c (projH4 z) = cylJac33 c z ∧
      cylInvJac22 c (projH4 z) = cylInvJac22 c z ∧
      cylInvJac23 c (projH4 z) = cylInvJac23 c z ∧
      cylInvJac32 c (projH4 z) = cylInvJac32 c z ∧
      cylInvJac33 c (projH4 z) = cylInvJac33 c z := fun z => by
    simp [cylJac22, cylJac23, cylJac32, cylJac33, cylInvJac22, cylInvJac23, cylInvJac32,
      cylInvJac33, cylDrho, cylRho, projH4_two, projH4_three]
  have hzero_vec : ∀ z : Vec4,
      cylPullVec2 c (fun _ => 0) (fun _ => 0) z = 0 ∧
      cylPullVec3 c (fun _ => 0) (fun _ => 0) z = 0 := fun _ => by
    simp [cylPullVec2, cylPullVec3]
  have hzero_sym : ∀ z : Vec4,
      cylPullSym22 c (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 ∧
      cylPullSym23 c (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 ∧
      cylPullSym33 c (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 := fun _ => by
    simp [cylPullSym22, cylPullSym23, cylPullSym33]
  have hst2_rhs : ∀ z ∈ Wc,
      genLinStage2RHS J_C δJ_C z 0 =
        cylPullSym22 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z ∧
      genLinStage2RHS J_C δJ_C z 1 =
        cylPullSym23 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z ∧
      genLinStage2RHS J_C δJ_C z 2 =
        cylPullSym33 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z := by
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hp)
    have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 (hΔS_ne (cylToStereo4 c p) (hS_maps hp))
    obtain ⟨hR1, hL1, _⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage1
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl hS1_f hbg1 heq hp hp0
    obtain ⟨_, hdg22, hdg23, hdg33⟩ := linStage_deriv1_cylPullback_on b hb c hS hbg heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, ek0, ek1, ek2, _⟩ := hbg p hp
    obtain ⟨dΩ, _⟩ := heq p hp
    obtain ⟨jm22, jm23, jm32, jm33, _⟩ := hjac_proj z
    have hmat := halg.2.2.2 (pderiv4 1 δJ_S.g22 (cylToStereo4 c p))
      (pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) (pderiv4 1 δJ_S.g33 (cylToStereo4 c p))
      (JS_bg.k22 (cylToStereo4 c p)) (JS_bg.k23 (cylToStereo4 c p)) (JS_bg.k33 (cylToStereo4 c p))
    have hpp : projH4 p = p := projH4_idem z
    unfold genLinStage2RHS linStage2RHS linStage2Mat4
    dsimp only [tanPairA, tanPairB]
    simp only [← hJS_def, hpp, projH4_idem, show projH4 z = p from rfl]
    rw [eg22, eg23, eg33, hdg22, hdg23, hdg33, ek0, ek1, ek2, eΩ, dΩ,
        hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2, hL1.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2]
    dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33]
    rw [hmat.1, hmat.2.1, hmat.2.2]
    simp_rw [hsp_eq, ← jm22, ← jm23, ← jm32, ← jm33]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨?_, hst2_rhs, ?_, ?_, ?_, ?_⟩
  · -- Stage 1:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hp)
    have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 (hΔS_ne (cylToStereo4 c p) (hS_maps hp))
    obtain ⟨hR0, hL0, _⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage0
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl hS0_f hbg0 heq hp hp0
    obtain ⟨hdΩ, hdg22, hdg23, hdg33⟩ := linStage_deriv1_cylPullback_on b hb c hS hbg heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, _⟩ := hbg p hp
    obtain ⟨dΩ, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, _⟩ := heq z hz
    obtain ⟨_, _, _, _, jn22, jn23, jn32, jn33⟩ := hjac_proj z
    have hP_bg := halg.2.1 (JS_bg.g22 (cylToStereo4 c p)) (JS_bg.g23 (cylToStereo4 c p))
      (JS_bg.g33 (cylToStereo4 c p)) (JS_bg.b12 (cylToStereo4 c p)) (JS_bg.b13 (cylToStereo4 c p))
    have hδg_b := halg.2.1 (δJ_S.g22 (cylToStereo4 c p)) (δJ_S.g23 (cylToStereo4 c p))
      (δJ_S.g33 (cylToStereo4 c p)) (JS_bg.b12 (cylToStereo4 c p)) (JS_bg.b13 (cylToStereo4 c p))
    have htr := halg.1 (pderiv4 1 δJ_S.g22 (cylToStereo4 c p))
      (pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) (pderiv4 1 δJ_S.g33 (cylToStereo4 c p))
    have hq2_eq :
        ((pderiv4 1 (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) p -
          (J_C.g33 p * pderiv4 1 δJ_C.g22 p + J_C.g22 p * pderiv4 1 δJ_C.g33 p -
            2 * J_C.g23 p * pderiv4 1 δJ_C.g23 p) /
          (2 * (J_C.g22 p * J_C.g33 p - (J_C.g23 p) ^ 2))) *
          (-(J_C.g22 p * J_C.b12 p + J_C.g23 p * J_C.b13 p)) -
          4 * (J_C.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 J_C.toStage0) (linJetMetric4 J_C.toStage0 δJ_C) p 1 2 -
          8 * J_C.Ω₀ p * δJ_C.Ω₀ p * ricci4 (jetDoubleNullMetric4 J_C.toStage0) p 1 2) / μ_div +
        δJ_C.g22 p * J_C.b12 p + δJ_C.g23 p * J_C.b13 p =
        cylJac22 c p *
          (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (cylToStereo4 c p) -
            (JS_bg.g33 (cylToStereo4 c p) * pderiv4 1 δJ_S.g22 (cylToStereo4 c p) +
              JS_bg.g22 (cylToStereo4 c p) * pderiv4 1 δJ_S.g33 (cylToStereo4 c p) -
              2 * JS_bg.g23 (cylToStereo4 c p) * pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) /
            (2 * (JS_bg.g22 (cylToStereo4 c p) * JS_bg.g33 (cylToStereo4 c p) -
              (JS_bg.g23 (cylToStereo4 c p)) ^ 2))) *
            (-(JS_bg.g22 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
              JS_bg.g23 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p))) -
            4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (cylToStereo4 c p) 1 2 -
            8 * JS_bg.Ω₀ (cylToStereo4 c p) * δJ_S.Ω₀ (cylToStereo4 c p) *
              ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (cylToStereo4 c p) 1 2) / μ_div +
          δJ_S.g22 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
          δJ_S.g23 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p)) +
        cylJac32 c p *
          (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (cylToStereo4 c p) -
            (JS_bg.g33 (cylToStereo4 c p) * pderiv4 1 δJ_S.g22 (cylToStereo4 c p) +
              JS_bg.g22 (cylToStereo4 c p) * pderiv4 1 δJ_S.g33 (cylToStereo4 c p) -
              2 * JS_bg.g23 (cylToStereo4 c p) * pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) /
            (2 * (JS_bg.g22 (cylToStereo4 c p) * JS_bg.g33 (cylToStereo4 c p) -
              (JS_bg.g23 (cylToStereo4 c p)) ^ 2))) *
            (-(JS_bg.g23 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
              JS_bg.g33 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p))) -
            4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (cylToStereo4 c p) 1 3 -
            8 * JS_bg.Ω₀ (cylToStereo4 c p) * δJ_S.Ω₀ (cylToStereo4 c p) *
              ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (cylToStereo4 c p) 1 3) / μ_div +
          δJ_S.g23 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
          δJ_S.g33 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p)) := by
      rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg22, dg23, eΩ, dΩ,
          hR0.1, hL0.2.1]
      dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33,
        cylPullVec2, cylPullVec3]
      rw [htr, hP_bg.1]
      have hb1 := hδg_b.1; dsimp only at hb1
      linear_combination hb1
    have hq3_eq :
        ((pderiv4 1 (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) p -
          (J_C.g33 p * pderiv4 1 δJ_C.g22 p + J_C.g22 p * pderiv4 1 δJ_C.g33 p -
            2 * J_C.g23 p * pderiv4 1 δJ_C.g23 p) /
          (2 * (J_C.g22 p * J_C.g33 p - (J_C.g23 p) ^ 2))) *
          (-(J_C.g23 p * J_C.b12 p + J_C.g33 p * J_C.b13 p)) -
          4 * (J_C.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 J_C.toStage0) (linJetMetric4 J_C.toStage0 δJ_C) p 1 3 -
          8 * J_C.Ω₀ p * δJ_C.Ω₀ p * ricci4 (jetDoubleNullMetric4 J_C.toStage0) p 1 3) / μ_div +
        δJ_C.g23 p * J_C.b12 p + δJ_C.g33 p * J_C.b13 p =
        cylJac23 c p *
          (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (cylToStereo4 c p) -
            (JS_bg.g33 (cylToStereo4 c p) * pderiv4 1 δJ_S.g22 (cylToStereo4 c p) +
              JS_bg.g22 (cylToStereo4 c p) * pderiv4 1 δJ_S.g33 (cylToStereo4 c p) -
              2 * JS_bg.g23 (cylToStereo4 c p) * pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) /
            (2 * (JS_bg.g22 (cylToStereo4 c p) * JS_bg.g33 (cylToStereo4 c p) -
              (JS_bg.g23 (cylToStereo4 c p)) ^ 2))) *
            (-(JS_bg.g22 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
              JS_bg.g23 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p))) -
            4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (cylToStereo4 c p) 1 2 -
            8 * JS_bg.Ω₀ (cylToStereo4 c p) * δJ_S.Ω₀ (cylToStereo4 c p) *
              ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (cylToStereo4 c p) 1 2) / μ_div +
          δJ_S.g22 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
          δJ_S.g23 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p)) +
        cylJac33 c p *
          (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (cylToStereo4 c p) -
            (JS_bg.g33 (cylToStereo4 c p) * pderiv4 1 δJ_S.g22 (cylToStereo4 c p) +
              JS_bg.g22 (cylToStereo4 c p) * pderiv4 1 δJ_S.g33 (cylToStereo4 c p) -
              2 * JS_bg.g23 (cylToStereo4 c p) * pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) /
            (2 * (JS_bg.g22 (cylToStereo4 c p) * JS_bg.g33 (cylToStereo4 c p) -
              (JS_bg.g23 (cylToStereo4 c p)) ^ 2))) *
            (-(JS_bg.g23 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
              JS_bg.g33 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p))) -
            4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (cylToStereo4 c p) 1 3 -
            8 * JS_bg.Ω₀ (cylToStereo4 c p) * δJ_S.Ω₀ (cylToStereo4 c p) *
              ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (cylToStereo4 c p) 1 3) / μ_div +
          δJ_S.g23 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
          δJ_S.g33 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p)) := by
      rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg23, dg33, eΩ, dΩ,
          hR0.2.1, hL0.2.2.1]
      dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33,
        cylPullVec2, cylPullVec3]
      rw [htr, hP_bg.2]
      have hb2 := hδg_b.2; dsimp only at hb2
      linear_combination hb2
    refine ⟨dzΩ, dz22, dz23, dz33, ?_, ?_,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · unfold genLinStage1Step linStage1Step cylPullbackJetData4 cylPullVec2
      dsimp only
      simp only [← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn22, ← jn23, hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).1
    · unfold genLinStage1Step linStage1Step cylPullbackJetData4 cylPullVec3
      dsimp only
      simp only [← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn32, ← jn33, hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).2
  · -- Stage 2 step:
    intro z hz
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, _⟩ := heq z hz
    obtain ⟨r0, r1, r2⟩ := hst2_rhs z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, ?_, ?_, ?_, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · dsimp [genLinStage2Step, linStage2Step, cylPullbackJetData4]; rw [r0]; dsimp only [cylPullSym22]; ring
    · dsimp [genLinStage2Step, linStage2Step, cylPullbackJetData4]; rw [r1]; dsimp only [cylPullSym23]; ring
    · dsimp [genLinStage2Step, linStage2Step, cylPullbackJetData4]; rw [r2]; dsimp only [cylPullSym33]; ring
  · -- Stage 3 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨_, hL2, _⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage2
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl hS2_f hbg2 heq hp hp0
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk22, dzk23, dzk33, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk22, dzk23, dzk33, ?_,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    dsimp [genLinStage3Step, linStage3Step, cylPullbackJetData4]
    simp only [← hJS_def, show projH4 z = p from rfl, hsp_eq, zero_mul]
    rw [hL2.1]
  · -- Stage 4 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hp)
    have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 (hΔS_ne (cylToStereo4 c p) (hS_maps hp))
    obtain ⟨_, hL3, _⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage3
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl hS3_f hbg3 heq hp hp0
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, eb22, eb23, _⟩ := hbg p hp
    obtain ⟨_, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk22, dzk23, dzk33, dzw1, _⟩ := heq z hz
    obtain ⟨_, _, _, _, jn22, jn23, jn32, jn33⟩ := hjac_proj z
    have hδg_b2 := halg.2.1 (δJ_S.g22 (cylToStereo4 c p)) (δJ_S.g23 (cylToStereo4 c p))
      (δJ_S.g33 (cylToStereo4 c p)) (JS_bg.b22 (cylToStereo4 c p)) (JS_bg.b23 (cylToStereo4 c p))
    have hq2_4 :
        4 * (J_C.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 J_C.toStage3) (linJetMetric4 J_C.toStage3 δJ_C) p 0 2 +
          δJ_C.g22 p * J_C.b22 p + δJ_C.g23 p * J_C.b23 p =
        cylJac22 c p *
          (4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (cylToStereo4 c p) 0 2 +
            δJ_S.g22 (cylToStereo4 c p) * JS_bg.b22 (cylToStereo4 c p) +
            δJ_S.g23 (cylToStereo4 c p) * JS_bg.b23 (cylToStereo4 c p)) +
        cylJac32 c p *
          (4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (cylToStereo4 c p) 0 3 +
            δJ_S.g23 (cylToStereo4 c p) * JS_bg.b22 (cylToStereo4 c p) +
            δJ_S.g33 (cylToStereo4 c p) * JS_bg.b23 (cylToStereo4 c p)) := by
      rw [eΩ, hL3.2.2.2.1, dg22, dg23, eb22, eb23]
      dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullVec2, cylPullVec3]
      have hb1 := hδg_b2.1; dsimp only at hb1
      linear_combination hb1
    have hq3_4 :
        4 * (J_C.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 J_C.toStage3) (linJetMetric4 J_C.toStage3 δJ_C) p 0 3 +
          δJ_C.g23 p * J_C.b22 p + δJ_C.g33 p * J_C.b23 p =
        cylJac23 c p *
          (4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (cylToStereo4 c p) 0 2 +
            δJ_S.g22 (cylToStereo4 c p) * JS_bg.b22 (cylToStereo4 c p) +
            δJ_S.g23 (cylToStereo4 c p) * JS_bg.b23 (cylToStereo4 c p)) +
        cylJac33 c p *
          (4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (cylToStereo4 c p) 0 3 +
            δJ_S.g23 (cylToStereo4 c p) * JS_bg.b22 (cylToStereo4 c p) +
            δJ_S.g33 (cylToStereo4 c p) * JS_bg.b23 (cylToStereo4 c p)) := by
      rw [eΩ, hL3.2.2.2.2.1, dg23, dg33, eb22, eb23]
      dsimp only [cylPullbackJetData4, cylPullSym23, cylPullSym33, cylPullVec2, cylPullVec3]
      have hb2 := hδg_b2.2; dsimp only at hb2
      linear_combination hb2
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk22, dzk23, dzk33, dzw1, ?_, ?_,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · unfold genLinStage4Step linStage4Step cylPullbackJetData4 cylPullVec2
      dsimp only
      simp only [← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn22, ← jn23, hq2_4, hq3_4, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).1
    · unfold genLinStage4Step linStage4Step cylPullbackJetData4 cylPullVec3
      dsimp only
      simp only [← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn32, ← jn33, hq2_4, hq3_4, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).2
  · -- Stage 5 RHS:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hp)
    have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 (hΔS_ne (cylToStereo4 c p) (hS_maps hp))
    obtain ⟨_, _, hD4⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage4
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl hS4_f hbg4 heq hp hp0
    obtain ⟨_, hdg22, hdg23, hdg33⟩ := linStage_deriv1_cylPullback_on b hb c hS hbg heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, _, _, eh0, eh1, eh2⟩ := hbg p hp
    obtain ⟨jm22, jm23, jm32, jm33, _⟩ := hjac_proj z
    have hmat := halg.2.2.2 (pderiv4 1 δJ_S.g22 (cylToStereo4 c p))
      (pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) (pderiv4 1 δJ_S.g33 (cylToStereo4 c p))
      (JS_bg.h22 (cylToStereo4 c p)) (JS_bg.h23 (cylToStereo4 c p)) (JS_bg.h33 (cylToStereo4 c p))
    have hpp : projH4 p = p := projH4_idem z
    unfold genLinStage5SymRHS linStage5SymRHS linStage2Mat4
    dsimp only [tanPairA, tanPairB]
    simp only [← hJS_def, hpp, projH4_idem, show projH4 z = p from rfl]
    rw [eg22, eg23, eg33, hdg22, hdg23, hdg33, eh0, eh1, eh2, eΩ, hD4.1, hD4.2.1, hD4.2.2]
    dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33]
    rw [hmat.1, hmat.2.1, hmat.2.2]
    simp_rw [hsp_eq, ← jm22, ← jm23, ← jm32, ← jm33]
    exact ⟨by ring, by ring, by ring⟩

end TruthMines.SubextremalKerrHorizonGluing
