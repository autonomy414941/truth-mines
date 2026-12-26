module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CylindricalCovariance

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! #### 6B.2. Explicit 1D Cylindrical Background Jet, Chart-Independent Pullback, and North–South Gluing -/

/-- Explicit 1D rational Stage-0..5 profiles of the stationary unit-mass subextremal Kerr horizon
collar jet in cylindrical `(z = cos θ)` coordinates at `v = 1` (`E = 1`). -/
def cylKerrG22_1D (b z : ℝ) : ℝ :=
  4 * (1 + b ^ 2 * z ^ 2) / ((1 + b ^ 2) ^ 2 * (1 - z ^ 2))

def cylKerrG33_1D (b z : ℝ) : ℝ :=
  4 * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2)

def cylKerrB12_1D (b z : ℝ) : ℝ :=
  -b ^ 2 * (1 + b ^ 2) ^ 2 * z * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2) ^ 2

def cylKerrB13_1D (b z : ℝ) : ℝ :=
  -b * ((b ^ 4 - b ^ 2) * z ^ 2 - b ^ 2 - 3) / (2 * (1 + b ^ 2 * z ^ 2))

def cylKerrK22_1D (b z : ℝ) : ℝ :=
  -8 / ((1 - z ^ 2) * (1 + b ^ 2 * z ^ 2))

def cylKerrK23_1D (b z : ℝ) : ℝ :=
  -8 * b ^ 3 * z * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2) ^ 2

def cylKerrK33_1D (b z : ℝ) : ℝ :=
  4 * (1 - z ^ 2) *
    ((b ^ 6 - b ^ 4) * z ^ 4 + (-b ^ 6 - 2 * b ^ 4 - 5 * b ^ 2) * z ^ 2 + (b ^ 4 + b ^ 2 - 2)) /
    (1 + b ^ 2 * z ^ 2) ^ 3

def cylKerrW1_1D (b z : ℝ) : ℝ :=
  (3 * b ^ 10 * z ^ 6 - 3 * b ^ 10 * z ^ 4 - 6 * b ^ 8 * z ^ 6 + 12 * b ^ 8 * z ^ 4 -
    18 * b ^ 8 * z ^ 2 + 3 * b ^ 6 * z ^ 6 + 9 * b ^ 6 * z ^ 4 - 45 * b ^ 6 * z ^ 2 + b ^ 6 +
    30 * b ^ 4 * z ^ 4 - 48 * b ^ 4 * z ^ 2 - 6 * b ^ 4 + 15 * b ^ 2 * z ^ 2 - 15 * b ^ 2 + 4) /
  (16 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 3)

def cylKerrB22_1D (b z : ℝ) : ℝ :=
  b ^ 2 * z * (1 + b ^ 2) ^ 2 * (z ^ 2 - 1) *
    (3 * b ^ 10 * z ^ 6 - 3 * b ^ 10 * z ^ 4 - 6 * b ^ 8 * z ^ 6 + 12 * b ^ 8 * z ^ 4 -
      30 * b ^ 8 * z ^ 2 + 3 * b ^ 6 * z ^ 6 + 9 * b ^ 6 * z ^ 4 - 81 * b ^ 6 * z ^ 2 +
      5 * b ^ 6 + 30 * b ^ 4 * z ^ 4 - 84 * b ^ 4 * z ^ 2 + 6 * b ^ 4 +
      3 * b ^ 2 * z ^ 2 - 3 * b ^ 2 + 8) /
  (4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5)

def cylKerrB23_1D (b z : ℝ) : ℝ :=
  -b *
    (3 * b ^ 14 * z ^ 8 - 3 * b ^ 14 * z ^ 6 - 9 * b ^ 12 * z ^ 8 + 12 * b ^ 12 * z ^ 6 -
      21 * b ^ 12 * z ^ 4 + 9 * b ^ 10 * z ^ 8 - 6 * b ^ 10 * z ^ 6 - 30 * b ^ 10 * z ^ 4 -
      b ^ 10 * z ^ 2 - 3 * b ^ 8 * z ^ 8 + 36 * b ^ 8 * z ^ 6 - 12 * b ^ 8 * z ^ 4 +
      28 * b ^ 8 * z ^ 2 + b ^ 8 - 39 * b ^ 6 * z ^ 6 + 54 * b ^ 6 * z ^ 4 +
      102 * b ^ 6 * z ^ 2 + 3 * b ^ 6 - 87 * b ^ 4 * z ^ 4 + 116 * b ^ 4 * z ^ 2 +
      21 * b ^ 4 - 53 * b ^ 2 * z ^ 2 + 25 * b ^ 2 - 18) /
  (8 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4)

def cylKerrH22_1D (b z : ℝ) : ℝ :=
  2 *
    (b ^ 10 * z ^ 8 - 5 * b ^ 10 * z ^ 6 + 4 * b ^ 10 * z ^ 4 - b ^ 8 * z ^ 8 - 4 * b ^ 8 * z ^ 2 +
      5 * b ^ 6 * z ^ 6 + 2 * b ^ 6 * z ^ 4 - 21 * b ^ 6 * z ^ 2 + 18 * b ^ 4 * z ^ 4 -
      28 * b ^ 4 * z ^ 2 - 2 * b ^ 4 + 5 * b ^ 2 * z ^ 2 - 7 * b ^ 2 + 1) /
  (unitKerrKappa b * (z ^ 2 - 1) * (1 + b ^ 2 * z ^ 2) ^ 4)

def cylKerrH23_1D (b z : ℝ) : ℝ :=
  b ^ 3 * z * (z ^ 2 - 1) *
    (2 * b ^ 10 * z ^ 6 + b ^ 10 * z ^ 4 - 4 * b ^ 8 * z ^ 6 + 15 * b ^ 8 * z ^ 4 -
      22 * b ^ 8 * z ^ 2 + 2 * b ^ 6 * z ^ 6 + 11 * b ^ 6 * z ^ 4 - 48 * b ^ 6 * z ^ 2 -
      7 * b ^ 6 + 21 * b ^ 4 * z ^ 4 - 38 * b ^ 4 * z ^ 2 - 13 * b ^ 4 +
      12 * b ^ 2 * z ^ 2 - 5 * b ^ 2 + 9) /
  (unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5)

def cylKerrH33_1D (b z : ℝ) : ℝ :=
  -(z ^ 2 - 1) *
    (b ^ 16 * z ^ 10 - 2 * b ^ 16 * z ^ 8 + b ^ 16 * z ^ 6 - 3 * b ^ 14 * z ^ 10 +
      5 * b ^ 14 * z ^ 8 - 17 * b ^ 14 * z ^ 6 + 15 * b ^ 14 * z ^ 4 + 3 * b ^ 12 * z ^ 10 -
      3 * b ^ 12 * z ^ 8 - 44 * b ^ 12 * z ^ 6 + 59 * b ^ 12 * z ^ 4 - 5 * b ^ 12 * z ^ 2 -
      b ^ 10 * z ^ 10 + 15 * b ^ 10 * z ^ 8 - 64 * b ^ 10 * z ^ 6 + 116 * b ^ 10 * z ^ 4 -
      15 * b ^ 10 * z ^ 2 - 3 * b ^ 10 - 15 * b ^ 8 * z ^ 8 - 13 * b ^ 8 * z ^ 6 +
      132 * b ^ 8 * z ^ 4 - 5 * b ^ 8 * z ^ 2 - 9 * b ^ 8 - 55 * b ^ 6 * z ^ 6 +
      101 * b ^ 6 * z ^ 4 + 43 * b ^ 6 * z ^ 2 - 9 * b ^ 6 - 39 * b ^ 4 * z ^ 4 +
      62 * b ^ 4 * z ^ 2 + 7 * b ^ 4 - 16 * b ^ 2 * z ^ 2 + 16 * b ^ 2 - 2) /
  (unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 6)

/-- Chart-independent 1D stationary cylindrical background jet `cylUnitKerrVacJet b` on `cylBand4`,
whose 15 Stage-0..5 fields agree with `cylPullbackJetData4 c (unitKerrVacJet b hb c)` on
`cylSlab4 c` for both `c = true` and `c = false`. -/
def cylUnitKerrVacJet (b : ℝ) : DoubleNullJetData4 where
  Ω₀   := fun w => kerrExpWeight b (1 / 2) w
  g22  := fun w => cylKerrG22_1D b (w 2)
  g23  := fun _ => 0
  g33  := fun w => cylKerrG33_1D b (w 2)
  b12  := fun w => kerrExpWeight b 1 w * cylKerrB12_1D b (w 2)
  b13  := fun w => kerrExpWeight b 1 w * cylKerrB13_1D b (w 2)
  k22  := fun w => kerrExpWeight b 1 w * cylKerrK22_1D b (w 2)
  k23  := fun w => kerrExpWeight b 1 w * cylKerrK23_1D b (w 2)
  k33  := fun w => kerrExpWeight b 1 w * cylKerrK33_1D b (w 2)
  w1   := fun w => kerrExpWeight b 1 w * cylKerrW1_1D b (w 2)
  b22  := fun w => kerrExpWeight b 2 w * cylKerrB22_1D b (w 2)
  b23  := fun w => kerrExpWeight b 2 w * cylKerrB23_1D b (w 2)
  h22  := fun w => kerrExpWeight b 2 w * cylKerrH22_1D b (w 2)
  h23  := fun w => kerrExpWeight b 2 w * cylKerrH23_1D b (w 2)
  h33  := fun w => kerrExpWeight b 2 w * cylKerrH33_1D b (w 2)
  w2   := fun _ => 0
  b32  := fun _ => 0
  b33  := fun _ => 0
  tau3 := fun _ => 0

/-- Stage-0 agreement (`Ω₀, g22, g23, g33`) between `cylUnitKerrVacJet b` and
`cylPullbackJetData4 c (unitKerrVacJet b hb c)` across all of `cylBand4 = {|x 2| < 1}`. -/
lemma cylPullback_unitKerrVacJet_stage0_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {x : Vec4} (hx : |x 2| < 1) :
    let J_C := cylUnitKerrVacJet b
    let J_P := cylPullbackJetData4 c (unitKerrVacJet b hb c)
    J_C.Ω₀ x = J_P.Ω₀ x ∧ J_C.g22 x = J_P.g22 x ∧
    J_C.g23 x = J_P.g23 x ∧ J_C.g33 x = J_P.g33 x := by
  intro J_C J_P
  have hlt := abs_lt.mp hx
  have h1mz2_pos : 0 < 1 - (x 2) ^ 2 := by nlinarith [hlt.1, hlt.2]
  have h1mz2_ne : 1 - (x 2) ^ 2 ≠ 0 := h1mz2_pos.ne'
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * (x 2) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b * x 2)]
  have h1m_ne : 1 - x 2 ≠ 0 := by linarith [hlt.2]
  have h1p_ne' : 1 + x 2 ≠ 0 := by linarith [hlt.1]
  obtain ⟨_, hρ_ne, hdr_ne, h1py_pos⟩ := cylRho_pos_and_drho_ne c hx
  have h1py_ne : 1 + poleSign c * x 2 ≠ 0 := h1py_pos.ne'
  have h1my_pos : 0 < 1 - poleSign c * x 2 := by cases c <;> simp [poleSign] <;> linarith
  have hq_nonneg : 0 ≤ (1 - poleSign c * x 2) / (1 + poleSign c * x 2) :=
    le_of_lt (div_pos h1my_pos h1py_pos)
  set ρ := cylRho c (x 2)
  set dρ := cylDrho c (x 2)
  have hρ_sq : ρ ^ 2 = (1 - poleSign c * x 2) / (1 + poleSign c * x 2) := Real.sq_sqrt hq_nonneg
  have hdρ_sq : dρ ^ 2 = 1 / ((1 + poleSign c * x 2) ^ 3 * (1 - poleSign c * x 2)) := by
    dsimp [dρ, cylDrho]
    have hε2 : (poleSign c) ^ 2 = 1 := poleSign_sq c
    have h1my_ne : 1 - poleSign c * x 2 ≠ 0 := h1my_pos.ne'
    rw [div_pow, mul_pow, neg_sq, hε2, hρ_sq]
    field_simp [h1py_ne, h1my_ne]
  let sx := cylToStereo4 c x
  let q : Pt2 := (sx 2, sx 3)
  have hcs : Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 3)
  have hsx2 : sx 2 = ρ * Real.cos (x 3) := rfl
  have hsx3 : sx 3 = ρ * Real.sin (x 3) := rfl
  have hnorm_q : normSq2 q = ρ ^ 2 := by
    dsimp [q, normSq2]
    rw [hsx2, hsx3]
    linear_combination (ρ ^ 2) * hcs
  have h1p_q : 1 + normSq2 q = 2 / (1 + poleSign c * x 2) := by
    rw [hnorm_q, hρ_sq]; field_simp [h1py_ne]; ring
  have h1m_q : 1 - normSq2 q = 2 * poleSign c * x 2 / (1 + poleSign c * x 2) := by
    rw [hnorm_q, hρ_sq]; field_simp [h1py_ne]; ring
  have hε2 : (poleSign c) ^ 2 = 1 := poleSign_sq c
  have hW_q : unitKerrW b q = 1 + b ^ 2 * (x 2) ^ 2 := by
    unfold unitKerrW
    rw [h1m_q, h1p_q]
    cases c <;>
      (simp only [poleSign, eq_self, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
         sub_neg_eq_add, ← sub_eq_add_neg]
       field_simp [h1m_ne, h1p_ne']
       try ring)
  have hW_ne : unitKerrW b q ≠ 0 := by rw [hW_q]; exact hSig_ne
  have h1p_ne : 1 + normSq2 q ≠ 0 := one_add_normSq2_ne_zero q
  have hcg_sx := unitKerrSlice_collarG_eq b (le_of_lt hb) c sx
  dsimp only at hcg_sx
  obtain ⟨hg22_s, hg23_s, hg33_s⟩ := hcg_sx
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, unitKerrVacJet,
      doubleNullCubicCollarJet4, collarOmega0, kerrExpWeight]
    rw [kerrSurfaceGravity_unit_eq (le_of_lt hb), projH4_one]
    simp [cylToStereo4]
  · dsimp only [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym22,
      unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [hg22_s, hg23_s, hg33_s]
    have hrad : cylJac22 c x * sx 2 + cylJac32 c x * sx 3 = dρ * ρ := by
      rw [hsx2, hsx3]
      dsimp [cylJac22, cylJac32, dρ]
      linear_combination (dρ * ρ) * hcs
    have hjsq : (cylJac22 c x) ^ 2 + (cylJac32 c x) ^ 2 = dρ ^ 2 := by
      dsimp [cylJac22, cylJac32, dρ]
      linear_combination (dρ ^ 2) * hcs
    have hcomb :
        (cylJac22 c x) ^ 2 * (unitKerrHorA0 b q - unitKerrHorB0 b q * (sx 2) ^ 2) +
        2 * cylJac22 c x * cylJac32 c x * (-unitKerrHorB0 b q * sx 2 * sx 3) +
        (cylJac32 c x) ^ 2 * (unitKerrHorA0 b q - unitKerrHorB0 b q * (sx 3) ^ 2) =
        dρ ^ 2 * unitKerrHorA0 b q - (dρ ^ 2 * ρ ^ 2) * unitKerrHorB0 b q := by
      linear_combination (unitKerrHorA0 b q) * hjsq -
        (unitKerrHorB0 b q * (cylJac22 c x * sx 2 + cylJac32 c x * sx 3 + dρ * ρ)) * hrad
    change cylKerrG22_1D b (x 2) =
      (cylJac22 c x) ^ 2 * unitKerrHorG22 b q +
      2 * cylJac22 c x * cylJac32 c x * unitKerrHorG23 b q +
      (cylJac32 c x) ^ 2 * unitKerrHorG33 b q
    unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
    change cylKerrG22_1D b (x 2) = _
    rw [hcomb]
    unfold cylKerrG22_1D unitKerrHorA0 unitKerrHorB0
    rw [hW_q, h1p_q, hdρ_sq, hρ_sq, hnorm_q, hρ_sq]
    have h1mz_fac : 1 - (x 2) ^ 2 = (1 - x 2) * (1 + x 2) := by ring
    rw [h1mz_fac]
    cases c <;>
      (simp only [poleSign, eq_self, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
         sub_neg_eq_add, ← sub_eq_add_neg]
       field_simp [hb2_ne, hSig_ne, h1m_ne, h1p_ne']
       try ring)
  · dsimp only [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym23,
      unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [hg22_s, hg23_s, hg33_s]
    have horth : cylJac22 c x * cylJac23 c x + cylJac32 c x * cylJac33 c x = 0 := by
      dsimp [cylJac22, cylJac23, cylJac32, cylJac33]; ring
    have htan : cylJac23 c x * sx 2 + cylJac33 c x * sx 3 = 0 := by
      rw [hsx2, hsx3]; dsimp [cylJac23, cylJac33, ρ]; ring
    change (0 : ℝ) =
      cylJac22 c x * cylJac23 c x * unitKerrHorG22 b q +
      (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * unitKerrHorG23 b q +
      cylJac32 c x * cylJac33 c x * unitKerrHorG33 b q
    unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
    linear_combination -(unitKerrHorA0 b q) * horth +
      (unitKerrHorB0 b q * (cylJac22 c x * sx 2 + cylJac32 c x * sx 3)) * htan
  · dsimp only [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym33,
      unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [hg22_s, hg23_s, hg33_s]
    have htan : cylJac23 c x * sx 2 + cylJac33 c x * sx 3 = 0 := by
      rw [hsx2, hsx3]; dsimp [cylJac23, cylJac33, ρ]; ring
    have hjsq : (cylJac23 c x) ^ 2 + (cylJac33 c x) ^ 2 = ρ ^ 2 := by
      dsimp [cylJac23, cylJac33, ρ]
      linear_combination (ρ ^ 2) * hcs
    change cylKerrG33_1D b (x 2) =
      (cylJac23 c x) ^ 2 * unitKerrHorG22 b q +
      2 * cylJac23 c x * cylJac33 c x * unitKerrHorG23 b q +
      (cylJac33 c x) ^ 2 * unitKerrHorG33 b q
    unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
    have hcomb :
        (cylJac23 c x) ^ 2 * (unitKerrHorA0 b q - unitKerrHorB0 b q * (sx 2) ^ 2) +
        2 * cylJac23 c x * cylJac33 c x * (-unitKerrHorB0 b q * sx 2 * sx 3) +
        (cylJac33 c x) ^ 2 * (unitKerrHorA0 b q - unitKerrHorB0 b q * (sx 3) ^ 2) =
        ρ ^ 2 * unitKerrHorA0 b q := by
      linear_combination (unitKerrHorA0 b q) * hjsq -
        (unitKerrHorB0 b q * (cylJac23 c x * sx 2 + cylJac33 c x * sx 3)) * htan
    change cylKerrG33_1D b (x 2) = _
    rw [hcomb]
    unfold cylKerrG33_1D unitKerrHorA0
    rw [hW_q, h1p_q, hρ_sq]
    cases c <;>
      (simp only [poleSign, eq_self, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
         sub_neg_eq_add, ← sub_eq_add_neg]
       field_simp [hSig_ne, h1m_ne, h1p_ne']
       try ring)

/-- Cylindrical horizon slice embedding `Φ_{0,cyl}(u, v, z, φ) = (v, r_+(b), z, φ + Ω_ℋ(b)(v - 1))`. -/
def cylPhi0 (b : ℝ) (w : Vec4) : Vec4 :=
  mkVec4 (w 1) (unitKerrRPlus b) (w 2) (w 3 + unitKerrOmH b * (w 1 - 1))

/-- 1D cylindrical ingoing null normal profile at `v = 1` (`E = 1`). -/
def cylPhi1_1D (b z : ℝ) : Vec4 :=
  mkVec4
    (-b ^ 2 * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2))
    (-2 * (1 + b ^ 2) / (1 + b ^ 2 * z ^ 2))
    0
    (-b * (b ^ 2 * z ^ 2 + b ^ 2 + 2) / (2 * (1 + b ^ 2 * z ^ 2)))

def cylPhi1 (b : ℝ) (w : Vec4) : Vec4 :=
  kerrExpWeight b 1 w • cylPhi1_1D b (w 2)

def cylPhiDeg1 (b : ℝ) (w : Vec4) : Vec4 :=
  cylPhi0 b (projH4 w) + (w 0) • cylPhi1 b (projH4 w)

lemma cylToStereo4_cylPhi0 (b : ℝ) (hb : |b| ≤ 1) (c : Bool) (w : Vec4) :
    cylToStereo4 c (cylPhi0 b w) =
      horizonSlicePhi0 1 (unitKerrSpin b) 1 (cylToStereo4 c w) := by
  have hrP := (kerrOuterHorizonRadius_unit_eq hb).symm
  have hOm := (kerrHorizonAngularVelocity_unit_eq hb).symm
  have harg : w 3 + unitKerrOmH b * (w 1 - 1) =
      w 3 + (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (w 1 - 1)) := by rw [hOm]
  ext i
  fin_cases i
  · simp [cylToStereo4, cylPhi0, horizonSlicePhi0]
  · simp [cylToStereo4, cylPhi0, horizonSlicePhi0, hrP]
  · dsimp only [cylToStereo4, cylPhi0, horizonSlicePhi0]
    simp only [Fin.reduceFinMk, mkVec4_one, mkVec4_two, mkVec4_three, harg, Real.cos_add]
    ring
  · dsimp only [cylToStereo4, cylPhi0, horizonSlicePhi0]
    simp only [Fin.reduceFinMk, mkVec4_one, mkVec4_two, mkVec4_three, harg, Real.sin_add]
    ring

lemma contDiffOn_cylPhiDeg1 {n : WithTop ℕ∞} (b : ℝ) :
    ContDiffOn ℝ n (cylPhiDeg1 b) cylBand4 := by
  have hden_ne : ∀ x ∈ cylBand4, 1 + b ^ 2 * (x 2) ^ 2 ≠ 0 :=
    fun x _ => by nlinarith [sq_nonneg (b * x 2)]
  have hden2_ne : ∀ x ∈ cylBand4, 2 * (1 + b ^ 2 * (x 2) ^ 2) ≠ 0 :=
    fun x hx => mul_ne_zero two_ne_zero (hden_ne x hx)
  have hc0 := contDiffOn_coord4 (n := n) 0 cylBand4
  have hc1 := contDiffOn_coord4 (n := n) 1 cylBand4
  have hc2 := contDiffOn_coord4 (n := n) 2 cylBand4
  have hc3 := contDiffOn_coord4 (n := n) 3 cylBand4
  have hden : ContDiffOn ℝ n (fun x : Vec4 => 1 + b ^ 2 * (x 2) ^ 2) cylBand4 :=
    contDiffOn_const.add (contDiffOn_const.mul (hc2.pow 2))
  have hE : ContDiffOn ℝ n (kerrExpWeight b 1) cylBand4 :=
    Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (hc1.sub contDiffOn_const))
  have hΦ0 : ContDiffOn ℝ n (fun x : Vec4 => cylPhi0 b (projH4 x)) cylBand4 := by
    have hfn : (fun x : Vec4 => cylPhi0 b (projH4 x)) = fun x : Vec4 =>
        (x 1) • basisVec4 0 + (unitKerrRPlus b) • basisVec4 1 + (x 2) • basisVec4 2 +
          (x 3 + unitKerrOmH b * (x 1 - 1)) • basisVec4 3 := by
      ext x i
      fin_cases i <;>
        simp [cylPhi0, projH4_one, projH4_two, projH4_three, mkVec4, basisVec4_apply]
    rw [hfn]
    exact (((hc1.smul contDiffOn_const).add contDiffOn_const).add (hc2.smul contDiffOn_const)).add
      ((hc3.add (contDiffOn_const.mul (hc1.sub contDiffOn_const))).smul contDiffOn_const)
  have hΦ1 : ContDiffOn ℝ n (fun x : Vec4 => cylPhi1 b (projH4 x)) cylBand4 := by
    have hp0 : ContDiffOn ℝ n
        (fun x : Vec4 => -b ^ 2 * (1 - (x 2) ^ 2) / (1 + b ^ 2 * (x 2) ^ 2)) cylBand4 :=
      (contDiffOn_const.mul (contDiffOn_const.sub (hc2.pow 2))).div hden hden_ne
    have hp1 : ContDiffOn ℝ n
        (fun x : Vec4 => -2 * (1 + b ^ 2) / (1 + b ^ 2 * (x 2) ^ 2)) cylBand4 :=
      contDiffOn_const.div hden hden_ne
    have hp3 : ContDiffOn ℝ n
        (fun x : Vec4 => -b * (b ^ 2 * (x 2) ^ 2 + b ^ 2 + 2) /
          (2 * (1 + b ^ 2 * (x 2) ^ 2))) cylBand4 :=
      (contDiffOn_const.mul (((contDiffOn_const.mul (hc2.pow 2)).add contDiffOn_const).add
        contDiffOn_const)).div (contDiffOn_const.mul hden) hden2_ne
    have hfn : (fun x : Vec4 => cylPhi1 b (projH4 x)) = fun x : Vec4 =>
        kerrExpWeight b 1 x •
          (((-b ^ 2 * (1 - (x 2) ^ 2) / (1 + b ^ 2 * (x 2) ^ 2)) • basisVec4 0 +
            (-2 * (1 + b ^ 2) / (1 + b ^ 2 * (x 2) ^ 2)) • basisVec4 1) +
           (-b * (b ^ 2 * (x 2) ^ 2 + b ^ 2 + 2) / (2 * (1 + b ^ 2 * (x 2) ^ 2))) • basisVec4 3) := by
      ext x i
      fin_cases i <;>
        simp [cylPhi1, cylPhi1_1D, kerrExpWeight_projH4, projH4_two, mkVec4, basisVec4_apply]
    rw [hfn]
    exact hE.smul (((hp0.smul contDiffOn_const).add (hp1.smul contDiffOn_const)).add
      (hp3.smul contDiffOn_const))
  exact hΦ0.add (hc0.smul hΦ1)

/-- `D(cylToStereo4 c)(cylPhi0 b p) *ᵥ cylPhi1 b p` coincides with the stereographic ingoing
null normal `nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c p)` for every `p ∈ cylBand4`
with `p 0 = 0`. -/
lemma fderiv_cylToStereo4_cylPhi1_eq_nullSlicePhi1 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : |p 2| < 1) (hp0 : p 0 = 0) :
    let g_K := kerrIngoingPolarMetric4 c 1 (unitKerrSpin b)
    let Φ₀ := horizonSlicePhi0 1 (unitKerrSpin b) 1
    let κ := kerrSurfaceGravity 1 (unitKerrSpin b)
    fderiv ℝ (cylToStereo4 c) (cylPhi0 b p) (cylPhi1 b p) =
      nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c p) := by
  intro g_K Φ₀ κ
  set q := cylPhi0 b p
  set sp := cylToStereo4 c p
  have hsp0 : sp 0 = 0 := by simp [sp, cylToStereo4, hp0]
  have hsp_proj : projH4 sp = sp := projH4_eq_self hsp0
  have hq_band : |q 2| < 1 := by simpa [q, cylPhi0] using hp
  have hd_q : DifferentiableAt ℝ (cylToStereo4 c) q :=
    ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
      (isOpen_cylBand4.mem_nhds hq_band)).differentiableAt one_ne_zero
  have hΦ0_eq : cylToStereo4 c q = Φ₀ sp := cylToStereo4_cylPhi0 b (le_of_lt hb) c p
  have hpb_q : pullbackSym2_4 (cylToStereo4 c) g_K q =
      kerrIngoingCylMetric4 1 (unitKerrSpin b) q :=
    pullback_cylToStereo4_eq c (kerrIngoingPolarData4 1 (unitKerrSpin b)) hq_band
  have hbilin : ∀ u v : Vec4,
      slicePair4 g_K Φ₀ sp (fderiv ℝ (cylToStereo4 c) q u) (fderiv ℝ (cylToStereo4 c) q v) =
        bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) u v := by
    intro u v
    unfold slicePair4
    rw [hsp_proj, ← hΦ0_eq]
    exact pullbackSym2_4_to_bilinForm4 hd_q hpb_q u v
  have hfderiv_vec : ∀ u : Vec4, ∀ α : Fin 4,
      (fderiv ℝ (cylToStereo4 c) q u) α = ∑ μ : Fin 4, u μ * jacobianMat4 (cylToStereo4 c) q α μ := by
    intro u α
    have hcoord : HasFDerivAt (fun z => (cylToStereo4 c z) α)
        ((coordCLM4 α).comp (fderiv ℝ (cylToStereo4 c) q)) q :=
      (coordCLM4 α).hasFDerivAt.comp q hd_q.hasFDerivAt
    change ((coordCLM4 α).comp (fderiv ℝ (cylToStereo4 c) q)) u = _
    rw [← hcoord.fderiv, fderiv_apply_eq_sum_pderiv4]; rfl
  obtain ⟨hV1_eq, hV2_eq, hV3_eq⟩ := sliceTangentVec4_horizonSlicePhi0 1 (unitKerrSpin b) 1 sp
  dsimp only at hV1_eq hV2_eq hV3_eq
  rw [hsp_proj] at hV1_eq
  set V₁ := sliceTangentVec4 Φ₀ 1 sp
  set V₂ := sliceTangentVec4 Φ₀ 2 sp
  set V₃ := sliceTangentVec4 Φ₀ 3 sp
  have hjac_q : jacobianMat4 (cylToStereo4 c) q =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylDrho c (q 2) * Real.cos (q 3), -cylRho c (q 2) * Real.sin (q 3);
         0, 0, cylDrho c (q 2) * Real.sin (q 3),  cylRho c (q 2) * Real.cos (q 3)] := by
    simpa [cylDrho, cylRho] using jacobianMat4_cylToStereo4 c hq_band
  -- Express `V₁, V₂, V₃` as images under `fderiv ℝ (cylToStereo4 c) q`:
  have hOm : kerrHorizonAngularVelocity 1 (unitKerrSpin b) = unitKerrOmH b :=
    kerrHorizonAngularVelocity_unit_eq (le_of_lt hb)
  have hsp1 : sp 1 = p 1 := by simp [sp, cylToStereo4]
  let ξ_cyl : Vec4 := mkVec4 1 0 0 (unitKerrOmH b)
  have hV1_im : fderiv ℝ (cylToStereo4 c) q ξ_cyl = V₁ := by
    dsimp only [Φ₀] at hΦ0_eq
    rw [hV1_eq, ← hΦ0_eq]
    ext α
    rw [hfderiv_vec ξ_cyl α, hjac_q]
    fin_cases α <;>
      simp [ξ_cyl, horizonKillingPolarVec4, hOm, cylToStereo4, cylRho, Fin.sum_univ_four]
  obtain ⟨_, hρ_ne, hdr_ne, _⟩ := cylRho_pos_and_drho_ne c hq_band
  let u2_cyl : Vec4 :=
    (Real.cos (p 3) / cylDrho c (q 2)) • basisVec4 2 +
      (-Real.sin (p 3) / cylRho c (q 2)) • basisVec4 3
  let u3_cyl : Vec4 :=
    (Real.sin (p 3) / cylDrho c (q 2)) • basisVec4 2 +
      (Real.cos (p 3) / cylRho c (q 2)) • basisVec4 3
  have hV2_im : fderiv ℝ (cylToStereo4 c) q u2_cyl = V₂ := by
    rw [hV2_eq, hsp1]
    ext α
    rw [hfderiv_vec u2_cyl α, hjac_q]
    have hq3 : q 3 = p 3 + kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1) := by
      simp [q, cylPhi0, hOm]
    fin_cases α
    · simp [u2_cyl, basisVec4_apply, Fin.sum_univ_four]
    · simp [u2_cyl, basisVec4_apply, Fin.sum_univ_four]
    · simp only [u2_cyl, Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add, zero_mul, mul_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, mkVec4_two]
      have hc1 : (Real.cos (p 3) / cylDrho c (q 2)) * (cylDrho c (q 2) * Real.cos (q 3)) =
          Real.cos (p 3) * Real.cos (q 3) := by field_simp [hdr_ne]
      have hc2 : (-Real.sin (p 3) / cylRho c (q 2)) * (-cylRho c (q 2) * Real.sin (q 3)) =
          Real.sin (p 3) * Real.sin (q 3) := by field_simp [hρ_ne]
      rw [hc1, hc2, hq3, Real.cos_add, Real.sin_add]
      linear_combination
        Real.cos (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1)) *
          Real.cos_sq_add_sin_sq (p 3)
    · simp only [u2_cyl, Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add, zero_mul, mul_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, mkVec4_three]
      have hc1 : (Real.cos (p 3) / cylDrho c (q 2)) * (cylDrho c (q 2) * Real.sin (q 3)) =
          Real.cos (p 3) * Real.sin (q 3) := by field_simp [hdr_ne]
      have hc2 : (-Real.sin (p 3) / cylRho c (q 2)) * (cylRho c (q 2) * Real.cos (q 3)) =
          -(Real.sin (p 3) * Real.cos (q 3)) := by field_simp [hρ_ne]
      rw [hc1, hc2, hq3, Real.cos_add, Real.sin_add]
      linear_combination
        Real.sin (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1)) *
          Real.cos_sq_add_sin_sq (p 3)
  have hV3_im : fderiv ℝ (cylToStereo4 c) q u3_cyl = V₃ := by
    rw [hV3_eq, hsp1]
    ext α
    rw [hfderiv_vec u3_cyl α, hjac_q]
    have hq3 : q 3 = p 3 + kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1) := by
      simp [q, cylPhi0, hOm]
    fin_cases α
    · simp [u3_cyl, basisVec4_apply, Fin.sum_univ_four]
    · simp [u3_cyl, basisVec4_apply, Fin.sum_univ_four]
    · simp only [u3_cyl, Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add, zero_mul, mul_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, mkVec4_two]
      have hc1 : (Real.sin (p 3) / cylDrho c (q 2)) * (cylDrho c (q 2) * Real.cos (q 3)) =
          Real.sin (p 3) * Real.cos (q 3) := by field_simp [hdr_ne]
      have hc2 : (Real.cos (p 3) / cylRho c (q 2)) * (-cylRho c (q 2) * Real.sin (q 3)) =
          -(Real.cos (p 3) * Real.sin (q 3)) := by field_simp [hρ_ne]
      rw [hc1, hc2, hq3, Real.cos_add, Real.sin_add]
      linear_combination
        -Real.sin (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1)) *
          Real.cos_sq_add_sin_sq (p 3)
    · simp only [u3_cyl, Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add, zero_mul, mul_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, mkVec4_three]
      have hc1 : (Real.sin (p 3) / cylDrho c (q 2)) * (cylDrho c (q 2) * Real.sin (q 3)) =
          Real.sin (p 3) * Real.sin (q 3) := by field_simp [hdr_ne]
      have hc2 : (Real.cos (p 3) / cylRho c (q 2)) * (cylRho c (q 2) * Real.cos (q 3)) =
          Real.cos (p 3) * Real.cos (q 3) := by field_simp [hdr_ne, hρ_ne]
      rw [hc1, hc2, hq3, Real.cos_add, Real.sin_add]
      linear_combination
        Real.cos (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1)) *
          Real.cos_sq_add_sin_sq (p 3)
  -- 1D cylindrical pairings of `cylPhi1 b p`:
  have hq1 : q 1 = unitKerrRPlus b := rfl
  have hq2 : q 2 = p 2 := rfl
  have hlt := abs_lt.mp hp
  have h1mz2_ne : 1 - (p 2) ^ 2 ≠ 0 := by nlinarith [hlt.1, hlt.2]
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * (p 2) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b * p 2)]
  have hSigK_ne : (unitKerrRPlus b) ^ 2 + (unitKerrSpin b) ^ 2 * (p 2) ^ 2 ≠ 0 := by
    unfold unitKerrRPlus unitKerrSpin
    have hpos : 0 < (2 / (1 + b ^ 2)) ^ 2 + (2 * b / (1 + b ^ 2)) ^ 2 * (p 2) ^ 2 := by positivity
    exact hpos.ne'
  have hkap_eq : κ = unitKerrKappa b := kerrSurfaceGravity_unit_eq (le_of_lt hb)
  have hΩ_sq : (collarOmega0 1 κ sp) ^ 2 = kerrExpWeight b 1 p := by
    dsimp [collarOmega0, kerrExpWeight]
    rw [hkap_eq, hsp1, ← Real.exp_nat_mul]
    congr 1; ring
  have hpair_self :
      bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) (cylPhi1 b p) (cylPhi1 b p) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta cylPhi1 cylPhi1_1D
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
  have hpair_V1 :
      bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) (cylPhi1 b p) ξ_cyl =
        -2 * (collarOmega0 1 κ sp) ^ 2 := by
    rw [hΩ_sq]
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta cylPhi1 cylPhi1_1D ξ_cyl
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin unitKerrOmH
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne, hSig_ne]; ring
  have hpair_e2 :
      bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) (cylPhi1 b p) (basisVec4 2) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      cylPhi1 cylPhi1_1D
    simp [Fin.sum_univ_four, basisVec4_apply]
  have hpair_e3 :
      bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) (cylPhi1 b p) (basisVec4 3) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta cylPhi1 cylPhi1_1D
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
      zero_add]
    field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
  set W := fderiv ℝ (cylToStereo4 c) q (cylPhi1 b p)
  have hW_self : slicePair4 g_K Φ₀ sp W W = 0 := (hbilin _ _).trans hpair_self
  have hW_V1 : slicePair4 g_K Φ₀ sp W V₁ = -2 * (collarOmega0 1 κ sp) ^ 2 := by
    rw [← hV1_im]; exact (hbilin _ _).trans hpair_V1
  have hW_V2 : slicePair4 g_K Φ₀ sp W V₂ = 0 := by
    rw [← hV2_im]; rw [hbilin]
    dsimp [u2_cyl, bilinForm4]
    have h1 := hpair_e2; have h2 := hpair_e3
    unfold bilinForm4 at h1 h2
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (Real.cos (p 3) / cylDrho c (q 2)) * h1 +
      (-Real.sin (p 3) / cylRho c (q 2)) * h2
  have hW_V3 : slicePair4 g_K Φ₀ sp W V₃ = 0 := by
    rw [← hV3_im]; rw [hbilin]
    dsimp [u3_cyl, bilinForm4]
    have h1 := hpair_e2; have h2 := hpair_e3
    unfold bilinForm4 at h1 h2
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (Real.sin (p 3) / cylDrho c (q 2)) * h1 +
      (Real.cos (p 3) / cylRho c (q 2)) * h2
  -- Deduce `W = nullSlicePhi1` from the 4 pairings on the slice tangent frame `{e_r, V₁, V₂, V₃}`:
  have hΦ0_pos : Φ₀ sp ∈ kerrPositiveRadiusDomain4 := by
    change 0 < (Φ₀ sp) 1
    simp only [Φ₀, horizonSlicePhi0, mkVec4_one, kerrOuterHorizonRadius_unit_eq (le_of_lt hb),
      unitKerrRPlus]
    positivity
  have hsym : (g_K (Φ₀ (projH4 sp))).IsSymm := by
    rw [hsp_proj]
    exact (unitKerrSliceData b hb c).gK_symm (Φ₀ sp) hΦ0_pos
  have hV11 : slicePair4 g_K Φ₀ sp V₁ V₁ = 0 := by
    rw [← hV1_im, hbilin]
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta ξ_cyl
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin unitKerrOmH
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne, hSig_ne]; ring
  have hV1_e2 : bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) ξ_cyl (basisVec4 2) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4 ξ_cyl
    simp [Fin.sum_univ_four, basisVec4_apply]
  have hV1_e3 : bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) ξ_cyl (basisVec4 3) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta ξ_cyl
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin unitKerrOmH
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne, hSig_ne]; ring
  have hV12 : slicePair4 g_K Φ₀ sp V₁ V₂ = 0 := by
    rw [← hV1_im, ← hV2_im, hbilin]
    have h1 := hV1_e2; have h2 := hV1_e3
    unfold bilinForm4 at h1 h2 ⊢
    simp only [u2_cyl, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (Real.cos (p 3) / cylDrho c (q 2)) * h1 +
      (-Real.sin (p 3) / cylRho c (q 2)) * h2
  have hV13 : slicePair4 g_K Φ₀ sp V₁ V₃ = 0 := by
    rw [← hV1_im, ← hV3_im, hbilin]
    have h1 := hV1_e2; have h2 := hV1_e3
    unfold bilinForm4 at h1 h2 ⊢
    simp only [u3_cyl, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (Real.sin (p 3) / cylDrho c (q 2)) * h1 +
      (Real.cos (p 3) / cylRho c (q 2)) * h2
  have hcg_sp := unitKerrSlice_collarG_eq b (le_of_lt hb) c sp
  dsimp only at hcg_sp
  obtain ⟨h22_eq, h23_eq, h33_eq⟩ := hcg_sp
  have hdet0_ne : slicePair4 g_K Φ₀ sp V₂ V₂ * slicePair4 g_K Φ₀ sp V₃ V₃ -
      (slicePair4 g_K Φ₀ sp V₂ V₃) ^ 2 ≠ 0 := by
    dsimp only [collarG22, collarG23, collarG33, V₂, V₃] at h22_eq h23_eq h33_eq ⊢
    rw [hsp_proj] at h22_eq h23_eq h33_eq
    rw [h22_eq, h23_eq, h33_eq, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have her_im : fderiv ℝ (cylToStereo4 c) q (basisVec4 1) = basisVec4 1 := by
    ext α
    rw [hfderiv_vec (basisVec4 1) α, hjac_q]
    fin_cases α <;> simp [basisVec4_apply, Fin.sum_univ_four]
  have hcr_val : slicePair4 g_K Φ₀ sp (basisVec4 1) V₁ =
      (1 + b ^ 2 * (p 2) ^ 2) / (1 + b ^ 2) := by
    rw [← her_im, ← hV1_im, hbilin]
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      ξ_cyl
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrSpin unitKerrOmH
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne]; ring
  have hcr_ne : slicePair4 g_K Φ₀ sp (basisVec4 1) V₁ ≠ 0 := by
    rw [hcr_val]; exact div_ne_zero hSig_ne hb2_ne
  have hΩ_ne : collarOmega0 1 κ (projH4 sp) ≠ 0 := ne_of_gt (collarOmega0_pos 1 κ (projH4 sp))
  set Φ₁ := nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) sp
  obtain ⟨hΦ₁_self, hΦ₁_V1, hΦ₁_V2, hΦ₁_V3⟩ :=
    nullSlicePhi1_pairings hsym hΩ_ne hV11 hV12 hV13 hdet0_ne hcr_ne
  rw [hsp_proj] at hΦ₁_V1
  set D := W - Φ₁
  let θ := kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (sp 1 - 1)
  let α₂ := (D 2 - D 0 * V₁ 2) * Real.cos θ + (D 3 - D 0 * V₁ 3) * Real.sin θ
  let α₃ := -(D 2 - D 0 * V₁ 2) * Real.sin θ + (D 3 - D 0 * V₁ 3) * Real.cos θ
  have hD_decomp : D = (D 1) • basisVec4 1 + (D 0) • V₁ + α₂ • V₂ + α₃ • V₃ := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hV1_0 : V₁ 0 = 1 := by rw [hV1_eq]; rfl
    have hV1_1 : V₁ 1 = 0 := by rw [hV1_eq]; rfl
    ext i
    fin_cases i
    · simp [V₂, V₃, hV2_eq, hV3_eq, hV1_0, basisVec4_apply]
    · simp [V₂, V₃, hV2_eq, hV3_eq, hV1_1, basisVec4_apply]
    · simp only [V₂, V₃, hV2_eq, hV3_eq, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add,
        mkVec4_two]
      dsimp only [α₂, α₃, θ] at hcs ⊢; linear_combination -(D 2 - D 0 * V₁ 2) * hcs
    · simp only [V₂, V₃, hV2_eq, hV3_eq, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add,
        mkVec4_three]
      dsimp only [α₂, α₃, θ] at hcs ⊢; linear_combination -(D 3 - D 0 * V₁ 3) * hcs
  have hD_V1 : slicePair4 g_K Φ₀ sp D V₁ = 0 := by
    dsimp [D]; rw [slicePair4_sub_left, hW_V1, hΦ₁_V1, sub_self]
  have hD_V2 : slicePair4 g_K Φ₀ sp D V₂ = 0 := by
    dsimp [D]; rw [slicePair4_sub_left, hW_V2, hΦ₁_V2, sub_self]
  have hD_V3 : slicePair4 g_K Φ₀ sp D V₃ = 0 := by
    dsimp [D]; rw [slicePair4_sub_left, hW_V3, hΦ₁_V3, sub_self]
  have hV21 : slicePair4 g_K Φ₀ sp V₂ V₁ = 0 := (slicePair4_symm hsym V₂ V₁).trans hV12
  have hV31 : slicePair4 g_K Φ₀ sp V₃ V₁ = 0 := (slicePair4_symm hsym V₃ V₁).trans hV13
  have hD1_zero : D 1 = 0 := by
    have hexp := hD_V1
    conv_lhs at hexp => rw [hD_decomp]
    rw [slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hV11, hV21, hV31, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hexp
    exact (mul_eq_zero.mp hexp).resolve_right hcr_ne
  have hα_zero : α₂ = 0 ∧ α₃ = 0 := by
    have e2 := hD_V2; have e3 := hD_V3
    conv_lhs at e2 => rw [hD_decomp]
    conv_lhs at e3 => rw [hD_decomp]
    rw [hD1_zero, zero_smul, zero_add] at e2 e3
    rw [slicePair4_add_left, slicePair4_add_left, slicePair4_smul_left, slicePair4_smul_left,
      slicePair4_smul_left, hV12, mul_zero, zero_add] at e2
    rw [slicePair4_add_left, slicePair4_add_left, slicePair4_smul_left, slicePair4_smul_left,
      slicePair4_smul_left, hV13, mul_zero, zero_add] at e3
    have hg32 : slicePair4 g_K Φ₀ sp V₃ V₂ = slicePair4 g_K Φ₀ sp V₂ V₃ :=
      slicePair4_symm hsym V₃ V₂
    rw [hg32] at e2
    set a22 := slicePair4 g_K Φ₀ sp V₂ V₂
    set a23 := slicePair4 g_K Φ₀ sp V₂ V₃
    set a33 := slicePair4 g_K Φ₀ sp V₃ V₃
    have h1 : (a22 * a33 - a23 ^ 2) * α₂ = 0 := by linear_combination a33 * e2 - a23 * e3
    have h2 : (a22 * a33 - a23 ^ 2) * α₃ = 0 := by linear_combination a22 * e3 - a23 * e2
    exact ⟨(mul_eq_zero.mp h1).resolve_left hdet0_ne, (mul_eq_zero.mp h2).resolve_left hdet0_ne⟩
  have hD_col : D = (D 0) • V₁ := by
    conv_lhs => rw [hD_decomp]
    rw [hD1_zero, hα_zero.1, hα_zero.2]; simp
  have hW_decomp : W = Φ₁ + (D 0) • V₁ := by
    have hadd : Φ₁ + D = W := add_sub_cancel Φ₁ W
    rw [← hadd, ← hD_col]
  have hD0_zero : D 0 = 0 := by
    have hV1_Φ1 : slicePair4 g_K Φ₀ sp V₁ Φ₁ = -2 * (collarOmega0 1 κ sp) ^ 2 :=
      (slicePair4_symm hsym V₁ Φ₁).trans hΦ₁_V1
    have h0 := hW_self
    rw [hW_decomp, slicePair4_add_left, slicePair4_add_right hsym, slicePair4_add_right hsym,
      slicePair4_smul_left, slicePair4_smul_right hsym, slicePair4_smul_left,
      slicePair4_smul_right hsym, hV1_Φ1, hΦ₁_self, hΦ₁_V1, hV11] at h0
    have hΩ_sp_ne : collarOmega0 1 κ sp ≠ 0 := ne_of_gt (collarOmega0_pos 1 κ sp)
    have hΩ2_ne : (collarOmega0 1 κ sp) ^ 2 ≠ 0 := pow_ne_zero 2 hΩ_sp_ne
    have hlin : (-4 * (collarOmega0 1 κ sp) ^ 2) * (D 0) = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) hΩ2_ne)
  have hD_zero : D = 0 := by rw [hD_col, hD0_zero, zero_smul]
  exact sub_eq_zero.mp hD_zero

/-- Explicit `z`-derivative of `cylPhi1_1D b z` on `{|z| < 1}`. -/
def cylPhi1DerivZ_1D (b z : ℝ) : Vec4 :=
  mkVec4
    (2 * b ^ 2 * (1 + b ^ 2) * z / (1 + b ^ 2 * z ^ 2) ^ 2)
    (4 * b ^ 2 * (1 + b ^ 2) * z / (1 + b ^ 2 * z ^ 2) ^ 2)
    0
    (b ^ 3 * (b ^ 2 + 1) * z / (1 + b ^ 2 * z ^ 2) ^ 2)

lemma hasDerivAt_cylPhi1_1D (b z : ℝ) :
    ∀ μ : Fin 4, HasDerivAt (fun y => cylPhi1_1D b y μ) (cylPhi1DerivZ_1D b z μ) z := by
  have hden : 1 + b ^ 2 * z ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b * z)]
  have hden2 : 2 * (1 + b ^ 2 * z ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hden
  have hd_id : HasDerivAt (fun y : ℝ => y) 1 z := hasDerivAt_id z
  have hd_sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z) z := by
    have h := (hd_id.fun_mul hd_id).congr_deriv (by ring : 1 * z + z * 1 = 2 * z)
    simpa only [sq] using h
  have hd_den : HasDerivAt (fun y : ℝ => 1 + b ^ 2 * y ^ 2) (2 * b ^ 2 * z) z :=
    ((hd_sq.const_mul (b ^ 2)).const_add 1).congr_deriv (by ring)
  intro μ
  fin_cases μ
  · dsimp [cylPhi1_1D, cylPhi1DerivZ_1D]
    have hd_num : HasDerivAt (fun y : ℝ => -b ^ 2 * (1 - y ^ 2)) (2 * b ^ 2 * z) z :=
      (((hasDerivAt_const z (1 : ℝ)).fun_sub hd_sq).const_mul (-b ^ 2)).congr_deriv (by ring)
    refine (hd_num.fun_div hd_den hden).congr_deriv ?_
    field_simp [hden]; ring
  · dsimp [cylPhi1_1D, cylPhi1DerivZ_1D]
    refine ((hasDerivAt_const z (-2 * (1 + b ^ 2))).fun_div hd_den hden).congr_deriv ?_
    field_simp [hden]; ring
  · dsimp [cylPhi1_1D, cylPhi1DerivZ_1D]
    exact hasDerivAt_const z 0
  · dsimp [cylPhi1_1D, cylPhi1DerivZ_1D]
    have hd_num : HasDerivAt (fun y : ℝ => -b * (b ^ 2 * y ^ 2 + b ^ 2 + 2))
        (-2 * b ^ 3 * z) z :=
      ((((hd_sq.const_mul (b ^ 2)).add_const (b ^ 2)).add_const 2).const_mul (-b)).congr_deriv
        (by ring)
    refine (hd_num.fun_div (hd_den.const_mul 2) hden2).congr_deriv ?_
    field_simp [hden]; ring

lemma hasDerivAt_ray4 {f : Vec4 → ℝ} {w : Vec4}
    (hf : DifferentiableAt ℝ f w) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => f (w + s • basisVec4 i)) (pderiv4 i f w) 0 := by
  have hline : HasDerivAt (fun s : ℝ => w + s • basisVec4 i) (basisVec4 i) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i)).const_add w
    rw [one_smul] at h1
    exact h1
  have h0 : w + (0 : ℝ) • basisVec4 i = w := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • basisVec4 i) := by
    rw [h0]; exact hf.hasFDerivAt
  unfold pderiv4
  exact hf'.comp_hasDerivAt (0 : ℝ) hline

lemma cylPhiDeg1_apply (b : ℝ) (x : Vec4) (μ : Fin 4) :
    cylPhiDeg1 b x μ =
      (x 1 * (mkVec4 1 0 0 (unitKerrOmH b)) μ +
        (unitKerrRPlus b * (basisVec4 1) μ + x 2 * (basisVec4 2) μ +
          (x 3 - unitKerrOmH b) * (basisVec4 3) μ)) +
      x 0 * (kerrExpWeight b 1 x * cylPhi1_1D b (x 2) μ) := by
  fin_cases μ <;>
    (simp [cylPhiDeg1, cylPhi0, cylPhi1, projH4_one, projH4_two, projH4_three,
      kerrExpWeight_projH4, basisVec4_apply]; try ring)

lemma differentiableAt_cylPhiDeg1_coord (b : ℝ) (w : Vec4) (μ : Fin 4) :
    DifferentiableAt ℝ (fun x => cylPhiDeg1 b x μ) w := by
  have hc0 := (coordCLM4 0).differentiableAt (x := w)
  have hc1 := (coordCLM4 1).differentiableAt (x := w)
  have hc2 := (coordCLM4 2).differentiableAt (x := w)
  have hc3 := (coordCLM4 3).differentiableAt (x := w)
  have hE : DifferentiableAt ℝ (kerrExpWeight b 1) w :=
    (contDiff_kerrExpWeight b 1).differentiable (by simp [smoothOrder]) w
  have hp1 : DifferentiableAt ℝ (fun x : Vec4 => cylPhi1_1D b (x 2) μ) w :=
    DifferentiableAt.comp (g := fun y => cylPhi1_1D b y μ) w
      (hasDerivAt_cylPhi1_1D b (w 2) μ).differentiableAt hc2
  have hfn : (fun x => cylPhiDeg1 b x μ) = fun x =>
      (x 1 * (mkVec4 1 0 0 (unitKerrOmH b)) μ +
        (unitKerrRPlus b * (basisVec4 1) μ + x 2 * (basisVec4 2) μ +
          (x 3 - unitKerrOmH b) * (basisVec4 3) μ)) +
      x 0 * (kerrExpWeight b 1 x * cylPhi1_1D b (x 2) μ) := by
    ext x; exact cylPhiDeg1_apply b x μ
  rw [hfn]
  exact ((hc1.mul_const _).add (((differentiableAt_const _).add (hc2.mul_const _)).add
    ((hc3.sub_const _).mul_const _))).add (hc0.fun_mul (hE.fun_mul hp1))

/-- Tangential columns (`j ∈ {1, 2, 3}`) of `jacobianMat4 (cylPhiDeg1 b) w`. -/
private lemma pderiv4_tangential_cylPhiDeg1 (b : ℝ) (w : Vec4) (μ : Fin 4) :
    pderiv4 1 (fun x => cylPhiDeg1 b x μ) w =
      (mkVec4 1 0 0 (unitKerrOmH b)) μ +
        (w 0) * unitKerrKappa b * kerrExpWeight b 1 w * cylPhi1_1D b (w 2) μ ∧
    pderiv4 2 (fun x => cylPhiDeg1 b x μ) w =
      (basisVec4 2) μ +
        (w 0) * kerrExpWeight b 1 w * cylPhi1DerivZ_1D b (w 2) μ ∧
    pderiv4 3 (fun x => cylPhiDeg1 b x μ) w = (basisVec4 3) μ := by
  have hd_diff := differentiableAt_cylPhiDeg1_coord b w μ
  set c_base : ℝ := w 1 * (mkVec4 1 0 0 (unitKerrOmH b)) μ +
    (unitKerrRPlus b * (basisVec4 1) μ + w 2 * (basisVec4 2) μ +
      (w 3 - unitKerrOmH b) * (basisVec4 3) μ)
  refine ⟨?_, ?_, ?_⟩
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hE_line : HasDerivAt (fun s : ℝ => kerrExpWeight b 1 (w + s • basisVec4 1))
        (unitKerrKappa b * kerrExpWeight b 1 w) 0 := by
      have h1 := hasDerivAt_ray4
        ((contDiff_kerrExpWeight b 1).differentiable (by simp [smoothOrder]) w) 1
      rw [pderiv4_one_kerrExpWeight, one_mul] at h1
      exact h1
    have hfn : (fun s : ℝ => cylPhiDeg1 b (w + s • basisVec4 1) μ) =
        fun s : ℝ => (c_base + s * (mkVec4 1 0 0 (unitKerrOmH b)) μ) +
          (w 0 * cylPhi1_1D b (w 2) μ) * kerrExpWeight b 1 (w + s • basisVec4 1) := by
      ext s
      rw [cylPhiDeg1_apply]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const ((mkVec4 1 0 0 (unitKerrOmH b)) μ)).const_add
      c_base).add
      (hE_line.const_mul (w 0 * cylPhi1_1D b (w 2) μ))).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hz_line : HasDerivAt (fun s : ℝ => cylPhi1_1D b (w 2 + s) μ)
        (cylPhi1DerivZ_1D b (w 2) μ) 0 := by
      have h1 : HasDerivAt (fun y => cylPhi1_1D b y μ) (cylPhi1DerivZ_1D b (w 2) μ) (w 2 + 0) := by
        rw [add_zero]; exact hasDerivAt_cylPhi1_1D b (w 2) μ
      exact (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (w 2))).congr_deriv (by ring)
    have hfn : (fun s : ℝ => cylPhiDeg1 b (w + s • basisVec4 2) μ) =
        fun s : ℝ => (c_base + s * (basisVec4 2) μ) +
          (w 0 * kerrExpWeight b 1 w) * cylPhi1_1D b (w 2 + s) μ := by
      ext s
      have hE : kerrExpWeight b 1 (w + s • basisVec4 2) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg1_apply, hE]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const ((basisVec4 2) μ)).const_add
      c_base).add
      (hz_line.const_mul (w 0 * kerrExpWeight b 1 w))).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hfn : (fun s : ℝ => cylPhiDeg1 b (w + s • basisVec4 3) μ) =
        fun s : ℝ => (cylPhiDeg1 b w μ) + s * (basisVec4 3) μ := by
      ext s
      have hE : kerrExpWeight b 1 (w + s • basisVec4 3) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg1_apply, cylPhiDeg1_apply, hE]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const ((basisVec4 3) μ)).const_add
      (cylPhiDeg1 b w μ)).congr_deriv (by ring)

/-- Stages 1 and 2 agreement (`b12, b13, k22, k23, k33`) between `cylUnitKerrVacJet b` and
`cylPullbackJetData4 c (unitKerrVacJet b hb c)` across `cylSlab4 c`. -/
lemma cylPullback_unitKerrVacJet_stage12_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {x : Vec4} (hx : x ∈ cylSlab4 c) :
    let J_C := cylUnitKerrVacJet b
    let J_P := cylPullbackJetData4 c (unitKerrVacJet b hb c)
    J_C.b12 x = J_P.b12 x ∧ J_C.b13 x = J_P.b13 x ∧
    J_C.k22 x = J_P.k22 x ∧ J_C.k23 x = J_P.k23 x ∧ J_C.k33 x = J_P.k33 x := by
  intro J_C J_P
  let p := projH4 x
  have hp_slab : p ∈ cylSlab4 c := projH4_mem_cylSlab4 c hx
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp_slab
  have hx_band : |x 2| < 1 := cylSlab4_sub_band c hx
  have hp0 : p 0 = 0 := projH4_zero x
  have hproj_shift0 : ∀ y : Vec4, ∀ s : ℝ, projH4 (y + s • basisVec4 0) = projH4 y := by
    intro y s; ext i; fin_cases i <;>
      simp [projH4_zero, projH4_one, projH4_two, projH4_three, basisVec4_apply]
  let g_K := kerrIngoingPolarMetric4 c 1 (unitKerrSpin b)
  let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
  let Φ₀ := horizonSlicePhi0 1 (unitKerrSpin b) 1
  let κ := kerrSurfaceGravity 1 (unitKerrSpin b)
  let hS := unitKerrSliceData b hb c
  let h1_S := pullbackSym2_4 (collarPhiDeg1 1 κ g_K Φ₀) g_K
  let Ψ₁ : Vec4 → Vec4 := fun w => collarPhiDeg1 1 κ g_K Φ₀ (cylToStereo4 c w)
  let Ψ₂ : Vec4 → Vec4 := fun w => cylToStereo4 c (cylPhiDeg1 b w)
  -- Open neighborhood `U_w` of `p` on which `Ψ₁, Ψ₂` are `C^3` and map into the positive-radius Kerr domain:
  let U_w : Set Vec4 :=
    {w ∈ cylSlab4 c | 0 < (cylPhiDeg1 b w) 1 ∧ Ψ₁ w ∈ kerrPositiveRadiusDomain4}
  have hΨ₁_cd : ContDiffOn ℝ 3 Ψ₁ (cylSlab4 c) :=
    (contDiffOn_collarBase2 hS 3).1.comp
      ((contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).mono (cylSlab4_sub_band c))
      (fun _ hw => mapsTo_cylToStereo4_cylH4_02 c hw)
  have hΨ₂_cd : ContDiffOn ℝ 3 Ψ₂ (cylSlab4 c) :=
    (contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).comp
      ((contDiffOn_cylPhiDeg1 (n := (3 : WithTop ℕ∞)) b).mono (cylSlab4_sub_band c))
      (fun w hw => by
        change |(cylPhiDeg1 b w) 2| < 1
        have hw_b : |w 2| < 1 := cylSlab4_sub_band c hw
        simpa [cylPhiDeg1, cylPhi0, cylPhi1, cylPhi1_1D, projH4_two] using hw_b)
  have hUw_open : IsOpen U_w := by
    have h1 : IsOpen {w ∈ cylSlab4 c | 0 < (cylPhiDeg1 b w) 1} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwS, hwpos⟩
      have hcont : ContinuousOn (fun u : Vec4 => (cylPhiDeg1 b u) 1) (cylSlab4 c) :=
        (((coordCLM4 1).contDiff.comp_contDiffOn
          ((contDiffOn_cylPhiDeg1 (n := (1 : WithTop ℕ∞)) b).mono (cylSlab4_sub_band c))).continuousOn)
      exact Filter.inter_mem ((isOpen_cylSlab4 c).mem_nhds hwS)
        ((hcont.continuousAt ((isOpen_cylSlab4 c).mem_nhds hwS)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hwpos))
    have h2 : IsOpen {w ∈ cylSlab4 c | Ψ₁ w ∈ kerrPositiveRadiusDomain4} :=
      isOpen_inter_preimage_of_continuousOn (isOpen_cylSlab4 c) hS.isOpen_UK hΨ₁_cd.continuousOn
    have hUw_eq : U_w = {w ∈ cylSlab4 c | 0 < (cylPhiDeg1 b w) 1} ∩
        {w ∈ cylSlab4 c | Ψ₁ w ∈ kerrPositiveRadiusDomain4} := by
      ext w; simp only [U_w, mem_inter_iff, Set.mem_ofPred]; tauto
    rw [hUw_eq]; exact h1.inter h2
  have hrP_pos : 0 < unitKerrRPlus b := by unfold unitKerrRPlus; positivity
  have hp_Uw : p ∈ U_w := by
    refine ⟨hp_slab, ?_, ?_⟩
    · dsimp only [cylPhiDeg1, cylPhi0]; rw [hp0, zero_smul, add_zero]; simp only [mkVec4_one]; exact hrP_pos
    · have hsp_02 : cylToStereo4 c p ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hp_slab
      have hsp0 : (cylToStereo4 c p) 0 = 0 := by simp [cylToStereo4, hp0]
      dsimp [Ψ₁]
      rw [show collarPhiDeg1 1 κ g_K Φ₀ (cylToStereo4 c p) = Φ₀ (cylToStereo4 c p) by
        simp [collarPhiDeg1, hsp0, projH4_eq_self hsp0]]
      exact hS.Φ₀_maps hsp_02
  -- Show `Ψ₁ = Ψ₂` and `pderiv4 0 Ψ₁ = pderiv4 0 Ψ₂` along `{w ∈ U_w | w 0 = 0}`:
  have hΨ_on_H : ∀ (α : Fin 4), ∀ w ∈ U_w, w 0 = 0 → Ψ₁ w α = Ψ₂ w α := by
    intro α w _ hw0
    have hsw0 : (cylToStereo4 c w) 0 = 0 := by simp [cylToStereo4, hw0]
    have hpw : projH4 w = w := projH4_eq_self hw0
    have hspw : projH4 (cylToStereo4 c w) = cylToStereo4 c w := projH4_eq_self hsw0
    dsimp [Ψ₁, Ψ₂, collarPhiDeg1, cylPhiDeg1]
    rw [hsw0, hw0, hpw, hspw]
    simp only [zero_smul, zero_mul, add_zero]
    rw [cylToStereo4_cylPhi0 b (le_of_lt hb) c w]
  have hp0_Ψ_on_H : ∀ (α : Fin 4), ∀ w ∈ U_w, w 0 = 0 →
      pderiv4 0 (fun z => Ψ₁ z α) w = pderiv4 0 (fun z => Ψ₂ z α) w := by
    intro α w hw hw0
    have hw_band : |w 2| < 1 := cylSlab4_sub_band c hw.1
    have hpw : projH4 w = w := projH4_eq_self hw0
    have hd1 : DifferentiableAt ℝ (fun z => Ψ₁ z α) w :=
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨ₁_cd).contDiffAt
        ((isOpen_cylSlab4 c).mem_nhds hw.1)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (fun z => Ψ₂ z α) w :=
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨ₂_cd).contDiffAt
        ((isOpen_cylSlab4 c).mem_nhds hw.1)).differentiableAt (by norm_num)
    have hl1 : pderiv4 0 (fun z => Ψ₁ z α) w =
        nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c w) α := by
      refine pderiv4_eq_of_hasDerivAt hd1 ?_
      have hfn : (fun s : ℝ => Ψ₁ (w + s • basisVec4 0) α) =
          fun s : ℝ => Φ₀ (cylToStereo4 c w) α +
            s * nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c w) α := by
        ext s
        have hpr : projH4 (cylToStereo4 c (w + s • basisVec4 0)) = cylToStereo4 c w := by
          rw [projH4_cylToStereo4, hproj_shift0, hpw]
        dsimp only [Ψ₁, collarPhiDeg1]
        rw [hpr, cylToStereo4_shift_basis0]
        simp [cylToStereo4, hw0, basisVec4_apply]
      rw [hfn]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by ring)
    have hl2 : pderiv4 0 (fun z => Ψ₂ z α) w =
        (fderiv ℝ (cylToStereo4 c) (cylPhi0 b w) (cylPhi1 b w)) α := by
      refine pderiv4_eq_of_hasDerivAt hd2 ?_
      have hq_b : |(cylPhi0 b w) 2| < 1 := by simpa [cylPhi0] using hw_band
      have hd_c : DifferentiableAt ℝ (cylToStereo4 c) (cylPhi0 b w) :=
        ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
          (isOpen_cylBand4.mem_nhds hq_b)).differentiableAt one_ne_zero
      have hray : HasDerivAt (fun s : ℝ => cylPhi0 b w + s • cylPhi1 b w) (cylPhi1 b w) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (cylPhi1 b w)).const_add (cylPhi0 b w)
        rw [one_smul] at h0
        exact h0
      have h0_pt : cylPhi0 b w + (0 : ℝ) • cylPhi1 b w = cylPhi0 b w := by simp
      have hdc' : HasFDerivAt (fun z => (cylToStereo4 c z) α)
          ((coordCLM4 α).comp (fderiv ℝ (cylToStereo4 c) (cylPhi0 b w)))
          (cylPhi0 b w + (0 : ℝ) • cylPhi1 b w) := by
        rw [h0_pt]
        exact (coordCLM4 α).hasFDerivAt.comp (cylPhi0 b w) hd_c.hasFDerivAt
      have hcomp := hdc'.comp_hasDerivAt (0 : ℝ) hray
      have hfn : (fun s : ℝ => Ψ₂ (w + s • basisVec4 0) α) =
          fun s : ℝ => cylToStereo4 c (cylPhi0 b w + s • cylPhi1 b w) α := by
        ext s
        have hpr : projH4 (w + s • basisVec4 0) = w := by rw [hproj_shift0, hpw]
        simp [Ψ₂, cylPhiDeg1, hpr, hw0, basisVec4_apply]
      rw [hfn]
      exact hcomp
    rw [hl1, hl2, fderiv_cylToStereo4_cylPhi1_eq_nullSlicePhi1 b hb c hw_band hw0]
  -- Deduce `pderiv4 0 (pullbackSym2_4 Ψ₁ g_K · a d) p = pderiv4 0 (pullbackSym2_4 Ψ₂ g_K · a d) p`
  -- for all tangential indices `a ≠ 0`, `d ≠ 0`:
  have hpb_tang_eq : ∀ {a d : Fin 4}, a ≠ 0 → d ≠ 0 →
      pderiv4 0 (fun w => pullbackSym2_4 Ψ₁ g_K w a d) p =
        pderiv4 0 (fun w => pullbackSym2_4 Ψ₂ g_K w a d) p := by
    intro a d ha hd
    have hΨ₁_2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun w => Ψ₁ w α) U_w := fun α =>
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨ₁_cd).of_le (by norm_num)).mono fun _ hw => hw.1
    have hΨ₂_2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun w => Ψ₂ w α) U_w := fun α =>
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨ₂_cd).of_le (by norm_num)).mono fun _ hw => hw.1
    have hΨ₂_pos : ∀ w ∈ U_w, Ψ₂ w ∈ kerrPositiveRadiusDomain4 := fun w hw => by
      change 0 < (cylToStereo4 c (cylPhiDeg1 b w)) 1
      simpa [cylToStereo4] using hw.2.1
    have hg1_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun w => g_K (Ψ₁ w) μ ν) U_w := fun μ ν =>
      (hS.gK_cd 2 μ ν).comp ((hΨ₁_cd.of_le (by norm_num)).mono fun _ hw => hw.1)
        fun _ hw => hw.2.2
    have hg2_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun w => g_K (Ψ₂ w) μ ν) U_w := fun μ ν =>
      (hS.gK_cd 2 μ ν).comp ((hΨ₂_cd.of_le (by norm_num)).mono fun _ hw => hw.1) hΨ₂_pos
    have hpj_eq : ∀ (j : Fin 4), j ≠ 0 → ∀ α : Fin 4,
        pderiv4 j (fun w => Ψ₁ w α) p = pderiv4 j (fun w => Ψ₂ w α) p ∧
        pderiv4 0 (pderiv4 j (fun w => Ψ₁ w α)) p =
          pderiv4 0 (pderiv4 j (fun w => Ψ₂ w α)) p := by
      intro j hj α
      have e1 : pderiv4 j (fun w => Ψ₁ w α) p = pderiv4 j (fun w => Ψ₂ w α) p :=
        pderiv4_eq_on_H_of_eq_on_H hUw_open (hΨ_on_H α) hp_Uw hp0
          (((hΨ₁_2 α).contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt (by norm_num))
          (((hΨ₂_2 α).contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt (by norm_num)) hj
      have e2 : pderiv4 0 (pderiv4 j (fun w => Ψ₁ w α)) p =
          pderiv4 0 (pderiv4 j (fun w => Ψ₂ w α)) p := by
        rw [pderiv4_comm 0 j ((hΨ₁_2 α).contDiffAt (hUw_open.mem_nhds hp_Uw)),
            pderiv4_comm 0 j ((hΨ₂_2 α).contDiffAt (hUw_open.mem_nhds hp_Uw))]
        exact pderiv4_eq_on_H_of_eq_on_H hUw_open (hp0_Ψ_on_H α) hp_Uw hp0
          (((contDiffOn_pderiv4_of_open 1 0 hUw_open (hΨ₁_2 α)).contDiffAt
            (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero)
          (((contDiffOn_pderiv4_of_open 1 0 hUw_open (hΨ₂_2 α)).contDiffAt
            (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero) hj
      exact ⟨e1, e2⟩
    have hg_p_eq : ∀ μ ν : Fin 4,
        g_K (Ψ₁ p) μ ν = g_K (Ψ₂ p) μ ν ∧
        pderiv4 0 (fun w => g_K (Ψ₁ w) μ ν) p = pderiv4 0 (fun w => g_K (Ψ₂ w) μ ν) p := by
      intro μ ν
      have hΨp : Ψ₁ p = Ψ₂ p := by ext α; exact hΨ_on_H α p hp_Uw hp0
      refine ⟨by rw [hΨp], ?_⟩
      have hd_g : DifferentiableAt ℝ (fun y => g_K y μ ν) (Ψ₂ p) :=
        ((hS.gK_cd 2 μ ν).contDiffAt (hS.isOpen_UK.mem_nhds (hΨ₂_pos p hp_Uw))).differentiableAt
          (by norm_num)
      have hd_g1 : DifferentiableAt ℝ (fun y => g_K y μ ν) (Ψ₁ p) := by rwa [hΨp]
      have hd_Ψ₁ : DifferentiableAt ℝ Ψ₁ p :=
        (hΨ₁_cd.contDiffAt ((isOpen_cylSlab4 c).mem_nhds hp_slab)).differentiableAt (by norm_num)
      have hd_Ψ₂ : DifferentiableAt ℝ Ψ₂ p :=
        (hΨ₂_cd.contDiffAt ((isOpen_cylSlab4 c).mem_nhds hp_slab)).differentiableAt (by norm_num)
      rw [pderiv4_comp_vec4 (f := fun y => g_K y μ ν) hd_g1 hd_Ψ₁ 0,
        pderiv4_comp_vec4 (f := fun y => g_K y μ ν) hd_g hd_Ψ₂ 0]
      unfold jacobianMat4
      simp only [hΨp, hp0_Ψ_on_H _ p hp_Uw hp0]
    have hterm_diff : ∀ (Ψ : Vec4 → Vec4),
        (∀ α : Fin 4, ContDiffOn ℝ 2 (fun w => Ψ w α) U_w) →
        (∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun w => g_K (Ψ w) μ ν) U_w) →
        pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w a d) p =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            (pderiv4 0 (fun w => g_K (Ψ w) μ ν) p *
                pderiv4 a (fun w => Ψ w μ) p * pderiv4 d (fun w => Ψ w ν) p +
              g_K (Ψ p) μ ν *
                (pderiv4 0 (pderiv4 a (fun w => Ψ w μ)) p * pderiv4 d (fun w => Ψ w ν) p +
                 pderiv4 a (fun w => Ψ w μ) p * pderiv4 0 (pderiv4 d (fun w => Ψ w ν)) p)) := by
      intro Ψ hΨc hgc
      have hfn : (fun w => pullbackSym2_4 Ψ g_K w a d) =
          fun w => ∑ μ : Fin 4, ∑ ν : Fin 4,
            g_K (Ψ w) μ ν * pderiv4 a (fun z => Ψ z μ) w * pderiv4 d (fun z => Ψ z ν) w := by
        ext w; exact pullbackSym2_4_apply Ψ g_K w a d
      have hd_g : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun w => g_K (Ψ w) μ ν) p := fun μ ν =>
        ((hgc μ ν).contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt (by norm_num)
      have hd_ja : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 a (fun z => Ψ z μ)) p := fun μ =>
        ((contDiffOn_pderiv4_of_open 1 a hUw_open (hΨc μ)).contDiffAt
          (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero
      have hd_jd : ∀ ν : Fin 4, DifferentiableAt ℝ (pderiv4 d (fun z => Ψ z ν)) p := fun ν =>
        ((contDiffOn_pderiv4_of_open 1 d hUw_open (hΨc ν)).contDiffAt
          (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero
      rw [hfn, pderiv4_sum Finset.univ
        (f := fun μ w => ∑ ν : Fin 4,
          g_K (Ψ w) μ ν * pderiv4 a (fun z => Ψ z μ) w * pderiv4 d (fun z => Ψ z ν) w)
        (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          ((hd_g μ ν).fun_mul (hd_ja μ)).fun_mul (hd_jd ν)) 0]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_sum Finset.univ
        (f := fun ν w =>
          g_K (Ψ w) μ ν * pderiv4 a (fun z => Ψ z μ) w * pderiv4 d (fun z => Ψ z ν) w)
        (fun ν _ => ((hd_g μ ν).fun_mul (hd_ja μ)).fun_mul (hd_jd ν)) 0]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [pderiv4_mul
        (f₁ := fun w => g_K (Ψ w) μ ν * pderiv4 a (fun z => Ψ z μ) w)
        (f₂ := pderiv4 d (fun z => Ψ z ν))
        ((hd_g μ ν).fun_mul (hd_ja μ)) (hd_jd ν) 0,
        pderiv4_mul
        (f₁ := fun w => g_K (Ψ w) μ ν)
        (f₂ := pderiv4 a (fun z => Ψ z μ))
        (hd_g μ ν) (hd_ja μ) 0]
      ring
    rw [hterm_diff Ψ₁ hΨ₁_2 hg1_cd, hterm_diff Ψ₂ hΨ₂_2 hg2_cd]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [(hg_p_eq μ ν).1, (hg_p_eq μ ν).2,
      (hpj_eq a ha μ).1, (hpj_eq a ha μ).2,
      (hpj_eq d hd ν).1, (hpj_eq d hd ν).2]
  -- Relate `Ψ₁` to `(cylToStereo4 c)^* h1_S` and `Ψ₂` to `(cylPhiDeg1 b)^* g_cyl`:
  have hΨ₁_pb : ∀ a d : Fin 4,
      pderiv4 0 (fun w => pullbackSym2_4 Ψ₁ g_K w a d) p =
        ∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 (cylToStereo4 c) p α a *
            pderiv4 0 (fun y => h1_S y α β) (cylToStereo4 c p) *
            jacobianMat4 (cylToStereo4 c) p β d := by
    intro a d
    have hev : (fun w => pullbackSym2_4 Ψ₁ g_K w a d) =ᶠ[𝓝 p]
        (fun w => pullbackSym2_4 (cylToStereo4 c) h1_S w a d) := by
      filter_upwards [hUw_open.mem_nhds hp_Uw] with w hw
      have hd_c : DifferentiableAt ℝ (cylToStereo4 c) w :=
        ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
          (isOpen_cylBand4.mem_nhds (cylSlab4_sub_band c hw.1))).differentiableAt one_ne_zero
      have hd_col : DifferentiableAt ℝ (collarPhiDeg1 1 κ g_K Φ₀) (cylToStereo4 c w) :=
        (((contDiffOn_collarBase2 hS 1).1).contDiffAt
          ((isOpen_cylH4 0 2).mem_nhds (mapsTo_cylToStereo4_cylH4_02 c hw.1))).differentiableAt
          one_ne_zero
      exact congr_fun (congr_fun (pullbackSym2_4_comp g_K hd_col hd_c) a) d
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    let Ω_S := {y ∈ cylH4 0 2 | collarPhiDeg1 1 κ g_K Φ₀ y ∈ kerrPositiveRadiusDomain4}
    have hΩS_open : IsOpen Ω_S :=
      isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 0 2) hS.isOpen_UK
        (contDiffOn_collarBase2 hS 1).1.continuousOn
    have hsp_ΩS : cylToStereo4 c p ∈ Ω_S :=
      ⟨mapsTo_cylToStereo4_cylH4_02 c hp_slab, hp_Uw.2.2⟩
    have hh1_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => h1_S y α β) Ω_S := fun α β =>
      contDiffOn_pullbackSym2_4_nat 2 hΩS_open
        ((contDiffOn_collarBase2 hS 3).1.mono fun _ hy => hy.1)
        (fun _ hy => hy.2) (fun μ ν => hS.gK_cd 2 μ ν) α β
    have hJT_indep0 : ∀ z ∈ cylBand4, ∀ t : ℝ, z + t • basisVec4 0 ∈ cylBand4 →
        jacobianMat4 (cylToStereo4 c) (z + t • basisVec4 0) = jacobianMat4 (cylToStereo4 c) z := by
      intro z hz t hzt
      have j1 := jacobianMat4_cylToStereo4 c (show |(z + t • basisVec4 0) 2| < 1 from hzt)
      have j2 := jacobianMat4_cylToStereo4 c (show |z 2| < 1 from hz)
      dsimp only at j1 j2
      rw [j1, j2]
      simp [basisVec4_apply]
    -- Direct line derivative of `pullbackSym2_4 (cylToStereo4 c) h1_S` along `p + s • e_0`:
    have hpb_cd1 : ContDiffOn ℝ 1 (fun w => pullbackSym2_4 (cylToStereo4 c) h1_S w a d) U_w := by
      have hfn : (fun w => pullbackSym2_4 (cylToStereo4 c) h1_S w a d) =
          fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            (jacobianMat4 (cylToStereo4 c) w α a * h1_S (cylToStereo4 c w) α β) *
              jacobianMat4 (cylToStereo4 c) w β d := by
        ext w; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => by unfold jacobianMat4; ring
      rw [hfn]
      have hJ_cd : ∀ α k : Fin 4,
          ContDiffOn ℝ 1 (fun w => jacobianMat4 (cylToStereo4 c) w α k) U_w := fun α k =>
        (contDiffOn_pderiv4_of_open 1 k isOpen_cylBand4
          ((coordCLM4 α).contDiff.comp_contDiffOn
            (contDiffOn_cylToStereo4 (n := (2 : WithTop ℕ∞)) c))).mono
          fun _ hw => cylSlab4_sub_band c hw.1
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        ((hJ_cd α a).mul (((hh1_cd2 α β).of_le one_le_two).comp
          (((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).mono
            fun _ hw => cylSlab4_sub_band c hw.1))
          fun _ hw => ⟨mapsTo_cylToStereo4_cylH4_02 c hw.1, hw.2.2⟩)).mul (hJ_cd β d)
    refine pderiv4_eq_of_hasDerivAt
      ((hpb_cd1.contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero) ?_
    have hev_band : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), p + s • basisVec4 0 ∈ cylBand4 := by
      have hcont : Continuous (fun s : ℝ => p + s • basisVec4 0) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (hcont.tendsto (0 : ℝ)).eventually
        (by simpa using isOpen_cylBand4.mem_nhds (show p ∈ cylBand4 from hp_band))
    have hline_eq : (fun s : ℝ => pullbackSym2_4 (cylToStereo4 c) h1_S (p + s • basisVec4 0) a d)
        =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
          (jacobianMat4 (cylToStereo4 c) p α a * jacobianMat4 (cylToStereo4 c) p β d) *
            h1_S (cylToStereo4 c p + s • basisVec4 0) α β := by
      filter_upwards [hev_band] with s hs
      unfold pullbackSym2_4
      rw [hJT_indep0 p hp_band s hs, cylToStereo4_shift_basis0 c p s]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    refine (HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_).congr_of_eventuallyEq
      hline_eq
    have hd_h1 : DifferentiableAt ℝ (fun y => h1_S y α β) (cylToStereo4 c p) :=
      ((hh1_cd2 α β).contDiffAt (hΩS_open.mem_nhds hsp_ΩS)).differentiableAt (by norm_num)
    exact ((hasDerivAt_ray4 hd_h1 0).const_mul
      (jacobianMat4 (cylToStereo4 c) p α a * jacobianMat4 (cylToStereo4 c) p β d)).congr_deriv
      (by ring)
  have hΨ₂_pb : ∀ a d : Fin 4,
      pderiv4 0 (fun w => pullbackSym2_4 Ψ₂ g_K w a d) p =
        pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) p := by
    intro a d
    have hev : (fun w => pullbackSym2_4 Ψ₂ g_K w a d) =ᶠ[𝓝 p]
        (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) := by
      filter_upwards [hUw_open.mem_nhds hp_Uw] with w hw
      have hw_b : |w 2| < 1 := cylSlab4_sub_band c hw.1
      have hΦw_band : |(cylPhiDeg1 b w) 2| < 1 := by
        simpa [cylPhiDeg1, cylPhi0, cylPhi1, cylPhi1_1D, projH4_two] using hw_b
      have hd_Φ : DifferentiableAt ℝ (cylPhiDeg1 b) w :=
        ((contDiffOn_cylPhiDeg1 (n := (1 : WithTop ℕ∞)) b).contDiffAt
          (isOpen_cylBand4.mem_nhds hw_b)).differentiableAt one_ne_zero
      have hd_c : DifferentiableAt ℝ (cylToStereo4 c) (cylPhiDeg1 b w) :=
        ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
          (isOpen_cylBand4.mem_nhds hΦw_band)).differentiableAt one_ne_zero
      have hc1 := congr_fun (congr_fun (pullbackSym2_4_comp g_K hd_c hd_Φ) a) d
      have hc2 : pullbackSym2_4 (cylPhiDeg1 b) (pullbackSym2_4 (cylToStereo4 c) g_K) w a d =
          pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d := by
        have hpb_eq : pullbackSym2_4 (cylToStereo4 c) g_K (cylPhiDeg1 b w) =
            g_cyl (cylPhiDeg1 b w) :=
          pullback_cylToStereo4_eq c (kerrIngoingPolarData4 1 (unitKerrSpin b)) hΦw_band
        rw [pullbackSym2_4_apply, pullbackSym2_4_apply]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [congr_fun (congr_fun hpb_eq α) β]
      exact hc1.trans hc2
    exact pderiv4_eq_of_eventuallyEq hev 0
  -- Evaluate the 5 1D derivatives `pderiv4 0 (pullbackSym2_4 (cylPhiDeg1 b) g_cyl · a d) p`:
  have h1D_eval :
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 1 2) p =
        kerrExpWeight b 1 p * (4 * b ^ 2 * p 2 / (1 + b ^ 2 * (p 2) ^ 2)) ∧
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 1 3) p =
        kerrExpWeight b 1 p *
          (-2 * b * ((p 2) ^ 2 - 1) * ((b ^ 4 - b ^ 2) * (p 2) ^ 2 - b ^ 2 - 3) /
            (1 + b ^ 2 * (p 2) ^ 2) ^ 2) ∧
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 2 2) p =
        kerrExpWeight b 1 p * cylKerrK22_1D b (p 2) ∧
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 2 3) p =
        kerrExpWeight b 1 p * cylKerrK23_1D b (p 2) ∧
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 3 3) p =
        kerrExpWeight b 1 p * cylKerrK33_1D b (p 2) := by
    have hUw_cyl : ∀ w ∈ U_w, cylPhiDeg1 b w ∈ kerrIngoingCylDomain4 := fun w hw => by
      have hw_b : |w 2| < 1 := cylSlab4_sub_band c hw.1
      exact ⟨hw.2.1, by simpa [cylPhiDeg1, cylPhi0, cylPhi1, cylPhi1_1D, projH4_two] using hw_b⟩
    have hpb_diff : ∀ a d : Fin 4,
        DifferentiableAt ℝ (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) p := by
      intro a d
      have hcd : ContDiffOn ℝ 1 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) U_w :=
        contDiffOn_pullbackSym2_4_nat 1 hUw_open
          ((contDiffOn_cylPhiDeg1 (n := (2 : WithTop ℕ∞)) b).mono
            fun _ hw => cylSlab4_sub_band c hw.1)
          hUw_cyl
          (fun μ ν => (contDiffOn_kerrIngoingCylMetric4 1 (unitKerrSpin b) μ ν).of_le
            (WithTop.coe_le_coe.mpr le_top))
          a d
      exact (hcd.contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero
    set z := p 2
    set E := kerrExpWeight b 1 p
    have hlt := abs_lt.mp hp_band
    have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by dsimp [z]; nlinarith [hlt.1, hlt.2]
    have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
    have hSig_ne : 1 + b ^ 2 * z ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b * z)]
    let r_line : ℝ → ℝ := fun s => unitKerrRPlus b + s * (E * cylPhi1_1D b z 1)
    have hr0 : r_line 0 = unitKerrRPlus b := by simp [r_line]
    have hSig_r0 : (r_line 0) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2 ≠ 0 := by
      rw [hr0]; unfold unitKerrRPlus unitKerrSpin
      have hpos : 0 < (2 / (1 + b ^ 2)) ^ 2 + (2 * b / (1 + b ^ 2)) ^ 2 * z ^ 2 := by positivity
      exact hpos.ne'
    have hdr_line : HasDerivAt r_line (E * cylPhi1_1D b z 1) 0 := by
      dsimp [r_line]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const (E * cylPhi1_1D b z 1)).const_add
        (unitKerrRPlus b)).congr_deriv (by ring)
    have hdr_sq : HasDerivAt (fun s => (r_line s) ^ 2)
        (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1)) 0 := by
      have h := hdr_line.fun_mul hdr_line
      rw [hr0] at h
      simpa only [sq] using h.congr_deriv (by ring)
    have hd_Sig : HasDerivAt (fun s => (r_line s) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2)
        (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1)) 0 :=
      hdr_sq.add_const ((unitKerrSpin b) ^ 2 * z ^ 2)
    have hd_Del : HasDerivAt (fun s => kerrDelta 1 (unitKerrSpin b) (r_line s))
        ((2 * unitKerrRPlus b - 2) * (E * cylPhi1_1D b z 1)) 0 := by
      change HasDerivAt (fun s => (r_line s) ^ 2 - 2 * 1 * r_line s + (unitKerrSpin b) ^ 2) _ 0
      exact ((hdr_sq.fun_sub (hdr_line.const_mul (2 * 1))).add_const
        ((unitKerrSpin b) ^ 2)).congr_deriv (by ring)
    have hDel0 : kerrDelta 1 (unitKerrSpin b) (r_line 0) = 0 := by
      rw [hr0]; unfold kerrDelta unitKerrRPlus unitKerrSpin
      field_simp [hb2_ne]; ring
    -- Ray evaluation helper for `(p + s • basisVec4 0)`:
    have hray_pt : ∀ s : ℝ,
        (cylPhiDeg1 b (p + s • basisVec4 0)) 1 = r_line s ∧
        (cylPhiDeg1 b (p + s • basisVec4 0)) 2 = z := by
      intro s
      have hpr : projH4 (p + s • basisVec4 0) = p := by
        rw [hproj_shift0, projH4_eq_self hp0]
      simp [cylPhiDeg1, hpr, hp0, basisVec4_apply, cylPhi0, cylPhi1, cylPhi1_1D, r_line, E, z,
        mul_assoc]
    have hray_jac : ∀ (s : ℝ) (μ : Fin 4),
        pderiv4 1 (fun w => cylPhiDeg1 b w μ) (p + s • basisVec4 0) =
          (mkVec4 1 0 0 (unitKerrOmH b)) μ + s * (unitKerrKappa b * E * cylPhi1_1D b z μ) ∧
        pderiv4 2 (fun w => cylPhiDeg1 b w μ) (p + s • basisVec4 0) =
          (basisVec4 2) μ + s * (E * cylPhi1DerivZ_1D b z μ) ∧
        pderiv4 3 (fun w => cylPhiDeg1 b w μ) (p + s • basisVec4 0) = (basisVec4 3) μ := by
      intro s μ
      have hEs : kerrExpWeight b 1 (p + s • basisVec4 0) = E := by
        simp [E, kerrExpWeight, basisVec4_apply]
      have hzs : (p + s • basisVec4 0) 2 = z := by simp [z, basisVec4_apply]
      have hus : (p + s • basisVec4 0) 0 = s := by simp [hp0, basisVec4_apply]
      obtain ⟨t1, t2, t3⟩ := pderiv4_tangential_cylPhiDeg1 b (p + s • basisVec4 0) μ
      rw [t1, t2, t3, hEs, hzs, hus]
      exact ⟨by ring, by ring, rfl⟩
    have hp1_2 : cylPhi1_1D b z 2 = 0 := rfl
    have hp1z_2 : cylPhi1DerivZ_1D b z 2 = 0 := rfl
    -- Componentwise `HasDerivAt` of `g_cyl (cylPhiDeg1 b (p + s • e_0))`:
    let Sig_s : ℝ → ℝ := fun s => (r_line s) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2
    have hSig0_ne : Sig_s 0 ≠ 0 := hSig_r0
    have hd_g00' : HasDerivAt (fun s => -(1 - 2 * 1 * r_line s / Sig_s s))
        ((2 * (E * cylPhi1_1D b z 1) * Sig_s 0 -
            2 * r_line 0 * (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) /
          (Sig_s 0) ^ 2) 0 := by
      have h1 := (hdr_line.const_mul (2 * (1 : ℝ))).fun_div hd_Sig hSig0_ne
      refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1).fun_neg.congr_deriv ?_
      change -(0 - (2 * 1 * (E * cylPhi1_1D b z 1) * Sig_s 0 -
        2 * 1 * r_line 0 * (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) / (Sig_s 0) ^ 2) = _
      ring
    have hd_g03 : HasDerivAt
        (fun s => (1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s))
        ((1 - z ^ 2) *
          ((-2 * unitKerrSpin b * (E * cylPhi1_1D b z 1) * Sig_s 0 -
            (-2 * unitKerrSpin b * r_line 0) * (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) /
            (Sig_s 0) ^ 2)) 0 := by
      have h1 := (hdr_line.const_mul (-2 * 1 * unitKerrSpin b)).fun_div hd_Sig hSig0_ne
      refine (h1.const_mul (1 - z ^ 2)).congr_deriv ?_
      ring
    have hd_g22 : HasDerivAt (fun s => Sig_s s / (1 - z ^ 2))
        (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1) / (1 - z ^ 2)) 0 :=
      hd_Sig.div_const (1 - z ^ 2)
    have hd_g33 : HasDerivAt
        (fun s => (1 - z ^ 2) *
          ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
            (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
            Sig_s s))
        ((1 - z ^ 2) *
          (((2 * ((r_line 0) ^ 2 + (unitKerrSpin b) ^ 2) *
                (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1)) -
              (unitKerrSpin b) ^ 2 * ((2 * unitKerrRPlus b - 2) * (E * cylPhi1_1D b z 1)) *
                (1 - z ^ 2)) * Sig_s 0 -
            (((r_line 0) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
              (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line 0) * (1 - z ^ 2)) *
              (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) /
            (Sig_s 0) ^ 2)) 0 := by
      have hd_ra : HasDerivAt (fun s => (r_line s) ^ 2 + (unitKerrSpin b) ^ 2)
          (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1)) 0 :=
        hdr_sq.add_const ((unitKerrSpin b) ^ 2)
      have hd_ra2 : HasDerivAt (fun s => ((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2)
          (2 * ((r_line 0) ^ 2 + (unitKerrSpin b) ^ 2) *
            (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) 0 := by
        simpa only [sq] using (hd_ra.fun_mul hd_ra).congr_deriv (by ring)
      have hd_num := hd_ra2.fun_sub
        ((hd_Del.const_mul ((unitKerrSpin b) ^ 2)).mul_const (1 - z ^ 2))
      exact ((hd_num.fun_div hd_Sig hSig0_ne).const_mul (1 - z ^ 2)).congr_deriv (by ring)
    have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id (0 : ℝ)
    have hlin : ∀ c0 c1 : ℝ, HasDerivAt (fun s : ℝ => c0 + s * c1) (1 * c1) 0 :=
      fun c0 c1 => (hid.mul_const c1).const_add c0
    have hlin0 : ∀ c1 : ℝ, HasDerivAt (fun s : ℝ => s * c1) (1 * c1) 0 :=
      fun c1 => hid.mul_const c1
    have hlin0_sq : ∀ c1 : ℝ, HasDerivAt (fun s : ℝ => (s * c1) ^ 2) 0 0 := fun c1 => by
      simpa only [sq] using ((hlin0 c1).fun_mul (hlin0 c1)).congr_deriv (by ring)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `(1, 2)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 1 2) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 1 2) =
          fun s : ℝ =>
            (-(1 - 2 * 1 * r_line s / Sig_s s)) *
              (1 + s * (unitKerrKappa b * E * cylPhi1_1D b z 0)) *
              (s * (E * cylPhi1DerivZ_1D b z 0)) +
            (1 + s * (unitKerrKappa b * E * cylPhi1_1D b z 0)) *
              (s * (E * cylPhi1DerivZ_1D b z 1)) +
            (s * (unitKerrKappa b * E * cylPhi1_1D b z 1)) *
              (s * (E * cylPhi1DerivZ_1D b z 0)) +
            ((1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s)) *
              ((1 + s * (unitKerrKappa b * E * cylPhi1_1D b z 0)) *
                (s * (E * cylPhi1DerivZ_1D b z 3)) +
               (unitKerrOmH b + s * (unitKerrKappa b * E * cylPhi1_1D b z 3)) *
                (s * (E * cylPhi1DerivZ_1D b z 0))) +
            ((1 - z ^ 2) * (-unitKerrSpin b)) *
              ((s * (unitKerrKappa b * E * cylPhi1_1D b z 1)) *
                (s * (E * cylPhi1DerivZ_1D b z 3)) +
               (unitKerrOmH b + s * (unitKerrKappa b * E * cylPhi1_1D b z 3)) *
                (s * (E * cylPhi1DerivZ_1D b z 1))) +
            ((1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s)) *
              ((unitKerrOmH b + s * (unitKerrKappa b * E * cylPhi1_1D b z 3)) *
                (s * (E * cylPhi1DerivZ_1D b z 3))) := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).1, (hray_jac s _).2.1,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
          Fin.reduceEq, ↓reduceIte, hp1_2, hp1z_2]
        ring
      rw [hfn]
      refine (((((((hd_g00'.fun_mul (hlin 1 _)).fun_mul (hlin0 _)).fun_add
        ((hlin 1 _).fun_mul (hlin0 _))).fun_add
        ((hlin0 _).fun_mul (hlin0 _))).fun_add
        (hd_g03.fun_mul (((hlin 1 _).fun_mul (hlin0 _)).fun_add
          ((hlin _ _).fun_mul (hlin0 _))))).fun_add
        ((((hlin0 _).fun_mul (hlin0 _)).fun_add
          ((hlin _ _).fun_mul (hlin0 _))).const_mul _)).fun_add
        (hd_g33.fun_mul ((hlin _ _).fun_mul (hlin0 _)))).congr_deriv ?_
      rw [hDel0]
      dsimp only [Sig_s]
      rw [hr0]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      unfold cylPhi1DerivZ_1D unitKerrRPlus unitKerrSpin unitKerrOmH
      simp only [mkVec4_zero, mkVec4_one, mkVec4_three]
      field_simp [hb2_ne, hSig_ne]; ring
    · -- `(1, 3)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 1 3) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 1 3) =
          fun s : ℝ =>
            ((1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s)) *
              (1 + s * (unitKerrKappa b * E * cylPhi1_1D b z 0)) +
            ((1 - z ^ 2) * (-unitKerrSpin b)) *
              (s * (unitKerrKappa b * E * cylPhi1_1D b z 1)) +
            ((1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s)) *
              (unitKerrOmH b + s * (unitKerrKappa b * E * cylPhi1_1D b z 3)) := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).1, (hray_jac s _).2.2,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
          Fin.reduceEq, ↓reduceIte, hp1_2]
        ring
      rw [hfn]
      refine (((hd_g03.fun_mul (hlin 1 _)).fun_add
        ((hlin0 _).const_mul _)).fun_add
        (hd_g33.fun_mul (hlin _ _))).congr_deriv ?_
      rw [hDel0]
      dsimp only [Sig_s]
      rw [hr0]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      unfold cylPhi1_1D unitKerrRPlus unitKerrSpin unitKerrOmH unitKerrKappa
      simp only [mkVec4_zero, mkVec4_one, mkVec4_three]
      field_simp [hb2_ne, hSig_ne]; ring
    · -- `(2, 2)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 2 2) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 2 2) =
          fun s : ℝ =>
            (-(1 - 2 * 1 * r_line s / Sig_s s)) * (s * (E * cylPhi1DerivZ_1D b z 0)) ^ 2 +
            2 * (s * (E * cylPhi1DerivZ_1D b z 0)) * (s * (E * cylPhi1DerivZ_1D b z 1)) +
            (Sig_s s / (1 - z ^ 2)) +
            2 * ((1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s)) *
              (s * (E * cylPhi1DerivZ_1D b z 0)) * (s * (E * cylPhi1DerivZ_1D b z 3)) +
            2 * ((1 - z ^ 2) * (-unitKerrSpin b)) *
              (s * (E * cylPhi1DerivZ_1D b z 1)) * (s * (E * cylPhi1DerivZ_1D b z 3)) +
            ((1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s)) * (s * (E * cylPhi1DerivZ_1D b z 3)) ^ 2 := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).2.1,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, basisVec4_apply, Fin.reduceEq, ↓reduceIte, hp1z_2]
        ring
      rw [hfn]
      refine ((((((hd_g00'.fun_mul (hlin0_sq _)).fun_add
        (((hlin0 _).const_mul 2).fun_mul (hlin0 _))).fun_add hd_g22).fun_add
        (((hd_g03.const_mul 2).fun_mul (hlin0 _)).fun_mul (hlin0 _))).fun_add
        (((hlin0 _).const_mul _).fun_mul (hlin0 _))).fun_add
        (hd_g33.fun_mul (hlin0_sq _))).congr_deriv ?_
      simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add]
      unfold cylPhi1_1D cylKerrK22_1D unitKerrRPlus
      simp only [mkVec4_one]
      field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
    · -- `(2, 3)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 2 3) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 2 3) =
          fun s : ℝ =>
            ((1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s)) *
              (s * (E * cylPhi1DerivZ_1D b z 0)) +
            ((1 - z ^ 2) * (-unitKerrSpin b)) * (s * (E * cylPhi1DerivZ_1D b z 1)) +
            ((1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s)) * (s * (E * cylPhi1DerivZ_1D b z 3)) := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).2.1, (hray_jac s _).2.2,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, basisVec4_apply, Fin.reduceEq, ↓reduceIte, hp1z_2]
        ring
      rw [hfn]
      refine (((hd_g03.fun_mul (hlin0 _)).fun_add
        ((hlin0 _).const_mul _)).fun_add
        (hd_g33.fun_mul (hlin0 _))).congr_deriv ?_
      rw [hDel0]
      dsimp only [Sig_s]
      rw [hr0]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      unfold cylPhi1DerivZ_1D cylKerrK23_1D unitKerrRPlus unitKerrSpin
      simp only [mkVec4_zero, mkVec4_one, mkVec4_three]
      field_simp [hb2_ne, hSig_ne]; ring
    · -- `(3, 3)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 3 3) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 3 3) =
          fun s : ℝ =>
            (1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s) := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).2.2,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hfn]
      refine hd_g33.congr_deriv ?_
      rw [hDel0]
      dsimp only [Sig_s]
      rw [hr0]
      unfold cylPhi1_1D cylKerrK33_1D unitKerrRPlus unitKerrSpin
      simp only [mkVec4_one]
      field_simp [hb2_ne, hSig_ne]; ring
  -- Combine `h1D_eval`, `hpb_tang_eq`, `hΨ₁_pb`, `hΨ₂_pb` with `linStages_alg_pull2D_gen`:
  have hchain : ∀ {a d : Fin 4}, a ≠ 0 → d ≠ 0 →
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) p =
        ∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 (cylToStereo4 c) p α a *
            pderiv4 0 (fun y => h1_S y α β) (cylToStereo4 c p) *
            jacobianMat4 (cylToStereo4 c) p β d :=
    fun ha hd => (hΨ₂_pb _ _).symm.trans ((hpb_tang_eq ha hd).symm.trans (hΨ₁_pb _ _))
  have hsp_eq : cylToStereo4 c p = projH4 (cylToStereo4 c x) := (projH4_cylToStereo4 c x).symm
  have hjac_p : jacobianMat4 (cylToStereo4 c) p =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylJac22 c x, cylJac23 c x;
         0, 0, cylJac32 c x, cylJac33 c x] := by
    have hj := jacobianMat4_cylToStereo4 c hp_band
    simpa [p, projH4_two, projH4_three, cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho]
      using hj
  have hp_x : kerrExpWeight b 1 p = kerrExpWeight b 1 x ∧ p 2 = x 2 :=
    ⟨kerrExpWeight_projH4 b 1 x, projH4_two x⟩
  obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hx_band
  have hst0 := cylPullback_unitKerrVacJet_stage0_on b hb c hx_band
  dsimp only at hst0
  obtain ⟨_, hg22_0, hg23_0, hg33_0⟩ := hst0
  have hΔS_ne : (unitKerrVacJet b hb c).g22 (cylToStereo4 c x) *
      (unitKerrVacJet b hb c).g33 (cylToStereo4 c x) -
      ((unitKerrVacJet b hb c).g23 (cylToStereo4 c x)) ^ 2 ≠ 0 := by
    have hcg_x := unitKerrSlice_collarG_eq b (le_of_lt hb) c (cylToStereo4 c x)
    dsimp only at hcg_x
    obtain ⟨e22, e23, e33⟩ := hcg_x
    dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e22, e23, e33, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 hΔS_ne
  dsimp only at halg
  -- Symmetrize `h1_S` `(1, 2)` vs `(2, 1)`:
  set s2_S := pderiv4 0 (fun y => h1_S y 1 2) (cylToStereo4 c p)
  set s3_S := pderiv4 0 (fun y => h1_S y 1 3) (cylToStereo4 c p)
  set k22_S := pderiv4 0 (fun y => h1_S y 2 2) (cylToStereo4 c p)
  set k23_S := pderiv4 0 (fun y => h1_S y 2 3) (cylToStereo4 c p)
  set k32_S := pderiv4 0 (fun y => h1_S y 3 2) (cylToStereo4 c p)
  set k33_S := pderiv4 0 (fun y => h1_S y 3 3) (cylToStereo4 c p)
  have hk23_symm : k32_S = k23_S := by
    dsimp [k32_S, k23_S]
    let Ω_S := {y ∈ cylH4 0 2 | collarPhiDeg1 1 κ g_K Φ₀ y ∈ kerrPositiveRadiusDomain4}
    have hΩS_open : IsOpen Ω_S :=
      isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 0 2) hS.isOpen_UK
        (contDiffOn_collarBase2 hS 1).1.continuousOn
    have hsp_ΩS : cylToStereo4 c p ∈ Ω_S :=
      ⟨mapsTo_cylToStereo4_cylH4_02 c hp_slab, hp_Uw.2.2⟩
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hΩS_open.mem_nhds hsp_ΩS] with y hy
    have hsym_y := (hS.gK_symm (collarPhiDeg1 1 κ g_K Φ₀ y) hy.2)
    dsimp only [h1_S]
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have heq_g : g_K (collarPhiDeg1 1 κ g_K Φ₀ y) ν μ = g_K (collarPhiDeg1 1 κ g_K Φ₀ y) μ ν :=
      (hsym_y.apply ν μ).symm
    rw [heq_g]
    ring
  have hs12_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 1 2) p =
      cylJac22 c x * s2_S + cylJac32 c x * s3_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, s2_S, s3_S]
    ring
  have hs13_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 1 3) p =
      cylJac23 c x * s2_S + cylJac33 c x * s3_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, s2_S, s3_S]
    ring
  have hk22_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 2 2) p =
      (cylJac22 c x) ^ 2 * k22_S + 2 * cylJac22 c x * cylJac32 c x * k23_S +
        (cylJac32 c x) ^ 2 * k33_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, k22_S, k23_S, k32_S, k33_S, hk23_symm]
    ring
  have hk23_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 2 3) p =
      cylJac22 c x * cylJac23 c x * k22_S +
        (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * k23_S +
        cylJac32 c x * cylJac33 c x * k33_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, k22_S, k23_S, k32_S, k33_S, hk23_symm]
    ring
  have hk33_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 3 3) p =
      (cylJac23 c x) ^ 2 * k22_S + 2 * cylJac23 c x * cylJac33 c x * k23_S +
        (cylJac33 c x) ^ 2 * k33_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, k22_S, k23_S, k32_S, k33_S, hk23_symm]
    ring
  obtain ⟨e12, e13, e22, e23, e33⟩ := h1D_eval
  have hlt_x := abs_lt.mp hx_band
  have h1mz2_ne : 1 - (x 2) ^ 2 ≠ 0 := by
    have h1m : 1 - x 2 ≠ 0 := by linarith [hlt_x.2]
    have h1p : 1 + x 2 ≠ 0 := by linarith [hlt_x.1]
    have hfac : 1 - (x 2) ^ 2 = (1 - x 2) * (1 + x 2) := by ring
    rw [hfac]; exact mul_ne_zero h1m h1p
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * (x 2) ^ 2 ≠ 0 := by positivity
  have hb_alg := halg.2.2.1 s2_S s3_S
  dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33] at hg22_0 hg23_0 hg33_0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `b12`:
    have hb1 := hb_alg.1
    rw [← hg22_0, ← hg23_0, ← hg33_0, ← hs12_eq, ← hs13_eq, e12, e13, hp_x.1, hp_x.2] at hb1
    dsimp only [unitKerrVacJet, doubleNullCubicCollarJet4] at hb1
    dsimp only [J_P, cylPullbackJetData4, cylPullVec2, unitKerrVacJet, doubleNullCubicCollarJet4,
      collarB12, collarB13, collarDelta0]
    simp only [← hsp_eq, s2_S, s3_S, h1_S, g_K, Φ₀, κ] at hb1 ⊢
    rw [← hb1]
    dsimp [J_C, cylUnitKerrVacJet, cylKerrG22_1D, cylKerrG33_1D, cylKerrB12_1D]
    field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
  · -- `b13`:
    have hb2 := hb_alg.2
    rw [← hg22_0, ← hg23_0, ← hg33_0, ← hs12_eq, ← hs13_eq, e12, e13, hp_x.1, hp_x.2] at hb2
    dsimp only [unitKerrVacJet, doubleNullCubicCollarJet4] at hb2
    dsimp only [J_P, cylPullbackJetData4, cylPullVec3, unitKerrVacJet, doubleNullCubicCollarJet4,
      collarB12, collarB13, collarDelta0]
    simp only [← hsp_eq, s2_S, s3_S, h1_S, g_K, Φ₀, κ] at hb2 ⊢
    rw [← hb2]
    dsimp [J_C, cylUnitKerrVacJet, cylKerrG22_1D, cylKerrG33_1D, cylKerrB13_1D]
    field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
  · -- `k22`:
    dsimp [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym22, unitKerrVacJet,
      doubleNullCubicCollarJet4, collarK22, collarK23, collarK33]
    rw [← hsp_eq]
    change kerrExpWeight b 1 x * cylKerrK22_1D b (x 2) =
      (cylJac22 c x) ^ 2 * k22_S + 2 * cylJac22 c x * cylJac32 c x * k23_S +
        (cylJac32 c x) ^ 2 * k33_S
    rw [← hk22_eq, e22, hp_x.1, hp_x.2]
  · -- `k23`:
    dsimp [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym23, unitKerrVacJet,
      doubleNullCubicCollarJet4, collarK22, collarK23, collarK33]
    rw [← hsp_eq]
    change kerrExpWeight b 1 x * cylKerrK23_1D b (x 2) =
      cylJac22 c x * cylJac23 c x * k22_S +
        (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * k23_S +
        cylJac32 c x * cylJac33 c x * k33_S
    rw [← hk23_eq, e23, hp_x.1, hp_x.2]
  · -- `k33`:
    dsimp [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym33, unitKerrVacJet,
      doubleNullCubicCollarJet4, collarK22, collarK23, collarK33]
    rw [← hsp_eq]
    change kerrExpWeight b 1 x * cylKerrK33_1D b (x 2) =
      (cylJac23 c x) ^ 2 * k22_S + 2 * cylJac23 c x * cylJac33 c x * k23_S +
        (cylJac33 c x) ^ 2 * k33_S
    rw [← hk33_eq, e33, hp_x.1, hp_x.2]

end TruthMines.SubextremalKerrHorizonGluing
