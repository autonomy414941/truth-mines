module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import TruthMines.NavierStokesLeiLinRadius.SolenoidalTensorDuality

/-!
# Collision-Free Orthogonal Two-Arc Lacunary Lower Bound on `𝕋³`

Constructs an explicit finite-support, mean-zero, divergence-free, Hermitian reality-symmetric
velocity family `u_{N, L}` on the periodic 3D torus `𝕋³ = (ℝ / 2πℤ)³` supported on two orthogonal
lacunary lattice arcs

* Arc 1 (`0 ≤ m < N`): `p_m = (3 L, 4^m, 4^m) ∈ ℤ³ \ {0}`,
  `a_m = (-4^m, 0, 3 L) / √(9 L² + 16^m) ∈ ℝ³ ⊂ ℂ³`,
* Arc 2 (`0 ≤ n < N`): `q_n = (4^{N+n}, 2 L, 4^{N+n}) ∈ ℤ³ \ {0}`,
  `b_n = (2 L, -4^{N+n}, 0) / √(4 L² + 16^{N+n}) ∈ ℝ³ ⊂ ℂ³`,

whose pairwise output wavevectors `u + v` decompose into collision-free cross modes
`±p_m ± q_n`, Arc-1 self-differences `p_{m'} - p_m`, and Arc-2 self-differences `q_{n'} - q_n`.
As `L = N · 4^{2N}` and `N → ∞`, the bilinear ratio `‖𝒩_{𝕋³}(u)‖_{𝒳⁻¹} / (‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹})`
approaches

`twoArcLacunaryConstant = 3 / 25 + 18 / (25 √13) ≈ 0.3196920706 > 31969 / 100000`,

providing an independent periodic (`𝕋³`) lower bound complementing the `11 / 32` upper bound
(note that Zhang & Liu's integrated-ratio question was posed on `ℝ³`) and bracketing the optimal
periodic 3D Navier–Stokes critical Lei–Lin bilinear constant `C_opt(𝕋³)` inside
`[3 / 25 + 18 / (25 √13), 11 / 32] ⊂ (0.31969, 0.34375]` (leaving a gap of `≈ 0.02406`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.NavierStokesLeiLinRadius

/-- Asymptotic critical Lei–Lin bilinear lower-bound constant
`3 / 25 + 18 / (25 √13) ≈ 0.3196920706` achieved by the collision-free orthogonal two-arc
lacunary family on `𝕋³`. -/
noncomputable def twoArcLacunaryConstant : ℝ :=
  3 / 25 + 18 / (25 * Real.sqrt 13)

/-- Strict decimal lower bound `31969 / 100000 < 3 / 25 + 18 / (25 √13)`. -/
theorem lacunary_constant_gt_31969_div_100000 :
    (31969 : ℝ) / 100000 < twoArcLacunaryConstant := by
  unfold twoArcLacunaryConstant
  have hs13 : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsub : (31969 : ℝ) / 100000 - 3 / 25 = 19969 / 100000 := by norm_num
  suffices h : (19969 : ℝ) / 100000 < 18 / (25 * Real.sqrt 13) by linarith
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have hlt_sq : (19969 * (25 * Real.sqrt 13)) ^ 2 < (18 * 100000 : ℝ) ^ 2 := by
    nlinarith [hsq]
  nlinarith [sq_nonneg (19969 * (25 * Real.sqrt 13) + 1800000)]

/-- Strict separation `twoArcLacunaryConstant < 11 / 32` between the periodic two-arc lacunary
lower bound and the `11 / 32` solenoidal tensor-duality upper bound. -/
theorem twoArcLacunaryConstant_lt_11_div_32 :
    twoArcLacunaryConstant < (11 : ℝ) / 32 := by
  unfold twoArcLacunaryConstant
  have hs13 : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  suffices h : 18 / (25 * Real.sqrt 13) < (179 : ℝ) / 800 by linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hlt_sq : (18 * 800 : ℝ) ^ 2 < (179 * (25 * Real.sqrt 13)) ^ 2 := by
    nlinarith [hsq]
  nlinarith [sq_nonneg (14400 + 179 * (25 * Real.sqrt 13))]

/-! ## Base-4 Lacunary Uniqueness and Two-Arc Lattice Mode Indexing -/

private theorem pow4_pos_int (a : ℕ) : (0 : ℤ) < (4 ^ a : ℤ) := by
  have : 0 < 4 ^ a := Nat.pow_pos (by decide)
  exact_mod_cast this

private theorem pow4_lt_int {a b : ℕ} (h : a < b) : (4 ^ a : ℤ) < (4 ^ b : ℤ) := by
  have : 4 ^ a < 4 ^ b := Nat.pow_lt_pow_right (by decide) h
  exact_mod_cast this

private theorem pow4_inj_int {a b : ℕ} (h : (4 ^ a : ℤ) = (4 ^ b : ℤ)) : a = b := by
  have hnat : 4 ^ a = 4 ^ b := by exact_mod_cast h
  exact Nat.pow_right_injective (by decide : 2 ≤ 4) hnat

private theorem pow4_sub_inj_gt {a b c d : ℕ}
    (hba : b < a) (hdc : d < c)
    (heq : (4 ^ a : ℤ) - (4 ^ b : ℤ) = (4 ^ c : ℤ) - (4 ^ d : ℤ)) :
    a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with hlt | rfl | hgt
    · -- a + 1 ≤ c implies 4^c - 4^d ≥ 3 * 4^(c - 1) ≥ 3 * 4^a > 4^a > 4^a - 4^b
      have hc1 : a ≤ c - 1 := Nat.le_sub_one_of_lt hlt
      have hdc1 : d ≤ c - 1 := Nat.le_sub_one_of_lt hdc
      have hpow_d : (4 ^ d : ℤ) ≤ (4 ^ (c - 1) : ℤ) := by
        have : 4 ^ d ≤ 4 ^ (c - 1) := Nat.pow_le_pow_right (by decide) hdc1
        exact_mod_cast this
      have hpow_a : (4 ^ a : ℤ) ≤ (4 ^ (c - 1) : ℤ) := by
        have : 4 ^ a ≤ 4 ^ (c - 1) := Nat.pow_le_pow_right (by decide) hc1
        exact_mod_cast this
      have hc_split : (4 ^ c : ℤ) = 4 * (4 ^ (c - 1) : ℤ) := by
        have h1 : c = (c - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hlt)).symm
        conv_lhs => rw [h1, pow_succ, mul_comm]
      have hpb : (0 : ℤ) < (4 ^ b : ℤ) := pow4_pos_int b
      have hpa : (0 : ℤ) < (4 ^ a : ℤ) := pow4_pos_int a
      linarith
    · rfl
    · have ha1 : c ≤ a - 1 := Nat.le_sub_one_of_lt hgt
      have hba1 : b ≤ a - 1 := Nat.le_sub_one_of_lt hba
      have hpow_b : (4 ^ b : ℤ) ≤ (4 ^ (a - 1) : ℤ) := by
        have : 4 ^ b ≤ 4 ^ (a - 1) := Nat.pow_le_pow_right (by decide) hba1
        exact_mod_cast this
      have hpow_c : (4 ^ c : ℤ) ≤ (4 ^ (a - 1) : ℤ) := by
        have : 4 ^ c ≤ 4 ^ (a - 1) := Nat.pow_le_pow_right (by decide) ha1
        exact_mod_cast this
      have ha_split : (4 ^ a : ℤ) = 4 * (4 ^ (a - 1) : ℤ) := by
        have h1 : a = (a - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hgt)).symm
        conv_lhs => rw [h1, pow_succ, mul_comm]
      have hpd : (0 : ℤ) < (4 ^ d : ℤ) := pow4_pos_int d
      have hpc : (0 : ℤ) < (4 ^ c : ℤ) := pow4_pos_int c
      linarith
  subst hac
  refine ⟨rfl, pow4_inj_int (by linarith)⟩

private theorem pow4_sub_inj {a b c d : ℕ}
    (hab : a ≠ b) (heq : (4 ^ a : ℤ) - (4 ^ b : ℤ) = (4 ^ c : ℤ) - (4 ^ d : ℤ)) :
    a = c ∧ b = d := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hneg : (4 ^ a : ℤ) - (4 ^ b : ℤ) < 0 := sub_neg.mpr (pow4_lt_int hlt)
    have hcd_neg : (4 ^ c : ℤ) - (4 ^ d : ℤ) < 0 := by linarith
    have hcd_lt : c < d := by
      by_contra hge
      have hle : d ≤ c := le_of_not_gt hge
      have : (4 ^ d : ℤ) ≤ (4 ^ c : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hle
      linarith
    obtain ⟨hbd, hac⟩ := pow4_sub_inj_gt hlt hcd_lt (by linarith)
    exact ⟨hac, hbd⟩
  · have hpos : 0 < (4 ^ a : ℤ) - (4 ^ b : ℤ) := sub_pos.mpr (pow4_lt_int hgt)
    have hcd_pos : 0 < (4 ^ c : ℤ) - (4 ^ d : ℤ) := by linarith
    have hdc_lt : d < c := by
      by_contra hge
      have hle : c ≤ d := le_of_not_gt hge
      have : (4 ^ c : ℤ) ≤ (4 ^ d : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hle
      linarith
    exact pow4_sub_inj_gt hgt hdc_lt heq

/-- Index type for the `4 N` active wavevectors `±p_m` and `±q_n` of the two-arc lacunary field. -/
inductive LacunaryModeIdx (N : ℕ) : Type
  | arc1Pos (m : Fin N)
  | arc1Neg (m : Fin N)
  | arc2Pos (n : Fin N)
  | arc2Neg (n : Fin N)
  deriving DecidableEq

private def negLacunaryIdx {N : ℕ} : LacunaryModeIdx N → LacunaryModeIdx N
  | .arc1Pos m => .arc1Neg m
  | .arc1Neg m => .arc1Pos m
  | .arc2Pos n => .arc2Neg n
  | .arc2Neg n => .arc2Pos n

private theorem negLacunaryIdx_involutive {N : ℕ} :
    Function.Involutive (@negLacunaryIdx N) := by
  intro idx; cases idx <;> rfl

def lacunaryIdxFinset (N : ℕ) : Finset (LacunaryModeIdx N) :=
  (Finset.univ.image LacunaryModeIdx.arc1Pos) ∪
  (Finset.univ.image LacunaryModeIdx.arc1Neg) ∪
  (Finset.univ.image LacunaryModeIdx.arc2Pos) ∪
  (Finset.univ.image LacunaryModeIdx.arc2Neg)

private theorem mem_lacunaryIdxFinset {N : ℕ} (idx : LacunaryModeIdx N) :
    idx ∈ lacunaryIdxFinset N := by
  unfold lacunaryIdxFinset
  cases idx <;> simp

def arc1BaseWave (L m : ℕ) : Wavevector :=
  ![(3 * (L : ℤ)), (4 ^ m : ℤ), (4 ^ m : ℤ)]

def arc2BaseWave (L r : ℕ) : Wavevector :=
  ![(4 ^ r : ℤ), (2 * (L : ℤ)), (4 ^ r : ℤ)]

def lacunaryWave (N L : ℕ) : LacunaryModeIdx N → Wavevector
  | .arc1Pos m => arc1BaseWave L m.1
  | .arc1Neg m => -arc1BaseWave L m.1
  | .arc2Pos n => arc2BaseWave L (N + n.1)
  | .arc2Neg n => -arc2BaseWave L (N + n.1)

noncomputable def arc1Amp (L m : ℕ) : Vec3C :=
  let den := Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m : ℕ) : ℝ) ^ 2)
  fun j => (((![-(((4 ^ m : ℕ) : ℝ)), 0, 3 * (L : ℝ)] j) / den : ℝ) : ℂ)

noncomputable def arc2Amp (L r : ℕ) : Vec3C :=
  let den := Real.sqrt (4 * (L : ℝ) ^ 2 + ((4 ^ r : ℕ) : ℝ) ^ 2)
  fun j => (((![2 * (L : ℝ), -(((4 ^ r : ℕ) : ℝ)), 0] j) / den : ℝ) : ℂ)

noncomputable def lacunaryAmp (N L : ℕ) : LacunaryModeIdx N → Vec3C
  | .arc1Pos m => arc1Amp L m.1
  | .arc1Neg m => arc1Amp L m.1
  | .arc2Pos n => arc2Amp L (N + n.1)
  | .arc2Neg n => arc2Amp L (N + n.1)

/-- Explicit finite-support two-arc lacunary Fourier velocity field on `𝕋³`. -/
noncomputable def lacunaryVelocity (N L : ℕ) (k : Wavevector) : Vec3C :=
  ∑ idx ∈ lacunaryIdxFinset N,
    if k = lacunaryWave N L idx then lacunaryAmp N L idx else 0

private theorem pow4_lt_B {N r : ℕ} (hr : r < 2 * N) : (4 ^ r : ℤ) < (4 ^ (2 * N) : ℤ) :=
  pow4_lt_int hr

private theorem lacunaryWave_negIdx (N L : ℕ) (idx : LacunaryModeIdx N) :
    lacunaryWave N L (negLacunaryIdx idx) = -lacunaryWave N L idx := by
  cases idx <;> simp [negLacunaryIdx, lacunaryWave]

private theorem lacunaryAmp_negIdx (N L : ℕ) (idx : LacunaryModeIdx N) :
    lacunaryAmp N L (negLacunaryIdx idx) = lacunaryAmp N L idx := by
  cases idx <;> rfl

private theorem lacunaryAmp_conj (N L : ℕ) (idx : LacunaryModeIdx N) :
    conjVec (lacunaryAmp N L idx) = lacunaryAmp N L idx := by
  cases idx <;> {
    ext j; unfold conjVec lacunaryAmp arc1Amp arc2Amp
    simp [Complex.conj_ofReal]
  }

private theorem lacunaryAmp_norm {N L : ℕ} (hL : 1 ≤ L) (idx : LacunaryModeIdx N) :
    cVecNorm (lacunaryAmp N L idx) = 1 := by
  have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  cases idx with
  | arc1Pos m | arc1Neg m =>
    dsimp [lacunaryAmp]
    have hden_pos : 0 < 9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2 := by positivity
    have hsq : cVecNormSq (arc1Amp L m.1) = 1 := by
      unfold cVecNormSq arc1Amp
      rw [Fin.sum_univ_three]
      simp only [Complex.normSq_ofReal]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change (-((4 ^ m.1 : ℕ) : ℝ) / Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2)) *
          (-((4 ^ m.1 : ℕ) : ℝ) / Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2)) +
        (0 / Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2)) *
          (0 / Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2)) +
        (3 * (L : ℝ) / Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2)) *
          (3 * (L : ℝ) / Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2)) = 1
      have hsr_ne : Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hden_pos)
      have hsr_sq : Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2) ^ 2 =
          9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2 := Real.sq_sqrt (le_of_lt hden_pos)
      field_simp [hsr_ne]; linear_combination -hsr_sq
    unfold cVecNorm; rw [hsq, Real.sqrt_one]
  | arc2Pos n | arc2Neg n =>
    dsimp [lacunaryAmp]
    have hden_pos : 0 < 4 * (L : ℝ) ^ 2 + ((4 ^ (N + n.1) : ℕ) : ℝ) ^ 2 := by positivity
    have hsq : cVecNormSq (arc2Amp L (N + n.1)) = 1 := by
      unfold cVecNormSq arc2Amp
      rw [Fin.sum_univ_three]
      simp only [Complex.normSq_ofReal]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      set sr2 := Real.sqrt (4 * (L : ℝ) ^ 2 + ((4 ^ (N + n.1) : ℕ) : ℝ) ^ 2)
      change (2 * (L : ℝ) / sr2) * (2 * (L : ℝ) / sr2) +
        (-((4 ^ (N + n.1) : ℕ) : ℝ) / sr2) * (-((4 ^ (N + n.1) : ℕ) : ℝ) / sr2) +
        (0 / sr2) * (0 / sr2) = 1
      have hsr_ne : sr2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hden_pos)
      have hsr_sq : sr2 ^ 2 = 4 * (L : ℝ) ^ 2 + ((4 ^ (N + n.1) : ℕ) : ℝ) ^ 2 :=
        Real.sq_sqrt (le_of_lt hden_pos)
      field_simp [hsr_ne]; linear_combination -hsr_sq
    unfold cVecNorm; rw [hsq, Real.sqrt_one]

private theorem lacunaryAmp_divFree (N L : ℕ) (idx : LacunaryModeIdx N) :
    realComplexDot (intToRealVec (lacunaryWave N L idx)) (lacunaryAmp N L idx) = 0 := by
  cases idx with
  | arc1Pos m =>
    unfold realComplexDot intToRealVec lacunaryWave arc1BaseWave lacunaryAmp arc1Amp
    rw [Fin.sum_univ_three]
    change ((3 * (L : ℤ) : ℤ) : ℂ) * (((-((4 ^ m.1 : ℕ) : ℝ)) / _ : ℝ) : ℂ) +
      ((4 ^ m.1 : ℤ) : ℂ) * ((0 / _ : ℝ) : ℂ) +
      ((4 ^ m.1 : ℤ) : ℂ) * (((3 * (L : ℝ)) / _ : ℝ) : ℂ) = 0
    push_cast; ring
  | arc1Neg m =>
    unfold realComplexDot intToRealVec lacunaryWave arc1BaseWave lacunaryAmp arc1Amp
    rw [Fin.sum_univ_three]
    change ((-(3 * (L : ℤ)) : ℤ) : ℂ) * (((-((4 ^ m.1 : ℕ) : ℝ)) / _ : ℝ) : ℂ) +
      ((-(4 ^ m.1 : ℤ)) : ℤ) * ((0 / _ : ℝ) : ℂ) +
      ((-(4 ^ m.1 : ℤ)) : ℤ) * (((3 * (L : ℝ)) / _ : ℝ) : ℂ) = 0
    push_cast; ring
  | arc2Pos n =>
    unfold realComplexDot intToRealVec lacunaryWave arc2BaseWave lacunaryAmp arc2Amp
    rw [Fin.sum_univ_three]
    change ((4 ^ (N + n.1) : ℤ) : ℂ) * (((2 * (L : ℝ)) / _ : ℝ) : ℂ) +
      ((2 * (L : ℤ) : ℤ) : ℂ) * (((-((4 ^ (N + n.1) : ℕ) : ℝ)) / _ : ℝ) : ℂ) +
      ((4 ^ (N + n.1) : ℤ) : ℂ) * ((0 / _ : ℝ) : ℂ) = 0
    push_cast; ring
  | arc2Neg n =>
    unfold realComplexDot intToRealVec lacunaryWave arc2BaseWave lacunaryAmp arc2Amp
    rw [Fin.sum_univ_three]
    change ((-(4 ^ (N + n.1) : ℤ)) : ℤ) * (((2 * (L : ℝ)) / _ : ℝ) : ℂ) +
      ((-(2 * (L : ℤ))) : ℤ) * (((-((4 ^ (N + n.1) : ℕ) : ℝ)) / _ : ℝ) : ℂ) +
      ((-(4 ^ (N + n.1) : ℤ)) : ℤ) * ((0 / _ : ℝ) : ℂ) = 0
    push_cast; ring

private theorem lacunaryWave_ne_zero {N L : ℕ} (hL : 1 ≤ L) (idx : LacunaryModeIdx N) :
    lacunaryWave N L idx ≠ 0 := by
  have hLZ : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  intro h0
  cases idx with
  | arc1Pos m =>
    have := congrFun h0 0; dsimp [lacunaryWave, arc1BaseWave] at this; linarith
  | arc1Neg m =>
    have := congrFun h0 0; dsimp [lacunaryWave, arc1BaseWave] at this; linarith
  | arc2Pos n =>
    have := congrFun h0 1; dsimp [lacunaryWave, arc2BaseWave] at this; linarith
  | arc2Neg n =>
    have := congrFun h0 1; dsimp [lacunaryWave, arc2BaseWave] at this; linarith

private theorem lacunaryWave_coord_bounds {N L : ℕ} (_hL : 4 ^ (2 * N) ≤ L)
    (idx : LacunaryModeIdx N) :
    match idx with
    | .arc1Pos _ =>
      lacunaryWave N L idx 0 = 3 * (L : ℤ) ∧
      0 < lacunaryWave N L idx 1 ∧ lacunaryWave N L idx 1 < (4 ^ (2 * N) : ℤ)
    | .arc1Neg _ =>
      lacunaryWave N L idx 0 = -(3 * (L : ℤ)) ∧
      -(4 ^ (2 * N) : ℤ) < lacunaryWave N L idx 1 ∧ lacunaryWave N L idx 1 < 0
    | .arc2Pos _ =>
      0 < lacunaryWave N L idx 0 ∧ lacunaryWave N L idx 0 < (4 ^ (2 * N) : ℤ) ∧
      lacunaryWave N L idx 1 = 2 * (L : ℤ)
    | .arc2Neg _ =>
      -(4 ^ (2 * N) : ℤ) < lacunaryWave N L idx 0 ∧ lacunaryWave N L idx 0 < 0 ∧
      lacunaryWave N L idx 1 = -(2 * (L : ℤ)) := by
  cases idx with
  | arc1Pos m =>
    have hm : m.1 < 2 * N := by omega
    exact ⟨rfl, pow4_pos_int m.1, pow4_lt_B hm⟩
  | arc1Neg m =>
    have hm : m.1 < 2 * N := by omega
    have hp := pow4_pos_int m.1
    have hlt := pow4_lt_B hm
    change -(3 * (L : ℤ)) = -(3 * (L : ℤ)) ∧ -(4 ^ (2 * N) : ℤ) < -(4 ^ m.1 : ℤ) ∧
      -(4 ^ m.1 : ℤ) < 0
    exact ⟨rfl, by linarith, by linarith⟩
  | arc2Pos n =>
    have hn : N + n.1 < 2 * N := by omega
    exact ⟨pow4_pos_int (N + n.1), pow4_lt_B hn, rfl⟩
  | arc2Neg n =>
    have hn : N + n.1 < 2 * N := by omega
    have hp := pow4_pos_int (N + n.1)
    have hlt := pow4_lt_B hn
    change -(4 ^ (2 * N) : ℤ) < -(4 ^ (N + n.1) : ℤ) ∧ -(4 ^ (N + n.1) : ℤ) < 0 ∧
      -(2 * (L : ℤ)) = -(2 * (L : ℤ))
    exact ⟨by linarith, by linarith, rfl⟩

private theorem lacunaryWave_injective {N L : ℕ} (hL : 4 ^ (2 * N) ≤ L) :
    Function.Injective (lacunaryWave N L) := by
  have hBL : (4 ^ (2 * N) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have hB1 : (1 : ℤ) ≤ (4 ^ (2 * N) : ℤ) := pow4_pos_int (2 * N)
  intro i1 i2 heq
  have hc0 := congrFun heq 0
  have hc1 := congrFun heq 1
  have hb1 := lacunaryWave_coord_bounds hL i1
  have hb2 := lacunaryWave_coord_bounds hL i2
  cases i1 with
  | arc1Pos m1 =>
    cases i2 with
    | arc1Pos m2 =>
      dsimp [lacunaryWave, arc1BaseWave] at hc1
      exact congrArg LacunaryModeIdx.arc1Pos (Fin.ext (pow4_inj_int hc1))
    | arc1Neg m2 => dsimp at hb1 hb2; linarith
    | arc2Pos n2 => dsimp at hb1 hb2; linarith
    | arc2Neg n2 => dsimp at hb1 hb2; linarith
  | arc1Neg m1 =>
    cases i2 with
    | arc1Pos m2 => dsimp at hb1 hb2; linarith
    | arc1Neg m2 =>
      dsimp [lacunaryWave, arc1BaseWave] at hc1
      exact congrArg LacunaryModeIdx.arc1Neg (Fin.ext (pow4_inj_int (by linarith)))
    | arc2Pos n2 => dsimp at hb1 hb2; linarith
    | arc2Neg n2 => dsimp at hb1 hb2; linarith
  | arc2Pos n1 =>
    cases i2 with
    | arc1Pos m2 => dsimp at hb1 hb2; linarith
    | arc1Neg m2 => dsimp at hb1 hb2; linarith
    | arc2Pos n2 =>
      dsimp [lacunaryWave, arc2BaseWave] at hc0
      have hN := pow4_inj_int hc0
      exact congrArg LacunaryModeIdx.arc2Pos (Fin.ext (by omega))
    | arc2Neg n2 => dsimp at hb1 hb2; linarith
  | arc2Neg n1 =>
    cases i2 with
    | arc1Pos m2 => dsimp at hb1 hb2; linarith
    | arc1Neg m2 => dsimp at hb1 hb2; linarith
    | arc2Pos n2 => dsimp at hb1 hb2; linarith
    | arc2Neg n2 =>
      change -(4 ^ (N + n1.1) : ℤ) = -(4 ^ (N + n2.1) : ℤ) at hc0
      have hN : N + n1.1 = N + n2.1 := pow4_inj_int (by omega : (4 ^ (N + n1.1) : ℤ) = 4 ^ (N + n2.1))
      exact congrArg LacunaryModeIdx.arc2Neg (Fin.ext (by omega))


/-! ## Basic Structural Properties and Lei–Lin Norm Upper Bounds of `lacunaryVelocity` -/

private theorem sum_lacunaryIdxFinset {α : Type*} [AddCommMonoid α] (N : ℕ)
    (f : LacunaryModeIdx N → α) :
    ∑ idx ∈ lacunaryIdxFinset N, f idx =
      (∑ m : Fin N, f (.arc1Pos m)) + (∑ m : Fin N, f (.arc1Neg m)) +
      (∑ n : Fin N, f (.arc2Pos n)) + (∑ n : Fin N, f (.arc2Neg n)) := by
  set s1 : Finset (LacunaryModeIdx N) := Finset.univ.image LacunaryModeIdx.arc1Pos
  set s2 : Finset (LacunaryModeIdx N) := Finset.univ.image LacunaryModeIdx.arc1Neg
  set s3 : Finset (LacunaryModeIdx N) := Finset.univ.image LacunaryModeIdx.arc2Pos
  set s4 : Finset (LacunaryModeIdx N) := Finset.univ.image LacunaryModeIdx.arc2Neg
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨m1, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨m2, _, h⟩; cases h
  have hd12_3 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]; intro x hx12 hx3
    rcases Finset.mem_image.mp hx3 with ⟨n, _, rfl⟩
    rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨m, _, h⟩; cases h
    · rcases Finset.mem_image.mp hx2 with ⟨m, _, h⟩; cases h
  have hd123_4 : Disjoint (s1 ∪ s2 ∪ s3) s4 := by
    rw [Finset.disjoint_left]; intro x hx123 hx4
    rcases Finset.mem_image.mp hx4 with ⟨n, _, rfl⟩
    rcases Finset.mem_union.mp hx123 with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨m, _, h⟩; cases h
      · rcases Finset.mem_image.mp hx2 with ⟨m, _, h⟩; cases h
    · rcases Finset.mem_image.mp hx3 with ⟨n', _, h⟩; cases h
  change ∑ idx ∈ s1 ∪ s2 ∪ s3 ∪ s4, f idx = _
  rw [Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  rw [Finset.sum_image (fun _ _ _ _ h => LacunaryModeIdx.arc1Pos.inj h),
    Finset.sum_image (fun _ _ _ _ h => LacunaryModeIdx.arc1Neg.inj h),
    Finset.sum_image (fun _ _ _ _ h => LacunaryModeIdx.arc2Pos.inj h),
    Finset.sum_image (fun _ _ _ _ h => LacunaryModeIdx.arc2Neg.inj h)]

private theorem one_le_of_pow4_le {N L : ℕ} (hL : 4 ^ (2 * N) ≤ L) : 1 ≤ L :=
  le_trans (Nat.one_le_pow _ 4 (by decide)) hL

private theorem lacunaryVelocity_at_wave {N L : ℕ} (hL : 4 ^ (2 * N) ≤ L)
    (idx : LacunaryModeIdx N) :
    lacunaryVelocity N L (lacunaryWave N L idx) = lacunaryAmp N L idx := by
  unfold lacunaryVelocity
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hj
    have hne : lacunaryWave N L idx ≠ lacunaryWave N L j := fun h =>
      hj ((lacunaryWave_injective hL h).symm)
    simp [hne]
  · intro hnot; exact absurd (mem_lacunaryIdxFinset idx) hnot

private theorem lacunaryVelocity_outside {N L : ℕ} {k : Wavevector}
    (hk : k ∉ (lacunaryIdxFinset N).image (lacunaryWave N L)) :
    lacunaryVelocity N L k = 0 := by
  unfold lacunaryVelocity
  refine Finset.sum_eq_zero fun idx hidx => ?_
  have hne : k ≠ lacunaryWave N L idx := fun h =>
    hk (Finset.mem_image.mpr ⟨idx, hidx, h.symm⟩)
  simp [hne]

private theorem lacunaryVelocity_meanZero {N L : ℕ} (hL : 4 ^ (2 * N) ≤ L) :
    IsMeanZero (lacunaryVelocity N L) := by
  unfold IsMeanZero
  apply lacunaryVelocity_outside
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨idx, _, h0⟩
  exact lacunaryWave_ne_zero (one_le_of_pow4_le hL) idx h0

private theorem lacunaryVelocity_divFree (N L : ℕ) :
    IsTorusDivergenceFree (lacunaryVelocity N L) := by
  intro k
  unfold lacunaryVelocity realComplexDot
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun idx _ => ?_
  by_cases hk : k = lacunaryWave N L idx
  · subst hk
    simpa [realComplexDot] using lacunaryAmp_divFree N L idx
  · simp [hk]

private theorem lacunaryVelocity_realitySymmetric (N L : ℕ) :
    IsTorusRealitySymmetric (lacunaryVelocity N L) := by
  intro k
  unfold lacunaryVelocity
  have hconj_sum : conjVec (∑ idx ∈ lacunaryIdxFinset N,
      if k = lacunaryWave N L idx then lacunaryAmp N L idx else 0) =
      ∑ idx ∈ lacunaryIdxFinset N,
        if k = lacunaryWave N L idx then lacunaryAmp N L idx else 0 := by
    ext j; unfold conjVec
    simp only [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    by_cases hk : k = lacunaryWave N L idx
    · simp only [hk, ↓reduceIte]
      exact congrFun (lacunaryAmp_conj N L idx) j
    · simp [hk]
  rw [hconj_sum]
  refine Finset.sum_bij (fun idx _ => negLacunaryIdx idx) ?_ ?_ ?_ ?_
  · intro idx _; exact mem_lacunaryIdxFinset _
  · intro i1 _ i2 _ h; exact negLacunaryIdx_involutive.injective h
  · intro idx _; exact ⟨negLacunaryIdx idx, mem_lacunaryIdxFinset _, negLacunaryIdx_involutive idx⟩
  · intro idx _
    rw [lacunaryWave_negIdx, lacunaryAmp_negIdx]
    have hiff : (-k = lacunaryWave N L idx) ↔ (k = -lacunaryWave N L idx) := by
      constructor <;> (intro h; ext i; have := congrFun h i; dsimp at this ⊢; linarith)
    by_cases hk : k = -lacunaryWave N L idx
    · simp only [hk, neg_neg, ↓reduceIte]
    · have hk' : ¬ (-k = lacunaryWave N L idx) := mt hiff.mp hk
      simp only [hk', hk, ↓reduceIte]

private theorem lacunaryVelocity_summableXOne (N L : ℕ) :
    TorusSummableXOne (lacunaryVelocity N L) := by
  refine summable_of_ne_finset_zero (s := (lacunaryIdxFinset N).image (lacunaryWave N L))
    fun k hk => ?_
  rw [lacunaryVelocity_outside hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp

private theorem lacunaryVelocity_norms_pos {N L : ℕ} (hN : 1 ≤ N) (hL : 4 ^ (2 * N) ≤ L) :
    0 < torusXMinusOneNorm (lacunaryVelocity N L) ∧
      0 < torusXOneNorm (lacunaryVelocity N L) := by
  have hL1 : 1 ≤ L := one_le_of_pow4_le hL
  set idx0 : LacunaryModeIdx N := .arc1Pos ⟨0, hN⟩
  set k0 : Wavevector := lacunaryWave N L idx0
  have hk0_ne : k0 ≠ 0 := lacunaryWave_ne_zero hL1 idx0
  have hk0_R : intToRealVec k0 ≠ 0 := fun h => hk0_ne ((intToRealVec_eq_zero_iff k0).mp h)
  have hkn_pos : 0 < vecNorm (intToRealVec k0) := (vecNorm_pos_iff _).mpr hk0_R
  have huk0 : cVecNorm (lacunaryVelocity N L k0) = 1 := by
    rw [lacunaryVelocity_at_wave hL idx0, lacunaryAmp_norm hL1 idx0]
  have hu1 : TorusSummableXOne (lacunaryVelocity N L) := lacunaryVelocity_summableXOne N L
  have hum1 : TorusSummableXMinusOne (lacunaryVelocity N L) :=
    torusSummable_minusOne_of_zero (torusSummable_zero_of_one hu1)
  constructor
  · have hle := hum1.le_tsum k0 (fun p _ => by
      split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)])
    have hval : (if k0 = 0 then (0 : ℝ)
        else cVecNorm (lacunaryVelocity N L k0) / vecNorm (intToRealVec k0)) =
        1 / vecNorm (intToRealVec k0) := by simp [hk0_ne, huk0]
    have hpos : 0 < 1 / vecNorm (intToRealVec k0) := div_pos one_pos hkn_pos
    unfold torusXMinusOneNorm; linarith
  · have hle := hu1.le_tsum k0 (fun p _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)])
    have hval : (if k0 = 0 then (0 : ℝ)
        else vecNorm (intToRealVec k0) * cVecNorm (lacunaryVelocity N L k0)) =
        vecNorm (intToRealVec k0) := by simp [hk0_ne, huk0]
    unfold torusXOneNorm; linarith

private theorem arc1_wave_norm_bounds {N L : ℕ} (hN : 1 ≤ N) (hL : L = N * 4 ^ (2 * N))
    (m : Fin N) :
    3 * (L : ℝ) ≤ vecNorm (intToRealVec (arc1BaseWave L m.1)) ∧
      vecNorm (intToRealVec (arc1BaseWave L m.1)) ≤ 3 * (L : ℝ) + ((4 ^ (2 * N) : ℕ) : ℝ) := by
  set B : ℕ := 4 ^ (2 * N)
  have hBL : B ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left B hN
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by
    have : 0 < B := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hLR_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hBR_pos (by exact_mod_cast hBL)
  have hm_le_B : ((4 ^ m.1 : ℕ) : ℝ) ≤ (B : ℝ) := by
    have : 4 ^ m.1 ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hm_nn : (0 : ℝ) ≤ ((4 ^ m.1 : ℕ) : ℝ) := by positivity
  have hBL_R : (B : ℝ) ≤ (L : ℝ) := by exact_mod_cast hBL
  have hnsq : vecNormSq (intToRealVec (arc1BaseWave L m.1)) =
      9 * (L : ℝ) ^ 2 + 2 * ((4 ^ m.1 : ℕ) : ℝ) ^ 2 := by
    unfold vecNormSq vecDot intToRealVec arc1BaseWave
    rw [Fin.sum_univ_three]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  constructor
  · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * (L : ℝ))]
    apply Real.sqrt_le_sqrt
    rw [hnsq]; nlinarith [sq_nonneg ((4 ^ m.1 : ℕ) : ℝ)]
  · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * (L : ℝ) + (B : ℝ))]
    apply Real.sqrt_le_sqrt
    rw [hnsq]
    have hsq_le : ((4 ^ m.1 : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 :=
      pow_le_pow_left₀ hm_nn hm_le_B 2
    nlinarith

private theorem arc2_wave_norm_bounds {N L : ℕ} (hN : 1 ≤ N) (hL : L = N * 4 ^ (2 * N))
    (n : Fin N) :
    2 * (L : ℝ) ≤ vecNorm (intToRealVec (arc2BaseWave L (N + n.1))) ∧
      vecNorm (intToRealVec (arc2BaseWave L (N + n.1))) ≤
        2 * (L : ℝ) + ((4 ^ (2 * N) : ℕ) : ℝ) := by
  set B : ℕ := 4 ^ (2 * N)
  have hBL : B ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left B hN
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by
    have : 0 < B := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hLR_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hBR_pos (by exact_mod_cast hBL)
  have hn_le_B : ((4 ^ (N + n.1) : ℕ) : ℝ) ≤ (B : ℝ) := by
    have : 4 ^ (N + n.1) ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hn_nn : (0 : ℝ) ≤ ((4 ^ (N + n.1) : ℕ) : ℝ) := by positivity
  have hBL_R : (B : ℝ) ≤ (L : ℝ) := by exact_mod_cast hBL
  have hnsq : vecNormSq (intToRealVec (arc2BaseWave L (N + n.1))) =
      4 * (L : ℝ) ^ 2 + 2 * ((4 ^ (N + n.1) : ℕ) : ℝ) ^ 2 := by
    unfold vecNormSq vecDot intToRealVec arc2BaseWave
    rw [Fin.sum_univ_three]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  constructor
  · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))]
    apply Real.sqrt_le_sqrt
    rw [hnsq]; nlinarith [sq_nonneg ((4 ^ (N + n.1) : ℕ) : ℝ)]
  · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) + (B : ℝ))]
    apply Real.sqrt_le_sqrt
    rw [hnsq]
    have hsq_le : ((4 ^ (N + n.1) : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 :=
      pow_le_pow_left₀ hn_nn hn_le_B 2
    nlinarith

private theorem lacunaryVelocity_norm_product_le {N L : ℕ}
    (hN : 1 ≤ N) (hL : L = N * 4 ^ (2 * N)) :
    torusXMinusOneNorm (lacunaryVelocity N L) * torusXOneNorm (lacunaryVelocity N L) ≤
      (50 / 3 : ℝ) * (N : ℝ) ^ 2 + (20 / 3 : ℝ) * (N : ℝ) := by
  set B : ℕ := 4 ^ (2 * N)
  have hBL : B ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left B hN
  have hL1 : 1 ≤ L := one_le_of_pow4_le hBL
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by
    have : 0 < B := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hLR_eq : (L : ℝ) = (N : ℝ) * (B : ℝ) := by rw [hL]; push_cast; ring
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by rw [hLR_eq]; positivity
  set D : Finset Wavevector := (lacunaryIdxFinset N).image (lacunaryWave N L)
  have hxm1_eq : torusXMinusOneNorm (lacunaryVelocity N L) =
      ∑ idx ∈ lacunaryIdxFinset N, 1 / vecNorm (intToRealVec (lacunaryWave N L idx)) := by
    unfold torusXMinusOneNorm
    rw [tsum_eq_sum (s := D) fun k hk => by
      rw [lacunaryVelocity_outside hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp]
    rw [Finset.sum_image fun i1 _ i2 _ h => lacunaryWave_injective hBL h]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hnz : lacunaryWave N L idx ≠ 0 := lacunaryWave_ne_zero hL1 idx
    simp only [hnz, ↓reduceIte, lacunaryVelocity_at_wave hBL idx, lacunaryAmp_norm hL1 idx]
  have hx1_eq : torusXOneNorm (lacunaryVelocity N L) =
      ∑ idx ∈ lacunaryIdxFinset N, vecNorm (intToRealVec (lacunaryWave N L idx)) := by
    unfold torusXOneNorm
    rw [tsum_eq_sum (s := D) fun k hk => by
      rw [lacunaryVelocity_outside hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp]
    rw [Finset.sum_image fun i1 _ i2 _ h => lacunaryWave_injective hBL h]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hnz : lacunaryWave N L idx ≠ 0 := lacunaryWave_ne_zero hL1 idx
    simp only [hnz, ↓reduceIte, lacunaryVelocity_at_wave hBL idx, lacunaryAmp_norm hL1 idx,
      mul_one]
  have hxm1_le : torusXMinusOneNorm (lacunaryVelocity N L) ≤ 5 / (3 * (B : ℝ)) := by
    rw [hxm1_eq, sum_lacunaryIdxFinset]
    have hs1 : (∑ m : Fin N, 1 / vecNorm (intToRealVec (lacunaryWave N L (.arc1Pos m)))) ≤
        (N : ℝ) * (1 / (3 * (L : ℝ))) := by
      calc (∑ m : Fin N, 1 / vecNorm (intToRealVec (arc1BaseWave L m.1)))
          ≤ ∑ _m : Fin N, (1 / (3 * (L : ℝ))) :=
            Finset.sum_le_sum fun m _ =>
              one_div_le_one_div_of_le (by positivity) (arc1_wave_norm_bounds hN hL m).1
        _ = (N : ℝ) * (1 / (3 * (L : ℝ))) := by simp
    have hs2 : (∑ m : Fin N, 1 / vecNorm (intToRealVec (lacunaryWave N L (.arc1Neg m)))) ≤
        (N : ℝ) * (1 / (3 * (L : ℝ))) := by
      calc (∑ m : Fin N, 1 / vecNorm (intToRealVec (-arc1BaseWave L m.1)))
          ≤ ∑ _m : Fin N, (1 / (3 * (L : ℝ))) :=
            Finset.sum_le_sum fun m _ => by
              rw [intToRealVec_neg, vecNorm_neg]
              exact one_div_le_one_div_of_le (by positivity) (arc1_wave_norm_bounds hN hL m).1
        _ = (N : ℝ) * (1 / (3 * (L : ℝ))) := by simp
    have hs3 : (∑ n : Fin N, 1 / vecNorm (intToRealVec (lacunaryWave N L (.arc2Pos n)))) ≤
        (N : ℝ) * (1 / (2 * (L : ℝ))) := by
      calc (∑ n : Fin N, 1 / vecNorm (intToRealVec (arc2BaseWave L (N + n.1))))
          ≤ ∑ _n : Fin N, (1 / (2 * (L : ℝ))) :=
            Finset.sum_le_sum fun n _ =>
              one_div_le_one_div_of_le (by positivity) (arc2_wave_norm_bounds hN hL n).1
        _ = (N : ℝ) * (1 / (2 * (L : ℝ))) := by simp
    have hs4 : (∑ n : Fin N, 1 / vecNorm (intToRealVec (lacunaryWave N L (.arc2Neg n)))) ≤
        (N : ℝ) * (1 / (2 * (L : ℝ))) := by
      calc (∑ n : Fin N, 1 / vecNorm (intToRealVec (-arc2BaseWave L (N + n.1))))
          ≤ ∑ _n : Fin N, (1 / (2 * (L : ℝ))) :=
            Finset.sum_le_sum fun n _ => by
              rw [intToRealVec_neg, vecNorm_neg]
              exact one_div_le_one_div_of_le (by positivity) (arc2_wave_norm_bounds hN hL n).1
        _ = (N : ℝ) * (1 / (2 * (L : ℝ))) := by simp
    have htot : (N : ℝ) * (1 / (3 * (L : ℝ))) + (N : ℝ) * (1 / (3 * (L : ℝ))) +
        (N : ℝ) * (1 / (2 * (L : ℝ))) + (N : ℝ) * (1 / (2 * (L : ℝ))) =
        5 / (3 * (B : ℝ)) := by
      rw [hLR_eq]; field_simp [ne_of_gt hNR_pos, ne_of_gt hBR_pos]; ring
    linarith
  have hx1_le : torusXOneNorm (lacunaryVelocity N L) ≤
      2 * (N : ℝ) * (B : ℝ) * (5 * (N : ℝ) + 2) := by
    rw [hx1_eq, sum_lacunaryIdxFinset]
    have hs1 : (∑ m : Fin N, vecNorm (intToRealVec (lacunaryWave N L (.arc1Pos m)))) ≤
        (N : ℝ) * (3 * (L : ℝ) + (B : ℝ)) := by
      calc (∑ m : Fin N, vecNorm (intToRealVec (arc1BaseWave L m.1)))
          ≤ ∑ _m : Fin N, (3 * (L : ℝ) + (B : ℝ)) :=
            Finset.sum_le_sum fun m _ => (arc1_wave_norm_bounds hN hL m).2
        _ = (N : ℝ) * (3 * (L : ℝ) + (B : ℝ)) := by simp; ring
    have hs2 : (∑ m : Fin N, vecNorm (intToRealVec (lacunaryWave N L (.arc1Neg m)))) ≤
        (N : ℝ) * (3 * (L : ℝ) + (B : ℝ)) := by
      calc (∑ m : Fin N, vecNorm (intToRealVec (-arc1BaseWave L m.1)))
          ≤ ∑ _m : Fin N, (3 * (L : ℝ) + (B : ℝ)) :=
            Finset.sum_le_sum fun m _ => by
              rw [intToRealVec_neg, vecNorm_neg]
              exact (arc1_wave_norm_bounds hN hL m).2
        _ = (N : ℝ) * (3 * (L : ℝ) + (B : ℝ)) := by simp; ring
    have hs3 : (∑ n : Fin N, vecNorm (intToRealVec (lacunaryWave N L (.arc2Pos n)))) ≤
        (N : ℝ) * (2 * (L : ℝ) + (B : ℝ)) := by
      calc (∑ n : Fin N, vecNorm (intToRealVec (arc2BaseWave L (N + n.1))))
          ≤ ∑ _n : Fin N, (2 * (L : ℝ) + (B : ℝ)) :=
            Finset.sum_le_sum fun n _ => (arc2_wave_norm_bounds hN hL n).2
        _ = (N : ℝ) * (2 * (L : ℝ) + (B : ℝ)) := by simp; ring
    have hs4 : (∑ n : Fin N, vecNorm (intToRealVec (lacunaryWave N L (.arc2Neg n)))) ≤
        (N : ℝ) * (2 * (L : ℝ) + (B : ℝ)) := by
      calc (∑ n : Fin N, vecNorm (intToRealVec (-arc2BaseWave L (N + n.1))))
          ≤ ∑ _n : Fin N, (2 * (L : ℝ) + (B : ℝ)) :=
            Finset.sum_le_sum fun n _ => by
              rw [intToRealVec_neg, vecNorm_neg]
              exact (arc2_wave_norm_bounds hN hL n).2
        _ = (N : ℝ) * (2 * (L : ℝ) + (B : ℝ)) := by simp; ring
    have htot : (N : ℝ) * (3 * (L : ℝ) + (B : ℝ)) + (N : ℝ) * (3 * (L : ℝ) + (B : ℝ)) +
        (N : ℝ) * (2 * (L : ℝ) + (B : ℝ)) + (N : ℝ) * (2 * (L : ℝ) + (B : ℝ)) =
        2 * (N : ℝ) * (B : ℝ) * (5 * (N : ℝ) + 2) := by
      rw [hLR_eq]; ring
    linarith
  calc torusXMinusOneNorm (lacunaryVelocity N L) * torusXOneNorm (lacunaryVelocity N L)
      ≤ (5 / (3 * (B : ℝ))) * (2 * (N : ℝ) * (B : ℝ) * (5 * (N : ℝ) + 2)) :=
        mul_le_mul hxm1_le hx1_le (torusXOneNorm_nonneg _) (by positivity)
    _ = (50 / 3 : ℝ) * (N : ℝ) ^ 2 + (20 / 3 : ℝ) * (N : ℝ) := by
        field_simp [ne_of_gt hBR_pos]; ring

/-! ## Coarse/Fine Wavevector Decomposition and Collision-Free Sum Uniqueness -/

private def coarse1 {N : ℕ} : LacunaryModeIdx N → ℤ
  | .arc1Pos _ => 1
  | .arc1Neg _ => -1
  | .arc2Pos _ => 0
  | .arc2Neg _ => 0

private def coarse2 {N : ℕ} : LacunaryModeIdx N → ℤ
  | .arc1Pos _ => 0
  | .arc1Neg _ => 0
  | .arc2Pos _ => 1
  | .arc2Neg _ => -1

private def fine0 (N : ℕ) : LacunaryModeIdx N → ℤ
  | .arc1Pos _ => 0
  | .arc1Neg _ => 0
  | .arc2Pos n => (4 ^ (N + n.1) : ℤ)
  | .arc2Neg n => -(4 ^ (N + n.1) : ℤ)

private def fine1 {N : ℕ} : LacunaryModeIdx N → ℤ
  | .arc1Pos m => (4 ^ m.1 : ℤ)
  | .arc1Neg m => -(4 ^ m.1 : ℤ)
  | .arc2Pos _ => 0
  | .arc2Neg _ => 0

private theorem lacunaryWave_decomp (N L : ℕ) (idx : LacunaryModeIdx N) :
    lacunaryWave N L idx 0 = 3 * coarse1 idx * (L : ℤ) + fine0 N idx ∧
      lacunaryWave N L idx 1 = 2 * coarse2 idx * (L : ℤ) + fine1 idx := by
  cases idx <;> {
    dsimp [lacunaryWave, arc1BaseWave, arc2BaseWave, coarse1, coarse2, fine0, fine1]
    constructor <;> ring
  }

private theorem fine0_abs_lt (N : ℕ) (idx : LacunaryModeIdx N) :
    -(4 ^ (2 * N) : ℤ) < fine0 N idx ∧ fine0 N idx < (4 ^ (2 * N) : ℤ) := by
  have hB : (0 : ℤ) < (4 ^ (2 * N) : ℤ) := pow4_pos_int (2 * N)
  cases idx with
  | arc1Pos _ | arc1Neg _ => dsimp [fine0]; exact ⟨by linarith, hB⟩
  | arc2Pos n =>
    dsimp [fine0]
    have hp := pow4_pos_int (N + n.1)
    have hlt := pow4_lt_B (N := N) (r := N + n.1) (by omega)
    exact ⟨by linarith, hlt⟩
  | arc2Neg n =>
    dsimp [fine0]
    have hp := pow4_pos_int (N + n.1)
    have hlt := pow4_lt_B (N := N) (r := N + n.1) (by omega)
    exact ⟨by linarith, by linarith⟩

private theorem fine1_abs_lt (N : ℕ) (idx : LacunaryModeIdx N) :
    -(4 ^ (2 * N) : ℤ) < fine1 idx ∧ fine1 idx < (4 ^ (2 * N) : ℤ) := by
  have hB : (0 : ℤ) < (4 ^ (2 * N) : ℤ) := pow4_pos_int (2 * N)
  cases idx with
  | arc2Pos _ | arc2Neg _ => dsimp [fine1]; exact ⟨by linarith, hB⟩
  | arc1Pos m =>
    dsimp [fine1]
    have hp := pow4_pos_int m.1
    have hlt := pow4_lt_B (N := N) (r := m.1) (by omega)
    exact ⟨by linarith, hlt⟩
  | arc1Neg m =>
    dsimp [fine1]
    have hp := pow4_pos_int m.1
    have hlt := pow4_lt_B (N := N) (r := m.1) (by omega)
    exact ⟨by linarith, by linarith⟩

private theorem sum_eq_coarse_fine {N L : ℕ} (hL : 4 * 4 ^ (2 * N) ≤ L)
    {j1 j2 i1 i2 : LacunaryModeIdx N}
    (heq : lacunaryWave N L j1 + lacunaryWave N L j2 =
      lacunaryWave N L i1 + lacunaryWave N L i2) :
    coarse1 j1 + coarse1 j2 = coarse1 i1 + coarse1 i2 ∧
    coarse2 j1 + coarse2 j2 = coarse2 i1 + coarse2 i2 ∧
    fine0 N j1 + fine0 N j2 = fine0 N i1 + fine0 N i2 ∧
    fine1 j1 + fine1 j2 = fine1 i1 + fine1 i2 := by
  have hBL : 4 * (4 ^ (2 * N) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have hc0 : lacunaryWave N L j1 0 + lacunaryWave N L j2 0 =
      lacunaryWave N L i1 0 + lacunaryWave N L i2 0 := congrFun heq 0
  have hc1 : lacunaryWave N L j1 1 + lacunaryWave N L j2 1 =
      lacunaryWave N L i1 1 + lacunaryWave N L i2 1 := congrFun heq 1
  rw [(lacunaryWave_decomp N L j1).1, (lacunaryWave_decomp N L j2).1,
    (lacunaryWave_decomp N L i1).1, (lacunaryWave_decomp N L i2).1] at hc0
  rw [(lacunaryWave_decomp N L j1).2, (lacunaryWave_decomp N L j2).2,
    (lacunaryWave_decomp N L i1).2, (lacunaryWave_decomp N L i2).2] at hc1
  have hf0_j1 := fine0_abs_lt N j1
  have hf0_j2 := fine0_abs_lt N j2
  have hf0_i1 := fine0_abs_lt N i1
  have hf0_i2 := fine0_abs_lt N i2
  have hf1_j1 := fine1_abs_lt N j1
  have hf1_j2 := fine1_abs_lt N j2
  have hf1_i1 := fine1_abs_lt N i1
  have hf1_i2 := fine1_abs_lt N i2
  set d1 : ℤ := (coarse1 j1 + coarse1 j2) - (coarse1 i1 + coarse1 i2)
  have hd1_eq : 3 * (L : ℤ) * d1 = (fine0 N i1 + fine0 N i2) - (fine0 N j1 + fine0 N j2) := by
    dsimp [d1]; linarith
  have hd1_zero : d1 = 0 := by
    rcases lt_trichotomy d1 0 with hneg | h0 | hpos
    · have hle : d1 ≤ -1 := by omega
      have : 3 * (L : ℤ) * d1 ≤ -(3 * (L : ℤ)) := by nlinarith
      linarith
    · exact h0
    · have hge : 1 ≤ d1 := by omega
      have : 3 * (L : ℤ) ≤ 3 * (L : ℤ) * d1 := by nlinarith
      linarith
  set d2 : ℤ := (coarse2 j1 + coarse2 j2) - (coarse2 i1 + coarse2 i2)
  have hd2_eq : 2 * (L : ℤ) * d2 = (fine1 i1 + fine1 i2) - (fine1 j1 + fine1 j2) := by
    dsimp [d2]; linarith
  have hd2_zero : d2 = 0 := by
    rcases lt_trichotomy d2 0 with hneg | h0 | hpos
    · have hle : d2 ≤ -1 := by omega
      have : 2 * (L : ℤ) * d2 ≤ -(2 * (L : ℤ)) := by nlinarith
      linarith
    · exact h0
    · have hge : 1 ≤ d2 := by omega
      have : 2 * (L : ℤ) ≤ 2 * (L : ℤ) * d2 := by nlinarith
      linarith
  have hcoarse1 : coarse1 j1 + coarse1 j2 = coarse1 i1 + coarse1 i2 := by
    dsimp [d1] at hd1_zero; omega
  have hcoarse2 : coarse2 j1 + coarse2 j2 = coarse2 i1 + coarse2 i2 := by
    dsimp [d2] at hd2_zero; omega
  have hfine0 : fine0 N j1 + fine0 N j2 = fine0 N i1 + fine0 N i2 := by
    rw [hd1_zero, mul_zero] at hd1_eq; omega
  have hfine1 : fine1 j1 + fine1 j2 = fine1 i1 + fine1 i2 := by
    rw [hd2_zero, mul_zero] at hd2_eq; omega
  exact ⟨hcoarse1, hcoarse2, hfine0, hfine1⟩

private def crossIdx1 {N : ℕ} (s1 : Bool) (m : Fin N) : LacunaryModeIdx N :=
  if s1 then .arc1Pos m else .arc1Neg m

private def crossIdx2 {N : ℕ} (s2 : Bool) (n : Fin N) : LacunaryModeIdx N :=
  if s2 then .arc2Pos n else .arc2Neg n

private theorem cross_sum_unique {N L : ℕ} (hL : 4 * 4 ^ (2 * N) ≤ L)
    (s1 s2 : Bool) (m n : Fin N) :
    let i1 := crossIdx1 s1 m
    let i2 := crossIdx2 s2 n
    let k := lacunaryWave N L i1 + lacunaryWave N L i2
    i1 ≠ i2 ∧ k 0 ≠ 0 ∧ k 1 ≠ 0 ∧
      ∀ j1 j2 : LacunaryModeIdx N,
        lacunaryWave N L j1 + lacunaryWave N L j2 = k →
          (j1 = i1 ∧ j2 = i2) ∨ (j1 = i2 ∧ j2 = i1) := by
  dsimp only
  set i1 := crossIdx1 s1 m
  set i2 := crossIdx2 s2 n
  set k := lacunaryWave N L i1 + lacunaryWave N L i2
  have hBL : 4 * (4 ^ (2 * N) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have hB_pos : (0 : ℤ) < (4 ^ (2 * N) : ℤ) := pow4_pos_int (2 * N)
  have hi1_ne_i2 : i1 ≠ i2 := by
    dsimp [i1, i2, crossIdx1, crossIdx2]
    cases s1 <;> cases s2 <;> intro h <;> cases h
  have hk0_ne : k 0 ≠ 0 := by
    have hk0 : k 0 = lacunaryWave N L i1 0 + lacunaryWave N L i2 0 := rfl
    rw [hk0, (lacunaryWave_decomp N L i1).1, (lacunaryWave_decomp N L i2).1]
    have hf1 := fine0_abs_lt N i1
    have hf2 := fine0_abs_lt N i2
    cases s1 <;> cases s2 <;> { dsimp [i1, i2, crossIdx1, crossIdx2, coarse1] at *; omega }
  have hk1_ne : k 1 ≠ 0 := by
    have hk1 : k 1 = lacunaryWave N L i1 1 + lacunaryWave N L i2 1 := rfl
    rw [hk1, (lacunaryWave_decomp N L i1).2, (lacunaryWave_decomp N L i2).2]
    have hf1 := fine1_abs_lt N i1
    have hf2 := fine1_abs_lt N i2
    cases s1 <;> cases s2 <;> { dsimp [i1, i2, crossIdx1, crossIdx2, coarse2] at *; omega }
  refine ⟨hi1_ne_i2, hk0_ne, hk1_ne, fun j1 j2 heq => ?_⟩
  obtain ⟨hc1, hc2, hf0, hf1⟩ := sum_eq_coarse_fine hL heq
  cases s1 <;> cases s2 <;> {
    dsimp [i1, i2, crossIdx1, crossIdx2, coarse1, coarse2, fine0, fine1] at hc1 hc2 hf0 hf1 ⊢
    rcases j1 with m1' | m1' | n1' | n1' <;> rcases j2 with m2' | m2' | n2' | n2' <;>
      dsimp [coarse1, coarse2, fine0, fine1] at hc1 hc2 hf0 hf1 <;>
      try omega
    · left
      have hm_eq : m1'.1 = m.1 := pow4_inj_int (by omega)
      have hn_eq : N + n2'.1 = N + n.1 := pow4_inj_int (by omega)
      exact ⟨congrArg _ (Fin.ext hm_eq), congrArg _ (Fin.ext (by omega))⟩
    · right
      have hm_eq : m2'.1 = m.1 := pow4_inj_int (by omega)
      have hn_eq : N + n1'.1 = N + n.1 := pow4_inj_int (by omega)
      exact ⟨congrArg _ (Fin.ext (by omega)), congrArg _ (Fin.ext hm_eq)⟩
  }

private theorem arc1Diff_sum_unique {N L : ℕ} (hL : 4 * 4 ^ (2 * N) ≤ L)
    {m1 m2 : Fin N} (hne : m1 ≠ m2) :
    let i1 : LacunaryModeIdx N := .arc1Pos m1
    let i2 : LacunaryModeIdx N := .arc1Neg m2
    let k := lacunaryWave N L i1 + lacunaryWave N L i2
    i1 ≠ i2 ∧ k 0 = 0 ∧ k 1 ≠ 0 ∧
      ∀ j1 j2 : LacunaryModeIdx N,
        lacunaryWave N L j1 + lacunaryWave N L j2 = k →
          (j1 = i1 ∧ j2 = i2) ∨ (j1 = i2 ∧ j2 = i1) := by
  dsimp only
  have hm_ne_val : m1.1 ≠ m2.1 := fun h => hne (Fin.ext h)
  have hpow_ne : (4 ^ m1.1 : ℤ) - (4 ^ m2.1 : ℤ) ≠ 0 := by
    intro h0; exact hm_ne_val (pow4_inj_int (by omega))
  have hi_ne : (LacunaryModeIdx.arc1Pos m1 : LacunaryModeIdx N) ≠ .arc1Neg m2 := by
    intro h; cases h
  have hk0 : (lacunaryWave N L (.arc1Pos m1) + lacunaryWave N L (.arc1Neg m2)) 0 = 0 := by
    change 3 * (L : ℤ) + -(3 * (L : ℤ)) = 0; omega
  have hk1 : (lacunaryWave N L (.arc1Pos m1) + lacunaryWave N L (.arc1Neg m2)) 1 ≠ 0 := by
    change (4 ^ m1.1 : ℤ) + -(4 ^ m2.1 : ℤ) ≠ 0; omega
  refine ⟨hi_ne, hk0, hk1, fun j1 j2 heq => ?_⟩
  obtain ⟨hc1, hc2, hf0, hf1⟩ := sum_eq_coarse_fine hL heq
  dsimp [coarse1, coarse2, fine0, fine1] at hc1 hc2 hf0 hf1
  rcases j1 with m1' | m1' | n1' | n1' <;> rcases j2 with m2' | m2' | n2' | n2' <;>
    dsimp [coarse1, coarse2, fine0, fine1] at hc1 hc2 hf0 hf1 <;>
    try omega
  · left
    obtain ⟨h1, h2⟩ := pow4_sub_inj hm_ne_val
      (by omega : (4 ^ m1.1 : ℤ) - 4 ^ m2.1 = (4 ^ m1'.1 : ℤ) - 4 ^ m2'.1)
    exact ⟨congrArg _ (Fin.ext h1.symm), congrArg _ (Fin.ext h2.symm)⟩
  · right
    obtain ⟨h1, h2⟩ := pow4_sub_inj hm_ne_val
      (by omega : (4 ^ m1.1 : ℤ) - 4 ^ m2.1 = (4 ^ m2'.1 : ℤ) - 4 ^ m1'.1)
    exact ⟨congrArg _ (Fin.ext h2.symm), congrArg _ (Fin.ext h1.symm)⟩

private theorem arc2Diff_sum_unique {N L : ℕ} (hL : 4 * 4 ^ (2 * N) ≤ L)
    {n1 n2 : Fin N} (hne : n1 ≠ n2) :
    let i1 : LacunaryModeIdx N := .arc2Pos n1
    let i2 : LacunaryModeIdx N := .arc2Neg n2
    let k := lacunaryWave N L i1 + lacunaryWave N L i2
    i1 ≠ i2 ∧ k 0 ≠ 0 ∧ k 1 = 0 ∧
      ∀ j1 j2 : LacunaryModeIdx N,
        lacunaryWave N L j1 + lacunaryWave N L j2 = k →
          (j1 = i1 ∧ j2 = i2) ∨ (j1 = i2 ∧ j2 = i1) := by
  dsimp only
  have hn_ne_val : N + n1.1 ≠ N + n2.1 := fun h => hne (Fin.ext (by omega))
  have hpow_ne : (4 ^ (N + n1.1) : ℤ) - (4 ^ (N + n2.1) : ℤ) ≠ 0 := by
    intro h0; exact hn_ne_val (pow4_inj_int (by omega))
  have hi_ne : (LacunaryModeIdx.arc2Pos n1 : LacunaryModeIdx N) ≠ .arc2Neg n2 := by
    intro h; cases h
  have hk0 : (lacunaryWave N L (.arc2Pos n1) + lacunaryWave N L (.arc2Neg n2)) 0 ≠ 0 := by
    change (4 ^ (N + n1.1) : ℤ) + -(4 ^ (N + n2.1) : ℤ) ≠ 0; omega
  have hk1 : (lacunaryWave N L (.arc2Pos n1) + lacunaryWave N L (.arc2Neg n2)) 1 = 0 := by
    change 2 * (L : ℤ) + -(2 * (L : ℤ)) = 0; omega
  refine ⟨hi_ne, hk0, hk1, fun j1 j2 heq => ?_⟩
  obtain ⟨hc1, hc2, hf0, hf1⟩ := sum_eq_coarse_fine hL heq
  dsimp [coarse1, coarse2, fine0, fine1] at hc1 hc2 hf0 hf1
  rcases j1 with m1' | m1' | n1' | n1' <;> rcases j2 with m2' | m2' | n2' | n2' <;>
    dsimp [coarse1, coarse2, fine0, fine1] at hc1 hc2 hf0 hf1 <;>
    try omega
  · left
    obtain ⟨h1, h2⟩ := pow4_sub_inj hn_ne_val
      (by omega : (4 ^ (N + n1.1) : ℤ) - 4 ^ (N + n2.1) =
        (4 ^ (N + n1'.1) : ℤ) - 4 ^ (N + n2'.1))
    exact ⟨congrArg _ (Fin.ext (by omega)), congrArg _ (Fin.ext (by omega))⟩
  · right
    obtain ⟨h1, h2⟩ := pow4_sub_inj hn_ne_val
      (by omega : (4 ^ (N + n1.1) : ℤ) - 4 ^ (N + n2.1) =
        (4 ^ (N + n2'.1) : ℤ) - 4 ^ (N + n1'.1))
    exact ⟨congrArg _ (Fin.ext (by omega)), congrArg _ (Fin.ext (by omega))⟩

/-- Exact evaluation of `|k|⁻¹ ‖𝒩_{𝕋³}(u_{N, L})_k‖₂` at any collision-free sum wavevector
`k = w(i₁) + w(i₂) ≠ 0` (`i₁ ≠ i₂`) whose only active representations are `(i₁, i₂)` and
`(i₂, i₁)`. -/
private theorem lacunary_unique_pair_mode_norm {N L : ℕ} (hL : 4 ^ (2 * N) ≤ L)
    {i1 i2 : LacunaryModeIdx N} (hne : i1 ≠ i2)
    (hk_ne : lacunaryWave N L i1 + lacunaryWave N L i2 ≠ 0)
    (huniq : ∀ j1 j2 : LacunaryModeIdx N,
      lacunaryWave N L j1 + lacunaryWave N L j2 =
        lacunaryWave N L i1 + lacunaryWave N L i2 →
        (j1 = i1 ∧ j2 = i2) ∨ (j1 = i2 ∧ j2 = i1)) :
    let k := lacunaryWave N L i1 + lacunaryWave N L i2
    cVecNorm (torusConvectiveNonlinearity (lacunaryVelocity N L) k) /
        vecNorm (intToRealVec k) =
      2 * cVecNorm (symLeraySymbol (intToRealVec k)
        (lacunaryAmp N L i1) (lacunaryAmp N L i2)) := by
  dsimp only
  set u := lacunaryVelocity N L
  set p1 := lacunaryWave N L i1
  set p2 := lacunaryWave N L i2
  set k := p1 + p2
  set a1 := lacunaryAmp N L i1
  set a2 := lacunaryAmp N L i2
  have hp1_ne_p2 : p1 ≠ p2 := fun h => hne (lacunaryWave_injective hL h)
  have hkR : intToRealVec k ≠ 0 := fun h => hk_ne ((intToRealVec_eq_zero_iff k).mp h)
  have hkn_pos : 0 < vecNorm (intToRealVec k) := (vecNorm_pos_iff _).mpr hkR
  have hkn_ne : vecNorm (intToRealVec k) ≠ 0 := ne_of_gt hkn_pos
  have hu_p1 : u p1 = a1 := lacunaryVelocity_at_wave hL i1
  have hu_p2 : u p2 = a2 := lacunaryVelocity_at_wave hL i2
  have hkp1 : k - p1 = p2 := add_sub_cancel_left p1 p2
  have hkp2 : k - p2 = p1 := add_sub_cancel_right p1 p2
  have hconv_sum : ∀ m : Fin 3,
      (∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (u p) * u (k - p) m) =
        realComplexDot (intToRealVec k) a1 * a2 m +
        realComplexDot (intToRealVec k) a2 * a1 m := by
    intro m
    rw [tsum_eq_sum (s := ({p1, p2} : Finset Wavevector)) fun p hp => ?_]
    · rw [Finset.sum_pair hp1_ne_p2, hkp1, hkp2, hu_p1, hu_p2]
      have hd1 : realComplexDot (intToRealVec p2) a1 = realComplexDot (intToRealVec k) a1 := by
        have hk_split : intToRealVec p2 = intToRealVec k - intToRealVec p1 := by
          rw [← intToRealVec_sub, hkp1]
        have : realComplexDot (intToRealVec k - intToRealVec p1) a1 =
            realComplexDot (intToRealVec k) a1 - realComplexDot (intToRealVec p1) a1 := by
          unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; push_cast; ring
        rw [hk_split, this, lacunaryAmp_divFree N L i1, sub_zero]
      have hd2 : realComplexDot (intToRealVec p1) a2 = realComplexDot (intToRealVec k) a2 := by
        have hk_split : intToRealVec p1 = intToRealVec k - intToRealVec p2 := by
          rw [← intToRealVec_sub, hkp2]
        have : realComplexDot (intToRealVec k - intToRealVec p2) a2 =
            realComplexDot (intToRealVec k) a2 - realComplexDot (intToRealVec p2) a2 := by
          unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; push_cast; ring
        rw [hk_split, this, lacunaryAmp_divFree N L i2, sub_zero]
      rw [hd1, hd2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      by_cases hp_in : p ∈ (lacunaryIdxFinset N).image (lacunaryWave N L)
      · by_cases hkp_in : k - p ∈ (lacunaryIdxFinset N).image (lacunaryWave N L)
        · rcases Finset.mem_image.mp hp_in with ⟨j1, _, hj1⟩
          rcases Finset.mem_image.mp hkp_in with ⟨j2, _, hj2⟩
          have hsum : lacunaryWave N L j1 + lacunaryWave N L j2 = k := by
            rw [hj1, hj2]; abel
          rcases huniq j1 j2 hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hj1.symm hp.1
          · exact absurd hj1.symm hp.2
        · rw [show u (k - p) = 0 from lacunaryVelocity_outside hkp_in]; simp
      · rw [show u p = 0 from lacunaryVelocity_outside hp_in]; simp [realComplexDot]
  have hmode : torusConvectiveNonlinearity u k =
      fun j => (-Complex.I * (2 * vecNorm (intToRealVec k) : ℂ)) *
        symLeraySymbol (intToRealVec k) a1 a2 j := by
    unfold torusConvectiveNonlinearity torusConvectiveBilinear
    simp only [hk_ne, ↓reduceIte]
    have hvec : (fun m => ∑' p : Wavevector,
        realComplexDot (intToRealVec (k - p)) (u p) * u (k - p) m) =
        (fun m => realComplexDot (intToRealVec k) a1 * a2 m) +
        (fun m => realComplexDot (intToRealVec k) a2 * a1 m) :=
      funext hconv_sum
    rw [hvec, lerayProject_add, lerayProject_smul_vec, lerayProject_smul_vec]
    ext j
    unfold symLeraySymbol
    simp only [hkn_ne, ↓reduceIte, Pi.add_apply]
    have hsc : (1 : ℂ) =
        (2 * vecNorm (intToRealVec k) : ℂ) *
          ((1 / (2 * vecNorm (intToRealVec k)) : ℝ) : ℂ) := by
      have : (2 * vecNorm (intToRealVec k) : ℂ) = ((2 * vecNorm (intToRealVec k) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1; field_simp [hkn_ne]
    conv_lhs => rw [show (-Complex.I) = (-Complex.I) * (1 : ℂ) by ring, hsc]
    ring
  rw [hmode, cVecNorm_smul]
  have hnorm_fac : ‖-Complex.I * (2 * vecNorm (intToRealVec k) : ℂ)‖ =
      2 * vecNorm (intToRealVec k) := by
    have hcast : (2 * vecNorm (intToRealVec k) : ℂ) =
        ((2 * vecNorm (intToRealVec k) : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hcast,
      Complex.norm_of_nonneg (by positivity)]
  rw [hnorm_fac]
  field_simp [hkn_ne]

/-! ## Elementary Algebraic Symbol Lower Bounds on the Three Disjoint Output Families -/

private theorem sign_eps_sq (s : Bool) : ((if s then (1 : ℝ) else -1)) ^ 2 = 1 := by
  cases s <;> norm_num

private theorem sign_eps_abs (s : Bool) : |if s then (1 : ℝ) else -1| = 1 := by
  cases s <;> norm_num

private theorem cross_symbol_lower_bound {N L : ℕ} (hN : 4 ≤ N) (hL : L = N * 4 ^ (2 * N))
    (s1 s2 : Bool) (m n : Fin N) :
    let i1 := crossIdx1 s1 m
    let i2 := crossIdx2 s2 n
    let k := lacunaryWave N L i1 + lacunaryWave N L i2
    3 / Real.sqrt 13 - 6 / (N : ℝ) ≤
      2 * cVecNorm (symLeraySymbol (intToRealVec k)
        (lacunaryAmp N L i1) (lacunaryAmp N L i2)) := by
  dsimp only
  set B : ℕ := 4 ^ (2 * N)
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by
    have : 0 < B := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hNR_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hLR_eq : (L : ℝ) = (N : ℝ) * (B : ℝ) := by rw [hL]; push_cast; ring
  have h4BL : 4 * (B : ℝ) ≤ (L : ℝ) := by
    rw [hLR_eq]
    nlinarith
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by linarith
  set x : ℝ := ((4 ^ m.1 : ℕ) : ℝ)
  set y : ℝ := ((4 ^ (N + n.1) : ℕ) : ℝ)
  have hx_pos : 0 < x := by
    dsimp only [x]
    have : 0 < 4 ^ m.1 := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hy_pos : 0 < y := by
    dsimp only [y]
    have : 0 < 4 ^ (N + n.1) := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hx_le_B : x ≤ (B : ℝ) := by
    dsimp only [x, B]
    have : 4 ^ m.1 ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hy_le_B : y ≤ (B : ℝ) := by
    dsimp only [y, B]
    have : 4 ^ (N + n.1) ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  set ε1 : ℝ := if s1 then 1 else -1
  set ε2 : ℝ := if s2 then 1 else -1
  have hε1_sq : ε1 ^ 2 = 1 := sign_eps_sq s1
  have hε2_sq : ε2 ^ 2 = 1 := sign_eps_sq s2
  have hε1_abs : |ε1| = 1 := sign_eps_abs s1
  have hε2_abs : |ε2| = 1 := sign_eps_abs s2
  set k := lacunaryWave N L (crossIdx1 s1 m) + lacunaryWave N L (crossIdx2 s2 n)
  have hk_coords : intToRealVec k 0 = 3 * ε1 * (L : ℝ) + ε2 * y ∧
      intToRealVec k 1 = ε1 * x + 2 * ε2 * (L : ℝ) ∧
      intToRealVec k 2 = ε1 * x + ε2 * y := by
    cases s1 <;> cases s2 <;> {
      dsimp [k, crossIdx1, crossIdx2, lacunaryWave, arc1BaseWave, arc2BaseWave,
        intToRealVec, ε1, ε2, x, y]
      push_cast; refine ⟨by ring, by ring, by ring⟩
    }
  have hk_nsq_expr : vecNormSq (intToRealVec k) =
      13 * (L : ℝ) ^ 2 + (ε1 * x + ε2 * y) ^ 2 + x ^ 2 + y ^ 2 +
        6 * ε1 * ε2 * (L : ℝ) * y + 4 * ε1 * ε2 * (L : ℝ) * x := by
    unfold vecNormSq vecDot
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]
    linear_combination (9 * (L : ℝ) ^ 2 + x ^ 2) * hε1_sq + (4 * (L : ℝ) ^ 2 + y ^ 2) * hε2_sq
  have heps_prod_bounds : -1 ≤ ε1 * ε2 ∧ ε1 * ε2 ≤ 1 := by
    cases s1 <;> cases s2 <;> dsimp [ε1, ε2] <;> norm_num
  have hLB_pos : 0 < (L : ℝ) * (B : ℝ) := mul_pos hLR_pos hBR_pos
  have hk_nsq_ge : 10 * (L : ℝ) ^ 2 ≤ vecNormSq (intToRealVec k) := by
    have h1 : -6 * (L : ℝ) * (B : ℝ) ≤ 6 * ε1 * ε2 * (L : ℝ) * y := by
      have ha : 0 ≤ (1 + ε1 * ε2) * (6 * (L : ℝ) * y) :=
        mul_nonneg (by linarith [heps_prod_bounds.1]) (by positivity)
      have hb : 0 ≤ 6 * (L : ℝ) * ((B : ℝ) - y) :=
        mul_nonneg (by positivity) (by linarith)
      linarith [show (1 + ε1 * ε2) * (6 * (L : ℝ) * y) + 6 * (L : ℝ) * ((B : ℝ) - y) =
        6 * ε1 * ε2 * (L : ℝ) * y + 6 * (L : ℝ) * (B : ℝ) by ring]
    have h2 : -4 * (L : ℝ) * (B : ℝ) ≤ 4 * ε1 * ε2 * (L : ℝ) * x := by
      have ha : 0 ≤ (1 + ε1 * ε2) * (4 * (L : ℝ) * x) :=
        mul_nonneg (by linarith [heps_prod_bounds.1]) (by positivity)
      have hb : 0 ≤ 4 * (L : ℝ) * ((B : ℝ) - x) :=
        mul_nonneg (by positivity) (by linarith)
      linarith [show (1 + ε1 * ε2) * (4 * (L : ℝ) * x) + 4 * (L : ℝ) * ((B : ℝ) - x) =
        4 * ε1 * ε2 * (L : ℝ) * x + 4 * (L : ℝ) * (B : ℝ) by ring]
    have h3 : 10 * ((L : ℝ) * (B : ℝ)) ≤ 3 * (L : ℝ) ^ 2 := by
      have : 0 ≤ (L : ℝ) * (3 * (L : ℝ) - 10 * (B : ℝ)) :=
        mul_nonneg (le_of_lt hLR_pos) (by linarith)
      linarith [show (L : ℝ) * (3 * (L : ℝ) - 10 * (B : ℝ)) =
        3 * (L : ℝ) ^ 2 - 10 * ((L : ℝ) * (B : ℝ)) by ring]
    have hsq_nn : 0 ≤ (ε1 * x + ε2 * y) ^ 2 + x ^ 2 + y ^ 2 := by positivity
    linarith [show 10 * (L : ℝ) * (B : ℝ) = 10 * ((L : ℝ) * (B : ℝ)) by ring]
  have hk_nsq_pos : 0 < vecNormSq (intToRealVec k) :=
    lt_of_lt_of_le (by positivity) hk_nsq_ge
  have hs13_pos : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hs13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs13_gt : (7 / 2 : ℝ) < Real.sqrt 13 := by
    rw [show (7 / 2 : ℝ) = Real.sqrt ((7 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs13_lt4 : Real.sqrt 13 < 4 := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hk_norm_le : vecNorm (intToRealVec k) ≤ Real.sqrt 13 * (L : ℝ) + 2 * (B : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 13 * (L : ℝ) + 2 * (B : ℝ))]
    apply Real.sqrt_le_sqrt
    have habs_xy : |ε1 * x + ε2 * y| ≤ 2 * (B : ℝ) := by
      have htri := abs_add_le (ε1 * x) (ε2 * y)
      rw [abs_mul, abs_mul, hε1_abs, hε2_abs, one_mul, one_mul,
        abs_of_pos hx_pos, abs_of_pos hy_pos] at htri
      linarith
    have hxy_sq : (ε1 * x + ε2 * y) ^ 2 ≤ 4 * (B : ℝ) ^ 2 := by
      have : |ε1 * x + ε2 * y| ^ 2 ≤ (2 * (B : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_xy 2
      rw [sq_abs] at this; linarith
    have hx_sq : x ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hx_pos) hx_le_B 2
    have hy_sq : y ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hy_pos) hy_le_B 2
    have h1 : 6 * ε1 * ε2 * (L : ℝ) * y ≤ 6 * (L : ℝ) * (B : ℝ) := by
      have ha : 0 ≤ (1 - ε1 * ε2) * (6 * (L : ℝ) * y) :=
        mul_nonneg (by linarith [heps_prod_bounds.2]) (by positivity)
      have hb : 0 ≤ 6 * (L : ℝ) * ((B : ℝ) - y) :=
        mul_nonneg (by positivity) (by linarith)
      linarith [show (1 - ε1 * ε2) * (6 * (L : ℝ) * y) + 6 * (L : ℝ) * ((B : ℝ) - y) =
        6 * (L : ℝ) * (B : ℝ) - 6 * ε1 * ε2 * (L : ℝ) * y by ring]
    have h2 : 4 * ε1 * ε2 * (L : ℝ) * x ≤ 4 * (L : ℝ) * (B : ℝ) := by
      have ha : 0 ≤ (1 - ε1 * ε2) * (4 * (L : ℝ) * x) :=
        mul_nonneg (by linarith [heps_prod_bounds.2]) (by positivity)
      have hb : 0 ≤ 4 * (L : ℝ) * ((B : ℝ) - x) :=
        mul_nonneg (by positivity) (by linarith)
      linarith [show (1 - ε1 * ε2) * (4 * (L : ℝ) * x) + 4 * (L : ℝ) * ((B : ℝ) - x) =
        4 * (L : ℝ) * (B : ℝ) - 4 * ε1 * ε2 * (L : ℝ) * x by ring]
    have hnsq_ub : vecNormSq (intToRealVec k) ≤
        13 * (L : ℝ) ^ 2 + 10 * ((L : ℝ) * (B : ℝ)) + 6 * (B : ℝ) ^ 2 := by
      linarith [show 6 * (L : ℝ) * (B : ℝ) + 4 * (L : ℝ) * (B : ℝ) =
        10 * ((L : ℝ) * (B : ℝ)) by ring]
    have hrhs_exp : (Real.sqrt 13 * (L : ℝ) + 2 * (B : ℝ)) ^ 2 =
        13 * (L : ℝ) ^ 2 + 4 * Real.sqrt 13 * ((L : ℝ) * (B : ℝ)) + 4 * (B : ℝ) ^ 2 := by
      linear_combination (L : ℝ) ^ 2 * hs13_sq
    have h14 : 14 * ((L : ℝ) * (B : ℝ)) ≤ 4 * Real.sqrt 13 * ((L : ℝ) * (B : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hLB_pos)
    have hB2 : 2 * (B : ℝ) ^ 2 ≤ 4 * ((L : ℝ) * (B : ℝ)) := by
      have : 0 ≤ (B : ℝ) * (4 * (L : ℝ) - 2 * (B : ℝ)) :=
        mul_nonneg (le_of_lt hBR_pos) (by linarith)
      linarith [show (B : ℝ) * (4 * (L : ℝ) - 2 * (B : ℝ)) =
        4 * ((L : ℝ) * (B : ℝ)) - 2 * (B : ℝ) ^ 2 by ring]
    linarith
  have hk_norm_pos : 0 < vecNorm (intToRealVec k) := Real.sqrt_pos.mpr hk_nsq_pos
  have hk_norm_ne : vecNorm (intToRealVec k) ≠ 0 := ne_of_gt hk_norm_pos
  have hk_nsq_ne : vecNormSq (intToRealVec k) ≠ 0 := ne_of_gt hk_nsq_pos
  -- Radii r1, r2 of the unit amplitudes
  set r1 : ℝ := Real.sqrt (9 * (L : ℝ) ^ 2 + x ^ 2)
  set r2 : ℝ := Real.sqrt (4 * (L : ℝ) ^ 2 + y ^ 2)
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by positivity)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by positivity)
  have hr1_le : r1 ≤ 3 * (L : ℝ) + (B : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (L : ℝ) + (B : ℝ))]
    apply Real.sqrt_le_sqrt
    have hx_sq : x ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hx_pos) hx_le_B 2
    linarith [show (3 * (L : ℝ) + (B : ℝ)) ^ 2 =
      9 * (L : ℝ) ^ 2 + 6 * ((L : ℝ) * (B : ℝ)) + (B : ℝ) ^ 2 by ring]
  have hr2_le : r2 ≤ 2 * (L : ℝ) + (B : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (L : ℝ) + (B : ℝ))]
    apply Real.sqrt_le_sqrt
    have hy_sq : y ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hy_pos) hy_le_B 2
    linarith [show (2 * (L : ℝ) + (B : ℝ)) ^ 2 =
      4 * (L : ℝ) ^ 2 + 4 * ((L : ℝ) * (B : ℝ)) + (B : ℝ) ^ 2 by ring]
  -- Evaluate coordinate 2 of symLeraySymbol (intToRealVec k) a1 a2
  set a1 := lacunaryAmp N L (crossIdx1 s1 m)
  set a2 := lacunaryAmp N L (crossIdx2 s2 n)
  have ha1_eq : a1 = arc1Amp L m.1 := by cases s1 <;> rfl
  have ha2_eq : a2 = arc2Amp L (N + n.1) := by cases s2 <;> rfl
  have hda1 : realComplexDot (intToRealVec k) a1 =
      (((ε2 * y * (3 * (L : ℝ) - x)) / r1 : ℝ) : ℂ) := by
    rw [ha1_eq]; unfold realComplexDot arc1Amp
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr1_def : Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m.1 : ℕ) : ℝ) ^ 2) = r1 := rfl
    rw [hr1_def]
    have hx_def : ((4 ^ m.1 : ℕ) : ℝ) = x := rfl
    rw [hx_def]
    push_cast; ring
  have hda2 : realComplexDot (intToRealVec k) a2 =
      (((ε1 * (6 * (L : ℝ) ^ 2 - x * y)) / r2 : ℝ) : ℂ) := by
    rw [ha2_eq]; unfold realComplexDot arc2Amp
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr2_def : Real.sqrt (4 * (L : ℝ) ^ 2 + ((4 ^ (N + n.1) : ℕ) : ℝ) ^ 2) = r2 := rfl
    have hy_def : ((4 ^ (N + n.1) : ℕ) : ℝ) = y := rfl
    rw [hr2_def, hy_def]
    push_cast; ring
  have ha1_2 : a1 2 = ((3 * (L : ℝ) / r1 : ℝ) : ℂ) := by
    rw [ha1_eq]; unfold arc1Amp; rfl
  have ha2_2 : a2 2 = 0 := by
    rw [ha2_eq]; unfold arc2Amp
    dsimp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp
  set num2 : ℝ := ε1 * (6 * (L : ℝ) ^ 2 - x * y) *
    (3 * (L : ℝ) - 2 * ε2 * y * (3 * (L : ℝ) - x) * (ε1 * x + ε2 * y) /
      vecNormSq (intToRealVec k))
  have hsym2 : symLeraySymbol (intToRealVec k) a1 a2 2 =
      ((num2 / (2 * vecNorm (intToRealVec k) * r1 * r2) : ℝ) : ℂ) := by
    unfold symLeraySymbol lerayProject
    simp only [hk_norm_ne, hk_nsq_ne, ↓reduceIte]
    rw [hda1, hda2, ha1_2, ha2_2, hk_coords.2.2]
    dsimp [num2]
    have hr1C : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr1_pos)
    have hr2C : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr2_pos)
    have hkC : (vecNorm (intToRealVec k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_norm_ne
    have hksqC : (vecNormSq (intToRealVec k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_nsq_ne
    push_cast; field_simp [hr1C, hr2C, hkC, hksqC]; ring
  have h6N2_pos : 0 < 6 * (N : ℝ) ^ 2 - 1 := by
    have : (16 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h := mul_le_mul hNR_ge4 hNR_ge4 (by norm_num) (by linarith)
      linarith [sq (N : ℝ)]
    linarith
  -- Lower bound |num2| ≥ (6 N^2 - 1) (3 N - 2) B^3
  have hfac1 : (6 * (N : ℝ) ^ 2 - 1) * (B : ℝ) ^ 2 ≤ 6 * (L : ℝ) ^ 2 - x * y := by
    have hxy : x * y ≤ (B : ℝ) ^ 2 := by
      calc x * y ≤ (B : ℝ) * (B : ℝ) :=
            mul_le_mul hx_le_B hy_le_B (le_of_lt hy_pos) (le_of_lt hBR_pos)
        _ = (B : ℝ) ^ 2 := (sq _).symm
    have hid : 6 * (L : ℝ) ^ 2 = 6 * (N : ℝ) ^ 2 * (B : ℝ) ^ 2 := by rw [hLR_eq]; ring
    linarith [show (6 * (N : ℝ) ^ 2 - 1) * (B : ℝ) ^ 2 =
      6 * (N : ℝ) ^ 2 * (B : ℝ) ^ 2 - (B : ℝ) ^ 2 by ring]
  have hpert_abs : |2 * ε2 * y * (3 * (L : ℝ) - x) * (ε1 * x + ε2 * y) /
      vecNormSq (intToRealVec k)| ≤ 2 * (B : ℝ) := by
    rw [abs_div, abs_of_pos hk_nsq_pos, div_le_iff₀ hk_nsq_pos]
    have habs_3Lx : |3 * (L : ℝ) - x| ≤ 3 * (L : ℝ) := by
      rw [abs_of_pos (by linarith)]; linarith
    have habs_xy : |ε1 * x + ε2 * y| ≤ 2 * (B : ℝ) := by
      have htri := abs_add_le (ε1 * x) (ε2 * y)
      rw [abs_mul, abs_mul, hε1_abs, hε2_abs, one_mul, one_mul,
        abs_of_pos hx_pos, abs_of_pos hy_pos] at htri
      linarith
    have hnum_le : |2 * ε2 * y * (3 * (L : ℝ) - x) * (ε1 * x + ε2 * y)| ≤
        12 * (L : ℝ) * (B : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        hε2_abs, abs_of_pos hy_pos]
      have h1 : 2 * 1 * y * |3 * (L : ℝ) - x| ≤ 6 * (L : ℝ) * (B : ℝ) := by
        have := mul_le_mul hy_le_B habs_3Lx (abs_nonneg _) (le_of_lt hBR_pos)
        linarith
      have h2 := mul_le_mul h1 habs_xy (abs_nonneg _) (by positivity)
      linarith
    have hden_ge : 12 * (L : ℝ) * (B : ℝ) ^ 2 ≤ 2 * (B : ℝ) * vecNormSq (intToRealVec k) := by
      have h1 : 20 * (L : ℝ) ^ 2 * (B : ℝ) ≤ 2 * (B : ℝ) * vecNormSq (intToRealVec k) := by
        have := mul_le_mul_of_nonneg_left hk_nsq_ge (by positivity : 0 ≤ 2 * (B : ℝ))
        linarith
      have h2 : 12 * (L : ℝ) * (B : ℝ) ^ 2 ≤ 20 * (L : ℝ) ^ 2 * (B : ℝ) := by
        have : 0 ≤ ((L : ℝ) * (B : ℝ)) * (20 * (L : ℝ) - 12 * (B : ℝ)) :=
          mul_nonneg (le_of_lt hLB_pos) (by linarith)
        linarith [show ((L : ℝ) * (B : ℝ)) * (20 * (L : ℝ) - 12 * (B : ℝ)) =
          20 * (L : ℝ) ^ 2 * (B : ℝ) - 12 * (L : ℝ) * (B : ℝ) ^ 2 by ring]
      linarith
    linarith
  have hfac2 : (3 * (N : ℝ) - 2) * (B : ℝ) ≤
      3 * (L : ℝ) - 2 * ε2 * y * (3 * (L : ℝ) - x) * (ε1 * x + ε2 * y) /
        vecNormSq (intToRealVec k) := by
    have hle := (abs_le.mp hpert_abs).2
    have h3L : (3 * (N : ℝ) - 2) * (B : ℝ) = 3 * (L : ℝ) - 2 * (B : ℝ) := by
      rw [hLR_eq]; ring
    linarith
  have hnum2_abs : (6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) * (B : ℝ) ^ 3 ≤ |num2| := by
    dsimp [num2]
    rw [abs_mul, abs_mul, hε1_abs, one_mul]
    have hf1_nn : 0 ≤ (6 * (N : ℝ) ^ 2 - 1) * (B : ℝ) ^ 2 :=
      mul_nonneg (le_of_lt h6N2_pos) (sq_nonneg _)
    have hf2_nn : 0 ≤ (3 * (N : ℝ) - 2) * (B : ℝ) :=
      mul_nonneg (by linarith) (le_of_lt hBR_pos)
    rw [abs_of_nonneg (le_trans hf1_nn hfac1), abs_of_nonneg (le_trans hf2_nn hfac2)]
    have hmul := mul_le_mul hfac1 hfac2 hf2_nn (le_trans hf1_nn hfac1)
    linarith [show ((6 * (N : ℝ) ^ 2 - 1) * (B : ℝ) ^ 2) * ((3 * (N : ℝ) - 2) * (B : ℝ)) =
      (6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) * (B : ℝ) ^ 3 by ring]
  have hden_le : vecNorm (intToRealVec k) * r1 * r2 ≤
      (Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) * (B : ℝ) ^ 3 := by
    have h12 : vecNorm (intToRealVec k) * r1 ≤
        (Real.sqrt 13 * (L : ℝ) + 2 * (B : ℝ)) * (3 * (L : ℝ) + (B : ℝ)) :=
      mul_le_mul hk_norm_le hr1_le (le_of_lt hr1_pos) (by positivity)
    have h123 : vecNorm (intToRealVec k) * r1 * r2 ≤
        (Real.sqrt 13 * (L : ℝ) + 2 * (B : ℝ)) * (3 * (L : ℝ) + (B : ℝ)) *
          (2 * (L : ℝ) + (B : ℝ)) :=
      mul_le_mul h12 hr2_le (le_of_lt hr2_pos) (by positivity)
    have hrhs_id : (Real.sqrt 13 * (L : ℝ) + 2 * (B : ℝ)) * (3 * (L : ℝ) + (B : ℝ)) *
        (2 * (L : ℝ) + (B : ℝ)) =
        (Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) * (B : ℝ) ^ 3 := by
      rw [hLR_eq]; ring
    linarith
  -- Lower bound 2 * cVecNorm ≥ 2 * |coord 2| ≥ rational_ratio ≥ 3 / √13 - 6 / N
  have hcoord_le : 2 * ‖symLeraySymbol (intToRealVec k) a1 a2 2‖ ≤
      2 * cVecNorm (symLeraySymbol (intToRealVec k) a1 a2) :=
    mul_le_mul_of_nonneg_left (coord_norm_le_cVecNorm _ 2) (by norm_num)
  have hcoord_val : 2 * ‖symLeraySymbol (intToRealVec k) a1 a2 2‖ =
      |num2| / (vecNorm (intToRealVec k) * r1 * r2) := by
    rw [hsym2, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (mul_pos (mul_pos two_pos hk_norm_pos) hr1_pos) hr2_pos)]
    field_simp [hk_norm_ne, ne_of_gt hr1_pos, ne_of_gt hr2_pos]
  have hrat_le : ((6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2)) /
      ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1)) ≤
      |num2| / (vecNorm (intToRealVec k) * r1 * r2) := by
    have hB3_pos : (0 : ℝ) < (B : ℝ) ^ 3 := pow_pos hBR_pos 3
    have hden_pos : 0 < vecNorm (intToRealVec k) * r1 * r2 :=
      mul_pos (mul_pos hk_norm_pos hr1_pos) hr2_pos
    have hden_ub_pos : 0 < (Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) *
        (2 * (N : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ hden_ub_pos hden_pos]
    have hmul1 : (6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) *
        (vecNorm (intToRealVec k) * r1 * r2) * (B : ℝ) ^ 3 ≤
        (6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) *
        ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) *
          (B : ℝ) ^ 3) * (B : ℝ) ^ 3 := by
      have hc_nn : 0 ≤ (6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) :=
        mul_nonneg (le_of_lt h6N2_pos) (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden_le hc_nn) (le_of_lt hB3_pos)
    have hmul2 : ((6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) * (B : ℝ) ^ 3) *
        ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) * (B : ℝ) ^ 3) ≤
        |num2| *
        ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) * (B : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hnum2_abs (by positivity)
    have htrans : (6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) *
        (vecNorm (intToRealVec k) * r1 * r2) * (B : ℝ) ^ 3 ≤
        |num2| * ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1)) *
          (B : ℝ) ^ 3 := by
      calc (6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) *
            (vecNorm (intToRealVec k) * r1 * r2) * (B : ℝ) ^ 3
          ≤ ((6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2) * (B : ℝ) ^ 3) *
              ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) *
                (B : ℝ) ^ 3) := by linarith
        _ ≤ |num2| *
              ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) *
                (B : ℝ) ^ 3) := hmul2
        _ = |num2| * ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1)) *
              (B : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_right htrans hB3_pos
  have hasymp_le : 3 / Real.sqrt 13 - 6 / (N : ℝ) ≤
      ((6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2)) /
      ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1)) := by
    have hlhs_eq : 3 / Real.sqrt 13 - 6 / (N : ℝ) =
        (3 * (N : ℝ) - 6 * Real.sqrt 13) / (Real.sqrt 13 * (N : ℝ)) := by
      field_simp [ne_of_gt hs13_pos, ne_of_gt hNR_pos]
    rw [hlhs_eq, div_le_div_iff₀ (mul_pos hs13_pos hNR_pos) (by positivity)]
    have hdiff : ((6 * (N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) - 2)) * (Real.sqrt 13 * (N : ℝ)) -
        (3 * (N : ℝ) - 6 * Real.sqrt 13) *
          ((Real.sqrt 13 * (N : ℝ) + 2) * (3 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1)) =
        (432 - 27 * Real.sqrt 13) * (N : ℝ) ^ 3 +
          (360 + 66 * Real.sqrt 13) * (N : ℝ) ^ 2 +
          (72 + 62 * Real.sqrt 13) * (N : ℝ) + 12 * Real.sqrt 13 := by
      ring_nf
      rw [hs13_sq]
      ring
    have hc3_pos : 0 < (432 - 27 * Real.sqrt 13) * (N : ℝ) ^ 3 :=
      mul_pos (by linarith) (pow_pos hNR_pos 3)
    have hrest_pos : 0 < (360 + 66 * Real.sqrt 13) * (N : ℝ) ^ 2 +
        (72 + 62 * Real.sqrt 13) * (N : ℝ) + 12 * Real.sqrt 13 := by positivity
    linarith
  linarith

private theorem arc1Diff_symbol_lower_bound {N L : ℕ} (hN : 4 ≤ N) (hL : L = N * 4 ^ (2 * N))
    {m1 m2 : Fin N} (hne : m1 ≠ m2) :
    let k := lacunaryWave N L (.arc1Pos m1) + lacunaryWave N L (.arc1Neg m2)
    1 - 1 / (N : ℝ) ≤
      2 * cVecNorm (symLeraySymbol (intToRealVec k)
        (lacunaryAmp N L (.arc1Pos m1)) (lacunaryAmp N L (.arc1Neg m2))) := by
  dsimp only
  set B : ℕ := 4 ^ (2 * N)
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by
    have : 0 < B := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hLR_eq : (L : ℝ) = (N : ℝ) * (B : ℝ) := by rw [hL]; push_cast; ring
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by rw [hLR_eq]; positivity
  set x1 : ℝ := ((4 ^ m1.1 : ℕ) : ℝ)
  set x2 : ℝ := ((4 ^ m2.1 : ℕ) : ℝ)
  have hx1_nn : 0 ≤ x1 := by positivity
  have hx2_nn : 0 ≤ x2 := by positivity
  have hx1_le_B : x1 ≤ (B : ℝ) := by
    dsimp only [x1, B]
    have : 4 ^ m1.1 ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hx2_le_B : x2 ≤ (B : ℝ) := by
    dsimp only [x2, B]
    have : 4 ^ m2.1 ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  set d : ℝ := x1 - x2
  have hd_ne : d ≠ 0 := by
    intro h0
    have hm_ne : m1.1 ≠ m2.1 := fun h => hne (Fin.ext h)
    have hZ : (4 ^ m1.1 : ℤ) = (4 ^ m2.1 : ℤ) := by
      have hR : ((4 ^ m1.1 : ℕ) : ℝ) = ((4 ^ m2.1 : ℕ) : ℝ) := by dsimp [d, x1, x2] at h0; linarith
      have hN_eq : 4 ^ m1.1 = 4 ^ m2.1 := by exact_mod_cast hR
      exact_mod_cast hN_eq
    exact hm_ne (pow4_inj_int hZ)
  set k := lacunaryWave N L (.arc1Pos m1) + lacunaryWave N L (.arc1Neg m2)
  have hk_coords : intToRealVec k 0 = 0 ∧ intToRealVec k 1 = d ∧ intToRealVec k 2 = d := by
    dsimp [k, lacunaryWave, arc1BaseWave, intToRealVec, d, x1, x2]
    push_cast; exact ⟨by ring, by ring, by ring⟩
  have hk_nsq : vecNormSq (intToRealVec k) = 2 * d ^ 2 := by
    unfold vecNormSq vecDot
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]; ring
  have hk_nsq_pos : 0 < vecNormSq (intToRealVec k) := by
    rw [hk_nsq]; exact mul_pos two_pos (sq_pos_of_ne_zero hd_ne)
  have hk_nsq_ne : vecNormSq (intToRealVec k) ≠ 0 := ne_of_gt hk_nsq_pos
  have hk_norm_pos : 0 < vecNorm (intToRealVec k) := Real.sqrt_pos.mpr hk_nsq_pos
  have hk_norm_ne : vecNorm (intToRealVec k) ≠ 0 := ne_of_gt hk_norm_pos
  set r1 : ℝ := Real.sqrt (9 * (L : ℝ) ^ 2 + x1 ^ 2)
  set r2 : ℝ := Real.sqrt (9 * (L : ℝ) ^ 2 + x2 ^ 2)
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by positivity)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by positivity)
  have hr1_le : r1 ≤ 3 * (L : ℝ) + (B : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (L : ℝ) + (B : ℝ))]
    apply Real.sqrt_le_sqrt
    have : x1 ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ hx1_nn hx1_le_B 2
    nlinarith
  have hr2_le : r2 ≤ 3 * (L : ℝ) + (B : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (L : ℝ) + (B : ℝ))]
    apply Real.sqrt_le_sqrt
    have : x2 ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ hx2_nn hx2_le_B 2
    nlinarith
  set a1 := lacunaryAmp N L (.arc1Pos m1)
  set a2 := lacunaryAmp N L (.arc1Neg m2)
  have hda1 : realComplexDot (intToRealVec k) a1 = (((3 * (L : ℝ) * d) / r1 : ℝ) : ℂ) := by
    dsimp [a1, lacunaryAmp]; unfold realComplexDot arc1Amp
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr1_def : Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m1.1 : ℕ) : ℝ) ^ 2) = r1 := rfl
    rw [hr1_def]; push_cast; ring
  have hda2 : realComplexDot (intToRealVec k) a2 = (((3 * (L : ℝ) * d) / r2 : ℝ) : ℂ) := by
    dsimp [a2, lacunaryAmp]; unfold realComplexDot arc1Amp
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr2_def : Real.sqrt (9 * (L : ℝ) ^ 2 + ((4 ^ m2.1 : ℕ) : ℝ) ^ 2) = r2 := rfl
    rw [hr2_def]; push_cast; ring
  have hsym1 : symLeraySymbol (intToRealVec k) a1 a2 1 =
      ((-(9 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2) : ℝ) : ℂ) := by
    unfold symLeraySymbol lerayProject
    simp only [hk_norm_ne, hk_nsq_ne, ↓reduceIte]
    rw [hda1, hda2, hk_coords.2.1, hk_nsq]
    have ha1_1 : a1 1 = 0 := by dsimp [a1, lacunaryAmp, arc1Amp]; simp
    have ha2_1 : a2 1 = 0 := by dsimp [a2, lacunaryAmp, arc1Amp]; simp
    rw [ha1_1, ha2_1]
    have hr1C : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr1_pos)
    have hr2C : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr2_pos)
    have hkC : (vecNorm (intToRealVec k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_norm_ne
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
    push_cast; field_simp [hr1C, hr2C, hkC, hdC]; ring
  have hsym2 : symLeraySymbol (intToRealVec k) a1 a2 2 =
      (((9 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2) : ℝ) : ℂ) := by
    unfold symLeraySymbol lerayProject
    simp only [hk_norm_ne, hk_nsq_ne, ↓reduceIte]
    rw [hda1, hda2, hk_coords.2.2, hk_nsq]
    have ha1_2 : a1 2 = ((3 * (L : ℝ) / r1 : ℝ) : ℂ) := rfl
    have ha2_2 : a2 2 = ((3 * (L : ℝ) / r2 : ℝ) : ℂ) := rfl
    rw [ha1_2, ha2_2]
    have hr1C : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr1_pos)
    have hr2C : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr2_pos)
    have hkC : (vecNorm (intToRealVec k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_norm_ne
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
    push_cast; field_simp [hr1C, hr2C, hkC, hdC]; ring
  have hsq_ge : (9 * (L : ℝ) ^ 2 / (r1 * r2)) ^ 2 ≤
      4 * cVecNormSq (symLeraySymbol (intToRealVec k) a1 a2) := by
    unfold cVecNormSq
    rw [Fin.sum_univ_three, hsym1, hsym2, Complex.normSq_ofReal, Complex.normSq_ofReal]
    have h0_nn := Complex.normSq_nonneg (symLeraySymbol (intToRealVec k) a1 a2 0)
    have hsum12 : 4 * ((-(9 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2)) *
        (-(9 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2)) +
      ((9 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2)) *
        ((9 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2))) =
      (9 * (L : ℝ) ^ 2 / (r1 * r2)) ^ 2 := by
      have hkn2 : vecNorm (intToRealVec k) ^ 2 = 2 * d ^ 2 := by rw [vecNorm_sq, hk_nsq]
      field_simp [hk_norm_ne, ne_of_gt hr1_pos, ne_of_gt hr2_pos]
      rw [hkn2]; ring
    linarith
  have hnorm_ge : 9 * (L : ℝ) ^ 2 / (r1 * r2) ≤
      2 * cVecNorm (symLeraySymbol (intToRealVec k) a1 a2) := by
    have hrhs_sq : (2 * cVecNorm (symLeraySymbol (intToRealVec k) a1 a2)) ^ 2 =
        4 * cVecNormSq (symLeraySymbol (intToRealVec k) a1 a2) := by
      rw [mul_pow, cVecNorm_sq]; ring
    rw [← hrhs_sq] at hsq_ge
    exact (sq_le_sq₀ (by positivity)
      (mul_nonneg two_pos.le (cVecNorm_nonneg _))).mp hsq_ge
  have hrat_ge : 9 * (N : ℝ) ^ 2 / (3 * (N : ℝ) + 1) ^ 2 ≤ 9 * (L : ℝ) ^ 2 / (r1 * r2) := by
    have hr12_le : r1 * r2 ≤ (3 * (L : ℝ) + (B : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul hr1_le hr2_le (le_of_lt hr2_pos) (by positivity)
    have hstep : 9 * (L : ℝ) ^ 2 / (3 * (L : ℝ) + (B : ℝ)) ^ 2 ≤ 9 * (L : ℝ) ^ 2 / (r1 * r2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hr1_pos hr2_pos) hr12_le
    have hid : 9 * (L : ℝ) ^ 2 / (3 * (L : ℝ) + (B : ℝ)) ^ 2 =
        9 * (N : ℝ) ^ 2 / (3 * (N : ℝ) + 1) ^ 2 := by
      rw [hLR_eq]; field_simp [ne_of_gt hBR_pos]
    linarith
  have hasymp : 1 - 1 / (N : ℝ) ≤ 9 * (N : ℝ) ^ 2 / (3 * (N : ℝ) + 1) ^ 2 := by
    have h1 : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by
      field_simp [ne_of_gt hNR_pos]
    rw [h1, div_le_div_iff₀ hNR_pos (by positivity)]
    have : 9 * (N : ℝ) ^ 2 * (N : ℝ) - ((N : ℝ) - 1) * (3 * (N : ℝ) + 1) ^ 2 =
        3 * (N : ℝ) ^ 2 + 5 * (N : ℝ) + 1 := by ring
    have hpos : 0 < 3 * (N : ℝ) ^ 2 + 5 * (N : ℝ) + 1 := by positivity
    linarith
  linarith

private theorem arc2Diff_symbol_lower_bound {N L : ℕ} (hN : 4 ≤ N) (hL : L = N * 4 ^ (2 * N))
    {n1 n2 : Fin N} (hne : n1 ≠ n2) :
    let k := lacunaryWave N L (.arc2Pos n1) + lacunaryWave N L (.arc2Neg n2)
    1 - 1 / (N : ℝ) ≤
      2 * cVecNorm (symLeraySymbol (intToRealVec k)
        (lacunaryAmp N L (.arc2Pos n1)) (lacunaryAmp N L (.arc2Neg n2))) := by
  dsimp only
  set B : ℕ := 4 ^ (2 * N)
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by
    have : 0 < B := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hLR_eq : (L : ℝ) = (N : ℝ) * (B : ℝ) := by rw [hL]; push_cast; ring
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by rw [hLR_eq]; positivity
  set y1 : ℝ := ((4 ^ (N + n1.1) : ℕ) : ℝ)
  set y2 : ℝ := ((4 ^ (N + n2.1) : ℕ) : ℝ)
  have hy1_nn : 0 ≤ y1 := by positivity
  have hy2_nn : 0 ≤ y2 := by positivity
  have hy1_le_B : y1 ≤ (B : ℝ) := by
    dsimp only [y1, B]
    have : 4 ^ (N + n1.1) ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hy2_le_B : y2 ≤ (B : ℝ) := by
    dsimp only [y2, B]
    have : 4 ^ (N + n2.1) ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  set d : ℝ := y1 - y2
  have hd_ne : d ≠ 0 := by
    intro h0
    have hn_ne : N + n1.1 ≠ N + n2.1 := fun h => hne (Fin.ext (by omega))
    have hZ : (4 ^ (N + n1.1) : ℤ) = (4 ^ (N + n2.1) : ℤ) := by
      have hR : ((4 ^ (N + n1.1) : ℕ) : ℝ) = ((4 ^ (N + n2.1) : ℕ) : ℝ) := by
        dsimp [d, y1, y2] at h0; linarith
      have hN_eq : 4 ^ (N + n1.1) = 4 ^ (N + n2.1) := by exact_mod_cast hR
      exact_mod_cast hN_eq
    exact hn_ne (pow4_inj_int hZ)
  set k := lacunaryWave N L (.arc2Pos n1) + lacunaryWave N L (.arc2Neg n2)
  have hk_coords : intToRealVec k 0 = d ∧ intToRealVec k 1 = 0 ∧ intToRealVec k 2 = d := by
    dsimp [k, lacunaryWave, arc2BaseWave, intToRealVec, d, y1, y2]
    push_cast; exact ⟨by ring, by ring, by ring⟩
  have hk_nsq : vecNormSq (intToRealVec k) = 2 * d ^ 2 := by
    unfold vecNormSq vecDot
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]; ring
  have hk_nsq_pos : 0 < vecNormSq (intToRealVec k) := by
    rw [hk_nsq]; exact mul_pos two_pos (sq_pos_of_ne_zero hd_ne)
  have hk_nsq_ne : vecNormSq (intToRealVec k) ≠ 0 := ne_of_gt hk_nsq_pos
  have hk_norm_pos : 0 < vecNorm (intToRealVec k) := Real.sqrt_pos.mpr hk_nsq_pos
  have hk_norm_ne : vecNorm (intToRealVec k) ≠ 0 := ne_of_gt hk_norm_pos
  set r1 : ℝ := Real.sqrt (4 * (L : ℝ) ^ 2 + y1 ^ 2)
  set r2 : ℝ := Real.sqrt (4 * (L : ℝ) ^ 2 + y2 ^ 2)
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by positivity)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by positivity)
  have hr1_le : r1 ≤ 2 * (L : ℝ) + (B : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (L : ℝ) + (B : ℝ))]
    apply Real.sqrt_le_sqrt
    have : y1 ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ hy1_nn hy1_le_B 2
    nlinarith
  have hr2_le : r2 ≤ 2 * (L : ℝ) + (B : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (L : ℝ) + (B : ℝ))]
    apply Real.sqrt_le_sqrt
    have : y2 ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ hy2_nn hy2_le_B 2
    nlinarith
  set a1 := lacunaryAmp N L (.arc2Pos n1)
  set a2 := lacunaryAmp N L (.arc2Neg n2)
  have hda1 : realComplexDot (intToRealVec k) a1 = (((2 * (L : ℝ) * d) / r1 : ℝ) : ℂ) := by
    dsimp [a1, lacunaryAmp]; unfold realComplexDot arc2Amp
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr1_def : Real.sqrt (4 * (L : ℝ) ^ 2 + ((4 ^ (N + n1.1) : ℕ) : ℝ) ^ 2) = r1 := rfl
    rw [hr1_def]; push_cast; ring
  have hda2 : realComplexDot (intToRealVec k) a2 = (((2 * (L : ℝ) * d) / r2 : ℝ) : ℂ) := by
    dsimp [a2, lacunaryAmp]; unfold realComplexDot arc2Amp
    rw [Fin.sum_univ_three, hk_coords.1, hk_coords.2.1, hk_coords.2.2]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr2_def : Real.sqrt (4 * (L : ℝ) ^ 2 + ((4 ^ (N + n2.1) : ℕ) : ℝ) ^ 2) = r2 := rfl
    rw [hr2_def]; push_cast; ring
  have hsym0 : symLeraySymbol (intToRealVec k) a1 a2 0 =
      (((4 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2) : ℝ) : ℂ) := by
    unfold symLeraySymbol lerayProject
    simp only [hk_norm_ne, hk_nsq_ne, ↓reduceIte]
    rw [hda1, hda2, hk_coords.1, hk_nsq]
    have ha1_0 : a1 0 = ((2 * (L : ℝ) / r1 : ℝ) : ℂ) := rfl
    have ha2_0 : a2 0 = ((2 * (L : ℝ) / r2 : ℝ) : ℂ) := rfl
    rw [ha1_0, ha2_0]
    have hr1C : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr1_pos)
    have hr2C : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr2_pos)
    have hkC : (vecNorm (intToRealVec k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_norm_ne
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
    push_cast; field_simp [hr1C, hr2C, hkC, hdC]; ring
  have hsym2 : symLeraySymbol (intToRealVec k) a1 a2 2 =
      ((-(4 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2) : ℝ) : ℂ) := by
    unfold symLeraySymbol lerayProject
    simp only [hk_norm_ne, hk_nsq_ne, ↓reduceIte]
    rw [hda1, hda2, hk_coords.2.2, hk_nsq]
    have ha1_2 : a1 2 = 0 := by dsimp [a1, lacunaryAmp, arc2Amp]; simp
    have ha2_2 : a2 2 = 0 := by dsimp [a2, lacunaryAmp, arc2Amp]; simp
    rw [ha1_2, ha2_2]
    have hr1C : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr1_pos)
    have hr2C : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr2_pos)
    have hkC : (vecNorm (intToRealVec k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_norm_ne
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
    push_cast; field_simp [hr1C, hr2C, hkC, hdC]; ring
  have hsq_ge : (4 * (L : ℝ) ^ 2 / (r1 * r2)) ^ 2 ≤
      4 * cVecNormSq (symLeraySymbol (intToRealVec k) a1 a2) := by
    unfold cVecNormSq
    rw [Fin.sum_univ_three, hsym0, hsym2, Complex.normSq_ofReal, Complex.normSq_ofReal]
    have h1_nn := Complex.normSq_nonneg (symLeraySymbol (intToRealVec k) a1 a2 1)
    have hsum02 : 4 * (((4 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2)) *
        ((4 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2)) +
      (-(4 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2)) *
        (-(4 * (L : ℝ) ^ 2 * d) / (2 * vecNorm (intToRealVec k) * r1 * r2))) =
      (4 * (L : ℝ) ^ 2 / (r1 * r2)) ^ 2 := by
      have hkn2 : vecNorm (intToRealVec k) ^ 2 = 2 * d ^ 2 := by rw [vecNorm_sq, hk_nsq]
      field_simp [hk_norm_ne, ne_of_gt hr1_pos, ne_of_gt hr2_pos]
      rw [hkn2]; ring
    linarith
  have hnorm_ge : 4 * (L : ℝ) ^ 2 / (r1 * r2) ≤
      2 * cVecNorm (symLeraySymbol (intToRealVec k) a1 a2) := by
    have hrhs_sq : (2 * cVecNorm (symLeraySymbol (intToRealVec k) a1 a2)) ^ 2 =
        4 * cVecNormSq (symLeraySymbol (intToRealVec k) a1 a2) := by
      rw [mul_pow, cVecNorm_sq]; ring
    rw [← hrhs_sq] at hsq_ge
    exact (sq_le_sq₀ (by positivity)
      (mul_nonneg two_pos.le (cVecNorm_nonneg _))).mp hsq_ge
  have hrat_ge : 4 * (N : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 ≤ 4 * (L : ℝ) ^ 2 / (r1 * r2) := by
    have hr12_le : r1 * r2 ≤ (2 * (L : ℝ) + (B : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul hr1_le hr2_le (le_of_lt hr2_pos) (by positivity)
    have hstep : 4 * (L : ℝ) ^ 2 / (2 * (L : ℝ) + (B : ℝ)) ^ 2 ≤ 4 * (L : ℝ) ^ 2 / (r1 * r2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hr1_pos hr2_pos) hr12_le
    have hid : 4 * (L : ℝ) ^ 2 / (2 * (L : ℝ) + (B : ℝ)) ^ 2 =
        4 * (N : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 := by
      rw [hLR_eq]; field_simp [ne_of_gt hBR_pos]
    linarith
  have hasymp : 1 - 1 / (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 := by
    have h1 : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by
      field_simp [ne_of_gt hNR_pos]
    rw [h1, div_le_div_iff₀ hNR_pos (by positivity)]
    have : 4 * (N : ℝ) ^ 2 * (N : ℝ) - ((N : ℝ) - 1) * (2 * (N : ℝ) + 1) ^ 2 =
        3 * (N : ℝ) + 1 := by ring
    have hpos : 0 < 3 * (N : ℝ) + 1 := by positivity
    linarith
  linarith

/-! ## Total Nonlinearity Lower Bound and Asymptotic Lower-Bound Theorem on `𝕋³` -/

private theorem card_offDiag_fin_cast (N : ℕ) :
    ((((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)).card : ℕ) : ℝ) =
      (N : ℝ) ^ 2 - (N : ℝ) := by
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  set D := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => ¬ p.1 ≠ p.2)
  have hsum : S.card + D.card = (Finset.univ : Finset (Fin N × Fin N)).card :=
    Finset.card_filter_add_card_filter_not _
  have hD_eq : D = (Finset.univ : Finset (Fin N)).image (fun m => (m, m)) := by
    ext ⟨m1, m2⟩
    simp [D, eq_comm]
  have hD_card : D.card = N := by
    rw [hD_eq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    simp
  have huniv_card : (Finset.univ : Finset (Fin N × Fin N)).card = N * N := by simp
  rw [hD_card, huniv_card] at hsum
  have hR : (S.card : ℝ) + (N : ℝ) = (N : ℝ) * (N : ℝ) := by exact_mod_cast hsum
  linarith [sq (N : ℝ)]

private theorem lacunary_nonlinearity_norm_ge {N L : ℕ}
    (hN : 4 ≤ N) (hL : L = N * 4 ^ (2 * N)) :
    (2 + 12 / Real.sqrt 13) * (N : ℝ) ^ 2 - 28 * (N : ℝ) ≤
      torusXMinusOneNorm (torusConvectiveNonlinearity (lacunaryVelocity N L)) := by
  have h4BL : 4 * 4 ^ (2 * N) ≤ L := by
    rw [hL]; exact Nat.mul_le_mul_right _ hN
  have hBL : 4 ^ (2 * N) ≤ L := le_trans (Nat.le_mul_of_pos_left _ (by decide)) h4BL
  set u := lacunaryVelocity N L
  have hN_sum : TorusSummableXMinusOne (torusConvectiveNonlinearity u) :=
    (torus_tsum_navierStokes_leiLin_bilinear_bound_11_32
      (lacunaryVelocity_meanZero hBL) (lacunaryVelocity_divFree N L)
      (lacunaryVelocity_realitySymmetric N L) (lacunaryVelocity_summableXOne N L)).1
  set fN : Wavevector → ℝ := fun k =>
    if k = 0 then 0 else cVecNorm (torusConvectiveNonlinearity u k) / vecNorm (intToRealVec k)
  have hfN_nn : ∀ k, 0 ≤ fN k := fun k => by
    dsimp [fN]; split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)]
  -- Define the three collision-free wavevector images
  set idxCross : Finset (Bool × Bool × Fin N × Fin N) := Finset.univ
  set gCross : Bool × Bool × Fin N × Fin N → Wavevector := fun q =>
    lacunaryWave N L (crossIdx1 q.1 q.2.2.1) + lacunaryWave N L (crossIdx2 q.2.1 q.2.2.2)
  set FCross : Finset Wavevector := idxCross.image gCross
  set idxOff : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  set gArc1 : Fin N × Fin N → Wavevector := fun p =>
    lacunaryWave N L (.arc1Pos p.1) + lacunaryWave N L (.arc1Neg p.2)
  set FArc1 : Finset Wavevector := idxOff.image gArc1
  set gArc2 : Fin N × Fin N → Wavevector := fun p =>
    lacunaryWave N L (.arc2Pos p.1) + lacunaryWave N L (.arc2Neg p.2)
  set FArc2 : Finset Wavevector := idxOff.image gArc2
  -- Disjointness via (k 0 = 0, k 1 = 0) signature
  have hdisj_C1 : Disjoint FCross FArc1 := by
    rw [Finset.disjoint_left]; intro k hkC hk1
    rcases Finset.mem_image.mp hkC with ⟨q, _, rfl⟩
    rcases Finset.mem_image.mp hk1 with ⟨p, hp, hEq⟩
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have h0_zero := (arc1Diff_sum_unique h4BL hne).2.1
    have h0_nz := (cross_sum_unique h4BL q.1 q.2.1 q.2.2.1 q.2.2.2).2.1
    have hEq0 : (lacunaryWave N L (.arc1Pos p.1) + lacunaryWave N L (.arc1Neg p.2)) 0 =
        (lacunaryWave N L (crossIdx1 q.1 q.2.2.1) + lacunaryWave N L (crossIdx2 q.2.1 q.2.2.2)) 0 :=
      congrFun hEq 0
    exact h0_nz (hEq0.symm.trans h0_zero)
  have hdisj_C1_2 : Disjoint (FCross ∪ FArc1) FArc2 := by
    rw [Finset.disjoint_left]; intro k hkC1 hk2
    rcases Finset.mem_image.mp hk2 with ⟨p2, hp2, rfl⟩
    have hne2 : p2.1 ≠ p2.2 := (Finset.mem_filter.mp hp2).2
    have h1_zero := (arc2Diff_sum_unique h4BL hne2).2.2.1
    rcases Finset.mem_union.mp hkC1 with hkC | hk1
    · rcases Finset.mem_image.mp hkC with ⟨q, _, hEq⟩
      have h1_nz := (cross_sum_unique h4BL q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.1
      have hEq1 : (lacunaryWave N L (crossIdx1 q.1 q.2.2.1) +
          lacunaryWave N L (crossIdx2 q.2.1 q.2.2.2)) 1 =
          (lacunaryWave N L (.arc2Pos p2.1) + lacunaryWave N L (.arc2Neg p2.2)) 1 :=
        congrFun hEq 1
      exact h1_nz (hEq1.trans h1_zero)
    · rcases Finset.mem_image.mp hk1 with ⟨p1, hp1, hEq⟩
      have hne1 : p1.1 ≠ p1.2 := (Finset.mem_filter.mp hp1).2
      have h1_nz := (arc1Diff_sum_unique h4BL hne1).2.2.1
      have hEq1 : (lacunaryWave N L (.arc1Pos p1.1) + lacunaryWave N L (.arc1Neg p1.2)) 1 =
          (lacunaryWave N L (.arc2Pos p2.1) + lacunaryWave N L (.arc2Neg p2.2)) 1 :=
        congrFun hEq 1
      exact h1_nz (hEq1.trans h1_zero)
  -- Injectivity of gCross, gArc1, gArc2 on their index sets
  have hgCross_inj : Set.InjOn gCross idxCross := by
    intro ⟨s1, s2, m, n⟩ _ ⟨s1', s2', m', n'⟩ _ hEq
    have huniq := (cross_sum_unique h4BL s1 s2 m n).2.2.2
      (crossIdx1 s1' m') (crossIdx2 s2' n') hEq.symm
    rcases huniq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hs1m : s1' = s1 ∧ m' = m := by
        cases s1' <;> cases s1 <;> dsimp [crossIdx1] at h1 <;> cases h1 <;> exact ⟨rfl, rfl⟩
      have hs2n : s2' = s2 ∧ n' = n := by
        cases s2' <;> cases s2 <;> dsimp [crossIdx2] at h2 <;> cases h2 <;> exact ⟨rfl, rfl⟩
      rw [hs1m.1, hs1m.2, hs2n.1, hs2n.2]
    · exfalso; cases s1' <;> cases s2 <;> dsimp [crossIdx1, crossIdx2] at h1 <;> cases h1
  have hgArc1_inj : Set.InjOn gArc1 idxOff := by
    intro ⟨m1, m2⟩ hp ⟨m1', m2'⟩ _ hEq
    have hne : m1 ≠ m2 := (Finset.mem_filter.mp hp).2
    have huniq := (arc1Diff_sum_unique h4BL hne).2.2.2 (.arc1Pos m1') (.arc1Neg m2') hEq.symm
    rcases huniq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h1; cases h2; rfl
    · cases h1
  have hgArc2_inj : Set.InjOn gArc2 idxOff := by
    intro ⟨n1, n2⟩ hp ⟨n1', n2'⟩ _ hEq
    have hne : n1 ≠ n2 := (Finset.mem_filter.mp hp).2
    have huniq := (arc2Diff_sum_unique h4BL hne).2.2.2 (.arc2Pos n1') (.arc2Neg n2') hEq.symm
    rcases huniq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h1; cases h2; rfl
    · cases h1
  -- Lower bound each of the three sums
  have hsum_Cross : ((12 / Real.sqrt 13) * (N : ℝ) ^ 2 - 24 * (N : ℝ)) ≤ ∑ k ∈ FCross, fN k := by
    rw [Finset.sum_image hgCross_inj]
    have hpt : ∀ q ∈ idxCross, 3 / Real.sqrt 13 - 6 / (N : ℝ) ≤ fN (gCross q) := by
      rintro ⟨s1, s2, m, n⟩ _
      obtain ⟨hi_ne, hk0_ne, _, huniq⟩ := cross_sum_unique h4BL s1 s2 m n
      have hk_ne : gCross (s1, s2, m, n) ≠ 0 := fun h0 => hk0_ne (congrFun h0 0)
      dsimp [fN]
      simp only [hk_ne, ↓reduceIte]
      rw [lacunary_unique_pair_mode_norm hBL hi_ne hk_ne huniq]
      exact cross_symbol_lower_bound hN hL s1 s2 m n
    have hle := Finset.sum_le_sum hpt
    have hcard : (idxCross.card : ℝ) = 4 * (N : ℝ) ^ 2 := by
      have : idxCross.card = 2 * (2 * (N * N)) := by simp [idxCross]
      rw [this]; push_cast; ring
    have hNR_ne : (N : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      exact ne_of_gt this
    have hconst : (∑ _q ∈ idxCross, (3 / Real.sqrt 13 - 6 / (N : ℝ))) =
        (12 / Real.sqrt 13) * (N : ℝ) ^ 2 - 24 * (N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [hNR_ne]; ring
    linarith
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsum_Arc1 : (N : ℝ) ^ 2 - 2 * (N : ℝ) ≤ ∑ k ∈ FArc1, fN k := by
    rw [Finset.sum_image hgArc1_inj]
    have hpt : ∀ p ∈ idxOff, 1 - 1 / (N : ℝ) ≤ fN (gArc1 p) := by
      rintro ⟨m1, m2⟩ hp
      have hne : m1 ≠ m2 := (Finset.mem_filter.mp hp).2
      obtain ⟨hi_ne, _, hk1_ne, huniq⟩ := arc1Diff_sum_unique h4BL hne
      have hk_ne : gArc1 (m1, m2) ≠ 0 := fun h0 => hk1_ne (congrFun h0 1)
      dsimp [fN]
      simp only [hk_ne, ↓reduceIte]
      rw [lacunary_unique_pair_mode_norm hBL hi_ne hk_ne huniq]
      exact arc1Diff_symbol_lower_bound hN hL hne
    have hle := Finset.sum_le_sum hpt
    have hconst : (∑ _p ∈ idxOff, (1 - 1 / (N : ℝ))) = ((N : ℝ) - 1) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_fin_cast N]
      field_simp [ne_of_gt hNR_pos]
    have hsq_exp : ((N : ℝ) - 1) ^ 2 = (N : ℝ) ^ 2 - 2 * (N : ℝ) + 1 := by ring
    linarith
  have hsum_Arc2 : (N : ℝ) ^ 2 - 2 * (N : ℝ) ≤ ∑ k ∈ FArc2, fN k := by
    rw [Finset.sum_image hgArc2_inj]
    have hpt : ∀ p ∈ idxOff, 1 - 1 / (N : ℝ) ≤ fN (gArc2 p) := by
      rintro ⟨n1, n2⟩ hp
      have hne : n1 ≠ n2 := (Finset.mem_filter.mp hp).2
      obtain ⟨hi_ne, hk0_ne, _, huniq⟩ := arc2Diff_sum_unique h4BL hne
      have hk_ne : gArc2 (n1, n2) ≠ 0 := fun h0 => hk0_ne (congrFun h0 0)
      dsimp [fN]
      simp only [hk_ne, ↓reduceIte]
      rw [lacunary_unique_pair_mode_norm hBL hi_ne hk_ne huniq]
      exact arc2Diff_symbol_lower_bound hN hL hne
    have hle := Finset.sum_le_sum hpt
    have hconst : (∑ _p ∈ idxOff, (1 - 1 / (N : ℝ))) = ((N : ℝ) - 1) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_fin_cast N]
      field_simp [ne_of_gt hNR_pos]
    have hsq_exp : ((N : ℝ) - 1) ^ 2 = (N : ℝ) ^ 2 - 2 * (N : ℝ) + 1 := by ring
    linarith
  -- Combine all three disjoint finsets into tsum
  have htsum_ge : (∑ k ∈ FCross ∪ FArc1 ∪ FArc2, fN k) ≤
      torusXMinusOneNorm (torusConvectiveNonlinearity u) :=
    hN_sum.sum_le_tsum _ (fun k _ => hfN_nn k)
  rw [Finset.sum_union hdisj_C1_2, Finset.sum_union hdisj_C1] at htsum_ge
  linarith

/-- **Collision-Free Orthogonal Two-Arc Lacunary Lower-Bound Theorem on `𝕋³`**:
For every `ε > 0`, there exists a nonzero finite-support, mean-zero, divergence-free, Hermitian
reality-symmetric velocity field `u` on `𝕋³` such that
`(3 / 25 + 18 / (25 √13) - ε) ‖u‖_{𝒳⁻¹(𝕋³)} ‖u‖_{𝒳¹(𝕋³)} ≤ ‖𝒩_{𝕋³}(u)‖_{𝒳⁻¹(𝕋³)}`. -/
theorem two_arc_lacunary_lower_bound :
    ∀ ε : ℝ, 0 < ε →
      ∃ u : TorusVelocity,
        IsMeanZero u ∧
        IsTorusDivergenceFree u ∧
        IsTorusRealitySymmetric u ∧
        TorusSummableXOne u ∧
        0 < torusXMinusOneNorm u ∧
        0 < torusXOneNorm u ∧
        (twoArcLacunaryConstant - ε) * torusXMinusOneNorm u * torusXOneNorm u ≤
          torusXMinusOneNorm (torusConvectiveNonlinearity u) := by
  intro ε hε
  rcases le_or_gt twoArcLacunaryConstant ε with hlarge | hsmall
  · -- When ε ≥ twoArcLacunaryConstant, LHS ≤ 0 ≤ RHS already for N = 4
    set N : ℕ := 4
    set L : ℕ := N * 4 ^ (2 * N)
    have hBL : 4 ^ (2 * N) ≤ L := Nat.le_mul_of_pos_left _ (by decide)
    obtain ⟨hpos_m1, hpos_1⟩ := lacunaryVelocity_norms_pos (by decide : 1 ≤ N) hBL
    refine ⟨lacunaryVelocity N L, lacunaryVelocity_meanZero hBL,
      lacunaryVelocity_divFree N L, lacunaryVelocity_realitySymmetric N L,
      lacunaryVelocity_summableXOne N L, hpos_m1, hpos_1, ?_⟩
    have hneg : (twoArcLacunaryConstant - ε) * torusXMinusOneNorm (lacunaryVelocity N L) *
        torusXOneNorm (lacunaryVelocity N L) ≤ 0 := by
      have h1 : (twoArcLacunaryConstant - ε) * torusXMinusOneNorm (lacunaryVelocity N L) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpos_m1)
      exact mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt hpos_1)
    exact le_trans hneg (torusXMinusOneNorm_nonneg _)
  · -- When 0 < ε < twoArcLacunaryConstant, choose N = max 4 (⌈3 / ε⌉₊ + 1)
    set N : ℕ := max 4 (Nat.ceil (3 / ε) + 1)
    set L : ℕ := N * 4 ^ (2 * N)
    have hN4 : 4 ≤ N := le_max_left _ _
    have hN1 : 1 ≤ N := by omega
    have hBL : 4 ^ (2 * N) ≤ L := Nat.le_mul_of_pos_left _ hN1
    obtain ⟨hpos_m1, hpos_1⟩ := lacunaryVelocity_norms_pos hN1 hBL
    refine ⟨lacunaryVelocity N L, lacunaryVelocity_meanZero hBL,
      lacunaryVelocity_divFree N L, lacunaryVelocity_realitySymmetric N L,
      lacunaryVelocity_summableXOne N L, hpos_m1, hpos_1, ?_⟩
    have hprod_le := lacunaryVelocity_norm_product_le hN1 (rfl : L = N * 4 ^ (2 * N))
    have hnl_ge := lacunary_nonlinearity_norm_ge hN4 (rfl : L = N * 4 ^ (2 * N))
    have hNR_ge_ceil : 3 / ε < (N : ℝ) := by
      have h1 : Nat.ceil (3 / ε) + 1 ≤ N := le_max_right _ _
      have h2 : (Nat.ceil (3 / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
      have h3 : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
      linarith
    have hεN : 3 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hNR_ge_ceil
      linarith
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hc_lt1 : twoArcLacunaryConstant < 1 :=
      lt_trans twoArcLacunaryConstant_lt_11_div_32 (by norm_num)
    have hc_50_3 : twoArcLacunaryConstant * (50 / 3 : ℝ) = 2 + 12 / Real.sqrt 13 := by
      unfold twoArcLacunaryConstant; ring
    have hstep1 : (twoArcLacunaryConstant - ε) * torusXMinusOneNorm (lacunaryVelocity N L) *
        torusXOneNorm (lacunaryVelocity N L) ≤
        (twoArcLacunaryConstant - ε) * ((50 / 3 : ℝ) * (N : ℝ) ^ 2 + (20 / 3 : ℝ) * (N : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_le (by linarith)
    have hstep2 : (twoArcLacunaryConstant - ε) *
        ((50 / 3 : ℝ) * (N : ℝ) ^ 2 + (20 / 3 : ℝ) * (N : ℝ)) ≤
        (2 + 12 / Real.sqrt 13) * (N : ℝ) ^ 2 - 28 * (N : ℝ) := by
      have hexp : (twoArcLacunaryConstant - ε) *
          ((50 / 3 : ℝ) * (N : ℝ) ^ 2 + (20 / 3 : ℝ) * (N : ℝ)) =
          (twoArcLacunaryConstant * (50 / 3 : ℝ)) * (N : ℝ) ^ 2 +
            twoArcLacunaryConstant * (20 / 3 : ℝ) * (N : ℝ) -
            (50 / 3 : ℝ) * (ε * (N : ℝ)) * (N : ℝ) -
            (20 / 3 : ℝ) * ε * (N : ℝ) := by ring
      rw [hexp, hc_50_3]
      have h1 : twoArcLacunaryConstant * (20 / 3 : ℝ) * (N : ℝ) ≤ (20 / 3 : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hNR_pos)
      have h2 : 50 * (N : ℝ) ≤ (50 / 3 : ℝ) * (ε * (N : ℝ)) * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_right (le_of_lt hεN) (le_of_lt hNR_pos)
        linarith
      have h3 : 0 ≤ (20 / 3 : ℝ) * ε * (N : ℝ) := by positivity
      linarith
    linarith

end TruthMines.NavierStokesLeiLinRadius
