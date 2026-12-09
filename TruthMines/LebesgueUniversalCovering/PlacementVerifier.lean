import TruthMines.LebesgueUniversalCovering.PlanarPolygonArea
import TruthMines.LebesgueUniversalCovering.TreeVerifier

/-!
# Witnessed Fixed-Orientation and Rotation-Bracket Placement Verifier

This module formalizes the leaf placement verifier (`PlacementCert`) for `CertNode PlacementCert`:
1. Exact decomposition of the 12 hexagonal dihedral modes `(j, flipNeg)` composed with rational
   half-angle rotations `τ = tick / 32768` and centering translations.
2. Soundness of fixed-orientation leaves (`tick = 0`) and continuous rotation-bracket leaves
   `[a, b]` via the Intermediate Value Theorem and the algebraic quadratic chord-interpolation
   bound from `RotationPlacement.lean`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open Set
open scoped RealInnerProductSpace

/-! ## Dihedral Hexagon Modes Composed with Half-Angle Rotations -/

/-- The 12 hexagonal symmetry modes `(j, flipNeg)` matching Python's `MODES` ordering. -/
def modeSpec (mode : Fin 12) : Fin 6 × Bool :=
  match mode.val with
  | 0  => (1, false)
  | 1  => (3, true)
  | 2  => (0, true)
  | 3  => (3, false)
  | 4  => (1, true)
  | 5  => (4, false)
  | 6  => (4, true)
  | 7  => (2, false)
  | 8  => (2, true)
  | 9  => (0, false)
  | 10 => (5, false)
  | _  => (5, true)

/-- Dihedral action `(j, flipNeg)` on a query normal `n` at `τ = 0`. -/
noncomputable def baseModeDir (j : Fin 6) (flipNeg : Bool) (n : Plane) : Plane :=
  let sgn : ℝ := if flipNeg then -1 else 1
  adjointDir (cos60 j) (-sin60 j * sgn) flipNeg n

lemma cos60_sq_add_neg_sin60_sgn_sq (j : Fin 6) (flipNeg : Bool) :
    let sgn : ℝ := if flipNeg then -1 else 1
    cos60 j ^ 2 + (-sin60 j * sgn) ^ 2 = 1 := by
  intro sgn
  have hsgn : sgn ^ 2 = 1 := by dsimp [sgn]; cases flipNeg <;> norm_num
  calc cos60 j ^ 2 + (-sin60 j * sgn) ^ 2
    _ = cos60 j ^ 2 + sin60 j ^ 2 * sgn ^ 2 := by ring
    _ = cos60 j ^ 2 + sin60 j ^ 2 := by rw [hsgn, mul_one]
    _ = 1 := cos60_sq_add_sin60_sq j

lemma norm_baseModeDir (j : Fin 6) (flipNeg : Bool) (n : Plane) :
    ‖baseModeDir j flipNeg n‖ = ‖n‖ :=
  norm_adjointDir _ _ (cos60_sq_add_neg_sin60_sgn_sq j flipNeg) flipNeg n

lemma baseModeDir_hexNorm (j m : Fin 6) (flipNeg : Bool) :
    baseModeDir j flipNeg (hexNorm m) =
      hexNorm (if flipNeg then j - m else j + m) := by
  fin_cases j <;> fin_cases m <;> cases flipNeg <;>
  · apply mkPt_ext <;> dsimp [baseModeDir, adjointDir, cos60, sin60, hexNorm] <;>
    (ring_nf; try rw [sq_sqrt_three]; ring)

/-- Rigid motion combining rational half-angle rotation `τ`, dihedral mode `(j, flipNeg)`,
and translation `t`. -/
noncomputable def placementMotion (τ : ℝ) (j : Fin 6) (flipNeg : Bool) (t : Plane) :
    Plane ≃ᵢ Plane :=
  let C := turnCos τ * cos60 j - turnSin τ * sin60 j
  let S := turnSin τ * cos60 j + turnCos τ * sin60 j
  let sgn : ℝ := if flipNeg then -1 else 1
  have hCS : C ^ 2 + (-S * sgn) ^ 2 = 1 := by
    have hsgn : sgn ^ 2 = 1 := by dsimp [sgn]; cases flipNeg <;> norm_num
    calc C ^ 2 + (-S * sgn) ^ 2
      _ = C ^ 2 + S ^ 2 * sgn ^ 2 := by ring
      _ = C ^ 2 + S ^ 2 := by rw [hsgn, mul_one]
      _ = (turnCos τ ^ 2 + turnSin τ ^ 2) * (cos60 j ^ 2 + sin60 j ^ 2) * 1 := by
        dsimp [C, S]; ring
      _ = 1 := by rw [turnCos_sq_add_turnSin_sq τ, cos60_sq_add_sin60_sq j]; ring
  planarRigidMotion C (-S * sgn) hCS flipNeg t

lemma supportFun_image_placementMotion {K : Set Plane} (hne : K.Nonempty) (hcomp : IsCompact K)
    (τ : ℝ) (j : Fin 6) (flipNeg : Bool) (t n : Plane) :
    supportFun (placementMotion τ j flipNeg t '' K) n =
      supportFun K (rotTurnDir (-τ) (baseModeDir j flipNeg n)) + ⟪t, n⟫ := by
  unfold placementMotion
  dsimp only
  rw [supportFun_image_planarRigidMotion hne hcomp]
  congr 2
  have htc : turnCos (-τ) = turnCos τ := by unfold turnCos; ring
  have hts : turnSin (-τ) = -turnSin τ := by unfold turnSin; ring
  apply mkPt_ext <;>
  · dsimp [rotTurnDir, baseModeDir, adjointDir]
    rw [htc, hts]
    cases flipNeg <;> simp <;> ring

/-! ## Hexagon Support Offsets, Mismatch, and Centering Translation -/

/-- Support offset `supportFun K (rotTurnDir (-τ) (hexNorm m)) - 1 / 2`. -/
noncomputable def fHex (K : Set Plane) (τ : ℝ) (m : Fin 6) : ℝ :=
  supportFun K (rotTurnDir (-τ) (hexNorm m)) - 1 / 2

/-- Sum of `120°`-spaced support offsets at rotation parameter `τ`. -/
noncomputable def mismatchReal (K : Set Plane) (τ : ℝ) : ℝ :=
  fHex K τ 0 + fHex K τ 2 + fHex K τ 4

lemma fHex_add_three {K : Set Plane} (hK : IsConstantWidthOne K) (τ : ℝ) (m : Fin 6) :
    fHex K τ (m + 3) = -fHex K τ m := by
  have hopp : hexNorm (m + 3) = -hexNorm m := by
    rcases hexNorm_opposite with ⟨h30, h41, h52, h03, h14, h25⟩
    fin_cases m
    · exact h30
    · exact h41
    · exact h52
    · exact h03
    · exact h14
    · exact h25
  have hrot_neg : rotTurnDir (-τ) (hexNorm (m + 3)) = -rotTurnDir (-τ) (hexNorm m) := by
    rw [hopp]
    apply mkPt_ext <;> dsimp [rotTurnDir, adjointDir] <;> simp <;> ring
  have hnorm : ‖rotTurnDir (-τ) (hexNorm m)‖ = 1 := by
    dsimp [rotTurnDir]
    rw [norm_adjointDir _ _ (turnCos_sq_add_turnSin_sq (-τ)) false, norm_hexNorm]
  unfold fHex
  rw [hrot_neg]
  linarith [hK.width_one (rotTurnDir (-τ) (hexNorm m)) hnorm]

lemma continuous_mismatchReal {K : Set Plane} (hK : IsConstantWidthOne K) :
    Continuous (mismatchReal K) := by
  have hcont_rot : ∀ m : Fin 6, Continuous (fun τ : ℝ => rotTurnDir (-τ) (hexNorm m)) := by
    intro m
    have hc : Continuous (fun τ : ℝ => turnCos (-τ)) := by
      unfold turnCos
      exact (continuous_const.sub (continuous_neg.pow 2)).div
        (continuous_const.add (continuous_neg.pow 2)) (fun x => ne_of_gt (by positivity))
    have hs : Continuous (fun τ : ℝ => turnSin (-τ)) := by
      unfold turnSin
      exact (continuous_const.mul continuous_neg).div
        (continuous_const.add (continuous_neg.pow 2)) (fun x => ne_of_gt (by positivity))
    have h0 : Continuous (fun τ : ℝ => turnCos (-τ) * (hexNorm m) 0 + turnSin (-τ) * (hexNorm m) 1) :=
      (hc.mul continuous_const).add (hs.mul continuous_const)
    have h1 : Continuous (fun τ : ℝ => 1 * (-turnSin (-τ) * (hexNorm m) 0 + turnCos (-τ) * (hexNorm m) 1)) :=
      continuous_const.mul (((hs.neg).mul continuous_const).add (hc.mul continuous_const))
    have hEq : (fun τ : ℝ => rotTurnDir (-τ) (hexNorm m)) = fun τ =>
        euc2EquivProd.symm (turnCos (-τ) * (hexNorm m) 0 + turnSin (-τ) * (hexNorm m) 1,
          1 * (-turnSin (-τ) * (hexNorm m) 0 + turnCos (-τ) * (hexNorm m) 1)) := by
      ext τ i; fin_cases i <;> simp [rotTurnDir, adjointDir]
    rw [hEq]
    exact euc2EquivProd.symm.continuous.comp (h0.prodMk h1)
  have hcs := continuous_supportFun hK.nonempty hK.isCompact
  unfold mismatchReal fHex
  exact (((hcs.comp (hcont_rot 0)).sub continuous_const).add
    ((hcs.comp (hcont_rot 2)).sub continuous_const)).add
    ((hcs.comp (hcont_rot 4)).sub continuous_const)

lemma mode_fHex_sum_eq_zero {K : Set Plane} (hK : IsConstantWidthOne K)
    {τ : ℝ} (hmis : mismatchReal K τ = 0) (j : Fin 6) (flipNeg : Bool) :
    let f0 := fHex K τ j
    let f1 := fHex K τ (if flipNeg then j - 2 else j + 2)
    let f2 := fHex K τ (if flipNeg then j - 4 else j + 4)
    f0 + f1 + f2 = 0 := by
  intro f0 f1 f2
  have h30 := fHex_add_three hK τ 0
  have h41 := fHex_add_three hK τ 1
  have h52 := fHex_add_three hK τ 2
  change fHex K τ 3 = -fHex K τ 0 at h30
  change fHex K τ 4 = -fHex K τ 1 at h41
  change fHex K τ 5 = -fHex K τ 2 at h52
  unfold mismatchReal at hmis
  dsimp [f0, f1, f2]
  have e02 : (0 : Fin 6) + 2 = 2 := rfl; have e04 : (0 : Fin 6) + 4 = 4 := rfl
  have s02 : (0 : Fin 6) - 2 = 4 := rfl; have s04 : (0 : Fin 6) - 4 = 2 := rfl
  have e12 : (1 : Fin 6) + 2 = 3 := rfl; have e14 : (1 : Fin 6) + 4 = 5 := rfl
  have s12 : (1 : Fin 6) - 2 = 5 := rfl; have s14 : (1 : Fin 6) - 4 = 3 := rfl
  have e22 : (2 : Fin 6) + 2 = 4 := rfl; have e24 : (2 : Fin 6) + 4 = 0 := rfl
  have s22 : (2 : Fin 6) - 2 = 0 := rfl; have s24 : (2 : Fin 6) - 4 = 4 := rfl
  have e32 : (3 : Fin 6) + 2 = 5 := rfl; have e34 : (3 : Fin 6) + 4 = 1 := rfl
  have s32 : (3 : Fin 6) - 2 = 1 := rfl; have s34 : (3 : Fin 6) - 4 = 5 := rfl
  have e42 : (4 : Fin 6) + 2 = 0 := rfl; have e44 : (4 : Fin 6) + 4 = 2 := rfl
  have s42 : (4 : Fin 6) - 2 = 2 := rfl; have s44 : (4 : Fin 6) - 4 = 0 := rfl
  have e52 : (5 : Fin 6) + 2 = 1 := rfl; have e54 : (5 : Fin 6) + 4 = 3 := rfl
  have s52 : (5 : Fin 6) - 2 = 3 := rfl; have s54 : (5 : Fin 6) - 4 = 1 := rfl
  fin_cases j <;> cases flipNeg
  · change fHex K τ 0 + fHex K τ (0 + 2) + fHex K τ (0 + 4) = 0; rw [e02, e04]; linarith
  · change fHex K τ 0 + fHex K τ (0 - 2) + fHex K τ (0 - 4) = 0; rw [s02, s04]; linarith
  · change fHex K τ 1 + fHex K τ (1 + 2) + fHex K τ (1 + 4) = 0; rw [e12, e14]; linarith
  · change fHex K τ 1 + fHex K τ (1 - 2) + fHex K τ (1 - 4) = 0; rw [s12, s14]; linarith
  · change fHex K τ 2 + fHex K τ (2 + 2) + fHex K τ (2 + 4) = 0; rw [e22, e24]; linarith
  · change fHex K τ 2 + fHex K τ (2 - 2) + fHex K τ (2 - 4) = 0; rw [s22, s24]; linarith
  · change fHex K τ 3 + fHex K τ (3 + 2) + fHex K τ (3 + 4) = 0; rw [e32, e34]; linarith
  · change fHex K τ 3 + fHex K τ (3 - 2) + fHex K τ (3 - 4) = 0; rw [s32, s34]; linarith
  · change fHex K τ 4 + fHex K τ (4 + 2) + fHex K τ (4 + 4) = 0; rw [e42, e44]; linarith
  · change fHex K τ 4 + fHex K τ (4 - 2) + fHex K τ (4 - 4) = 0; rw [s42, s44]; linarith
  · change fHex K τ 5 + fHex K τ (5 + 2) + fHex K τ (5 + 4) = 0; rw [e52, e54]; linarith
  · change fHex K τ 5 + fHex K τ (5 - 2) + fHex K τ (5 - 4) = 0; rw [s52, s54]; linarith

/-- Centering translation `(-2/3) • (f0 • hexNorm 0 + f1 • hexNorm 2 + f2 • hexNorm 4)`. -/
noncomputable def centerTrans (f0 f1 f2 : ℝ) : Plane :=
  (-2 / 3 : ℝ) • (f0 • hexNorm 0 + f1 • hexNorm 2 + f2 • hexNorm 4)

lemma inner_centerTrans (f0 f1 f2 : ℝ) (n : Plane) :
    ⟪centerTrans f0 f1 f2, n⟫ =
      f0 * ((-2 / 3) * ⟪n, hexNorm 0⟫) +
      f1 * ((-2 / 3) * ⟪n, hexNorm 2⟫) +
      f2 * ((-2 / 3) * ⟪n, hexNorm 4⟫) := by
  unfold centerTrans
  rw [inner_smul_left, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left, inner_smul_left,
    real_inner_comm n (hexNorm 0), real_inner_comm n (hexNorm 2), real_inner_comm n (hexNorm 4)]
  simp; ring

lemma placementMotion_centered_hexNorm {K : Set Plane} (hK : IsConstantWidthOne K)
    {τ : ℝ} (hmis : mismatchReal K τ = 0) (j : Fin 6) (flipNeg : Bool) :
    let f0 := fHex K τ j
    let f1 := fHex K τ (if flipNeg then j - 2 else j + 2)
    let f2 := fHex K τ (if flipNeg then j - 4 else j + 4)
    let M := placementMotion τ j flipNeg (centerTrans f0 f1 f2)
    ∀ m : Fin 6, supportFun (M '' K) (hexNorm m) = 1 / 2 := by
  intro f0 f1 f2 M
  have hsum : f0 + f1 + f2 = 0 := mode_fHex_sum_eq_zero hK hmis j flipNeg
  have hCW' : IsConstantWidthOne (M '' K) := by
    unfold M placementMotion; dsimp only
    exact hK.image_planarRigidMotion _ _ _ _ _
  have h_inner024 :
      ⟪hexNorm 0, hexNorm 0⟫ = 1 ∧ ⟪hexNorm 0, hexNorm 2⟫ = -1 / 2 ∧ ⟪hexNorm 0, hexNorm 4⟫ = -1 / 2 ∧
      ⟪hexNorm 2, hexNorm 0⟫ = -1 / 2 ∧ ⟪hexNorm 2, hexNorm 2⟫ = 1 ∧ ⟪hexNorm 2, hexNorm 4⟫ = -1 / 2 ∧
      ⟪hexNorm 4, hexNorm 0⟫ = -1 / 2 ∧ ⟪hexNorm 4, hexNorm 2⟫ = -1 / 2 ∧ ⟪hexNorm 4, hexNorm 4⟫ = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [inner_eq_coords]; dsimp [hexNorm]; (ring_nf; try rw [sq_sqrt_three]; ring)
  rcases h_inner024 with ⟨i00, i02, i04, i20, i22, i24, i40, i42, i44⟩
  have hm0 : supportFun (M '' K) (hexNorm 0) = 1 / 2 := by
    dsimp [M]
    rw [supportFun_image_placementMotion hK.nonempty hK.isCompact, baseModeDir_hexNorm,
      inner_centerTrans, i00, i02, i04]
    have hb0 : (if flipNeg then j - 0 else j + 0) = j := by cases flipNeg <;> simp
    rw [hb0]
    have : supportFun K (rotTurnDir (-τ) (hexNorm j)) = f0 + 1 / 2 := by dsimp [f0, fHex]; ring
    rw [this]; linarith
  have hm2 : supportFun (M '' K) (hexNorm 2) = 1 / 2 := by
    dsimp [M]
    rw [supportFun_image_placementMotion hK.nonempty hK.isCompact, baseModeDir_hexNorm,
      inner_centerTrans, i20, i22, i24]
    have : supportFun K (rotTurnDir (-τ) (hexNorm (if flipNeg then j - 2 else j + 2))) = f1 + 1 / 2 := by
      dsimp [f1, fHex]; ring
    rw [this]; linarith
  have hm4 : supportFun (M '' K) (hexNorm 4) = 1 / 2 := by
    dsimp [M]
    rw [supportFun_image_placementMotion hK.nonempty hK.isCompact, baseModeDir_hexNorm,
      inner_centerTrans, i40, i42, i44]
    have : supportFun K (rotTurnDir (-τ) (hexNorm (if flipNeg then j - 4 else j + 4))) = f2 + 1 / 2 := by
      dsimp [f2, fHex]; ring
    rw [this]; linarith
  rcases hexNorm_opposite with ⟨h30, _, h52, _, h14, _⟩
  intro m; fin_cases m
  · exact hm0
  · change supportFun (M '' K) (hexNorm 1) = 1 / 2
    have hw := hCW'.width_one (hexNorm 4) (norm_hexNorm 4); rw [← h14] at hw; linarith
  · exact hm2
  · change supportFun (M '' K) (hexNorm 3) = 1 / 2
    have hw := hCW'.width_one (hexNorm 0) (norm_hexNorm 0); rw [← h30] at hw; linarith
  · exact hm4
  · change supportFun (M '' K) (hexNorm 5) = 1 / 2
    have hw := hCW'.width_one (hexNorm 2) (norm_hexNorm 2); rw [← h52] at hw; linarith


/-! ## Integer Approximation of Rotated Dihedral Query Directions -/

/-- Fine sub-grid factor `10^9` relating `gridS = 10^10` to `scale19 = 10^19`. -/
def subGrid : ℤ := 1000000000

/-- High-precision integer scale `10^19 = subGrid * gridS`. -/
def scale19 : ℤ := 10000000000000000000

/-- Certified lower integer bound on `10^19 * √3`. -/
def s3Lo19 : ℤ := 17320508075688772935

/-- Certified upper integer bound on `10^19 * √3`. -/
def s3Hi19 : ℤ := 17320508075688772936

lemma scale19_real_pos : (0 : ℝ) < (scale19 : ℝ) := by unfold scale19; norm_num
lemma scale19_ge_24 : (24 : ℝ) ≤ (scale19 : ℝ) := by unfold scale19; norm_num
lemma subGrid_ge_51 : (102 : ℝ) ≤ 2 * (subGrid : ℝ) := by unfold subGrid; norm_num

lemma denom_mul_gridS_eq (D : ℤ) :
    ((2 * subGrid * scale19 * D : ℤ) : ℝ) * (gridS : ℝ) = 2 * (scale19 : ℝ) ^ 2 * (D : ℝ) := by
  have hrel : (subGrid : ℝ) * (gridS : ℝ) = (scale19 : ℝ) := by
    unfold subGrid gridS scale19; norm_num
  push_cast
  linear_combination 2 * (scale19 : ℝ) * (D : ℝ) * hrel

lemma s3_bounds19 :
    (s3Lo19 : ℝ) ≤ (scale19 : ℝ) * Real.sqrt 3 ∧
    (scale19 : ℝ) * Real.sqrt 3 ≤ (s3Hi19 : ℝ) := by
  have hs3_nn : 0 ≤ (scale19 : ℝ) * Real.sqrt 3 :=
    mul_nonneg scale19_real_pos.le (Real.sqrt_nonneg 3)
  have hsq : ((scale19 : ℝ) * Real.sqrt 3) ^ 2 = 3 * (scale19 : ℝ) ^ 2 := by
    rw [mul_pow, sq_sqrt_three]; ring
  constructor
  · rw [← sq_le_sq₀ (by unfold s3Lo19; norm_num) hs3_nn, hsq]
    unfold s3Lo19 scale19; norm_num
  · rw [← sq_le_sq₀ hs3_nn (by unfold s3Hi19; norm_num), hsq]
    unfold s3Hi19 scale19; norm_num

/-- Integer approximation of `2 * 10^19 * cos(j * 60°)` within `± 1`. -/
def cos2_19 (j : Fin 6) : ℤ :=
  match j.val with
  | 0 => 2 * scale19
  | 1 => scale19
  | 2 => -scale19
  | 3 => -2 * scale19
  | 4 => -scale19
  | _ => scale19

/-- Integer approximation of `2 * 10^19 * sin(j * 60°)` within `± 1`. -/
def sin2_19 (j : Fin 6) : ℤ :=
  match j.val with
  | 0 => 0
  | 1 => s3Lo19
  | 2 => s3Lo19
  | 3 => 0
  | 4 => -s3Lo19
  | _ => -s3Lo19

lemma cos2_sin2_19_approx (j : Fin 6) :
    |2 * (scale19 : ℝ) * cos60 j - (cos2_19 j : ℝ)| ≤ 1 ∧
    |2 * (scale19 : ℝ) * sin60 j - (sin2_19 j : ℝ)| ≤ 1 ∧
    |2 * (scale19 : ℝ) * cos60 j| ≤ 2 * (scale19 : ℝ) ∧
    |2 * (scale19 : ℝ) * sin60 j| ≤ 2 * (scale19 : ℝ) := by
  rcases s3_bounds19 with ⟨hlo, hhi⟩
  have hgap : (s3Hi19 : ℝ) - (s3Lo19 : ℝ) = 1 := by unfold s3Hi19 s3Lo19; norm_num
  have hs19 : (0 : ℝ) < (scale19 : ℝ) := scale19_real_pos
  have hs3hi : (s3Hi19 : ℝ) ≤ 2 * (scale19 : ℝ) := by unfold s3Hi19 scale19; norm_num
  have hs3lo : (0 : ℝ) ≤ (s3Lo19 : ℝ) := by unfold s3Lo19; norm_num
  fin_cases j <;>
  · dsimp [cos60, sin60, cos2_19, sin2_19]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (push_cast; rw [abs_le]; constructor <;> linarith)

/-- Pure-integer `gridS`-scaled rounded vector approximating
`rotTurnDir (-(tick / 32768)) (baseModeDir j flipNeg q)` within `± 2`. -/
def rotBaseModeVec (qx19 qy19 : ℤ) (tick : ℤ) (j : Fin 6) (flipNeg : Bool) : ℤ × ℤ :=
  let qy' := if flipNeg then -qy19 else qy19
  let c2 := cos2_19 j
  let s2 := sin2_19 j
  let bx := c2 * qx19 - s2 * qy'
  let by_ := s2 * qx19 + c2 * qy'
  let T : ℤ := 32768
  let D : ℤ := T * T + tick * tick
  let Ct : ℤ := T * T - tick * tick
  let St : ℤ := 2 * T * tick
  let denom : ℤ := 2 * subGrid * scale19 * D
  (floorDiv (Ct * bx - St * by_) denom, floorDiv (St * bx + Ct * by_) denom)

lemma rotBaseModeVec_approx {q : Plane} (hq : ‖q‖ = 1) {qx19 qy19 : ℤ}
    (hqx : |(scale19 : ℝ) * q 0 - (qx19 : ℝ)| ≤ 12)
    (hqy : |(scale19 : ℝ) * q 1 - (qy19 : ℝ)| ≤ 12)
    (tick : ℤ) (j : Fin 6) (flipNeg : Bool) :
    let τ : ℝ := (tick : ℝ) / 32768
    let n : Plane := rotTurnDir (-τ) (baseModeDir j flipNeg q)
    let v := rotBaseModeVec qx19 qy19 tick j flipNeg
    ‖n‖ = 1 ∧
    |(gridS : ℝ) * n 0 - (v.1 : ℝ)| ≤ 2 ∧
    |(gridS : ℝ) * n 1 - (v.2 : ℝ)| ≤ 2 := by
  intro τ n v
  have hnorm_b : ‖baseModeDir j flipNeg q‖ = 1 := by rw [norm_baseModeDir, hq]
  have hnorm_n : ‖n‖ = 1 := by
    dsimp [n, rotTurnDir]
    rw [norm_adjointDir _ _ (turnCos_sq_add_turnSin_sq (-τ)) false, hnorm_b]
  have hq_coords : |q 0| ≤ 1 ∧ |q 1| ≤ 1 := by
    have hsq := norm_sq_eq_coords q
    rw [hq, one_pow] at hsq
    have h0 : |q 0| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (q 1)]
    have h1 : |q 1| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (q 0)]
    exact ⟨(sq_le_sq₀ (abs_nonneg _) zero_le_one).mp h0,
           (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp h1⟩
  rcases hq_coords with ⟨hq0_abs, hq1_abs⟩
  rcases cos2_sin2_19_approx j with ⟨hc_err, hs_err, hc_abs, hs_abs⟩
  set sgn : ℝ := if flipNeg then -1 else 1
  set qy' : ℤ := if flipNeg then -qy19 else qy19
  have hqy' : |(scale19 : ℝ) * (sgn * q 1) - (qy' : ℝ)| ≤ 12 := by
    dsimp [sgn, qy']
    cases flipNeg
    · simpa using hqy
    · simp only [↓reduceIte, Int.cast_neg]
      rw [show (scale19 : ℝ) * (-1 * q 1) - -(qy19 : ℝ) = -((scale19 : ℝ) * q 1 - (qy19 : ℝ)) by ring,
          abs_neg]
      exact hqy
  have hsgn_abs : |sgn * q 1| ≤ 1 := by
    rw [abs_mul]
    have : |sgn| = 1 := by dsimp [sgn]; cases flipNeg <;> norm_num
    rw [this, one_mul]; exact hq1_abs
  have hs19_pos : (0 : ℝ) < (scale19 : ℝ) := scale19_real_pos
  have hqx_abs : |(qx19 : ℝ)| ≤ (scale19 : ℝ) + 12 := by
    have h1 : |(scale19 : ℝ) * q 0| ≤ (scale19 : ℝ) := by
      rw [abs_mul, abs_of_pos hs19_pos]; exact mul_le_of_le_one_right hs19_pos.le hq0_abs
    have htri := abs_sub_abs_le_abs_sub ((qx19 : ℝ)) ((scale19 : ℝ) * q 0)
    rw [abs_sub_comm] at htri; linarith
  have hqy'_abs : |(qy' : ℝ)| ≤ (scale19 : ℝ) + 12 := by
    have h1 : |(scale19 : ℝ) * (sgn * q 1)| ≤ (scale19 : ℝ) := by
      rw [abs_mul, abs_of_pos hs19_pos]; exact mul_le_of_le_one_right hs19_pos.le hsgn_abs
    have htri := abs_sub_abs_le_abs_sub ((qy' : ℝ)) ((scale19 : ℝ) * (sgn * q 1))
    rw [abs_sub_comm] at htri; linarith
  set b := baseModeDir j flipNeg q
  have hb0_eq : b 0 = cos60 j * q 0 - sin60 j * (sgn * q 1) := by
    dsimp [b, baseModeDir, adjointDir, sgn]; ring
  have hb1_eq : b 1 = sin60 j * q 0 + cos60 j * (sgn * q 1) := by
    dsimp [b, baseModeDir, adjointDir, sgn]; cases flipNeg
    · simp
    · simp; ring
  set bx : ℤ := cos2_19 j * qx19 - sin2_19 j * qy'
  set by_ : ℤ := sin2_19 j * qx19 + cos2_19 j * qy'
  have hprod_err : ∀ (A a B bR : ℝ),
      |A| ≤ 2 * (scale19 : ℝ) → |A - a| ≤ 1 → |B - bR| ≤ 12 → |bR| ≤ (scale19 : ℝ) + 12 →
      |A * B - a * bR| ≤ 25 * (scale19 : ℝ) + 12 := by
    intro A a B bR hA hAa hBb hbR
    have hid : A * B - a * bR = A * (B - bR) + (A - a) * bR := by ring
    rw [hid]
    calc |A * (B - bR) + (A - a) * bR|
      _ ≤ |A * (B - bR)| + |(A - a) * bR| := abs_add_le _ _
      _ = |A| * |B - bR| + |A - a| * |bR| := by rw [abs_mul, abs_mul]
      _ ≤ (2 * (scale19 : ℝ)) * 12 + 1 * ((scale19 : ℝ) + 12) :=
        add_le_add (mul_le_mul hA hBb (abs_nonneg _) (mul_nonneg (by norm_num) hs19_pos.le))
          (mul_le_mul hAa hbR (abs_nonneg _) zero_le_one)
      _ = 25 * (scale19 : ℝ) + 12 := by ring
  have h24 : (24 : ℝ) ≤ (scale19 : ℝ) := scale19_ge_24
  have hbx_err : |2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ)| ≤ 51 * (scale19 : ℝ) := by
    rw [hb0_eq]
    have hid : 2 * (scale19 : ℝ) ^ 2 * (cos60 j * q 0 - sin60 j * (sgn * q 1)) - (bx : ℝ) =
        ((2 * (scale19 : ℝ) * cos60 j) * ((scale19 : ℝ) * q 0) - (cos2_19 j : ℝ) * (qx19 : ℝ)) -
        ((2 * (scale19 : ℝ) * sin60 j) * ((scale19 : ℝ) * (sgn * q 1)) - (sin2_19 j : ℝ) * (qy' : ℝ)) := by
      dsimp [bx]; push_cast; ring
    rw [hid]
    have e1 := hprod_err _ _ _ _ hc_abs hc_err hqx hqx_abs
    have e2 := hprod_err _ _ _ _ hs_abs hs_err hqy' hqy'_abs
    have htri := abs_sub ((2 * (scale19 : ℝ) * cos60 j) * ((scale19 : ℝ) * q 0) - (cos2_19 j : ℝ) * (qx19 : ℝ))
      ((2 * (scale19 : ℝ) * sin60 j) * ((scale19 : ℝ) * (sgn * q 1)) - (sin2_19 j : ℝ) * (qy' : ℝ))
    linarith
  have hby_err : |2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ)| ≤ 51 * (scale19 : ℝ) := by
    rw [hb1_eq]
    have hid : 2 * (scale19 : ℝ) ^ 2 * (sin60 j * q 0 + cos60 j * (sgn * q 1)) - (by_ : ℝ) =
        ((2 * (scale19 : ℝ) * sin60 j) * ((scale19 : ℝ) * q 0) - (sin2_19 j : ℝ) * (qx19 : ℝ)) +
        ((2 * (scale19 : ℝ) * cos60 j) * ((scale19 : ℝ) * (sgn * q 1)) - (cos2_19 j : ℝ) * (qy' : ℝ)) := by
      dsimp [by_]; push_cast; ring
    rw [hid]
    have e1 := hprod_err _ _ _ _ hs_abs hs_err hqx hqx_abs
    have e2 := hprod_err _ _ _ _ hc_abs hc_err hqy' hqy'_abs
    have htri := abs_add_le ((2 * (scale19 : ℝ) * sin60 j) * ((scale19 : ℝ) * q 0) - (sin2_19 j : ℝ) * (qx19 : ℝ))
      ((2 * (scale19 : ℝ) * cos60 j) * ((scale19 : ℝ) * (sgn * q 1)) - (cos2_19 j : ℝ) * (qy' : ℝ))
    linarith
  set T : ℤ := 32768
  set D : ℤ := T * T + tick * tick
  set Ct : ℤ := T * T - tick * tick
  set St : ℤ := 2 * T * tick
  set denom : ℤ := 2 * subGrid * scale19 * D
  have hD_pos : 0 < D := by
    have ht0 : 0 ≤ tick * tick := mul_self_nonneg tick
    have hTpos : (0 : ℤ) < T * T := by dsimp [T]; norm_num
    dsimp [D]; linarith
  have hdenom_pos : 0 < denom := by
    have : (0 : ℤ) < 2 * subGrid * scale19 := by unfold subGrid scale19; norm_num
    exact mul_pos this hD_pos
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hdenomR : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast hdenom_pos
  have hCt_abs : |(Ct : ℝ)| ≤ (D : ℝ) := by
    rw [abs_le]; dsimp [Ct, D]; push_cast
    have h1 : 0 ≤ (T : ℝ) * (T : ℝ) := mul_self_nonneg _
    have h2 : 0 ≤ (tick : ℝ) * (tick : ℝ) := mul_self_nonneg _
    constructor <;> linarith
  have hSt_abs : |(St : ℝ)| ≤ (D : ℝ) := by
    rw [abs_le]; dsimp [St, D]; push_cast
    have h1 : 0 ≤ ((T : ℝ) - (tick : ℝ)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ((T : ℝ) + (tick : ℝ)) ^ 2 := sq_nonneg _
    constructor <;> linarith
  have h32768 : ((T : ℤ) : ℝ) = 32768 := by dsimp [T]; norm_num
  have htc : turnCos (-τ) = (Ct : ℝ) / (D : ℝ) := by
    unfold turnCos; dsimp [τ, Ct, D]; push_cast; rw [h32768]
    field_simp [ne_of_gt hDR]
  have hts : turnSin (-τ) = -(St : ℝ) / (D : ℝ) := by
    unfold turnSin; dsimp [τ, St, D]; push_cast; rw [h32768]
    field_simp [ne_of_gt hDR]
  have hscale_rel : (denom : ℝ) * (gridS : ℝ) = 2 * (scale19 : ℝ) ^ 2 * (D : ℝ) :=
    denom_mul_gridS_eq D
  have hn0 : (denom : ℝ) * ((gridS : ℝ) * n 0) =
      (Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0) - (St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1) := by
    have h0 : n 0 = turnCos (-τ) * b 0 + turnSin (-τ) * b 1 := by dsimp [n, rotTurnDir, adjointDir]
    rw [h0, htc, hts, ← mul_assoc, hscale_rel]
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDR
    field_simp [hDne]; ring
  have hn1 : (denom : ℝ) * ((gridS : ℝ) * n 1) =
      (St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0) + (Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1) := by
    have h1 : n 1 = 1 * (-turnSin (-τ) * b 0 + turnCos (-τ) * b 1) := by dsimp [n, rotTurnDir, adjointDir]
    rw [h1, htc, hts, ← mul_assoc, hscale_rel]
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDR
    field_simp [hDne]
  have h_round : ∀ (num : ℤ) (val : ℝ),
      |(denom : ℝ) * val - (num : ℝ)| ≤ (denom : ℝ) →
      |val - (floorDiv num denom : ℝ)| ≤ 2 := by
    intro num val hnum
    have h1 : denom * floorDiv num denom ≤ num := mul_floorDiv_le hdenom_pos
    have h2 : num - denom ≤ denom * floorDiv num denom := le_mul_floorDiv_add hdenom_pos
    have h1R : (denom : ℝ) * (floorDiv num denom : ℝ) ≤ (num : ℝ) := by exact_mod_cast h1
    have h2R : (num : ℝ) - (denom : ℝ) ≤ (denom : ℝ) * (floorDiv num denom : ℝ) := by exact_mod_cast h2
    rw [abs_le] at hnum ⊢
    constructor
    · have : (denom : ℝ) * (-2) ≤ (denom : ℝ) * (val - (floorDiv num denom : ℝ)) := by linarith
      exact le_of_mul_le_mul_left this hdenomR
    · have : (denom : ℝ) * (val - (floorDiv num denom : ℝ)) ≤ (denom : ℝ) * 2 := by linarith
      exact le_of_mul_le_mul_left this hdenomR
  have h102 : 102 * (scale19 : ℝ) * (D : ℝ) ≤ (denom : ℝ) := by
    have hd_cast : (denom : ℝ) = (2 * (subGrid : ℝ)) * ((scale19 : ℝ) * (D : ℝ)) := by
      dsimp [denom]; push_cast; ring
    rw [hd_cast, show 102 * (scale19 : ℝ) * (D : ℝ) = 102 * ((scale19 : ℝ) * (D : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right subGrid_ge_51 (mul_pos hs19_pos hDR).le
  refine ⟨hnorm_n, ?_, ?_⟩
  · apply h_round (Ct * bx - St * by_)
    rw [hn0]
    have hid : (Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0) - (St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1) -
        ((Ct * bx - St * by_ : ℤ) : ℝ) =
        (Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ)) -
        (St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ)) := by push_cast; ring
    rw [hid]
    calc |(Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ)) -
          (St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ))|
      _ ≤ |(Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ))| +
          |(St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ))| := abs_sub _ _
      _ = |(Ct : ℝ)| * |2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ)| +
          |(St : ℝ)| * |2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ (D : ℝ) * (51 * (scale19 : ℝ)) + (D : ℝ) * (51 * (scale19 : ℝ)) :=
        add_le_add (mul_le_mul hCt_abs hbx_err (abs_nonneg _) hDR.le)
          (mul_le_mul hSt_abs hby_err (abs_nonneg _) hDR.le)
      _ = 102 * (scale19 : ℝ) * (D : ℝ) := by ring
      _ ≤ (denom : ℝ) := h102
  · apply h_round (St * bx + Ct * by_)
    rw [hn1]
    have hid : (St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0) + (Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1) -
        ((St * bx + Ct * by_ : ℤ) : ℝ) =
        (St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ)) +
        (Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ)) := by push_cast; ring
    rw [hid]
    calc |(St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ)) +
          (Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ))|
      _ ≤ |(St : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ))| +
          |(Ct : ℝ) * (2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ))| := abs_add_le _ _
      _ = |(St : ℝ)| * |2 * (scale19 : ℝ) ^ 2 * b 0 - (bx : ℝ)| +
          |(Ct : ℝ)| * |2 * (scale19 : ℝ) ^ 2 * b 1 - (by_ : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ (D : ℝ) * (51 * (scale19 : ℝ)) + (D : ℝ) * (51 * (scale19 : ℝ)) :=
        add_le_add (mul_le_mul hSt_abs hbx_err (abs_nonneg _) hDR.le)
          (mul_le_mul hCt_abs hby_err (abs_nonneg _) hDR.le)
      _ = 102 * (scale19 : ℝ) * (D : ℝ) := by ring
      _ ≤ (denom : ℝ) := h102

/-! ## Hexagon Support-Offset Rows and Mismatch Bounds -/

/-- Six support-function witnesses at `rotTurnDir (-τ) (hexNorm m)` for `m = 0..5`. -/
structure HexWits where
  w0 : SupportWitness
  w1 : SupportWitness
  w2 : SupportWitness
  w3 : SupportWitness
  w4 : SupportWitness
  w5 : SupportWitness
  deriving DecidableEq, Repr

/-- Six `(lo, hi)` integer interval enclosures of `gridS * fHex K τ m` for `m = 0..5`. -/
structure HexRow where
  r0 : ℤ × ℤ
  r1 : ℤ × ℤ
  r2 : ℤ × ℤ
  r3 : ℤ × ℤ
  r4 : ℤ × ℤ
  r5 : ℤ × ℤ
  deriving DecidableEq, Repr

def HexWits.get (hw : HexWits) (m : Fin 6) : SupportWitness :=
  match m.val with
  | 0 => hw.w0
  | 1 => hw.w1
  | 2 => hw.w2
  | 3 => hw.w3
  | 4 => hw.w4
  | _ => hw.w5

def HexRow.get (hr : HexRow) (m : Fin 6) : ℤ × ℤ :=
  match m.val with
  | 0 => hr.r0
  | 1 => hr.r1
  | 2 => hr.r2
  | 3 => hr.r3
  | 4 => hr.r4
  | _ => hr.r5

/-- Half of `gridS = 10^10`, i.e., `gridS * (1 / 2) = 5 * 10^9`. -/
def halfGridS : ℤ := 5000000000

/-- Evaluate all six hexagon support-offset intervals at rotation `tick`. -/
def evalHexRow (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (tick : ℤ) (hw : HexWits) : Option HexRow :=
  let v0 := rotBaseModeVec scale19 0 tick 0 false
  let v1 := rotBaseModeVec scale19 0 tick 1 false
  let v2 := rotBaseModeVec scale19 0 tick 2 false
  let v3 := rotBaseModeVec scale19 0 tick 3 false
  let v4 := rotBaseModeVec scale19 0 tick 4 false
  let v5 := rotBaseModeVec scale19 0 tick 5 false
  match evalSupportUpper segs b basePlanes activePlanes v0.1 v0.2 hw.w0,
        evalSupportUpper segs b basePlanes activePlanes v1.1 v1.2 hw.w1,
        evalSupportUpper segs b basePlanes activePlanes v2.1 v2.2 hw.w2,
        evalSupportUpper segs b basePlanes activePlanes v3.1 v3.2 hw.w3,
        evalSupportUpper segs b basePlanes activePlanes v4.1 v4.2 hw.w4,
        evalSupportUpper segs b basePlanes activePlanes v5.1 v5.2 hw.w5 with
  | some u0, some u1, some u2, some u3, some u4, some u5 =>
    some {
      r0 := (halfGridS - u3, u0 - halfGridS)
      r1 := (halfGridS - u4, u1 - halfGridS)
      r2 := (halfGridS - u5, u2 - halfGridS)
      r3 := (halfGridS - u0, u3 - halfGridS)
      r4 := (halfGridS - u1, u4 - halfGridS)
      r5 := (halfGridS - u2, u5 - halfGridS)
    }
  | _, _, _, _, _, _ => none

def mismLo (hr : HexRow) : ℤ := hr.r0.1 + hr.r2.1 + hr.r4.1
def mismHi (hr : HexRow) : ℤ := hr.r0.2 + hr.r2.2 + hr.r4.2

lemma evalHexRow_sound
    {segs : Fin 8 → SegSpec} {K : Set Plane} (hK : IsConstantWidthOne K)
    (hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {b : Box5} (hb : InBox5 σ b)
    {basePlanes activePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (tick : ℤ) (hw : HexWits) {hr : HexRow}
    (hev : evalHexRow segs b basePlanes activePlanes tick hw = some hr) :
    let τ : ℝ := (tick : ℝ) / 32768
    (∀ m : Fin 6,
      ((hr.get m).1 : ℝ) ≤ (gridS : ℝ) * fHex K τ m ∧
      (gridS : ℝ) * fHex K τ m ≤ ((hr.get m).2 : ℝ)) ∧
    (mismLo hr : ℝ) ≤ (gridS : ℝ) * mismatchReal K τ ∧
    (gridS : ℝ) * mismatchReal K τ ≤ (mismHi hr : ℝ) := by
  intro τ
  have h0_approx : ∀ m : Fin 6,
      let v := rotBaseModeVec scale19 0 tick m false
      let n := rotTurnDir (-τ) (hexNorm m)
      ‖n‖ = 1 ∧ |(gridS : ℝ) * n 0 - (v.1 : ℝ)| ≤ 2 ∧ |(gridS : ℝ) * n 1 - (v.2 : ℝ)| ≤ 2 := by
    intro m
    have hbm : baseModeDir m false (hexNorm 0) = hexNorm m := by
      rw [baseModeDir_hexNorm]; simp
    have h00 : (hexNorm 0) 0 = 1 := by simp [hexNorm, mkPt]
    have h01 : (hexNorm 0) 1 = 0 := by simp [hexNorm, mkPt]
    have hqx : |(scale19 : ℝ) * (hexNorm 0) 0 - (scale19 : ℝ)| ≤ 12 := by rw [h00]; norm_num
    have hqy : |(scale19 : ℝ) * (hexNorm 0) 1 - ((0 : ℤ) : ℝ)| ≤ 12 := by rw [h01]; norm_num
    have hap := rotBaseModeVec_approx (norm_hexNorm 0) hqx hqy tick m false
    simpa [hbm, τ] using hap
  unfold evalHexRow at hev
  dsimp only at hev
  cases hu0 : evalSupportUpper segs b basePlanes activePlanes (rotBaseModeVec scale19 0 tick 0 false).1 (rotBaseModeVec scale19 0 tick 0 false).2 hw.w0 with
  | none => simp [hu0] at hev
  | some u0 =>
    cases hu1 : evalSupportUpper segs b basePlanes activePlanes (rotBaseModeVec scale19 0 tick 1 false).1 (rotBaseModeVec scale19 0 tick 1 false).2 hw.w1 with
    | none => simp [hu0, hu1] at hev
    | some u1 =>
      cases hu2 : evalSupportUpper segs b basePlanes activePlanes (rotBaseModeVec scale19 0 tick 2 false).1 (rotBaseModeVec scale19 0 tick 2 false).2 hw.w2 with
      | none => simp [hu0, hu1, hu2] at hev
      | some u2 =>
        cases hu3 : evalSupportUpper segs b basePlanes activePlanes (rotBaseModeVec scale19 0 tick 3 false).1 (rotBaseModeVec scale19 0 tick 3 false).2 hw.w3 with
        | none => simp [hu0, hu1, hu2, hu3] at hev
        | some u3 =>
          cases hu4 : evalSupportUpper segs b basePlanes activePlanes (rotBaseModeVec scale19 0 tick 4 false).1 (rotBaseModeVec scale19 0 tick 4 false).2 hw.w4 with
          | none => simp [hu0, hu1, hu2, hu3, hu4] at hev
          | some u4 =>
            cases hu5 : evalSupportUpper segs b basePlanes activePlanes (rotBaseModeVec scale19 0 tick 5 false).1 (rotBaseModeVec scale19 0 tick 5 false).2 hw.w5 with
            | none => simp [hu0, hu1, hu2, hu3, hu4, hu5] at hev
            | some u5 =>
              simp only [hu0, hu1, hu2, hu3, hu4, hu5, Option.some.injEq] at hev
              subst hev
              have hb_m : ∀ (m : Fin 6) (wit : SupportWitness) (u : ℤ),
                  evalSupportUpper segs b basePlanes activePlanes
                    (rotBaseModeVec scale19 0 tick m false).1
                    (rotBaseModeVec scale19 0 tick m false).2 wit = some u →
                  (gridS : ℝ) * fHex K τ m ≤ ((u - halfGridS : ℤ) : ℝ) := by
                intro m wit u hu
                rcases h0_approx m with ⟨hn, hvx, hvy⟩
                have hsup := evalSupportUpper_sound hK.nonempty hK.isCompact hK.diam_le_one hK_box
                  hsys hb hbase hact hn hvx hvy wit hu
                unfold fHex
                have hhalf : (gridS : ℝ) * (1 / 2 : ℝ) = (halfGridS : ℝ) := by
                  unfold gridS halfGridS; norm_num
                push_cast; linarith
              have hs0 := hb_m 0 hw.w0 u0 hu0
              have hs1 := hb_m 1 hw.w1 u1 hu1
              have hs2 := hb_m 2 hw.w2 u2 hu2
              have hs3 := hb_m 3 hw.w3 u3 hu3
              have hs4 := hb_m 4 hw.w4 u4 hu4
              have hs5 := hb_m 5 hw.w5 u5 hu5
              have o0 : (gridS : ℝ) * fHex K τ 3 = -(gridS : ℝ) * fHex K τ 0 := by
                have h := fHex_add_three hK τ 0; change fHex K τ 3 = -fHex K τ 0 at h; rw [h]; ring
              have o1 : (gridS : ℝ) * fHex K τ 4 = -(gridS : ℝ) * fHex K τ 1 := by
                have h := fHex_add_three hK τ 1; change fHex K τ 4 = -fHex K τ 1 at h; rw [h]; ring
              have o2 : (gridS : ℝ) * fHex K τ 5 = -(gridS : ℝ) * fHex K τ 2 := by
                have h := fHex_add_three hK τ 2; change fHex K τ 5 = -fHex K τ 2 at h; rw [h]; ring
              push_cast at hs0 hs1 hs2 hs3 hs4 hs5
              have hm_all : ∀ m : Fin 6,
                  ((HexRow.get {
                    r0 := (halfGridS - u3, u0 - halfGridS), r1 := (halfGridS - u4, u1 - halfGridS),
                    r2 := (halfGridS - u5, u2 - halfGridS), r3 := (halfGridS - u0, u3 - halfGridS),
                    r4 := (halfGridS - u1, u4 - halfGridS), r5 := (halfGridS - u2, u5 - halfGridS) } m).1 : ℝ) ≤
                    (gridS : ℝ) * fHex K τ m ∧
                  (gridS : ℝ) * fHex K τ m ≤
                    ((HexRow.get {
                      r0 := (halfGridS - u3, u0 - halfGridS), r1 := (halfGridS - u4, u1 - halfGridS),
                      r2 := (halfGridS - u5, u2 - halfGridS), r3 := (halfGridS - u0, u3 - halfGridS),
                      r4 := (halfGridS - u1, u4 - halfGridS), r5 := (halfGridS - u2, u5 - halfGridS) } m).2 : ℝ) := by
                intro m; fin_cases m
                · change ((halfGridS - u3 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u0 - halfGridS : ℤ) : ℝ); push_cast; constructor <;> linarith
                · change ((halfGridS - u4 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u1 - halfGridS : ℤ) : ℝ); push_cast; constructor <;> linarith
                · change ((halfGridS - u5 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u2 - halfGridS : ℤ) : ℝ); push_cast; constructor <;> linarith
                · change ((halfGridS - u0 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u3 - halfGridS : ℤ) : ℝ); push_cast; constructor <;> linarith
                · change ((halfGridS - u1 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u4 - halfGridS : ℤ) : ℝ); push_cast; constructor <;> linarith
                · change ((halfGridS - u2 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u5 - halfGridS : ℤ) : ℝ); push_cast; constructor <;> linarith
              refine ⟨hm_all, ?_, ?_⟩
              · dsimp [mismLo]; unfold mismatchReal; push_cast; linarith
              · dsimp [mismHi]; unfold mismatchReal; push_cast; linarith

/-! ## Pre-Certified Side Query Specifications and Leaf Placement Certificates -/

/-- Pre-certified integer query parameters for a single `(side, choice)` pair. -/
structure QuerySpec where
  qx19 : ℤ
  qy19 : ℤ
  c0Lo : ℤ
  c0Hi : ℤ
  c1Lo : ℤ
  c1Hi : ℤ
  c2Lo : ℤ
  c2Hi : ℤ
  offLo : ℤ
  deriving DecidableEq, Repr

/-- Semantic soundness of `qs : QuerySpec` with respect to a target rational half-plane `h`. -/
def ValidQuerySpec (h : RatHalfPlane) (qs : QuerySpec) : Prop :=
  ∃ (q : Plane) (β : ℝ),
    ‖q‖ = 1 ∧
    |(scale19 : ℝ) * q 0 - (qs.qx19 : ℝ)| ≤ 12 ∧
    |(scale19 : ℝ) * q 1 - (qs.qy19 : ℝ)| ≤ 12 ∧
    (qs.c0Lo : ℝ) ≤ (gridS : ℝ) * ((-2 / 3) * ⟪q, hexNorm 0⟫) ∧
    (gridS : ℝ) * ((-2 / 3) * ⟪q, hexNorm 0⟫) ≤ (qs.c0Hi : ℝ) ∧
    (qs.c1Lo : ℝ) ≤ (gridS : ℝ) * ((-2 / 3) * ⟪q, hexNorm 2⟫) ∧
    (gridS : ℝ) * ((-2 / 3) * ⟪q, hexNorm 2⟫) ≤ (qs.c1Hi : ℝ) ∧
    (qs.c2Lo : ℝ) ≤ (gridS : ℝ) * ((-2 / 3) * ⟪q, hexNorm 4⟫) ∧
    (gridS : ℝ) * ((-2 / 3) * ⟪q, hexNorm 4⟫) ≤ (qs.c2Hi : ℝ) ∧
    (qs.offLo : ℝ) ≤ (gridS : ℝ) * β ∧
    (∀ K' : Set Plane, K'.Nonempty → IsCompact K' →
      (∀ m : Fin 6, supportFun K' (hexNorm m) = 1 / 2) →
      supportFun K' q ≤ β →
      ∀ p ∈ K', evalHalfPlane h p ≤ (h.rhs : ℝ))

/-- Four `QuerySpec` choices (`choice = 0..3`) for a single target half-plane `h`. -/
structure SideChoices where
  ch0 : QuerySpec
  ch1 : QuerySpec
  ch2 : QuerySpec
  ch3 : QuerySpec
  deriving DecidableEq, Repr

def SideChoices.get (sc : SideChoices) (c : Fin 4) : QuerySpec :=
  match c.val with
  | 0 => sc.ch0
  | 1 => sc.ch1
  | 2 => sc.ch2
  | _ => sc.ch3

def ValidSideChoices (h : RatHalfPlane) (sc : SideChoices) : Prop :=
  ∀ c : Fin 4, ValidQuerySpec h (sc.get c)

/-- Witness data for one target side on a placed rotation-bracket cell `[x, y]`. -/
structure SideCodeCert where
  choice : Fin 4
  shiftId : Fin 4
  witX : SupportWitness
  witY : SupportWitness
  deriving DecidableEq, Repr

/-- Certifies a single sub-cell `[x, y]` of a rotation bracket `[a, b]`. -/
inductive CellKind where
  | noRoot
  | placed (mode : Fin 12) (sideCerts : List SideCodeCert)
  deriving DecidableEq, Repr

/-- Sub-cell `[prevTick, tickRight]` together with hexagon support witnesses at `tickRight`. -/
structure BracketCell where
  tickRight : ℤ
  rightHexWits : HexWits
  kind : CellKind
  deriving DecidableEq, Repr

/-- Leaf placement certificate: either a fixed dihedral mode at `tick = 0`, or a multi-cell
Intermediate-Value-Theorem rotation bracket `[tickStart, ...]`. -/
inductive PlacementCert where
  | fixed (mode : Fin 12) (sideWits : List SupportWitness)
  | bracket (tickStart : ℤ) (startPos : Bool) (startHexWits : HexWits) (cells : List BracketCell)
  deriving DecidableEq, Repr

def max4Int (a b c d : ℤ) : ℤ := max (max a b) (max c d)

lemma mul_le_max4Int {cLo cHi fLo fHi x y : ℝ}
    (hx1 : cLo ≤ x) (hx2 : x ≤ cHi) (hy1 : fLo ≤ y) (hy2 : y ≤ fHi) :
    x * y ≤ max (max (cLo * fLo) (cLo * fHi)) (max (cHi * fLo) (cHi * fHi)) := by
  have hxy : x * y ≤ max (cLo * y) (cHi * y) := by
    rcases le_or_gt 0 y with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_right hx2 hy) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hx1 hy.le) (le_max_left _ _)
  have hcL : cLo * y ≤ max (cLo * fLo) (cLo * fHi) := by
    rcases le_or_gt 0 cLo with hc | hc
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 hc) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 hc.le) (le_max_left _ _)
  have hcH : cHi * y ≤ max (cHi * fLo) (cHi * fHi) := by
    rcases le_or_gt 0 cHi with hc | hc
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 hc) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 hc.le) (le_max_left _ _)
  exact le_trans hxy (max_le_max hcL hcH)

def selectShift (qs : QuerySpec) (shiftId : Fin 4) : ℤ :=
  match shiftId.val with
  | 0 => 0
  | 1 => -qs.c0Lo
  | 2 => -qs.c1Lo
  | _ => -qs.c2Lo

def evalShiftedExcess (qs : QuerySpec) (shift : ℤ)
    (f0 f1 f2 : ℤ × ℤ) (uVal : ℤ) : ℤ :=
  let t0 := ceilDiv (max4Int ((qs.c0Lo + shift) * f0.1) ((qs.c0Lo + shift) * f0.2)
                             ((qs.c0Hi + shift) * f0.1) ((qs.c0Hi + shift) * f0.2)) gridS
  let t1 := ceilDiv (max4Int ((qs.c1Lo + shift) * f1.1) ((qs.c1Lo + shift) * f1.2)
                             ((qs.c1Hi + shift) * f1.1) ((qs.c1Hi + shift) * f1.2)) gridS
  let t2 := ceilDiv (max4Int ((qs.c2Lo + shift) * f2.1) ((qs.c2Lo + shift) * f2.2)
                             ((qs.c2Hi + shift) * f2.1) ((qs.c2Hi + shift) * f2.2)) gridS
  uVal - qs.offLo + t0 + t1 + t2

def verifyFixedSides (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (j : Fin 6) (flipNeg : Bool) :
    List SideChoices → List SupportWitness → Bool
  | [], [] => true
  | sc :: scs, wit :: wits =>
    let qs := sc.ch0
    let v := rotBaseModeVec qs.qx19 qs.qy19 0 j flipNeg
    match evalSupportUpper segs b basePlanes activePlanes v.1 v.2 wit with
    | none => false
    | some uVal => (uVal ≤ qs.offLo) && verifyFixedSides segs b basePlanes activePlanes j flipNeg scs wits
  | _, _ => false

def verifyCellSides (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (x y tol : ℤ) (j : Fin 6) (flipNeg : Bool)
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) :
    List SideChoices → List SideCodeCert → Bool
  | [], [] => true
  | sc :: scs, scc :: sccs =>
    let qs := sc.get scc.choice
    let shift := selectShift qs scc.shiftId
    if (shift < -7000000000) || (shift > 7000000000) then false
    else
      let vx := rotBaseModeVec qs.qx19 qs.qy19 x j flipNeg
      let vy := rotBaseModeVec qs.qx19 qs.qy19 y j flipNeg
      match evalSupportUpper segs b basePlanes activePlanes vx.1 vx.2 scc.witX,
            evalSupportUpper segs b basePlanes activePlanes vy.1 vy.2 scc.witY with
      | some ux, some uy =>
        let ex := evalShiftedExcess qs shift fx0 fx1 fx2 ux
        let ey := evalShiftedExcess qs shift fy0 fy1 fy2 uy
        (ex < -2 * tol) && (ey < -2 * tol) &&
        verifyCellSides segs b basePlanes activePlanes x y tol j flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs sccs
      | _, _ => false
  | _, _ => false

def verifyBracketCells (segs : Fin 8 → SegSpec) (sideTable : List SideChoices) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (startPos : Bool) (x : ℤ) (hrX : HexRow) :
    List BracketCell → Bool
  | [] => false
  | [cell] =>
    let y := cell.tickRight
    if (y ≤ x) || (y - x > 512) then false
    else
      match evalHexRow segs b basePlanes activePlanes y cell.rightHexWits with
      | none => false
      | some hrY =>
        let endSignOk : Bool := if startPos then decide (mismHi hrY < 0) else decide (mismLo hrY > 0)
        if !endSignOk then false
        else
          let tol := ceilDiv (gridS * (y - x) * (y - x)) (32768 * 32768)
          match cell.kind with
          | .noRoot => (min (mismLo hrX) (mismLo hrY) > tol) || (max (mismHi hrX) (mismHi hrY) < -tol)
          | .placed mode sccs =>
            let (j, flipNeg) := modeSpec mode
            let j2 := if flipNeg then j - 2 else j + 2
            let j4 := if flipNeg then j - 4 else j + 4
            verifyCellSides segs b basePlanes activePlanes x y tol j flipNeg
              (hrX.get j) (hrX.get j2) (hrX.get j4)
              (hrY.get j) (hrY.get j2) (hrY.get j4) sideTable sccs
  | cell :: next :: rest =>
    let y := cell.tickRight
    if (y ≤ x) || (y - x > 512) then false
    else
      match evalHexRow segs b basePlanes activePlanes y cell.rightHexWits with
      | none => false
      | some hrY =>
        let tol := ceilDiv (gridS * (y - x) * (y - x)) (32768 * 32768)
        let cellOk :=
          match cell.kind with
          | .noRoot => (min (mismLo hrX) (mismLo hrY) > tol) || (max (mismHi hrX) (mismHi hrY) < -tol)
          | .placed mode sccs =>
            let (j, flipNeg) := modeSpec mode
            let j2 := if flipNeg then j - 2 else j + 2
            let j4 := if flipNeg then j - 4 else j + 4
            verifyCellSides segs b basePlanes activePlanes x y tol j flipNeg
              (hrX.get j) (hrX.get j2) (hrX.get j4)
              (hrY.get j) (hrY.get j2) (hrY.get j4) sideTable sccs
        cellOk && verifyBracketCells segs sideTable b basePlanes activePlanes startPos y hrY (next :: rest)

/-- Master leaf placement verifier for `CertNode PlacementCert`. -/
def verifyPlacementLeaf (segs : Fin 8 → SegSpec) (sideTable : List SideChoices)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (b : Box5) (activePlanes : Array (ℤ × ℤ × ℤ)) (cert : PlacementCert) : Bool :=
  match cert with
  | .fixed mode sideWits =>
    let (j, flipNeg) := modeSpec mode
    verifyFixedSides segs b basePlanes activePlanes j flipNeg sideTable sideWits
  | .bracket tickStart startPos startHexWits cells =>
    match evalHexRow segs b basePlanes activePlanes tickStart startHexWits with
    | none => false
    | some hrStart =>
      let startSignOk : Bool := if startPos then decide (mismLo hrStart > 0) else decide (mismHi hrStart < 0)
      startSignOk && verifyBracketCells segs sideTable b basePlanes activePlanes startPos tickStart hrStart cells

/-! ## Soundness of `verifyPlacementLeaf` -/

private lemma mismatch_noRoot_sound {K : Set Plane} (hK : IsConstantWidthOne K)
    (hK_ball : ∀ p ∈ K, ‖p‖ ≤ 1 / Real.sqrt 3)
    {x y tol : ℤ} (hxy : x < y)
    (htol : ((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2 ≤ (tol : ℝ) / (gridS : ℝ))
    {hrX hrY : HexRow}
    (hmX : (mismLo hrX : ℝ) ≤ (gridS : ℝ) * mismatchReal K ((x : ℝ) / 32768) ∧
           (gridS : ℝ) * mismatchReal K ((x : ℝ) / 32768) ≤ (mismHi hrX : ℝ))
    (hmY : (mismLo hrY : ℝ) ≤ (gridS : ℝ) * mismatchReal K ((y : ℝ) / 32768) ∧
           (gridS : ℝ) * mismatchReal K ((y : ℝ) / 32768) ≤ (mismHi hrY : ℝ))
    (hcond : (min (mismLo hrX) (mismLo hrY) > tol || max (mismHi hrX) (mismHi hrY) < -tol) = true)
    {τ : ℝ} (hτ : (x : ℝ) / 32768 ≤ τ ∧ τ ≤ (y : ℝ) / 32768) :
    mismatchReal K τ ≠ 0 := by
  have hS : (0 : ℝ) < (gridS : ℝ) := gridS_real_pos
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR0 : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
  set τx : ℝ := (x : ℝ) / 32768
  set τy : ℝ := (y : ℝ) / 32768
  have hτxy : τx < τy := by dsimp [τx, τy]; exact div_lt_div_of_pos_right (by exact_mod_cast hxy) (by norm_num)
  set μ : ℝ := (τy - τ) / (τy - τx)
  have hμ0 : 0 ≤ μ := div_nonneg (by linarith [hτ.2]) (by linarith)
  have hμ1 : μ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hτ.1])
  have h_negτ : (1 - μ) * (-τy) + μ * (-τx) = -τ := by
    dsimp [μ]; field_simp [ne_of_gt (sub_pos.mpr hτxy)]; ring
  have h_diff_sq : ((-τx) - (-τy)) ^ 2 = ((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2 := by
    dsimp [τx, τy]; push_cast; ring
  have i0 := supportFun_rotTurnDir_interp hK hR0 hK_ball (a := -τy) (b := -τx) hμ0 hμ1 (norm_hexNorm 0)
  have i2 := supportFun_rotTurnDir_interp hK hR0 hK_ball (a := -τy) (b := -τx) hμ0 hμ1 (norm_hexNorm 2)
  have i4 := supportFun_rotTurnDir_interp hK hR0 hK_ball (a := -τy) (b := -τx) hμ0 hμ1 (norm_hexNorm 4)
  dsimp only at i0 i2 i4
  rw [h_negτ, h_diff_sq] at i0 i2 i4
  have hs3_lt_two : Real.sqrt 3 < 2 := by
    rw [← sq_lt_sq₀ hs3_pos.le (by norm_num), sq_sqrt_three]; norm_num
  have hcoeff_lt : 3 * ((1 / Real.sqrt 3) * (((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2 / 2)) <
      (tol : ℝ) / (gridS : ℝ) := by
    have hpos_sq : 0 < ((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((y - x : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hxy
      positivity
    have h3_eq : 3 * (1 / Real.sqrt 3) / 2 = Real.sqrt 3 / 2 := by
      field_simp [ne_of_gt hs3_pos]; rw [sq_sqrt_three]
    have hlt1 : 3 * ((1 / Real.sqrt 3) * (((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2 / 2)) <
        1 * (((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2) := by
      have : 3 * ((1 / Real.sqrt 3) * (((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2 / 2)) =
          (3 * (1 / Real.sqrt 3) / 2) * (((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2) := by ring
      rw [this, h3_eq]
      exact mul_lt_mul_of_pos_right (by linarith) hpos_sq
    linarith
  have hm_interp :
      (1 - μ) * mismatchReal K τy + μ * mismatchReal K τx - (tol : ℝ) / (gridS : ℝ) < mismatchReal K τ ∧
      mismatchReal K τ < (1 - μ) * mismatchReal K τy + μ * mismatchReal K τx + (tol : ℝ) / (gridS : ℝ) := by
    unfold mismatchReal fHex
    constructor <;> linarith [i0.1, i0.2, i2.1, i2.2, i4.1, i4.2, hcoeff_lt]
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with hpos_min | hneg_max
  · have hx_gt : (tol : ℝ) < (mismLo hrX : ℝ) := by exact_mod_cast lt_of_lt_of_le hpos_min (min_le_left _ _)
    have hy_gt : (tol : ℝ) < (mismLo hrY : ℝ) := by exact_mod_cast lt_of_lt_of_le hpos_min (min_le_right _ _)
    have hx_m : (tol : ℝ) / (gridS : ℝ) < mismatchReal K τx := by
      rw [div_lt_iff₀' hS]; linarith [hmX.1]
    have hy_m : (tol : ℝ) / (gridS : ℝ) < mismatchReal K τy := by
      rw [div_lt_iff₀' hS]; linarith [hmY.1]
    have hconv : (tol : ℝ) / (gridS : ℝ) ≤ (1 - μ) * mismatchReal K τy + μ * mismatchReal K τx := by
      have h1 := mul_le_mul_of_nonneg_left hy_m.le (by linarith : 0 ≤ 1 - μ)
      have h2 := mul_le_mul_of_nonneg_left hx_m.le hμ0
      linarith
    exact ne_of_gt (by linarith [hm_interp.1])
  · have hx_lt : (mismHi hrX : ℝ) < -(tol : ℝ) := by
      have hle : mismHi hrX < -tol := lt_of_le_of_lt (le_max_left _ _) hneg_max
      exact_mod_cast hle
    have hy_lt : (mismHi hrY : ℝ) < -(tol : ℝ) := by
      have hle : mismHi hrY < -tol := lt_of_le_of_lt (le_max_right _ _) hneg_max
      exact_mod_cast hle
    have hx_m : mismatchReal K τx < -((tol : ℝ) / (gridS : ℝ)) := by
      rw [← neg_div, lt_div_iff₀' hS]; linarith [hmX.2]
    have hy_m : mismatchReal K τy < -((tol : ℝ) / (gridS : ℝ)) := by
      rw [← neg_div, lt_div_iff₀' hS]; linarith [hmY.2]
    have hconv : (1 - μ) * mismatchReal K τy + μ * mismatchReal K τx ≤ -((tol : ℝ) / (gridS : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hy_m.le (by linarith : 0 ≤ 1 - μ)
      have h2 := mul_le_mul_of_nonneg_left hx_m.le hμ0
      linarith
    exact ne_of_lt (by linarith [hm_interp.2])

private lemma verifyCellSides_sound
    {segs : Fin 8 → SegSpec} {K : Set Plane} (hK : IsConstantWidthOne K)
    (hK_ball : ∀ p ∈ K, ‖p‖ ≤ 1 / Real.sqrt 3)
    (hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {b : Box5} (hb : InBox5 σ b)
    {basePlanes activePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    {x y tol : ℤ} (hxy : x < y)
    (htol : ((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2 ≤ (tol : ℝ) / (gridS : ℝ))
    (j : Fin 6) (flipNeg : Bool)
    {fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ}
    (hfx : let τx : ℝ := (x : ℝ) / 32768
           let j2 := if flipNeg then j - 2 else j + 2
           let j4 := if flipNeg then j - 4 else j + 4
           (fx0.1 : ℝ) ≤ (gridS : ℝ) * fHex K τx j ∧ (gridS : ℝ) * fHex K τx j ≤ (fx0.2 : ℝ) ∧
           (fx1.1 : ℝ) ≤ (gridS : ℝ) * fHex K τx j2 ∧ (gridS : ℝ) * fHex K τx j2 ≤ (fx1.2 : ℝ) ∧
           (fx2.1 : ℝ) ≤ (gridS : ℝ) * fHex K τx j4 ∧ (gridS : ℝ) * fHex K τx j4 ≤ (fx2.2 : ℝ))
    (hfy : let τy : ℝ := (y : ℝ) / 32768
           let j2 := if flipNeg then j - 2 else j + 2
           let j4 := if flipNeg then j - 4 else j + 4
           (fy0.1 : ℝ) ≤ (gridS : ℝ) * fHex K τy j ∧ (gridS : ℝ) * fHex K τy j ≤ (fy0.2 : ℝ) ∧
           (fy1.1 : ℝ) ≤ (gridS : ℝ) * fHex K τy j2 ∧ (gridS : ℝ) * fHex K τy j2 ≤ (fy1.2 : ℝ) ∧
           (fy2.1 : ℝ) ≤ (gridS : ℝ) * fHex K τy j4 ∧ (gridS : ℝ) * fHex K τy j4 ≤ (fy2.2 : ℝ))
    {τ : ℝ} (hτ : (x : ℝ) / 32768 ≤ τ ∧ τ ≤ (y : ℝ) / 32768)
    (hmis : mismatchReal K τ = 0)
    (stagePlanes : List RatHalfPlane) (sideTable : List SideChoices)
    (hvalid : List.Forall₂ ValidSideChoices stagePlanes sideTable)
    (sccs : List SideCodeCert)
    (hok : verifyCellSides segs b basePlanes activePlanes x y tol j flipNeg
      fx0 fx1 fx2 fy0 fy1 fy2 sideTable sccs = true) :
    let j2 := if flipNeg then j - 2 else j + 2
    let j4 := if flipNeg then j - 4 else j + 4
    let M := placementMotion τ j flipNeg (centerTrans (fHex K τ j) (fHex K τ j2) (fHex K τ j4))
    M '' K ⊆ polyOfHalfPlanes stagePlanes := by
  intro j2 j4 M
  have hS : (0 : ℝ) < (gridS : ℝ) := gridS_real_pos
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR0 : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
  have hhex_M := placementMotion_centered_hexNorm hK hmis j flipNeg
  have hCW_M : IsConstantWidthOne (M '' K) := by
    unfold M placementMotion; dsimp only; exact hK.image_planarRigidMotion _ _ _ _ _
  induction hvalid generalizing sccs with
  | nil =>
    intro p _ h hh; simp at hh
  | cons hsc hrest ih =>
    rename_i h_plane sc planes_tail scs_tail
    cases sccs with
    | nil => simp [verifyCellSides] at hok
    | cons scc sccs_tail =>
      unfold verifyCellSides at hok
      dsimp only at hok
      by_cases hsh_bad : ((selectShift (sc.get scc.choice) scc.shiftId < -7000000000) ||
                          (selectShift (sc.get scc.choice) scc.shiftId > 7000000000)) = true
      · simp [hsh_bad] at hok
      simp only [hsh_bad, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hsh_bad
      set qs := sc.get scc.choice
      set shift := selectShift qs scc.shiftId
      cases hux : evalSupportUpper segs b basePlanes activePlanes
        (rotBaseModeVec qs.qx19 qs.qy19 x j flipNeg).1
        (rotBaseModeVec qs.qx19 qs.qy19 x j flipNeg).2 scc.witX with
      | none => simp [qs, hux] at hok
      | some ux =>
        cases huy : evalSupportUpper segs b basePlanes activePlanes
          (rotBaseModeVec qs.qx19 qs.qy19 y j flipNeg).1
          (rotBaseModeVec qs.qx19 qs.qy19 y j flipNeg).2 scc.witY with
        | none => simp [qs, hux, huy] at hok
        | some uy =>
          simp only [qs, shift, hux, huy, Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨hex_lt, hey_lt⟩, hok_tail⟩
          have htail := ih sccs_tail hok_tail
          rcases hsc scc.choice with ⟨q, β, hq_norm, hqx19, hqy19, hc0L, hc0H, hc1L, hc1H, hc2L, hc2H, hoff, hq_imp⟩
          set τx : ℝ := (x : ℝ) / 32768
          set τy : ℝ := (y : ℝ) / 32768
          set γ0 : ℝ := (-2 / 3) * ⟪q, hexNorm 0⟫
          set γ1 : ℝ := (-2 / 3) * ⟪q, hexNorm 2⟫
          set γ2 : ℝ := (-2 / 3) * ⟪q, hexNorm 4⟫
          set sh : ℝ := (shift : ℝ) / (gridS : ℝ)
          have hγ_abs : ∀ m : Fin 6, |(-2 / 3 : ℝ) * ⟪q, hexNorm m⟫| ≤ 2 / 3 := by
            intro m
            rw [abs_mul, show |(-2 / 3 : ℝ)| = 2 / 3 by norm_num]
            have hcs := abs_real_inner_le_norm q (hexNorm m)
            rw [hq_norm, norm_hexNorm, mul_one] at hcs
            linarith
          have hsh_le : |sh| ≤ 7 / 10 := by
            dsimp [sh]; rw [abs_div, abs_of_pos hS, div_le_iff₀' hS, abs_le]
            have h1 : (-7000000000 : ℝ) ≤ (shift : ℝ) := by exact_mod_cast hsh_bad.1
            have h2 : (shift : ℝ) ≤ (7000000000 : ℝ) := by exact_mod_cast hsh_bad.2
            unfold gridS; constructor <;> linarith
          have hcoeff_abs : |γ0 + sh| ≤ 41 / 30 ∧ |γ1 + sh| ≤ 41 / 30 ∧ |γ2 + sh| ≤ 41 / 30 := by
            refine ⟨?_, ?_, ?_⟩
            · calc |γ0 + sh| ≤ |γ0| + |sh| := abs_add_le _ _
                _ ≤ 2 / 3 + 7 / 10 := add_le_add (hγ_abs 0) hsh_le
                _ = 41 / 30 := by norm_num
            · calc |γ1 + sh| ≤ |γ1| + |sh| := abs_add_le _ _
                _ ≤ 2 / 3 + 7 / 10 := add_le_add (hγ_abs 2) hsh_le
                _ = 41 / 30 := by norm_num
            · calc |γ2 + sh| ≤ |γ2| + |sh| := abs_add_le _ _
                _ ≤ 2 / 3 + 7 / 10 := add_le_add (hγ_abs 4) hsh_le
                _ = 41 / 30 := by norm_num
          let E (t : ℝ) : ℝ :=
            supportFun K (rotTurnDir (-t) (baseModeDir j flipNeg q)) - β +
            (γ0 + sh) * fHex K t j + (γ1 + sh) * fHex K t j2 + (γ2 + sh) * fHex K t j4
          have hend_bound : ∀ (t_int uVal : ℤ) (wit : SupportWitness) (f0 f1 f2 : ℤ × ℤ),
              evalSupportUpper segs b basePlanes activePlanes
                (rotBaseModeVec qs.qx19 qs.qy19 t_int j flipNeg).1
                (rotBaseModeVec qs.qx19 qs.qy19 t_int j flipNeg).2 wit = some uVal →
              (f0.1 : ℝ) ≤ (gridS : ℝ) * fHex K ((t_int : ℝ) / 32768) j →
              (gridS : ℝ) * fHex K ((t_int : ℝ) / 32768) j ≤ (f0.2 : ℝ) →
              (f1.1 : ℝ) ≤ (gridS : ℝ) * fHex K ((t_int : ℝ) / 32768) j2 →
              (gridS : ℝ) * fHex K ((t_int : ℝ) / 32768) j2 ≤ (f1.2 : ℝ) →
              (f2.1 : ℝ) ≤ (gridS : ℝ) * fHex K ((t_int : ℝ) / 32768) j4 →
              (gridS : ℝ) * fHex K ((t_int : ℝ) / 32768) j4 ≤ (f2.2 : ℝ) →
              (gridS : ℝ) * E ((t_int : ℝ) / 32768) ≤ (evalShiftedExcess qs shift f0 f1 f2 uVal : ℝ) := by
            intro t_int uVal wit f0 f1 f2 hev hf0L hf0H hf1L hf1H hf2L hf2H
            rcases rotBaseModeVec_approx hq_norm hqx19 hqy19 t_int j flipNeg with ⟨hn_t, hvx_t, hvy_t⟩
            have hsup_t := evalSupportUpper_sound hK.nonempty hK.isCompact hK.diam_le_one hK_box
              hsys hb hbase hact hn_t hvx_t hvy_t wit hev
            have hterm : ∀ (cLo cHi : ℤ) (γ_k fk : ℝ) (fkI : ℤ × ℤ),
                (cLo : ℝ) ≤ (gridS : ℝ) * γ_k → (gridS : ℝ) * γ_k ≤ (cHi : ℝ) →
                (fkI.1 : ℝ) ≤ (gridS : ℝ) * fk → (gridS : ℝ) * fk ≤ (fkI.2 : ℝ) →
                (gridS : ℝ) * ((γ_k + sh) * fk) ≤
                  (ceilDiv (max4Int ((cLo + shift) * fkI.1) ((cLo + shift) * fkI.2)
                                    ((cHi + shift) * fkI.1) ((cHi + shift) * fkI.2)) gridS : ℝ) := by
              intro cLo cHi γ_k fk fkI hcL hcH hfkL hfkH
              have hshS : (gridS : ℝ) * (γ_k + sh) = (gridS : ℝ) * γ_k + (shift : ℝ) := by
                dsimp [sh]; field_simp [ne_of_gt hS]
              have hm4 := mul_le_max4Int (cLo := ((cLo + shift : ℤ) : ℝ)) (cHi := ((cHi + shift : ℤ) : ℝ))
                (fLo := (fkI.1 : ℝ)) (fHi := (fkI.2 : ℝ))
                (x := (gridS : ℝ) * (γ_k + sh)) (y := (gridS : ℝ) * fk)
                (by push_cast; linarith) (by push_cast; linarith) hfkL hfkH
              set M4 : ℤ := max4Int ((cLo + shift) * fkI.1) ((cLo + shift) * fkI.2)
                                    ((cHi + shift) * fkI.1) ((cHi + shift) * fkI.2)
              have hm4' : ((gridS : ℝ) * (γ_k + sh)) * ((gridS : ℝ) * fk) ≤ (M4 : ℝ) := by
                have hcast : (M4 : ℝ) = max (max (((cLo + shift : ℤ) : ℝ) * (fkI.1 : ℝ)) (((cLo + shift : ℤ) : ℝ) * (fkI.2 : ℝ)))
                    (max (((cHi + shift : ℤ) : ℝ) * (fkI.1 : ℝ)) (((cHi + shift : ℤ) : ℝ) * (fkI.2 : ℝ))) := by
                  dsimp [M4, max4Int]; push_cast; rfl
                rw [hcast]; exact hm4
              have hceil : M4 ≤ gridS * ceilDiv M4 gridS := le_mul_ceilDiv gridS_pos
              have hceilR : (M4 : ℝ) ≤ (gridS : ℝ) * (ceilDiv M4 gridS : ℝ) := by exact_mod_cast hceil
              have hprod_eq : (gridS : ℝ) * ((gridS : ℝ) * ((γ_k + sh) * fk)) =
                  ((gridS : ℝ) * (γ_k + sh)) * ((gridS : ℝ) * fk) := by ring
              have : (gridS : ℝ) * ((gridS : ℝ) * ((γ_k + sh) * fk)) ≤
                  (gridS : ℝ) * (ceilDiv M4 gridS : ℝ) := by linarith
              exact le_of_mul_le_mul_left this hS
            have ht0 := hterm qs.c0Lo qs.c0Hi γ0 (fHex K ((t_int : ℝ) / 32768) j) f0 hc0L hc0H hf0L hf0H
            have ht1 := hterm qs.c1Lo qs.c1Hi γ1 (fHex K ((t_int : ℝ) / 32768) j2) f1 hc1L hc1H hf1L hf1H
            have ht2 := hterm qs.c2Lo qs.c2Hi γ2 (fHex K ((t_int : ℝ) / 32768) j4) f2 hc2L hc2H hf2L hf2H
            dsimp [E, evalShiftedExcess]; push_cast; linarith
          dsimp only at hfx hfy
          have hEx := hend_bound x ux scc.witX fx0 fx1 fx2 hux hfx.1 hfx.2.1 hfx.2.2.1 hfx.2.2.2.1 hfx.2.2.2.2.1 hfx.2.2.2.2.2
          have hEy := hend_bound y uy scc.witY fy0 fy1 fy2 huy hfy.1 hfy.2.1 hfy.2.2.1 hfy.2.2.2.1 hfy.2.2.2.2.1 hfy.2.2.2.2.2
          have hEx_lt : E τx < -2 * ((tol : ℝ) / (gridS : ℝ)) := by
            have : (evalShiftedExcess qs shift fx0 fx1 fx2 ux : ℝ) < (-2 * (tol : ℝ)) := by exact_mod_cast hex_lt
            rw [show -2 * ((tol : ℝ) / (gridS : ℝ)) = (-2 * (tol : ℝ)) / (gridS : ℝ) by ring, lt_div_iff₀' hS]
            linarith
          have hEy_lt : E τy < -2 * ((tol : ℝ) / (gridS : ℝ)) := by
            have : (evalShiftedExcess qs shift fy0 fy1 fy2 uy : ℝ) < (-2 * (tol : ℝ)) := by exact_mod_cast hey_lt
            rw [show -2 * ((tol : ℝ) / (gridS : ℝ)) = (-2 * (tol : ℝ)) / (gridS : ℝ) by ring, lt_div_iff₀' hS]
            linarith
          have hτxy : τx < τy := div_lt_div_of_pos_right (by exact_mod_cast hxy) (by norm_num)
          set μ : ℝ := (τy - τ) / (τy - τx)
          have hμ0 : 0 ≤ μ := div_nonneg (by linarith [hτ.2]) (by linarith)
          have hμ1 : μ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hτ.1])
          have h_negτ : (1 - μ) * (-τy) + μ * (-τx) = -τ := by
            dsimp [μ]; field_simp [ne_of_gt (sub_pos.mpr hτxy)]; ring
          set Δsq : ℝ := ((y - x : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2
          have h_diff_sq : ((-τx) - (-τy)) ^ 2 = Δsq := by dsimp [τx, τy, Δsq]; push_cast; ring
          have hnbm : ‖baseModeDir j flipNeg q‖ = 1 := by rw [norm_baseModeDir, hq_norm]
          have iq := supportFun_rotTurnDir_interp hK hR0 hK_ball (a := -τy) (b := -τx) hμ0 hμ1 hnbm
          have ij0 := supportFun_rotTurnDir_interp hK hR0 hK_ball (a := -τy) (b := -τx) hμ0 hμ1 (norm_hexNorm j)
          have ij2 := supportFun_rotTurnDir_interp hK hR0 hK_ball (a := -τy) (b := -τx) hμ0 hμ1 (norm_hexNorm j2)
          have ij4 := supportFun_rotTurnDir_interp hK hR0 hK_ball (a := -τy) (b := -τx) hμ0 hμ1 (norm_hexNorm j4)
          dsimp only at iq ij0 ij2 ij4
          rw [h_negτ, h_diff_sq] at iq ij0 ij2 ij4
          set err1 : ℝ := (1 / Real.sqrt 3) * (Δsq / 2)
          have hlin_err : ∀ (c : ℝ) (m : Fin 6),
              |c| ≤ 41 / 30 →
              |fHex K τ m - ((1 - μ) * fHex K τy m + μ * fHex K τx m)| ≤ err1 →
              c * fHex K τ m ≤ (1 - μ) * (c * fHex K τy m) + μ * (c * fHex K τx m) + (41 / 30) * err1 := by
            intro c m hc hf_err
            have hid : c * fHex K τ m - ((1 - μ) * (c * fHex K τy m) + μ * (c * fHex K τx m)) =
                c * (fHex K τ m - ((1 - μ) * fHex K τy m + μ * fHex K τx m)) := by ring
            have habs : |c * (fHex K τ m - ((1 - μ) * fHex K τy m + μ * fHex K τx m))| ≤ (41 / 30) * err1 := by
              rw [abs_mul]
              exact mul_le_mul hc hf_err (abs_nonneg _) (by norm_num)
            linarith [(abs_le.mp habs).2]
          have hf0_abs : |fHex K τ j - ((1 - μ) * fHex K τy j + μ * fHex K τx j)| ≤ err1 := by
            rw [abs_le]; unfold fHex; constructor <;> linarith [ij0.1, ij0.2]
          have hf1_abs : |fHex K τ j2 - ((1 - μ) * fHex K τy j2 + μ * fHex K τx j2)| ≤ err1 := by
            rw [abs_le]; unfold fHex; constructor <;> linarith [ij2.1, ij2.2]
          have hf2_abs : |fHex K τ j4 - ((1 - μ) * fHex K τy j4 + μ * fHex K τx j4)| ≤ err1 := by
            rw [abs_le]; unfold fHex; constructor <;> linarith [ij4.1, ij4.2]
          have he0 := hlin_err (γ0 + sh) j hcoeff_abs.1 hf0_abs
          have he1 := hlin_err (γ1 + sh) j2 hcoeff_abs.2.1 hf1_abs
          have he2 := hlin_err (γ2 + sh) j4 hcoeff_abs.2.2 hf2_abs
          have hE_upper : E τ ≤ (1 - μ) * E τy + μ * E τx + (51 / 10) * err1 := by
            dsimp [E]; linarith [iq.2, he0, he1, he2]
          have h51_le : (51 / 10) * err1 ≤ 2 * ((tol : ℝ) / (gridS : ℝ)) := by
            have h51_s3 : (51 / 10 : ℝ) * (1 / Real.sqrt 3) / 2 ≤ 2 := by
              have hlhs : (51 / 10 : ℝ) * (1 / Real.sqrt 3) / 2 = 51 / (20 * Real.sqrt 3) := by ring
              rw [hlhs, div_le_iff₀ (by positivity)]
              rw [← sq_le_sq₀ (by norm_num) (by positivity), mul_pow, mul_pow, sq_sqrt_three]
              norm_num
            have hΔ_nn : 0 ≤ Δsq := by dsimp [Δsq]; positivity
            have : (51 / 10) * err1 = ((51 / 10 : ℝ) * (1 / Real.sqrt 3) / 2) * Δsq := by
              dsimp [err1]; ring
            rw [this]
            calc ((51 / 10 : ℝ) * (1 / Real.sqrt 3) / 2) * Δsq
              _ ≤ 2 * Δsq := mul_le_mul_of_nonneg_right h51_s3 hΔ_nn
              _ ≤ 2 * ((tol : ℝ) / (gridS : ℝ)) := by linarith
          have hEτ_lt : E τ < 0 := by
            have hc1 : (1 - μ) * E τy ≤ (1 - μ) * (-2 * ((tol : ℝ) / (gridS : ℝ))) :=
              mul_le_mul_of_nonneg_left hEy_lt.le (by linarith)
            have hc2 : μ * E τx ≤ μ * (-2 * ((tol : ℝ) / (gridS : ℝ))) :=
              mul_le_mul_of_nonneg_left hEx_lt.le hμ0
            have hstrict : (1 - μ) * E τy + μ * E τx < -2 * ((tol : ℝ) / (gridS : ℝ)) := by
              by_cases hμz : μ = 0
              · rw [hμz]; linarith
              · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
                have hc2' : μ * E τx < μ * (-2 * ((tol : ℝ) / (gridS : ℝ))) :=
                  mul_lt_mul_of_pos_left hEx_lt hμpos
                linarith
            linarith
          have hsum0 : fHex K τ j + fHex K τ j2 + fHex K τ j4 = 0 :=
            mode_fHex_sum_eq_zero hK hmis j flipNeg
          have hEτ_eq : E τ = supportFun (M '' K) q - β := by
            dsimp [E, M]
            rw [supportFun_image_placementMotion hK.nonempty hK.isCompact, inner_centerTrans]
            dsimp [γ0, γ1, γ2]
            linear_combination sh * hsum0
          have hsup_le_β : supportFun (M '' K) q ≤ β := by linarith
          have hhead := hq_imp (M '' K) hCW_M.nonempty hCW_M.isCompact hhex_M hsup_le_β
          intro p hp h hh
          simp only [List.mem_cons] at hh
          rcases hh with rfl | h_in_tail
          · exact hhead p hp
          · exact htail hp h h_in_tail

lemma isConstantWidthOne_placementMotion {K : Set Plane} (hK : IsConstantWidthOne K)
    (τ : ℝ) (j : Fin 6) (flipNeg : Bool) (c : Plane) :
    IsConstantWidthOne (placementMotion τ j flipNeg c '' K) := by
  unfold placementMotion; dsimp only; exact hK.image_planarRigidMotion _ _ _ _ _

private lemma verifyBracketCells_cover_and_endSign
    {segs : Fin 8 → SegSpec} {sideTable : List SideChoices}
    {K : Set Plane} (hK : IsConstantWidthOne K)
    (hK_ball : ∀ p ∈ K, ‖p‖ ≤ 1 / Real.sqrt 3)
    (hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {b : Box5} (hb : InBox5 σ b)
    {basePlanes activePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (stagePlanes : List RatHalfPlane)
    (hvalid : List.Forall₂ ValidSideChoices stagePlanes sideTable)
    (startPos : Bool) (x : ℤ) (hrX : HexRow)
    (hhrX : (∀ m : Fin 6,
              ((hrX.get m).1 : ℝ) ≤ (gridS : ℝ) * fHex K ((x : ℝ) / 32768) m ∧
              (gridS : ℝ) * fHex K ((x : ℝ) / 32768) m ≤ ((hrX.get m).2 : ℝ)) ∧
            (mismLo hrX : ℝ) ≤ (gridS : ℝ) * mismatchReal K ((x : ℝ) / 32768) ∧
            (gridS : ℝ) * mismatchReal K ((x : ℝ) / 32768) ≤ (mismHi hrX : ℝ))
    (cells : List BracketCell)
    (hok : verifyBracketCells segs sideTable b basePlanes activePlanes startPos x hrX cells = true) :
    ∃ yEnd : ℤ,
      x < yEnd ∧
      (if startPos then mismatchReal K ((yEnd : ℝ) / 32768) < 0
       else 0 < mismatchReal K ((yEnd : ℝ) / 32768)) ∧
      (∀ τ : ℝ, (x : ℝ) / 32768 ≤ τ ∧ τ ≤ (yEnd : ℝ) / 32768 →
        mismatchReal K τ = 0 →
        ∃ M : Plane ≃ᵢ Plane,
          IsConstantWidthOne (M '' K) ∧
          (∀ m : Fin 6, supportFun (M '' K) (hexNorm m) = 1 / 2) ∧
          M '' K ⊆ polyOfHalfPlanes stagePlanes) := by
  have hS : (0 : ℝ) < (gridS : ℝ) := gridS_real_pos
  induction cells generalizing x hrX with
  | nil => simp [verifyBracketCells] at hok
  | cons cell rest ih =>
    have htol_bound : ∀ (a b_int : ℤ),
        ((b_int - a : ℤ) : ℝ) ^ 2 / (32768 : ℝ) ^ 2 ≤
          (ceilDiv (gridS * (b_int - a) * (b_int - a)) (32768 * 32768) : ℝ) / (gridS : ℝ) := by
      intro a b_int
      have hd : (0 : ℤ) < 32768 * 32768 := by norm_num
      have hc := le_mul_ceilDiv (a := gridS * (b_int - a) * (b_int - a)) hd
      have hcR : ((gridS * (b_int - a) * (b_int - a) : ℤ) : ℝ) ≤
          ((32768 * 32768 : ℤ) : ℝ) *
            (ceilDiv (gridS * (b_int - a) * (b_int - a)) (32768 * 32768) : ℝ) := by exact_mod_cast hc
      rw [div_le_div_iff₀ (by positivity) hS]
      push_cast at hcR ⊢
      linarith
    cases rest with
    | nil =>
      unfold verifyBracketCells at hok
      dsimp only at hok
      by_cases hbad : ((cell.tickRight ≤ x) || (cell.tickRight - x > 512)) = true
      · simp [hbad] at hok
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
      have hxy : x < cell.tickRight := by omega
      cases hhrY_ev : evalHexRow segs b basePlanes activePlanes cell.tickRight cell.rightHexWits with
      | none => simp [hhrY_ev] at hok
      | some hrY =>
        simp only [hhrY_ev] at hok
        have hhrY := evalHexRow_sound hK hK_box hsys hb hbase hact cell.tickRight cell.rightHexWits hhrY_ev
        by_cases hsign_ok : (if startPos then decide (mismHi hrY < 0) else decide (mismLo hrY > 0)) = true
        · simp only [hsign_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          have hendSign : if startPos then mismatchReal K ((cell.tickRight : ℝ) / 32768) < 0
              else 0 < mismatchReal K ((cell.tickRight : ℝ) / 32768) := by
            cases startPos
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsign_ok ⊢
              have hpos : (0 : ℝ) < (mismLo hrY : ℝ) := by exact_mod_cast hsign_ok
              have : (0 : ℝ) < (gridS : ℝ) * mismatchReal K ((cell.tickRight : ℝ) / 32768) :=
                lt_of_lt_of_le hpos hhrY.2.1
              exact (mul_pos_iff_of_pos_left hS).mp this
            · simp only [↓reduceIte, decide_eq_true_eq] at hsign_ok ⊢
              have hneg : (mismHi hrY : ℝ) < 0 := by exact_mod_cast hsign_ok
              have : (gridS : ℝ) * mismatchReal K ((cell.tickRight : ℝ) / 32768) < 0 :=
                lt_of_le_of_lt hhrY.2.2 hneg
              nlinarith
          refine ⟨cell.tickRight, hxy, hendSign, fun τ hτ hmis => ?_⟩
          cases hkind : cell.kind with
          | noRoot =>
            rw [hkind] at hok
            exact False.elim (mismatch_noRoot_sound hK hK_ball hxy (htol_bound x cell.tickRight)
              ⟨hhrX.2.1, hhrX.2.2⟩ ⟨hhrY.2.1, hhrY.2.2⟩ hok hτ hmis)
          | placed mode sccs =>
            rw [hkind] at hok
            dsimp only at hok
            set jf := modeSpec mode
            let j := jf.1; let flipNeg := jf.2
            let j2 := if flipNeg then j - 2 else j + 2
            let j4 := if flipNeg then j - 4 else j + 4
            have hsub := verifyCellSides_sound hK hK_ball hK_box hsys hb hbase hact hxy
              (htol_bound x cell.tickRight) j flipNeg
              ⟨(hhrX.1 j).1, (hhrX.1 j).2, (hhrX.1 j2).1, (hhrX.1 j2).2, (hhrX.1 j4).1, (hhrX.1 j4).2⟩
              ⟨(hhrY.1 j).1, (hhrY.1 j).2, (hhrY.1 j2).1, (hhrY.1 j2).2, (hhrY.1 j4).1, (hhrY.1 j4).2⟩
              hτ hmis stagePlanes sideTable hvalid sccs hok
            exact ⟨_, isConstantWidthOne_placementMotion hK _ _ _ _, placementMotion_centered_hexNorm hK hmis j flipNeg, hsub⟩
        · have hf : (if startPos then decide (mismHi hrY < 0) else decide (mismLo hrY > 0)) = false :=
            Bool.eq_false_iff.mpr hsign_ok
          simp [hf] at hok
    | cons next tail =>
      unfold verifyBracketCells at hok
      dsimp only at hok
      by_cases hbad : ((cell.tickRight ≤ x) || (cell.tickRight - x > 512)) = true
      · simp [hbad] at hok
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
      have hxy : x < cell.tickRight := by omega
      cases hhrY_ev : evalHexRow segs b basePlanes activePlanes cell.tickRight cell.rightHexWits with
      | none => simp [hhrY_ev] at hok
      | some hrY =>
        simp only [hhrY_ev, Bool.and_eq_true] at hok
        rcases hok with ⟨hcellOk, hrestOk⟩
        have hhrY := evalHexRow_sound hK hK_box hsys hb hbase hact cell.tickRight cell.rightHexWits hhrY_ev
        rcases ih cell.tickRight hrY hhrY hrestOk with ⟨yEnd, hyEnd, hendSign, hcoverRest⟩
        refine ⟨yEnd, lt_trans hxy hyEnd, hendSign, fun τ hτ hmis => ?_⟩
        by_cases hleft : τ ≤ (cell.tickRight : ℝ) / 32768
        · cases hkind : cell.kind with
          | noRoot =>
            rw [hkind] at hcellOk
            exact False.elim (mismatch_noRoot_sound hK hK_ball hxy (htol_bound x cell.tickRight)
              ⟨hhrX.2.1, hhrX.2.2⟩ ⟨hhrY.2.1, hhrY.2.2⟩ hcellOk ⟨hτ.1, hleft⟩ hmis)
          | placed mode sccs =>
            rw [hkind] at hcellOk
            dsimp only at hcellOk
            set jf := modeSpec mode
            let j := jf.1; let flipNeg := jf.2
            let j2 := if flipNeg then j - 2 else j + 2
            let j4 := if flipNeg then j - 4 else j + 4
            have hsub := verifyCellSides_sound hK hK_ball hK_box hsys hb hbase hact hxy
              (htol_bound x cell.tickRight) j flipNeg
              ⟨(hhrX.1 j).1, (hhrX.1 j).2, (hhrX.1 j2).1, (hhrX.1 j2).2, (hhrX.1 j4).1, (hhrX.1 j4).2⟩
              ⟨(hhrY.1 j).1, (hhrY.1 j).2, (hhrY.1 j2).1, (hhrY.1 j2).2, (hhrY.1 j4).1, (hhrY.1 j4).2⟩
              ⟨hτ.1, hleft⟩ hmis stagePlanes sideTable hvalid sccs hcellOk
            exact ⟨_, isConstantWidthOne_placementMotion hK _ _ _ _, placementMotion_centered_hexNorm hK hmis j flipNeg, hsub⟩
        · push Not at hleft
          exact hcoverRest τ ⟨hleft.le, hτ.2⟩ hmis

/-- **Master Soundness Theorem for `verifyPlacementLeaf`**:
For any constant-width-`1` body `K` inscribed in the regular hexagon (`∀ m, supportFun K (hexNorm m) = 1/2`),
any leaf placement certificate accepted by `verifyPlacementLeaf` produces a planar rigid motion `M`
such that `M '' K` remains inscribed in the regular hexagon and satisfies every rational half-plane
in `stagePlanes`. -/
theorem verifyPlacementLeaf_sound
    {segs : Fin 8 → SegSpec} {K : Set Plane} (hK : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {b : Box5} (hb : InBox5 σ b)
    {basePlanes activePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (stagePlanes : List RatHalfPlane) (sideTable : List SideChoices)
    (hvalid : List.Forall₂ ValidSideChoices stagePlanes sideTable)
    (cert : PlacementCert)
    (hok : verifyPlacementLeaf segs sideTable basePlanes b activePlanes cert = true) :
    ∃ M : Plane ≃ᵢ Plane,
      IsConstantWidthOne (M '' K) ∧
      (∀ m : Fin 6, supportFun (M '' K) (hexNorm m) = 1 / 2) ∧
      M '' K ⊆ polyOfHalfPlanes stagePlanes := by
  have hhex_le : ∀ m : Fin 6, supportFun K (hexNorm m) ≤ 1 / 2 := fun m => (hhex m).le
  have hK_ball : ∀ p ∈ K, ‖p‖ ≤ 1 / Real.sqrt 3 :=
    fun p hp => (norm_le_inv_sqrt_three_of_inHexagon hK.isCompact hhex_le hp).1
  have hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1 :=
    fun p hp => (norm_le_inv_sqrt_three_of_inHexagon hK.isCompact hhex_le hp).2
  cases cert with
  | fixed mode sideWits =>
    unfold verifyPlacementLeaf at hok
    dsimp only at hok
    set jf := modeSpec mode
    let j := jf.1; let flipNeg := jf.2
    let M := placementMotion 0 j flipNeg 0
    have hrot0 : ∀ v : Plane, rotTurnDir (-(0 : ℝ)) v = v := by
      intro v; apply mkPt_ext <;> dsimp [rotTurnDir, adjointDir, turnCos, turnSin] <;> norm_num
    have hhex_M : ∀ m : Fin 6, supportFun (M '' K) (hexNorm m) = 1 / 2 := by
      intro m; dsimp [M]
      rw [supportFun_image_placementMotion hK.nonempty hK.isCompact, hrot0, baseModeDir_hexNorm,
        inner_zero_left, add_zero]
      exact hhex _
    have hCW_M : IsConstantWidthOne (M '' K) := by
      unfold M placementMotion; dsimp only; exact hK.image_planarRigidMotion _ _ _ _ _
    refine ⟨M, hCW_M, hhex_M, ?_⟩
    induction hvalid generalizing sideWits with
    | nil => intro p _ h hh; simp at hh
    | cons hsc hrest ih =>
      rename_i h_plane sc planes_tail scs_tail
      cases sideWits with
      | nil => unfold verifyFixedSides at hok; simp at hok
      | cons wit wits_tail =>
        unfold verifyFixedSides at hok
        dsimp only [j, flipNeg, jf] at hok ⊢
        cases huv : evalSupportUpper segs b basePlanes activePlanes
          (rotBaseModeVec sc.ch0.qx19 sc.ch0.qy19 0 (modeSpec mode).1 (modeSpec mode).2).1
          (rotBaseModeVec sc.ch0.qx19 sc.ch0.qy19 0 (modeSpec mode).1 (modeSpec mode).2).2 wit with
        | none => simp [huv] at hok
        | some uVal =>
          simp only [huv, Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨hu_le, htailOk⟩
          have htail := ih wits_tail htailOk
          rcases hsc 0 with ⟨q, β, hq_norm, hqx19, hqy19, _, _, _, _, _, _, hoff, hq_imp⟩
          rcases rotBaseModeVec_approx hq_norm hqx19 hqy19 0 j flipNeg with ⟨hn0, hvx0, hvy0⟩
          have hsup := evalSupportUpper_sound hK.nonempty hK.isCompact hK.diam_le_one hK_box
            hsys hb hbase hact hn0 hvx0 hvy0 wit huv
          have hMq : supportFun (M '' K) q ≤ β := by
            dsimp [M]
            rw [supportFun_image_placementMotion hK.nonempty hK.isCompact, inner_zero_left, add_zero]
            have hsup' : (gridS : ℝ) * supportFun K (rotTurnDir (-(0 : ℝ)) (baseModeDir j flipNeg q)) ≤ (uVal : ℝ) := by
              simpa using hsup
            have huR : (uVal : ℝ) ≤ (sc.ch0.offLo : ℝ) := by exact_mod_cast hu_le
            have : (gridS : ℝ) * supportFun K (rotTurnDir (-(0 : ℝ)) (baseModeDir j flipNeg q)) ≤ (gridS : ℝ) * β :=
              le_trans hsup' (le_trans huR hoff)
            exact le_of_mul_le_mul_left this gridS_real_pos
          have hhead := hq_imp (M '' K) hCW_M.nonempty hCW_M.isCompact hhex_M hMq
          intro p hp h hh
          simp only [List.mem_cons] at hh
          rcases hh with rfl | hin
          · exact hhead p hp
          · exact htail hp h hin
  | bracket tickStart startPos startHexWits cells =>
    unfold verifyPlacementLeaf at hok
    cases hhrS_ev : evalHexRow segs b basePlanes activePlanes tickStart startHexWits with
    | none => simp [hhrS_ev] at hok
    | some hrStart =>
      simp only [hhrS_ev, Bool.and_eq_true] at hok
      rcases hok with ⟨hstartSign, hcellsOk⟩
      have hhrS := evalHexRow_sound hK hK_box hsys hb hbase hact tickStart startHexWits hhrS_ev
      rcases verifyBracketCells_cover_and_endSign hK hK_ball hK_box hsys hb hbase hact
        stagePlanes hvalid startPos tickStart hrStart hhrS cells hcellsOk
        with ⟨yEnd, hxyEnd, hendSign, hcover⟩
      set τa : ℝ := (tickStart : ℝ) / 32768
      set τb : ℝ := (yEnd : ℝ) / 32768
      have hτab : τa ≤ τb := (div_le_div_iff_of_pos_right (by norm_num)).mpr (by exact_mod_cast hxyEnd.le)
      have hcont : ContinuousOn (mismatchReal K) (Icc τa τb) := (continuous_mismatchReal hK).continuousOn
      have hex_root : ∃ τ ∈ Icc τa τb, mismatchReal K τ = 0 := by
        cases startPos
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hstartSign hendSign
          have ha_neg : mismatchReal K τa < 0 := by
            have hneg : (mismHi hrStart : ℝ) < 0 := by exact_mod_cast hstartSign
            have : (gridS : ℝ) * mismatchReal K τa < 0 := lt_of_le_of_lt hhrS.2.2 hneg
            nlinarith [gridS_real_pos]
          have h0_mem : (0 : ℝ) ∈ Icc (mismatchReal K τa) (mismatchReal K τb) := ⟨ha_neg.le, hendSign.le⟩
          exact intermediate_value_Icc hτab hcont h0_mem
        · simp only [↓reduceIte, decide_eq_true_eq] at hstartSign hendSign
          have ha_pos : 0 < mismatchReal K τa := by
            have hpos : (0 : ℝ) < (mismLo hrStart : ℝ) := by exact_mod_cast hstartSign
            have : (0 : ℝ) < (gridS : ℝ) * mismatchReal K τa := lt_of_lt_of_le hpos hhrS.2.1
            exact (mul_pos_iff_of_pos_left gridS_real_pos).mp this
          have h0_mem : (0 : ℝ) ∈ Icc (mismatchReal K τb) (mismatchReal K τa) := ⟨hendSign.le, ha_pos.le⟩
          exact intermediate_value_Icc' hτab hcont h0_mem
      rcases hex_root with ⟨τ, hτ_mem, hmis0⟩
      exact hcover τ hτ_mem hmis0

end TruthMines.LebesgueUniversalCovering
