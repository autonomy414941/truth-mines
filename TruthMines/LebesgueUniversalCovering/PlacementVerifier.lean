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

end TruthMines.LebesgueUniversalCovering
