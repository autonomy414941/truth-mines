/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Results.YangMills4DStationaryGap.Basic
public import TruthMines.Results.YangMills4DStationaryGap.WeitzenbockKato

/-!
# Fundamental Shift Commutator Weitzenböck Identity and Exact-Jacobi `2/3` Kato Projection on `ℤ⁴`

Establishes for any finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴`:
1. Fundamental signed parallel-shift operators `signedLinkSUN U x a` (`a ∈ Bool × Fin 4`),
   plaquette commutators `commMat U x a b`, covariant differences `jacMat U x c a b`, and the
   **zero-Bianchi-defect Jacobi identity** `jacMat_jacobi_eq_zero`;
2. Exact link-divergence stationarity identity `divMat_eq_two_linkDefectSum_smul` from
   `sum_star_one_sub_plaquette_eq_scalar`;
3. Site curvature density `siteH2 U x` (`∑'_x siteH2 U x = 2 * wilsonDefectActionZ4 U`), site
   Dirichlet energy `siteD U x`, and the **site-weighted fundamental Weitzenböck inequality**
   `site_weighted_weitzenbock_le` (valid for arbitrary nonnegative finitely supported site weights)
   together with its unweighted `R_lat → ∞` global bound `tsum_siteD_le`;
4. Fundamental opposite-end product rule and `(2 + M) / 3` quaternion Kato projection (`siteA`,
   `siteB`, `siteDStar`) establishing `siteH2_shift_sub_eq`, `sum_siteA_sq_le`,
   `sum_siteA_add_siteB_sq_le`, and `sum_siteH_diff_sq_le`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-! ### 1. Signed Directions, Fundamental Shifts, Commutators, and Exact Jacobi -/

/-- The 8 signed lattice directions `(±, μ)` on `ℤ⁴` (`true = +e_μ`, `false = -e_μ`). -/
abbrev SignedDir : Type := Bool × Fin 4

/-- Opposite signed direction `-a`. -/
def negDir (a : SignedDir) : SignedDir := (!a.1, a.2)

@[simp] theorem negDir_negDir (a : SignedDir) : negDir (negDir a) = a := by
  rcases a with ⟨b, μ⟩; cases b <;> rfl

def negDirEquiv : SignedDir ≃ SignedDir where
  toFun := negDir
  invFun := negDir
  left_inv := negDir_negDir
  right_inv := negDir_negDir

/-- Unit lattice step `x + a` on `ℤ⁴`. -/
def stepSiteZ4 (x : SiteZ4) (a : SignedDir) : SiteZ4 :=
  if a.1 then shiftSiteZ4 x a.2 else unShiftSiteZ4 x a.2

@[simp] theorem stepSiteZ4_negDir (x : SiteZ4) (a : SignedDir) :
    stepSiteZ4 (stepSiteZ4 x a) (negDir a) = x := by
  rcases a with ⟨b, μ⟩
  cases b <;> simp [stepSiteZ4, negDir]

theorem stepSiteZ4_comm (x : SiteZ4) (a b : SignedDir) :
    stepSiteZ4 (stepSiteZ4 x a) b = stepSiteZ4 (stepSiteZ4 x b) a := by
  rcases a with ⟨sa, μ⟩
  rcases b with ⟨sb, ν⟩
  by_cases h : μ = ν
  · subst h
    cases sa <;> cases sb <;> simp [stepSiteZ4]
  · cases sa <;> cases sb <;>
      simp [stepSiteZ4, shiftSiteZ4, unShiftSiteZ4, Function.update_of_ne h,
        Function.update_of_ne (Ne.symm h), Function.update_comm (Ne.symm h)]

def stepSiteEquiv (a : SignedDir) : SiteZ4 ≃ SiteZ4 where
  toFun x := stepSiteZ4 x a
  invFun x := stepSiteZ4 x (negDir a)
  left_inv x := stepSiteZ4_negDir x a
  right_inv x := by
    have h := stepSiteZ4_negDir x (negDir a)
    simpa using h

/-- Parallel-transport `SUN 2` group element `T_a(x)` along signed direction `a` from `x` to `x + a`. -/
def signedLinkSUN {N : ℕ} (U : LinkField (SUN N)) (x : SiteZ4) (a : SignedDir) : SUN N :=
  if a.1 then U (x, a.2) else (U (unShiftSiteZ4 x a.2, a.2))⁻¹

@[simp] theorem signedLinkSUN_negDir {N : ℕ} (U : LinkField (SUN N)) (x : SiteZ4) (a : SignedDir) :
    signedLinkSUN U (stepSiteZ4 x a) (negDir a) = (signedLinkSUN U x a)⁻¹ := by
  rcases a with ⟨b, μ⟩
  cases b <;> simp [signedLinkSUN, stepSiteZ4, negDir]

theorem signedLink_mul_negDir_mat (U : LinkField (SUN 2)) (x : SiteZ4) (a : SignedDir) :
    (signedLinkSUN U x a).1 * (signedLinkSUN U (stepSiteZ4 x a) (negDir a)).1 = 1 := by
  rw [signedLinkSUN_negDir]
  exact congrArg Subtype.val (mul_inv_cancel (signedLinkSUN U x a))

theorem negDir_mul_signedLink_mat (U : LinkField (SUN 2)) (x : SiteZ4) (a : SignedDir) :
    (signedLinkSUN U (stepSiteZ4 x a) (negDir a)).1 * (signedLinkSUN U x a).1 = 1 := by
  rw [signedLinkSUN_negDir]
  exact congrArg Subtype.val (inv_mul_cancel (signedLinkSUN U x a))

/-- Fundamental shift commutator matrix `c_{ab}(x) = T_a(x) T_b(x + a) - T_b(x) T_a(x + b) ∈ M₂(ℂ)`. -/
def commMat (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  (signedLinkSUN U x a).1 * (signedLinkSUN U (stepSiteZ4 x a) b).1 -
    (signedLinkSUN U x b).1 * (signedLinkSUN U (stepSiteZ4 x b) a).1

theorem commMat_swap (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) :
    commMat U x b a = -commMat U x a b := by
  unfold commMat; abel

theorem commMat_eq_zero_of_axis_eq (U : LinkField (SUN 2)) (x : SiteZ4) {a b : SignedDir}
    (h : a.2 = b.2) : commMat U x a b = 0 := by
  rcases a with ⟨sa, μ⟩
  rcases b with ⟨sb, ν⟩
  dsimp only at h
  subst h
  cases sa <;> cases sb
  · unfold commMat; abel
  · change (signedLinkSUN U x (false, μ)).1 *
        (signedLinkSUN U (stepSiteZ4 x (false, μ)) (true, μ)).1 -
      (signedLinkSUN U x (true, μ)).1 *
        (signedLinkSUN U (stepSiteZ4 x (true, μ)) (false, μ)).1 = 0
    have h1 := signedLink_mul_negDir_mat U x (false, μ)
    have h2 := signedLink_mul_negDir_mat U x (true, μ)
    simp only [negDir, Bool.not_false, Bool.not_true] at h1 h2
    rw [h1, h2, sub_self]
  · change (signedLinkSUN U x (true, μ)).1 *
        (signedLinkSUN U (stepSiteZ4 x (true, μ)) (false, μ)).1 -
      (signedLinkSUN U x (false, μ)).1 *
        (signedLinkSUN U (stepSiteZ4 x (false, μ)) (true, μ)).1 = 0
    have h1 := signedLink_mul_negDir_mat U x (true, μ)
    have h2 := signedLink_mul_negDir_mat U x (false, μ)
    simp only [negDir, Bool.not_false, Bool.not_true] at h1 h2
    rw [h1, h2, sub_self]
  · unfold commMat; abel

/-- Oriented plaquette holonomy `P_{ab}(x) = T_a(x) T_b(x+a) T_a(x+b)⁻¹ T_b(x)⁻¹ ∈ SUN 2` rooted at `x`. -/
def signedPlaquetteSUN (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) : SUN 2 :=
  signedLinkSUN U x a * signedLinkSUN U (stepSiteZ4 x a) b *
    (signedLinkSUN U (stepSiteZ4 x b) a)⁻¹ * (signedLinkSUN U x b)⁻¹

theorem commMat_eq_plaquette_sub_one_mul (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) :
    commMat U x a b =
      ((signedPlaquetteSUN U x a b).1 - 1) *
        ((signedLinkSUN U x b) * (signedLinkSUN U (stepSiteZ4 x b) a)).1 := by
  unfold commMat signedPlaquetteSUN
  have h1 : ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹ * (signedLinkSUN U x b)⁻¹ *
      (signedLinkSUN U x b * signedLinkSUN U (stepSiteZ4 x b) a)).1 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹ * (signedLinkSUN U x b)⁻¹ *
      (signedLinkSUN U x b * signedLinkSUN U (stepSiteZ4 x b) a)).1 = (1 : SUN 2).1
    congr 1; group
  calc (signedLinkSUN U x a).1 * (signedLinkSUN U (stepSiteZ4 x a) b).1 -
          (signedLinkSUN U x b).1 * (signedLinkSUN U (stepSiteZ4 x b) a).1
      = (signedLinkSUN U x a).1 * (signedLinkSUN U (stepSiteZ4 x a) b).1 *
          ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹ * (signedLinkSUN U x b)⁻¹ *
            (signedLinkSUN U x b * signedLinkSUN U (stepSiteZ4 x b) a)).1 -
          1 * ((signedLinkSUN U x b) * (signedLinkSUN U (stepSiteZ4 x b) a)).1 := by
        rw [h1, Matrix.mul_one, Matrix.one_mul]; rfl
    _ = ((signedLinkSUN U x a * signedLinkSUN U (stepSiteZ4 x a) b *
          (signedLinkSUN U (stepSiteZ4 x b) a)⁻¹ * (signedLinkSUN U x b)⁻¹).1 - 1) *
          ((signedLinkSUN U x b) * (signedLinkSUN U (stepSiteZ4 x b) a)).1 := by
        rw [Matrix.sub_mul]
        congr 1
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]

theorem quatMatNormSq_commMat_eq (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) :
    quatMatNormSq (commMat U x a b) = 2 * (1 - su2Re (signedPlaquetteSUN U x a b)) := by
  rw [commMat_eq_plaquette_sub_one_mul]
  unfold quatMatNormSq
  rw [quatMatInner_mul_right_unitary]
  change quatMatNormSq ((signedPlaquetteSUN U x a b).1 - (1 : SUN 2).1) = _
  rw [quatMatNormSq_sub_unitary]
  simp

theorem quatMatNormSq_commMat_step_left (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) :
    quatMatNormSq (commMat U (stepSiteZ4 x a) (negDir a) b) = quatMatNormSq (commMat U x a b) := by
  have hrel : commMat U (stepSiteZ4 x a) (negDir a) b =
      -((signedLinkSUN U x a)⁻¹).1 * commMat U x a b *
        ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1 := by
    unfold commMat
    have hneg_a : (signedLinkSUN U (stepSiteZ4 x a) (negDir a)).1 = ((signedLinkSUN U x a)⁻¹).1 := by
      rw [signedLinkSUN_negDir]
    have hstep_a : stepSiteZ4 (stepSiteZ4 x a) (negDir a) = x := stepSiteZ4_negDir x a
    have hstep_ab : stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) (negDir a) =
        stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x b) a) (negDir a) := by
      rw [stepSiteZ4_comm x a b]
    have hneg_ab : (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (negDir a)).1 =
        ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1 := by
      rw [stepSiteZ4_comm x a b, signedLinkSUN_negDir]
    rw [hneg_a, hstep_a, hneg_ab]
    have hL : ((signedLinkSUN U x a)⁻¹).1 * (signedLinkSUN U x a).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (signedLinkSUN U x a))
    have hR : (signedLinkSUN U (stepSiteZ4 x b) a).1 *
        ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (signedLinkSUN U (stepSiteZ4 x b) a))
    calc ((signedLinkSUN U x a)⁻¹).1 * (signedLinkSUN U x b).1 -
            (signedLinkSUN U (stepSiteZ4 x a) b).1 * ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1
        = ((signedLinkSUN U x a)⁻¹).1 * (signedLinkSUN U x b).1 *
            ((signedLinkSUN U (stepSiteZ4 x b) a).1 * ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1) -
          (((signedLinkSUN U x a)⁻¹).1 * (signedLinkSUN U x a).1) *
            (signedLinkSUN U (stepSiteZ4 x a) b).1 * ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1 := by
          rw [hR, hL, Matrix.mul_one, Matrix.one_mul]
      _ = -((signedLinkSUN U x a)⁻¹).1 *
            ((signedLinkSUN U x a).1 * (signedLinkSUN U (stepSiteZ4 x a) b).1 -
              (signedLinkSUN U x b).1 * (signedLinkSUN U (stepSiteZ4 x b) a).1) *
            ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1 := by
          noncomm_ring
  rw [hrel]
  have hneg : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, quatMatNormSq (-M) = quatMatNormSq M := by
    intro M; unfold quatMatNormSq quatMatInner; simp
  have hrew : -((signedLinkSUN U x a)⁻¹).1 * commMat U x a b *
      ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1 =
      -(((signedLinkSUN U x a)⁻¹).1 * commMat U x a b *
        ((signedLinkSUN U (stepSiteZ4 x b) a)⁻¹).1) := by noncomm_ring
  rw [hrew, hneg]
  unfold quatMatNormSq
  rw [quatMatInner_mul_right_unitary, quatMatInner_mul_left_unitary]

/-- Covariant shift commutator `J_{c; ab}(x) = ([T_c, C_{ab}])(x) = T_c(x) c_{ab}(x+c) - c_{ab}(x) T_c(x+a+b)`. -/
def jacMat (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  (signedLinkSUN U x c).1 * commMat U (stepSiteZ4 x c) a b -
    commMat U x a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) c).1

/-- **Zero-Bianchi-Defect Fundamental Jacobi Identity**:
`J_{c; ab}(x) + J_{a; bc}(x) + J_{b; ca}(x) = 0` identically for all `x ∈ ℤ⁴` and all signed
directions `a, b, c`. -/
theorem jacMat_jacobi_eq_zero (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) :
    jacMat U x c a b + jacMat U x a b c + jacMat U x b c a = 0 := by
  unfold jacMat commMat
  have h_ca : stepSiteZ4 (stepSiteZ4 x c) a = stepSiteZ4 (stepSiteZ4 x a) c := stepSiteZ4_comm x c a
  have h_cb : stepSiteZ4 (stepSiteZ4 x c) b = stepSiteZ4 (stepSiteZ4 x b) c := stepSiteZ4_comm x c b
  have h_ba : stepSiteZ4 (stepSiteZ4 x b) a = stepSiteZ4 (stepSiteZ4 x a) b := stepSiteZ4_comm x b a
  simp only [h_ca, h_cb, h_ba]
  noncomm_ring

theorem jacMat_swap (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) :
    jacMat U x c b a = -jacMat U x c a b := by
  unfold jacMat
  rw [commMat_swap U (stepSiteZ4 x c) b a, commMat_swap U x b a, stepSiteZ4_comm x b a]
  noncomm_ring

theorem quatMatNormSq_jacMat_negDir (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) :
    quatMatNormSq (jacMat U x (negDir c) a b) =
      quatMatNormSq (jacMat U (stepSiteZ4 x (negDir c)) c a b) := by
  let y := stepSiteZ4 x (negDir c)
  have hy : stepSiteZ4 y c = x := by
    dsimp [y]
    have h := stepSiteZ4_negDir x (negDir c)
    rwa [negDir_negDir] at h
  have hrel : jacMat U x (negDir c) a b =
      -((signedLinkSUN U y c)⁻¹).1 * jacMat U y c a b *
        ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1 := by
    unfold jacMat
    have hyc : (signedLinkSUN U x (negDir c)).1 = ((signedLinkSUN U y c)⁻¹).1 := by
      rw [← hy, signedLinkSUN_negDir]
    have hyab : stepSiteZ4 (stepSiteZ4 x a) b =
        stepSiteZ4 (stepSiteZ4 (stepSiteZ4 y a) b) c := by
      rw [← hy, stepSiteZ4_comm y c a, stepSiteZ4_comm (stepSiteZ4 y a) c b]
    have hyabc : (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (negDir c)).1 =
        ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1 := by
      rw [hyab, signedLinkSUN_negDir]
    have hxy : stepSiteZ4 x (negDir c) = y := rfl
    rw [hyc, hyabc, hxy]
    conv_lhs => rw [← hy]
    have hL : ((signedLinkSUN U y c)⁻¹).1 * (signedLinkSUN U y c).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (signedLinkSUN U y c))
    have hR : (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c).1 *
        ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c))
    calc ((signedLinkSUN U y c)⁻¹).1 * commMat U y a b -
            commMat U (stepSiteZ4 y c) a b *
              ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1
        = ((signedLinkSUN U y c)⁻¹).1 * commMat U y a b *
            ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c).1 *
              ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1) -
          (((signedLinkSUN U y c)⁻¹).1 * (signedLinkSUN U y c).1) *
            commMat U (stepSiteZ4 y c) a b *
              ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1 := by
          rw [hR, hL, Matrix.mul_one, Matrix.one_mul]
      _ = -((signedLinkSUN U y c)⁻¹).1 *
            ((signedLinkSUN U y c).1 * commMat U (stepSiteZ4 y c) a b -
              commMat U y a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c).1) *
            ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1 := by
          noncomm_ring
  rw [hrel]
  have hrew : -((signedLinkSUN U y c)⁻¹).1 * jacMat U y c a b *
      ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1 =
      -(((signedLinkSUN U y c)⁻¹).1 * jacMat U y c a b *
        ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 y a) b) c)⁻¹).1) := by noncomm_ring
  have hneg : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, quatMatNormSq (-M) = quatMatNormSq M := by
    intro M; unfold quatMatNormSq quatMatInner; simp
  rw [hrew, hneg]
  unfold quatMatNormSq
  rw [quatMatInner_mul_right_unitary, quatMatInner_mul_left_unitary]

/-! ### 2. Link Stationarity Divergence and Exact Operator Weitzenböck Identity -/

/-- Sum of the 6 plaquette defects incident to directed link `(x, b)` on `ℤ⁴`. -/
noncomputable def linkDefectSum (U : LinkField (SUN 2)) (x : SiteZ4) (b : SignedDir) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : SignedDir, quatMatNormSq (commMat U x d b)

theorem linkDefectSum_nonneg (U : LinkField (SUN 2)) (x : SiteZ4) (b : SignedDir) :
    0 ≤ linkDefectSum U x b := by
  unfold linkDefectSum
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ => quatMatNormSq_nonneg _)

/-- Covariant shift divergence `(E_b)(x) = ∑_{c ∈ SignedDir} ([T_{-c}, C_{cb}])(x)`. -/
def divMat (U : LinkField (SUN 2)) (x : SiteZ4) (b : SignedDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ c : SignedDir, jacMat U x (negDir c) c b

private theorem signedPlaquetteSUN_axis_eq (U : LinkField (SUN 2)) (x : SiteZ4)
    {d b : SignedDir} (h : d.2 = b.2) :
    signedPlaquetteSUN U x d b = 1 := by
  rcases d with ⟨sd, μ⟩
  rcases b with ⟨sb, ν⟩
  dsimp only at h
  subst h
  cases sd <;> cases sb
  · unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]; group
  · unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, unShiftSiteZ4_shiftSiteZ4]; group
  · unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, unShiftSiteZ4_shiftSiteZ4]; group
  · unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4; dsimp only
    simp only [↓reduceIte]; group

private theorem shift_unShift_comm_site (x : SiteZ4) (μ ν : Fin 4) :
    unShiftSiteZ4 (shiftSiteZ4 x μ) ν = shiftSiteZ4 (unShiftSiteZ4 x ν) μ := by
  by_cases h : μ = ν
  · subst h; simp
  · unfold shiftSiteZ4 unShiftSiteZ4
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    exact Function.update_comm h _ _ x

private theorem unShift_unShift_comm_site (x : SiteZ4) (μ ν : Fin 4) :
    unShiftSiteZ4 (unShiftSiteZ4 x μ) ν = unShiftSiteZ4 (unShiftSiteZ4 x ν) μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · unfold unShiftSiteZ4
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    exact Function.update_comm h _ _ x

private theorem signedPlaquetteSUN_true_true (U : LinkField (SUN 2)) (x : SiteZ4) (ν μ₀ : Fin 4) :
    signedPlaquetteSUN U x (true, ν) (true, μ₀) = (orientedPlaquetteZ4 U x μ₀ ν)⁻¹ := by
  unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4 orientedPlaquetteZ4
  dsimp only
  simp only [↓reduceIte]
  group

private theorem signedPlaquetteSUN_false_true (U : LinkField (SUN 2)) (x : SiteZ4) (ν μ₀ : Fin 4) :
    signedPlaquetteSUN U x (false, ν) (true, μ₀) = (backwardPlaquetteZ4 U x μ₀ ν)⁻¹ := by
  unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4 backwardPlaquetteZ4
  dsimp only
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [shift_unShift_comm_site x μ₀ ν]
  group

private theorem signedPlaquetteSUN_true_false (U : LinkField (SUN 2)) (x : SiteZ4) (ν μ₀ : Fin 4) :
    let y := unShiftSiteZ4 x μ₀
    signedPlaquetteSUN U x (true, ν) (false, μ₀) =
      (U (y, μ₀))⁻¹ * orientedPlaquetteZ4 U y μ₀ ν * U (y, μ₀) := by
  dsimp only
  unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4 orientedPlaquetteZ4
  dsimp only
  simp only [↓reduceIte, Bool.false_eq_true, shiftSiteZ4_unShiftSiteZ4]
  rw [shift_unShift_comm_site x ν μ₀]
  group

private theorem signedPlaquetteSUN_false_false (U : LinkField (SUN 2)) (x : SiteZ4) (ν μ₀ : Fin 4) :
    let y := unShiftSiteZ4 x μ₀
    signedPlaquetteSUN U x (false, ν) (false, μ₀) =
      (U (y, μ₀))⁻¹ * backwardPlaquetteZ4 U y μ₀ ν * U (y, μ₀) := by
  dsimp only
  unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4 backwardPlaquetteZ4
  dsimp only
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [unShift_unShift_comm_site x ν μ₀,
      ← shift_unShift_comm_site (unShiftSiteZ4 x μ₀) μ₀ ν,
      shiftSiteZ4_unShiftSiteZ4]
  group

private theorem divMat_mul_inv_eq (U : LinkField (SUN 2)) (x : SiteZ4) (b : SignedDir) :
    divMat U x b * ((signedLinkSUN U x b)⁻¹).1 =
      ∑ d : SignedDir, (2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x d b).1) := by
  unfold divMat
  rw [Finset.sum_mul]
  have hterm : ∀ c : SignedDir,
      jacMat U x (negDir c) c b * ((signedLinkSUN U x b)⁻¹).1 =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x (negDir c) b).1) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x c b).1) := by
    intro c
    unfold jacMat commMat signedPlaquetteSUN
    have hstep1 : stepSiteZ4 (stepSiteZ4 x (negDir c)) c = x := by
      have h := stepSiteZ4_negDir x (negDir c)
      rwa [negDir_negDir] at h
    have h1 : (signedLinkSUN U x (negDir c)).1 *
        (signedLinkSUN U (stepSiteZ4 x (negDir c)) c).1 = 1 := by
      have h := signedLink_mul_negDir_mat U x (negDir c)
      rwa [negDir_negDir] at h
    have h2 : (signedLinkSUN U (stepSiteZ4 x b) c).1 *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x c) b) (negDir c)).1 = 1 := by
      rw [stepSiteZ4_comm x c b]
      exact signedLink_mul_negDir_mat U (stepSiteZ4 x b) c
    have h3 : (signedLinkSUN U x b).1 * ((signedLinkSUN U x b)⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (signedLinkSUN U x b))
    have h4 : (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x c) b) (negDir c)).1 =
        ((signedLinkSUN U (stepSiteZ4 x b) c)⁻¹).1 := by
      rw [stepSiteZ4_comm x c b, signedLinkSUN_negDir]
    have h5 : (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x (negDir c)) b) c).1 =
        ((signedLinkSUN U (stepSiteZ4 x b) (negDir c))⁻¹).1 := by
      rw [stepSiteZ4_comm x (negDir c) b]
      have h := signedLinkSUN_negDir U (stepSiteZ4 x b) (negDir c)
      rw [negDir_negDir] at h
      exact congrArg Subtype.val h
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
    rw [hstep1]
    simp only [Submonoid.coe_mul]
    have ha : (signedLinkSUN U x (negDir c)).1 *
        ((signedLinkSUN U (stepSiteZ4 x (negDir c)) c).1 * (signedLinkSUN U x b).1) *
        ((signedLinkSUN U x b)⁻¹).1 = 1 := by
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul, h3]
    have hb : (signedLinkSUN U x b).1 * (signedLinkSUN U (stepSiteZ4 x b) c).1 *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x c) b) (negDir c)).1 *
        ((signedLinkSUN U x b)⁻¹).1 = 1 := by
      rw [Matrix.mul_assoc (signedLinkSUN U x b).1, h2, Matrix.mul_one, h3]
    rw [ha, hb, h4, h5]
    noncomm_ring
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib]
  have hreidx : (∑ c : SignedDir,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x (negDir c) b).1)) =
      ∑ d : SignedDir, ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x d b).1) :=
    Equiv.sum_comp negDirEquiv (fun d => (1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x d b).1)
  rw [hreidx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ext i j; simp; ring

/-- **Exact Fundamental Shift Link-Divergence Identity at Stationarity**:
Whenever `IsStationaryWilsonZ4 U`, `divMat U x b = (2 * linkDefectSum U x b) • T_b(x)` at every
site `x ∈ ℤ⁴` and signed direction `b`. -/
theorem divMat_eq_two_linkDefectSum_smul {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) (x : SiteZ4) (b : SignedDir) :
    divMat U x b = ((2 * linkDefectSum U x b : ℝ) : ℂ) • (signedLinkSUN U x b).1 := by
  have hsum_d :
      ∑ d : SignedDir, ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x d b).1) =
        ((linkDefectSum U x b : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsplit : ∀ f : SignedDir → Matrix (Fin 2) (Fin 2) ℂ,
        (∑ d : SignedDir, f d) =
          f (true, b.2) + f (false, b.2) +
            ∑ ν ∈ Finset.univ.erase b.2, (f (true, ν) + f (false, ν)) := by
      intro f
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase Finset.univ (fun ν : Fin 4 => f (true, ν) + f (false, ν))
        (Finset.mem_univ b.2)]
    have hsplit_r : ∀ g : SignedDir → ℝ,
        (∑ d : SignedDir, g d) =
          g (true, b.2) + g (false, b.2) +
            ∑ ν ∈ Finset.univ.erase b.2, (g (true, ν) + g (false, ν)) := by
      intro g
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase Finset.univ (fun ν : Fin 4 => g (true, ν) + g (false, ν))
        (Finset.mem_univ b.2)]
    have hlink : linkDefectSum U x b =
        ∑ ν ∈ Finset.univ.erase b.2,
          ((1 - su2Re (signedPlaquetteSUN U x (true, ν) b)) +
            (1 - su2Re (signedPlaquetteSUN U x (false, ν) b))) := by
      unfold linkDefectSum
      simp_rw [quatMatNormSq_commMat_eq, ← Finset.mul_sum]
      have hmul : (1 / 2 : ℝ) * (2 * ∑ i : SignedDir, (1 - su2Re (signedPlaquetteSUN U x i b))) =
          ∑ i : SignedDir, (1 - su2Re (signedPlaquetteSUN U x i b)) := by ring
      rw [hmul, hsplit_r]
      have hz1 : signedPlaquetteSUN U x (true, b.2) b = 1 := signedPlaquetteSUN_axis_eq U x rfl
      have hz2 : signedPlaquetteSUN U x (false, b.2) b = 1 := signedPlaquetteSUN_axis_eq U x rfl
      have hre1 : su2Re (1 : SUN 2) = 1 := by unfold su2Re; change (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re / 2 = 1; simp
      rw [hz1, hz2, hre1]
      ring
    rw [hsplit, hlink]
    have hz1 : signedPlaquetteSUN U x (true, b.2) b = 1 := signedPlaquetteSUN_axis_eq U x rfl
    have hz2 : signedPlaquetteSUN U x (false, b.2) b = 1 := signedPlaquetteSUN_axis_eq U x rfl
    rw [hz1, hz2]
    change (1 - (1 : Matrix (Fin 2) (Fin 2) ℂ)) + (1 - 1) + _ = _
    simp only [sub_self, add_zero, zero_add]
    rcases b with ⟨sb, μ₀⟩
    cases sb
    · -- sb = false
      let y := unShiftSiteZ4 x μ₀
      have htf : ∀ ν ∈ Finset.univ.erase μ₀,
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x (true, ν) (false, μ₀)).1) +
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x (false, ν) (false, μ₀)).1) =
          ((U (y, μ₀))⁻¹).1 *
            (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (orientedPlaquetteZ4 U y μ₀ ν).1) +
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (backwardPlaquetteZ4 U y μ₀ ν).1)) *
            (U (y, μ₀)).1 := by
        intro ν _
        rw [signedPlaquetteSUN_true_false U x ν μ₀, signedPlaquetteSUN_false_false U x ν μ₀]
        have hinv : ((U (y, μ₀))⁻¹).1 * (U (y, μ₀)).1 = 1 :=
          congrArg Subtype.val (inv_mul_cancel (U (y, μ₀)))
        simp only [Submonoid.coe_mul]
        calc (1 - ((U (y, μ₀))⁻¹).1 * (orientedPlaquetteZ4 U y μ₀ ν).1 * (U (y, μ₀)).1) +
                (1 - ((U (y, μ₀))⁻¹).1 * (backwardPlaquetteZ4 U y μ₀ ν).1 * (U (y, μ₀)).1)
            = (((U (y, μ₀))⁻¹).1 * (U (y, μ₀)).1 -
                ((U (y, μ₀))⁻¹).1 * (orientedPlaquetteZ4 U y μ₀ ν).1 * (U (y, μ₀)).1) +
              (((U (y, μ₀))⁻¹).1 * (U (y, μ₀)).1 -
                ((U (y, μ₀))⁻¹).1 * (backwardPlaquetteZ4 U y μ₀ ν).1 * (U (y, μ₀)).1) := by
              rw [hinv]
          _ = ((U (y, μ₀))⁻¹).1 *
                ((1 - (orientedPlaquetteZ4 U y μ₀ ν).1) +
                  (1 - (backwardPlaquetteZ4 U y μ₀ ν).1)) *
                (U (y, μ₀)).1 := by
              noncomm_ring
      rw [Finset.sum_congr rfl htf, ← Finset.sum_mul, ← Finset.mul_sum,
          sum_star_one_sub_plaquette_eq_scalar hstat y μ₀]
      have hinv : ((U (y, μ₀))⁻¹).1 * (U (y, μ₀)).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (U (y, μ₀)))
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hinv]
      congr 1
      push_cast
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [signedPlaquetteSUN_true_false U x ν μ₀, signedPlaquetteSUN_false_false U x ν μ₀]
      have hc1 : (U (y, μ₀))⁻¹ * orientedPlaquetteZ4 U y μ₀ ν * U (y, μ₀) =
          (U (y, μ₀))⁻¹ * orientedPlaquetteZ4 U y μ₀ ν * ((U (y, μ₀))⁻¹)⁻¹ := by group
      have hc2 : (U (y, μ₀))⁻¹ * backwardPlaquetteZ4 U y μ₀ ν * U (y, μ₀) =
          (U (y, μ₀))⁻¹ * backwardPlaquetteZ4 U y μ₀ ν * ((U (y, μ₀))⁻¹)⁻¹ := by group
      rw [hc1, hc2, su2Re_conj, su2Re_conj]
    · -- sb = true
      have htt : ∀ ν ∈ Finset.univ.erase μ₀,
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x (true, ν) (true, μ₀)).1) +
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x (false, ν) (true, μ₀)).1) =
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (orientedPlaquetteZ4 U x μ₀ ν).1) +
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (backwardPlaquetteZ4 U x μ₀ ν).1))ᴴ := by
        intro ν _
        rw [signedPlaquetteSUN_true_true U x ν μ₀, signedPlaquetteSUN_false_true U x ν μ₀,
            Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_one]
        rfl
      rw [Finset.sum_congr rfl htt, ← Matrix.conjTranspose_sum,
          sum_star_one_sub_plaquette_eq_scalar hstat x μ₀,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      have hreal : star ((∑ ν ∈ Finset.univ.erase μ₀,
          (1 - su2Re (orientedPlaquetteZ4 U x μ₀ ν) +
            (1 - su2Re (backwardPlaquetteZ4 U x μ₀ ν))) : ℝ) : ℂ) =
          ((∑ ν ∈ Finset.univ.erase μ₀,
            (1 - su2Re (orientedPlaquetteZ4 U x μ₀ ν) +
              (1 - su2Re (backwardPlaquetteZ4 U x μ₀ ν))) : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      push_cast at hreal ⊢
      rw [hreal]
      congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [signedPlaquetteSUN_true_true U x ν μ₀, signedPlaquetteSUN_false_true U x ν μ₀,
          su2Re_inv, su2Re_inv]
  have hmul := divMat_mul_inv_eq U x b
  rw [← Finset.smul_sum, hsum_d] at hmul
  calc divMat U x b
      = (divMat U x b * ((signedLinkSUN U x b)⁻¹).1) * (signedLinkSUN U x b).1 := by
          rw [Matrix.mul_assoc,
              show ((signedLinkSUN U x b)⁻¹).1 * (signedLinkSUN U x b).1 = 1 from
                congrArg Subtype.val (inv_mul_cancel (signedLinkSUN U x b)),
              Matrix.mul_one]
    _ = ((2 : ℂ) • (((linkDefectSum U x b : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
          (signedLinkSUN U x b).1 := by rw [hmul]
    _ = ((2 * linkDefectSum U x b : ℝ) : ℂ) • (signedLinkSUN U x b).1 := by
          ext i j; simp; ring

/-! ### 3. Universal Operator Weitzenböck Identity, Site Densities, and Weighted Inequality -/

/-- Covariant shift Laplacian `∑_{c ∈ SignedDir} ([T_{-c}, [T_c, C_{ab}]])(x)`. -/
def lapMat (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ c : SignedDir,
    ((signedLinkSUN U x (negDir c)).1 * jacMat U (stepSiteZ4 x (negDir c)) c a b -
      jacMat U x c a b *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1)

/-- Exterior covariant difference `([T_a, E_b] - [T_b, E_a])(x)` of the link divergence `divMat`. -/
def divDiffMat (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((signedLinkSUN U x a).1 * divMat U (stepSiteZ4 x a) b -
      divMat U x b * (signedLinkSUN U (stepSiteZ4 x b) a).1) -
    ((signedLinkSUN U x b).1 * divMat U (stepSiteZ4 x b) a -
      divMat U x a * (signedLinkSUN U (stepSiteZ4 x a) b).1)

/-- Cubic commutator spin term `∑_{c ∈ SignedDir} 2 • ([C_{-c, a}, C_{cb}])(x)`. -/
def spinMat (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ c : SignedDir,
    (2 : ℂ) •
      (commMat U x (negDir c) a * commMat U (stepSiteZ4 (stepSiteZ4 x (negDir c)) a) c b -
        commMat U x c b * commMat U (stepSiteZ4 (stepSiteZ4 x c) b) (negDir c) a)

private theorem leibniz_negDir_jacMat (U : LinkField (SUN 2)) (x : SiteZ4) (c d e : SignedDir) :
    (signedLinkSUN U x (negDir c)).1 * jacMat U (stepSiteZ4 x (negDir c)) d c e -
      jacMat U x d c e *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x d) c) e) (negDir c)).1 =
    ((signedLinkSUN U x d).1 * jacMat U (stepSiteZ4 x d) (negDir c) c e -
      jacMat U x (negDir c) c e * (signedLinkSUN U (stepSiteZ4 x e) d).1) +
    (commMat U x (negDir c) d * commMat U (stepSiteZ4 (stepSiteZ4 x (negDir c)) d) c e -
      commMat U x c e * commMat U (stepSiteZ4 (stepSiteZ4 x c) e) (negDir c) d) := by
  unfold jacMat commMat
  have h1 : stepSiteZ4 (stepSiteZ4 x (negDir c)) c = x := by
    have h := stepSiteZ4_negDir x (negDir c)
    rwa [negDir_negDir] at h
  have h2 : stepSiteZ4 (stepSiteZ4 x (negDir c)) d = stepSiteZ4 (stepSiteZ4 x d) (negDir c) :=
    stepSiteZ4_comm x (negDir c) d
  have h3 : stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x d) (negDir c)) c = stepSiteZ4 x d := by
    have h := stepSiteZ4_negDir (stepSiteZ4 x d) (negDir c)
    rwa [negDir_negDir] at h
  have h4 : stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x c) e) (negDir c) = stepSiteZ4 x e := by
    rw [stepSiteZ4_comm (stepSiteZ4 x c) e (negDir c), stepSiteZ4_negDir]
  have h5 : stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x d) c) e =
      stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x c) e) d := by
    rw [stepSiteZ4_comm x d c, stepSiteZ4_comm (stepSiteZ4 x c) d e]
  simp only [h1, h2, h3, h4, h5]
  noncomm_ring

/-- **Exact Universal Fundamental Shift Weitzenböck Identity**:
`lapMat U x a b = divDiffMat U x a b + spinMat U x a b` identically for all `U`, `x`, `a`, `b`. -/
theorem lapMat_eq_weitzenbock (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) :
    lapMat U x a b = divDiffMat U x a b + spinMat U x a b := by
  have hjac : ∀ (z : SiteZ4) (c : SignedDir),
      jacMat U z c a b = jacMat U z a c b - jacMat U z b c a := by
    intro z c
    have h0 := jacMat_jacobi_eq_zero U z c a b
    have hs1 := jacMat_swap U z a b c
    have h1 : jacMat U z c a b = -jacMat U z a b c - jacMat U z b c a := by
      calc jacMat U z c a b
          = (jacMat U z c a b + jacMat U z a b c + jacMat U z b c a) -
              jacMat U z a b c - jacMat U z b c a := by abel
        _ = -jacMat U z a b c - jacMat U z b c a := by rw [h0]; abel
    rw [h1, ← hs1]
  unfold lapMat
  have hstep : ∀ c : SignedDir,
      (signedLinkSUN U x (negDir c)).1 * jacMat U (stepSiteZ4 x (negDir c)) c a b -
        jacMat U x c a b *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1 =
      (((signedLinkSUN U x a).1 * jacMat U (stepSiteZ4 x a) (negDir c) c b -
          jacMat U x (negDir c) c b * (signedLinkSUN U (stepSiteZ4 x b) a).1) -
        ((signedLinkSUN U x b).1 * jacMat U (stepSiteZ4 x b) (negDir c) c a -
          jacMat U x (negDir c) c a * (signedLinkSUN U (stepSiteZ4 x a) b).1)) +
      ((commMat U x (negDir c) a * commMat U (stepSiteZ4 (stepSiteZ4 x (negDir c)) a) c b -
          commMat U x c b * commMat U (stepSiteZ4 (stepSiteZ4 x c) b) (negDir c) a) -
        (commMat U x (negDir c) b * commMat U (stepSiteZ4 (stepSiteZ4 x (negDir c)) b) c a -
          commMat U x c a * commMat U (stepSiteZ4 (stepSiteZ4 x c) a) (negDir c) b)) := by
    intro c
    rw [hjac (stepSiteZ4 x (negDir c)) c, hjac x c]
    have ha := leibniz_negDir_jacMat U x c a b
    have hb := leibniz_negDir_jacMat U x c b a
    have hcomm1 : stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) c) b =
        stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c := stepSiteZ4_comm (stepSiteZ4 x a) c b
    have hcomm2 : stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x b) c) a =
        stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c := by
      rw [stepSiteZ4_comm (stepSiteZ4 x b) c a, stepSiteZ4_comm x b a]
    rw [hcomm1] at ha
    rw [hcomm2] at hb
    calc (signedLinkSUN U x (negDir c)).1 *
            (jacMat U (stepSiteZ4 x (negDir c)) a c b - jacMat U (stepSiteZ4 x (negDir c)) b c a) -
          (jacMat U x a c b - jacMat U x b c a) *
            (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1
        = ((signedLinkSUN U x (negDir c)).1 * jacMat U (stepSiteZ4 x (negDir c)) a c b -
            jacMat U x a c b *
              (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1) -
          ((signedLinkSUN U x (negDir c)).1 * jacMat U (stepSiteZ4 x (negDir c)) b c a -
            jacMat U x b c a *
              (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1) := by
          noncomm_ring
      _ = _ := by rw [ha, hb]; abel
  rw [Finset.sum_congr rfl fun c _ => hstep c, Finset.sum_add_distrib]
  congr 1
  · unfold divDiffMat divMat
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  · unfold spinMat
    rw [Finset.sum_sub_distrib]
    have hreidx :
        (∑ c : SignedDir,
          (commMat U x (negDir c) b * commMat U (stepSiteZ4 (stepSiteZ4 x (negDir c)) b) c a -
            commMat U x c a * commMat U (stepSiteZ4 (stepSiteZ4 x c) a) (negDir c) b)) =
        -(∑ c : SignedDir,
          (commMat U x (negDir c) a * commMat U (stepSiteZ4 (stepSiteZ4 x (negDir c)) a) c b -
            commMat U x c b * commMat U (stepSiteZ4 (stepSiteZ4 x c) b) (negDir c) a)) := by
      rw [← Equiv.sum_comp negDirEquiv
        (fun c => commMat U x (negDir c) b *
            commMat U (stepSiteZ4 (stepSiteZ4 x (negDir c)) b) c a -
          commMat U x c a * commMat U (stepSiteZ4 (stepSiteZ4 x c) a) (negDir c) b)]
      dsimp [negDirEquiv]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [negDir_negDir]
      abel
    rw [hreidx, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ext i j; simp; ring

/-- Site curvature density `h_x² = (1 / 8) ∑_{a, b ∈ SignedDir} |c_{ab}(x)|²`. -/
noncomputable def siteH2 (U : LinkField (SUN 2)) (x : SiteZ4) : ℝ :=
  (1 / 8 : ℝ) * ∑ a : SignedDir, ∑ b : SignedDir, quatMatNormSq (commMat U x a b)

/-- Site curvature amplitude `h_x = √(siteH2 U x)`. -/
noncomputable def siteH (U : LinkField (SUN 2)) (x : SiteZ4) : ℝ :=
  Real.sqrt (siteH2 U x)

/-- Site covariant Dirichlet energy `D_x = (1 / 16) ∑_{c, a, b ∈ SignedDir} |J_{c; ab}(x)|²`. -/
noncomputable def siteD (U : LinkField (SUN 2)) (x : SiteZ4) : ℝ :=
  (1 / 16 : ℝ) * ∑ c : SignedDir, ∑ a : SignedDir, ∑ b : SignedDir, quatMatNormSq (jacMat U x c a b)

theorem siteH2_nonneg (U : LinkField (SUN 2)) (x : SiteZ4) : 0 ≤ siteH2 U x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    quatMatNormSq_nonneg _)

theorem siteH_nonneg (U : LinkField (SUN 2)) (x : SiteZ4) : 0 ≤ siteH U x :=
  Real.sqrt_nonneg _

theorem siteH_sq (U : LinkField (SUN 2)) (x : SiteZ4) : siteH U x ^ 2 = siteH2 U x :=
  Real.sq_sqrt (siteH2_nonneg U x)

theorem siteD_nonneg (U : LinkField (SUN 2)) (x : SiteZ4) : 0 ≤ siteD U x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => quatMatNormSq_nonneg _)

/-- Ordered axis pairs `(μ < ν)` on `Fin 4`. -/
abbrev AxisPair4 : Type := { p : Fin 4 × Fin 4 // p.1 < p.2 }

def cornerPlaqBase (s : Bool × Bool) (x : SiteZ4) (μ ν : Fin 4) : SiteZ4 :=
  let x1 := if s.1 then x else unShiftSiteZ4 x μ
  if s.2 then x1 else unShiftSiteZ4 x1 ν

def cornerPlaqInv (s : Bool × Bool) (y : SiteZ4) (μ ν : Fin 4) : SiteZ4 :=
  let y1 := if s.2 then y else shiftSiteZ4 y ν
  if s.1 then y1 else shiftSiteZ4 y1 μ

def cornerPlaqEquiv (s : Bool × Bool) : SiteZ4 × AxisPair4 ≃ PlaquetteZ4 where
  toFun p := ⟨(cornerPlaqBase s p.1 p.2.1.1 p.2.1.2, p.2.1.1, p.2.1.2), p.2.2⟩
  invFun q := (cornerPlaqInv s q.1.1 q.1.2.1 q.1.2.2, ⟨(q.1.2.1, q.1.2.2), q.2⟩)
  left_inv p := by
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
    apply Prod.ext
    · dsimp [cornerPlaqBase, cornerPlaqInv]
      rcases s with ⟨s1, s2⟩
      cases s1 <;> cases s2 <;> simp
    · rfl
  right_inv q := by
    rcases q with ⟨⟨y, μ, ν⟩, hμν⟩
    apply Subtype.ext
    dsimp [cornerPlaqBase, cornerPlaqInv]
    rcases s with ⟨s1, s2⟩
    cases s1 <;> cases s2 <;> simp

private theorem quatMatNormSq_commMat_eq_two_plaquetteDefect (U : LinkField (SUN 2))
    (x : SiteZ4) (s : Bool × Bool) (h : AxisPair4) :
    quatMatNormSq (commMat U x (s.1, h.1.1) (s.2, h.1.2)) =
      2 * plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h)) := by
  rcases h with ⟨⟨μ, ν⟩, hlt⟩
  rw [quatMatNormSq_commMat_eq, plaquetteDefectZ4_su2_eq]
  congr 2
  rcases s with ⟨s1, s2⟩
  cases s1 <;> cases s2
  · -- (false, false)
    have hrel : signedPlaquetteSUN U x (false, μ) (false, ν) =
        ((U (unShiftSiteZ4 x ν, ν))⁻¹ * (U (unShiftSiteZ4 (unShiftSiteZ4 x μ) ν, μ))⁻¹) *
        (plaquetteHolonomyZ4 U ⟨(unShiftSiteZ4 (unShiftSiteZ4 x μ) ν, μ, ν), hlt⟩) *
        ((U (unShiftSiteZ4 x ν, ν))⁻¹ * (U (unShiftSiteZ4 (unShiftSiteZ4 x μ) ν, μ))⁻¹)⁻¹ := by
      unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4 plaquetteHolonomyZ4
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, shiftSiteZ4_unShiftSiteZ4]
      rw [unShift_unShift_comm_site x ν μ,
          ← shift_unShift_comm_site (unShiftSiteZ4 x μ) μ ν, shiftSiteZ4_unShiftSiteZ4]
      group
    rw [hrel, su2Re_conj]
    rfl
  · -- (false, true)
    have hrel : signedPlaquetteSUN U x (false, μ) (true, ν) =
        ((U (unShiftSiteZ4 x μ, μ))⁻¹ *
          (plaquetteHolonomyZ4 U ⟨(unShiftSiteZ4 x μ, μ, ν), hlt⟩)⁻¹ *
          ((U (unShiftSiteZ4 x μ, μ))⁻¹)⁻¹) := by
      unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4 plaquetteHolonomyZ4
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, shiftSiteZ4_unShiftSiteZ4]
      rw [shift_unShift_comm_site x ν μ]
      group
    rw [hrel, su2Re_conj, su2Re_inv]
    rfl
  · -- (true, false)
    have hrel : signedPlaquetteSUN U x (true, μ) (false, ν) =
        ((U (unShiftSiteZ4 x ν, ν))⁻¹ *
          (plaquetteHolonomyZ4 U ⟨(unShiftSiteZ4 x ν, μ, ν), hlt⟩)⁻¹ *
          ((U (unShiftSiteZ4 x ν, ν))⁻¹)⁻¹) := by
      unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4 plaquetteHolonomyZ4
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, shiftSiteZ4_unShiftSiteZ4]
      rw [shift_unShift_comm_site x μ ν]
      group
    rw [hrel, su2Re_conj, su2Re_inv]
    rfl
  · -- (true, true)
    have hrel : signedPlaquetteSUN U x (true, μ) (true, ν) =
        plaquetteHolonomyZ4 U ⟨(x, μ, ν), hlt⟩ := by
      unfold signedPlaquetteSUN signedLinkSUN stepSiteZ4 plaquetteHolonomyZ4
      dsimp only
      simp only [↓reduceIte]
    rw [hrel]
    rfl

def fin6ToAxisPair4 : Fin 6 → AxisPair4
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(1, 2), by decide⟩
  | 4 => ⟨(1, 3), by decide⟩
  | 5 => ⟨(2, 3), by decide⟩

def axisPair4ToFin6 (h : AxisPair4) : Fin 6 :=
  match h.1.1, h.1.2 with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | _, _ => 5

def fin6EquivAxisPair4 : Fin 6 ≃ AxisPair4 where
  toFun := fin6ToAxisPair4
  invFun := axisPair4ToFin6
  left_inv q := by fin_cases q <;> rfl
  right_inv h := by
    rcases h with ⟨⟨μ, ν⟩, hlt⟩
    fin_cases μ <;> fin_cases ν <;> first | contradiction | rfl

theorem siteH2_eq_sum_corners (U : LinkField (SUN 2)) (x : SiteZ4) :
    siteH2 U x =
      (1 / 2 : ℝ) * ∑ s : Bool × Bool, ∑ h : AxisPair4,
        plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h)) := by
  unfold siteH2
  have hsym : ∀ a b : SignedDir,
      quatMatNormSq (commMat U x b a) = quatMatNormSq (commMat U x a b) := by
    intro a b
    rw [commMat_swap]
    unfold quatMatNormSq quatMatInner
    simp
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hpair :
      (∑ s1 : Bool, ∑ μ : Fin 4, ∑ s2 : Bool, ∑ ν : Fin 4,
        quatMatNormSq (commMat U x (s1, μ) (s2, ν))) =
      2 * ∑ s1 : Bool, ∑ s2 : Bool, ∑ h : AxisPair4,
        quatMatNormSq (commMat U x (s1, h.1.1) (s2, h.1.2)) := by
    have hcomm_inner :
        (∑ s1 : Bool, ∑ μ : Fin 4, ∑ s2 : Bool, ∑ ν : Fin 4,
          quatMatNormSq (commMat U x (s1, μ) (s2, ν))) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s1 : Bool, ∑ s2 : Bool,
          quatMatNormSq (commMat U x (s1, μ) (s2, ν)) := by
      calc (∑ s1 : Bool, ∑ μ : Fin 4, ∑ s2 : Bool, ∑ ν : Fin 4,
              quatMatNormSq (commMat U x (s1, μ) (s2, ν)))
          = ∑ μ : Fin 4, ∑ s1 : Bool, ∑ ν : Fin 4, ∑ s2 : Bool,
              quatMatNormSq (commMat U x (s1, μ) (s2, ν)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun μ _ =>
              Finset.sum_congr rfl fun s1 _ => Finset.sum_comm
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s1 : Bool, ∑ s2 : Bool,
              quatMatNormSq (commMat U x (s1, μ) (s2, ν)) :=
            Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    have hcomm_outer' :
        (∑ s1 : Bool, ∑ s2 : Bool, ∑ h : AxisPair4,
          quatMatNormSq (commMat U x (s1, h.1.1) (s2, h.1.2))) =
        ∑ h : AxisPair4, ∑ s1 : Bool, ∑ s2 : Bool,
          quatMatNormSq (commMat U x (s1, h.1.1) (s2, h.1.2)) := by
      calc (∑ s1 : Bool, ∑ s2 : Bool, ∑ h : AxisPair4,
              quatMatNormSq (commMat U x (s1, h.1.1) (s2, h.1.2)))
          = ∑ s1 : Bool, ∑ h : AxisPair4, ∑ s2 : Bool,
              quatMatNormSq (commMat U x (s1, h.1.1) (s2, h.1.2)) :=
            Finset.sum_congr rfl fun s1 _ => Finset.sum_comm
        _ = ∑ h : AxisPair4, ∑ s1 : Bool, ∑ s2 : Bool,
              quatMatNormSq (commMat U x (s1, h.1.1) (s2, h.1.2)) :=
            Finset.sum_comm
    rw [hcomm_inner, hcomm_outer']
    let G : Fin 4 → Fin 4 → ℝ := fun μ ν =>
      ∑ s1 : Bool, ∑ s2 : Bool, quatMatNormSq (commMat U x (s1, μ) (s2, ν))
    have hG_zero : ∀ μ : Fin 4, G μ μ = 0 := by
      intro μ; dsimp [G]
      refine Finset.sum_eq_zero fun s1 _ => Finset.sum_eq_zero fun s2 _ => ?_
      rw [commMat_eq_zero_of_axis_eq U x (a := (s1, μ)) (b := (s2, μ)) rfl]
      unfold quatMatNormSq quatMatInner; simp
    have hG_sym : ∀ μ ν : Fin 4, G ν μ = G μ ν := by
      intro μ ν; dsimp [G]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
      exact hsym (s1, μ) (s2, ν)
    change (∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν) = 2 * ∑ h : AxisPair4, G h.1.1 h.1.2
    rw [← Equiv.sum_comp fin6EquivAxisPair4 (fun h : AxisPair4 => G h.1.1 h.1.2),
        Fin.sum_univ_six]
    simp only [Fin.sum_univ_four, fin6EquivAxisPair4, Equiv.coe_fn_mk, fin6ToAxisPair4,
      hG_zero, hG_sym 1 0, hG_sym 2 0, hG_sym 3 0, hG_sym 2 1, hG_sym 3 1, hG_sym 3 2]
    ring
  rw [hpair]
  simp_rw [show ∀ (s1 s2 : Bool) (h : AxisPair4),
      quatMatNormSq (commMat U x (s1, h.1.1) (s2, h.1.2)) =
        2 * plaquetteDefectZ4 U (cornerPlaqEquiv (s1, s2) (x, h)) from
    fun s1 s2 h => quatMatNormSq_commMat_eq_two_plaquetteDefect U x (s1, s2) h]
  simp_rw [← Finset.mul_sum]
  ring

theorem siteH2_le_twelve_mul_defect (U : LinkField (SUN 2)) {δ : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (x : SiteZ4) :
    siteH2 U x ≤ 12 * δ := by
  rw [siteH2_eq_sum_corners]
  have hcardA : (Finset.univ : Finset AxisPair4).card = 6 := by
    have h1 : (Finset.univ : Finset AxisPair4).card =
        (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).card := by
      rw [Finset.card_filter]; decide
    have h2 : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).card = 6 := by decide
    exact h1.trans h2
  have hcardB : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  have hle : ∑ s : Bool × Bool, ∑ h : AxisPair4,
      plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h)) ≤ 24 * δ := by
    have hs : ∀ s : Bool × Bool,
        ∑ h : AxisPair4, plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h)) ≤ 6 * δ := by
      intro s
      calc ∑ h : AxisPair4, plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h))
          ≤ ∑ _h : AxisPair4, δ := Finset.sum_le_sum fun h _ => hδ _
        _ = 6 * δ := by simp [hcardA]
    calc ∑ s : Bool × Bool, ∑ h : AxisPair4, plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h))
        ≤ ∑ _s : Bool × Bool, (6 * δ) := Finset.sum_le_sum fun s _ => hs s
      _ = 24 * δ := by simp [hcardB]; ring
  linarith

theorem summable_siteH2 {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U) :
    Summable (siteH2 U) := by
  have hfun : siteH2 U = fun x =>
      (1 / 2 : ℝ) * ∑ s : Bool × Bool, ∑ h : AxisPair4,
        plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h)) :=
    funext (siteH2_eq_sum_corners U)
  rw [hfun]
  refine Summable.mul_left _ (summable_sum fun s _ => summable_sum fun h _ => ?_)
  have hcomp : Summable (plaquetteDefectZ4 U ∘ cornerPlaqEquiv s) :=
    (cornerPlaqEquiv s).summable_iff.mpr hfin
  exact hcomp.comp_injective fun x₁ x₂ hx => (Prod.mk.inj hx).1

theorem tsum_siteH2_eq_two_wilsonDefectActionZ4 {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) :
    (∑' x : SiteZ4, siteH2 U x) = 2 * wilsonDefectActionZ4 U := by
  have hcomp_s : ∀ s : Bool × Bool,
      Summable (plaquetteDefectZ4 U ∘ cornerPlaqEquiv s) := fun s =>
    (cornerPlaqEquiv s).summable_iff.mpr hfin
  have hsum_sh : ∀ (s : Bool × Bool) (h : AxisPair4),
      Summable (fun x : SiteZ4 => plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h))) := fun s h =>
    (hcomp_s s).comp_injective fun x₁ x₂ hx => (Prod.mk.inj hx).1
  have hfun : siteH2 U = fun x =>
      (1 / 2 : ℝ) * ∑ s : Bool × Bool, ∑ h : AxisPair4,
        plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h)) :=
    funext (siteH2_eq_sum_corners U)
  rw [hfun, tsum_mul_left,
      Summable.tsum_finsetSum (fun s _ => summable_sum fun h _ => hsum_sh s h)]
  have hs_eq : ∀ s : Bool × Bool,
      (∑' x : SiteZ4, ∑ h : AxisPair4, plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h))) =
        wilsonDefectActionZ4 U := by
    intro s
    have hprod : (∑' x : SiteZ4, ∑ h : AxisPair4, plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h))) =
        ∑' p : SiteZ4 × AxisPair4, plaquetteDefectZ4 U (cornerPlaqEquiv s p) := by
      have hp := Summable.tsum_prod' (f := plaquetteDefectZ4 U ∘ cornerPlaqEquiv s) (hcomp_s s)
        (fun x => summable_of_ne_finset_zero fun h hh => False.elim (hh (Finset.mem_univ h)))
      dsimp only [Function.comp_apply] at hp
      rw [hp]
      congr 1; funext x
      exact (tsum_fintype (L := SummationFilter.unconditional AxisPair4)
        (fun h : AxisPair4 => plaquetteDefectZ4 U (cornerPlaqEquiv s (x, h)))).symm
    rw [hprod]
    exact Equiv.tsum_eq (cornerPlaqEquiv s) (plaquetteDefectZ4 U)
  simp_rw [hs_eq]
  have hcardB : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  simp [hcardB]
  ring

/-! ### 3B. Finitely Supported Site-Weighted Weitzenböck Inequality and Global `siteD` Bound -/

/-- Real quaternion `2 × 2` matrix predicate (`M₁₁ = conj M₀₀`, `M₁₀ = -conj M₀₁`). -/
def IsQuatMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)

theorem isQuatMat_sun2 (M : SUN 2) : IsQuatMat M.1 :=
  ⟨su2_entry_one_one M, su2_entry_one_zero M⟩

theorem isQuatMat_sub {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) (hB : IsQuatMat B) :
    IsQuatMat (A - B) := by
  refine ⟨?_, ?_⟩
  · simp [hA.1, hB.1]
  · simp [hA.2, hB.2]; ring

theorem isQuatMat_commMat (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) :
    IsQuatMat (commMat U x a b) := by
  unfold commMat
  exact isQuatMat_sub
    (isQuatMat_sun2 (signedLinkSUN U x a * signedLinkSUN U (stepSiteZ4 x a) b))
    (isQuatMat_sun2 (signedLinkSUN U x b * signedLinkSUN U (stepSiteZ4 x b) a))

theorem quatMatNormSq_mul_of_isQuatMat {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsQuatMat A) (hB : IsQuatMat B) :
    quatMatNormSq (A * B) = quatMatNormSq A * quatMatNormSq B := by
  unfold quatMatNormSq quatMatInner
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    hA.1, hA.2, hB.1, hB.2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

theorem quatMatInner_linearity (α β : ℝ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner ((α : ℂ) • A + (β : ℂ) • B) C =
      α * quatMatInner A C + β * quatMatInner B C := by
  unfold quatMatInner
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem quatMatInner_sub_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (A - B) C = quatMatInner A C - quatMatInner B C := by
  have h := quatMatInner_linearity 1 (-1) A B C
  have h1 : ((1 : ℝ) : ℂ) • A + ((-1 : ℝ) : ℂ) • B = A - B := by
    ext i j; simp; ring
  rw [h1] at h
  linarith

theorem quatMatInner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (∑ i ∈ s, f i) C = ∑ i ∈ s, quatMatInner (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold quatMatInner; simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h := quatMatInner_linearity 1 1 (f a) (∑ i ∈ s, f i) C
      simp only [Complex.ofReal_one, one_smul, one_mul] at h
      rw [h, ih]

theorem quatMatInner_sq_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner A B ^ 2 ≤ quatMatNormSq A * quatMatNormSq B := by
  by_cases hB : quatMatNormSq B = 0
  · have hnn : ∀ t : ℝ, 0 ≤ quatMatNormSq (A + ((-t : ℝ) : ℂ) • B) := fun t =>
      quatMatNormSq_nonneg _
    have hexp : ∀ t : ℝ, quatMatNormSq (A + ((-t : ℝ) : ℂ) • B) =
        quatMatNormSq A - 2 * t * quatMatInner A B + t ^ 2 * quatMatNormSq B := by
      intro t
      unfold quatMatNormSq
      have h1 := quatMatInner_linearity 1 (-t) A B (A + ((-t : ℝ) : ℂ) • B)
      have h2 := quatMatInner_linearity 1 (-t) A B A
      have h3 := quatMatInner_linearity 1 (-t) A B B
      simp only [Complex.ofReal_one, one_smul, one_mul, Complex.ofReal_neg] at h1 h2 h3 ⊢
      rw [h1, quatMatInner_comm A (A + _), quatMatInner_comm B (A + _)]
      have h2' : quatMatInner (A + -(t : ℂ) • B) A = quatMatInner A A - t * quatMatInner B A := by
        simpa [sub_eq_add_neg] using h2
      have h3' : quatMatInner (A + -(t : ℂ) • B) B = quatMatInner A B - t * quatMatInner B B := by
        simpa [sub_eq_add_neg] using h3
      rw [h2', h3', quatMatInner_comm B A]
      ring
    have hip0 : quatMatInner A B = 0 := by
      by_contra hne
      let t := (quatMatNormSq A + 1) / (2 * quatMatInner A B)
      have ht := hnn t
      rw [hexp t, hB] at ht
      have hmul : 2 * t * quatMatInner A B = quatMatNormSq A + 1 := by
        dsimp [t]; field_simp
      linarith
    rw [hip0, hB]; norm_num
  · have hB_pos : 0 < quatMatNormSq B :=
      lt_of_le_of_ne (quatMatNormSq_nonneg B) (Ne.symm hB)
    let t := quatMatInner A B / quatMatNormSq B
    have hnn := quatMatNormSq_nonneg (A + ((-t : ℝ) : ℂ) • B)
    have hexp : quatMatNormSq (A + ((-t : ℝ) : ℂ) • B) =
        quatMatNormSq A - 2 * t * quatMatInner A B + t ^ 2 * quatMatNormSq B := by
      unfold quatMatNormSq
      have h1 := quatMatInner_linearity 1 (-t) A B (A + ((-t : ℝ) : ℂ) • B)
      have h2 := quatMatInner_linearity 1 (-t) A B A
      have h3 := quatMatInner_linearity 1 (-t) A B B
      simp only [Complex.ofReal_one, one_smul, one_mul, Complex.ofReal_neg] at h1 h2 h3 ⊢
      rw [h1, quatMatInner_comm A (A + _), quatMatInner_comm B (A + _)]
      have h2' : quatMatInner (A + -(t : ℂ) • B) A = quatMatInner A A - t * quatMatInner B A := by
        simpa [sub_eq_add_neg] using h2
      have h3' : quatMatInner (A + -(t : ℂ) • B) B = quatMatInner A B - t * quatMatInner B B := by
        simpa [sub_eq_add_neg] using h3
      rw [h2', h3', quatMatInner_comm B A]
      ring
    rw [hexp] at hnn
    have hmul := mul_le_mul_of_nonneg_right hnn (le_of_lt hB_pos)
    have hsimp : (quatMatNormSq A - 2 * t * quatMatInner A B + t ^ 2 * quatMatNormSq B) *
        quatMatNormSq B =
        quatMatNormSq A * quatMatNormSq B - quatMatInner A B ^ 2 := by
      dsimp [t]; field_simp; ring
    linarith

theorem quatMatInner_le_sqrt_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    |quatMatInner A B| ≤ Real.sqrt (quatMatNormSq A) * Real.sqrt (quatMatNormSq B) := by
  rw [← Real.sqrt_mul (quatMatNormSq_nonneg A), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (quatMatInner_sq_le A B)

/-- 1-step lattice neighborhood `S ∪ (S + SignedDir)` of a finite site set `S`. -/
def stepNeighborhood (S : Finset SiteZ4) : Finset SiteZ4 :=
  S ∪ S.biUnion (fun x => Finset.univ.image (fun d : SignedDir => stepSiteZ4 x d))

theorem mem_stepNeighborhood_self {S : Finset SiteZ4} {x : SiteZ4} (hx : x ∈ S) :
    x ∈ stepNeighborhood S :=
  Finset.mem_union_left _ hx

theorem mem_stepNeighborhood_of_step_mem {S : Finset SiteZ4} {x : SiteZ4} {d : SignedDir}
    (h : stepSiteZ4 x d ∈ S) : x ∈ stepNeighborhood S := by
  apply Finset.mem_union_right
  rw [Finset.mem_biUnion]
  refine ⟨stepSiteZ4 x d, h, Finset.mem_image.mpr ⟨negDir d, Finset.mem_univ _, ?_⟩⟩
  exact stepSiteZ4_negDir x d

private theorem sum_stepNeighborhood_reindex {S : Finset SiteZ4} {ψ : SiteZ4 → ℝ}
    (hsupp : ∀ x ∉ S, ψ x = 0) (d : SignedDir) (g : SiteZ4 → ℝ)
    (hzero : ∀ x : SiteZ4, ψ x = 0 → ψ (stepSiteZ4 x d) = 0 → g x = 0) :
    ∑ x ∈ stepNeighborhood S, g x =
      ∑ y ∈ stepNeighborhood S, g (stepSiteZ4 y (negDir d)) := by
  let S₁ := stepNeighborhood S
  have hψ₁ : ∀ z ∉ S₁, ψ z = 0 := fun z hz =>
    hsupp z (fun hS => hz (mem_stepNeighborhood_self hS))
  let emb : SiteZ4 ↪ SiteZ4 := (stepSiteEquiv d).toEmbedding
  let T : Finset SiteZ4 := S₁ ∪ S₁.map emb
  have hmap : ∑ x ∈ S₁, g x = ∑ y ∈ S₁.map emb, g (stepSiteZ4 y (negDir d)) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [emb, stepSiteEquiv]
    rw [stepSiteZ4_negDir]
  have heq1 : ∑ y ∈ S₁.map emb, g (stepSiteZ4 y (negDir d)) =
      ∑ y ∈ T, g (stepSiteZ4 y (negDir d)) := by
    refine Finset.sum_subset Finset.subset_union_right fun y _ hy => ?_
    have hy_step : stepSiteZ4 (stepSiteZ4 y (negDir d)) d = y := by
      have h := stepSiteZ4_negDir y (negDir d); rwa [negDir_negDir] at h
    have hz_not : stepSiteZ4 y (negDir d) ∉ S₁ := fun hz =>
      hy (Finset.mem_map.mpr ⟨stepSiteZ4 y (negDir d), hz, hy_step⟩)
    have hy_notS : y ∉ S := fun hS =>
      hz_not (mem_stepNeighborhood_of_step_mem (d := d) (by rwa [hy_step]))
    exact hzero _ (hψ₁ _ hz_not) (by rw [hy_step]; exact hsupp y hy_notS)
  have heq2 : ∑ y ∈ S₁, g (stepSiteZ4 y (negDir d)) =
      ∑ y ∈ T, g (stepSiteZ4 y (negDir d)) := by
    refine Finset.sum_subset Finset.subset_union_left fun y _ hy => ?_
    have hy_step : stepSiteZ4 (stepSiteZ4 y (negDir d)) d = y := by
      have h := stepSiteZ4_negDir y (negDir d); rwa [negDir_negDir] at h
    have hz_notS : stepSiteZ4 y (negDir d) ∉ S := fun hS =>
      hy (mem_stepNeighborhood_of_step_mem (d := negDir d) hS)
    exact hzero _ (hsupp _ hz_notS) (by rw [hy_step]; exact hψ₁ y hy)
  rw [hmap, heq1, ← heq2]

private theorem lap_reindexed_inner_eq (U : LinkField (SUN 2)) (y : SiteZ4) (c a b : SignedDir) :
    quatMatInner
        ((signedLinkSUN U (stepSiteZ4 y c) (negDir c)).1 *
          jacMat U (stepSiteZ4 (stepSiteZ4 y c) (negDir c)) c a b)
        (commMat U (stepSiteZ4 y c) a b) =
      quatMatInner (jacMat U y c a b)
        ((signedLinkSUN U y c).1 * commMat U (stepSiteZ4 y c) a b) := by
  rw [stepSiteZ4_negDir y c,
      ← quatMatInner_mul_left_unitary (signedLinkSUN U y c)
        ((signedLinkSUN U (stepSiteZ4 y c) (negDir c)).1 * jacMat U y c a b)
        (commMat U (stepSiteZ4 y c) a b),
      ← Matrix.mul_assoc, signedLink_mul_negDir_mat, Matrix.one_mul]

private theorem lap_pointwise_polarization (U : LinkField (SUN 2))
    (ψ : SiteZ4 → ℝ) (x : SiteZ4) (c : SignedDir) :
    ψ (stepSiteZ4 x c) * (∑ a : SignedDir, ∑ b : SignedDir,
        quatMatInner (jacMat U x c a b)
          ((signedLinkSUN U x c).1 * commMat U (stepSiteZ4 x c) a b)) -
      ψ x * (∑ a : SignedDir, ∑ b : SignedDir,
        quatMatInner (jacMat U x c a b *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1)
          (commMat U x a b)) =
    (ψ (stepSiteZ4 x c) + ψ x) / 2 *
      (∑ a : SignedDir, ∑ b : SignedDir, quatMatNormSq (jacMat U x c a b)) +
    4 * (ψ (stepSiteZ4 x c) - ψ x) *
      (siteH2 U (stepSiteZ4 x c) - siteH2 U x) := by
  have hpol : ∀ a b : SignedDir,
      ψ (stepSiteZ4 x c) * quatMatInner (jacMat U x c a b)
          ((signedLinkSUN U x c).1 * commMat U (stepSiteZ4 x c) a b) -
        ψ x * quatMatInner (jacMat U x c a b *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1)
          (commMat U x a b) =
      (ψ (stepSiteZ4 x c) + ψ x) / 2 * quatMatNormSq (jacMat U x c a b) +
        (ψ (stepSiteZ4 x c) - ψ x) / 2 *
          (quatMatNormSq (commMat U (stepSiteZ4 x c) a b) - quatMatNormSq (commMat U x a b)) := by
    intro a b
    have hterm : quatMatInner (jacMat U x c a b *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1)
        (commMat U x a b) =
        quatMatInner (jacMat U x c a b)
          (commMat U x a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) c).1) := by
      rw [← quatMatInner_mul_right_unitary _ _ (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) c),
          Matrix.mul_assoc, negDir_mul_signedLink_mat, Matrix.mul_one]
    rw [hterm]
    let X := (signedLinkSUN U x c).1 * commMat U (stepSiteZ4 x c) a b
    let Y := commMat U x a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) c).1
    have hJ : jacMat U x c a b = X - Y := rfl
    have hnX : quatMatNormSq X = quatMatNormSq (commMat U (stepSiteZ4 x c) a b) :=
      quatMatInner_mul_left_unitary (signedLinkSUN U x c) _ _
    have hnY : quatMatNormSq Y = quatMatNormSq (commMat U x a b) :=
      quatMatInner_mul_right_unitary _ _ (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) c)
    have hnJ : quatMatNormSq (X - Y) = quatMatNormSq X - 2 * quatMatInner X Y + quatMatNormSq Y := by
      unfold quatMatNormSq
      rw [quatMatInner_sub_left, quatMatInner_comm X (X - Y), quatMatInner_sub_left,
          quatMatInner_comm Y (X - Y), quatMatInner_sub_left, quatMatInner_comm Y X]
      ring
    rw [hJ, ← hnX, ← hnY, quatMatInner_sub_left, quatMatInner_sub_left, hnJ, quatMatInner_comm Y X]
    unfold quatMatNormSq
    ring
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, hpol, Finset.sum_add_distrib,
           ← Finset.mul_sum, Finset.sum_sub_distrib]
  unfold siteH2
  ring

theorem lap_pairing_finset_eq (U : LinkField (SUN 2))
    (S : Finset SiteZ4) (ψ : SiteZ4 → ℝ) (hsupp : ∀ x ∉ S, ψ x = 0) :
    let S₁ := stepNeighborhood S
    ∑ x ∈ S₁, ψ x * siteD U x +
      (1 / 2 : ℝ) * ∑ x ∈ S₁, ∑ i : Fin 4,
        (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) =
    (1 / 16 : ℝ) * ∑ x ∈ S₁, ψ x * ∑ a : SignedDir, ∑ b : SignedDir,
      quatMatInner (lapMat U x a b) (commMat U x a b) := by
  intro S₁
  let F1 (x : SiteZ4) (c : SignedDir) : ℝ :=
    ∑ a : SignedDir, ∑ b : SignedDir,
      quatMatInner ((signedLinkSUN U x (negDir c)).1 *
        jacMat U (stepSiteZ4 x (negDir c)) c a b) (commMat U x a b)
  let F2 (x : SiteZ4) (c : SignedDir) : ℝ :=
    ∑ a : SignedDir, ∑ b : SignedDir,
      quatMatInner (jacMat U x c a b *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1)
        (commMat U x a b)
  have hlap_x : ∀ x : SiteZ4,
      (∑ a : SignedDir, ∑ b : SignedDir, quatMatInner (lapMat U x a b) (commMat U x a b)) =
        ∑ c : SignedDir, (F1 x c - F2 x c) := by
    intro x
    simp_rw [lapMat, quatMatInner_sum_left, quatMatInner_sub_left, Finset.sum_sub_distrib]
    have hs1 : (∑ a : SignedDir, ∑ b : SignedDir, ∑ c : SignedDir,
        quatMatInner ((signedLinkSUN U x (negDir c)).1 *
          jacMat U (stepSiteZ4 x (negDir c)) c a b) (commMat U x a b)) =
        ∑ c : SignedDir, F1 x c :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    have hs2 : (∑ a : SignedDir, ∑ b : SignedDir, ∑ c : SignedDir,
        quatMatInner (jacMat U x c a b *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) c) (negDir c)).1)
          (commMat U x a b)) =
        ∑ c : SignedDir, F2 x c :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    simp_rw [Finset.sum_sub_distrib]
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
  simp_rw [hlap_x, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hreidx_c : ∀ c : SignedDir,
      (∑ x ∈ S₁, ψ x * (F1 x c - F2 x c)) =
        ∑ x ∈ S₁,
          ((ψ (stepSiteZ4 x c) + ψ x) / 2 *
            (∑ a : SignedDir, ∑ b : SignedDir, quatMatNormSq (jacMat U x c a b)) +
           4 * (ψ (stepSiteZ4 x c) - ψ x) * (siteH2 U (stepSiteZ4 x c) - siteH2 U x)) := by
    intro c
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have hr1 : ∑ x ∈ S₁, ψ x * F1 x c =
        ∑ y ∈ S₁, ψ (stepSiteZ4 y c) * F1 (stepSiteZ4 y c) c := by
      have h := sum_stepNeighborhood_reindex hsupp (negDir c) (fun x => ψ x * F1 x c)
        (fun x hx _ => by rw [hx, zero_mul])
      simpa [negDir_negDir] using h
    rw [hr1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hf1 : F1 (stepSiteZ4 x c) c = ∑ a : SignedDir, ∑ b : SignedDir,
        quatMatInner (jacMat U x c a b) ((signedLinkSUN U x c).1 * commMat U (stepSiteZ4 x c) a b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => lap_reindexed_inner_eq U x c a b
    rw [hf1]
    exact lap_pointwise_polarization U ψ x c
  simp_rw [hreidx_c, Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib]
  let JN (x : SiteZ4) (c : SignedDir) : ℝ :=
    ∑ a : SignedDir, ∑ b : SignedDir, quatMatNormSq (jacMat U x c a b)
  have hD_sum : (∑ c : SignedDir, ∑ x ∈ S₁, (ψ (stepSiteZ4 x c) + ψ x) / 2 * JN x c) =
      16 * ∑ x ∈ S₁, ψ x * siteD U x := by
    have hhalf : (∑ c : SignedDir, ∑ x ∈ S₁, ψ (stepSiteZ4 x c) * JN x c) =
        ∑ c : SignedDir, ∑ x ∈ S₁, ψ x * JN x (negDir c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have h := sum_stepNeighborhood_reindex hsupp c (fun x => ψ (stepSiteZ4 x c) * JN x c)
        (fun x _ hx => by rw [hx, zero_mul])
      refine h.trans (Finset.sum_congr rfl fun y _ => ?_)
      have hy : stepSiteZ4 (stepSiteZ4 y (negDir c)) c = y := by
        have h0 := stepSiteZ4_negDir y (negDir c); rwa [negDir_negDir] at h0
      rw [hy]
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        (quatMatNormSq_jacMat_negDir U y c a b).symm
    have hneg_sum : (∑ c : SignedDir, ∑ x ∈ S₁, ψ x * JN x (negDir c)) =
        ∑ c : SignedDir, ∑ x ∈ S₁, ψ x * JN x c :=
      Equiv.sum_comp negDirEquiv (fun c => ∑ x ∈ S₁, ψ x * JN x c)
    have hsplit : (∑ c : SignedDir, ∑ x ∈ S₁, (ψ (stepSiteZ4 x c) + ψ x) / 2 * JN x c) =
        (1 / 2 : ℝ) * (∑ c : SignedDir, ∑ x ∈ S₁, ψ (stepSiteZ4 x c) * JN x c) +
        (1 / 2 : ℝ) * (∑ c : SignedDir, ∑ x ∈ S₁, ψ x * JN x c) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, hhalf, hneg_sum]
    have hcomb : (1 / 2 : ℝ) * (∑ c : SignedDir, ∑ x ∈ S₁, ψ x * JN x c) +
        (1 / 2 : ℝ) * (∑ c : SignedDir, ∑ x ∈ S₁, ψ x * JN x c) =
        ∑ c : SignedDir, ∑ x ∈ S₁, ψ x * JN x c := by ring
    rw [hcomb, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold siteD
    dsimp [JN]
    rw [← Finset.mul_sum]
    ring
  have hH_sum :
      (∑ c : SignedDir, ∑ x ∈ S₁,
        4 * (ψ (stepSiteZ4 x c) - ψ x) * (siteH2 U (stepSiteZ4 x c) - siteH2 U x)) =
      8 * ∑ x ∈ S₁, ∑ i : Fin 4,
        (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∀ i : Fin 4,
        (∑ x ∈ S₁, 4 * (ψ (stepSiteZ4 x (false, i)) - ψ x) *
          (siteH2 U (stepSiteZ4 x (false, i)) - siteH2 U x)) =
        ∑ x ∈ S₁, 4 * (ψ (shiftSiteZ4 x i) - ψ x) *
          (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := by
      intro i
      have h := sum_stepNeighborhood_reindex hsupp (false, i)
        (fun x => 4 * (ψ (stepSiteZ4 x (false, i)) - ψ x) *
          (siteH2 U (stepSiteZ4 x (false, i)) - siteH2 U x))
        (fun x hx1 hx2 => by rw [hx1, hx2]; ring)
      refine h.trans (Finset.sum_congr rfl fun y _ => ?_)
      simp only [negDir, Bool.not_false, stepSiteZ4, ↓reduceIte, Bool.false_eq_true,
        unShiftSiteZ4_shiftSiteZ4]
      ring
    simp_rw [hfalse]
    have htrue : ∀ i : Fin 4,
        (∑ x ∈ S₁, 4 * (ψ (stepSiteZ4 x (true, i)) - ψ x) *
          (siteH2 U (stepSiteZ4 x (true, i)) - siteH2 U x)) =
        ∑ x ∈ S₁, 4 * (ψ (shiftSiteZ4 x i) - ψ x) *
          (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := fun _ => rfl
    simp_rw [htrue, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  change _ = (1 / 16 : ℝ) * ((∑ c : SignedDir, ∑ x ∈ S₁, (ψ (stepSiteZ4 x c) + ψ x) / 2 * JN x c) + _)
  rw [hD_sum, hH_sum]
  ring

end TruthMines.Results.YangMills4DStationaryGap
