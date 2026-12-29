/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.FundamentalWeitzenbock

/-!
# Fundamental Opposite-End Product Rule and Perturbed `(2 + M) / 3` Kato Projection on `ℤ⁴`

Formalizes the discrete opposite-end curvature-square product rule (`siteH2_shift_sub_eq`),
the perturbed `(2 + M) / 3` quaternion Kato projection (`sum_siteANum_sq_le`, `sum_siteBNum_sq_le`),
and the weighted/unweighted Dirichlet dominance bounds (`tsum_weighted_siteDStar_le`,
`tsum_weighted_siteH_diff_sq_le`) for stationary `SU(2)` link fields on `ℤ⁴`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-! ### 1. Quaternion Matrix Vector Isometry and Orthogonal Projection -/

theorem isQuatMat_one : IsQuatMat (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, ?_⟩ <;> simp

theorem isQuatMat_add {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) (hB : IsQuatMat B) :
    IsQuatMat (A + B) := by
  refine ⟨?_, ?_⟩
  · simp [hA.1, hB.1]
  · simp [hA.2, hB.2]; ring

theorem isQuatMat_neg {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) :
    IsQuatMat (-A) := by
  refine ⟨?_, ?_⟩ <;> simp [hA.1, hA.2]

theorem isQuatMat_real_smul (r : ℝ) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) :
    IsQuatMat ((r : ℂ) • A) := by
  refine ⟨?_, ?_⟩
  · simp [hA.1]
  · simp [hA.2]

theorem isQuatMat_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) (hB : IsQuatMat B) :
    IsQuatMat (A * B) := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2,
      star_add, star_mul, star_neg, star_star]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2,
      star_add, star_mul, star_star]
    ring

theorem isQuatMat_jacMat (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) :
    IsQuatMat (jacMat U x c a b) :=
  isQuatMat_sub
    (isQuatMat_mul (isQuatMat_sun2 _) (isQuatMat_commMat U _ _ _))
    (isQuatMat_mul (isQuatMat_commMat U _ _ _) (isQuatMat_sun2 _))

/-- Real `ℝ⁴` coordinate vector of a quaternion `2 × 2` complex matrix. -/
def matToQuatVec (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ
  | 0 => (M 0 0).re
  | 1 => (M 0 0).im
  | 2 => (M 0 1).re
  | 3 => (M 0 1).im

@[simp] theorem matToQuatVec_zero : matToQuatVec 0 = 0 := by
  ext m; fin_cases m <;> rfl

theorem matToQuatVec_add (A B : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 4) :
    matToQuatVec (A + B) m = matToQuatVec A m + matToQuatVec B m := by
  fin_cases m <;> rfl

theorem matToQuatVec_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 4) :
    matToQuatVec (A - B) m = matToQuatVec A m - matToQuatVec B m := by
  fin_cases m <;> rfl

theorem matToQuatVec_neg (A : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 4) :
    matToQuatVec (-A) m = -matToQuatVec A m := by
  fin_cases m <;> rfl

theorem matToQuatVec_real_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 4) :
    matToQuatVec ((r : ℂ) • A) m = r * matToQuatVec A m := by
  fin_cases m <;> simp [matToQuatVec]

theorem quatMatVec_dot_eq_inner {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsQuatMat A) (hB : IsQuatMat B) :
    ∑ m : Fin 4, matToQuatVec A m * matToQuatVec B m = quatMatInner A B := by
  unfold quatMatInner
  rw [Fin.sum_univ_four, Matrix.trace_fin_two]
  simp only [matToQuatVec, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    hA.1, hA.2, hB.1, hB.2, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

/-- Orthogonal projection of `M` perpendicular to a unit quaternion matrix `T`. -/
noncomputable def projPerpMat (M T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M - (quatMatInner M T : ℂ) • T

theorem isQuatMat_projPerpMat {M T : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsQuatMat M) (hT : IsQuatMat T) :
    IsQuatMat (projPerpMat M T) :=
  isQuatMat_sub hM (isQuatMat_real_smul _ hT)

theorem projPerpMat_add (A B T : Matrix (Fin 2) (Fin 2) ℂ) :
    projPerpMat (A + B) T = projPerpMat A T + projPerpMat B T := by
  unfold projPerpMat
  have h := quatMatInner_linearity 1 1 A B T
  simp only [Complex.ofReal_one, one_smul, one_mul] at h
  rw [h]; push_cast; module

theorem projPerpMat_neg (A T : Matrix (Fin 2) (Fin 2) ℂ) :
    projPerpMat (-A) T = -projPerpMat A T := by
  unfold projPerpMat
  have h := quatMatInner_linearity (-1) 0 A 0 T
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Complex.ofReal_zero,
    zero_smul, add_zero, neg_mul, one_mul, zero_mul] at h
  rw [h]; push_cast; module

theorem projPerpMat_real_smul (r : ℝ) (A T : Matrix (Fin 2) (Fin 2) ℂ) :
    projPerpMat ((r : ℂ) • A) T = (r : ℂ) • projPerpMat A T := by
  unfold projPerpMat
  have h := quatMatInner_linearity r 0 A 0 T
  simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_mul] at h
  rw [h]; push_cast; module

theorem quatMatNormSq_sun2 (M : SUN 2) : quatMatNormSq M.1 = 1 := by
  unfold quatMatNormSq
  have h := quatMatInner_mul_left_unitary M 1 1
  simp only [Matrix.mul_one] at h
  rw [h]; unfold quatMatInner; rw [Matrix.trace_fin_two]; norm_num

theorem projPerpMat_self_smul (r : ℝ) (M : SUN 2) :
    projPerpMat ((r : ℂ) • M.1) M.1 = 0 := by
  unfold projPerpMat
  have h := quatMatInner_linearity r 0 M.1 0 M.1
  simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_mul] at h
  change (r : ℂ) • M.1 - (quatMatInner ((r : ℂ) • M.1) M.1 : ℂ) • M.1 = 0
  rw [h, show quatMatInner M.1 M.1 = 1 from quatMatNormSq_sun2 M, mul_one, sub_self]

theorem quatMatNormSq_projPerpMat_le (A : Matrix (Fin 2) (Fin 2) ℂ) (M : SUN 2) :
    quatMatNormSq (projPerpMat A M.1) ≤ quatMatNormSq A := by
  let t := quatMatInner A M.1
  have h1 : projPerpMat A M.1 = ((1 : ℝ) : ℂ) • A + ((-t : ℝ) : ℂ) • M.1 := by
    unfold projPerpMat; simp [t, sub_eq_add_neg]
  unfold quatMatNormSq
  have ha := quatMatInner_linearity 1 (-t) A M.1 (((1 : ℝ) : ℂ) • A + ((-t : ℝ) : ℂ) • M.1)
  have hb := quatMatInner_linearity 1 (-t) A M.1 A
  have hc := quatMatInner_linearity 1 (-t) A M.1 M.1
  rw [h1, ha,
      quatMatInner_comm A (((1 : ℝ) : ℂ) • A + ((-t : ℝ) : ℂ) • M.1), hb,
      quatMatInner_comm M.1 (((1 : ℝ) : ℂ) • A + ((-t : ℝ) : ℂ) • M.1), hc,
      quatMatInner_comm M.1 A]
  have hM : quatMatInner M.1 M.1 = 1 := quatMatNormSq_sun2 M
  rw [hM]
  dsimp [t]
  nlinarith [sq_nonneg (quatMatInner A M.1)]

/-! ### 2. Longitudinal Symmetry `jacMat U x (-c) c b = jacMat U x c (-c) b` -/

theorem jacMat_mul_inv_eq (U : LinkField (SUN 2)) (x : SiteZ4) (c b : SignedDir) :
    jacMat U x (negDir c) c b * ((signedLinkSUN U x b)⁻¹).1 =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x (negDir c) b).1) +
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (signedPlaquetteSUN U x c b).1) := by
  unfold jacMat commMat signedPlaquetteSUN
  have hstep1 : stepSiteZ4 (stepSiteZ4 x (negDir c)) c = x := by
    have h := stepSiteZ4_negDir x (negDir c); rwa [negDir_negDir] at h
  have h1 : (signedLinkSUN U x (negDir c)).1 *
      (signedLinkSUN U (stepSiteZ4 x (negDir c)) c).1 = 1 := by
    have h := signedLink_mul_negDir_mat U x (negDir c); rwa [negDir_negDir] at h
  have h2 : (signedLinkSUN U (stepSiteZ4 x b) c).1 *
      (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x c) b) (negDir c)).1 = 1 := by
    rw [stepSiteZ4_comm x c b]; exact signedLink_mul_negDir_mat U (stepSiteZ4 x b) c
  have h3 : (signedLinkSUN U x b).1 * ((signedLinkSUN U x b)⁻¹).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel (signedLinkSUN U x b))
  have h4 : (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x c) b) (negDir c)).1 =
      ((signedLinkSUN U (stepSiteZ4 x b) c)⁻¹).1 := by
    rw [stepSiteZ4_comm x c b, signedLinkSUN_negDir]
  have h5 : (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x (negDir c)) b) c).1 =
      ((signedLinkSUN U (stepSiteZ4 x b) (negDir c))⁻¹).1 := by
    rw [stepSiteZ4_comm x (negDir c) b]
    have h := signedLinkSUN_negDir U (stepSiteZ4 x b) (negDir c)
    rw [negDir_negDir] at h; exact congrArg Subtype.val h
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, hstep1]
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

theorem jacMat_negDir_self_eq (U : LinkField (SUN 2)) (x : SiteZ4) (c b : SignedDir) :
    jacMat U x (negDir c) c b = jacMat U x c (negDir c) b := by
  have h1 := jacMat_mul_inv_eq U x c b
  have h2 := jacMat_mul_inv_eq U x (negDir c) b
  rw [negDir_negDir] at h2
  have heq : jacMat U x (negDir c) c b * ((signedLinkSUN U x b)⁻¹).1 =
      jacMat U x c (negDir c) b * ((signedLinkSUN U x b)⁻¹).1 := by
    rw [h1, h2, add_comm]
  have hinv : ((signedLinkSUN U x b)⁻¹).1 * (signedLinkSUN U x b).1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel (signedLinkSUN U x b))
  calc jacMat U x (negDir c) c b
      = (jacMat U x (negDir c) c b * ((signedLinkSUN U x b)⁻¹).1) * (signedLinkSUN U x b).1 := by
          rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    _ = (jacMat U x c (negDir c) b * ((signedLinkSUN U x b)⁻¹).1) * (signedLinkSUN U x b).1 := by
          rw [heq]
    _ = jacMat U x c (negDir c) b := by
          rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

/-! ### 3. The 24-Slot Quaternion Kato Arrays and `(2 + M) / 3` Projection Verification -/

def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

@[simp] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

def qDir (s : Fin 4 → Bool) (μ : Fin 4) : SignedDir := (s μ, μ)

def qSign (s : Fin 4 → Bool) (μ : Fin 4) : ℝ := boolSign (s μ)

/-- Unprojected 24-slot covariant derivative matrix array for quadrant `s : Fin 4 → Bool`. -/
noncomputable def katoRawXMat (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  let i := (fin6ToAxisPair4 q).1.1
  let j := (fin6ToAxisPair4 q).1.2
  let a := qDir s i
  let b := qDir s j
  let c := qDir s l
  if l = i then ((-qSign s j : ℝ) : ℂ) • jacMat U x (negDir a) a b
  else if l = j then ((qSign s i : ℝ) : ℂ) • jacMat U x (negDir b) b a
  else ((qSign s l * qSign s i * qSign s j : ℝ) : ℂ) • jacMat U x c a b

/-- Projected 24-slot covariant derivative matrix array in `ker(divVecQuat) ∩ ker(biaVecQuat)`. -/
noncomputable def katoXMat (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  let i := (fin6ToAxisPair4 q).1.1
  let j := (fin6ToAxisPair4 q).1.2
  if l = i then projPerpMat (katoRawXMat U x s l q) (signedLinkSUN U x (qDir s j)).1
  else if l = j then projPerpMat (katoRawXMat U x s l q) (signedLinkSUN U x (qDir s i)).1
  else katoRawXMat U x s l q

/-- Right-transported 24-slot commutator test matrix array for quadrant `s : Fin 4 → Bool`. -/
noncomputable def katoYMat (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  let i := (fin6ToAxisPair4 q).1.1
  let j := (fin6ToAxisPair4 q).1.2
  let a := qDir s i
  let b := qDir s j
  let c := qDir s l
  let xab := stepSiteZ4 (stepSiteZ4 x a) b
  let dir := if l = i then negDir a else if l = j then negDir b else c
  ((qSign s i * qSign s j : ℝ) : ℂ) • (commMat U x a b * (signedLinkSUN U xab dir).1)

/-- Longitudinal defect correction denominator `1 - (d_{ab} + d_{-a,b})/2 ∈ [1 - δ, 1]`. -/
noncomputable def katoDenom (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) : ℝ :=
  let i := (fin6ToAxisPair4 q).1.1
  let j := (fin6ToAxisPair4 q).1.2
  let a := qDir s i
  let b := qDir s j
  if l = i then
    1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U x a b) + quatMatNormSq (commMat U x (negDir a) b))
  else if l = j then
    1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U x a b) + quatMatNormSq (commMat U x a (negDir b)))
  else 1

noncomputable def katoX (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) (m : Fin 4) : ℝ :=
  matToQuatVec (katoXMat U x s l q) m

noncomputable def katoY (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) (m : Fin 4) : ℝ :=
  matToQuatVec (katoYMat U x s l q) m

noncomputable def katoR (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool) (q : Fin 6) : ℝ :=
  Real.sqrt (quatMatNormSq (commMat U x
    (qDir s (fin6ToAxisPair4 q).1.1) (qDir s (fin6ToAxisPair4 q).1.2)))

theorem isQuatMat_katoRawXMat (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) : IsQuatMat (katoRawXMat U x s l q) := by
  unfold katoRawXMat
  dsimp only
  split_ifs
  · exact isQuatMat_real_smul _ (isQuatMat_jacMat _ _ _ _ _)
  · exact isQuatMat_real_smul _ (isQuatMat_jacMat _ _ _ _ _)
  · exact isQuatMat_real_smul _ (isQuatMat_jacMat _ _ _ _ _)

theorem isQuatMat_katoXMat (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) : IsQuatMat (katoXMat U x s l q) := by
  unfold katoXMat
  dsimp only
  split_ifs
  · exact isQuatMat_projPerpMat (isQuatMat_katoRawXMat _ _ _ _ _) (isQuatMat_sun2 _)
  · exact isQuatMat_projPerpMat (isQuatMat_katoRawXMat _ _ _ _ _) (isQuatMat_sun2 _)
  · exact isQuatMat_katoRawXMat _ _ _ _ _

theorem isQuatMat_katoYMat (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) : IsQuatMat (katoYMat U x s l q) := by
  unfold katoYMat
  exact isQuatMat_real_smul _ (isQuatMat_mul (isQuatMat_commMat _ _ _ _) (isQuatMat_sun2 _))

theorem quatMatNormSq_katoX_le (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) :
    ∑ m : Fin 4, katoX U x s l q m ^ 2 ≤ quatMatNormSq (katoRawXMat U x s l q) := by
  have hdot : ∑ m : Fin 4, katoX U x s l q m ^ 2 = quatMatNormSq (katoXMat U x s l q) := by
    unfold katoX quatMatNormSq
    simp_rw [sq]
    exact quatMatVec_dot_eq_inner (isQuatMat_katoXMat U x s l q) (isQuatMat_katoXMat U x s l q)
  rw [hdot]
  unfold katoXMat
  dsimp only
  split_ifs
  · exact quatMatNormSq_projPerpMat_le _ _
  · exact quatMatNormSq_projPerpMat_le _ _
  · exact le_refl _

theorem katoY_normSq_eq (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) :
    ∑ m : Fin 4, katoY U x s l q m ^ 2 = katoR U x s q ^ 2 := by
  have hdot : ∑ m : Fin 4, katoY U x s l q m ^ 2 = quatMatNormSq (katoYMat U x s l q) := by
    unfold katoY quatMatNormSq
    simp_rw [sq]
    exact quatMatVec_dot_eq_inner (isQuatMat_katoYMat U x s l q) (isQuatMat_katoYMat U x s l q)
  rw [hdot]
  unfold katoYMat katoR
  rw [Real.sq_sqrt (quatMatNormSq_nonneg _)]
  let r : ℝ := qSign s (fin6ToAxisPair4 q).1.1 * qSign s (fin6ToAxisPair4 q).1.2
  have hr2 : r ^ 2 = 1 := by
    dsimp [r, qSign]; rw [mul_pow, boolSign_sq, boolSign_sq, one_mul]
  let M := commMat U x (qDir s (fin6ToAxisPair4 q).1.1) (qDir s (fin6ToAxisPair4 q).1.2) *
    (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x (qDir s (fin6ToAxisPair4 q).1.1))
      (qDir s (fin6ToAxisPair4 q).1.2))
      (if l = (fin6ToAxisPair4 q).1.1 then negDir (qDir s (fin6ToAxisPair4 q).1.1)
       else if l = (fin6ToAxisPair4 q).1.2 then negDir (qDir s (fin6ToAxisPair4 q).1.2)
       else qDir s l)).1
  change quatMatNormSq ((r : ℂ) • M) = _
  have hsm : ((r : ℂ) • M) = (r : ℂ) • M + ((0 : ℝ) : ℂ) • 0 := by simp
  unfold quatMatNormSq
  rw [hsm, quatMatInner_linearity, quatMatInner_comm M _, quatMatInner_linearity]
  simp only [zero_mul, add_zero, ← mul_assoc, ← sq, hr2, one_mul]
  exact quatMatInner_mul_right_unitary _ _ _

theorem biaVecQuat_katoX_eq_zero (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool) :
    biaVecQuat (katoX U x s) = 0 := by
  have hrow : ∀ (α β γ : Fin 4),
      jacMat U x (qDir s γ) (qDir s α) (qDir s β) -
        jacMat U x (qDir s β) (qDir s α) (qDir s γ) +
        jacMat U x (qDir s α) (qDir s β) (qDir s γ) = 0 := by
    intro α β γ
    have h := jacMat_jacobi_eq_zero U x (qDir s γ) (qDir s α) (qDir s β)
    have hs := jacMat_swap U x (qDir s β) (qDir s γ) (qDir s α)
    rw [hs, sub_neg_eq_add]
    calc jacMat U x (qDir s γ) (qDir s α) (qDir s β) +
            jacMat U x (qDir s β) (qDir s γ) (qDir s α) +
            jacMat U x (qDir s α) (qDir s β) (qDir s γ)
        = jacMat U x (qDir s γ) (qDir s α) (qDir s β) +
            jacMat U x (qDir s α) (qDir s β) (qDir s γ) +
            jacMat U x (qDir s β) (qDir s γ) (qDir s α) := by abel
      _ = 0 := h
  ext t m
  have hvec0 : ∀ A B C : Matrix (Fin 2) (Fin 2) ℂ, A - B + C = 0 →
      matToQuatVec A m - matToQuatVec B m + matToQuatVec C m = 0 := fun A B C h => by
    rw [← matToQuatVec_sub, ← matToQuatVec_add, h, matToQuatVec_zero]; rfl
  fin_cases t
  · refine hvec0 _ _ _ ?_
    have e1 : katoXMat U x s 2 0 = ((qSign s 2 * qSign s 0 * qSign s 1 : ℝ) : ℂ) •
        jacMat U x (qDir s 2) (qDir s 0) (qDir s 1) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    have e2 : katoXMat U x s 1 1 = ((qSign s 1 * qSign s 0 * qSign s 2 : ℝ) : ℂ) •
        jacMat U x (qDir s 1) (qDir s 0) (qDir s 2) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    have e3 : katoXMat U x s 0 3 = ((qSign s 0 * qSign s 1 * qSign s 2 : ℝ) : ℂ) •
        jacMat U x (qDir s 0) (qDir s 1) (qDir s 2) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    rw [e1, e2, e3]
    have hc : (qSign s 2 * qSign s 0 * qSign s 1 : ℝ) = qSign s 0 * qSign s 1 * qSign s 2 ∧
        (qSign s 1 * qSign s 0 * qSign s 2 : ℝ) = qSign s 0 * qSign s 1 * qSign s 2 := by
      constructor <;> ring
    rw [hc.1, hc.2, ← smul_sub, ← smul_add, hrow 0 1 2, smul_zero]
  · refine hvec0 _ _ _ ?_
    have e1 : katoXMat U x s 3 0 = ((qSign s 3 * qSign s 0 * qSign s 1 : ℝ) : ℂ) •
        jacMat U x (qDir s 3) (qDir s 0) (qDir s 1) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    have e2 : katoXMat U x s 1 2 = ((qSign s 1 * qSign s 0 * qSign s 3 : ℝ) : ℂ) •
        jacMat U x (qDir s 1) (qDir s 0) (qDir s 3) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    have e3 : katoXMat U x s 0 4 = ((qSign s 0 * qSign s 1 * qSign s 3 : ℝ) : ℂ) •
        jacMat U x (qDir s 0) (qDir s 1) (qDir s 3) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    rw [e1, e2, e3]
    have hc : (qSign s 3 * qSign s 0 * qSign s 1 : ℝ) = qSign s 0 * qSign s 1 * qSign s 3 ∧
        (qSign s 1 * qSign s 0 * qSign s 3 : ℝ) = qSign s 0 * qSign s 1 * qSign s 3 := by
      constructor <;> ring
    rw [hc.1, hc.2, ← smul_sub, ← smul_add, hrow 0 1 3, smul_zero]
  · refine hvec0 _ _ _ ?_
    have e1 : katoXMat U x s 3 1 = ((qSign s 3 * qSign s 0 * qSign s 2 : ℝ) : ℂ) •
        jacMat U x (qDir s 3) (qDir s 0) (qDir s 2) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    have e2 : katoXMat U x s 2 2 = ((qSign s 2 * qSign s 0 * qSign s 3 : ℝ) : ℂ) •
        jacMat U x (qDir s 2) (qDir s 0) (qDir s 3) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    have e3 : katoXMat U x s 0 5 = ((qSign s 0 * qSign s 2 * qSign s 3 : ℝ) : ℂ) •
        jacMat U x (qDir s 0) (qDir s 2) (qDir s 3) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    rw [e1, e2, e3]
    have hc : (qSign s 3 * qSign s 0 * qSign s 2 : ℝ) = qSign s 0 * qSign s 2 * qSign s 3 ∧
        (qSign s 2 * qSign s 0 * qSign s 3 : ℝ) = qSign s 0 * qSign s 2 * qSign s 3 := by
      constructor <;> ring
    rw [hc.1, hc.2, ← smul_sub, ← smul_add, hrow 0 2 3, smul_zero]
  · refine hvec0 _ _ _ ?_
    have e1 : katoXMat U x s 3 3 = ((qSign s 3 * qSign s 1 * qSign s 2 : ℝ) : ℂ) •
        jacMat U x (qDir s 3) (qDir s 1) (qDir s 2) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    have e2 : katoXMat U x s 2 4 = ((qSign s 2 * qSign s 1 * qSign s 3 : ℝ) : ℂ) •
        jacMat U x (qDir s 2) (qDir s 1) (qDir s 3) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    have e3 : katoXMat U x s 1 5 = ((qSign s 1 * qSign s 2 * qSign s 3 : ℝ) : ℂ) •
        jacMat U x (qDir s 1) (qDir s 2) (qDir s 3) := by
      unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
    rw [e1, e2, e3]
    have hc : (qSign s 3 * qSign s 1 * qSign s 2 : ℝ) = qSign s 1 * qSign s 2 * qSign s 3 ∧
        (qSign s 2 * qSign s 1 * qSign s 3 : ℝ) = qSign s 1 * qSign s 2 * qSign s 3 := by
      constructor <;> ring
    rw [hc.1, hc.2, ← smul_sub, ← smul_add, hrow 1 2 3, smul_zero]

private theorem sum_three_jacMat_eq_smul {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    (x : SiteZ4) (s : Fin 4 → Bool) (μ : Fin 4) :
    (∑ ν ∈ Finset.univ.erase μ, jacMat U x (negDir (qDir s ν)) (qDir s ν) (qDir s μ)) =
      ((linkDefectSum U x (qDir s μ) : ℝ) : ℂ) • (signedLinkSUN U x (qDir s μ)).1 := by
  have hdiv := divMat_eq_two_linkDefectSum_smul hstat x (qDir s μ)
  have h2 : divMat U x (qDir s μ) =
      (2 : ℂ) • ∑ ν ∈ Finset.univ.erase μ,
        jacMat U x (negDir (qDir s ν)) (qDir s ν) (qDir s μ) := by
    unfold divMat
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h0 : jacMat U x (negDir (true, μ)) (true, μ) (qDir s μ) +
        jacMat U x (negDir (false, μ)) (false, μ) (qDir s μ) = 0 := by
      have z1 : ∀ (sa : Bool) (z : SiteZ4), commMat U z (sa, μ) (qDir s μ) = 0 := fun sa z =>
        commMat_eq_zero_of_axis_eq U z rfl
      unfold jacMat; simp [z1]
    rw [← Finset.sum_add_distrib,
        ← Finset.add_sum_erase Finset.univ
          (fun ν : Fin 4 => jacMat U x (negDir (true, ν)) (true, ν) (qDir s μ) +
            jacMat U x (negDir (false, ν)) (false, ν) (qDir s μ))
          (Finset.mem_univ μ),
        h0, zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    dsimp [qDir]
    cases h : s ν
    · have hs := jacMat_negDir_self_eq U x (false, ν) (s μ, μ)
      simp only [negDir, Bool.not_false, Bool.not_true] at hs ⊢
      rw [← hs]; ext i j; simp; ring
    · have hs := jacMat_negDir_self_eq U x (true, ν) (s μ, μ)
      simp only [negDir, Bool.not_false, Bool.not_true] at hs ⊢
      rw [← hs]; ext i j; simp; ring
  rw [h2] at hdiv
  ext i j
  have hij := congrFun (congrFun hdiv i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hij ⊢
  linear_combination hij / 2

theorem divVecQuat_katoX_eq_zero {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    (x : SiteZ4) (s : Fin 4 → Bool) :
    divVecQuat (katoX U x s) = 0 := by
  have hproj0 : ∀ μ : Fin 4,
      projPerpMat (((qSign s μ : ℝ) : ℂ) •
        (∑ ν ∈ Finset.univ.erase μ, jacMat U x (negDir (qDir s ν)) (qDir s ν) (qDir s μ)))
        (signedLinkSUN U x (qDir s μ)).1 = 0 := fun μ => by
    rw [sum_three_jacMat_eq_smul hstat x s μ, smul_smul, ← Complex.ofReal_mul]
    exact projPerpMat_self_smul _ _
  ext μ m
  fin_cases μ
  · change katoX U x s 1 0 m + katoX U x s 2 1 m + katoX U x s 3 2 m = 0
    have hm : katoXMat U x s 1 0 + katoXMat U x s 2 1 + katoXMat U x s 3 2 = 0 := by
      have hp := hproj0 0
      have he : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
      rw [he] at hp
      simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.sum_singleton, smul_add, projPerpMat_add] at hp
      have e1 : katoXMat U x s 1 0 = projPerpMat (((qSign s 0 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 1)) (qDir s 1) (qDir s 0)) (signedLinkSUN U x (qDir s 0)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
      have e2 : katoXMat U x s 2 1 = projPerpMat (((qSign s 0 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 2)) (qDir s 2) (qDir s 0)) (signedLinkSUN U x (qDir s 0)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
      have e3 : katoXMat U x s 3 2 = projPerpMat (((qSign s 0 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 3)) (qDir s 3) (qDir s 0)) (signedLinkSUN U x (qDir s 0)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
      rw [e1, e2, e3, add_assoc]; exact hp
    rw [show katoX U x s 1 0 m + katoX U x s 2 1 m + katoX U x s 3 2 m =
        matToQuatVec (katoXMat U x s 1 0 + katoXMat U x s 2 1 + katoXMat U x s 3 2) m by
      simp [katoX, matToQuatVec_add], hm, matToQuatVec_zero]; rfl
  · change -katoX U x s 0 0 m + katoX U x s 2 3 m + katoX U x s 3 4 m = 0
    have hm : -katoXMat U x s 0 0 + katoXMat U x s 2 3 + katoXMat U x s 3 4 = 0 := by
      have hp := hproj0 1
      have he : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
      rw [he] at hp
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.sum_singleton, smul_add, projPerpMat_add] at hp
      have e1 : -katoXMat U x s 0 0 = projPerpMat (((qSign s 1 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 0)) (qDir s 0) (qDir s 1)) (signedLinkSUN U x (qDir s 1)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp [← projPerpMat_neg, neg_smul]
      have e2 : katoXMat U x s 2 3 = projPerpMat (((qSign s 1 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 2)) (qDir s 2) (qDir s 1)) (signedLinkSUN U x (qDir s 1)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
      have e3 : katoXMat U x s 3 4 = projPerpMat (((qSign s 1 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 3)) (qDir s 3) (qDir s 1)) (signedLinkSUN U x (qDir s 1)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
      rw [e1, e2, e3, add_assoc]; exact hp
    rw [show -katoX U x s 0 0 m + katoX U x s 2 3 m + katoX U x s 3 4 m =
        matToQuatVec (-katoXMat U x s 0 0 + katoXMat U x s 2 3 + katoXMat U x s 3 4) m by
      simp [katoX, matToQuatVec_add, matToQuatVec_neg], hm, matToQuatVec_zero]; rfl
  · change -katoX U x s 0 1 m - katoX U x s 1 3 m + katoX U x s 3 5 m = 0
    have hm : -katoXMat U x s 0 1 - katoXMat U x s 1 3 + katoXMat U x s 3 5 = 0 := by
      have hp := hproj0 2
      have he : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
      rw [he] at hp
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.sum_singleton, smul_add, projPerpMat_add] at hp
      have e1 : -katoXMat U x s 0 1 = projPerpMat (((qSign s 2 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 0)) (qDir s 0) (qDir s 2)) (signedLinkSUN U x (qDir s 2)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp [← projPerpMat_neg, neg_smul]
      have e2 : -katoXMat U x s 1 3 = projPerpMat (((qSign s 2 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 1)) (qDir s 1) (qDir s 2)) (signedLinkSUN U x (qDir s 2)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp [← projPerpMat_neg, neg_smul]
      have e3 : katoXMat U x s 3 5 = projPerpMat (((qSign s 2 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 3)) (qDir s 3) (qDir s 2)) (signedLinkSUN U x (qDir s 2)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp
      rw [sub_eq_add_neg, e1, e2, e3, add_assoc]; exact hp
    rw [show -katoX U x s 0 1 m - katoX U x s 1 3 m + katoX U x s 3 5 m =
        matToQuatVec (-katoXMat U x s 0 1 - katoXMat U x s 1 3 + katoXMat U x s 3 5) m by
      simp [katoX, matToQuatVec_add, matToQuatVec_sub, matToQuatVec_neg], hm, matToQuatVec_zero]; rfl
  · change -katoX U x s 0 2 m - katoX U x s 1 4 m - katoX U x s 2 5 m = 0
    have hm : -katoXMat U x s 0 2 - katoXMat U x s 1 4 - katoXMat U x s 2 5 = 0 := by
      have hp := hproj0 3
      have he : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
      rw [he] at hp
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        Finset.sum_singleton, smul_add, projPerpMat_add] at hp
      have e1 : -katoXMat U x s 0 2 = projPerpMat (((qSign s 3 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 0)) (qDir s 0) (qDir s 3)) (signedLinkSUN U x (qDir s 3)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp [← projPerpMat_neg, neg_smul]
      have e2 : -katoXMat U x s 1 4 = projPerpMat (((qSign s 3 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 1)) (qDir s 1) (qDir s 3)) (signedLinkSUN U x (qDir s 3)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp [← projPerpMat_neg, neg_smul]
      have e3 : -katoXMat U x s 2 5 = projPerpMat (((qSign s 3 : ℝ) : ℂ) •
          jacMat U x (negDir (qDir s 2)) (qDir s 2) (qDir s 3)) (signedLinkSUN U x (qDir s 3)).1 := by
        unfold katoXMat katoRawXMat fin6ToAxisPair4; simp [← projPerpMat_neg, neg_smul]
      rw [sub_eq_add_neg, sub_eq_add_neg, e1, e2, e3, add_assoc]; exact hp
    rw [show -katoX U x s 0 2 m - katoX U x s 1 4 m - katoX U x s 2 5 m =
        matToQuatVec (-katoXMat U x s 0 2 - katoXMat U x s 1 4 - katoXMat U x s 2 5) m by
      simp [katoX, matToQuatVec_sub, matToQuatVec_neg], hm, matToQuatVec_zero]; rfl

private theorem cross_twist_comm_bound (U : LinkField (SUN 2)) {δ : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    (x : SiteZ4) (u v w : SignedDir) (ε₁ ε₂ : ℝ) (hε₁ : |ε₁| = 1) (hε₂ : |ε₂| = 1) :
    let A₁ := ((ε₁ : ℝ) : ℂ) • (commMat U x u w * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x u) w) (negDir u)).1)
    let B₁ := ((ε₂ : ℝ) : ℂ) • (commMat U x v w * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v)).1)
    let A₂ := ((ε₂ : ℝ) : ℂ) • (commMat U x v w * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) u).1)
    let B₂ := ((ε₁ : ℝ) : ℂ) • (commMat U x u w * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x u) w) v).1)
    |quatMatInner A₁ B₁ - quatMatInner A₂ B₂| ≤
      Real.sqrt (2 * δ) *
        (Real.sqrt (quatMatNormSq (commMat U x u w)) *
          Real.sqrt (quatMatNormSq (commMat U x v w))) := by
  intro A₁ B₁ A₂ B₂
  let M₁ := commMat U x u w * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x u) w) (negDir u)).1
  let N₁ := commMat U x v w * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v)).1
  let M₂ := commMat U x v w * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) u).1
  let N₂ := commMat U x u w * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x u) w) v).1
  have hsm : ∀ (c₁ c₂ : ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℂ),
      quatMatInner ((c₁ : ℂ) • P) ((c₂ : ℂ) • Q) = (c₁ * c₂) * quatMatInner P Q := fun c₁ c₂ P Q => by
    have h1 := quatMatInner_linearity c₁ 0 P 0 ((c₂ : ℂ) • Q)
    have h2 := quatMatInner_linearity c₂ 0 Q 0 P
    simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_mul] at h1 h2
    rw [h1, quatMatInner_comm P _, h2, quatMatInner_comm Q P]; ring
  change |quatMatInner ((ε₁ : ℂ) • M₁) ((ε₂ : ℂ) • N₁) -
    quatMatInner ((ε₂ : ℂ) • M₂) ((ε₁ : ℂ) • N₂)| ≤ _
  rw [hsm, hsm]
  have hfactor : (ε₁ * ε₂) * quatMatInner M₁ N₁ - (ε₂ * ε₁) * quatMatInner M₂ N₂ =
      (ε₁ * ε₂) * (quatMatInner M₁ N₁ - quatMatInner M₂ N₂) := by ring
  rw [hfactor, abs_mul, abs_mul, hε₁, hε₂, one_mul, one_mul]
  -- Evaluate `quatMatInner M₁ N₁`:
  have hip1 : quatMatInner M₁ N₁ =
      quatMatInner (commMat U x u w)
        (commMat U x v w * ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v)).1 *
          (signedLinkSUN U (stepSiteZ4 x w) u).1)) := by
    rw [← quatMatInner_mul_right_unitary M₁ N₁ (signedLinkSUN U (stepSiteZ4 x w) u)]
    have hc1 : M₁ * (signedLinkSUN U (stepSiteZ4 x w) u).1 = commMat U x u w := by
      dsimp [M₁]
      rw [Matrix.mul_assoc, stepSiteZ4_comm x u w, negDir_mul_signedLink_mat, Matrix.mul_one]
    have hc2 : N₁ * (signedLinkSUN U (stepSiteZ4 x w) u).1 =
        commMat U x v w * ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v)).1 *
          (signedLinkSUN U (stepSiteZ4 x w) u).1) := by
      dsimp [N₁]; rw [Matrix.mul_assoc]
    rw [hc1, hc2]
  -- Evaluate `quatMatInner M₂ N₂`:
  have hip2 : quatMatInner M₂ N₂ =
      quatMatInner (commMat U x u w)
        (commMat U x v w * ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) u).1 *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x v) w) u) (negDir v)).1)) := by
    rw [quatMatInner_comm M₂ N₂,
        ← quatMatInner_mul_right_unitary N₂ M₂
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x u) w) v) (negDir v))]
    have hc1 : N₂ * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x u) w) v) (negDir v)).1 =
        commMat U x u w := by
      dsimp [N₂]; rw [Matrix.mul_assoc, signedLink_mul_negDir_mat, Matrix.mul_one]
    have hsite : stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x u) w) v =
        stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x v) w) u := by
      rw [stepSiteZ4_comm (stepSiteZ4 x u) w v, stepSiteZ4_comm x u v,
          stepSiteZ4_comm (stepSiteZ4 x v) u w]
    have hc2 : M₂ * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x u) w) v) (negDir v)).1 =
        commMat U x v w * ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) u).1 *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x v) w) u) (negDir v)).1) := by
      dsimp [M₂]; rw [hsite, Matrix.mul_assoc]
    rw [hc1, hc2]
  rw [hip1, hip2, quatMatInner_comm (commMat U x u w), quatMatInner_comm (commMat U x u w),
      ← quatMatInner_sub_left]
  have hsite_vw : stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v) = stepSiteZ4 x w := by
    rw [stepSiteZ4_comm (stepSiteZ4 x v) w (negDir v), stepSiteZ4_negDir]
  have hcomm_diff :
      commMat U x v w * ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v)).1 *
          (signedLinkSUN U (stepSiteZ4 x w) u).1) -
        commMat U x v w * ((signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x v) w) u).1 *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x v) w) u) (negDir v)).1) =
      commMat U x v w * commMat U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v) u := by
    rw [← Matrix.mul_sub]; congr 1
    unfold commMat; rw [hsite_vw]
  rw [hcomm_diff]
  refine le_trans (quatMatInner_le_sqrt_mul _ _) ?_
  rw [quatMatNormSq_mul_of_isQuatMat (isQuatMat_commMat _ _ _ _) (isQuatMat_commMat _ _ _ _),
      Real.sqrt_mul (quatMatNormSq_nonneg _)]
  have hle : Real.sqrt (quatMatNormSq (commMat U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v) u)) ≤
      Real.sqrt (2 * δ) :=
    Real.sqrt_le_sqrt (quatMatNormSq_commMat_le U hδ _ _ _)
  have h1 : 0 ≤ Real.sqrt (quatMatNormSq (commMat U x v w)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (quatMatNormSq (commMat U x u w)) := Real.sqrt_nonneg _
  calc (Real.sqrt (quatMatNormSq (commMat U x v w)) *
          Real.sqrt (quatMatNormSq (commMat U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v) u))) *
        Real.sqrt (quatMatNormSq (commMat U x u w))
      = Real.sqrt (quatMatNormSq (commMat U (stepSiteZ4 (stepSiteZ4 x v) w) (negDir v) u)) *
          (Real.sqrt (quatMatNormSq (commMat U x u w)) *
            Real.sqrt (quatMatNormSq (commMat U x v w))) := by ring
    _ ≤ Real.sqrt (2 * δ) *
          (Real.sqrt (quatMatNormSq (commMat U x u w)) *
            Real.sqrt (quatMatNormSq (commMat U x v w))) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg h2 h1)

private theorem katoYMat_long_eq (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) (α γ : Fin 4)
    (hq : (fin6ToAxisPair4 q).1 = (α, γ) ∨ (fin6ToAxisPair4 q).1 = (γ, α)) (hl : l = α) :
    ∃ sign_q : ℝ, |sign_q| = 1 ∧
      sign_q = (if (fin6ToAxisPair4 q).1 = (α, γ) then qSign s α * qSign s γ else -(qSign s α * qSign s γ)) ∧
      katoYMat U x s l q = ((sign_q : ℝ) : ℂ) •
        (commMat U x (qDir s α) (qDir s γ) *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x (qDir s α)) (qDir s γ)) (negDir (qDir s α))).1) ∧
      katoR U x s q = Real.sqrt (quatMatNormSq (commMat U x (qDir s α) (qDir s γ))) := by
  have hneq : α ≠ γ := by
    rcases hq with h1 | h2
    · exact ne_of_lt (by simpa [h1] using (fin6ToAxisPair4 q).2)
    · exact (ne_of_lt (by simpa [h2] using (fin6ToAxisPair4 q).2)).symm
  subst l
  rcases hq with h1 | h2
  · refine ⟨qSign s α * qSign s γ, ?_, ?_, ?_, ?_⟩
    · rw [abs_mul]; simp [qSign]
    · simp [h1]
    · unfold katoYMat
      rw [show (fin6ToAxisPair4 q).1.1 = α from congrArg Prod.fst h1,
          show (fin6ToAxisPair4 q).1.2 = γ from congrArg Prod.snd h1]
      simp
    · unfold katoR
      rw [show (fin6ToAxisPair4 q).1.1 = α from congrArg Prod.fst h1,
          show (fin6ToAxisPair4 q).1.2 = γ from congrArg Prod.snd h1]
  · have hnot : ¬ (fin6ToAxisPair4 q).1 = (α, γ) := by
      rw [h2]; intro hc; exact hneq (Prod.mk.inj hc).1.symm
    refine ⟨-(qSign s α * qSign s γ), ?_, ?_, ?_, ?_⟩
    · rw [abs_neg, abs_mul]; simp [qSign]
    · simp [hnot]
    · unfold katoYMat
      rw [show (fin6ToAxisPair4 q).1.1 = γ from congrArg Prod.fst h2,
          show (fin6ToAxisPair4 q).1.2 = α from congrArg Prod.snd h2]
      simp only [hneq, ↓reduceIte]
      rw [commMat_swap U x (qDir s γ) (qDir s α),
          stepSiteZ4_comm x (qDir s γ) (qDir s α)]
      ext i j; simp [mul_comm (qSign s γ) (qSign s α)]
    · unfold katoR
      rw [show (fin6ToAxisPair4 q).1.1 = γ from congrArg Prod.fst h2,
          show (fin6ToAxisPair4 q).1.2 = α from congrArg Prod.snd h2,
          quatMatNormSq_commMat_swap]

private theorem katoYMat_trans_eq (U : LinkField (SUN 2)) (x : SiteZ4) (s : Fin 4 → Bool)
    (l : Fin 4) (q : Fin 6) (α γ : Fin 4)
    (hq : (fin6ToAxisPair4 q).1 = (α, γ) ∨ (fin6ToAxisPair4 q).1 = (γ, α))
    (hlα : l ≠ α) (hlγ : l ≠ γ) :
    let sign_q : ℝ := if (fin6ToAxisPair4 q).1 = (α, γ) then qSign s α * qSign s γ else -(qSign s α * qSign s γ)
    katoYMat U x s l q = ((sign_q : ℝ) : ℂ) •
      (commMat U x (qDir s α) (qDir s γ) *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x (qDir s α)) (qDir s γ)) (qDir s l)).1) := by
  have hneq : α ≠ γ := by
    rcases hq with h1 | h2
    · exact ne_of_lt (by simpa [h1] using (fin6ToAxisPair4 q).2)
    · exact (ne_of_lt (by simpa [h2] using (fin6ToAxisPair4 q).2)).symm
  rcases hq with h1 | h2
  · dsimp only
    simp only [h1, ↓reduceIte]
    unfold katoYMat
    rw [show (fin6ToAxisPair4 q).1.1 = α from congrArg Prod.fst h1,
        show (fin6ToAxisPair4 q).1.2 = γ from congrArg Prod.snd h1]
    simp [hlα, hlγ]
  · have hnot : ¬ (fin6ToAxisPair4 q).1 = (α, γ) := by
      rw [h2]; intro hc; exact hneq (Prod.mk.inj hc).1.symm
    dsimp only
    simp only [hnot, ↓reduceIte]
    unfold katoYMat
    rw [show (fin6ToAxisPair4 q).1.1 = γ from congrArg Prod.fst h2,
        show (fin6ToAxisPair4 q).1.2 = α from congrArg Prod.snd h2]
    simp only [hlγ, hlα, ↓reduceIte]
    rw [commMat_swap U x (qDir s γ) (qDir s α),
        stepSiteZ4_comm x (qDir s γ) (qDir s α)]
    ext i j; simp [mul_comm (qSign s γ) (qSign s α)]

private theorem slotDot_katoY_sub_le (U : LinkField (SUN 2)) {δ : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    (x : SiteZ4) (s : Fin 4 → Bool) (l₁ l₂ : Fin 4) (q₁ q₂ : Fin 6) (γ : Fin 4)
    (hl12 : l₁ ≠ l₂) (hl1g : l₁ ≠ γ) (hl2g : l₂ ≠ γ)
    (hq₁ : (fin6ToAxisPair4 q₁).1 = (l₁, γ) ∨ (fin6ToAxisPair4 q₁).1 = (γ, l₁))
    (hq₂ : (fin6ToAxisPair4 q₂).1 = (l₂, γ) ∨ (fin6ToAxisPair4 q₂).1 = (γ, l₂)) :
    |slotDotQuat (katoY U x s) l₁ q₁ l₂ q₂ - slotDotQuat (katoY U x s) l₁ q₂ l₂ q₁| ≤
      Real.sqrt (2 * δ) * (katoR U x s q₁ * katoR U x s q₂) := by
  have hd1 : slotDotQuat (katoY U x s) l₁ q₁ l₂ q₂ =
      quatMatInner (katoYMat U x s l₁ q₁) (katoYMat U x s l₂ q₂) :=
    quatMatVec_dot_eq_inner (isQuatMat_katoYMat _ _ _ _ _) (isQuatMat_katoYMat _ _ _ _ _)
  have hd2 : slotDotQuat (katoY U x s) l₁ q₂ l₂ q₁ =
      quatMatInner (katoYMat U x s l₁ q₂) (katoYMat U x s l₂ q₁) :=
    quatMatVec_dot_eq_inner (isQuatMat_katoYMat _ _ _ _ _) (isQuatMat_katoYMat _ _ _ _ _)
  rcases katoYMat_long_eq U x s l₁ q₁ l₁ γ hq₁ rfl with ⟨ε₁, hε₁, hε₁_def, hy11, hr1⟩
  rcases katoYMat_long_eq U x s l₂ q₂ l₂ γ hq₂ rfl with ⟨ε₂, hε₂, hε₂_def, hy22, hr2⟩
  have hy12 := katoYMat_trans_eq U x s l₁ q₂ l₂ γ hq₂ hl12 hl1g
  have hy21 := katoYMat_trans_eq U x s l₂ q₁ l₁ γ hq₁ hl12.symm hl2g
  dsimp only at hy12 hy21
  rw [← hε₂_def] at hy12
  rw [← hε₁_def] at hy21
  rw [hd1, hd2, hy11, hy22, hy12, hy21, hr1, hr2]
  exact cross_twist_comm_bound U hδ x (qDir s l₁) (qDir s l₂) (qDir s γ) ε₁ ε₂ hε₁ hε₂

theorem hasBoundedCrossTwist_katoY (U : LinkField (SUN 2)) {δ : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    (x : SiteZ4) (s : Fin 4 → Bool) :
    HasBoundedCrossTwist (katoY U x s) (katoR U x s) (Real.sqrt (2 * δ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact slotDot_katoY_sub_le U hδ x s 0 1 1 3 2 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
  · exact slotDot_katoY_sub_le U hδ x s 0 1 2 4 3 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
  · exact slotDot_katoY_sub_le U hδ x s 0 2 0 3 1 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr rfl)
  · exact slotDot_katoY_sub_le U hδ x s 0 2 2 5 3 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
  · exact slotDot_katoY_sub_le U hδ x s 0 3 0 4 1 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr rfl)
  · exact slotDot_katoY_sub_le U hδ x s 0 3 1 5 2 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr rfl)
  · exact slotDot_katoY_sub_le U hδ x s 1 2 0 1 0 (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr rfl)
  · exact slotDot_katoY_sub_le U hδ x s 1 2 4 5 3 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
  · exact slotDot_katoY_sub_le U hδ x s 1 3 0 2 0 (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr rfl)
  · exact slotDot_katoY_sub_le U hδ x s 1 3 3 5 2 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr rfl)
  · exact slotDot_katoY_sub_le U hδ x s 2 3 1 2 0 (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr rfl)
  · exact slotDot_katoY_sub_le U hδ x s 2 3 3 4 1 (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr rfl)

theorem quadrant_kato_proj_le {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    (x : SiteZ4) (s : Fin 4 → Bool) :
    ∑ l : Fin 4, (∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m * katoY U x s l q m) ^ 2 ≤
      ((2 + Real.sqrt (2 * δ)) / 3 : ℝ) * (∑ q : Fin 6, katoR U x s q ^ 2) *
        (∑ l : Fin 4, ∑ q : Fin 6, quatMatNormSq (katoRawXMat U x s l q)) := by
  have hk := perturbed_two_thirds_kato_quat (katoX U x s) (katoY U x s) (katoR U x s)
    (Real.sqrt (2 * δ)) (Real.sqrt_nonneg _)
    (divVecQuat_katoX_eq_zero hstat x s)
    (biaVecQuat_katoX_eq_zero U x s)
    (katoY_normSq_eq U x s)
    (hasBoundedCrossTwist_katoY U hδ x s)
  refine le_trans hk (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun q _ => quatMatNormSq_katoX_le U x s l q
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => sq_nonneg _)

end TruthMines.Results.YangMills4DStationaryGap
