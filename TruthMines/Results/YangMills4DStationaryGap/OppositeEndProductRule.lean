/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.OppositeEndKato

/-!
# Opposite-End Curvature-Square Product Rule and Weighted Dirichlet Dominance on `ℤ⁴`

Combines the 24-slot Kato arrays from `OppositeEndKato` across all 16 hypercube quadrants to prove
`siteH2_shift_sub_eq`, `sum_siteANum_sq_le`, `sum_siteBNum_sq_le`, `tsum_weighted_siteDStar_le`,
and `tsum_weighted_siteH_diff_sq_le`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-! ### 4. Opposite-End Product Rule and Perturbed `(2 + M) / 3` Kato Bounds -/

def quadEquivBool4 : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun p
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2.1
    | 3 => p.2.2.2
  invFun s := (s 0, s 1, s 2, s 3)
  left_inv p := by rcases p with ⟨b0, b1, b2, b3⟩; rfl
  right_inv s := by ext i; fin_cases i <;> rfl

/-- Symmetrized Kato slot numerator `(A_num)_{x, l} = h_x A_{x, l}`. -/
noncomputable def siteANum (U : LinkField (SUN 2)) (x : SiteZ4) (l : Fin 4) : ℝ :=
  (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
    (∑ m : Fin 4, katoX U x s l q m * katoY U x s l q m) / katoDenom U x s l q

/-- Transverse endpoint-skew numerator `(B_num)_{x, l} = h_x B_{x, l}`. -/
noncomputable def siteBNum (U : LinkField (SUN 2)) (x : SiteZ4) (l : Fin 4) : ℝ :=
  (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
    if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0
    else qSign s l * (∑ m : Fin 4, katoX U x s l q m * katoY U x s l q m)

/-- Local unprojected Kato Dirichlet density `D_{*, x}`. -/
noncomputable def siteDStar (U : LinkField (SUN 2)) (x : SiteZ4) : ℝ :=
  (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ l : Fin 4, ∑ q : Fin 6,
    quatMatNormSq (katoRawXMat U x s l q)

theorem siteDStar_nonneg (U : LinkField (SUN 2)) (x : SiteZ4) : 0 ≤ siteDStar U x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => quatMatNormSq_nonneg _)

theorem katoDenom_ge_one_sub (U : LinkField (SUN 2)) {δ : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    (x : SiteZ4) (s : Fin 4 → Bool) (l : Fin 4) (q : Fin 6) :
    1 - δ ≤ katoDenom U x s l q ∧ katoDenom U x s l q ≤ 1 := by
  let p0 : PlaquetteZ4 := ⟨(x, 0, 1), show (0 : Fin 4) < 1 by decide⟩
  have hδ_nn : 0 ≤ δ := le_trans (plaquetteDefectZ4_nonneg (by decide) U p0) (hδ p0)
  unfold katoDenom; dsimp only
  split_ifs
  · have h1 := quatMatNormSq_commMat_le U hδ x (qDir s (fin6ToAxisPair4 q).1.1)
      (qDir s (fin6ToAxisPair4 q).1.2)
    have h2 := quatMatNormSq_commMat_le U hδ x (negDir (qDir s (fin6ToAxisPair4 q).1.1))
      (qDir s (fin6ToAxisPair4 q).1.2)
    have hn1 := quatMatNormSq_nonneg (commMat U x (qDir s (fin6ToAxisPair4 q).1.1)
      (qDir s (fin6ToAxisPair4 q).1.2))
    have hn2 := quatMatNormSq_nonneg (commMat U x (negDir (qDir s (fin6ToAxisPair4 q).1.1))
      (qDir s (fin6ToAxisPair4 q).1.2))
    constructor <;> linarith
  · have h1 := quatMatNormSq_commMat_le U hδ x (qDir s (fin6ToAxisPair4 q).1.1)
      (qDir s (fin6ToAxisPair4 q).1.2)
    have h2 := quatMatNormSq_commMat_le U hδ x (qDir s (fin6ToAxisPair4 q).1.1)
      (negDir (qDir s (fin6ToAxisPair4 q).1.2))
    have hn1 := quatMatNormSq_nonneg (commMat U x (qDir s (fin6ToAxisPair4 q).1.1)
      (qDir s (fin6ToAxisPair4 q).1.2))
    have hn2 := quatMatNormSq_nonneg (commMat U x (qDir s (fin6ToAxisPair4 q).1.1)
      (negDir (qDir s (fin6ToAxisPair4 q).1.2)))
    constructor <;> linarith
  · exact ⟨by linarith, le_refl 1⟩

theorem sum_quad_two_axes (q : Fin 6) (g : Bool → Bool → ℝ) :
    (∑ s : Fin 4 → Bool, g (s (fin6ToAxisPair4 q).1.1) (s (fin6ToAxisPair4 q).1.2)) =
      4 * ∑ b₁ : Bool, ∑ b₂ : Bool, g b₁ b₂ := by
  rw [← Equiv.sum_comp quadEquivBool4
    (fun s => g (s (fin6ToAxisPair4 q).1.1) (s (fin6ToAxisPair4 q).1.2))]
  simp only [Fintype.sum_prod_type]
  fin_cases q <;>
    simp only [quadEquivBool4, Equiv.coe_fn_mk, fin6ToAxisPair4, Fintype.sum_bool] <;> ring

theorem siteH2_eq_fin6_sum (U : LinkField (SUN 2)) (z : SiteZ4) :
    siteH2 U z = ∑ q : Fin 6, (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
      quatMatNormSq (commMat U z (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)) := by
  unfold siteH2
  simp only [Fintype.sum_prod_type]
  have hreord : (∑ x : Bool, ∑ y : Fin 4, ∑ x_1 : Bool, ∑ y_1 : Fin 4,
      quatMatNormSq (commMat U z (x, y) (x_1, y_1))) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ b₁ : Bool, ∑ b₂ : Bool,
        quatMatNormSq (commMat U z (b₁, μ) (b₂, ν)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    calc (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ ν : Fin 4, quatMatNormSq (commMat U z (b₁, μ) (b₂, ν)))
        = ∑ b₁ : Bool, ∑ ν : Fin 4, ∑ b₂ : Bool, quatMatNormSq (commMat U z (b₁, μ) (b₂, ν)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ν : Fin 4, ∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U z (b₁, μ) (b₂, ν)) :=
          Finset.sum_comm
  rw [hreord]
  let G (μ ν : Fin 4) : ℝ := ∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U z (b₁, μ) (b₂, ν))
  have hG0 : ∀ μ : Fin 4, G μ μ = 0 := fun μ => by
    dsimp [G]
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    rw [commMat_eq_zero_of_axis_eq U z (a := (b₁, μ)) (b := (b₂, μ)) rfl]
    unfold quatMatNormSq quatMatInner; rw [Matrix.trace_fin_two]; simp
  have hGsym : ∀ μ ν : Fin 4, G ν μ = G μ ν := fun μ ν => by
    dsimp [G]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      (quatMatNormSq_commMat_swap U z (b₂, ν) (b₁, μ)).symm
  change (1 / 8 : ℝ) * (∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν) =
    ∑ q : Fin 6, (1 / 4 : ℝ) * G (fin6ToAxisPair4 q).1.1 (fin6ToAxisPair4 q).1.2
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, fin6ToAxisPair4, hG0,
    hGsym 1 0, hGsym 2 0, hGsym 3 0, hGsym 2 1, hGsym 3 1, hGsym 3 2]
  ring

theorem sum_katoR_sq_eq (U : LinkField (SUN 2)) (x : SiteZ4) :
    (∑ s : Fin 4 → Bool, ∑ q : Fin 6, katoR U x s q ^ 2) = 16 * siteH2 U x := by
  rw [Finset.sum_comm, siteH2_eq_fin6_sum U x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hsq : ∀ s : Fin 4 → Bool,
      katoR U x s q ^ 2 =
        quatMatNormSq (commMat U x (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
          (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)) := fun s =>
    Real.sq_sqrt (quatMatNormSq_nonneg _)
  simp_rw [hsq]
  rw [sum_quad_two_axes q (fun b₁ b₂ =>
    quatMatNormSq (commMat U x (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)))]
  ring

private theorem transverse_diff_eq (U : LinkField (SUN 2)) (x : SiteZ4) (l : Fin 4)
    (a b : SignedDir) :
    quatMatNormSq (commMat U (shiftSiteZ4 x l) a b) - quatMatNormSq (commMat U x a b) =
      quatMatInner (jacMat U x (true, l) a b)
        (commMat U x a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, l)).1) -
      quatMatInner (jacMat U (shiftSiteZ4 x l) (false, l) a b)
        (commMat U (shiftSiteZ4 x l) a b *
          (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 (shiftSiteZ4 x l) a) b) (false, l)).1) := by
  let x₁ := shiftSiteZ4 x l
  let UJ := (signedLinkSUN U x (true, l)).1 * commMat U x₁ a b
  let VJ := commMat U x a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, l)).1
  have hU_norm : quatMatNormSq UJ = quatMatNormSq (commMat U x₁ a b) :=
    quatMatInner_mul_left_unitary (signedLinkSUN U x (true, l)) _ _
  have hV_norm : quatMatNormSq VJ = quatMatNormSq (commMat U x a b) :=
    quatMatInner_mul_right_unitary _ _ (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, l))
  have hJ0 : jacMat U x (true, l) a b = UJ - VJ := rfl
  have hend1 : quatMatInner (jacMat U x₁ (false, l) a b)
      (commMat U x₁ a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x₁ a) b) (false, l)).1) =
      quatMatInner (VJ - UJ) UJ := by
    rw [← quatMatInner_mul_left_unitary (signedLinkSUN U x (true, l)),
        ← quatMatInner_mul_right_unitary _ _ (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, l))]
    have hs1 : stepSiteZ4 x₁ (false, l) = x := unShiftSiteZ4_shiftSiteZ4 x l
    have hs2 : stepSiteZ4 (stepSiteZ4 x₁ a) b =
        stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x a) b) (true, l) := by
      change stepSiteZ4 (stepSiteZ4 (stepSiteZ4 x (true, l)) a) b = _
      rw [stepSiteZ4_comm x (true, l) a, stepSiteZ4_comm (stepSiteZ4 x a) (true, l) b]
    have hcL : (signedLinkSUN U x (true, l)).1 * (signedLinkSUN U x₁ (false, l)).1 = 1 :=
      signedLink_mul_negDir_mat U x (true, l)
    have hcR : (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x₁ a) b) (false, l)).1 *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, l)).1 = 1 := by
      rw [hs2]; exact negDir_mul_signedLink_mat U (stepSiteZ4 (stepSiteZ4 x a) b) (true, l)
    have harg2 : (signedLinkSUN U x (true, l)).1 *
        (commMat U x₁ a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x₁ a) b) (false, l)).1) *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, l)).1 = UJ := by
      dsimp [UJ]
      rw [Matrix.mul_assoc (signedLinkSUN U x (true, l)).1,
          Matrix.mul_assoc (commMat U x₁ a b), hcR, Matrix.mul_one]
    have harg1 : (signedLinkSUN U x (true, l)).1 * jacMat U x₁ (false, l) a b *
        (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, l)).1 = VJ - UJ := by
      unfold jacMat
      rw [hs1, Matrix.mul_sub, Matrix.sub_mul,
          ← Matrix.mul_assoc (signedLinkSUN U x (true, l)).1 (signedLinkSUN U x₁ (false, l)).1,
          hcL, Matrix.one_mul, harg2]
    rw [harg1, harg2]
  rw [hend1, hJ0, ← hU_norm, ← hV_norm, quatMatInner_sub_left, quatMatInner_sub_left,
      quatMatInner_comm VJ UJ]
  unfold quatMatNormSq
  ring

private theorem longitudinal_left_diff_eq (U : LinkField (SUN 2)) {δ : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    (z : SiteZ4) (i : Fin 4) (b : SignedDir) :
    let ap : SignedDir := (true, i)
    let am : SignedDir := (false, i)
    let denom : ℝ := 1 - (1 / 4 : ℝ) *
      (quatMatNormSq (commMat U z ap b) + quatMatNormSq (commMat U z am b))
    (quatMatInner (projPerpMat (-jacMat U z am ap b) (signedLinkSUN U z b).1)
        (commMat U z ap b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z ap) b) am).1) +
     quatMatInner (projPerpMat (-jacMat U z ap am b) (signedLinkSUN U z b).1)
        (-(commMat U z am b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z am) b) ap).1))) / denom =
    quatMatNormSq (commMat U z ap b) - quatMatNormSq (commMat U z am b) := by
  intro ap am denom
  have hp0 : 0 ≤ δ := le_trans
    (plaquetteDefectZ4_nonneg (by decide) U ⟨(z, 0, 1), show (0 : Fin 4) < 1 by decide⟩)
    (hδ ⟨(z, 0, 1), show (0 : Fin 4) < 1 by decide⟩)
  have hden_pos : 0 < denom := by
    have h1 := quatMatNormSq_commMat_le U hδ z ap b
    have h2 := quatMatNormSq_commMat_le U hδ z am b
    dsimp [denom]; linarith
  have hsymJ : jacMat U z ap am b = jacMat U z am ap b :=
    (jacMat_negDir_self_eq U z ap b).symm
  rw [hsymJ]
  let P_p := signedPlaquetteSUN U z ap b
  let P_m := signedPlaquetteSUN U z am b
  let M_p : Matrix (Fin 2) (Fin 2) ℂ := P_p.1 - 1
  let M_m : Matrix (Fin 2) (Fin 2) ℂ := P_m.1 - 1
  let Tb := signedLinkSUN U z b
  -- Right-multiply by `Tb⁻¹` (an isometry of quatMatInner):
  have hY_mul : ∀ a : SignedDir,
      (commMat U z a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z a) b) (negDir a)).1) *
        (Tb⁻¹).1 = (signedPlaquetteSUN U z a b).1 - 1 := by
    intro a
    rw [commMat_eq_plaquette_sub_one_mul U z a b, stepSiteZ4_comm z a b,
        signedLinkSUN_negDir, Submonoid.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have hc1 : (signedLinkSUN U (stepSiteZ4 z b) a).1 *
        (((signedLinkSUN U (stepSiteZ4 z b) a)⁻¹).1 * (Tb⁻¹).1) = (Tb⁻¹).1 := by
      rw [← Matrix.mul_assoc,
          show (signedLinkSUN U (stepSiteZ4 z b) a).1 *
            ((signedLinkSUN U (stepSiteZ4 z b) a)⁻¹).1 = 1 from
            congrArg Subtype.val (mul_inv_cancel (signedLinkSUN U (stepSiteZ4 z b) a)),
          Matrix.one_mul]
    have hc2 : Tb.1 * (Tb⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel Tb)
    rw [Matrix.mul_assoc Tb.1, hc1, hc2, Matrix.mul_one]
  have hX_mul : projPerpMat (-jacMat U z am ap b) Tb.1 * (Tb⁻¹).1 =
      projPerpMat (M_p + M_m) 1 := by
    unfold projPerpMat
    have hjm := jacMat_mul_inv_eq U z ap b
    have hneg_jm : (-jacMat U z am ap b) * (Tb⁻¹).1 = M_p + M_m := by
      change (-jacMat U z (negDir ap) ap b) * (Tb⁻¹).1 = _
      rw [Matrix.neg_mul, hjm]
      simp only [M_p, M_m, P_p, P_m, am, ap, negDir, Bool.not_true]; abel
    have hip_eq : quatMatInner (-jacMat U z am ap b) Tb.1 = quatMatInner (M_p + M_m) 1 := by
      rw [← quatMatInner_mul_right_unitary (-jacMat U z am ap b) Tb.1 Tb⁻¹,
          hneg_jm, show Tb.1 * (Tb⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel Tb)]
    rw [Matrix.sub_mul, hneg_jm, hip_eq, Matrix.smul_mul,
        show Tb.1 * (Tb⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel Tb)]
  have hip_comb :
      quatMatInner (projPerpMat (-jacMat U z am ap b) Tb.1)
        (commMat U z ap b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z ap) b) am).1) +
      quatMatInner (projPerpMat (-jacMat U z am ap b) Tb.1)
        (-(commMat U z am b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z am) b) ap).1)) =
      quatMatInner (projPerpMat (M_p + M_m) 1) (M_p - M_m) := by
    rw [← quatMatInner_mul_right_unitary (projPerpMat (-jacMat U z am ap b) Tb.1) _ Tb⁻¹,
        ← quatMatInner_mul_right_unitary (projPerpMat (-jacMat U z am ap b) Tb.1) (-_) Tb⁻¹,
        hX_mul, Matrix.neg_mul]
    have hyp : (commMat U z ap b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z ap) b) am).1) *
        (Tb⁻¹).1 = M_p := hY_mul ap
    have hym : (commMat U z am b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z am) b) ap).1) *
        (Tb⁻¹).1 = M_m := hY_mul am
    rw [hyp, hym, quatMatInner_comm _ M_p, quatMatInner_comm _ (-M_m)]
    have hadd := quatMatInner_sub_left M_p M_m (projPerpMat (M_p + M_m) 1)
    have hneg_m := quatMatInner_linearity 0 (-1) M_p M_m (projPerpMat (M_p + M_m) 1)
    simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul, zero_mul, neg_mul, one_mul] at hneg_m
    rw [hneg_m, ← sub_eq_add_neg, ← hadd, quatMatInner_comm]
  rw [hip_comb]
  -- Evaluate `<proj_1(M_p + M_m), M_p - M_m>` in 4 lines:
  let dp : ℝ := 1 - su2Re P_p
  let dm : ℝ := 1 - su2Re P_m
  have hnp : quatMatNormSq M_p = 2 * dp := by
    dsimp [M_p, dp]
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : SUN 2).1 from rfl,
        quatMatNormSq_sub_unitary P_p 1]
    simp
  have hnm : quatMatNormSq M_m = 2 * dm := by
    dsimp [M_m, dm]
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : SUN 2).1 from rfl,
        quatMatNormSq_sub_unitary P_m 1]
    simp
  have hcp : quatMatNormSq (commMat U z ap b) = 2 * dp := quatMatNormSq_commMat_eq U z ap b
  have hcm : quatMatNormSq (commMat U z am b) = 2 * dm := quatMatNormSq_commMat_eq U z am b
  have hip1 : ∀ P : SUN 2, quatMatInner (P.1 - 1) 1 = -(1 - su2Re P) := by
    intro P
    unfold quatMatInner su2Re
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_one]
    simp; ring
  have hval : quatMatInner (projPerpMat (M_p + M_m) 1) (M_p - M_m) =
      (2 * dp - 2 * dm) * denom := by
    unfold projPerpMat
    have h1 := quatMatInner_linearity 1 1 M_p M_m 1
    simp only [Complex.ofReal_one, one_smul, one_mul] at h1
    rw [h1, hip1 P_p, hip1 P_m]
    have hdiff_ip : quatMatInner (M_p + M_m) (M_p - M_m) = 2 * dp - 2 * dm := by
      have ha := quatMatInner_linearity 1 1 M_p M_m (M_p - M_m)
      simp only [Complex.ofReal_one, one_smul, one_mul] at ha
      rw [ha, quatMatInner_comm M_p (M_p - M_m), quatMatInner_sub_left M_p M_m M_p,
          quatMatInner_comm M_m (M_p - M_m), quatMatInner_sub_left M_p M_m M_m,
          quatMatInner_comm M_m M_p]
      change (quatMatNormSq M_p - quatMatInner M_p M_m) +
        (quatMatInner M_p M_m - quatMatNormSq M_m) = _
      rw [hnp, hnm]; ring
    have h1_diff : quatMatInner 1 (M_p - M_m) = (-dp) - (-dm) := by
      rw [quatMatInner_comm, quatMatInner_sub_left M_p M_m 1, hip1 P_p, hip1 P_m]
    have hsmul1 := quatMatInner_linearity (-dp + -dm) 0 1 0 (M_p - M_m)
    simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_mul] at hsmul1
    rw [quatMatInner_sub_left (M_p + M_m) (((-dp + -dm : ℝ) : ℂ) • 1) (M_p - M_m)]
    change quatMatInner (M_p + M_m) (M_p - M_m) -
      quatMatInner (((-dp + -dm : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (M_p - M_m) = _
    rw [hsmul1, hdiff_ip, h1_diff]
    dsimp [denom]; rw [hcp, hcm]; ring
  rw [hval, hcp, hcm, mul_div_cancel_right₀ _ (ne_of_gt hden_pos)]

theorem sum_quad_three_axes {l : Fin 4} {q : Fin 6}
    (hli : l ≠ (fin6ToAxisPair4 q).1.1) (hlj : l ≠ (fin6ToAxisPair4 q).1.2)
    (g : Bool → Bool → Bool → ℝ) :
    (∑ s : Fin 4 → Bool, g (s l) (s (fin6ToAxisPair4 q).1.1) (s (fin6ToAxisPair4 q).1.2)) =
      2 * ∑ b_l : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, g b_l b₁ b₂ := by
  rw [← Equiv.sum_comp quadEquivBool4
    (fun s => g (s l) (s (fin6ToAxisPair4 q).1.1) (s (fin6ToAxisPair4 q).1.2))]
  simp only [Fintype.sum_prod_type]
  fin_cases l <;> fin_cases q <;>
    (first
      | exact absurd rfl hli
      | exact absurd rfl hlj
      | (simp only [quadEquivBool4, Equiv.coe_fn_mk, fin6ToAxisPair4, Fintype.sum_bool]; ring))

theorem quatMatInner_smul_both (r₁ r₂ : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner ((r₁ : ℂ) • A) ((r₂ : ℂ) • B) = (r₁ * r₂) * quatMatInner A B := by
  have h1 := quatMatInner_linearity r₁ 0 A 0 ((r₂ : ℂ) • B)
  have h2 := quatMatInner_linearity r₂ 0 B 0 A
  simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_mul] at h1 h2
  rw [h1, quatMatInner_comm A ((r₂ : ℂ) • B), h2, quatMatInner_comm B A, mul_assoc]

/-- **Fundamental Opposite-End Curvature-Square Product Rule**:
For `δ < 1` and `∀ p, plaquetteDefectZ4 U p ≤ δ`,
`siteH2 U (x + e_l) - siteH2 U x = (siteANum U x l + siteBNum U x l) + (siteANum U (x + e_l) l - siteBNum U (x + e_l) l)`. -/
theorem siteH2_shift_sub_eq (U : LinkField (SUN 2)) {δ : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    (x : SiteZ4) (l : Fin 4) :
    siteH2 U (shiftSiteZ4 x l) - siteH2 U x =
      (siteANum U x l + siteBNum U x l) +
        (siteANum U (shiftSiteZ4 x l) l - siteBNum U (shiftSiteZ4 x l) l) := by
  let x₁ := shiftSiteZ4 x l
  rw [siteH2_eq_fin6_sum U x₁, siteH2_eq_fin6_sum U x, ← Finset.sum_sub_distrib]
  unfold siteANum siteBNum
  have hdot : ∀ (z : SiteZ4) (s : Fin 4 → Bool) (q : Fin 6),
      (∑ m : Fin 4, katoX U z s l q m * katoY U z s l q m) =
        quatMatInner (katoXMat U z s l q) (katoYMat U z s l q) := fun z s q =>
    quatMatVec_dot_eq_inner (isQuatMat_katoXMat U z s l q) (isQuatMat_katoYMat U z s l q)
  simp_rw [hdot]
  have hrhs_reord :
      ((1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
          quatMatInner (katoXMat U x s l q) (katoYMat U x s l q) / katoDenom U x s l q +
        (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
          if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0
          else qSign s l * quatMatInner (katoXMat U x s l q) (katoYMat U x s l q)) +
      ((1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
          quatMatInner (katoXMat U x₁ s l q) (katoYMat U x₁ s l q) / katoDenom U x₁ s l q -
        (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
          if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0
          else qSign s l * quatMatInner (katoXMat U x₁ s l q) (katoYMat U x₁ s l q)) =
      ∑ q : Fin 6, (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool,
        ((quatMatInner (katoXMat U x s l q) (katoYMat U x s l q) / katoDenom U x s l q +
          (if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0
           else qSign s l * quatMatInner (katoXMat U x s l q) (katoYMat U x s l q))) +
         (quatMatInner (katoXMat U x₁ s l q) (katoYMat U x₁ s l q) / katoDenom U x₁ s l q -
          (if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0
           else qSign s l * quatMatInner (katoXMat U x₁ s l q) (katoYMat U x₁ s l q)))) := by
    rw [Finset.sum_comm (f := fun s q => quatMatInner (katoXMat U x s l q) (katoYMat U x s l q) / katoDenom U x s l q),
        Finset.sum_comm (f := fun s q => if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0 else qSign s l * quatMatInner (katoXMat U x s l q) (katoYMat U x s l q)),
        Finset.sum_comm (f := fun s q => quatMatInner (katoXMat U x₁ s l q) (katoYMat U x₁ s l q) / katoDenom U x₁ s l q),
        Finset.sum_comm (f := fun s q => if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0 else qSign s l * quatMatInner (katoXMat U x₁ s l q) (katoYMat U x₁ s l q))]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hrhs_reord]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hij_ne : (fin6ToAxisPair4 q).1.1 ≠ (fin6ToAxisPair4 q).1.2 := ne_of_lt (fin6ToAxisPair4 q).2
  by_cases hli : l = (fin6ToAxisPair4 q).1.1
  · -- Case 1: longitudinal l = i
    have hcond : l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 := Or.inl hli
    simp only [hcond, ↓reduceIte, add_zero, sub_zero]
    have hsite_eval : ∀ z : SiteZ4,
        (∑ s : Fin 4 → Bool,
          quatMatInner (katoXMat U z s l q) (katoYMat U z s l q) / katoDenom U z s l q) =
        4 * ∑ b₂ : Bool,
          (quatMatNormSq (commMat U z (true, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)) -
            quatMatNormSq (commMat U z (false, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))) := by
      intro z
      have hterm_s : ∀ s : Fin 4 → Bool,
          quatMatInner (katoXMat U z s l q) (katoYMat U z s l q) / katoDenom U z s l q =
          (boolSign (s (fin6ToAxisPair4 q).1.1) *
            quatMatInner
              (projPerpMat (-jacMat U z (negDir (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                (signedLinkSUN U z (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)).1)
              (commMat U z (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) *
                (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z
                  (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                  (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                  (negDir (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))).1)) /
          (1 - (1 / 4 : ℝ) *
            (quatMatNormSq (commMat U z (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
              (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)) +
              quatMatNormSq (commMat U z (negDir (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)))) := by
        intro s
        unfold katoXMat katoRawXMat katoYMat katoDenom
        simp only [hli, ↓reduceIte, qDir, qSign]
        congr 1
        have hpx : projPerpMat (((-boolSign (s (fin6ToAxisPair4 q).1.2) : ℝ) : ℂ) •
            jacMat U z (negDir (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
              (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
              (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
              (signedLinkSUN U z (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)).1 =
            ((boolSign (s (fin6ToAxisPair4 q).1.2) : ℝ) : ℂ) •
              projPerpMat (-jacMat U z (negDir (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                (signedLinkSUN U z (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)).1 := by
          rw [projPerpMat_real_smul, Complex.ofReal_neg, neg_smul, ← smul_neg, ← projPerpMat_neg]
        rw [hpx, quatMatInner_smul_both]
        have hsign : boolSign (s (fin6ToAxisPair4 q).1.2) *
            (boolSign (s (fin6ToAxisPair4 q).1.1) * boolSign (s (fin6ToAxisPair4 q).1.2)) =
            boolSign (s (fin6ToAxisPair4 q).1.1) := by
          calc boolSign (s (fin6ToAxisPair4 q).1.2) *
                (boolSign (s (fin6ToAxisPair4 q).1.1) * boolSign (s (fin6ToAxisPair4 q).1.2))
              = boolSign (s (fin6ToAxisPair4 q).1.1) * boolSign (s (fin6ToAxisPair4 q).1.2) ^ 2 := by ring
            _ = boolSign (s (fin6ToAxisPair4 q).1.1) := by rw [boolSign_sq, mul_one]
        rw [hsign]
      simp_rw [hterm_s]
      rw [sum_quad_two_axes q (fun b₁ b₂ =>
        (boolSign b₁ *
          quatMatInner
            (projPerpMat (-jacMat U z (negDir (b₁, (fin6ToAxisPair4 q).1.1))
              (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))
              (signedLinkSUN U z (b₂, (fin6ToAxisPair4 q).1.2)).1)
            (commMat U z (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2) *
              (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (b₁, (fin6ToAxisPair4 q).1.1))
                (b₂, (fin6ToAxisPair4 q).1.2)) (negDir (b₁, (fin6ToAxisPair4 q).1.1))).1)) /
        (1 - (1 / 4 : ℝ) *
          (quatMatNormSq (commMat U z (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)) +
            quatMatNormSq (commMat U z (negDir (b₁, (fin6ToAxisPair4 q).1.1))
              (b₂, (fin6ToAxisPair4 q).1.2)))))]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Fintype.sum_bool]
      simp only [boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
        negDir, Bool.not_true, Bool.not_false]
      let i := (fin6ToAxisPair4 q).1.1
      let j := (fin6ToAxisPair4 q).1.2
      have hden_comm :
          1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U z (false, i) (b₂, j)) +
            quatMatNormSq (commMat U z (true, i) (b₂, j))) =
          1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U z (true, i) (b₂, j)) +
            quatMatNormSq (commMat U z (false, i) (b₂, j))) := by ring
      have hneg_in :
          -(quatMatInner (projPerpMat (-jacMat U z (true, i) (false, i) (b₂, j))
              (signedLinkSUN U z (b₂, j)).1)
            (commMat U z (false, i) (b₂, j) *
              (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (false, i)) (b₂, j)) (true, i)).1)) =
          quatMatInner (projPerpMat (-jacMat U z (true, i) (false, i) (b₂, j))
              (signedLinkSUN U z (b₂, j)).1)
            (-(commMat U z (false, i) (b₂, j) *
              (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (false, i)) (b₂, j)) (true, i)).1)) := by
        have hlin := quatMatInner_linearity 0 (-1) 0
          (commMat U z (false, i) (b₂, j) *
            (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (false, i)) (b₂, j)) (true, i)).1)
          (projPerpMat (-jacMat U z (true, i) (false, i) (b₂, j)) (signedLinkSUN U z (b₂, j)).1)
        simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_neg, Complex.ofReal_one,
          neg_smul, one_smul, zero_mul, neg_mul, one_mul] at hlin
        rw [quatMatInner_comm _ (-_), hlin, quatMatInner_comm]
      change _ / (1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U z (true, i) (b₂, j)) +
          quatMatNormSq (commMat U z (false, i) (b₂, j)))) +
        _ / (1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U z (false, i) (b₂, j)) +
          quatMatNormSq (commMat U z (true, i) (b₂, j)))) = _
      rw [hden_comm, ← add_div, hneg_in]
      exact longitudinal_left_diff_eq U hδ hδ_lt z i (b₂, j)
    rw [Finset.sum_add_distrib, hsite_eval x, hsite_eval x₁]
    let i := (fin6ToAxisPair4 q).1.1
    let j := (fin6ToAxisPair4 q).1.2
    have hx₁_eq : x₁ = stepSiteZ4 x (true, i) := by dsimp [x₁, i]; rw [hli]; rfl
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hstep_cancel : ∀ b₂ : Bool,
        (quatMatNormSq (commMat U x (true, i) (b₂, j)) -
          quatMatNormSq (commMat U x (false, i) (b₂, j))) +
        (quatMatNormSq (commMat U x₁ (true, i) (b₂, j)) -
          quatMatNormSq (commMat U x₁ (false, i) (b₂, j))) =
        ∑ b₁ : Bool,
          (quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j)) -
            quatMatNormSq (commMat U x (b₁, i) (b₂, j))) := by
      intro b₂
      rw [Fintype.sum_bool]
      have hst : quatMatNormSq (commMat U x₁ (false, i) (b₂, j)) =
          quatMatNormSq (commMat U x (true, i) (b₂, j)) := by
        rw [hx₁_eq]; exact quatMatNormSq_commMat_step_left U x (true, i) (b₂, j)
      linarith
    change (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j)) -
        (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U x (b₁, i) (b₂, j)) =
      (1 / 16 : ℝ) * (4 * ∑ b₂ : Bool,
        ((quatMatNormSq (commMat U x (true, i) (b₂, j)) -
            quatMatNormSq (commMat U x (false, i) (b₂, j))) +
          (quatMatNormSq (commMat U x₁ (true, i) (b₂, j)) -
            quatMatNormSq (commMat U x₁ (false, i) (b₂, j)))))
    have hrhs_c1 : ∑ b₂ : Bool,
        ((quatMatNormSq (commMat U x (true, i) (b₂, j)) -
            quatMatNormSq (commMat U x (false, i) (b₂, j))) +
          (quatMatNormSq (commMat U x₁ (true, i) (b₂, j)) -
            quatMatNormSq (commMat U x₁ (false, i) (b₂, j)))) =
        (∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j))) -
          (∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U x (b₁, i) (b₂, j))) := by
      rw [Finset.sum_congr rfl fun b₂ _ => hstep_cancel b₂, Finset.sum_comm]
      simp_rw [Finset.sum_sub_distrib]
    rw [hrhs_c1]
    ring
  · by_cases hlj : l = (fin6ToAxisPair4 q).1.2
    · -- Case 2: longitudinal l = j
      have hcond : l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 := Or.inr hlj
      simp only [hcond, ↓reduceIte, add_zero, sub_zero]
      have hsite_eval : ∀ z : SiteZ4,
          (∑ s : Fin 4 → Bool,
            quatMatInner (katoXMat U z s l q) (katoYMat U z s l q) / katoDenom U z s l q) =
          4 * ∑ b₁ : Bool,
            (quatMatNormSq (commMat U z (b₁, (fin6ToAxisPair4 q).1.1) (true, (fin6ToAxisPair4 q).1.2)) -
              quatMatNormSq (commMat U z (b₁, (fin6ToAxisPair4 q).1.1) (false, (fin6ToAxisPair4 q).1.2))) := by
        intro z
        have hterm_s : ∀ s : Fin 4 → Bool,
            quatMatInner (katoXMat U z s l q) (katoYMat U z s l q) / katoDenom U z s l q =
            (boolSign (s (fin6ToAxisPair4 q).1.2) *
              quatMatInner
                (projPerpMat (-jacMat U z (negDir (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                  (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)
                  (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                  (signedLinkSUN U z (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)).1)
                (commMat U z (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)
                  (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1) *
                  (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z
                    (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                    (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                    (negDir (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))).1)) /
            (1 - (1 / 4 : ℝ) *
              (quatMatNormSq (commMat U z (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)
                (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)) +
                quatMatNormSq (commMat U z (negDir (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                  (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)))) := by
          intro s
          unfold katoXMat katoRawXMat katoYMat katoDenom
          simp only [hlj, hij_ne.symm, ↓reduceIte, qDir, qSign]
          let i := (fin6ToAxisPair4 q).1.1
          let j := (fin6ToAxisPair4 q).1.2
          change _ / (1 - (1 / 4 : ℝ) *
            (quatMatNormSq (commMat U z (s i, i) (s j, j)) +
              quatMatNormSq (commMat U z (s i, i) (negDir (s j, j))))) = _
          rw [quatMatNormSq_commMat_swap U z (s i, i) (s j, j),
              quatMatNormSq_commMat_swap U z (s i, i) (negDir (s j, j))]
          congr 1
          change quatMatInner
            (projPerpMat (((boolSign (s i) : ℝ) : ℂ) • jacMat U z (negDir (s j, j)) (s j, j) (s i, i))
              (signedLinkSUN U z (s i, i)).1)
            (((boolSign (s i) * boolSign (s j) : ℝ) : ℂ) •
              (commMat U z (s i, i) (s j, j) *
                (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (s i, i)) (s j, j)) (negDir (s j, j))).1)) = _
          rw [projPerpMat_real_smul,
              commMat_swap U z (s j, j) (s i, i),
              stepSiteZ4_comm z (s i, i) (s j, j),
              Matrix.neg_mul, smul_neg]
          have hpx : ((boolSign (s i) : ℝ) : ℂ) •
              projPerpMat (jacMat U z (negDir (s j, j)) (s j, j) (s i, i))
                (signedLinkSUN U z (s i, i)).1 =
              ((-boolSign (s i) : ℝ) : ℂ) •
                projPerpMat (-jacMat U z (negDir (s j, j)) (s j, j) (s i, i))
                  (signedLinkSUN U z (s i, i)).1 := by
            rw [projPerpMat_neg, Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
          rw [show -(((boolSign (s i) * boolSign (s j) : ℝ) : ℂ) •
                (commMat U z (s j, j) (s i, i) *
                  (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (s j, j)) (s i, i))
                    (negDir (s j, j))).1)) =
              ((-(boolSign (s i) * boolSign (s j)) : ℝ) : ℂ) •
                (commMat U z (s j, j) (s i, i) *
                  (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (s j, j)) (s i, i))
                    (negDir (s j, j))).1) by rw [Complex.ofReal_neg, neg_smul]]
          rw [hpx, quatMatInner_smul_both]
          have hsign : (-boolSign (s i)) * (-(boolSign (s i) * boolSign (s j))) = boolSign (s j) := by
            calc (-boolSign (s i)) * (-(boolSign (s i) * boolSign (s j)))
                = boolSign (s j) * boolSign (s i) ^ 2 := by ring
              _ = boolSign (s j) := by rw [boolSign_sq, mul_one]
          rw [hsign]
        simp_rw [hterm_s]
        rw [sum_quad_two_axes q (fun b₁ b₂ =>
          (boolSign b₂ *
            quatMatInner
              (projPerpMat (-jacMat U z (negDir (b₂, (fin6ToAxisPair4 q).1.2))
                (b₂, (fin6ToAxisPair4 q).1.2) (b₁, (fin6ToAxisPair4 q).1.1))
                (signedLinkSUN U z (b₁, (fin6ToAxisPair4 q).1.1)).1)
              (commMat U z (b₂, (fin6ToAxisPair4 q).1.2) (b₁, (fin6ToAxisPair4 q).1.1) *
                (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (b₂, (fin6ToAxisPair4 q).1.2))
                  (b₁, (fin6ToAxisPair4 q).1.1)) (negDir (b₂, (fin6ToAxisPair4 q).1.2))).1)) /
          (1 - (1 / 4 : ℝ) *
            (quatMatNormSq (commMat U z (b₂, (fin6ToAxisPair4 q).1.2)
              (b₁, (fin6ToAxisPair4 q).1.1)) +
              quatMatNormSq (commMat U z (negDir (b₂, (fin6ToAxisPair4 q).1.2))
                (b₁, (fin6ToAxisPair4 q).1.1)))))]
        congr 1
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Fintype.sum_bool]
        simp only [boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
          negDir, Bool.not_true, Bool.not_false]
        let i := (fin6ToAxisPair4 q).1.1
        let j := (fin6ToAxisPair4 q).1.2
        have hden_comm :
            1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U z (false, j) (b₁, i)) +
              quatMatNormSq (commMat U z (true, j) (b₁, i))) =
            1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U z (true, j) (b₁, i)) +
              quatMatNormSq (commMat U z (false, j) (b₁, i))) := by ring
        have hneg_in :
            -(quatMatInner (projPerpMat (-jacMat U z (true, j) (false, j) (b₁, i))
                (signedLinkSUN U z (b₁, i)).1)
              (commMat U z (false, j) (b₁, i) *
                (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (false, j)) (b₁, i)) (true, j)).1)) =
            quatMatInner (projPerpMat (-jacMat U z (true, j) (false, j) (b₁, i))
                (signedLinkSUN U z (b₁, i)).1)
              (-(commMat U z (false, j) (b₁, i) *
                (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (false, j)) (b₁, i)) (true, j)).1)) := by
          have hlin := quatMatInner_linearity 0 (-1) 0
            (commMat U z (false, j) (b₁, i) *
              (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z (false, j)) (b₁, i)) (true, j)).1)
            (projPerpMat (-jacMat U z (true, j) (false, j) (b₁, i)) (signedLinkSUN U z (b₁, i)).1)
          simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_neg,
            Complex.ofReal_one, neg_smul, one_smul, zero_mul, neg_mul, one_mul] at hlin
          rw [quatMatInner_comm _ (-_), hlin, quatMatInner_comm]
        change _ / (1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U z (true, j) (b₁, i)) +
            quatMatNormSq (commMat U z (false, j) (b₁, i)))) +
          _ / (1 - (1 / 4 : ℝ) * (quatMatNormSq (commMat U z (false, j) (b₁, i)) +
            quatMatNormSq (commMat U z (true, j) (b₁, i)))) = _
        rw [hden_comm, ← add_div, hneg_in,
            longitudinal_left_diff_eq U hδ hδ_lt z j (b₁, i),
            quatMatNormSq_commMat_swap U z (true, j) (b₁, i),
            quatMatNormSq_commMat_swap U z (false, j) (b₁, i)]
      rw [Finset.sum_add_distrib, hsite_eval x, hsite_eval x₁]
      let i := (fin6ToAxisPair4 q).1.1
      let j := (fin6ToAxisPair4 q).1.2
      have hx₁_eq : x₁ = stepSiteZ4 x (true, j) := by dsimp [x₁, j]; rw [hlj]; rfl
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hstep_cancel : ∀ b₁ : Bool,
          (quatMatNormSq (commMat U x (b₁, i) (true, j)) -
            quatMatNormSq (commMat U x (b₁, i) (false, j))) +
          (quatMatNormSq (commMat U x₁ (b₁, i) (true, j)) -
            quatMatNormSq (commMat U x₁ (b₁, i) (false, j))) =
          ∑ b₂ : Bool,
            (quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j)) -
              quatMatNormSq (commMat U x (b₁, i) (b₂, j))) := by
        intro b₁
        rw [Fintype.sum_bool]
        have hst : quatMatNormSq (commMat U x₁ (b₁, i) (false, j)) =
            quatMatNormSq (commMat U x (b₁, i) (true, j)) := by
          rw [hx₁_eq, quatMatNormSq_commMat_swap U (stepSiteZ4 x (true, j)) (false, j) (b₁, i),
              show ((false, j) : SignedDir) = negDir (true, j) from rfl,
              quatMatNormSq_commMat_step_left U x (true, j) (b₁, i),
              quatMatNormSq_commMat_swap]
        linarith
      change (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j)) -
          (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U x (b₁, i) (b₂, j)) =
        (1 / 16 : ℝ) * (4 * ∑ b₁ : Bool,
          ((quatMatNormSq (commMat U x (b₁, i) (true, j)) -
              quatMatNormSq (commMat U x (b₁, i) (false, j))) +
            (quatMatNormSq (commMat U x₁ (b₁, i) (true, j)) -
              quatMatNormSq (commMat U x₁ (b₁, i) (false, j)))))
      rw [Finset.sum_congr rfl fun b₁ _ => hstep_cancel b₁]
      simp_rw [Finset.sum_sub_distrib]
      ring
    · -- Case 3: transverse `l ≠ i ∧ l ≠ j`
      have hcond : ¬ (l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2) := by
        rintro (h1 | h2); exact hli h1; exact hlj h2
      simp only [hcond, ↓reduceIte]
      have hden1 : ∀ (z : SiteZ4) (s : Fin 4 → Bool), katoDenom U z s l q = 1 := by
        intro z s; unfold katoDenom; simp [hli, hlj]
      have hip_tr : ∀ (z : SiteZ4) (s : Fin 4 → Bool),
          quatMatInner (katoXMat U z s l q) (katoYMat U z s l q) =
          boolSign (s l) *
            quatMatInner (jacMat U z (s l, l)
              (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
              (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
              (commMat U z (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) *
                (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 z
                  (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                  (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)) (s l, l)).1) := by
        intro z s
        unfold katoXMat katoRawXMat katoYMat
        simp only [hli, hlj, ↓reduceIte, qDir, qSign]
        rw [quatMatInner_smul_both]
        have hsign : (boolSign (s l) * boolSign (s (fin6ToAxisPair4 q).1.1) *
              boolSign (s (fin6ToAxisPair4 q).1.2)) *
            (boolSign (s (fin6ToAxisPair4 q).1.1) * boolSign (s (fin6ToAxisPair4 q).1.2)) =
            boolSign (s l) := by
          calc (boolSign (s l) * boolSign (s (fin6ToAxisPair4 q).1.1) *
                boolSign (s (fin6ToAxisPair4 q).1.2)) *
              (boolSign (s (fin6ToAxisPair4 q).1.1) * boolSign (s (fin6ToAxisPair4 q).1.2))
              = boolSign (s l) * boolSign (s (fin6ToAxisPair4 q).1.1) ^ 2 *
                  boolSign (s (fin6ToAxisPair4 q).1.2) ^ 2 := by ring
            _ = boolSign (s l) := by rw [boolSign_sq, boolSign_sq]; ring
        rw [hsign]
      simp_rw [hden1, div_one, hip_tr]
      let g (b_l b₁ b₂ : Bool) : ℝ :=
        (1 + boolSign b_l) * boolSign b_l *
          quatMatInner (jacMat U x (b_l, l) (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))
            (commMat U x (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2) *
              (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x (b₁, (fin6ToAxisPair4 q).1.1))
                (b₂, (fin6ToAxisPair4 q).1.2)) (b_l, l)).1) +
        (1 - boolSign b_l) * boolSign b_l *
          quatMatInner (jacMat U x₁ (b_l, l) (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))
            (commMat U x₁ (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2) *
              (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x₁ (b₁, (fin6ToAxisPair4 q).1.1))
                (b₂, (fin6ToAxisPair4 q).1.2)) (b_l, l)).1)
      have hfun_s : ∀ s : Fin 4 → Bool,
          (boolSign (s l) *
              quatMatInner (jacMat U x (s l, l)
                (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                (commMat U x (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                  (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) *
                  (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x
                    (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                    (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)) (s l, l)).1) +
            qSign s l *
              (boolSign (s l) *
                quatMatInner (jacMat U x (s l, l)
                  (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                  (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                  (commMat U x (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                    (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) *
                    (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x
                      (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                      (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)) (s l, l)).1))) +
          (boolSign (s l) *
              quatMatInner (jacMat U x₁ (s l, l)
                (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                (commMat U x₁ (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                  (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) *
                  (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x₁
                    (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                    (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)) (s l, l)).1) -
            qSign s l *
              (boolSign (s l) *
                quatMatInner (jacMat U x₁ (s l, l)
                  (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                  (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2))
                  (commMat U x₁ (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                    (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) *
                    (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x₁
                      (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1))
                      (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)) (s l, l)).1))) =
          g (s l) (s (fin6ToAxisPair4 q).1.1) (s (fin6ToAxisPair4 q).1.2) := fun s => by
        dsimp [g]; unfold qSign; ring
      simp_rw [hfun_s]
      let i := (fin6ToAxisPair4 q).1.1
      let j := (fin6ToAxisPair4 q).1.2
      have hcomb : ∀ b₁ : Bool,
          (g true b₁ true + g true b₁ false) + (g false b₁ true + g false b₁ false) =
          2 * ∑ b₂ : Bool,
            (quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j)) -
              quatMatNormSq (commMat U x (b₁, i) (b₂, j))) := by
        intro b₁
        rw [Fintype.sum_bool]
        dsimp only [g]
        simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
        have htr_t := transverse_diff_eq U x l (b₁, i) (true, j)
        have htr_f := transverse_diff_eq U x l (b₁, i) (false, j)
        dsimp [x₁, i, j] at htr_t htr_f ⊢
        linarith
      have hrhs_c3 : (∑ s : Fin 4 → Bool, g (s l) (s (fin6ToAxisPair4 q).1.1) (s (fin6ToAxisPair4 q).1.2)) =
          2 * ∑ b₁ : Bool, (2 * ∑ b₂ : Bool,
            (quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j)) -
              quatMatNormSq (commMat U x (b₁, i) (b₂, j)))) := by
        rw [sum_quad_three_axes hli hlj g, Fintype.sum_bool, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Fintype.sum_bool, Fintype.sum_bool]
        exact hcomb b₁
      rw [hrhs_c3]
      change (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j)) -
          (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, quatMatNormSq (commMat U x (b₁, i) (b₂, j)) =
        (1 / 16 : ℝ) * (2 * ∑ b₁ : Bool, (2 * ∑ b₂ : Bool,
          (quatMatNormSq (commMat U x₁ (b₁, i) (b₂, j)) -
            quatMatNormSq (commMat U x (b₁, i) (b₂, j)))))
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib]
      ring

end TruthMines.Results.YangMills4DStationaryGap
