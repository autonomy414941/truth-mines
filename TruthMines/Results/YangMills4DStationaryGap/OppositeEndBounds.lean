/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.OppositeEndProductRule

/-!
# Quadratic `(2 + M) / 3` Kato Bounds and Weighted Dirichlet Dominance on `ℤ⁴`

Proves `sum_siteANum_sq_le`, `sum_siteBNum_sq_le`, `siteDStar_le_two_siteD`,
`tsum_weighted_siteDStar_le`, `sum_siteH_diff_sq_pt_le`, and `tsum_weighted_siteH_diff_sq_le`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-! ### 5. Quadratic `(2 + M) / 3` Kato Bounds and Weighted Dirichlet Dominance -/

private theorem vec4_add_normSq_le (u v : Fin 4 → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∑ l : Fin 4, u l ^ 2 ≤ A ^ 2) (hv : ∑ l : Fin 4, v l ^ 2 ≤ B ^ 2) :
    ∑ l : Fin 4, (u l + v l) ^ 2 ≤ (A + B) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) u v
  have hprod : (∑ l : Fin 4, u l * v l) ≤ A * B := by
    have hmul : (∑ l : Fin 4, u l * v l) ^ 2 ≤ (A * B) ^ 2 := by
      rw [mul_pow]
      exact le_trans hcs (mul_le_mul hu hv
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg A))
    have hab_nn : 0 ≤ A * B := mul_nonneg hA hB
    nlinarith [sq_nonneg (∑ l : Fin 4, u l * v l - A * B),
               sq_nonneg (∑ l : Fin 4, u l * v l + A * B)]
  have hexp : ∑ l : Fin 4, (u l + v l) ^ 2 =
      (∑ l : Fin 4, u l ^ 2) + 2 * (∑ l : Fin 4, u l * v l) + (∑ l : Fin 4, v l ^ 2) := by
    simp only [Fin.sum_univ_four]; ring
  linarith

private theorem sum_katoX_normSq_le (U : LinkField (SUN 2)) (x : SiteZ4) :
    (∑ s : Fin 4 → Bool, ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) ≤
      16 * siteDStar U x := by
  have hle : (∑ s : Fin 4 → Bool, ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) ≤
      ∑ s : Fin 4 → Bool, ∑ l : Fin 4, ∑ q : Fin 6, quatMatNormSq (katoRawXMat U x s l q) :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun q _ =>
      quatMatNormSq_katoX_le U x s l q
  unfold siteDStar
  linarith

/-- **Perturbed `(2 + M) / 3` Quaternion Kato Bound on `siteANum`**:
At every stationary configuration `U` with plaquette defect `≤ δ < 1` (`M = √(2 δ)`),
`∑_{l=0}^3 siteANum U x l ^ 2 ≤ (√((2 + M) / 3) + δ / (1 - δ))² siteH2 U x * siteDStar U x`. -/
theorem sum_siteANum_sq_le {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1)
    (x : SiteZ4) :
    ∑ l : Fin 4, siteANum U x l ^ 2 ≤
      (Real.sqrt ((2 + Real.sqrt (2 * δ)) / 3) + δ / (1 - δ)) ^ 2 *
        siteH2 U x * siteDStar U x := by
  let p0 : PlaquetteZ4 := ⟨(x, 0, 1), show (0 : Fin 4) < 1 by decide⟩
  have hδ_nn : 0 ≤ δ := le_trans (plaquetteDefectZ4_nonneg (by decide) U p0) (hδ p0)
  have h1mδ : 0 < 1 - δ := by linarith
  let M := Real.sqrt (2 * δ)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  let dot (s : Fin 4 → Bool) (l : Fin 4) (q : Fin 6) : ℝ :=
    ∑ m : Fin 4, katoX U x s l q m * katoY U x s l q m
  let u (l : Fin 4) : ℝ := (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6, dot s l q
  let v (l : Fin 4) : ℝ := (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
    dot s l q * (1 / katoDenom U x s l q - 1)
  have huv : ∀ l : Fin 4, siteANum U x l = u l + v l := by
    intro l
    unfold siteANum
    dsimp [u, v, dot]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hden_pos : 0 < katoDenom U x s l q :=
      lt_of_lt_of_le h1mδ (katoDenom_ge_one_sub U hδ x s l q).1
    have hne : katoDenom U x s l q ≠ 0 := ne_of_gt hden_pos
    field_simp [hne]; ring
  let A := Real.sqrt ((2 + M) / 3) * Real.sqrt (siteH2 U x * siteDStar U x)
  let B := (δ / (1 - δ)) * Real.sqrt (siteH2 U x * siteDStar U x)
  have hHD_nn : 0 ≤ siteH2 U x * siteDStar U x :=
    mul_nonneg (siteH2_nonneg U x) (siteDStar_nonneg U x)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  -- 1. Bound `∑ l, u l ^ 2 ≤ A ^ 2` via `perturbed_two_thirds_kato_quat`:
  have hu_le : ∑ l : Fin 4, u l ^ 2 ≤ A ^ 2 := by
    let P (s : Fin 4 → Bool) (l : Fin 4) : ℝ := ∑ q : Fin 6, dot s l q
    let Rs (s : Fin 4 → Bool) : ℝ := ∑ q : Fin 6, katoR U x s q ^ 2
    let Xs (s : Fin 4 → Bool) : ℝ := ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2
    have hkato_s : ∀ s : Fin 4 → Bool,
        ∑ l : Fin 4, P s l ^ 2 ≤ ((2 + M) / 3 : ℝ) * Rs s * Xs s := fun s =>
      perturbed_two_thirds_kato_quat (katoX U x s) (katoY U x s) (katoR U x s) M hM_nn
        (divVecQuat_katoX_eq_zero hstat x s) (biaVecQuat_katoX_eq_zero U x s)
        (katoY_normSq_eq U x s) (hasBoundedCrossTwist_katoY U hδ x s)
    let W (l : Fin 4) : ℝ := ∑ s : Fin 4 → Bool, P s l
    have hW_id : ∑ l : Fin 4, W l ^ 2 = ∑ s : Fin 4 → Bool, ∑ l : Fin 4, W l * P s l := by
      calc ∑ l : Fin 4, W l ^ 2 = ∑ l : Fin 4, W l * (∑ s : Fin 4 → Bool, P s l) :=
            Finset.sum_congr rfl fun l _ => sq (W l)
        _ = ∑ l : Fin 4, ∑ s : Fin 4 → Bool, W l * P s l :=
            Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
        _ = ∑ s : Fin 4 → Bool, ∑ l : Fin 4, W l * P s l := Finset.sum_comm
    have hWs_le : ∀ s : Fin 4 → Bool,
        ∑ l : Fin 4, W l * P s l ≤
          Real.sqrt (∑ l : Fin 4, W l ^ 2) *
            (Real.sqrt ((2 + M) / 3) * (Real.sqrt (Rs s) * Real.sqrt (Xs s))) := by
      intro s
      have hcs4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) W (P s)
      have h1 : |∑ l : Fin 4, W l * P s l| ≤
          Real.sqrt (∑ l : Fin 4, W l ^ 2) * Real.sqrt (∑ l : Fin 4, P s l ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hcs4
      have hRs_nn : 0 ≤ Rs s := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : Real.sqrt (∑ l : Fin 4, P s l ^ 2) ≤
          Real.sqrt ((2 + M) / 3) * (Real.sqrt (Rs s) * Real.sqrt (Xs s)) := by
        have hkat := Real.sqrt_le_sqrt (hkato_s s)
        rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul hRs_nn] at hkat
        exact hkat
      exact le_trans (le_abs_self _)
        (le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)))
    have hcs16 : ∑ s : Fin 4 → Bool, Real.sqrt (Rs s) * Real.sqrt (Xs s) ≤
        Real.sqrt (16 * siteH2 U x) * Real.sqrt (16 * siteDStar U x) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 → Bool))
        (fun s => Real.sqrt (Rs s)) (fun s => Real.sqrt (Xs s))
      have h1 : |∑ s : Fin 4 → Bool, Real.sqrt (Rs s) * Real.sqrt (Xs s)| ≤
          Real.sqrt (∑ s : Fin 4 → Bool, Real.sqrt (Rs s) ^ 2) *
            Real.sqrt (∑ s : Fin 4 → Bool, Real.sqrt (Xs s) ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hcs
      have heqR : (∑ s : Fin 4 → Bool, Real.sqrt (Rs s) ^ 2) = 16 * siteH2 U x := by
        have hsr : ∀ s : Fin 4 → Bool, Real.sqrt (Rs s) ^ 2 = Rs s := fun s =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        simp_rw [hsr]; exact sum_katoR_sq_eq U x
      have hleX : (∑ s : Fin 4 → Bool, Real.sqrt (Xs s) ^ 2) ≤ 16 * siteDStar U x := by
        have hsx : ∀ s : Fin 4 → Bool, Real.sqrt (Xs s) ^ 2 = Xs s := fun s =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)
        simp_rw [hsx]; exact sum_katoX_normSq_le U x
      rw [heqR] at h1
      exact le_trans (le_abs_self _)
        (le_trans h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hleX) (Real.sqrt_nonneg _)))
    have hW_bound : ∑ l : Fin 4, W l ^ 2 ≤
        Real.sqrt (∑ l : Fin 4, W l ^ 2) *
          (16 * Real.sqrt ((2 + M) / 3) * Real.sqrt (siteH2 U x * siteDStar U x)) := by
      have hsumW : ∑ l : Fin 4, W l ^ 2 ≤
          Real.sqrt (∑ l : Fin 4, W l ^ 2) *
            (Real.sqrt ((2 + M) / 3) * ∑ s : Fin 4 → Bool, Real.sqrt (Rs s) * Real.sqrt (Xs s)) := by
        conv_lhs => rw [hW_id]
        calc ∑ s : Fin 4 → Bool, ∑ l : Fin 4, W l * P s l
            ≤ ∑ s : Fin 4 → Bool, Real.sqrt (∑ l : Fin 4, W l ^ 2) *
                (Real.sqrt ((2 + M) / 3) * (Real.sqrt (Rs s) * Real.sqrt (Xs s))) :=
              Finset.sum_le_sum fun s _ => hWs_le s
          _ = _ := by simp_rw [← Finset.mul_sum]
      have h16 : Real.sqrt (16 * siteH2 U x) * Real.sqrt (16 * siteDStar U x) =
          16 * Real.sqrt (siteH2 U x * siteDStar U x) := by
        rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (siteH2_nonneg U x)),
            show (16 * siteH2 U x) * (16 * siteDStar U x) =
              16 ^ 2 * (siteH2 U x * siteDStar U x) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      refine le_trans hsumW ?_
      have hm := mul_le_mul_of_nonneg_left hcs16
        (mul_nonneg (Real.sqrt_nonneg (∑ l : Fin 4, W l ^ 2)) (Real.sqrt_nonneg ((2 + M) / 3)))
      rw [h16] at hm
      linarith
    have hW_sq : ∑ l : Fin 4, W l ^ 2 ≤
        (16 * Real.sqrt ((2 + M) / 3) * Real.sqrt (siteH2 U x * siteDStar U x)) ^ 2 := by
      set SW := Real.sqrt (∑ l : Fin 4, W l ^ 2)
      set K16 := 16 * Real.sqrt ((2 + M) / 3) * Real.sqrt (siteH2 U x * siteDStar U x)
      have hSW_sq : SW ^ 2 = ∑ l : Fin 4, W l ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hSW_nn : 0 ≤ SW := Real.sqrt_nonneg _
      rw [← hSW_sq]
      rw [← hSW_sq] at hW_bound
      by_cases h0 : SW = 0
      · rw [h0, zero_pow (by norm_num)]; exact sq_nonneg K16
      · have hpos : 0 < SW := lt_of_le_of_ne hSW_nn (Ne.symm h0)
        have hle1 : SW ≤ K16 := le_of_mul_le_mul_left (by simpa [sq] using hW_bound) hpos
        exact pow_le_pow_left₀ hSW_nn hle1 2
    have huW : ∑ l : Fin 4, u l ^ 2 = (1 / 256 : ℝ) * ∑ l : Fin 4, W l ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [u, W, P]; ring
    have hA2 : A ^ 2 = (1 / 256 : ℝ) *
        (16 * Real.sqrt ((2 + M) / 3) * Real.sqrt (siteH2 U x * siteDStar U x)) ^ 2 := by
      dsimp [A]; ring
    rw [huW, hA2]
    exact mul_le_mul_of_nonneg_left hW_sq (by norm_num)
  -- 2. Bound `∑ l, v l ^ 2 ≤ B ^ 2` via 96-term Cauchy-Schwarz:
  have hv_le : ∑ l : Fin 4, v l ^ 2 ≤ B ^ 2 := by
    have hdot_le : ∀ (s : Fin 4 → Bool) (l : Fin 4) (q : Fin 6),
        |dot s l q| ≤ Real.sqrt (∑ m : Fin 4, katoX U x s l q m ^ 2) * katoR U x s q := by
      intro s l q
      have hcs4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
        (katoX U x s l q) (katoY U x s l q)
      rw [katoY_normSq_eq U x s l q] at hcs4
      have hr_nn : 0 ≤ katoR U x s q := Real.sqrt_nonneg _
      rw [← Real.sqrt_sq hr_nn, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs4
    have hden_fac : ∀ (s : Fin 4 → Bool) (l : Fin 4) (q : Fin 6),
        |1 / katoDenom U x s l q - 1| ≤ δ / (1 - δ) := by
      intro s l q
      rcases katoDenom_ge_one_sub U hδ x s l q with ⟨hge, hle⟩
      have hd_pos : 0 < katoDenom U x s l q := lt_of_lt_of_le h1mδ hge
      have hnn : 0 ≤ 1 / katoDenom U x s l q - 1 := by
        rw [le_sub_iff_add_le, zero_add, one_le_div hd_pos]; exact hle
      rw [abs_of_nonneg hnn]
      have hrew : 1 / katoDenom U x s l q - 1 = (1 - katoDenom U x s l q) / katoDenom U x s l q := by
        field_simp [ne_of_gt hd_pos]
      rw [hrew]
      calc (1 - katoDenom U x s l q) / katoDenom U x s l q
          ≤ δ / katoDenom U x s l q :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
        _ ≤ δ / (1 - δ) := div_le_div_of_nonneg_left hδ_nn h1mδ hge
    have hvl_sq : ∀ l : Fin 4,
        v l ^ 2 ≤ (1 / 256 : ℝ) * (δ / (1 - δ)) ^ 2 * (16 * siteH2 U x) *
          (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) := by
      intro l
      have habs_v : |v l| ≤ (1 / 16 : ℝ) * (δ / (1 - δ)) *
          ∑ p : (Fin 4 → Bool) × Fin 6,
            katoR U x p.1 p.2 * Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2) := by
        dsimp [v]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16), Fintype.sum_prod_type]
        calc (1 / 16 : ℝ) * |∑ s : Fin 4 → Bool, ∑ q : Fin 6,
                dot s l q * (1 / katoDenom U x s l q - 1)|
            ≤ (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
                |dot s l q * (1 / katoDenom U x s l q - 1)| := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
                (Real.sqrt (∑ m : Fin 4, katoX U x s l q m ^ 2) * katoR U x s q) *
                  (δ / (1 - δ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
                Finset.sum_le_sum fun q _ => ?_) (by norm_num)
              rw [abs_mul]
              exact mul_le_mul (hdot_le s l q) (hden_fac s l q) (abs_nonneg _)
                (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          _ = _ := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => by ring
      have hsq1 : v l ^ 2 ≤ ((1 / 16 : ℝ) * (δ / (1 - δ))) ^ 2 *
          (∑ p : (Fin 4 → Bool) × Fin 6,
            katoR U x p.1 p.2 * Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2)) ^ 2 := by
        rw [← sq_abs (v l), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [mul_assoc] using habs_v) 2
      have hcs96 := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset ((Fin 4 → Bool) × Fin 6))
        (fun p => katoR U x p.1 p.2)
        (fun p => Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2))
      have hR96 : (∑ p : (Fin 4 → Bool) × Fin 6, katoR U x p.1 p.2 ^ 2) = 16 * siteH2 U x := by
        rw [Fintype.sum_prod_type]; exact sum_katoR_sq_eq U x
      have hX96 : (∑ p : (Fin 4 → Bool) × Fin 6,
          Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2) ^ 2) =
          ∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hR96, hX96] at hcs96
      refine le_trans hsq1 ?_
      have hm := mul_le_mul_of_nonneg_left hcs96 (sq_nonneg ((1 / 16 : ℝ) * (δ / (1 - δ))))
      linarith
    calc ∑ l : Fin 4, v l ^ 2
        ≤ ∑ l : Fin 4, (1 / 256 : ℝ) * (δ / (1 - δ)) ^ 2 * (16 * siteH2 U x) *
            (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) :=
          Finset.sum_le_sum fun l _ => hvl_sq l
      _ = (1 / 16 : ℝ) * (δ / (1 - δ)) ^ 2 * siteH2 U x *
            (∑ s : Fin 4 → Bool, ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          ring
      _ ≤ (1 / 16 : ℝ) * (δ / (1 - δ)) ^ 2 * siteH2 U x * (16 * siteDStar U x) :=
          mul_le_mul_of_nonneg_left (sum_katoX_normSq_le U x)
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (siteH2_nonneg U x))
      _ = B ^ 2 := by
          dsimp [B]; rw [mul_pow, Real.sq_sqrt hHD_nn]; ring
  have htot := vec4_add_normSq_le u v hA_nn hB_nn hu_le hv_le
  simp_rw [← huv] at htot
  have hAB : (A + B) ^ 2 = (Real.sqrt ((2 + M) / 3) + δ / (1 - δ)) ^ 2 *
      siteH2 U x * siteDStar U x := by
    dsimp [A, B]
    rw [← add_mul, mul_pow, Real.sq_sqrt hHD_nn, mul_assoc]
  rwa [hAB] at htot

/-- **Exact Quadratic Bound on `siteBNum` (Zero Longitudinal Defect Factor)**:
`∑_{l=0}^3 siteBNum U x l ^ 2 ≤ siteH2 U x * siteDStar U x`. -/
theorem sum_siteBNum_sq_le (U : LinkField (SUN 2)) (x : SiteZ4) :
    ∑ l : Fin 4, siteBNum U x l ^ 2 ≤ siteH2 U x * siteDStar U x := by
  let dot (s : Fin 4 → Bool) (l : Fin 4) (q : Fin 6) : ℝ :=
    ∑ m : Fin 4, katoX U x s l q m * katoY U x s l q m
  have hdot_le : ∀ (s : Fin 4 → Bool) (l : Fin 4) (q : Fin 6),
      |dot s l q| ≤ katoR U x s q * Real.sqrt (∑ m : Fin 4, katoX U x s l q m ^ 2) := by
    intro s l q
    have hcs4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (katoY U x s l q) (katoX U x s l q)
    rw [katoY_normSq_eq U x s l q] at hcs4
    have hr_nn : 0 ≤ katoR U x s q := Real.sqrt_nonneg _
    have hcomm_dot : dot s l q = ∑ m : Fin 4, katoY U x s l q m * katoX U x s l q m :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm_dot, ← Real.sqrt_sq hr_nn, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs4
  have hbl_sq : ∀ l : Fin 4,
      siteBNum U x l ^ 2 ≤ (1 / 16 : ℝ) * siteH2 U x *
        (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) := by
    intro l
    have habs : |siteBNum U x l| ≤ (1 / 16 : ℝ) *
        ∑ p : (Fin 4 → Bool) × Fin 6,
          katoR U x p.1 p.2 * Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2) := by
      unfold siteBNum
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16), Fintype.sum_prod_type]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => ?_)
      split_ifs
      · rw [abs_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · rw [abs_mul, show |qSign s l| = 1 by unfold qSign boolSign; cases s l <;> norm_num, one_mul]
        exact hdot_le s l q
    have hsq1 : siteBNum U x l ^ 2 ≤ (1 / 256 : ℝ) *
        (∑ p : (Fin 4 → Bool) × Fin 6,
          katoR U x p.1 p.2 * Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2)) ^ 2 := by
      rw [← sq_abs (siteBNum U x l), show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs96 := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ((Fin 4 → Bool) × Fin 6))
      (fun p => katoR U x p.1 p.2)
      (fun p => Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2))
    have hR96 : (∑ p : (Fin 4 → Bool) × Fin 6, katoR U x p.1 p.2 ^ 2) = 16 * siteH2 U x := by
      rw [Fintype.sum_prod_type]; exact sum_katoR_sq_eq U x
    have hX96 : (∑ p : (Fin 4 → Bool) × Fin 6,
        Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2) ^ 2) =
        ∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hR96, hX96] at hcs96
    have hm := mul_le_mul_of_nonneg_left hcs96 (by norm_num : (0 : ℝ) ≤ 1 / 256)
    linarith
  calc ∑ l : Fin 4, siteBNum U x l ^ 2
      ≤ ∑ l : Fin 4, (1 / 16 : ℝ) * siteH2 U x *
          (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) :=
        Finset.sum_le_sum fun l _ => hbl_sq l
    _ = (1 / 16 : ℝ) * siteH2 U x *
          (∑ s : Fin 4 → Bool, ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 16 : ℝ) * siteH2 U x * (16 * siteDStar U x) :=
        mul_le_mul_of_nonneg_left (sum_katoX_normSq_le U x)
          (mul_nonneg (by norm_num) (siteH2_nonneg U x))
    _ = siteH2 U x * siteDStar U x := by ring

/-- **Joint Orthogonal Bessel Bound on `siteANum² + siteBNum²`**:
Since `1` and `1_{l ∉ q} qSign s l` are orthogonal under the quadrant curvature weights `katoR²`,
`∑_{l=0}^3 (siteANum U x l ^ 2 + siteBNum U x l ^ 2) ≤ (1 / (1 - δ) ^ 2) * siteH2 U x * siteDStar U x`. -/
theorem sum_siteANum_add_siteBNum_sq_le (U : LinkField (SUN 2)) {δ : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hδ_lt : δ < 1) (x : SiteZ4) :
    ∑ l : Fin 4, (siteANum U x l ^ 2 + siteBNum U x l ^ 2) ≤
      (1 / (1 - δ) ^ 2) * siteH2 U x * siteDStar U x := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hc_pos : 0 < (1 - δ) ^ 2 := sq_pos_of_pos h1mδ
  have hpt_l : ∀ l : Fin 4,
      siteANum U x l ^ 2 + siteBNum U x l ^ 2 ≤
        (1 / 16 : ℝ) * (1 / (1 - δ) ^ 2) * siteH2 U x *
          (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) := by
    intro l
    let A := siteANum U x l
    let B := siteBNum U x l
    by_cases hAB0 : A ^ 2 + B ^ 2 = 0
    · rw [hAB0]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (siteH2_nonneg U x))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hAB_pos : 0 < A ^ 2 + B ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg A) (sq_nonneg B)) (Ne.symm hAB0)
      let dot (s : Fin 4 → Bool) (q : Fin 6) : ℝ :=
        ∑ m : Fin 4, katoX U x s l q m * katoY U x s l q m
      let g (s : Fin 4 → Bool) (q : Fin 6) : ℝ :=
        if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0 else qSign s l
      have hdot_le : ∀ (s : Fin 4 → Bool) (q : Fin 6),
          |dot s q / katoDenom U x s l q| ≤
            (1 / (1 - δ)) * Real.sqrt (∑ m : Fin 4, katoX U x s l q m ^ 2) * katoR U x s q := by
        intro s q
        have hcs4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
          (katoX U x s l q) (katoY U x s l q)
        rw [katoY_normSq_eq U x s l q] at hcs4
        have hr_nn : 0 ≤ katoR U x s q := Real.sqrt_nonneg _
        have hd_le : |dot s q| ≤ Real.sqrt (∑ m : Fin 4, katoX U x s l q m ^ 2) * katoR U x s q := by
          rw [← Real.sqrt_sq hr_nn, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hcs4
        have hden_ge : 1 - δ ≤ katoDenom U x s l q := (katoDenom_ge_one_sub U hδ x s l q).1
        have hden_pos : 0 < katoDenom U x s l q := lt_of_lt_of_le h1mδ hden_ge
        rw [abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
        have hinv_le : (katoDenom U x s l q)⁻¹ ≤ 1 / (1 - δ) := by
          rw [one_div]; exact inv_anti₀ h1mδ hden_ge
        calc |dot s q| * (katoDenom U x s l q)⁻¹
            ≤ (Real.sqrt (∑ m : Fin 4, katoX U x s l q m ^ 2) * katoR U x s q) * (1 / (1 - δ)) :=
              mul_le_mul hd_le hinv_le (inv_nonneg.mpr (le_of_lt hden_pos))
                (mul_nonneg (Real.sqrt_nonneg _) hr_nn)
          _ = _ := by ring
      have hB_eq : 16 * B = ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
          (dot s q / katoDenom U x s l q) * g s q := by
        dsimp only [B, g, dot]; unfold siteBNum
        rw [show (16 : ℝ) * ((1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
            if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0
            else qSign s l * ∑ m : Fin 4, katoX U x s l q m * katoY U x s l q m) =
          ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
            if l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2 then 0
            else qSign s l * ∑ m : Fin 4, katoX U x s l q m * katoY U x s l q m by ring]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases hc : l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2
        · simp only [hc, ↓reduceIte, mul_zero]
        · have hli : l ≠ (fin6ToAxisPair4 q).1.1 := fun h => hc (Or.inl h)
          have hlj : l ≠ (fin6ToAxisPair4 q).1.2 := fun h => hc (Or.inr h)
          have hden1 : katoDenom U x s l q = 1 := by unfold katoDenom; simp [hli, hlj]
          simp only [hc, ↓reduceIte, hden1, div_one]; ring
      have hAB_id : 256 * (A ^ 2 + B ^ 2) =
          ∑ p : (Fin 4 → Bool) × Fin 6,
            (dot p.1 p.2 / katoDenom U x p.1 l p.2) * (16 * A + 16 * B * g p.1 p.2) := by
        rw [Fintype.sum_prod_type]
        have hA_eq : 16 * A = ∑ s : Fin 4 → Bool, ∑ q : Fin 6, dot s q / katoDenom U x s l q := by
          dsimp only [A, dot]; unfold siteANum; ring
        have hexp : (∑ s : Fin 4 → Bool, ∑ q : Fin 6,
            (dot s q / katoDenom U x s l q) * (16 * A + 16 * B * g s q)) =
            (16 * A) * (∑ s : Fin 4 → Bool, ∑ q : Fin 6, dot s q / katoDenom U x s l q) +
            (16 * B) * (∑ s : Fin 4 → Bool, ∑ q : Fin 6, (dot s q / katoDenom U x s l q) * g s q) := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
        rw [hexp, ← hA_eq, ← hB_eq]; ring
      have hAB_le1 : 256 * (A ^ 2 + B ^ 2) ≤ (1 / (1 - δ)) *
          ∑ p : (Fin 4 → Bool) × Fin 6,
            Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2) *
              (katoR U x p.1 p.2 * |16 * A + 16 * B * g p.1 p.2|) := by
        calc 256 * (A ^ 2 + B ^ 2)
            = |256 * (A ^ 2 + B ^ 2)| := (abs_of_pos (by positivity)).symm
          _ ≤ ∑ p : (Fin 4 → Bool) × Fin 6,
                |dot p.1 p.2 / katoDenom U x p.1 l p.2| * |16 * A + 16 * B * g p.1 p.2| := by
              rw [hAB_id]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
              rw [abs_mul]
          _ ≤ ∑ p : (Fin 4 → Bool) × Fin 6,
                ((1 / (1 - δ)) * Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2) *
                  katoR U x p.1 p.2) * |16 * A + 16 * B * g p.1 p.2| :=
              Finset.sum_le_sum fun p _ =>
                mul_le_mul_of_nonneg_right (hdot_le p.1 p.2) (abs_nonneg _)
          _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => by ring
      have hcs96 := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset ((Fin 4 → Bool) × Fin 6))
        (fun p => Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2))
        (fun p => katoR U x p.1 p.2 * |16 * A + 16 * B * g p.1 p.2|)
      have hX96 : (∑ p : (Fin 4 → Bool) × Fin 6,
          Real.sqrt (∑ m : Fin 4, katoX U x p.1 l p.2 m ^ 2) ^ 2) =
          ∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hRg_orth : ∑ s : Fin 4 → Bool, ∑ q : Fin 6, katoR U x s q ^ 2 * g s q = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun q _ => ?_
        dsimp only [g]
        by_cases hc : l = (fin6ToAxisPair4 q).1.1 ∨ l = (fin6ToAxisPair4 q).1.2
        · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        · have hli : l ≠ (fin6ToAxisPair4 q).1.1 := fun h => hc (Or.inl h)
          have hlj : l ≠ (fin6ToAxisPair4 q).1.2 := fun h => hc (Or.inr h)
          simp only [hc, ↓reduceIte]
          have hs : ∀ s : Fin 4 → Bool, katoR U x s q ^ 2 * qSign s l =
              boolSign (s l) * quatMatNormSq (commMat U x
                (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
                (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)) := fun s => by
            unfold katoR qSign qDir
            rw [Real.sq_sqrt (quatMatNormSq_nonneg _), mul_comm]
          simp_rw [hs]
          rw [sum_quad_three_axes hli hlj (fun b_l b₁ b₂ =>
            boolSign b_l * quatMatNormSq (commMat U x
              (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)))]
          rw [Fintype.sum_bool]
          simp only [boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
            Finset.sum_neg_distrib]
          ring
      have hY96 : (∑ p : (Fin 4 → Bool) × Fin 6,
          (katoR U x p.1 p.2 * |16 * A + 16 * B * g p.1 p.2|) ^ 2) ≤
          16 * siteH2 U x * (256 * (A ^ 2 + B ^ 2)) := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ (s : Fin 4 → Bool) (q : Fin 6),
            (katoR U x s q * |16 * A + 16 * B * g s q|) ^ 2 ≤
              256 * A ^ 2 * katoR U x s q ^ 2 +
              512 * A * B * (katoR U x s q ^ 2 * g s q) +
              256 * B ^ 2 * katoR U x s q ^ 2 := by
          intro s q
          rw [mul_pow, sq_abs]
          have hg2 : g s q ^ 2 ≤ 1 := by
            dsimp only [g]; split_ifs
            · norm_num
            · unfold qSign boolSign; cases s l <;> norm_num
          have hR2_nn : 0 ≤ katoR U x s q ^ 2 := sq_nonneg _
          nlinarith [sq_nonneg B, mul_le_mul_of_nonneg_left hg2 (mul_nonneg (sq_nonneg B) hR2_nn)]
        calc (∑ s : Fin 4 → Bool, ∑ q : Fin 6,
                (katoR U x s q * |16 * A + 16 * B * g s q|) ^ 2)
            ≤ ∑ s : Fin 4 → Bool, ∑ q : Fin 6,
                (256 * A ^ 2 * katoR U x s q ^ 2 +
                 512 * A * B * (katoR U x s q ^ 2 * g s q) +
                 256 * B ^ 2 * katoR U x s q ^ 2) :=
              Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun q _ => h1 s q
          _ = (256 * A ^ 2 + 256 * B ^ 2) * (∑ s : Fin 4 → Bool, ∑ q : Fin 6, katoR U x s q ^ 2) +
                (512 * A * B) * (∑ s : Fin 4 → Bool, ∑ q : Fin 6, katoR U x s q ^ 2 * g s q) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
          _ = 16 * siteH2 U x * (256 * (A ^ 2 + B ^ 2)) := by
              rw [sum_katoR_sq_eq U x, hRg_orth]; ring
      have hsq_le : (256 * (A ^ 2 + B ^ 2)) ^ 2 ≤
          (1 / (1 - δ) ^ 2) *
            (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) *
            (16 * siteH2 U x * (256 * (A ^ 2 + B ^ 2))) := by
        have hpow := pow_le_pow_left₀ (by positivity) hAB_le1 2
        rw [mul_pow (1 / (1 - δ)), div_pow, one_pow] at hpow
        refine le_trans hpow ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hX96]
        exact le_trans hcs96 (mul_le_mul_of_nonneg_left hY96
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hcancel : 256 * (A ^ 2 + B ^ 2) ≤
          (1 / (1 - δ) ^ 2) *
            (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) *
            (16 * siteH2 U x) := by
        have hpos256 : 0 < 256 * (A ^ 2 + B ^ 2) := by positivity
        exact le_of_mul_le_mul_right (by
          calc (256 * (A ^ 2 + B ^ 2)) * (256 * (A ^ 2 + B ^ 2))
              = (256 * (A ^ 2 + B ^ 2)) ^ 2 := (sq _).symm
            _ ≤ _ := hsq_le
            _ = ((1 / (1 - δ) ^ 2) *
                  (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) *
                  (16 * siteH2 U x)) * (256 * (A ^ 2 + B ^ 2)) := by ring) hpos256
      dsimp only [A, B] at hcancel
      linarith
  calc ∑ l : Fin 4, (siteANum U x l ^ 2 + siteBNum U x l ^ 2)
      ≤ ∑ l : Fin 4, (1 / 16 : ℝ) * (1 / (1 - δ) ^ 2) * siteH2 U x *
          (∑ s : Fin 4 → Bool, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) :=
        Finset.sum_le_sum fun l _ => hpt_l l
    _ = (1 / 16 : ℝ) * (1 / (1 - δ) ^ 2) * siteH2 U x *
          (∑ s : Fin 4 → Bool, ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, katoX U x s l q m ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 16 : ℝ) * (1 / (1 - δ) ^ 2) * siteH2 U x * (16 * siteDStar U x) :=
        mul_le_mul_of_nonneg_left (sum_katoX_normSq_le U x)
          (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (siteH2_nonneg U x))
    _ = (1 / (1 - δ) ^ 2) * siteH2 U x * siteDStar U x := by ring

/-! ### 5B. Structural `siteDStar` Decomposition and Weighted/Unweighted `siteD` Dominance -/

private theorem qSign_sq (s : Fin 4 → Bool) (μ : Fin 4) : qSign s μ ^ 2 = 1 :=
  boolSign_sq (s μ)

private theorem quatMatNormSq_real_smul_sign (r : ℝ) (hr : r ^ 2 = 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq ((r : ℂ) • M) = quatMatNormSq M := by
  unfold quatMatNormSq
  rw [quatMatInner_smul_both, ← sq, hr, one_mul]

/-- Opaque wrapper around `quatMatNormSq (jacMat U x c a b)` so finite-sum and `tsum` algebra
never triggers `Complex.mulAux` / `Matrix.trace` unfolding during unification. -/
@[irreducible] private noncomputable def qJacNorm (U : LinkField (SUN 2)) (x : SiteZ4)
    (c a b : SignedDir) : ℝ :=
  quatMatNormSq (jacMat U x c a b)

private theorem qJacNorm_def (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) :
    quatMatNormSq (jacMat U x c a b) = qJacNorm U x c a b := by
  unfold qJacNorm; rfl

private theorem qJacNorm_nonneg (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) :
    0 ≤ qJacNorm U x c a b := by
  rw [← qJacNorm_def]; exact quatMatNormSq_nonneg _

private theorem qJacNorm_swap (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) :
    qJacNorm U x c b a = qJacNorm U x c a b := by
  simp only [← qJacNorm_def]; rw [jacMat_swap]; unfold quatMatNormSq quatMatInner; simp

private theorem qJacNorm_axis_eq (U : LinkField (SUN 2)) (x : SiteZ4) (c : SignedDir)
    (s₁ s₂ : Bool) (μ : Fin 4) :
    qJacNorm U x c (s₁, μ) (s₂, μ) = 0 := by
  rw [← qJacNorm_def]; unfold jacMat
  rw [commMat_eq_zero_of_axis_eq U _ (a := (s₁, μ)) (b := (s₂, μ)) rfl,
      commMat_eq_zero_of_axis_eq U x (a := (s₁, μ)) (b := (s₂, μ)) rfl]
  unfold quatMatNormSq quatMatInner; rw [Matrix.trace_fin_two]; simp

private theorem qJacNorm_negDir (U : LinkField (SUN 2)) (x : SiteZ4) (c a b : SignedDir) :
    qJacNorm U x (negDir c) a b = qJacNorm U (stepSiteZ4 x (negDir c)) c a b := by
  simp only [← qJacNorm_def]; exact quatMatNormSq_jacMat_negDir U x c a b

/-- General weighted shift reindexing bound on `SiteZ4`:
if `f x = g (stepSiteZ4 x d)`, `0 ≤ g`, and `W (stepSiteZ4 y (-d)) ≤ K * W y`, then
`∑_{x ∈ F} W_x f_x ≤ K * ∑'_y W_y g_y`. -/
private theorem sum_weighted_step_le {W f g : SiteZ4 → ℝ} {K : ℝ}
    (hW_nn : ∀ x, 0 ≤ W x) (hg_nn : ∀ y, 0 ≤ g y) (hK_nn : 0 ≤ K)
    (hW_step : ∀ (y : SiteZ4) (d : SignedDir), W (stepSiteZ4 y d) ≤ K * W y)
    (d : SignedDir) (hfg : ∀ x, f x = g (stepSiteZ4 x d))
    (hsum_g : Summable (fun y => W y * g y)) (F : Finset SiteZ4) :
    ∑ x ∈ F, W x * f x ≤ K * ∑' y : SiteZ4, W y * g y := by
  let emb : SiteZ4 ↪ SiteZ4 := (stepSiteEquiv d).toEmbedding
  have hpt : ∀ x : SiteZ4, W x * f x ≤ K * (W (emb x) * g (emb x)) := by
    intro x
    have he : emb x = stepSiteZ4 x d := rfl
    rw [he, hfg x]
    have hx_eq : x = stepSiteZ4 (stepSiteZ4 x d) (negDir d) :=
      (stepSiteZ4_negDir x d).symm
    have hW_le : W x ≤ K * W (stepSiteZ4 x d) := by
      conv_lhs => rw [hx_eq]
      exact hW_step (stepSiteZ4 x d) (negDir d)
    calc W x * g (stepSiteZ4 x d)
        ≤ (K * W (stepSiteZ4 x d)) * g (stepSiteZ4 x d) :=
          mul_le_mul_of_nonneg_right hW_le (hg_nn _)
      _ = K * (W (stepSiteZ4 x d) * g (stepSiteZ4 x d)) := by ring
  calc ∑ x ∈ F, W x * f x
      ≤ ∑ x ∈ F, K * (W (emb x) * g (emb x)) := Finset.sum_le_sum fun x _ => hpt x
    _ = K * ∑ y ∈ F.map emb, W y * g y := by rw [← Finset.mul_sum, Finset.sum_map]
    _ ≤ K * ∑' y : SiteZ4, W y * g y := mul_le_mul_of_nonneg_left
        (hsum_g.sum_le_tsum (F.map emb) fun y _ => mul_nonneg (hW_nn y) (hg_nn y)) hK_nn

private theorem sum_weighted_id_le {W g : SiteZ4 → ℝ} {K : ℝ}
    (hW_nn : ∀ x, 0 ≤ W x) (hg_nn : ∀ y, 0 ≤ g y) (hK1 : 1 ≤ K)
    (hsum_g : Summable (fun y => W y * g y)) (F : Finset SiteZ4) :
    ∑ x ∈ F, W x * g x ≤ K * ∑' y : SiteZ4, W y * g y := by
  have h1 : ∑ x ∈ F, W x * g x ≤ ∑' y : SiteZ4, W y * g y :=
    hsum_g.sum_le_tsum F fun y _ => mul_nonneg (hW_nn y) (hg_nn y)
  have hts_nn : 0 ≤ ∑' y : SiteZ4, W y * g y :=
    tsum_nonneg fun y => mul_nonneg (hW_nn y) (hg_nn y)
  nlinarith

private theorem siteD_eq_fin6_qJac (U : LinkField (SUN 2)) (x : SiteZ4) :
    siteD U x = (1 / 8 : ℝ) * ∑ l : Fin 4, ∑ q : Fin 6, ∑ b_l : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      qJacNorm U x (b_l, l)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2) := by
  unfold siteD
  simp_rw [qJacNorm_def]
  have hc_eq : ∀ c : SignedDir,
      (∑ a : SignedDir, ∑ b : SignedDir, qJacNorm U x c a b) =
        2 * ∑ q : Fin 6, ∑ b₁ : Bool, ∑ b₂ : Bool,
          qJacNorm U x c (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2) := by
    intro c
    simp only [Fintype.sum_prod_type]
    have hreord : (∑ s₁ : Bool, ∑ μ : Fin 4, ∑ s₂ : Bool, ∑ ν : Fin 4,
        qJacNorm U x c (s₁, μ) (s₂, ν)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s₁ : Bool, ∑ s₂ : Bool,
          qJacNorm U x c (s₁, μ) (s₂, ν) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      calc (∑ s₁ : Bool, ∑ s₂ : Bool, ∑ ν : Fin 4, _)
          = ∑ s₁ : Bool, ∑ ν : Fin 4, ∑ s₂ : Bool, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ν : Fin 4, ∑ s₁ : Bool, ∑ s₂ : Bool, _ := Finset.sum_comm
    rw [hreord]
    let G (μ ν : Fin 4) : ℝ := ∑ s₁ : Bool, ∑ s₂ : Bool, qJacNorm U x c (s₁, μ) (s₂, ν)
    have hG_zero : ∀ μ : Fin 4, G μ μ = 0 := fun μ => by
      dsimp [G]
      exact Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun s₂ _ =>
        qJacNorm_axis_eq U x c s₁ s₂ μ
    have hG_sym : ∀ μ ν : Fin 4, G ν μ = G μ ν := fun μ ν => by
      dsimp [G]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ =>
        qJacNorm_swap U x c (s₁, μ) (s₂, ν)
    change (∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν) =
      2 * ∑ q : Fin 6, G (fin6ToAxisPair4 q).1.1 (fin6ToAxisPair4 q).1.2
    simp only [Fin.sum_univ_four, Fin.sum_univ_six, fin6ToAxisPair4,
      hG_zero, hG_sym 1 0, hG_sym 2 0, hG_sym 3 0, hG_sym 2 1, hG_sym 3 1, hG_sym 3 2]
    ring
  simp_rw [hc_eq]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hcomm_inner : ∀ l : Fin 4,
      (∑ b_l : Bool, ∑ q : Fin 6, ∑ b₁ : Bool, ∑ b₂ : Bool,
        qJacNorm U x (b_l, l)
          (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)) =
      ∑ q : Fin 6, ∑ b_l : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        qJacNorm U x (b_l, l)
          (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2) := fun _ => Finset.sum_comm
  simp_rw [hcomm_inner]
  ring

private noncomputable def siteDSlotBase (U : LinkField (SUN 2)) (x : SiteZ4)
    (l : Fin 4) (q : Fin 6) : ℝ :=
  if l = (fin6ToAxisPair4 q).1.1 then
    (1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
      qJacNorm U x (!b₁, (fin6ToAxisPair4 q).1.1)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
  else if l = (fin6ToAxisPair4 q).1.2 then
    (1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
      qJacNorm U x (!b₂, (fin6ToAxisPair4 q).1.2)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
  else
    (1 / 8 : ℝ) * ∑ b_l : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      qJacNorm U x (b_l, l)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)

private noncomputable def siteDSlotExtra (U : LinkField (SUN 2)) (x : SiteZ4)
    (l : Fin 4) (q : Fin 6) : ℝ :=
  if l = (fin6ToAxisPair4 q).1.1 then
    (1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
      qJacNorm U x (!b₁, (fin6ToAxisPair4 q).1.1)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
  else if l = (fin6ToAxisPair4 q).1.2 then
    (1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
      qJacNorm U x (!b₂, (fin6ToAxisPair4 q).1.2)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
  else
    0

private noncomputable def siteDSlotPos (U : LinkField (SUN 2)) (x : SiteZ4)
    (l : Fin 4) (q : Fin 6) : ℝ :=
  if l = (fin6ToAxisPair4 q).1.1 then
    (1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
      qJacNorm U x (b₁, (fin6ToAxisPair4 q).1.1)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
  else if l = (fin6ToAxisPair4 q).1.2 then
    (1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
      qJacNorm U x (b₂, (fin6ToAxisPair4 q).1.2)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
  else
    0

private theorem siteDSlotBase_nonneg (U : LinkField (SUN 2)) (x : SiteZ4)
    (l : Fin 4) (q : Fin 6) : 0 ≤ siteDSlotBase U x l q := by
  unfold siteDSlotBase
  split_ifs
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      qJacNorm_nonneg _ _ _ _ _)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      qJacNorm_nonneg _ _ _ _ _)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => qJacNorm_nonneg _ _ _ _ _)

private theorem siteDSlotPos_nonneg (U : LinkField (SUN 2)) (x : SiteZ4)
    (l : Fin 4) (q : Fin 6) : 0 ≤ siteDSlotPos U x l q := by
  unfold siteDSlotPos
  split_ifs
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      qJacNorm_nonneg _ _ _ _ _)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      qJacNorm_nonneg _ _ _ _ _)
  · exact le_refl 0

private theorem siteDSlotExtra_le_base (U : LinkField (SUN 2)) (x : SiteZ4)
    (l : Fin 4) (q : Fin 6) : siteDSlotExtra U x l q ≤ siteDSlotBase U x l q := by
  unfold siteDSlotExtra siteDSlotBase
  split_ifs
  · exact le_refl _
  · exact le_refl _
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => qJacNorm_nonneg _ _ _ _ _)

private theorem siteD_eq_slot_sum (U : LinkField (SUN 2)) (x : SiteZ4) :
    siteD U x = ∑ l : Fin 4, ∑ q : Fin 6, (siteDSlotBase U x l q + siteDSlotPos U x l q) := by
  rw [siteD_eq_fin6_qJac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold siteDSlotBase siteDSlotPos
  by_cases hli : l = (fin6ToAxisPair4 q).1.1
  · simp only [hli, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    cases b₁
    · simp only [Bool.not_false]
    · simp only [Bool.not_true]
      exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  · by_cases hlj : l = (fin6ToAxisPair4 q).1.2
    · have hij_ne : (fin6ToAxisPair4 q).1.2 ≠ (fin6ToAxisPair4 q).1.1 :=
        (ne_of_lt (fin6ToAxisPair4 q).2).symm
      simp only [hlj, hij_ne, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      calc (∑ b_l : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
              qJacNorm U x (b_l, (fin6ToAxisPair4 q).1.2)
                (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))
          = ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b_l : Bool,
              qJacNorm U x (b_l, (fin6ToAxisPair4 q).1.2)
                (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
            rw [Fintype.sum_bool]
            cases b₂
            · simp only [Bool.not_false]
            · simp only [Bool.not_true]; exact add_comm _ _
    · simp only [hli, hlj, ↓reduceIte, add_zero]

private theorem siteDStar_eq_slot_sum (U : LinkField (SUN 2)) (x : SiteZ4) :
    siteDStar U x = ∑ l : Fin 4, ∑ q : Fin 6, (siteDSlotBase U x l q + siteDSlotExtra U x l q) := by
  unfold siteDStar
  have hreord : (1 / 16 : ℝ) *
      (∑ s : Fin 4 → Bool, ∑ l : Fin 4, ∑ q : Fin 6, quatMatNormSq (katoRawXMat U x s l q)) =
      ∑ l : Fin 4, ∑ q : Fin 6, (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool,
        quatMatNormSq (katoRawXMat U x s l q) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hreord]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
  unfold siteDSlotBase siteDSlotExtra
  by_cases hli : l = (fin6ToAxisPair4 q).1.1
  · simp only [hli, ↓reduceIte]
    have hs : ∀ s : Fin 4 → Bool,
        quatMatNormSq (katoRawXMat U x s (fin6ToAxisPair4 q).1.1 q) =
          qJacNorm U x (!s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
            (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
            (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) := fun s => by
      unfold katoRawXMat
      simp only [↓reduceIte, qDir, negDir]
      rw [quatMatNormSq_real_smul_sign _ (by rw [neg_sq, qSign_sq]), qJacNorm_def]
    simp_rw [hs]
    rw [sum_quad_two_axes q (fun b₁ b₂ =>
      qJacNorm U x (!b₁, (fin6ToAxisPair4 q).1.1)
        (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))]
    ring
  · by_cases hlj : l = (fin6ToAxisPair4 q).1.2
    · have hij_ne : (fin6ToAxisPair4 q).1.2 ≠ (fin6ToAxisPair4 q).1.1 :=
        (ne_of_lt (fin6ToAxisPair4 q).2).symm
      simp only [hlj, hij_ne, ↓reduceIte]
      have hs : ∀ s : Fin 4 → Bool,
          quatMatNormSq (katoRawXMat U x s (fin6ToAxisPair4 q).1.2 q) =
            qJacNorm U x (!s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2)
              (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
              (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) := fun s => by
        unfold katoRawXMat
        simp only [hij_ne, ↓reduceIte, qDir, negDir]
        rw [quatMatNormSq_real_smul_sign _ (qSign_sq s _), qJacNorm_def, qJacNorm_swap]
      simp_rw [hs]
      rw [sum_quad_two_axes q (fun b₁ b₂ =>
        qJacNorm U x (!b₂, (fin6ToAxisPair4 q).1.2)
          (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))]
      ring
    · simp only [hli, hlj, ↓reduceIte, add_zero]
      have hs : ∀ s : Fin 4 → Bool, quatMatNormSq (katoRawXMat U x s l q) =
          qJacNorm U x (s l, l)
            (s (fin6ToAxisPair4 q).1.1, (fin6ToAxisPair4 q).1.1)
            (s (fin6ToAxisPair4 q).1.2, (fin6ToAxisPair4 q).1.2) := fun s => by
        unfold katoRawXMat
        simp only [hli, hlj, ↓reduceIte, qDir]
        rw [quatMatNormSq_real_smul_sign _
          (by rw [mul_pow, mul_pow, qSign_sq, qSign_sq, qSign_sq]; norm_num), qJacNorm_def]
      simp_rw [hs]
      rw [sum_quad_three_axes hli hlj
        (fun b_l b₁ b₂ => qJacNorm U x (b_l, l)
          (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))]
      ring

theorem siteDStar_le_two_siteD (U : LinkField (SUN 2)) (x : SiteZ4) :
    siteDStar U x ≤ 2 * siteD U x := by
  rw [siteDStar_eq_slot_sum, siteD_eq_slot_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have hb := siteDSlotBase_nonneg U x l q
  have hp := siteDSlotPos_nonneg U x l q
  have he := siteDSlotExtra_le_base U x l q
  linarith

private theorem siteDSlot_add_le_siteD (U : LinkField (SUN 2)) (y : SiteZ4)
    (l : Fin 4) (q : Fin 6) :
    siteDSlotBase U y l q + siteDSlotPos U y l q ≤ siteD U y := by
  rw [siteD_eq_slot_sum]
  have h1 : siteDSlotBase U y l q + siteDSlotPos U y l q ≤
      ∑ q' : Fin 6, (siteDSlotBase U y l q' + siteDSlotPos U y l q') :=
    Finset.single_le_sum (fun q' _ => add_nonneg (siteDSlotBase_nonneg U y l q')
      (siteDSlotPos_nonneg U y l q')) (Finset.mem_univ q)
  have h2 : ∑ q' : Fin 6, (siteDSlotBase U y l q' + siteDSlotPos U y l q') ≤
      ∑ l' : Fin 4, ∑ q' : Fin 6, (siteDSlotBase U y l' q' + siteDSlotPos U y l' q') :=
    Finset.single_le_sum (f := fun l' => ∑ q' : Fin 6, (siteDSlotBase U y l' q' + siteDSlotPos U y l' q'))
      (fun l' _ => Finset.sum_nonneg fun q' _ => add_nonneg (siteDSlotBase_nonneg U y l' q')
        (siteDSlotPos_nonneg U y l' q')) (Finset.mem_univ l)
  exact le_trans h1 h2

/-- **Weighted & Unweighted `siteDStar` Dominance (`K = 1` for unweighted, `K = e^{1/s}` for `P_s`)**:
Whenever `0 ≤ W`, `1 ≤ K`, `∀ y d, W (y + d) ≤ K * W y`, and `Summable (fun x => W x * siteD U x)`,
`Summable (fun x => W x * siteDStar U x)` and `∑'_x W_x siteDStar_x ≤ K * ∑'_x W_x siteD_x`. -/
theorem tsum_weighted_siteDStar_le (U : LinkField (SUN 2))
    (W : SiteZ4 → ℝ) (hW_nn : ∀ x, 0 ≤ W x)
    {K : ℝ} (hK1 : 1 ≤ K) (hW_step : ∀ (y : SiteZ4) (d : SignedDir), W (stepSiteZ4 y d) ≤ K * W y)
    (hsum : Summable (fun x : SiteZ4 => W x * siteD U x)) :
    Summable (fun x : SiteZ4 => W x * siteDStar U x) ∧
      (∑' x : SiteZ4, W x * siteDStar U x) ≤ K * ∑' x : SiteZ4, W x * siteD U x := by
  have hK_nn : 0 ≤ K := by linarith
  have hsum_star : Summable (fun x : SiteZ4 => W x * siteDStar U x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hW_nn x) (siteDStar_nonneg U x))
      (fun x => by
        have h := mul_le_mul_of_nonneg_left (siteDStar_le_two_siteD U x) (hW_nn x)
        linarith)
      (hsum.mul_left 2)
  refine ⟨hsum_star, hsum_star.tsum_le_of_sum_le fun F => ?_⟩
  have hsum_bp_all : ∀ (l : Fin 4) (q : Fin 6),
      Summable (fun y : SiteZ4 => W y * (siteDSlotBase U y l q + siteDSlotPos U y l q)) :=
    fun l q => Summable.of_nonneg_of_le
      (fun y => mul_nonneg (hW_nn y) (add_nonneg (siteDSlotBase_nonneg U y l q)
        (siteDSlotPos_nonneg U y l q)))
      (fun y => mul_le_mul_of_nonneg_left (siteDSlot_add_le_siteD U y l q) (hW_nn y)) hsum
  have hslot_le : ∀ (l : Fin 4) (q : Fin 6),
      ∑ x ∈ F, W x * (siteDSlotBase U x l q + siteDSlotExtra U x l q) ≤
        K * ∑' y : SiteZ4, W y * (siteDSlotBase U y l q + siteDSlotPos U y l q) := by
    intro l q
    have hsum_bp := hsum_bp_all l q
    have hsum_b : Summable (fun y => W y * siteDSlotBase U y l q) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg (hW_nn y) (siteDSlotBase_nonneg U y l q))
        (fun y => mul_le_mul_of_nonneg_left (by linarith [siteDSlotPos_nonneg U y l q]) (hW_nn y))
        hsum_bp
    have hsum_p : Summable (fun y => W y * siteDSlotPos U y l q) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg (hW_nn y) (siteDSlotPos_nonneg U y l q))
        (fun y => mul_le_mul_of_nonneg_left (by linarith [siteDSlotBase_nonneg U y l q]) (hW_nn y))
        hsum_bp
    have hbase_le : ∑ x ∈ F, W x * siteDSlotBase U x l q ≤
        K * ∑' y : SiteZ4, W y * siteDSlotBase U y l q :=
      sum_weighted_id_le hW_nn (fun y => siteDSlotBase_nonneg U y l q) hK1 hsum_b F
    have hextra_le : ∑ x ∈ F, W x * siteDSlotExtra U x l q ≤
        K * ∑' y : SiteZ4, W y * siteDSlotPos U y l q := by
      unfold siteDSlotExtra siteDSlotPos
      by_cases hli : l = (fin6ToAxisPair4 q).1.1
      · simp only [hli, ↓reduceIte]
        let g1 (b₁ : Bool) (y : SiteZ4) : ℝ :=
          (1 / 8 : ℝ) * ∑ b₂ : Bool,
            qJacNorm U y (b₁, (fin6ToAxisPair4 q).1.1)
              (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
        let f1 (b₁ : Bool) (x : SiteZ4) : ℝ :=
          (1 / 8 : ℝ) * ∑ b₂ : Bool,
            qJacNorm U x (!b₁, (fin6ToAxisPair4 q).1.1)
              (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
        have hg1_nn : ∀ b₁ y, 0 ≤ g1 b₁ y := fun b₁ y =>
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => qJacNorm_nonneg _ _ _ _ _)
        have hsum_p_i : Summable (fun y : SiteZ4 => W y * (g1 true y + g1 false y)) := by
          have heq : (fun y : SiteZ4 => W y * (g1 true y + g1 false y)) =
              fun y : SiteZ4 => W y * siteDSlotPos U y l q := by
            funext y; rw [hli]; unfold siteDSlotPos
            simp only [↓reduceIte, g1, Fintype.sum_bool]; ring
          rw [heq]; exact hsum_p
        have hsum_g1 : ∀ b₁ : Bool, Summable (fun y => W y * g1 b₁ y) := fun b₁ =>
          Summable.of_nonneg_of_le (fun y => mul_nonneg (hW_nn y) (hg1_nn b₁ y))
            (fun y => mul_le_mul_of_nonneg_left
              (by cases b₁ <;> linarith [hg1_nn true y, hg1_nn false y]) (hW_nn y))
            hsum_p_i
        have hstep1 : ∀ b₁ : Bool,
            ∑ x ∈ F, W x * f1 b₁ x ≤ K * ∑' y : SiteZ4, W y * g1 b₁ y := fun b₁ =>
          sum_weighted_step_le hW_nn (hg1_nn b₁) hK_nn hW_step (!b₁, (fin6ToAxisPair4 q).1.1)
            (fun x => by
              dsimp only [f1, g1]
              congr 1; refine Finset.sum_congr rfl fun b₂ _ => ?_
              exact qJacNorm_negDir U x (b₁, (fin6ToAxisPair4 q).1.1)
                (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))
            (hsum_g1 b₁) F
        have hF1 : (∑ x ∈ F, W x * ((1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
            qJacNorm U x (!b₁, (fin6ToAxisPair4 q).1.1)
              (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))) =
            (∑ x ∈ F, W x * f1 true x) + (∑ x ∈ F, W x * f1 false x) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [f1]; rw [Fintype.sum_bool]; ring
        have hT1 : (∑' y : SiteZ4, W y * ((1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
            qJacNorm U y (b₁, (fin6ToAxisPair4 q).1.1)
              (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))) =
            (∑' y : SiteZ4, W y * g1 true y) + (∑' y : SiteZ4, W y * g1 false y) := by
          rw [← Summable.tsum_add (hsum_g1 true) (hsum_g1 false)]
          congr 1; funext y; dsimp only [g1]; rw [Fintype.sum_bool]; ring
        rw [hF1, hT1]
        linarith [hstep1 true, hstep1 false]
      · by_cases hlj : l = (fin6ToAxisPair4 q).1.2
        · have hij_ne : (fin6ToAxisPair4 q).1.2 ≠ (fin6ToAxisPair4 q).1.1 :=
            (ne_of_lt (fin6ToAxisPair4 q).2).symm
          simp only [hlj, hij_ne, ↓reduceIte]
          let g2 (b₂ : Bool) (y : SiteZ4) : ℝ :=
            (1 / 8 : ℝ) * ∑ b₁ : Bool,
              qJacNorm U y (b₂, (fin6ToAxisPair4 q).1.2)
                (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
          let f2 (b₂ : Bool) (x : SiteZ4) : ℝ :=
            (1 / 8 : ℝ) * ∑ b₁ : Bool,
              qJacNorm U x (!b₂, (fin6ToAxisPair4 q).1.2)
                (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2)
          have hg2_nn : ∀ b₂ y, 0 ≤ g2 b₂ y := fun b₂ y =>
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => qJacNorm_nonneg _ _ _ _ _)
          have hsum_p_j : Summable (fun y : SiteZ4 => W y * (g2 true y + g2 false y)) := by
            have heq : (fun y : SiteZ4 => W y * (g2 true y + g2 false y)) =
                fun y : SiteZ4 => W y * siteDSlotPos U y l q := by
              funext y; rw [hlj]; unfold siteDSlotPos
              simp only [hij_ne, ↓reduceIte]
              rw [Finset.sum_comm, Fintype.sum_bool]
              dsimp only [g2]; ring
            rw [heq]; exact hsum_p
          have hsum_g2 : ∀ b₂ : Bool, Summable (fun y => W y * g2 b₂ y) := fun b₂ =>
            Summable.of_nonneg_of_le (fun y => mul_nonneg (hW_nn y) (hg2_nn b₂ y))
              (fun y => mul_le_mul_of_nonneg_left
                (by cases b₂ <;> linarith [hg2_nn true y, hg2_nn false y]) (hW_nn y))
              hsum_p_j
          have hstep2 : ∀ b₂ : Bool,
              ∑ x ∈ F, W x * f2 b₂ x ≤ K * ∑' y : SiteZ4, W y * g2 b₂ y := fun b₂ =>
            sum_weighted_step_le hW_nn (hg2_nn b₂) hK_nn hW_step (!b₂, (fin6ToAxisPair4 q).1.2)
              (fun x => by
                dsimp only [f2, g2]
                congr 1; refine Finset.sum_congr rfl fun b₁ _ => ?_
                exact qJacNorm_negDir U x (b₂, (fin6ToAxisPair4 q).1.2)
                  (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))
              (hsum_g2 b₂) F
          have hF2 : (∑ x ∈ F, W x * ((1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
              qJacNorm U x (!b₂, (fin6ToAxisPair4 q).1.2)
                (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))) =
              (∑ x ∈ F, W x * f2 true x) + (∑ x ∈ F, W x * f2 false x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [f2]; rw [Finset.sum_comm, Fintype.sum_bool]; ring
          have hT2 : (∑' y : SiteZ4, W y * ((1 / 8 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
              qJacNorm U y (b₂, (fin6ToAxisPair4 q).1.2)
                (b₁, (fin6ToAxisPair4 q).1.1) (b₂, (fin6ToAxisPair4 q).1.2))) =
              (∑' y : SiteZ4, W y * g2 true y) + (∑' y : SiteZ4, W y * g2 false y) := by
            rw [← Summable.tsum_add (hsum_g2 true) (hsum_g2 false)]
            congr 1; funext y; dsimp only [g2]; rw [Finset.sum_comm, Fintype.sum_bool]; ring
          rw [hF2, hT2]
          linarith [hstep2 true, hstep2 false]
        · simp only [hli, hlj, ↓reduceIte, mul_zero, Finset.sum_const_zero, tsum_zero]
          exact le_refl 0
    have hts_add : (∑' y : SiteZ4, W y * (siteDSlotBase U y l q + siteDSlotPos U y l q)) =
        (∑' y : SiteZ4, W y * siteDSlotBase U y l q) +
          (∑' y : SiteZ4, W y * siteDSlotPos U y l q) := by
      have heq : (fun y => W y * (siteDSlotBase U y l q + siteDSlotPos U y l q)) =
          fun y => W y * siteDSlotBase U y l q + W y * siteDSlotPos U y l q := by
        funext y; ring
      rw [heq, Summable.tsum_add hsum_b hsum_p]
    have hF_add : ∑ x ∈ F, W x * (siteDSlotBase U x l q + siteDSlotExtra U x l q) =
        (∑ x ∈ F, W x * siteDSlotBase U x l q) + (∑ x ∈ F, W x * siteDSlotExtra U x l q) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hF_add, hts_add]
    linarith
  have hF_rew : ∑ x ∈ F, W x * siteDStar U x =
      ∑ l : Fin 4, ∑ q : Fin 6, ∑ x ∈ F, W x * (siteDSlotBase U x l q + siteDSlotExtra U x l q) := by
    simp_rw [siteDStar_eq_slot_sum, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  have hts_rew : (∑' y : SiteZ4, W y * siteD U y) =
      ∑ l : Fin 4, ∑ q : Fin 6, ∑' y : SiteZ4, W y * (siteDSlotBase U y l q + siteDSlotPos U y l q) := by
    have hfun : (fun y : SiteZ4 => W y * siteD U y) =
        fun y : SiteZ4 => ∑ l : Fin 4, ∑ q : Fin 6,
          W y * (siteDSlotBase U y l q + siteDSlotPos U y l q) := by
      funext y; rw [siteD_eq_slot_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
    rw [hfun, Summable.tsum_finsetSum (fun l _ => summable_sum fun q _ => hsum_bp_all l q)]
    exact Finset.sum_congr rfl fun l _ => Summable.tsum_finsetSum fun q _ => hsum_bp_all l q
  rw [hF_rew, hts_rew, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => hslot_le l q

/-- Pointwise reverse-triangle curvature difference bound
`∑_{i=0}^3 (siteH (x + e_i) - siteH x)² ≤ (1/8) ∑_{i=0}^3 ∑_{a, b} |jacMat x (+, i) a b|²`. -/
theorem sum_siteH_diff_sq_pt_le (U : LinkField (SUN 2)) (x : SiteZ4) :
    ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2 ≤
      (1 / 8 : ℝ) * ∑ i : Fin 4, ∑ a : SignedDir, ∑ b : SignedDir,
        quatMatNormSq (jacMat U x (true, i) a b) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let v₁ (p : SignedDir × SignedDir) : ℝ :=
    Real.sqrt ((1 / 8 : ℝ) * quatMatNormSq (commMat U (shiftSiteZ4 x i) p.1 p.2))
  let v₀ (p : SignedDir × SignedDir) : ℝ :=
    Real.sqrt ((1 / 8 : ℝ) * quatMatNormSq (commMat U x p.1 p.2))
  have hv₁_sq : ∑ p : SignedDir × SignedDir, v₁ p ^ 2 = siteH2 U (shiftSiteZ4 x i) := by
    have hs : ∀ p : SignedDir × SignedDir, v₁ p ^ 2 =
        (1 / 8 : ℝ) * quatMatNormSq (commMat U (shiftSiteZ4 x i) p.1 p.2) := fun p =>
      Real.sq_sqrt (mul_nonneg (by norm_num) (quatMatNormSq_nonneg _))
    simp_rw [hs]; rw [Fintype.sum_prod_type]; unfold siteH2
    simp_rw [← Finset.mul_sum]
  have hv₀_sq : ∑ p : SignedDir × SignedDir, v₀ p ^ 2 = siteH2 U x := by
    have hs : ∀ p : SignedDir × SignedDir, v₀ p ^ 2 =
        (1 / 8 : ℝ) * quatMatNormSq (commMat U x p.1 p.2) := fun p =>
      Real.sq_sqrt (mul_nonneg (by norm_num) (quatMatNormSq_nonneg _))
    simp_rw [hs]; rw [Fintype.sum_prod_type]; unfold siteH2
    simp_rw [← Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SignedDir × SignedDir)) v₁ v₀
  rw [hv₁_sq, hv₀_sq] at hcs
  have hprod_le : ∑ p : SignedDir × SignedDir, v₁ p * v₀ p ≤
      siteH U (shiftSiteZ4 x i) * siteH U x := by
    have hnn : 0 ≤ siteH U (shiftSiteZ4 x i) * siteH U x :=
      mul_nonneg (siteH_nonneg _ _) (siteH_nonneg _ _)
    have hrhs_sq : (siteH U (shiftSiteZ4 x i) * siteH U x) ^ 2 =
        siteH2 U (shiftSiteZ4 x i) * siteH2 U x := by
      rw [mul_pow, siteH_sq, siteH_sq]
    rw [← hrhs_sq] at hcs
    nlinarith [sq_nonneg (∑ p : SignedDir × SignedDir, v₁ p * v₀ p -
                siteH U (shiftSiteZ4 x i) * siteH U x),
               sq_nonneg (∑ p : SignedDir × SignedDir, v₁ p * v₀ p +
                siteH U (shiftSiteZ4 x i) * siteH U x)]
  have hrev : (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2 ≤
      ∑ p : SignedDir × SignedDir, (v₁ p - v₀ p) ^ 2 := by
    have hexp : ∑ p : SignedDir × SignedDir, (v₁ p - v₀ p) ^ 2 =
        (∑ p : SignedDir × SignedDir, v₁ p ^ 2) -
          2 * (∑ p : SignedDir × SignedDir, v₁ p * v₀ p) +
          (∑ p : SignedDir × SignedDir, v₀ p ^ 2) := by
      have h1 : ∀ p, (v₁ p - v₀ p) ^ 2 = (v₁ p ^ 2 - 2 * (v₁ p * v₀ p)) + v₀ p ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hv₁_sq, hv₀_sq, sub_sq, siteH_sq, siteH_sq]
    linarith
  refine le_trans hrev ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  dsimp [v₁, v₀]
  let X := (signedLinkSUN U x (true, i)).1 * commMat U (shiftSiteZ4 x i) a b
  let Y := commMat U x a b * (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, i)).1
  have hnX : quatMatNormSq X = quatMatNormSq (commMat U (shiftSiteZ4 x i) a b) :=
    quatMatInner_mul_left_unitary (signedLinkSUN U x (true, i)) _ _
  have hnY : quatMatNormSq Y = quatMatNormSq (commMat U x a b) :=
    quatMatInner_mul_right_unitary _ _ (signedLinkSUN U (stepSiteZ4 (stepSiteZ4 x a) b) (true, i))
  have hJ : jacMat U x (true, i) a b = X - Y := rfl
  have hnJ : quatMatNormSq (X - Y) = quatMatNormSq X - 2 * quatMatInner X Y + quatMatNormSq Y := by
    unfold quatMatNormSq
    rw [quatMatInner_sub_left, quatMatInner_comm X (X - Y), quatMatInner_sub_left,
        quatMatInner_comm Y (X - Y), quatMatInner_sub_left, quatMatInner_comm Y X]
    ring
  have hip_le : quatMatInner X Y ≤ Real.sqrt (quatMatNormSq X) * Real.sqrt (quatMatNormSq Y) :=
    le_trans (le_abs_self _) (quatMatInner_le_sqrt_mul X Y)
  have hpull8 : ∀ r : ℝ, 0 ≤ r → Real.sqrt ((1 / 8 : ℝ) * r) = Real.sqrt (1 / 8) * Real.sqrt r :=
    fun r _ => Real.sqrt_mul (by norm_num) r
  rw [hpull8 _ (quatMatNormSq_nonneg _), hpull8 _ (quatMatNormSq_nonneg _), ← mul_sub, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hJ, hnJ, ← hnX, ← hnY, sub_sq,
      Real.sq_sqrt (quatMatNormSq_nonneg X), Real.sq_sqrt (quatMatNormSq_nonneg Y)]
  linarith

/-- **Weighted & Unweighted Curvature-Amplitude Gradient Dominance**:
Whenever `0 ≤ W`, `1 ≤ K`, `∀ y d, W (y + d) ≤ K * W y`, and `Summable (fun x => W x * siteD U x)`,
`Summable (fun x => W x * ∑_i (siteH (x + e_i) - siteH x)²)` and
`∑'_x W_x ∑_i (siteH (x + e_i) - siteH x)² ≤ K * ∑'_x W_x siteD_x`. -/
theorem tsum_weighted_siteH_diff_sq_le (U : LinkField (SUN 2))
    (W : SiteZ4 → ℝ) (hW_nn : ∀ x, 0 ≤ W x)
    {K : ℝ} (hK1 : 1 ≤ K) (hW_step : ∀ (y : SiteZ4) (d : SignedDir), W (stepSiteZ4 y d) ≤ K * W y)
    (hsum : Summable (fun x : SiteZ4 => W x * siteD U x)) :
    Summable (fun x : SiteZ4 => W x * ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2) ∧
      (∑' x : SiteZ4, W x * ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2) ≤
        K * ∑' x : SiteZ4, W x * siteD U x := by
  have hK_nn : 0 ≤ K := by linarith
  let JT (c : SignedDir) (z : SiteZ4) : ℝ :=
    (1 / 16 : ℝ) * ∑ a : SignedDir, ∑ b : SignedDir, qJacNorm U z c a b
  have hJT_nn : ∀ c z, 0 ≤ JT c z := fun c z =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      qJacNorm_nonneg _ _ _ _ _)
  have hsiteD_JT : ∀ z : SiteZ4, siteD U z = ∑ c : SignedDir, JT c z := by
    intro z; unfold siteD; simp_rw [qJacNorm_def]; dsimp only [JT]; rw [Finset.mul_sum]
  have hpt_JT : ∀ x : SiteZ4,
      ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2 ≤
        ∑ i : Fin 4, (2 * JT (true, i) x) := by
    intro x
    refine le_trans (sum_siteH_diff_sq_pt_le U x) (le_of_eq ?_)
    simp_rw [qJacNorm_def]; dsimp only [JT]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpt2 : ∀ x : SiteZ4, ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2 ≤
      2 * siteD U x := by
    intro x
    refine le_trans (hpt_JT x) ?_
    rw [hsiteD_JT x, Fintype.sum_prod_type, Fintype.sum_bool]
    have h1 : ∑ i : Fin 4, (2 * JT (true, i) x) = 2 * ∑ i : Fin 4, JT (true, i) x :=
      (Finset.mul_sum _ _ _).symm
    have h2 : 0 ≤ ∑ i : Fin 4, JT (false, i) x := Finset.sum_nonneg fun i _ => hJT_nn (false, i) x
    linarith
  have hsum_diff : Summable (fun x : SiteZ4 =>
      W x * ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (hW_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (fun x => by have h := mul_le_mul_of_nonneg_left (hpt2 x) (hW_nn x); linarith)
      (hsum.mul_left 2)
  refine ⟨hsum_diff, hsum_diff.tsum_le_of_sum_le fun F => ?_⟩
  have hsum_JT : ∀ c : SignedDir, Summable (fun z : SiteZ4 => W z * JT c z) := fun c =>
    Summable.of_nonneg_of_le (fun z => mul_nonneg (hW_nn z) (hJT_nn c z))
      (fun z => mul_le_mul_of_nonneg_left (by
        rw [hsiteD_JT z]
        exact Finset.single_le_sum (fun c' _ => hJT_nn c' z) (Finset.mem_univ c)) (hW_nn z))
      hsum
  have hi_le : ∀ i : Fin 4,
      ∑ x ∈ F, W x * (2 * JT (true, i) x) ≤
        K * ((∑' y : SiteZ4, W y * JT (true, i) y) + (∑' y : SiteZ4, W y * JT (false, i) y)) := by
    intro i
    have h1 : ∑ x ∈ F, W x * JT (true, i) x ≤ K * ∑' y : SiteZ4, W y * JT (true, i) y :=
      sum_weighted_id_le hW_nn (hJT_nn (true, i)) hK1 (hsum_JT (true, i)) F
    have h2 : ∑ x ∈ F, W x * JT (true, i) x ≤ K * ∑' y : SiteZ4, W y * JT (false, i) y :=
      sum_weighted_step_le hW_nn (hJT_nn (false, i)) hK_nn hW_step (true, i)
        (fun x => by
          dsimp only [JT]; congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have h := qJacNorm_negDir U (stepSiteZ4 x (true, i)) (true, i) a b
          have hback : stepSiteZ4 (stepSiteZ4 x (true, i)) (false, i) = x :=
            unShiftSiteZ4_shiftSiteZ4 x i
          simp only [negDir, Bool.not_true] at h
          rw [hback] at h
          exact h.symm)
        (hsum_JT (false, i)) F
    have hsplit : ∑ x ∈ F, W x * (2 * JT (true, i) x) =
        (∑ x ∈ F, W x * JT (true, i) x) + (∑ x ∈ F, W x * JT (true, i) x) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]; linarith
  calc ∑ x ∈ F, W x * ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2
      ≤ ∑ x ∈ F, W x * ∑ i : Fin 4, (2 * JT (true, i) x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_JT x) (hW_nn x)
    _ = ∑ i : Fin 4, ∑ x ∈ F, W x * (2 * JT (true, i) x) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ i : Fin 4, K * ((∑' y : SiteZ4, W y * JT (true, i) y) +
          (∑' y : SiteZ4, W y * JT (false, i) y)) :=
        Finset.sum_le_sum fun i _ => hi_le i
    _ = K * ∑' y : SiteZ4, W y * siteD U y := by
        rw [← Finset.mul_sum]
        congr 1
        have hfun : (fun y : SiteZ4 => W y * siteD U y) =
            fun y : SiteZ4 => ∑ i : Fin 4, (W y * JT (true, i) y + W y * JT (false, i) y) := by
          funext y
          rw [hsiteD_JT y, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
              Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hfun, Summable.tsum_finsetSum (fun i _ => (hsum_JT (true, i)).add (hsum_JT (false, i)))]
        exact Finset.sum_congr rfl fun i _ =>
          (Summable.tsum_add (hsum_JT (true, i)) (hsum_JT (false, i))).symm

end TruthMines.Results.YangMills4DStationaryGap
