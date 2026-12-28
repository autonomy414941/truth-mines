module

public import TruthMines.Results.TetrahedronPackingDensity.CapReplacement
public import TruthMines.Results.TetrahedronPackingDensity.WedgeVolumeDerivatives


/-!
# Local Uncovered Volume Lower Bound Across All Ten States

This module chains the cap-replacement / distance-sorting framework (`CapReplacement.lean`),
the two-radius and five-radius wedge volume derivative bounds (`WedgeVolumeDerivatives.lean`),
and the kernel-checked rational certificates (`TrigAndNumericBounds.lean`) through all ten
intermediate `(c, w)` local states `(1, 2)` through `(0, 6)`:

1. `(1, 2)` via two-radius cancellation at `L = 6 / 5` (`validLocalBound_1_2`)
2. `(2, 2)` via spherical surface + cap-limit elimination (`validLocalBound_2_2`)
3. `(0, 3)` via two-radius cancellation at `L = 26 / 25` (`validLocalBound_0_3`)
4. `(1, 3)` via spherical surface + cap-limit elimination (`validLocalBound_1_3`)
5. `(0, 4)` via five-radius 4th-order moment cancellation (`validLocalBound_0_4`)
6. `(3, 2)` via spherical surface + cap-limit elimination (`validLocalBound_3_2`)
7. `(2, 3)` via spherical surface + cap-limit elimination (`validLocalBound_2_3`)
8. `(1, 4)` via spherical surface + cap-limit elimination (`validLocalBound_1_4`)
9. `(0, 5)` via five-radius 4th-order moment cancellation (`validLocalBound_0_5`)
10. `(0, 6)` via spherical surface elimination (`validLocalBound_0_6`)

Finally, `LocalConfig.localVoidFraction_le_uncoveredFraction` proves that **every** local wedge
configuration `K : LocalConfig 0 M` with an arbitrary finite number `M : ℕ` of neighbor wedges
leaves at least `localVoidFraction = 51 / 20_000_000_000` of the unit ball uncovered.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.TetrahedronPackingDensity

/-! ## Universal `w = 1` Helper and `0 ≤ capVolumeLimit` -/

theorem validLocalBound_any_1 (c : ℕ) : ValidLocalBound c 1 (localBoundVal c 1) := by
  match c with
  | 0 => exact validLocalBound_0_1
  | 1 => exact validLocalBound_1_1
  | k + 2 => exact validLocalBound_c2_1 k

lemma capVolumeLimit_nonneg : 0 ≤ capVolumeLimit := by
  unfold capVolumeLimit
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hα : dihedralAlpha ≤ (97957 / 500000 : ℝ) := dihedralAlpha_le_rat
  have hσ : dihedralSigma ≤ (707107 / 750000 : ℝ) := dihedralSigma_le_rat
  have hσ_div : dihedralSigma / (2 * Real.pi) ≤ (707107 / 750000 : ℝ) / (2 * 3) := by
    calc dihedralSigma / (2 * Real.pi)
        ≤ (707107 / 750000 : ℝ) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hσ (by positivity)
      _ ≤ (707107 / 750000 : ℝ) / (2 * 3) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-! ## Prefix Cardinality Bounds for Sorted Body-Distance Induction -/

private lemma prefix_cap_wedge_card_bounds {n c nw : ℕ} (hn : n = c + nw)
    (isCap : Fin n → Bool)
    (hcard : (Finset.univ.filter fun i : Fin n => isCap i = true).card = c)
    (i : Fin n) :
    let c_i := (Finset.univ.filter fun j : Fin n => j.val < i.val ∧ isCap j = true).card
    let nw_i := (Finset.univ.filter fun j : Fin n => j.val < i.val ∧ isCap j = false).card
    c_i ≤ c ∧ nw_i ≤ nw ∧ c_i + nw_i < c + nw := by
  intro c_i nw_i
  let Sc : Finset (Fin n) := Finset.univ.filter fun j : Fin n => isCap j = true
  let Sw : Finset (Fin n) := Finset.univ.filter fun j : Fin n => isCap j = false
  let Pc : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val < i.val ∧ isCap j = true
  let Pw : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val < i.val ∧ isCap j = false
  have hci_le : Pc.card ≤ Sc.card := by
    refine Finset.card_le_card fun j hj => ?_
    simp only [Pc, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  have hnwi_le : Pw.card ≤ Sw.card := by
    refine Finset.card_le_card fun j hj => ?_
    simp only [Pw, Sw, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  have hSc_Sw_disj : Disjoint Sc Sw := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Sc, Sw, Finset.mem_filter] at hj1 hj2
    rw [hj1.2] at hj2
    exact Bool.false_ne_true hj2.2.symm
  have hSc_Sw_union : Sc ∪ Sw = Finset.univ := by
    ext j
    simp only [Sc, Sw, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases isCap j <;> simp
  have hSw_card : Sw.card = nw := by
    have hu := Finset.card_union_of_disjoint hSc_Sw_disj
    rw [hSc_Sw_union, Finset.card_univ, Fintype.card_fin] at hu
    have hSc : Sc.card = c := hcard
    omega
  have hPc_Pw_disj : Disjoint Pc Pw :=
    hSc_Sw_disj.mono (fun j hj => by
      simp only [Pc, Sc, Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩)
      (fun j hj => by
      simp only [Pw, Sw, Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩)
  have hPc_Pw_sub : Pc ∪ Pw ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ j⟩
    rcases Finset.mem_union.mp hj with hjc | hjw
    · simp only [Pc, Finset.mem_filter] at hjc
      exact fun heq => Nat.ne_of_lt hjc.2.1 (congrArg Fin.val heq)
    · simp only [Pw, Finset.mem_filter] at hjw
      exact fun heq => Nat.ne_of_lt hjw.2.1 (congrArg Fin.val heq)
  have hsum_le : Pc.card + Pw.card ≤ (Finset.univ.erase i).card := by
    rw [← Finset.card_union_of_disjoint hPc_Pw_disj]
    exact Finset.card_le_card hPc_Pw_sub
  have herase_card : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hi_pos : 0 < n := Nat.zero_lt_of_lt i.isLt
  refine ⟨by simpa [c_i, Pc, Sc, hcard] using hci_le,
    by simpa [nw_i, Pw, Sw, hSw_card] using hnwi_le, ?_⟩
  change Pc.card + Pw.card < c + nw
  omega

/-! ## General Two-Radius and Five-Radius Configuration Inequalities -/

private lemma LocalConfig.twoRadii_comb_bounds {c nw : ℕ} (K : LocalConfig c nw)
    (τ : Equiv.Perm (Fin nw)) {L : ℝ} (hL : 1 < L)
    (hLe : ∀ k : Fin nw, L * (K.wedges (τ k)).edgeDist < 1) :
    1 - (L / (L - 1)) * K.uncoveredFraction ≤
      ((nw + 1 : ℕ) : ℝ) * dihedralAlpha + (c : ℝ) * (1 / 2 : ℝ) +
        (L / 2) * (∑ k : Fin nw, secondDerivBound L (K.wedges (τ k)).edgeDist) := by
  have hLm1 : 0 < L - 1 := sub_pos.mpr hL
  let V1 : ℝ := dihedralAlpha +
    (∑ i : Fin c, ballFraction (K.caps i).toSet) +
    (∑ j : Fin nw, ballFraction (K.wedges j).toSet)
  let VL : ℝ := dihedralAlpha +
    (∑ i : Fin c, ballFraction ((K.caps i).mulOffset L).toSet) +
    (∑ j : Fin nw, ballFraction ((K.wedges j).mulOffset L).toSet)
  have hV1_eq : V1 = 1 - K.uncoveredFraction := by
    dsimp [V1, LocalConfig.uncoveredFraction]; ring
  have hVL_le1 : VL ≤ 1 := (K.mulOffset_occupied_bounds hL.le).2
  have hlow : 1 - (L / (L - 1)) * K.uncoveredFraction ≤ (L * V1 - VL) / (L - 1) := by
    have hnum : L * (1 - K.uncoveredFraction) - 1 ≤ L * V1 - VL := by
      rw [hV1_eq]; linarith
    calc 1 - (L / (L - 1)) * K.uncoveredFraction
        = (L * (1 - K.uncoveredFraction) - 1) / (L - 1) := by
            field_simp [hLm1.ne']; ring
      _ ≤ (L * V1 - VL) / (L - 1) :=
            div_le_div_of_nonneg_right hnum hLm1.le
  have hw_perm1 : (∑ j : Fin nw, ballFraction (K.wedges j).toSet) =
      ∑ k : Fin nw, ballFraction (K.wedges (τ k)).toSet :=
    (Equiv.sum_comp τ fun j => ballFraction (K.wedges j).toSet).symm
  have hw_permL : (∑ j : Fin nw, ballFraction ((K.wedges j).mulOffset L).toSet) =
      ∑ k : Fin nw, ballFraction ((K.wedges (τ k)).mulOffset L).toSet :=
    (Equiv.sum_comp τ fun j => ballFraction ((K.wedges j).mulOffset L).toSet).symm
  have hdecomp : (L * V1 - VL) / (L - 1) =
      dihedralAlpha +
        (∑ i : Fin c,
          (L * ballFraction (K.caps i).toSet -
            ballFraction ((K.caps i).mulOffset L).toSet) / (L - 1)) +
        (∑ k : Fin nw,
          (L * ballFraction (K.wedges (τ k)).toSet -
            ballFraction ((K.wedges (τ k)).mulOffset L).toSet) / (L - 1)) := by
    dsimp [V1, VL]
    rw [hw_perm1, hw_permL, ← Finset.sum_div, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp [hLm1.ne']; ring
  have hcaps_le :
      (∑ i : Fin c,
        (L * ballFraction (K.caps i).toSet -
          ballFraction ((K.caps i).mulOffset L).toSet) / (L - 1)) ≤
        (c : ℝ) * (1 / 2 : ℝ) := by
    calc (∑ i : Fin c,
          (L * ballFraction (K.caps i).toSet -
            ballFraction ((K.caps i).mulOffset L).toSet) / (L - 1))
        ≤ ∑ _i : Fin c, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ =>
            (K.caps i).twoRadii_capOrEmpty_le_half (K.hcaps i) (K.notMem_origin_caps i) hL
      _ = (c : ℝ) * (1 / 2 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hwedges_le :
      (∑ k : Fin nw,
        (L * ballFraction (K.wedges (τ k)).toSet -
          ballFraction ((K.wedges (τ k)).mulOffset L).toSet) / (L - 1)) ≤
        (nw : ℝ) * dihedralAlpha +
          (L / 2) * (∑ k : Fin nw, secondDerivBound L (K.wedges (τ k)).edgeDist) := by
    calc (∑ k : Fin nw,
          (L * ballFraction (K.wedges (τ k)).toSet -
            ballFraction ((K.wedges (τ k)).mulOffset L).toSet) / (L - 1))
        ≤ ∑ k : Fin nw,
            (dihedralAlpha +
              (L / 2) * secondDerivBound L (K.wedges (τ k)).edgeDist) :=
          Finset.sum_le_sum fun k _ =>
            (K.wedges (τ k)).twoRadii_wedge_le (K.notMem_origin_wedges (τ k)) hL (hLe k)
      _ = (nw : ℝ) * dihedralAlpha +
            (L / 2) * (∑ k : Fin nw, secondDerivBound L (K.wedges (τ k)).edgeDist) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [Finset.sum_const, nsmul_eq_mul]
  calc 1 - (L / (L - 1)) * K.uncoveredFraction
      ≤ (L * V1 - VL) / (L - 1) := hlow
    _ = _ := hdecomp
    _ ≤ dihedralAlpha + (c : ℝ) * (1 / 2 : ℝ) +
          ((nw : ℝ) * dihedralAlpha +
            (L / 2) * (∑ k : Fin nw, secondDerivBound L (K.wedges (τ k)).edgeDist)) := by
        linarith
    _ = ((nw + 1 : ℕ) : ℝ) * dihedralAlpha + (c : ℝ) * (1 / 2 : ℝ) +
          (L / 2) * (∑ k : Fin nw, secondDerivBound L (K.wedges (τ k)).edgeDist) := by
        push_cast; ring

private lemma LocalConfig.fiveRadii_comb_bounds {nw : ℕ} (K : LocalConfig 0 nw)
    (τ : Equiv.Perm (Fin nw))
    (hje : ∀ (k : Fin nw) (j : Fin 5), (K.wedges (τ k)).edgeDist * fiveRadiiNodes j < 1) :
    1 - fiveRadiiPosLoss * K.uncoveredFraction ≤
      ((nw + 1 : ℕ) : ℝ) * dihedralAlpha +
        (∑ k : Fin nw, fiveRadiiMomentError (K.wedges (τ k)).edgeDist) := by
  let V : ℝ → ℝ := fun p =>
    dihedralAlpha +
      (∑ i : Fin 0, ballFraction ((K.caps i).mulOffset p).toSet) +
      (∑ m : Fin nw, ballFraction ((K.wedges m).mulOffset p).toSet)
  have hp_ge1 : ∀ j : Fin 5, 1 ≤ fiveRadiiNodes j := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  have hV_bounds : ∀ j : Fin 5,
      1 - fiveRadiiNodes j ^ 3 * K.uncoveredFraction ≤ V (fiveRadiiNodes j) ∧
        V (fiveRadiiNodes j) ≤ 1 :=
    fun j => K.mulOffset_occupied_bounds (hp_ge1 j)
  have hlow :
      1 - fiveRadiiPosLoss * K.uncoveredFraction ≤
        ∑ j : Fin 5, fiveRadiiWeights j * V (fiveRadiiNodes j) := by
    have b0 := (hV_bounds 0).1
    have b1 := (hV_bounds 1).2
    have b2 := (hV_bounds 2).1
    have b3 := (hV_bounds 3).2
    have b4 := (hV_bounds 4).1
    rw [Fin.sum_univ_five]
    simp only [fiveRadiiWeights, fiveRadiiNodes, fiveRadiiPosLoss] at b0 b1 b2 b3 b4 ⊢
    linarith
  have hV_perm : ∀ p : ℝ,
      V p = dihedralAlpha +
        ∑ k : Fin nw, ballFraction ((K.wedges (τ k)).mulOffset p).toSet := by
    intro p
    dsimp [V]
    have hc0 : (∑ i : Fin 0, ballFraction ((K.caps i).mulOffset p).toSet) = 0 := by simp
    have hw : (∑ m : Fin nw, ballFraction ((K.wedges m).mulOffset p).toSet) =
        ∑ k : Fin nw, ballFraction ((K.wedges (τ k)).mulOffset p).toSet :=
      (Equiv.sum_comp τ fun m => ballFraction ((K.wedges m).mulOffset p).toSet).symm
    rw [hc0, hw]; ring
  have hswap :
      (∑ j : Fin 5, fiveRadiiWeights j * V (fiveRadiiNodes j)) =
        dihedralAlpha +
          ∑ k : Fin nw,
            (∑ j : Fin 5,
              fiveRadiiWeights j *
                ballFraction ((K.wedges (τ k)).mulOffset (fiveRadiiNodes j)).toSet) := by
    simp_rw [hV_perm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      fiveRadiiWeights_moment_0, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hhigh :
      (∑ j : Fin 5, fiveRadiiWeights j * V (fiveRadiiNodes j)) ≤
        ((nw + 1 : ℕ) : ℝ) * dihedralAlpha +
          ∑ k : Fin nw, fiveRadiiMomentError (K.wedges (τ k)).edgeDist := by
    rw [hswap]
    have hsum_w :
        (∑ k : Fin nw,
          (∑ j : Fin 5,
            fiveRadiiWeights j *
              ballFraction ((K.wedges (τ k)).mulOffset (fiveRadiiNodes j)).toSet)) ≤
          ∑ k : Fin nw,
            (dihedralAlpha + fiveRadiiMomentError (K.wedges (τ k)).edgeDist) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have habs := (K.wedges (τ k)).fiveRadii_wedge_abs_le (hje k)
      have hle := (le_abs_self _).trans habs
      linarith
    calc dihedralAlpha + _
        ≤ dihedralAlpha +
            ∑ k : Fin nw,
              (dihedralAlpha + fiveRadiiMomentError (K.wedges (τ k)).edgeDist) := by
          linarith
      _ = ((nw + 1 : ℕ) : ℝ) * dihedralAlpha +
            ∑ k : Fin nw, fiveRadiiMomentError (K.wedges (τ k)).edgeDist := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  exact hlow.trans hhigh

/-! ## Step-by-Step Verification of the Ten Local States `(1, 2)` through `(0, 6)` -/

/-- State 1: `(c, w) = (1, 2)` (`localBoundVal 1 2 = 11 / 2000`). -/
theorem validLocalBound_1_2 : ValidLocalBound 1 2 (localBoundVal 1 2) := by
  intro nw hnw K
  have hnw_eq : nw = 1 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, he0, he_ind⟩ := K.exists_sorted_edgeDist_bounds
  let e : Fin 1 → ℝ := fun k => (K.wedges (τ k)).edgeDist
  have heT : ∀ k : Fin 1,
      min (e k) 1 ^ 3 * localBoundVal (2 - k.val) (k.val + 1) ≤ localBoundVal 1 2 := by
    intro k
    fin_cases k
    exact (he_ind 0 (localBoundVal 2 1) (validLocalBound_any_1 2)).trans hlt.le
  obtain ⟨hLe, hcert⟩ := cert_2_radii_1_2 e he0 heT
  have hcomb := K.twoRadii_comb_bounds τ (L := (6 / 5 : ℝ)) (by norm_num) hLe
  have hstrict :
      1 - ((6 / 5 : ℝ) / ((6 / 5 : ℝ) - 1)) * localBoundVal 1 2 <
        1 - ((6 / 5 : ℝ) / ((6 / 5 : ℝ) - 1)) * K.uncoveredFraction := by
    linarith
  push_cast at hcomb
  dsimp [e] at hcert
  linarith

/-- State 2: `(c, w) = (2, 2)` (`localBoundVal 2 2 = 1 / 1000`). -/
theorem validLocalBound_2_2 : ValidLocalBound 2 2 (localBoundVal 2 2) := by
  intro nw hnw K
  have hnw_eq : nw = 1 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨isCap, d, hcard, hd0, hsurf, hvol, hind⟩ := K.exists_sorted_bodyDist_bounds
  have hdT : ∀ i : Fin 3,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 2 2 := by
    intro i
    obtain ⟨hci, hnwi, hsum⟩ := prefix_cap_wedge_card_bounds (c := 2) (nw := 1) rfl isCap hcard i
    set c_i := (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = true).card
    set nw_i := (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = false).card
    have hv : ValidLocalBound c_i (1 + nw_i) (localBoundVal c_i (1 + nw_i)) := by
      match nw_i with
      | 0 => exact validLocalBound_any_1 c_i
      | 1 =>
          match c_i with
          | 0 => exact validLocalBound_0_2
          | 1 => exact validLocalBound_1_2
          | _ + 2 => omega
      | _ + 2 => omega
    exact (hind i _ hv).trans hlt.le
  rcases cert_surface_2_2 isCap d hcard hd0 hdT with h1 | h2 <;> linarith

/-- State 3: `(c, w) = (0, 3)` (`localBoundVal 0 3 = 7 / 5000`). -/
theorem validLocalBound_0_3 : ValidLocalBound 0 3 (localBoundVal 0 3) := by
  intro nw hnw K
  have hnw_eq : nw = 2 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, he0, he_ind⟩ := K.exists_sorted_edgeDist_bounds
  let e : Fin 2 → ℝ := fun k => (K.wedges (τ k)).edgeDist
  have heT : ∀ k : Fin 2,
      min (e k) 1 ^ 3 * localBoundVal (2 - k.val) (k.val + 1) ≤ localBoundVal 0 3 := by
    intro k
    fin_cases k
    · exact (he_ind 0 (localBoundVal 2 1) (validLocalBound_any_1 2)).trans hlt.le
    · exact (he_ind 1 (localBoundVal 1 2) validLocalBound_1_2).trans hlt.le
  obtain ⟨hLe, hcert⟩ := cert_2_radii_0_3 e he0 heT
  have hcomb := K.twoRadii_comb_bounds τ (L := (26 / 25 : ℝ)) (by norm_num) hLe
  have hstrict :
      1 - ((26 / 25 : ℝ) / ((26 / 25 : ℝ) - 1)) * localBoundVal 0 3 <
        1 - ((26 / 25 : ℝ) / ((26 / 25 : ℝ) - 1)) * K.uncoveredFraction := by
    linarith
  push_cast at hcomb
  dsimp [e] at hcert
  linarith

/-- State 4: `(c, w) = (1, 3)` (`localBoundVal 1 3 = 23 / 5000000`). -/
theorem validLocalBound_1_3 : ValidLocalBound 1 3 (localBoundVal 1 3) := by
  intro nw hnw K
  have hnw_eq : nw = 2 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨isCap, d, hcard, hd0, hsurf, hvol, hind⟩ := K.exists_sorted_bodyDist_bounds
  have hdT : ∀ i : Fin 3,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 1 3 := by
    intro i
    obtain ⟨hci, hnwi, hsum⟩ := prefix_cap_wedge_card_bounds (c := 1) (nw := 2) rfl isCap hcard i
    set c_i := (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = true).card
    set nw_i := (Finset.univ.filter fun j : Fin 3 => j.val < i.val ∧ isCap j = false).card
    have hv : ValidLocalBound c_i (1 + nw_i) (localBoundVal c_i (1 + nw_i)) := by
      match nw_i with
      | 0 => exact validLocalBound_any_1 c_i
      | 1 =>
          match c_i with
          | 0 => exact validLocalBound_0_2
          | 1 => exact validLocalBound_1_2
          | _ + 2 => omega
      | 2 =>
          match c_i with
          | 0 => exact validLocalBound_0_3
          | _ + 1 => omega
      | _ + 3 => omega
    exact (hind i _ hv).trans hlt.le
  rcases cert_surface_1_3 isCap d hcard hd0 hdT with h1 | h2 <;> linarith

/-- State 5: `(c, w) = (0, 4)` (`localBoundVal 0 4 = 9 / 10000000`). -/
theorem validLocalBound_0_4 : ValidLocalBound 0 4 (localBoundVal 0 4) := by
  intro nw hnw K
  have hnw_eq : nw = 3 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, he0, he_ind⟩ := K.exists_sorted_edgeDist_bounds
  let e : Fin 3 → ℝ := fun k => (K.wedges (τ k)).edgeDist
  have heT : ∀ k : Fin 3,
      min (e k) 1 ^ 3 * localBoundVal (3 - k.val) (k.val + 1) ≤ localBoundVal 0 4 := by
    intro k
    fin_cases k
    · exact (he_ind 0 (localBoundVal 3 1) (validLocalBound_any_1 3)).trans hlt.le
    · exact (he_ind 1 (localBoundVal 2 2) validLocalBound_2_2).trans hlt.le
    · exact (he_ind 2 (localBoundVal 1 3) validLocalBound_1_3).trans hlt.le
  obtain ⟨hje, hcert⟩ := cert_5_radii_0_4 e he0 heT
  have hcomb := K.fiveRadii_comb_bounds τ hje
  have hposLoss : 0 < fiveRadiiPosLoss := by unfold fiveRadiiPosLoss; norm_num
  have hstrict :
      1 - fiveRadiiPosLoss * localBoundVal 0 4 <
        1 - fiveRadiiPosLoss * K.uncoveredFraction := by
    nlinarith
  push_cast at hcomb
  dsimp [e] at hcert
  linarith

/-- State 6: `(c, w) = (3, 2)` (`localBoundVal 3 2 = 1 / 1000`). -/
theorem validLocalBound_3_2 : ValidLocalBound 3 2 (localBoundVal 3 2) := by
  intro nw hnw K
  have hnw_eq : nw = 1 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨isCap, d, hcard, hd0, hsurf, hvol, hind⟩ := K.exists_sorted_bodyDist_bounds
  have hdT : ∀ i : Fin 4,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 3 2 := by
    intro i
    obtain ⟨hci, hnwi, hsum⟩ := prefix_cap_wedge_card_bounds (c := 3) (nw := 1) rfl isCap hcard i
    set c_i := (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
    set nw_i := (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card
    have hv : ValidLocalBound c_i (1 + nw_i) (localBoundVal c_i (1 + nw_i)) := by
      match nw_i with
      | 0 => exact validLocalBound_any_1 c_i
      | 1 =>
          match c_i with
          | 0 => exact validLocalBound_0_2
          | 1 => exact validLocalBound_1_2
          | 2 => exact validLocalBound_2_2
          | _ + 3 => omega
      | _ + 2 => omega
    exact (hind i _ hv).trans hlt.le
  rcases cert_surface_3_2 isCap d hcard hd0 hdT with h1 | h2 <;> linarith

/-- State 7: `(c, w) = (2, 3)` (`localBoundVal 2 3 = 23 / 5000000`). -/
theorem validLocalBound_2_3 : ValidLocalBound 2 3 (localBoundVal 2 3) := by
  intro nw hnw K
  have hnw_eq : nw = 2 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨isCap, d, hcard, hd0, hsurf, hvol, hind⟩ := K.exists_sorted_bodyDist_bounds
  have hdT : ∀ i : Fin 4,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 2 3 := by
    intro i
    obtain ⟨hci, hnwi, hsum⟩ := prefix_cap_wedge_card_bounds (c := 2) (nw := 2) rfl isCap hcard i
    set c_i := (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
    set nw_i := (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card
    have hv : ValidLocalBound c_i (1 + nw_i) (localBoundVal c_i (1 + nw_i)) := by
      match nw_i with
      | 0 => exact validLocalBound_any_1 c_i
      | 1 =>
          match c_i with
          | 0 => exact validLocalBound_0_2
          | 1 => exact validLocalBound_1_2
          | 2 => exact validLocalBound_2_2
          | _ + 3 => omega
      | 2 =>
          match c_i with
          | 0 => exact validLocalBound_0_3
          | 1 => exact validLocalBound_1_3
          | _ + 2 => omega
      | _ + 3 => omega
    exact (hind i _ hv).trans hlt.le
  rcases cert_surface_2_3 isCap d hcard hd0 hdT with h1 | h2 <;> linarith

/-- State 8: `(c, w) = (1, 4)` (`localBoundVal 1 4 = 27 / 200000000`). -/
theorem validLocalBound_1_4 : ValidLocalBound 1 4 (localBoundVal 1 4) := by
  intro nw hnw K
  have hnw_eq : nw = 3 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨isCap, d, hcard, hd0, hsurf, hvol, hind⟩ := K.exists_sorted_bodyDist_bounds
  have hdT : ∀ i : Fin 4,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 1 4 := by
    intro i
    obtain ⟨hci, hnwi, hsum⟩ := prefix_cap_wedge_card_bounds (c := 1) (nw := 3) rfl isCap hcard i
    set c_i := (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = true).card
    set nw_i := (Finset.univ.filter fun j : Fin 4 => j.val < i.val ∧ isCap j = false).card
    have hv : ValidLocalBound c_i (1 + nw_i) (localBoundVal c_i (1 + nw_i)) := by
      match nw_i with
      | 0 => exact validLocalBound_any_1 c_i
      | 1 =>
          match c_i with
          | 0 => exact validLocalBound_0_2
          | 1 => exact validLocalBound_1_2
          | _ + 2 => omega
      | 2 =>
          match c_i with
          | 0 => exact validLocalBound_0_3
          | 1 => exact validLocalBound_1_3
          | _ + 2 => omega
      | 3 =>
          match c_i with
          | 0 => exact validLocalBound_0_4
          | _ + 1 => omega
      | _ + 4 => omega
    exact (hind i _ hv).trans hlt.le
  rcases cert_surface_1_4 isCap d hcard hd0 hdT with h1 | h2 <;> linarith

/-- State 9: `(c, w) = (0, 5)` (`localBoundVal 0 5 = 7 / 400000000`). -/
theorem validLocalBound_0_5 : ValidLocalBound 0 5 (localBoundVal 0 5) := by
  intro nw hnw K
  have hnw_eq : nw = 4 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, he0, he_ind⟩ := K.exists_sorted_edgeDist_bounds
  let e : Fin 4 → ℝ := fun k => (K.wedges (τ k)).edgeDist
  have heT : ∀ k : Fin 4,
      min (e k) 1 ^ 3 * localBoundVal (4 - k.val) (k.val + 1) ≤ localBoundVal 0 5 := by
    intro k
    fin_cases k
    · exact (he_ind 0 (localBoundVal 4 1) (validLocalBound_any_1 4)).trans hlt.le
    · exact (he_ind 1 (localBoundVal 3 2) validLocalBound_3_2).trans hlt.le
    · exact (he_ind 2 (localBoundVal 2 3) validLocalBound_2_3).trans hlt.le
    · exact (he_ind 3 (localBoundVal 1 4) validLocalBound_1_4).trans hlt.le
  obtain ⟨hje, hcert⟩ := cert_5_radii_0_5 e he0 heT
  have hcomb := K.fiveRadii_comb_bounds τ hje
  have hposLoss : 0 < fiveRadiiPosLoss := by unfold fiveRadiiPosLoss; norm_num
  have hstrict :
      1 - fiveRadiiPosLoss * localBoundVal 0 5 <
        1 - fiveRadiiPosLoss * K.uncoveredFraction := by
    nlinarith
  push_cast at hcomb
  dsimp [e] at hcert
  linarith

/-- State 10: `(c, w) = (0, 6)` (`localBoundVal 0 6 = localVoidFraction = 51 / 20000000000`). -/
theorem validLocalBound_0_6 : ValidLocalBound 0 6 (localBoundVal 0 6) := by
  intro nw hnw K
  have hnw_eq : nw = 5 := by omega
  subst hnw_eq
  by_contra hlt
  push Not at hlt
  obtain ⟨isCap, d, hcard, hd0, hsurf, hvol, hind⟩ := K.exists_sorted_bodyDist_bounds
  have hdT : ∀ i : Fin 5,
      min (d i) 1 ^ 3 *
        localBoundVal (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = true).card
          (1 + (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = false).card) ≤
        localBoundVal 0 6 := by
    intro i
    obtain ⟨hci, hnwi, hsum⟩ := prefix_cap_wedge_card_bounds (c := 0) (nw := 5) rfl isCap hcard i
    set c_i := (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = true).card
    set nw_i := (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = false).card
    have hc0 : c_i = 0 := by omega
    have hv : ValidLocalBound c_i (1 + nw_i) (localBoundVal c_i (1 + nw_i)) := by
      rw [hc0]
      match nw_i with
      | 0 => exact validLocalBound_0_1
      | 1 => exact validLocalBound_0_2
      | 2 => exact validLocalBound_0_3
      | 3 => exact validLocalBound_0_4
      | 4 => exact validLocalBound_0_5
      | _ + 5 => omega
    exact (hind i _ hv).trans hlt.le
  rcases cert_surface_0_6 isCap d hcard hd0 hdT with h1 | h2 <;> linarith

/-! ## Universal Local Void Lower Bound for Arbitrary Wedge Multiplicities `M : ℕ` -/

/-- **Main Local Void Theorem**: Any local configuration `K : LocalConfig 0 M` consisting of a
central tetrahedral wedge containing the origin together with an arbitrary finite number `M : ℕ`
of pairwise-disjoint neighbor wedges leaves at least
`localVoidFraction = 51 / 20_000_000_000` of the unit ball uncovered. -/
theorem LocalConfig.localVoidFraction_le_uncoveredFraction {M : ℕ} (K : LocalConfig 0 M) :
    localVoidFraction ≤ K.uncoveredFraction := by
  by_cases hM : 5 ≤ M
  · by_contra hlt
    push Not at hlt
    obtain ⟨d, hd0, hsurf, hind⟩ := K.exists_first_five_wedges_bounds hM
    let isCap : Fin 5 → Bool := fun _ => false
    have hcard : (Finset.univ.filter fun i : Fin 5 => isCap i = true).card = 0 := by
      simp [isCap]
    have hdT : ∀ i : Fin 5,
        min (d i) 1 ^ 3 *
          localBoundVal (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = true).card
            (1 + (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = false).card) ≤
          localBoundVal 0 6 := by
      intro i
      have hc0 :
          (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = true).card = 0 := by
        simp [isCap]
      have hnw_eq :
          (Finset.univ.filter fun j : Fin 5 => j.val < i.val ∧ isCap j = false).card = i.val := by
        fin_cases i <;> decide
      rw [hc0, hnw_eq]
      have hv : ValidLocalBound 0 (1 + i.val) (localBoundVal 0 (1 + i.val)) := by
        fin_cases i
        · exact validLocalBound_0_1
        · exact validLocalBound_0_2
        · exact validLocalBound_0_3
        · exact validLocalBound_0_4
        · exact validLocalBound_0_5
      exact (hind i _ hv).trans (by simpa [localBoundVal] using hlt.le)
    rcases cert_surface_0_6 isCap d hcard hd0 hdT with h1 | h2
    · have hsurf' :
          (∑ i : Fin 5, if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) =
            ∑ i : Fin 5, wedgeSurfaceLower (d i) := by
        simp [isCap]
      linarith
    · have hvol' : (∑ i : Fin 5, if isCap i then capVolumeLower (d i) else 0) = 0 := by
        simp [isCap]
      linarith [capVolumeLimit_nonneg]
  · push Not at hM
    match M with
    | 0 =>
        have h := validLocalBound_0_1 0 rfl K
        have hlo := localBoundVal_0_1_ge
        unfold localVoidFraction; linarith
    | 1 =>
        have h := validLocalBound_0_2 1 rfl K
        have hlo := localBoundVal_0_2_ge
        unfold localVoidFraction; linarith
    | 2 =>
        have h := validLocalBound_0_3 2 rfl K
        simp only [localBoundVal] at h; unfold localVoidFraction; linarith
    | 3 =>
        have h := validLocalBound_0_4 3 rfl K
        simp only [localBoundVal] at h; unfold localVoidFraction; linarith
    | 4 =>
        have h := validLocalBound_0_5 4 rfl K
        simp only [localBoundVal] at h; unfold localVoidFraction; linarith
    | _ + 5 => omega

end TruthMines.Results.TetrahedronPackingDensity
