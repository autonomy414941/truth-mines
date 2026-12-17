import TruthMines.UnconditionalPrimeGaps.Witness49BgCore
import TruthMines.UnconditionalPrimeGaps.BitClenshaw

/-!
# Certified Global 1D Chebyshev Tubes & `$L^1$` Bounds for `probeH49` and `probeL49`

Establishes exact local `S = 88` degree-`16` Chebyshev representations of `probeH49.band`,
`probeH49.bandDeriv`, `probeL49.band`, and `probeL49.bandDeriv` on `[0, cutoff]`, and certifies
uniform global `S = 88` Chebyshev tubes plus global `sup` and `$L^1$` upper bounds on
`[0, L_HH]` (`L_HH = 312 / 125 = 26 * (12 / 125)`) and `[0, L_LL]` (`L_LL = 360 / 125 = 30 * (12 / 125)`)
via `26`- and `30`-panel `bitAffineTubeChecked` checks with zero derivative approximations.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Continuity and Exact Local `S = 88` Chebyshev Tubes on `[0, cutoff]` -/

noncomputable def hPan49 : ℝ := 12 / 125
noncomputable def LHH49 : ℝ := 312 / 125
noncomputable def LLL49 : ℝ := 360 / 125

lemma hPan49_pos : 0 < hPan49 := by unfold hPan49; norm_num
lemma cH49_pos : 0 < cH49 := by unfold cH49; norm_num
lemma cL49_pos : 0 < cL49 := by unfold cL49; norm_num
lemma LHH49_pos : 0 < LHH49 := by unfold LHH49; norm_num
lemma LLL49_pos : 0 < LLL49 := by unfold LLL49; norm_num

lemma continuous_probe_band (P : SmoothTruncProbe) : Continuous P.band := by
  unfold SmoothTruncProbe.band
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul
    (((continuous_const.max (continuous_const.sub continuous_id)).pow _).div_const _)

lemma continuous_probe_bandDeriv (P : SmoothTruncProbe) : Continuous P.bandDeriv := by
  unfold SmoothTruncProbe.bandDeriv
  refine Continuous.neg (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul
    (((continuous_const.max (continuous_const.sub continuous_id)).pow _).div_const _)

private lemma evalCheb17_expand (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 : ℤ)
    (z : ℝ) :
    evalChebZ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16] z =
      let t2 := 2 * z * z - 1
      let t3 := 2 * z * t2 - z
      let t4 := 2 * z * t3 - t2
      let t5 := 2 * z * t4 - t3
      let t6 := 2 * z * t5 - t4
      let t7 := 2 * z * t6 - t5
      let t8 := 2 * z * t7 - t6
      let t9 := 2 * z * t8 - t7
      let t10 := 2 * z * t9 - t8
      let t11 := 2 * z * t10 - t9
      let t12 := 2 * z * t11 - t10
      let t13 := 2 * z * t12 - t11
      let t14 := 2 * z * t13 - t12
      let t15 := 2 * z * t14 - t13
      let t16 := 2 * z * t15 - t14
      (c0 : ℝ) + (c1 : ℝ) * z + (c2 : ℝ) * t2 + (c3 : ℝ) * t3 + (c4 : ℝ) * t4 +
        (c5 : ℝ) * t5 + (c6 : ℝ) * t6 + (c7 : ℝ) * t7 + (c8 : ℝ) * t8 +
        (c9 : ℝ) * t9 + (c10 : ℝ) * t10 + (c11 : ℝ) * t11 + (c12 : ℝ) * t12 +
        (c13 : ℝ) * t13 + (c14 : ℝ) * t14 + (c15 : ℝ) * t15 + (c16 : ℝ) * t16 := by
  have h0 : chebT 0 z = 1 := rfl
  have h1 : chebT 1 z = z := rfl
  have h2 : chebT 2 z = 2 * z * z - 1 := by rw [chebT_add_two 0 z, h1, h0]
  have h3 : chebT 3 z = 2 * z * chebT 2 z - z := by rw [chebT_add_two 1 z, h1]
  have h4 := chebT_add_two 2 z
  have h5 := chebT_add_two 3 z
  have h6 := chebT_add_two 4 z
  have h7 := chebT_add_two 5 z
  have h8 := chebT_add_two 6 z
  have h9 := chebT_add_two 7 z
  have h10 := chebT_add_two 8 z
  have h11 := chebT_add_two 9 z
  have h12 := chebT_add_two 10 z
  have h13 := chebT_add_two 11 z
  have h14 := chebT_add_two 12 z
  have h15 := chebT_add_two 13 z
  have h16 := chebT_add_two 14 z
  dsimp only [evalChebZ, evalChebAux]
  rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  ring

private lemma sum_Icc_9_17 (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 9 17, f j =
      f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  have h : Finset.Icc 9 17 = ({9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) := by decide
  rw [h]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

def bandH49_loc_c : List ℤ := [
  -56489292190242377309473792, 71953126115384579855017984, 2060477340762179268587520, -32131012058092486748030976, 11181529340096354919530496, 13207261323760850724407296,
  -13762465372734142860423168, 2112743560110101392234496, 4798040868510285252251648, -4592914506796004772608000, 2238901670123365948010496, -712250776902569975113728,
  158259985108677302730752, -24923414281931053373440, 2693414849570955890688, -181048390182765824000, 5748733729866185728 ]

def bandDerivH49_mul3_loc_c : List ℤ := [
  107623316594873829963520000, 905704470742458169533952000, -2033288557916020460542272000, 776924636944821965247232000, 978993822530150172085632000, -620766530567222399694080000,
  -1084640759307482753603008000, 1959695726820429386635264000, -1546803413081567433154304000, 760185509692858073572352000, -255046208045191090858304000, 60528737779306214819072000,
  -10210003484932661912960000, 1181243363552226295040000, -84866432898171480000000, 2874366864933092864000, 0 ]

def bandL49_loc_c : List ℤ := [
  -25307217889729137779905536, 48049469628469668811214848, -34074710889410631574970368, 6456330654457762257481728, 17532240901290999051837440, -20513364228099447531548672,
  7111891285265627558240256, 5539833774404040657432576, -8827950952460667514884096, 6008779178825516408426496, -2630560615145205076418560, 809221185078541229191168,
  -179678236872633993060352, 28659079006213276864512, -3151672113470625030144, 215769367681920544768, -6972334857075416064 ]

def bandDerivL49_mul3_loc_c : List ℤ := [
  523333805352059415096064000, -851229656915918786722048000, 295894647759280255016896000, 213605058378163449995776000, -6745851668427350802560000, -882159997952523990744064000,
  1595860728651841987599680000, -1548899805946176574329088000, 989941409576400040692992000, -445405936888593134968576000, 144956837554061795758016000, -34380840772154841778176000,
  5871946368687521990784000, -691171358535968079360000, 50570945550450127680000, -1743083714268854016000, 0 ]

lemma inChebTube_bandH49_loc :
    InChebTube 88 cH49 bandH49_loc_c 0 probeH49.band := by
  refine ⟨continuous_probe_band probeH49, fun l hl => ?_⟩
  have heq : probeH49.band l = evalChebScaled 88 cH49 bandH49_loc_c l := by
    unfold SmoothTruncProbe.band probeH49 evalChebScaled bandH49_loc_c
    dsimp only
    rw [sum_Icc_9_17, max_eq_right (sub_nonneg.mpr hl.2), evalCheb17_expand]
    unfold cnHZ49 cH49
    dsimp [List.getD, Nat.factorial]
    norm_num
    ring
  rw [heq]; simp

lemma inChebTube_bandDerivH49_mul3_loc :
    InChebTube 88 cH49 bandDerivH49_mul3_loc_c 0 (fun l => (3 : ℝ) * probeH49.bandDeriv l) := by
  refine ⟨continuous_const.mul (continuous_probe_bandDeriv probeH49), fun l hl => ?_⟩
  have heq : (3 : ℝ) * probeH49.bandDeriv l =
      evalChebScaled 88 cH49 bandDerivH49_mul3_loc_c l := by
    unfold SmoothTruncProbe.bandDeriv probeH49 evalChebScaled bandDerivH49_mul3_loc_c
    dsimp only
    rw [sum_Icc_9_17, max_eq_right (sub_nonneg.mpr hl.2), evalCheb17_expand]
    unfold cnHZ49 cH49
    dsimp [List.getD, Nat.factorial]
    norm_num
    ring
  dsimp only; rw [heq]; simp

def bandDerivH49_loc_tube : List ℤ × ℕ :=
  fastTubeDivNat 3 (bandDerivH49_mul3_loc_c, 0)

lemma inChebTube_bandDerivH49_loc :
    InChebTube 88 cH49 bandDerivH49_loc_tube.1 bandDerivH49_loc_tube.2 probeH49.bandDeriv := by
  have h := inChebTube_fastTubeDivNat cH49_pos (by norm_num : 0 < 3)
    (t := (bandDerivH49_mul3_loc_c, 0)) inChebTube_bandDerivH49_mul3_loc
  refine ⟨continuous_probe_bandDeriv probeH49, fun l hl => ?_⟩
  have hpt := h.2 l hl
  dsimp only at hpt; push_cast at hpt
  have hfn : ((3 : ℝ)⁻¹) * ((3 : ℝ) * probeH49.bandDeriv l) = probeH49.bandDeriv l := by ring
  rwa [hfn] at hpt

lemma inChebTube_bandL49_loc :
    InChebTube 88 cL49 bandL49_loc_c 0 probeL49.band := by
  refine ⟨continuous_probe_band probeL49, fun l hl => ?_⟩
  have heq : probeL49.band l = evalChebScaled 88 cL49 bandL49_loc_c l := by
    unfold SmoothTruncProbe.band probeL49 evalChebScaled bandL49_loc_c
    dsimp only
    rw [sum_Icc_9_17, max_eq_right (sub_nonneg.mpr hl.2), evalCheb17_expand]
    unfold cnLZ49 cL49
    dsimp [List.getD, Nat.factorial]
    norm_num
    ring
  rw [heq]; simp

lemma inChebTube_bandDerivL49_mul3_loc :
    InChebTube 88 cL49 bandDerivL49_mul3_loc_c 0 (fun l => (3 : ℝ) * probeL49.bandDeriv l) := by
  refine ⟨continuous_const.mul (continuous_probe_bandDeriv probeL49), fun l hl => ?_⟩
  have heq : (3 : ℝ) * probeL49.bandDeriv l =
      evalChebScaled 88 cL49 bandDerivL49_mul3_loc_c l := by
    unfold SmoothTruncProbe.bandDeriv probeL49 evalChebScaled bandDerivL49_mul3_loc_c
    dsimp only
    rw [sum_Icc_9_17, max_eq_right (sub_nonneg.mpr hl.2), evalCheb17_expand]
    unfold cnLZ49 cL49
    dsimp [List.getD, Nat.factorial]
    norm_num
    ring
  dsimp only; rw [heq]; simp

def bandDerivL49_loc_tube : List ℤ × ℕ :=
  fastTubeDivNat 3 (bandDerivL49_mul3_loc_c, 0)

lemma inChebTube_bandDerivL49_loc :
    InChebTube 88 cL49 bandDerivL49_loc_tube.1 bandDerivL49_loc_tube.2 probeL49.bandDeriv := by
  have h := inChebTube_fastTubeDivNat cL49_pos (by norm_num : 0 < 3)
    (t := (bandDerivL49_mul3_loc_c, 0)) inChebTube_bandDerivL49_mul3_loc
  refine ⟨continuous_probe_bandDeriv probeL49, fun l hl => ?_⟩
  have hpt := h.2 l hl
  dsimp only at hpt; push_cast at hpt
  have hfn : ((3 : ℝ)⁻¹) * ((3 : ℝ) * probeL49.bandDeriv l) = probeL49.bandDeriv l := by ring
  rwa [hfn] at hpt

/-! ## Section 2: Zero-Calculus Uniform-Panel Global `InChebTube`, `sup`, and `$L^1$` Verifier -/

def checkPanelLoop (M N : ℕ) (csLoc : List ℤ) (epsLoc : ℕ) (csGlob : List ℤ)
    (epsTarget supTarget : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, l1Acc =>
      let m := N - (rem + 1)
      let pBg : ℤ := (2 * (m : ℤ) + 1) - (N : ℤ)
      let gRes := bitAffineTubeChecked 800 pBg N csGlob 0
      if m < M then
        let pBl : ℤ := (2 * (m : ℤ) + 1) - (M : ℤ)
        let lRes := bitAffineTubeChecked 200 pBl M csLoc epsLoc
        let panSup := chebL1Nat lRes.2.1 + lRes.2.2
        let diff := fastTubeAddZ lRes.2 (fastTubeScaleZ (-1) gRes.2)
        let panErr := chebL1Nat diff.1 + diff.2
        if gRes.1 && lRes.1 && Nat.ble panErr epsTarget && Nat.ble panSup supTarget then
          checkPanelLoop M N csLoc epsLoc csGlob epsTarget supTarget rem (l1Acc + panSup)
        else
          false
      else
        let panErr := chebL1Nat gRes.2.1 + gRes.2.2
        if gRes.1 && Nat.ble panErr epsTarget then
          checkPanelLoop M N csLoc epsLoc csGlob epsTarget supTarget rem l1Acc
        else
          false

def sumActivePanels (M : ℕ) (csLoc : List ℤ) (epsLoc : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | rem + 1, acc =>
      let m := M - (rem + 1)
      let pBl : ℤ := (2 * (m : ℤ) + 1) - (M : ℤ)
      let lRes := bitAffineTubeChecked 200 pBl M csLoc epsLoc
      sumActivePanels M csLoc epsLoc rem (acc + (chebL1Nat lRes.2.1 + lRes.2.2))

def checkUniformBandPanels (M N : ℕ) (csLoc : List ℤ) (epsLoc : ℕ) (csGlob : List ℤ)
    (epsTarget supTarget l1Target : ℕ) : Bool :=
  checkPanelLoop M N csLoc epsLoc csGlob epsTarget supTarget N 0 &&
    Nat.ble (sumActivePanels M csLoc epsLoc M 0) l1Target

private lemma checkPanelLoop_true_at (M N : ℕ) (csLoc : List ℤ) (epsLoc : ℕ) (csGlob : List ℤ)
    (epsTarget supTarget : ℕ) :
    ∀ (rem l1Acc : ℕ), rem ≤ N →
      checkPanelLoop M N csLoc epsLoc csGlob epsTarget supTarget rem l1Acc = true →
      ∀ m : ℕ, N - rem ≤ m → m < N →
        let pBg : ℤ := (2 * (m : ℤ) + 1) - (N : ℤ)
        let gRes := bitAffineTubeChecked 800 pBg N csGlob 0
        if m < M then
          let pBl : ℤ := (2 * (m : ℤ) + 1) - (M : ℤ)
          let lRes := bitAffineTubeChecked 200 pBl M csLoc epsLoc
          let diff := fastTubeAddZ lRes.2 (fastTubeScaleZ (-1) gRes.2)
          gRes.1 = true ∧ lRes.1 = true ∧
            chebL1Nat diff.1 + diff.2 ≤ epsTarget ∧ chebL1Nat lRes.2.1 + lRes.2.2 ≤ supTarget
        else
          gRes.1 = true ∧ chebL1Nat gRes.2.1 + gRes.2.2 ≤ epsTarget
  | 0, _, _, _, m, hm1, hm2 => by omega
  | rem + 1, l1Acc, hrem, hok, m, hm1, hm2 => by
      unfold checkPanelLoop at hok
      set m0 := N - (rem + 1)
      by_cases hm0_lt : m0 < M
      · simp only [hm0_lt, ↓reduceIte] at hok
        by_cases hc : ((bitAffineTubeChecked 800 (2 * ↑m0 + 1 - ↑N) N csGlob 0).1 &&
            (bitAffineTubeChecked 200 (2 * ↑m0 + 1 - ↑M) M csLoc epsLoc).1 &&
            Nat.ble (chebL1Nat (fastTubeAddZ (bitAffineTubeChecked 200 (2 * ↑m0 + 1 - ↑M) M csLoc epsLoc).2
              (fastTubeScaleZ (-1) (bitAffineTubeChecked 800 (2 * ↑m0 + 1 - ↑N) N csGlob 0).2)).1 +
              (fastTubeAddZ (bitAffineTubeChecked 200 (2 * ↑m0 + 1 - ↑M) M csLoc epsLoc).2
              (fastTubeScaleZ (-1) (bitAffineTubeChecked 800 (2 * ↑m0 + 1 - ↑N) N csGlob 0).2)).2) epsTarget &&
            Nat.ble (chebL1Nat (bitAffineTubeChecked 200 (2 * ↑m0 + 1 - ↑M) M csLoc epsLoc).2.1 +
              (bitAffineTubeChecked 200 (2 * ↑m0 + 1 - ↑M) M csLoc epsLoc).2.2) supTarget) = true
        · simp only [hc, ↓reduceIte] at hok
          by_cases hmeq : m = m0
          · subst hmeq
            simp only [hm0_lt, ↓reduceIte]
            simp only [Bool.and_eq_true, Nat.ble_eq] at hc
            exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
          · exact checkPanelLoop_true_at M N csLoc epsLoc csGlob epsTarget supTarget
              rem _ (by omega) hok m (by omega) hm2
        · simp [hc] at hok
      · simp only [hm0_lt, ↓reduceIte] at hok
        by_cases hc : ((bitAffineTubeChecked 800 (2 * ↑m0 + 1 - ↑N) N csGlob 0).1 &&
            Nat.ble (chebL1Nat (bitAffineTubeChecked 800 (2 * ↑m0 + 1 - ↑N) N csGlob 0).2.1 +
              (bitAffineTubeChecked 800 (2 * ↑m0 + 1 - ↑N) N csGlob 0).2.2) epsTarget) = true
        · simp only [hc, ↓reduceIte] at hok
          by_cases hmeq : m = m0
          · subst hmeq
            simp only [hm0_lt, ↓reduceIte]
            simp only [Bool.and_eq_true, Nat.ble_eq] at hc
            exact hc
          · exact checkPanelLoop_true_at M N csLoc epsLoc csGlob epsTarget supTarget
              rem _ (by omega) hok m (by omega) hm2
        · simp [hc] at hok

private lemma sumActivePanels_eq (M : ℕ) (csLoc : List ℤ) (epsLoc : ℕ) :
    ∀ (rem acc : ℕ), rem ≤ M →
      sumActivePanels M csLoc epsLoc rem acc =
        acc + ∑ m ∈ Finset.Ico (M - rem) M,
          (chebL1Nat (bitAffineTubeChecked 200 ((2 * (m : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.1 +
            (bitAffineTubeChecked 200 ((2 * (m : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.2)
  | 0, acc, _ => by simp [sumActivePanels]
  | rem + 1, acc, hrem => by
      unfold sumActivePanels
      rw [sumActivePanels_eq M csLoc epsLoc rem _ (by omega)]
      have hsplit : Finset.Ico (M - (rem + 1)) M =
          insert (M - (rem + 1)) (Finset.Ico (M - rem) M) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : (M - (rem + 1)) ∉ Finset.Ico (M - rem) M := by
        simp only [Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert hnot]
      omega

private lemma panel_affine_z {K : ℕ} (hK : 0 < K) (m : ℕ) (x : ℝ) :
    2 * (((m : ℝ) * hPan49 + x) / ((K : ℝ) * hPan49)) - 1 =
      ((((2 * (m : ℤ) + 1) - (K : ℤ) : ℤ) : ℝ) + (2 * (x / hPan49) - 1)) /
        (K : ℝ) := by
  have hh : hPan49 ≠ 0 := hPan49_pos.ne'
  have hKR : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  push_cast
  field_simp [hh, hKR]
  ring

theorem inChebTube_and_l1_of_uniformPanels
    {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    {csLoc : List ℤ} {epsLoc : ℕ} {csGlob : List ℤ}
    {epsTarget supTarget l1Target : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_loc : InChebTube 88 ((M : ℝ) * hPan49) csLoc epsLoc f)
    (hf_zero : ∀ l : ℝ, (M : ℝ) * hPan49 ≤ l → f l = 0)
    (hok : checkUniformBandPanels M N csLoc epsLoc csGlob epsTarget supTarget l1Target = true) :
    InChebTube 88 ((N : ℝ) * hPan49) csGlob epsTarget f ∧
    (∀ l : ℝ, 0 ≤ l → |f l| ≤ (supTarget : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ∧
    (∫ l in (0 : ℝ)..((N : ℝ) * hPan49), |f l|) ≤
      hPan49 * (l1Target : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  unfold checkUniformBandPanels at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨hloop, hl1_le⟩
  have hpan := checkPanelLoop_true_at M N csLoc epsLoc csGlob epsTarget supTarget N 0 le_rfl hloop
  -- Helper on panel m for x in [0, hPan49]:
  have hpan_active : ∀ m < M, ∀ x ∈ Icc 0 hPan49,
      |f ((m : ℝ) * hPan49 + x) - evalChebScaled 88 ((N : ℝ) * hPan49) csGlob ((m : ℝ) * hPan49 + x)| ≤
        (epsTarget : ℝ) * ((2 : ℝ)⁻¹ ^ 88) ∧
      |f ((m : ℝ) * hPan49 + x)| ≤
        ((chebL1Nat (bitAffineTubeChecked 200 ((2 * (m : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.1 +
          (bitAffineTubeChecked 200 ((2 * (m : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) ∧
      |f ((m : ℝ) * hPan49 + x)| ≤ (supTarget : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    intro m hmM x hx
    have hmN : m < N := lt_of_lt_of_le hmM hMN
    have hpm := hpan m (by omega) hmN
    simp only [hmM, ↓reduceIte] at hpm
    rcases hpm with ⟨hg_ok, hl_ok, herr_le, hsup_le⟩
    let L : ℝ → ℝ := fun t => (m : ℝ) * hPan49 + t
    have hL_cont : Continuous L := continuous_const.add continuous_id
    have hL_mem : ∀ t ∈ Icc 0 hPan49, L t ∈ Icc 0 ((M : ℝ) * hPan49) := by
      intro t ht
      have hm1 : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hmM)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact ⟨by nlinarith [ht.1, hPan49_pos], by nlinarith [ht.2, hm1, hPan49_pos]⟩
    have hlTube := inChebTube_bitAffineTube 88 200 hPan49_pos ((2 * (m : ℤ) + 1) - (M : ℤ)) hM
      hf_loc hL_cont hL_mem (panel_affine_z hM m) hl_ok
    have hgTube := inChebTube_bitAffineTube_poly 88 800 ((N : ℝ) * hPan49) hPan49_pos
      ((2 * (m : ℤ) + 1) - (N : ℤ)) hN csGlob hL_cont (panel_affine_z hN m) hg_ok
    have hdiffTube := inChebTube_fastTubeAddZ hlTube (inChebTube_fastTubeScaleZ (-1) hgTube)
    have hdiff_sup := hdiffTube.sup_le hPan49_pos hx
    have hl_sup := hlTube.sup_le hPan49_pos hx
    have hfn_eq : f (L x) + ((-1 : ℤ) : ℝ) * evalChebScaled 88 ((N : ℝ) * hPan49) csGlob (L x) =
        f ((m : ℝ) * hPan49 + x) - evalChebScaled 88 ((N : ℝ) * hPan49) csGlob ((m : ℝ) * hPan49 + x) := by
      dsimp [L]; push_cast; ring
    rw [hfn_eq] at hdiff_sup
    refine ⟨hdiff_sup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr herr_le) (by positivity)),
      hl_sup, hl_sup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsup_le) (by positivity))⟩
  have hpan_tail : ∀ m, M ≤ m → m < N → ∀ x ∈ Icc 0 hPan49,
      |f ((m : ℝ) * hPan49 + x) - evalChebScaled 88 ((N : ℝ) * hPan49) csGlob ((m : ℝ) * hPan49 + x)| ≤
        (epsTarget : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    intro m hmM hmN x hx
    have hpm := hpan m (by omega) hmN
    have hnot : ¬ (m < M) := not_lt.mpr hmM
    simp only [hnot, ↓reduceIte] at hpm
    rcases hpm with ⟨hg_ok, herr_le⟩
    let L : ℝ → ℝ := fun t => (m : ℝ) * hPan49 + t
    have hL_cont : Continuous L := continuous_const.add continuous_id
    have hgTube := inChebTube_bitAffineTube_poly 88 800 ((N : ℝ) * hPan49) hPan49_pos
      ((2 * (m : ℤ) + 1) - (N : ℤ)) hN csGlob hL_cont (panel_affine_z hN m) hg_ok
    have hg_sup := hgTube.sup_le hPan49_pos hx
    have hmR : (M : ℝ) * hPan49 ≤ (m : ℝ) * hPan49 + x := by
      have : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmM
      nlinarith [hx.1, hPan49_pos]
    rw [hf_zero _ hmR, zero_sub, abs_neg]
    exact hg_sup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr herr_le) (by positivity))
  -- Helper locating any l in [0, K * hPan49] inside a panel m < K:
  have hlocate : ∀ (K : ℕ), 0 < K → ∀ l ∈ Icc (0 : ℝ) ((K : ℝ) * hPan49),
      ∃ m < K, l - (m : ℝ) * hPan49 ∈ Icc 0 hPan49 := by
    intro K hK l hl
    by_cases htop : l = (K : ℝ) * hPan49
    · refine ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one, ?_⟩
      rw [htop]
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hK), Nat.cast_one]
      rw [hK1]
      exact ⟨by nlinarith [hPan49_pos], by nlinarith [hPan49_pos]⟩
    · have hlt : l < (K : ℝ) * hPan49 := lt_of_le_of_ne hl.2 htop
      let m : ℕ := ⌊l / hPan49⌋₊
      have hdiv_nn : 0 ≤ l / hPan49 := div_nonneg hl.1 hPan49_pos.le
      have hdiv_lt : l / hPan49 < (K : ℝ) := (div_lt_iff₀ hPan49_pos).mpr hlt
      have hm_lt : m < K := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
      have hle1 : (m : ℝ) ≤ l / hPan49 := Nat.floor_le hdiv_nn
      have hlt2 : l / hPan49 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨m, hm_lt, ?_, ?_⟩
      · have := (le_div_iff₀ hPan49_pos).mp hle1; linarith
      · have := (div_lt_iff₀ hPan49_pos).mp hlt2; linarith
  refine ⟨⟨hf_cont, ?_⟩, ?_, ?_⟩
  · intro l hl
    rcases hlocate N hN l hl with ⟨m, hmN, hx⟩
    have hl_eq : l = (m : ℝ) * hPan49 + (l - (m : ℝ) * hPan49) := by ring
    conv_lhs => rw [hl_eq]
    by_cases hmM : m < M
    · exact (hpan_active m hmM _ hx).1
    · exact hpan_tail m (Nat.le_of_not_lt hmM) hmN _ hx
  · intro l hl0
    by_cases hleM : l ≤ (M : ℝ) * hPan49
    · rcases hlocate M hM l ⟨hl0, hleM⟩ with ⟨m, hmM, hx⟩
      have hl_eq : l = (m : ℝ) * hPan49 + (l - (m : ℝ) * hPan49) := by ring
      rw [hl_eq]
      exact (hpan_active m hmM _ hx).2.2
    · rw [hf_zero l (le_of_not_ge hleM), abs_zero]
      positivity
  · -- L1 integral bound: split [0, N*hPan49] into [0, M*hPan49] + [M*hPan49, N*hPan49] (where f = 0),
    -- and split [0, M*hPan49] into M panels [m*hPan49, (m+1)*hPan49]!
    have hsplit_MN :
        (∫ l in (0 : ℝ)..((N : ℝ) * hPan49), |f l|) =
          (∫ l in (0 : ℝ)..((M : ℝ) * hPan49), |f l|) +
            (∫ l in ((M : ℝ) * hPan49)..((N : ℝ) * hPan49), |f l|) := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.abs.intervalIntegrable _ _) (hf_cont.abs.intervalIntegrable _ _)
    have htail_zero : (∫ l in ((M : ℝ) * hPan49)..((N : ℝ) * hPan49), |f l|) = 0 := by
      have hMN_R : (M : ℝ) * hPan49 ≤ (N : ℝ) * hPan49 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMN) hPan49_pos.le
      rw [intervalIntegral.integral_of_le hMN_R]
      refine setIntegral_eq_zero_of_forall_eq_zero fun l hl => ?_
      rw [hf_zero l (mem_Ioc.mp hl).1.le, abs_zero]
    rw [hsplit_MN, htail_zero, add_zero]
    have hpanel_sum : ∀ k ≤ M,
        (∫ l in (0 : ℝ)..((k : ℝ) * hPan49), |f l|) ≤
          hPan49 * ((∑ m ∈ Finset.range k,
            (chebL1Nat (bitAffineTubeChecked 200 ((2 * (m : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.1 +
              (bitAffineTubeChecked 200 ((2 * (m : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.2) : ℕ) : ℝ) *
            ((2 : ℝ)⁻¹ ^ 88) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          intro hkM
          have hadj :
              (∫ l in (0 : ℝ)..(((k + 1 : ℕ) : ℝ) * hPan49), |f l|) =
                (∫ l in (0 : ℝ)..((k : ℝ) * hPan49), |f l|) +
                  (∫ l in ((k : ℝ) * hPan49)..(((k + 1 : ℕ) : ℝ) * hPan49), |f l|) := by
            symm
            exact intervalIntegral.integral_add_adjacent_intervals
              (hf_cont.abs.intervalIntegrable _ _) (hf_cont.abs.intervalIntegrable _ _)
          rw [hadj, Finset.sum_range_succ]
          have hstep :
              (∫ l in ((k : ℝ) * hPan49)..(((k + 1 : ℕ) : ℝ) * hPan49), |f l|) ≤
                hPan49 * (((chebL1Nat (bitAffineTubeChecked 200 ((2 * (k : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.1 +
                  (bitAffineTubeChecked 200 ((2 * (k : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.2 : ℕ) : ℝ) *
                  ((2 : ℝ)⁻¹ ^ 88)) := by
            set Ck : ℝ := ((chebL1Nat (bitAffineTubeChecked 200 ((2 * (k : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.1 +
              (bitAffineTubeChecked 200 ((2 * (k : ℤ) + 1) - (M : ℤ)) M csLoc epsLoc).2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)
            have hle_ab : (k : ℝ) * hPan49 ≤ ((k + 1 : ℕ) : ℝ) * hPan49 := by
              push_cast; linarith [hPan49_pos]
            have hbound : ∀ l ∈ Icc ((k : ℝ) * hPan49) (((k + 1 : ℕ) : ℝ) * hPan49), |f l| ≤ Ck := by
              intro l hl
              have hx : l - (k : ℝ) * hPan49 ∈ Icc 0 hPan49 := by
                push_cast at hl
                exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
              have hl_eq : l = (k : ℝ) * hPan49 + (l - (k : ℝ) * hPan49) := by ring
              rw [hl_eq]
              exact (hpan_active k (Nat.lt_of_succ_le hkM) _ hx).2.1
            calc (∫ l in ((k : ℝ) * hPan49)..(((k + 1 : ℕ) : ℝ) * hPan49), |f l|)
                ≤ ∫ _ in ((k : ℝ) * hPan49)..(((k + 1 : ℕ) : ℝ) * hPan49), Ck :=
                  intervalIntegral.integral_mono_on hle_ab
                    (hf_cont.abs.intervalIntegrable _ _) intervalIntegrable_const hbound
              _ = (((k + 1 : ℕ) : ℝ) * hPan49 - (k : ℝ) * hPan49) * Ck := by
                  simp [intervalIntegral.integral_const, smul_eq_mul]
              _ = hPan49 * Ck := by push_cast; ring
          have hih := ih (Nat.le_of_succ_le hkM)
          push_cast at hih hstep hadj ⊢
          linarith
    have htot := hpanel_sum M le_rfl
    have hsum_eq := sumActivePanels_eq M csLoc epsLoc M 0 le_rfl
    have hIco : Finset.Ico 0 M = Finset.range M := by ext x; simp
    simp only [Nat.sub_self, zero_add, hIco] at hsum_eq
    rw [← hsum_eq] at htot
    calc (∫ l in (0 : ℝ)..((M : ℝ) * hPan49), |f l|)
        ≤ hPan49 * (sumActivePanels M csLoc epsLoc M 0 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := htot
      _ ≤ hPan49 * (l1Target : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
          have hleR : (sumActivePanels M csLoc epsLoc M 0 : ℝ) ≤ (l1Target : ℝ) :=
            Nat.cast_le.mpr hl1_le
          nlinarith [hPan49_pos, (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 88)]

/-! ## Section 3: Six Certified Global 1D Tubes, `sup`, and `$L^1$` Bounds -/

def bandH49_LHH_c : List ℤ := [
  -20224884853418890597761024, 38339564396430019117711360, -32382143563183312624156672, 23617513347965548123652096, -13532877744804869825363968, 3755333029895275255169024,
  4271240690757966766276608, -9552117977303736660262912, 11694586240820550989512704, -10921827069755094422519808, 7956454477288186304266240, -3812214979253962637574144,
  -449763736891695602597888, 3941474855630419204767744, -6098960936661687291871232, 6739698899217633616330752, -6027918341192028023422976, 4370937624097454014070784,
  -2282314064572341427372032, 249413232754994016419840, 1364889297473011709902848, -2370617616387279031369728, 2748787804033784391663616, -2611174574919333103796224,
  2140531387090329906708480, -1530523999347954021302272, 940009118305174849323008, -468924048942468184408064, 155582450437550512275456, 10326771882140289204224,
  -67228706381560392187904, 61385827871575452418048, -32132049414326409232384, 4670551343658830921728, 10331384141007630106624, -12815145118659153756160,
  7939352010040373411840, -1482059548038050873344, -2812216666984430960640, 3873182963736353177600, -2577224019248511188992, 522361323049625583616,
  991257324237694697472, -1435096676773297913856, 994888141484630999040, -212326416882753077248, -402314087239535034368, 601858522678678257664,
  -428393578582025175040, 93649450089310060544, 180924950218450927616, -275744052132022583296, 199200506782219763712, -43180789710379286528,
  -88450113763360636928, 135402249632668975104, -98261872211042238464, 20386566889527050240, 46355607066595295232, -70372615288193548288,
  50840173722755661824, -9704502863421505536, -25738886944082886656, 38350740453163270144, -27368203274546053120, 4583861367408164864,
  14985116365843595264, -21750381878951542784, 15235410675225329664, -2105344020501757952, -9061219319588847616, 12755344530899730432,
  -8731554132017545216, 916142402756935680, 5636392910149648384, -7689350634587291648, 5139367079232667648, -371811091627376640,
  -3565240573193355264, 4736590518270558208, -3110816836283793408, 160592444767862784, 2253414140091564032, -2961053123042344960,
  1954213214875025408, -132897492097302528, -1375593497670713344, 1861954962104254464, -1306701802946691072, 222310247161659392,
  742594758760726528, -1162873425941757952, 978553330194186240, -409499175575617536, -234715147933843456, 707932340357169152,
  -439126617709608960 ]
def bandH49_LHH_eps : ℕ := 17719146406922808097
def bandH49_LHH_sup : ℕ := 185412160550271123452265613
def bandH49_LHH_l1  : ℕ := 391081813622035522938027116

def bandDerivH49_LHH_c : List ℤ := [
  -5236332240601055166988288, 27120969128947910778552320, -71914273828627327454543872, 130909890399643635155992576, -185460010719583485468606464, 217659106585083891853295616,
  -215550820446020866009989120, 176589485002695710343168000, -108395651312224051631489024, 26658892427923810273984512, 49130700803906472471691264, -100848391384430939142619136,
  116333209089903203775938560, -92199089139723484759326720, 34219149463663283525386240, 44636573547036436347224064, -127792844136172215217422336, 199198582818588602075709440,
  -246872875409043046663192576, 265034564626936651032035328, -254467187521989270657040384, 221288112122626677816688640, -174686787183220995913678848, 124375722661730347831525376,
  -78441571828181493008564224, 42047593193780570549649408, -17122501016738920461762560, 2880545208157755135754240, 3167483565995699698925568, -4100719542021039021096960,
  2687552957373801287385088, -868568380401339678588928, -362065610553497005064192, 779230114505774457683968, -609065145157915487764480, 216299756764551641563136,
  109735694996144308355072, -241741000797605070897152, 197613053711743715377152, -70481109515608489197568, -44464150732166479740928, 94726882163671938629632,
  -78784232015720471330816, 28003575733763327393792, 20112692712041005187072, -42150177042131345997824, 35422160995790939488256, -12487091783026471862272,
  -9915127967965964664832, 20467626040215165992960, -17265360171215544647680, 5963473477276209774592, 5277578480591799582720, -10637786873544279326720,
  8939961392347444412416, -2974320672872865988608, -3002132990419978420224, 5844915202807679680512, -4856959704853718761472, 1524220561996036177920,
  1806226568939910987776, -3364436730985177939968, 2744422430309164777472, -791226162428461973504, -1139057058804777615360, 2014751459959740825600,
  -1601736059946685956096, 408851366491585511424, 747820551034697154560, -1248406783808541556736, 959702825888255049728, -204095985314732965888,
  -509034615848042496000, 797151769124164075520, -586599410114760802304, 91550144008055422976, 358918013529320587264, -523015091591772635136,
  362742451906614919168, -27372909415972732928, -262917014982802538496, 351940366062025965568, -223745271620882661376, -11853167060358004736,
  201608518347708694528, -242617339176269381632, 133522306308683857920, 39316139032834998272, -163852234007110483968, 171135613245287563264,
  -70825937858570747904, -63146626802513870848, 143338987043363487744, -123079818331824324608, 22172472793892913152, 89247109430711943168,
  -68416657859182329856 ]
def bandDerivH49_LHH_eps : ℕ := 1966125995508106762897
def bandDerivH49_LHH_sup : ℕ := 2959157378578903308970308317
def bandDerivH49_LHH_l1  : ℕ := 6051834286046171080588204309

def bandL49_LHH_c : List ℤ := [
  -13970468677215416316067840, 27368579634193665783496704, -25423721346346441854943232, 21626617320725673372811264, -15726152744149387334123520, 8146732242460918092398592,
  -100529688107608231116800, -6743469561021942290448384, 10885285116834542522466304, -11597733226129541201657856, 9205043088295270660702208, -4911432322041188840374272,
  286930410135080111439872, 3327158277712476624650240, -5226414506527361547108352, 5426378644955665518297088, -4455090639848038759137280, 3011736693845844941602816,
  -1668172246833062184222720, 721854489540346490388480, -208637517828293658673152, 10489565028160852983808, 25219720344877578321920, -10509455376252273688576,
  -2396280720982921969664, 3814475683128101830656, -515535174726366265344, -1352878184275959087104, 855591228667192147968, 221380671557462917120,
  -546848493513136406528, 187251247012617650176, 185141818441844391936, -209863594369219559424, 20762480510561681408, 106917117313635319808,
  -76785549246753406976, -15999318088474427392, 55792196231475757056, -24938087951254945792, -18754636697399459840, 27350443441700995072,
  -5449756574778130432, -14018321279971491840, 12476829927104053248, 1155612599849582592, -8983483796368130048, 5043349405214703616,
  2771450324358004736, -5236162103944937472, 1530317120078872576, 2616141171608518656, -2797387581392683008, 15129268455473152,
  1977823686396215296, -1338485729570848768, -528279065342246912, 1339264154543849472, -528361818356187136, -637885900054855680,
  849878956092948480, -111631868842999808, -589741277050830848, 525432201030926336, 92431335926267904, -520424053073248256,
  330613416492269568, 209620287933644800, -245747633782521856 ]
def bandL49_LHH_eps : ℕ := 2340750752562135363
def bandL49_LHH_sup : ℕ := 138556473865871147182120015
def bandL49_LHH_l1  : ℕ := 348470622829316291766728261

def bandDerivL49_LHH_c : List ℤ := [
  93735159411256060914171904, -176175816615214038504177664, 143610415374859120205103104, -94689530104626718267408384, 39636293720893359099215872, 6119141121596157193093120,
  -25642009423266282926505984, 7085772895778668214747136, 50005886083757153147944960, -132469164502179228038463488, 217280884765139460230742016, -279985880839529391311552512,
  303860621106113392635019264, -285503773060855507139428352, 234544823543038358864265216, -168244473458240703197872128, 104103029498742185467576320, -54011380126919165531389952,
  22052510248860483141500928, -5891026570229794205597696, 72966659999286765289472, 796072901996869488476160, -280047356431741413752832, -93083535223168641794048,
  107319861661335539417088, -918881976536786796544, -45503077273041417273344, 20561232794944582713344, 13034644613862281707520, -17829843023555997990912,
  2745742177354389651456, 8460279123229842341888, -6555793911037583949824, -1034228992030697062400, 4541610685752298962944, -2164480426443318231040,
  -1454848424924543975424, 2263797871093674409984, -505359031596889407488, -1132505166248625045504, 1051193173665103478784, 69918155593817784320,
  -743535884668000796672, 434492699459230629888, 221547710144564953088, -441779080596079771648, 136334743751297597440, 217794703743487311872,
  -238947741581245939712, 3941015033932152832, 167161660429284933632, -113498036187560935424, -44874340606695964672, 111657958613249425408,
  -41484522979539812352, -53641565212382330880, 65567311675239956480, -4066423066748518400, -44938487833047334912, 31991352453043847168,
  11840408868595171328, -30090452670032642048, 10012457683472351232, 14659822304465256448, -14529659004117843968, -2205672680969994240,
  9471181827243769856, -830849539236691968, -3051653192421998592 ]
def bandDerivL49_LHH_eps : ℕ := 237779128287009873608
def bandDerivL49_LHH_sup : ℕ := 2366109396359636076986369033
def bandDerivL49_LHH_l1  : ℕ := 5284973218524675160329112957

def bandL49_LLL_c : List ℤ := [
  -12997900160640276397817856, 25530226882265699118481408, -23976998127472448427261952, 20988452004393458109251584, -16323774671914306455470080, 10156366235856455021363200,
  -3213126959822287512010752, -3348921950955417825705984, 8291214003205753834307584, -10717484602575698423447552, 10386284028569421665533952, -7779578408961987244457984,
  3908110610587661845397504, 51769086757703501479936, -3133825007601895662944256, 4828190730712467768344576, -5129214143252827341848576, 4406483357458574996406272,
  -3185420878142106417233920, 1939259117711200433995776, -963958228781575652245504, 355515592655711028379648, -63392726236526173749248, -27348698314404825923584,
  27148077687626941857792, -6977565843767691313152, -4271037729841409425408, 4496735813576291254272, -776404914266997522432, -1471088599956266680320,
  1247891900479370690560, -71131538240229605376, -594282458078248960000, 443507905893442256896, 15652757558001664000, -260219066421008662528,
  179267619759654436864, 20789073329929584640, -121989079814163660800, 78559828074561536000, 15641686795538661376, -60686182008511004672,
  36452549576892612608, 10704987572771225600, -31761523487404982272, 17648305693691740160, 7173513113067585536, -17356122292454686720,
  8823190837656551424, 4802543798368337920, -9843583101735796736, 4524221607631126528, 3232325043761446912, -5773870249220767744,
  2377134317466812416, 2190852333942865920, -3504915603058065408, 1296130380763496448, 1496685827223191552, -2221256906452762624,
  765486408986001408, 1034127489229651968, -1505589165578780672, 534393686801252352, 732343168833421312, -1143563764080050176,
  481391812267737088, 552366202668711936, -516487660114542592 ]
def bandL49_LLL_eps : ℕ := 4926634236115773248
def bandL49_LLL_sup : ℕ := 138556473865871147182120015
def bandL49_LLL_l1  : ℕ := 348470622829316291766728261

def bandDerivL49_LLL_c : List ℤ := [
  87083849788467866985562112, -165068877971137063848771584, 138709050788581417244688384, -98466105065818971348926464, 51257167465529109630681088, -7778468366585212650389504,
  -19273153287510250152263680, 18997589693995373610139648, 13285809714316485104500736, -73127010002321511892910080, 147254367352242588895674368, -217380955317281683645923328,
  266109037845643428366385152, -282516131994635335060422656, 265174317662511284283768832, -221580645357963305744859136, 164587011022459651842113536, -107598109518191057258414080,
  60545043259257051624243200, -27962587197178407852965888, 9370149048513816623579136, -1185969316466641734729728, -999055205867236913840128, 751029634981300684193792,
  -125415815829063389413376, -153905529561179146420224, 116859520682052613570560, 326779976020289126400, -51767001576137595813888, 30518753570764798033920,
  7485500970671022276608, -21475243543827650183168, 10546195228581502648320, 4937493520290295054336, -9779167118559646056448, 4195981162919244070912,
  2870304331707726168064, -4764519341921954430976, 1799093573806895136768, 1673307237453599342592, -2452263509105798283264, 800815935664322248704,
  1002313830785655767040, -1320134154514207866880, 358755886936327454720, 618615348154607861760, -736790521401579667456, 155264316117004320768,
  392284575546600325120, -422703674466968272896, 59539244746530619392, 254423807546844250112, -246872357074483806208, 14241732174779777024,
  167763297781661302784, -144732086748410019840, -6961108776598372352, 111456280473881280512, -82968492866076147712, -16587098529613217792,
  73358360991311593472, -43602162811060355072, -20719963924387069952, 46009542356139769856, -16418659318242476032, -22316992138391322624,
  24435188150996828160, 4824973394267078656, -11360363973103845376 ]
def bandDerivL49_LLL_eps : ℕ := 470800773095956803305
def bandDerivL49_LLL_sup : ℕ := 2366109396359636076986369033
def bandDerivL49_LLL_l1  : ℕ := 5284973218524675160329112957

theorem cert_bandH49_LHH :
    checkUniformBandPanels 4 26 bandH49_loc_c 0 bandH49_LHH_c
      bandH49_LHH_eps bandH49_LHH_sup bandH49_LHH_l1 = true := by
  decide +kernel

theorem cert_bandDerivH49_LHH :
    checkUniformBandPanels 4 26 bandDerivH49_loc_tube.1 bandDerivH49_loc_tube.2 bandDerivH49_LHH_c
      bandDerivH49_LHH_eps bandDerivH49_LHH_sup bandDerivH49_LHH_l1 = true := by
  decide +kernel

theorem cert_bandL49_LHH :
    checkUniformBandPanels 8 26 bandL49_loc_c 0 bandL49_LHH_c
      bandL49_LHH_eps bandL49_LHH_sup bandL49_LHH_l1 = true := by
  decide +kernel

theorem cert_bandDerivL49_LHH :
    checkUniformBandPanels 8 26 bandDerivL49_loc_tube.1 bandDerivL49_loc_tube.2 bandDerivL49_LHH_c
      bandDerivL49_LHH_eps bandDerivL49_LHH_sup bandDerivL49_LHH_l1 = true := by
  decide +kernel

theorem cert_bandL49_LLL :
    checkUniformBandPanels 8 30 bandL49_loc_c 0 bandL49_LLL_c
      bandL49_LLL_eps bandL49_LLL_sup bandL49_LLL_l1 = true := by
  decide +kernel

theorem cert_bandDerivL49_LLL :
    checkUniformBandPanels 8 30 bandDerivL49_loc_tube.1 bandDerivL49_loc_tube.2 bandDerivL49_LLL_c
      bandDerivL49_LLL_eps bandDerivL49_LLL_sup bandDerivL49_LLL_l1 = true := by
  decide +kernel

private lemma mul4_hPan49 : ((4 : ℕ) : ℝ) * hPan49 = cH49 := by unfold hPan49 cH49; norm_num
private lemma mul8_hPan49 : ((8 : ℕ) : ℝ) * hPan49 = cL49 := by unfold hPan49 cL49; norm_num
private lemma mul26_hPan49 : ((26 : ℕ) : ℝ) * hPan49 = LHH49 := by unfold hPan49 LHH49; norm_num
private lemma mul30_hPan49 : ((30 : ℕ) : ℝ) * hPan49 = LLL49 := by unfold hPan49 LLL49; norm_num

theorem global_bandH49_LHH :
    InChebTube 88 LHH49 bandH49_LHH_c bandH49_LHH_eps probeH49.band ∧
    (∀ l : ℝ, 0 ≤ l → |probeH49.band l| ≤ (bandH49_LHH_sup : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ∧
    (∫ l in (0 : ℝ)..LHH49, |probeH49.band l|) ≤
      hPan49 * (bandH49_LHH_l1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  rw [← mul26_hPan49]
  refine inChebTube_and_l1_of_uniformPanels (by decide) (by decide)
    (continuous_probe_band probeH49) (by rw [mul4_hPan49]; exact inChebTube_bandH49_loc)
    (fun l hl => by rw [mul4_hPan49] at hl; exact SmoothTruncProbe.band_eq_zero_of_ge probeH49 hl)
    cert_bandH49_LHH

theorem global_bandDerivH49_LHH :
    InChebTube 88 LHH49 bandDerivH49_LHH_c bandDerivH49_LHH_eps probeH49.bandDeriv ∧
    (∀ l : ℝ, 0 ≤ l → |probeH49.bandDeriv l| ≤ (bandDerivH49_LHH_sup : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ∧
    (∫ l in (0 : ℝ)..LHH49, |probeH49.bandDeriv l|) ≤
      hPan49 * (bandDerivH49_LHH_l1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  rw [← mul26_hPan49]
  refine inChebTube_and_l1_of_uniformPanels (by decide) (by decide)
    (continuous_probe_bandDeriv probeH49) (by rw [mul4_hPan49]; exact inChebTube_bandDerivH49_loc)
    (fun l hl => by rw [mul4_hPan49] at hl; exact SmoothTruncProbe.bandDeriv_eq_zero_of_ge probeH49 hl)
    cert_bandDerivH49_LHH

theorem global_bandL49_LHH :
    InChebTube 88 LHH49 bandL49_LHH_c bandL49_LHH_eps probeL49.band ∧
    (∀ l : ℝ, 0 ≤ l → |probeL49.band l| ≤ (bandL49_LHH_sup : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ∧
    (∫ l in (0 : ℝ)..LHH49, |probeL49.band l|) ≤
      hPan49 * (bandL49_LHH_l1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  rw [← mul26_hPan49]
  refine inChebTube_and_l1_of_uniformPanels (by decide) (by decide)
    (continuous_probe_band probeL49) (by rw [mul8_hPan49]; exact inChebTube_bandL49_loc)
    (fun l hl => by rw [mul8_hPan49] at hl; exact SmoothTruncProbe.band_eq_zero_of_ge probeL49 hl)
    cert_bandL49_LHH

theorem global_bandDerivL49_LHH :
    InChebTube 88 LHH49 bandDerivL49_LHH_c bandDerivL49_LHH_eps probeL49.bandDeriv ∧
    (∀ l : ℝ, 0 ≤ l → |probeL49.bandDeriv l| ≤ (bandDerivL49_LHH_sup : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ∧
    (∫ l in (0 : ℝ)..LHH49, |probeL49.bandDeriv l|) ≤
      hPan49 * (bandDerivL49_LHH_l1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  rw [← mul26_hPan49]
  refine inChebTube_and_l1_of_uniformPanels (by decide) (by decide)
    (continuous_probe_bandDeriv probeL49) (by rw [mul8_hPan49]; exact inChebTube_bandDerivL49_loc)
    (fun l hl => by rw [mul8_hPan49] at hl; exact SmoothTruncProbe.bandDeriv_eq_zero_of_ge probeL49 hl)
    cert_bandDerivL49_LHH

theorem global_bandL49_LLL :
    InChebTube 88 LLL49 bandL49_LLL_c bandL49_LLL_eps probeL49.band ∧
    (∀ l : ℝ, 0 ≤ l → |probeL49.band l| ≤ (bandL49_LLL_sup : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ∧
    (∫ l in (0 : ℝ)..LLL49, |probeL49.band l|) ≤
      hPan49 * (bandL49_LLL_l1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  rw [← mul30_hPan49]
  refine inChebTube_and_l1_of_uniformPanels (by decide) (by decide)
    (continuous_probe_band probeL49) (by rw [mul8_hPan49]; exact inChebTube_bandL49_loc)
    (fun l hl => by rw [mul8_hPan49] at hl; exact SmoothTruncProbe.band_eq_zero_of_ge probeL49 hl)
    cert_bandL49_LLL

theorem global_bandDerivL49_LLL :
    InChebTube 88 LLL49 bandDerivL49_LLL_c bandDerivL49_LLL_eps probeL49.bandDeriv ∧
    (∀ l : ℝ, 0 ≤ l → |probeL49.bandDeriv l| ≤ (bandDerivL49_LLL_sup : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ∧
    (∫ l in (0 : ℝ)..LLL49, |probeL49.bandDeriv l|) ≤
      hPan49 * (bandDerivL49_LLL_l1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  rw [← mul30_hPan49]
  refine inChebTube_and_l1_of_uniformPanels (by decide) (by decide)
    (continuous_probe_bandDeriv probeL49) (by rw [mul8_hPan49]; exact inChebTube_bandDerivL49_loc)
    (fun l hl => by rw [mul8_hPan49] at hl; exact SmoothTruncProbe.bandDeriv_eq_zero_of_ge probeL49 hl)
    cert_bandDerivL49_LLL

end TruthMines.UnconditionalPrimeGaps
