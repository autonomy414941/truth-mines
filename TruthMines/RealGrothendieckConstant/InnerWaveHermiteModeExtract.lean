import TruthMines.RealGrothendieckConstant.InnerWaveHermiteTileSoundness

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68
  innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68
  innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68
  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68
  pop32ToGroup
  innerSeedE1Twos321

/-! ## 6. Full 14-Stage Inner Wave Verification and 4D Box `ℓ²` Perturbation Theorem -/

private lemma innerFastStage_e1Neg_mk
    (a : InnerPowerStage) (b : Bool) (c d e f : ℕ) (g h : List (ℕ × ℕ))
    (i : ℕ) (j : List (ℕ × ℕ × ℕ)) (k : Bool) (l : List SuperTile32_272)
    (m0 m1 m2 m3 n0 n1 n2 n3 : ℕ) :
    (InnerFastStage.mk a b c d e f g h i j k l m0 m1 m2 m3 n0 n1 n2 n3).e1Neg = b := rfl

private lemma innerFastStage_e1Mag_mk
    (a : InnerPowerStage) (b : Bool) (c d e f : ℕ) (g h : List (ℕ × ℕ))
    (i : ℕ) (j : List (ℕ × ℕ × ℕ)) (k : Bool) (l : List SuperTile32_272)
    (m0 m1 m2 m3 n0 n1 n2 n3 : ℕ) :
    (InnerFastStage.mk a b c d e f g h i j k l m0 m1 m2 m3 n0 n1 n2 n3).e1Mag = c := rfl

private lemma build4SuperTilesCPS_eta10 {α : Type} (m68 : ℕ) :
    ∀ (cnt : ℕ) (ges gos : List (ℕ × ℕ)) (okA : Bool)
      (a0 a1 a2 a3 b1 b2 b3 b4 : ℕ) (ac : List SuperTile32_272)
      (k : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α),
      build4SuperTilesCPS m68 cnt ges gos okA a0 a1 a2 a3 b1 b2 b3 b4 ac k =
        let r := build4SuperTilesCPS m68 cnt ges gos okA a0 a1 a2 a3 b1 b2 b3 b4 ac
          (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9))
        k r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
          r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2 := by
  intro cnt; induction cnt with
  | zero => intros; rfl
  | succ cnt ih =>
      intros; dsimp only [build4SuperTilesCPS]
      rcases pop32ToGroup _ _ _ _ _ _ with ⟨_, _, _, _, _, _, _⟩
      rcases pop32ToGroup _ _ _ _ _ _ with ⟨_, _, _, _, _, _, _⟩
      simp (config := { dsimp := false }) only [withStrictBool_eq]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma build4SuperTilesCPS_exists10 {α : Type} (m68 cnt : ℕ)
    (ges gos : List (ℕ × ℕ)) (okA : Bool)
    (a0 a1 a2 a3 b1 b2 b3 b4 : ℕ) (ac : List SuperTile32_272)
    (k : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    ∃ t ok se0 se1 se2 se3 so0 so1 so2 so3,
      build4SuperTilesCPS m68 cnt ges gos okA a0 a1 a2 a3 b1 b2 b3 b4 ac k =
        k t ok se0 se1 se2 se3 so0 so1 so2 so3 := by
  rw [build4SuperTilesCPS_eta10]
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

private lemma build4SuperTilesCPS_const {β : Type} (cVal : β) :
    ∀ (cnt : ℕ) (ges gos : List (ℕ × ℕ)) (okA : Bool)
      (a0 a1 a2 a3 b1 b2 b3 b4 : ℕ) (ac : List SuperTile32_272),
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
        ges gos okA a0 a1 a2 a3 b1 b2 b3 b4 ac (fun _ _ _ _ _ _ _ _ _ _ => cVal) = cVal := by
  intro cnt; induction cnt with
  | zero => intros; rfl
  | succ cnt ih =>
      intros; dsimp only [build4SuperTilesCPS]
      rcases pop32ToGroup _ _ _ _ _ _ with ⟨_, _, _, _, _, _, _⟩
      rcases pop32ToGroup _ _ _ _ _ _ with ⟨_, _, _, _, _, _, _⟩
      simp (config := { dsimp := false }) only [withStrictBool_eq]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _

attribute [local irreducible]
  build4SuperTilesCPS strictRevSuperTilesCPS
  mkSwarSumSpec mkSwarSumSpecStrict mkRev512Steps160 mkRev2048Steps192 mkExpandStrideSteps
  contractSuperTiles16 merge4Streams272To192Mod expandAlt36To192 sumSqCeilDiff192FastCPS

lemma four_factor_complex_sq_bound (u v : ℕ → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hu : (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2) ≤ 1)
    (hv : (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) ≤ 1)
    (hdiff : (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2) ≤ η ^ 2) :
    (∑ β ∈ auxDegreeBox, ‖(∏ r : Fin 4, u (β r)) - (∏ r : Fin 4, v (β r))‖ ^ 2) ≤
      (4 * η) ^ 2 := by
  let F0 : (Fin 4 → ℕ) → ℂ := fun β => u (β 0) * u (β 1) * u (β 2) * u (β 3)
  let F1 : (Fin 4 → ℕ) → ℂ := fun β => v (β 0) * u (β 1) * u (β 2) * u (β 3)
  let F2 : (Fin 4 → ℕ) → ℂ := fun β => v (β 0) * v (β 1) * u (β 2) * u (β 3)
  let F3 : (Fin 4 → ℕ) → ℂ := fun β => v (β 0) * v (β 1) * v (β 2) * u (β 3)
  let F4 : (Fin 4 → ℕ) → ℂ := fun β => v (β 0) * v (β 1) * v (β 2) * v (β 3)
  have hprod_eq : ∀ β : Fin 4 → ℕ,
      (∏ r : Fin 4, u (β r)) = F0 β ∧ (∏ r : Fin 4, v (β r)) = F4 β := by
    intro β
    simp [Fin.prod_univ_four, F0, F4, mul_assoc]
  -- Factorization helper over `auxDegreeBox = (Finset.range 2944)^4`:
  have hbox_prod : ∀ (g0 g1 g2 g3 : ℕ → ℝ),
      (∑ β ∈ auxDegreeBox, g0 (β 0) * g1 (β 1) * g2 (β 2) * g3 (β 3)) =
        (∑ k ∈ Finset.range 2944, g0 k) * (∑ k ∈ Finset.range 2944, g1 k) *
          (∑ k ∈ Finset.range 2944, g2 k) * (∑ k ∈ Finset.range 2944, g3 k) := by
    intro g0 g1 g2 g3
    let g : Fin 4 → ℕ → ℝ := ![g0, g1, g2, g3]
    have hpi := (Finset.prod_univ_sum (t := fun _ : Fin 4 => Finset.range 2944) (f := g)).symm
    unfold auxDegreeBox
    simpa [Fin.prod_univ_four, g, mul_assoc] using hpi
  have hstep0 : (∑ β ∈ auxDegreeBox, ‖F0 β - F1 β‖ ^ 2) ≤ η ^ 2 := by
    have heq : ∀ β, ‖F0 β - F1 β‖ ^ 2 =
        ‖u (β 0) - v (β 0)‖ ^ 2 * ‖u (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 := by
      intro β
      have : F0 β - F1 β = (u (β 0) - v (β 0)) * u (β 1) * u (β 2) * u (β 3) := by
        dsimp only [F0, F1]; ring
      rw [this, norm_mul, norm_mul, norm_mul]; ring
    simp_rw [heq]
    rw [hbox_prod (fun k => ‖u k - v k‖ ^ 2) (fun k => ‖u k‖ ^ 2)
      (fun k => ‖u k‖ ^ 2) (fun k => ‖u k‖ ^ 2)]
    have hnn_u : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_d : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2)
        ≤ η ^ 2 * 1 * 1 * 1 := by
          gcongr
      _ = η ^ 2 := by ring
  have hstep1 : (∑ β ∈ auxDegreeBox, ‖F1 β - F2 β‖ ^ 2) ≤ η ^ 2 := by
    have heq : ∀ β, ‖F1 β - F2 β‖ ^ 2 =
        ‖v (β 0)‖ ^ 2 * ‖u (β 1) - v (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 := by
      intro β
      have : F1 β - F2 β = v (β 0) * (u (β 1) - v (β 1)) * u (β 2) * u (β 3) := by
        dsimp only [F1, F2]; ring
      rw [this, norm_mul, norm_mul, norm_mul]; ring
    simp_rw [heq]
    rw [hbox_prod (fun k => ‖v k‖ ^ 2) (fun k => ‖u k - v k‖ ^ 2)
      (fun k => ‖u k‖ ^ 2) (fun k => ‖u k‖ ^ 2)]
    have hnn_u : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_v : 0 ≤ ∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_d : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2)
        ≤ 1 * η ^ 2 * 1 * 1 := by gcongr
      _ = η ^ 2 := by ring
  have hstep2 : (∑ β ∈ auxDegreeBox, ‖F2 β - F3 β‖ ^ 2) ≤ η ^ 2 := by
    have heq : ∀ β, ‖F2 β - F3 β‖ ^ 2 =
        ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖u (β 2) - v (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 := by
      intro β
      have : F2 β - F3 β = v (β 0) * v (β 1) * (u (β 2) - v (β 2)) * u (β 3) := by
        dsimp only [F2, F3]; ring
      rw [this, norm_mul, norm_mul, norm_mul]; ring
    simp_rw [heq]
    rw [hbox_prod (fun k => ‖v k‖ ^ 2) (fun k => ‖v k‖ ^ 2)
      (fun k => ‖u k - v k‖ ^ 2) (fun k => ‖u k‖ ^ 2)]
    have hnn_u : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_v : 0 ≤ ∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_d : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2)
        ≤ 1 * 1 * η ^ 2 * 1 := by gcongr
      _ = η ^ 2 := by ring
  have hstep3 : (∑ β ∈ auxDegreeBox, ‖F3 β - F4 β‖ ^ 2) ≤ η ^ 2 := by
    have heq : ∀ β, ‖F3 β - F4 β‖ ^ 2 =
        ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖v (β 2)‖ ^ 2 * ‖u (β 3) - v (β 3)‖ ^ 2 := by
      intro β
      have : F3 β - F4 β = v (β 0) * v (β 1) * v (β 2) * (u (β 3) - v (β 3)) := by
        dsimp only [F3, F4]; ring
      rw [this, norm_mul, norm_mul, norm_mul]; ring
    simp_rw [heq]
    rw [hbox_prod (fun k => ‖v k‖ ^ 2) (fun k => ‖v k‖ ^ 2)
      (fun k => ‖v k‖ ^ 2) (fun k => ‖u k - v k‖ ^ 2)]
    have hnn_v : 0 ≤ ∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_d : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2)
        ≤ 1 * 1 * 1 * η ^ 2 := by gcongr
      _ = η ^ 2 := by ring
  have h02 := finset_complex_sq_triangle auxDegreeBox F0 F1 F2 hη hη hstep0 hstep1
  have h24 := finset_complex_sq_triangle auxDegreeBox F2 F3 F4 hη hη hstep2 hstep3
  have h04 := finset_complex_sq_triangle auxDegreeBox F0 F2 F4 (by linarith) (by linarith) h02 h24
  have hrew : (∑ β ∈ auxDegreeBox, ‖(∏ r : Fin 4, u (β r)) - (∏ r : Fin 4, v (β r))‖ ^ 2) =
      ∑ β ∈ auxDegreeBox, ‖F0 β - F4 β‖ ^ 2 :=
    Finset.sum_congr rfl fun β _ => by rw [(hprod_eq β).1, (hprod_eq β).2]
  rw [hrew]
  exact h04.trans (le_of_eq (by ring))

lemma natLimb_mod_pow (w M u j : ℕ) (hw : 0 < w) (hj : j < M) :
    natLimb w (u % 2 ^ (M * w)) j = natLimb w u j := by
  unfold natLimb
  have hsplit : M * w = j * w + (w + (M - 1 - j) * w) := by
    have : M = j + (1 + (M - 1 - j)) := by omega_safe
    calc M * w = (j + (1 + (M - 1 - j))) * w := by rw [← this]
      _ = j * w + (w + (M - 1 - j) * w) := by ring
  rw [hsplit, pow_add, pow_add]
  exact mod_mul_div_mod u (2 ^ (j * w)) (2 ^ w) (2 ^ ((M - 1 - j) * w)) (by positivity)

lemma innerFast_extract_modes (mBuf uAll : ℕ) (hm : 511 ≤ mBuf) :
    let m160 := (1 <<< 160) - 1
    let bias160 := 1 <<< 158
    let uFromM511 := uAll >>> ((mBuf - 511) * 160)
    let uLo511 := uFromM511 &&& ((1 <<< (511 * 160)) - 1)
    let c0U := (uFromM511 >>> (511 * 160)) &&& m160
    let uHi511 := (uFromM511 >>> (512 * 160)) &&& ((1 <<< (511 * 160)) - 1)
    let uHi512 := uHi511 + (bias160 <<< (511 * 160))
    let uLoFwd512 := applyRev512_160 mkRev512Steps160 (bias160 + (uLo511 <<< 160))
    c0U = natLimb 160 uAll mBuf ∧
    biasedLimbInner uHi512 511 = 0 ∧
    biasedLimbInner uLoFwd512 511 = 0 ∧
    (∀ idx < 511,
      biasedLimbInner uHi512 idx = biasedLimbInner uAll (mBuf + 1 + idx) ∧
      biasedLimbInner uLoFwd512 idx = biasedLimbInner uAll (mBuf - 1 - idx)) := by
  intro m160 bias160 uFromM511 uLo511 c0U uHi511 uHi512 uLoFwd512
  have hfrom_limb : ∀ j : ℕ, natLimb 160 uFromM511 j = natLimb 160 uAll (mBuf - 511 + j) := by
    intro j
    dsimp only [uFromM511]
    rw [nat_shiftRight_eq_div_pow, mul_comm (mBuf - 511) 160, pow_mul, natLimb_div_pow_mul]
  have hc0 : c0U = natLimb 160 uAll mBuf := by
    have : c0U = natLimb 160 uFromM511 511 := by
      dsimp only [c0U, m160, natLimb]
      rw [show (1 <<< 160) - 1 = 2 ^ 160 - 1 by decide, nat_and_two_pow_sub_one,
        nat_shiftRight_eq_div_pow]
    rw [this, hfrom_limb 511, show mBuf - 511 + 511 = mBuf by omega_safe]
  have huHi511_lt : uHi511 < 2 ^ (511 * 160) := by
    dsimp only [uHi511]
    rw [show (1 <<< (511 * 160)) - 1 = 2 ^ (511 * 160) - 1 by simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have huHi511_limb : ∀ idx < 511, natLimb 160 uHi511 idx = natLimb 160 uAll (mBuf + 1 + idx) := by
    intro idx hidx
    dsimp only [uHi511]
    rw [show (1 <<< (511 * 160)) - 1 = 2 ^ (511 * 160) - 1 by simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one, natLimb_mod_pow 160 511 _ idx (by decide) hidx,
      nat_shiftRight_eq_div_pow, mul_comm 512 160, pow_mul, natLimb_div_pow_mul,
      hfrom_limb, show mBuf - 511 + (512 + idx) = mBuf + 1 + idx by omega_safe]
  let fHi : ℕ → ℕ := fun idx => if idx < 511 then natLimb 160 uHi511 idx else 2 ^ 158
  have hfHi_lt : ∀ idx < 512, fHi idx < 2 ^ 160 := by
    intro idx _; dsimp only [fHi]; split_ifs
    · exact natLimb_lt 160 uHi511 idx
    · decide
  have huHi512_sum : uHi512 = ∑ idx ∈ Finset.range 512, fHi idx * (2 ^ 160) ^ idx := by
    dsimp only [uHi512, bias160]
    rw [Finset.sum_range_succ, nat_eq_sum_natLimb 160 511 uHi511 huHi511_lt]
    have h1 : (∑ i ∈ Finset.range 511, natLimb 160 uHi511 i * (2 ^ 160) ^ i) =
        ∑ idx ∈ Finset.range 511, fHi idx * (2 ^ 160) ^ idx :=
      Finset.sum_congr rfl fun idx hidx => by dsimp only [fHi]; simp [Finset.mem_range.mp hidx]
    have h2 : (1 <<< 158) <<< (511 * 160) = fHi 511 * (2 ^ 160) ^ 511 := by
      have hf511 : fHi 511 = 2 ^ 158 := ite_eq_right_iff.mpr fun h => absurd h (Nat.lt_irrefl 511)
      rw [hf511, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, ← pow_mul, mul_comm 160 511]
    rw [h1, h2]
  have huLo511_lt : uLo511 < 2 ^ (511 * 160) := by
    dsimp only [uLo511]
    rw [show (1 <<< (511 * 160)) - 1 = 2 ^ (511 * 160) - 1 by simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have huLo511_limb : ∀ j < 511, natLimb 160 uLo511 j = natLimb 160 uAll (mBuf - 511 + j) := by
    intro j hj
    dsimp only [uLo511]
    rw [show (1 <<< (511 * 160)) - 1 = 2 ^ (511 * 160) - 1 by simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one, natLimb_mod_pow 160 511 _ j (by decide) hj, hfrom_limb]
  let fLoPad : ℕ → ℕ := fun k => if k = 0 then 2 ^ 158 else natLimb 160 uLo511 (k - 1)
  have hfLoPad_lt : ∀ k < 512, fLoPad k < 2 ^ 160 := by
    intro k _; dsimp only [fLoPad]; split_ifs
    · decide
    · exact natLimb_lt 160 uLo511 _
  have huLoPad_sum : bias160 + (uLo511 <<< 160) =
      ∑ k ∈ Finset.range 512, fLoPad k * (2 ^ 160) ^ k := by
    dsimp only [bias160]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [show (1 <<< 158 : ℕ) = 2 ^ 158 by decide, Nat.shiftLeft_eq,
      nat_eq_sum_natLimb 160 511 uLo511 huLo511_lt, Finset.sum_mul, add_comm (2 ^ 158)]
    have h0 : fLoPad 0 * (2 ^ 160) ^ 0 = 2 ^ 158 := by dsimp only [fLoPad]; simp
    rw [h0]
    refine congrArg (· + 2 ^ 158) (Finset.sum_congr rfl fun j _ => by
      dsimp only [fLoPad]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, pow_succ, mul_assoc])
  have huLoPad_lt : bias160 + (uLo511 <<< 160) < 2 ^ (512 * 160) := by
    rw [huLoPad_sum]; exact sum_lt_pow_mul 160 512 fLoPad hfLoPad_lt
  refine ⟨hc0, ?_, ?_, fun idx hidx => ⟨?_, ?_⟩⟩
  · dsimp only [biasedLimbInner]
    rw [huHi512_sum, natLimb_sum_pow_eq 160 512 (by decide) fHi hfHi_lt 511 (by decide)]
    dsimp only [fHi]; simp
  · dsimp only [biasedLimbInner, uLoFwd512]
    rw [applyRevInnerModes_eq _ 511 huLoPad_lt (by decide), Nat.sub_self,
      huLoPad_sum, natLimb_sum_pow_eq 160 512 (by decide) fLoPad hfLoPad_lt 0 (by decide)]
    dsimp only [fLoPad]; simp
  · dsimp only [biasedLimbInner]
    rw [huHi512_sum, natLimb_sum_pow_eq 160 512 (by decide) fHi hfHi_lt idx (by omega_safe)]
    dsimp only [fHi]; simp [hidx, huHi511_limb idx hidx]
  · dsimp only [biasedLimbInner, uLoFwd512]
    rw [applyRevInnerModes_eq _ idx huLoPad_lt (by omega_safe),
      huLoPad_sum, natLimb_sum_pow_eq 160 512 (by decide) fLoPad hfLoPad_lt (511 - idx) (by omega_safe)]
    dsimp only [fLoPad]
    have hne0 : 511 - idx ≠ 0 := by omega_safe
    simp only [hne0, ↓reduceIte, huLo511_limb (511 - idx - 1) (by omega_safe),
      show mBuf - 511 + (511 - idx - 1) = mBuf - 1 - idx by omega_safe]

private lemma mkInnerPowerStageCPS_eta {α : Type} (mBuf depthL e1Twos321 : ℕ)
    (f : InnerPowerStage → α) :
    mkInnerPowerStageCPS mBuf depthL e1Twos321 f =
      f (mkInnerPowerStageCPS mBuf depthL e1Twos321 id) := by
  simp (config := { dsimp := false }) only [mkInnerPowerStageCPS, id_eq]
  simp (config := { dsimp := false }) only [withStrictNat_eq, withStrictSwarSumSpec_eq,
    withStrictTripleList_eq]

private lemma unbiasTwosInner_160_raw (e1Twos321 : ℕ) :
    ((e1Twos321 + repLimbMaskStrict 321 160 (1 <<< 158)) &&& ((1 <<< (321 * 160)) - 1)) =
      unbiasTwosInner 160 e1Twos321 := rfl

attribute [local irreducible] mkInnerPowerStageCPS unbiasTwosInner repLimbMaskStrict in
lemma mkInnerFastStage_e1_sign (mBuf depthL e1Twos321 : ℕ) :
    let fst := mkInnerFastStageVal mBuf depthL e1Twos321
    let uE1 := unbiasTwosInner 160 e1Twos321
    let bias321 := repLimbMaskStrict 321 160 (1 <<< 158)
    (if fst.e1Neg then -(fst.e1Mag : ℤ) else (fst.e1Mag : ℤ)) = (uE1 : ℤ) - (bias321 : ℤ) := by
  intro fst uE1 bias321
  have huE1_raw : ((e1Twos321 + repLimbMaskStrict 321 160 (1 <<< 158)) &&& ((1 <<< (321 * 160)) - 1)) = uE1 :=
    unbiasTwosInner_160_raw e1Twos321
  have hfst : ∃ (a : InnerPowerStage) (d e f : ℕ) (g h : List (ℕ × ℕ))
      (i : ℕ) (j : List (ℕ × ℕ × ℕ)) (k : Bool) (l : List SuperTile32_272)
      (m0 m1 m2 m3 n0 n1 n2 n3 : ℕ),
      fst = InnerFastStage.mk a (decide (uE1 < bias321))
        (if uE1 < bias321 then bias321 - uE1 else uE1 - bias321)
        d e f g h i j k l m0 m1 m2 m3 n0 n1 n2 n3 := by
    dsimp (config := { iota := false }) only [fst]
    simp (config := { dsimp := false }) only [mkInnerFastStageVal, mkInnerFastStageCPS, id_eq]
    rw [mkInnerPowerStageCPS_eta]
    simp (config := { dsimp := false }) only [withStrictNat_eq, withStrictBool_eq,
      withStrictSwarSumSpec_eq, withStrictTripleList_eq, withStrictPairList_eq,
      huE1_raw]
    obtain ⟨t1, ok1, a0, a1, a2, a3, b0, b1, b2, b3, he1⟩ :=
      build4SuperTilesCPS_exists10 (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 [] _
    rw [he1]; clear he1
    obtain ⟨t2, ok2, c0, c1, c2, c3, d0, d1, d2, d3, he2⟩ :=
      build4SuperTilesCPS_exists10 (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 a0 a1 a2 a3 b0 b1 b2 b3 t1 _
    rw [he2]; clear he2
    obtain ⟨t3, ok3, e0, e1, e2, e3, f0, f1, f2, f3, he3⟩ :=
      build4SuperTilesCPS_exists10 (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 c0 c1 c2 c3 d0 d1 d2 d3 t2 _
    rw [he3]; clear he3
    obtain ⟨t4, ok4, g0, g1, g2, g3, h0, h1, h2, h3, he4⟩ :=
      build4SuperTilesCPS_exists10 (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 e0 e1 e2 e3 f0 f1 f2 f3 t3 _
    rw [he4]; clear he4
    simp (config := { dsimp := false }) only [strictRevSuperTilesCPS_eq, List.append_nil,
      withStrictNat_eq]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  clear_value fst uE1 bias321
  rcases hfst with ⟨a, d, e, f, g, h, i, j, k, l, m0, m1, m2, m3, n0, n1, n2, n3, hfst_eq⟩
  rw [hfst_eq, innerFastStage_e1Neg_mk, innerFastStage_e1Mag_mk]
  by_cases hlt : uE1 < bias321
  · simp (config := { dsimp := false }) only [hlt, decide_true, ↓reduceIte,
      Nat.cast_sub (le_of_lt hlt)]; ring
  · simp (config := { dsimp := false }) only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_sub (Nat.le_of_not_lt hlt)]

end

end TruthMines.RealGrothendieckConstant
