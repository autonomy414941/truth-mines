import TruthMines.RealGrothendieckConstant.KroneckerTreeSoundness
import TruthMines.RealGrothendieckConstant.KroneckerPackingSoundness
import TruthMines.RealGrothendieckConstant.InnerWaveHermiteEngine

/-!
# Shared Bit-Level Soundness of Butterfly Stride Expansion, Tree Packing, and Modular SWAR

Proves the reusable bit-exact soundness theorems shared across `OuterHermiteFourierCertificate`,
`InnerWaveHermiteCertificate`, and `HeadContractionSoundness`:

1. `packSlotsTree_eq_sum`: bottom-up balanced binary-tree slot packing produces the exact radix-`2^w`
   sum `∑_{i < L} vals[i] * (2^w)^i`.
2. `applyStrideSteps_mkExpandStrideSteps_eq`: `O(depth)` butterfly stride expansion from `w₁` to `w₂`
   (`0 < w₁ ≤ w₂`) maps `∑_{i < 2^depth} a_i (2^{w₁})^i` (`a_i < 2^{w₁}`) to
   `∑_{i < 2^depth} a_i (2^{w₂})^i`.
3. `biasedRadixMul_limb_eq`: unsigned-biased modular `w`-bit multiplication produces the exact
   Cauchy polynomial convolution coefficients in every limb whenever the sum of products fits in
   `(-2^biasBit, 2^biasBit)`.
4. `swarParallelFloor_limb_eq` and `swarParallelRound_limb_eq`: parallel SWAR shift-floor and
   shift-round extract exact per-limb quotients without cross-limb carry.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.RealGrothendieckConstant

/-! ## 1. Balanced Binary-Tree Slot Packer (`packSlotsTree`) -/

lemma mergePairsStride_length (w : ℕ) :
    ∀ (xs : List ℕ), (mergePairsStride w xs).length = (xs.length + 1) / 2
  | [] => rfl
  | [_] => by simp [mergePairsStride]
  | _ :: _ :: rest => by
      simp only [mergePairsStride, withStrictNat_eq, List.length_cons]
      rw [mergePairsStride_length w rest]
      omega

lemma mergePairsStride_bound (w : ℕ) :
    ∀ (xs : List ℕ), (∀ z ∈ xs, z < 2 ^ w) → ∀ y ∈ mergePairsStride w xs, y < 2 ^ (w * 2)
  | [], _, _, hy => by simp [mergePairsStride] at hy
  | [x], hx, y, hy => by
      simp only [mergePairsStride, List.mem_singleton] at hy
      rw [hy]
      exact lt_of_lt_of_le (hx x (List.mem_singleton.mpr rfl))
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ w * 2))
  | x0 :: x1 :: rest, hx, y, hy => by
      simp only [mergePairsStride, withStrictNat_eq, List.mem_cons] at hy
      rcases hy with rfl | hy_rest
      · have h0 : x0 < 2 ^ w := hx x0 (by simp)
        have h1 : x1 < 2 ^ w := hx x1 (by simp)
        rw [Nat.shiftLeft_eq]
        have hpow : 2 ^ (w * 2) = 2 ^ w * 2 ^ w := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        nlinarith [Nat.zero_le x0, Nat.zero_le x1]
      · exact mergePairsStride_bound w rest (fun z hz => hx z (by simp [hz])) y hy_rest

lemma mergePairsStride_sum (w : ℕ) :
    ∀ (xs : List ℕ),
      (∑ i ∈ Finset.range (mergePairsStride w xs).length,
        (mergePairsStride w xs).getD i 0 * (2 ^ (w * 2)) ^ i) =
      ∑ i ∈ Finset.range xs.length, xs.getD i 0 * (2 ^ w) ^ i
  | [] => by simp [mergePairsStride]
  | [x] => by simp [mergePairsStride]
  | x0 :: x1 :: rest => by
      simp only [mergePairsStride, withStrictNat_eq, List.length_cons]
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, Nat.shiftLeft_eq]
      have ih := mergePairsStride_sum w rest
      have hpow_step : ∀ i : ℕ, (2 ^ (w * 2)) ^ (i + 1) = (2 ^ w) ^ 2 * (2 ^ (w * 2)) ^ i := by
        intro i
        have hw2 : 2 ^ (w * 2) = (2 ^ w) ^ 2 := by rw [← pow_mul]
        rw [pow_succ', hw2]
      have hlhs :
          (∑ i ∈ Finset.range (mergePairsStride w rest).length,
            (mergePairsStride w rest).getD i 0 * (2 ^ (w * 2)) ^ (i + 1)) =
          (2 ^ w) ^ 2 * ∑ i ∈ Finset.range (mergePairsStride w rest).length,
            (mergePairsStride w rest).getD i 0 * (2 ^ (w * 2)) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hpow_step i]; ring
      have hrhs :
          (∑ i ∈ Finset.range rest.length, rest.getD i 0 * (2 ^ w) ^ (i + 1 + 1)) =
          (2 ^ w) ^ 2 * ∑ i ∈ Finset.range rest.length, rest.getD i 0 * (2 ^ w) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', pow_succ']; ring
      rw [hlhs, ih, ← hrhs]
      ring

/-- **Soundness of `packSlotsTree`**:
Packs `vals` (`vals.length ≤ 2^fuel`, `∀ v ∈ vals, v < 2^w`) into `∑_{i < L} vals[i] * (2^w)^i`. -/
theorem packSlotsTree_eq_sum (w : ℕ) :
    ∀ (fuel : ℕ) (vals : List ℕ),
      vals.length ≤ 2 ^ fuel →
      (∀ v ∈ vals, v < 2 ^ w) →
      packSlotsTree w fuel vals =
        ∑ i ∈ Finset.range vals.length, vals.getD i 0 * (2 ^ w) ^ i
  | _, [], _, _ => by simp [packSlotsTree]
  | _, [x], _, _ => by simp [packSlotsTree]
  | 0, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, x0 :: x1 :: rest, hlen, hbd => by
      unfold packSlotsTree
      have hlen' : (mergePairsStride w (x0 :: x1 :: rest)).length ≤ 2 ^ fuel := by
        rw [mergePairsStride_length]
        rw [pow_succ] at hlen
        simp only [List.length_cons] at hlen ⊢
        omega
      have hbd' := mergePairsStride_bound w (x0 :: x1 :: rest) hbd
      rw [packSlotsTree_eq_sum (w * 2) fuel (mergePairsStride w (x0 :: x1 :: rest)) hlen' hbd']
      exact mergePairsStride_sum w (x0 :: x1 :: rest)

/-! ## 2. `O(depth)` Butterfly Stride Expansion (`mkExpandStrideSteps` / `applyStrideSteps`) -/

/-- Packed `2^k`-limb chunk at block `b` with inner limb stride `w₁`. -/
def strideChunk (w1 : ℕ) (a : ℕ → ℕ) (k b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 ^ k), a (b * 2 ^ k + j) * (2 ^ w1) ^ j

lemma strideChunk_lt (w1 : ℕ) (a : ℕ → ℕ) (k b : ℕ)
    (ha : ∀ j < 2 ^ k, a (b * 2 ^ k + j) < 2 ^ w1) :
    strideChunk w1 a k b < 2 ^ (2 ^ k * w1) := by
  unfold strideChunk
  exact sum_lt_pow_mul w1 (2 ^ k) (fun j => a (b * 2 ^ k + j)) ha

lemma strideChunk_succ (w1 : ℕ) (a : ℕ → ℕ) (d b : ℕ) :
    strideChunk w1 a (d + 1) b =
      strideChunk w1 a d (2 * b) + 2 ^ (2 ^ d * w1) * strideChunk w1 a d (2 * b + 1) := by
  unfold strideChunk
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
  rw [hpow, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : b * (2 ^ d + 2 ^ d) + j = 2 * b * 2 ^ d + j := by ring
    rw [hidx]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : b * (2 ^ d + 2 ^ d) + (2 ^ d + j) = (2 * b + 1) * 2 ^ d + j := by ring
    have hexp : 2 ^ (2 ^ d * w1) * (a ((2 * b + 1) * 2 ^ d + j) * (2 ^ w1) ^ j) =
        a ((2 * b + 1) * 2 ^ d + j) * (2 ^ w1) ^ (2 ^ d + j) := by
      have hp : 2 ^ (2 ^ d * w1) = (2 ^ w1) ^ (2 ^ d) := by rw [← pow_mul, mul_comm w1 (2 ^ d)]
      rw [pow_add, hp]
      ring
    rw [hidx, hexp]

/-- One butterfly step reduces block granularity `d + 1` to `d` when `0 < w₁ ≤ w₂`. -/
lemma butterfly_expand_one_step (depth w1 w2 d : ℕ)
    (hd : d < depth) (hdepth : depth ≤ 15) (hw1 : 0 < w1) (hw12 : w1 ≤ w2)
    (a : ℕ → ℕ) (ha : ∀ i < 2 ^ depth, a i < 2 ^ w1) :
    let numBlocks := 2 ^ (depth - 1 - d)
    let macroW := 2 ^ (d + 1) * w2
    let keepBits := 2 ^ d * w1
    let lShift := 2 ^ d * w2
    let comb := repLimbMask numBlocks macroW (2 ^ keepBits - 1)
    let u := ∑ b ∈ Finset.range numBlocks, strideChunk w1 a (d + 1) b * (2 ^ macroW) ^ b
    (u &&& comb) + (((u >>> keepBits) &&& comb) <<< lShift) =
      ∑ b ∈ Finset.range (2 ^ (depth - d)), strideChunk w1 a d b * (2 ^ lShift) ^ b := by
  intro numBlocks macroW keepBits lShift comb u
  have hw2 : 0 < w2 := lt_of_lt_of_le hw1 hw12
  have hmacro_pos : 0 < macroW := Nat.mul_pos (by positivity) hw2
  have hkeep_pos : 0 < keepBits := Nat.mul_pos (by positivity) hw1
  have h2keep_le_macro : 2 * keepBits ≤ macroW := by
    dsimp [keepBits, macroW]
    rw [pow_succ]
    have : 2 * (2 ^ d * w1) = (2 ^ d * 2) * w1 := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hw12
  have hkeep_le_macro : keepBits ≤ macroW := by omega
  have hnb_lt : numBlocks < 65536 := by
    dsimp [numBlocks]
    have : depth - 1 - d ≤ 15 := by omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) this) (by decide)
  have hmkeep_lt : 2 ^ keepBits - 1 < 2 ^ macroW :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) hkeep_le_macro)
  have hcomb_eq : comb = ∑ b ∈ Finset.range numBlocks, (2 ^ keepBits - 1) * (2 ^ macroW) ^ b :=
    repLimbMask_eq_sum numBlocks macroW (2 ^ keepBits - 1) hnb_lt hmkeep_lt
  have hbd_b : ∀ b < numBlocks, ∀ j < 2 ^ (d + 1), a (b * 2 ^ (d + 1) + j) < 2 ^ w1 := by
    intro b hb j hj
    apply ha
    have hmul : numBlocks * 2 ^ (d + 1) = 2 ^ depth := by
      dsimp [numBlocks]; rw [← pow_add]; congr 1; omega
    nlinarith
  have hchunk_lt_macro : ∀ b < numBlocks, strideChunk w1 a (d + 1) b < 2 ^ macroW := by
    intro b hb
    have hlt1 := strideChunk_lt w1 a (d + 1) b (hbd_b b hb)
    have hle_exp : 2 ^ (d + 1) * w1 ≤ macroW := Nat.mul_le_mul_left _ hw12
    exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) hle_exp)
  have hlo_b : ∀ b < numBlocks, strideChunk w1 a d (2 * b) < 2 ^ keepBits := by
    intro b hb
    refine strideChunk_lt w1 a d (2 * b) fun j hj => ?_
    have heq : 2 * b * 2 ^ d + j = b * 2 ^ (d + 1) + j := by rw [pow_succ]; ring
    rw [heq]; exact hbd_b b hb j (by rw [pow_succ]; omega)
  have hhi_b : ∀ b < numBlocks, strideChunk w1 a d (2 * b + 1) < 2 ^ keepBits := by
    intro b hb
    refine strideChunk_lt w1 a d (2 * b + 1) fun j hj => ?_
    have heq : (2 * b + 1) * 2 ^ d + j = b * 2 ^ (d + 1) + (2 ^ d + j) := by rw [pow_succ]; ring
    rw [heq]; exact hbd_b b hb (2 ^ d + j) (by rw [pow_succ]; omega)
  -- Low half `u &&& comb`:
  have h_and_lo : u &&& comb = ∑ b ∈ Finset.range numBlocks,
      strideChunk w1 a d (2 * b) * (2 ^ macroW) ^ b := by
    dsimp [u]
    rw [hcomb_eq, radix_and_eq macroW hmacro_pos numBlocks
      (fun b => strideChunk w1 a (d + 1) b) (fun _ => 2 ^ keepBits - 1)
      hchunk_lt_macro (fun _ _ => hmkeep_lt)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.mp hb
    rw [nat_and_two_pow_sub_one, strideChunk_succ]
    have hmod : (strideChunk w1 a d (2 * b) + 2 ^ keepBits * strideChunk w1 a d (2 * b + 1)) %
        2 ^ keepBits = strideChunk w1 a d (2 * b) := by
      rw [mul_comm (2 ^ keepBits), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (hlo_b b hb')]
    rw [hmod]
  -- High half `(u >>> keepBits) &&& comb` by `Nat.eq_of_testBit_eq`:
  have h_and_hi : (u >>> keepBits) &&& comb = ∑ b ∈ Finset.range numBlocks,
      strideChunk w1 a d (2 * b + 1) * (2 ^ macroW) ^ b := by
    apply Nat.eq_of_testBit_eq
    intro bitIdx
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hlt_tot : bitIdx < numBlocks * macroW
    · let b := bitIdx / macroW
      let r := bitIdx % macroW
      have hb_lt : b < numBlocks := (Nat.div_lt_iff_lt_mul hmacro_pos).mpr hlt_tot
      have hr_lt : r < macroW := Nat.mod_lt bitIdx hmacro_pos
      have hbit_eq : bitIdx = b * macroW + r := by
        dsimp [b, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod bitIdx macroW).symm
      rw [hbit_eq]
      have hcomb_bit : comb.testBit (b * macroW + r) = decide (r < keepBits) := by
        rw [hcomb_eq, sum_mul_pow_testBit macroW hmacro_pos numBlocks
          (fun _ => 2 ^ keepBits - 1) (fun _ _ => hmkeep_lt) b r hr_lt]
        simp only [hb_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
      have hrhs_bit : (∑ b' ∈ Finset.range numBlocks,
          strideChunk w1 a d (2 * b' + 1) * (2 ^ macroW) ^ b').testBit (b * macroW + r) =
          (strideChunk w1 a d (2 * b + 1)).testBit r := by
        rw [sum_mul_pow_testBit macroW hmacro_pos numBlocks
          (fun b' => strideChunk w1 a d (2 * b' + 1))
          (fun b' hb' => lt_of_lt_of_le (hhi_b b' hb')
            (Nat.pow_le_pow_right (by decide) hkeep_le_macro)) b r hr_lt]
        simp [hb_lt]
      rw [hcomb_bit, hrhs_bit]
      by_cases hr_keep : r < keepBits
      · simp only [hr_keep, decide_true, Bool.and_true]
        have hkr_lt : keepBits + r < macroW := by omega
        have hadd_eq : keepBits + (b * macroW + r) = b * macroW + (keepBits + r) := by ring
        rw [hadd_eq]
        dsimp [u]
        rw [sum_mul_pow_testBit macroW hmacro_pos numBlocks
          (fun b' => strideChunk w1 a (d + 1) b') hchunk_lt_macro b (keepBits + r) hkr_lt]
        simp only [hb_lt, ↓reduceIte, strideChunk_succ]
        -- Since `strideChunk w1 a d (2 * b) < 2 ^ keepBits`, adding it to `2^keepBits * hi` is `OR`:
        have h_or := (shiftLeft_or_eq_mul_add (strideChunk w1 a d (2 * b + 1)) keepBits
          (strideChunk w1 a d (2 * b)) (hlo_b b hb_lt)).symm
        rw [add_comm]
        change (2 ^ keepBits * strideChunk w1 a d (2 * b + 1) + strideChunk w1 a d (2 * b)).testBit
          (keepBits + r) = _
        rw [mul_comm (2 ^ keepBits), h_or, Nat.testBit_or,
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlo_b b hb_lt)
              (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))),
            Bool.or_false, Nat.shiftLeft_eq]
        have htb := mul_two_pow_testBit keepBits (strideChunk w1 a d (2 * b + 1)) 0
          (keepBits + r) (by positivity)
        simp only [Nat.add_zero] at htb
        rw [htb]
        simp
      · simp only [hr_keep, decide_false, Bool.and_false]
        have hge : keepBits ≤ r := not_lt.mp hr_keep
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hhi_b b hb_lt)
          (Nat.pow_le_pow_right (by decide) hge))).symm
    · have hge_tot : numBlocks * macroW ≤ bitIdx := not_lt.mp hlt_tot
      have hcomb_lt : comb < 2 ^ (numBlocks * macroW) := by
        rw [hcomb_eq]
        exact sum_lt_pow_mul macroW numBlocks _ (fun _ _ => hmkeep_lt)
      have hrhs_lt : (∑ b' ∈ Finset.range numBlocks,
          strideChunk w1 a d (2 * b' + 1) * (2 ^ macroW) ^ b') < 2 ^ (numBlocks * macroW) :=
        sum_lt_pow_mul macroW numBlocks _ (fun b' hb' =>
          lt_of_lt_of_le (hhi_b b' hb') (Nat.pow_le_pow_right (by decide) hkeep_le_macro))
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hcomb_lt (Nat.pow_le_pow_right (by decide) hge_tot)),
          Bool.and_false,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hrhs_lt (Nat.pow_le_pow_right (by decide) hge_tot))]
  rw [h_and_lo, h_and_hi, Nat.shiftLeft_eq, mul_comm _ (2 ^ lShift), Finset.mul_sum,
      ← Finset.sum_add_distrib]
  -- Re-index `∑_{b < numBlocks} (even + odd) = ∑_{b' < 2 * numBlocks} ...`:
  have h2nb : 2 ^ (depth - d) = 2 * numBlocks := by
    dsimp [numBlocks]
    have hsub : depth - d = (depth - 1 - d) + 1 := by omega
    rw [hsub, pow_succ]; ring
  rw [h2nb]
  have hpair : ∀ n : ℕ, (f : ℕ → ℕ) →
      (∑ b ∈ Finset.range (2 * n), f b) =
        ∑ b ∈ Finset.range n, (f (2 * b) + f (2 * b + 1)) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ihn =>
        have hmul : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
        rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, ihn, Finset.sum_range_succ]
        ring
  rw [hpair numBlocks (fun b' => strideChunk w1 a d b' * (2 ^ lShift) ^ b')]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmacro_eq : macroW = 2 * lShift := by
    dsimp [macroW, lShift]; rw [pow_succ]; ring
  rw [hmacro_eq]
  have hp1 : (2 ^ (2 * lShift)) ^ b = (2 ^ lShift) ^ (2 * b) := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hp2 : 2 ^ lShift * (strideChunk w1 a d (2 * b + 1) * (2 ^ (2 * lShift)) ^ b) =
      strideChunk w1 a d (2 * b + 1) * (2 ^ lShift) ^ (2 * b + 1) := by
    rw [hp1, pow_succ']; ring
  rw [hp2, hp1]

/-- **`O(depth)` Butterfly Stride Expansion Soundness**:
For `0 < w₁ ≤ w₂`, `depth ≤ 15`, and `∀ i < 2^depth, a i < 2^{w₁}`,
`applyStrideSteps (mkExpandStrideSteps depth w1 w2)` maps `∑_{i < 2^depth} a_i (2^{w₁})^i`
to `∑_{i < 2^depth} a_i (2^{w₂})^i`. -/
theorem applyStrideSteps_mkExpandStrideSteps_eq (depth w1 w2 : ℕ)
    (hdepth : depth ≤ 15) (hw1 : 0 < w1) (hw12 : w1 ≤ w2)
    (a : ℕ → ℕ) (ha : ∀ i < 2 ^ depth, a i < 2 ^ w1) :
    applyStrideSteps (mkExpandStrideSteps depth w1 w2)
      (∑ i ∈ Finset.range (2 ^ depth), a i * (2 ^ w1) ^ i) =
      ∑ i ∈ Finset.range (2 ^ depth), a i * (2 ^ w2) ^ i := by
  unfold mkExpandStrideSteps
  have hloop : ∀ (rem : ℕ), rem ≤ depth →
      applyStrideSteps (mkExpandStrideSteps.go depth w1 w2 rem)
        (∑ b ∈ Finset.range (2 ^ (depth - rem)),
          strideChunk w1 a rem b * (2 ^ (2 ^ rem * w2)) ^ b) =
        ∑ i ∈ Finset.range (2 ^ depth), a i * (2 ^ w2) ^ i := by
    intro rem
    induction rem with
    | zero =>
        intro _
        simp only [mkExpandStrideSteps.go, applyStrideSteps, Nat.sub_zero, pow_zero, one_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [strideChunk]
    | succ d ih =>
        intro hd_le
        have hd_lt : d < depth := Nat.lt_of_succ_le hd_le
        simp only [mkExpandStrideSteps.go, withStrictNat_eq, repLimbMaskStrict_eq,
          applyStrideSteps]
        have hsh_d : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
        have hsh_d1 : 1 <<< (d + 1) = 2 ^ (d + 1) := by simp [Nat.shiftLeft_eq]
        have hsh_nb : 1 <<< (depth - 1 - d) = 2 ^ (depth - 1 - d) := by simp [Nat.shiftLeft_eq]
        have hsh_kp : 1 <<< (2 ^ d * w1) = 2 ^ (2 ^ d * w1) := by simp [Nat.shiftLeft_eq]
        have hsub_eq : depth - (d + 1) = depth - 1 - d := by omega
        rw [hsh_d, hsh_d1, hsh_nb, hsh_kp, hsub_eq]
        rw [butterfly_expand_one_step depth w1 w2 d hd_lt hdepth hw1 hw12 a ha]
        exact ih (Nat.le_of_lt hd_lt)
  have hinit : (∑ i ∈ Finset.range (2 ^ depth), a i * (2 ^ w1) ^ i) =
      ∑ b ∈ Finset.range (2 ^ (depth - depth)),
        strideChunk w1 a depth b * (2 ^ (2 ^ depth * w2)) ^ b := by
    simp [strideChunk]
  rw [hinit]
  exact hloop depth (le_refl _)

/-! ## 3. Unsigned-Biased Modular Cauchy Polynomial Multiplication (`biasedRadixMul_limb_eq`) -/

/-- Exact radix-`(2^w)` polynomial multiplication identity over `ℤ`. -/
lemma sum_radix_mul_eq_cauchy (B : ℤ) (la lb : ℕ) (a b : ℕ → ℤ) (hla : 0 < la) (hlb : 0 < lb) :
    (∑ i ∈ Finset.range la, a i * B ^ i) * (∑ j ∈ Finset.range lb, b j * B ^ j) =
      ∑ k ∈ Finset.range (la + lb - 1),
        (∑ ij ∈ (Finset.range la ×ˢ Finset.range lb).filter (fun ij => ij.1 + ij.2 = k),
          a ij.1 * b ij.2) * B ^ k := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hpart : ∀ ij ∈ Finset.range la ×ˢ Finset.range lb,
      ij.1 + ij.2 ∈ Finset.range (la + lb - 1) := by
    intro ij hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : ij.1 + ij.2 = k := (Finset.mem_filter.mp hij).2
  rw [← hsum, pow_add]
  ring

/-- Extracting limb `k` of `∑_{i < L} d_i * (2^w)^i` when `0 ≤ d_i < 2^w`. -/
lemma natLimb_sum_pow_eq (w L : ℕ) (hw : 0 < w) (d : ℕ → ℕ)
    (hd : ∀ i < L, d i < 2 ^ w) (k : ℕ) (hk : k < L) :
    natLimb w (∑ i ∈ Finset.range L, d i * (2 ^ w) ^ i) k = d k := by
  apply Nat.eq_of_testBit_eq
  intro r
  unfold natLimb
  rw [Nat.testBit_mod_two_pow]
  by_cases hr : r < w
  · simp only [hr, decide_true, Bool.true_and]
    rw [Nat.testBit_div_two_pow, add_comm r (k * w),
        sum_mul_pow_testBit w hw L d hd k r hr]
    simp [hk]
  · simp only [hr, decide_false, Bool.false_and]
    have hge : w ≤ r := not_lt.mp hr
    exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (hd k hk) (Nat.pow_le_pow_right (by decide) hge))).symm

/-- **Modular Cauchy Polynomial Product Limb Extraction**:
If `pa ≡ ∑_{i < la} a_i (2^w)^i` and `pb ≡ ∑_{j < lb} b_j (2^w)^j (mod 2^(lc * w))`
(`lc = la + lb - 1`, `lc < 65536`, `biasBit + 1 ≤ w`) and every Cauchy coefficient
`c_k = ∑_{i+j=k} a_i b_j` satisfies `|c_k| ≤ 2^biasBit` with `-2^biasBit ≤ c_k < 2^w - 2^biasBit`,
then adding `repLimbMask lc w (2^biasBit)` modulo `2^(lc * w)` yields exact limb values
`2^biasBit + c_k` in every slot `k < lc`. -/
theorem biasedRadixMul_limb_eq (w biasBit la lb : ℕ)
    (hw : 0 < w) (hla : 0 < la) (hlb : 0 < lb)
    (hlc_lt : la + lb - 1 < 65536) (hbw : biasBit + 1 ≤ w)
    (pa pb : ℕ) (a b : ℕ → ℤ)
    (hpa : (((2 ^ ((la + lb - 1) * w) : ℕ) : ℤ)) ∣
      ((pa : ℤ) - ∑ i ∈ Finset.range la, a i * ((2 ^ w : ℕ) : ℤ) ^ i))
    (hpb : (((2 ^ ((la + lb - 1) * w) : ℕ) : ℤ)) ∣
      ((pb : ℤ) - ∑ j ∈ Finset.range lb, b j * ((2 ^ w : ℕ) : ℤ) ^ j))
    (hc_bd : ∀ k < la + lb - 1,
      |∑ ij ∈ (Finset.range la ×ˢ Finset.range lb).filter (fun ij => ij.1 + ij.2 = k),
        a ij.1 * b ij.2| < ((2 ^ biasBit : ℕ) : ℤ)) :
    let lc := la + lb - 1
    let maskC := 2 ^ (lc * w) - 1
    let prod := (pa * pb) &&& maskC
    let biasC := repLimbMask lc w (2 ^ biasBit)
    let uProd := (prod + biasC) &&& maskC
    ∀ k < lc,
      ((natLimb w uProd k : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)) =
        ∑ ij ∈ (Finset.range la ×ˢ Finset.range lb).filter (fun ij => ij.1 + ij.2 = k),
          a ij.1 * b ij.2 := by
  intro lc maskC prod biasC uProd k hk
  set M : ℕ := 2 ^ (lc * w)
  let c : ℕ → ℤ := fun m =>
    ∑ ij ∈ (Finset.range la ×ˢ Finset.range lb).filter (fun ij => ij.1 + ij.2 = m),
      a ij.1 * b ij.2
  let dNat : ℕ → ℕ := fun m => ((((2 ^ biasBit : ℕ) : ℤ) + c m)).toNat
  have hd_cast : ∀ m < lc, (dNat m : ℤ) = ((2 ^ biasBit : ℕ) : ℤ) + c m := by
    intro m hm
    dsimp [dNat]
    have hcm : -((2 ^ biasBit : ℕ) : ℤ) < c m := (abs_lt.mp (hc_bd m hm)).1
    push_cast at hcm ⊢
    exact Int.toNat_of_nonneg (by linarith)
  have hd_lt : ∀ m < lc, dNat m < 2 ^ w := by
    intro m hm
    have hcm := (abs_lt.mp (hc_bd m hm)).2
    have h2 : 2 * 2 ^ biasBit ≤ 2 ^ w := by
      have : 2 * 2 ^ biasBit = 2 ^ (biasBit + 1) := by rw [pow_succ]; ring
      rw [this]; exact Nat.pow_le_pow_right (by decide) hbw
    have hlt_z : (dNat m : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      rw [hd_cast m hm]
      have h2z : (2 : ℤ) * ((2 ^ biasBit : ℕ) : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast h2
      linarith
    exact_mod_cast hlt_z
  set targetNat : ℕ := ∑ m ∈ Finset.range lc, dNat m * (2 ^ w) ^ m
  have htarget_lt : targetNat < M := sum_lt_pow_mul w lc dNat hd_lt
  have hbias_lt : 2 ^ biasBit < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le (Nat.lt_succ_self _) hbw)
  have hbias_eq : biasC = ∑ m ∈ Finset.range lc, (2 ^ biasBit) * (2 ^ w) ^ m :=
    repLimbMask_eq_sum lc w (2 ^ biasBit) hlc_lt hbias_lt
  -- Show `(M : ℤ) ∣ ((uProd : ℤ) - (targetNat : ℤ))`:
  have huProd_mod : uProd = (pa * pb + biasC) % M := by
    dsimp [uProd, prod, maskC, M]
    rw [nat_and_two_pow_sub_one, nat_and_two_pow_sub_one, Nat.mod_add_mod]
  have huProd_lt : uProd < M := by
    rw [huProd_mod]; exact Nat.mod_lt _ (by positivity)
  have hdvd_prod : (M : ℤ) ∣
      (((pa * pb : ℕ) : ℤ) -
        (∑ i ∈ Finset.range la, a i * ((2 ^ w : ℕ) : ℤ) ^ i) *
          (∑ j ∈ Finset.range lb, b j * ((2 ^ w : ℕ) : ℤ) ^ j)) := by
    set Sa := ∑ i ∈ Finset.range la, a i * ((2 ^ w : ℕ) : ℤ) ^ i
    set Sb := ∑ j ∈ Finset.range lb, b j * ((2 ^ w : ℕ) : ℤ) ^ j
    have hid : ((pa * pb : ℕ) : ℤ) - Sa * Sb =
        ((pa : ℤ) - Sa) * (pb : ℤ) + Sa * ((pb : ℤ) - Sb) := by push_cast; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left hpa _) (dvd_mul_of_dvd_right hpb _)
  have htarget_z : (targetNat : ℤ) =
      (biasC : ℤ) +
        (∑ i ∈ Finset.range la, a i * ((2 ^ w : ℕ) : ℤ) ^ i) *
          (∑ j ∈ Finset.range lb, b j * ((2 ^ w : ℕ) : ℤ) ^ j) := by
    rw [sum_radix_mul_eq_cauchy ((2 ^ w : ℕ) : ℤ) la lb a b hla hlb]
    dsimp [targetNat]
    rw [hbias_eq, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hd_cast m (Finset.mem_range.mp hm)]
    dsimp [c]; rw [← pow_mul]; ring
  have hdvd_u : (M : ℤ) ∣ ((uProd : ℤ) - (targetNat : ℤ)) := by
    have hmod_dvd : (M : ℤ) ∣ (((pa * pb + biasC : ℕ) : ℤ) - (uProd : ℤ)) := by
      rw [huProd_mod]
      refine ⟨(((pa * pb + biasC) / M : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (pa * pb + biasC) M
      have hdiv_z : (M : ℤ) * (((pa * pb + biasC) / M : ℕ) : ℤ) +
          (((pa * pb + biasC) % M : ℕ) : ℤ) = ((pa * pb + biasC : ℕ) : ℤ) := by
        exact_mod_cast hdiv
      linarith
    have hcomb : ((uProd : ℤ) - (targetNat : ℤ)) =
        ((((pa * pb : ℕ) : ℤ) -
          (∑ i ∈ Finset.range la, a i * ((2 ^ w : ℕ) : ℤ) ^ i) *
            (∑ j ∈ Finset.range lb, b j * ((2 ^ w : ℕ) : ℤ) ^ j))) -
        (((pa * pb + biasC : ℕ) : ℤ) - (uProd : ℤ)) := by
      rw [htarget_z]; push_cast; ring
    rw [hcomb]
    exact dvd_sub hdvd_prod hmod_dvd
  -- Since `0 ≤ uProd < M` and `0 ≤ targetNat < M`, divisibility by `M` forces `uProd = targetNat`:
  have heq_nat : uProd = targetNat := by
    rcases hdvd_u with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : q ≤ -1 := by omega
        have : (M : ℤ) * q ≤ -(M : ℤ) := by nlinarith [ (by positivity : (0 : ℤ) < (M : ℤ)) ]
        have hu0 : (0 : ℤ) ≤ (uProd : ℤ) := Nat.cast_nonneg _
        have htM : (targetNat : ℤ) < (M : ℤ) := by exact_mod_cast htarget_lt
        linarith
      · have hge : 1 ≤ q := by omega
        have : (M : ℤ) ≤ (M : ℤ) * q := by nlinarith [ (by positivity : (0 : ℤ) < (M : ℤ)) ]
        have ht0 : (0 : ℤ) ≤ (targetNat : ℤ) := Nat.cast_nonneg _
        have huM : (uProd : ℤ) < (M : ℤ) := by exact_mod_cast huProd_lt
        linarith
    subst hq0
    have : (uProd : ℤ) = (targetNat : ℤ) := by linarith
    exact_mod_cast this
  rw [heq_nat, natLimb_sum_pow_eq w lc hw dNat hd_lt k hk, hd_cast k hk]
  ring

/-! ## 4. Parallel SWAR Shift-Floor and Shift-Round Extraction -/

/-- **Parallel SWAR Right-Shift Limb Extraction**:
When `u = ∑_{i < L} d_i (2^w)^i` with `d_i < 2^w` (`0 < sh < w`, `L < 65536`),
`((u >>> sh) &&& repLimbMask L w (2^(w - sh) - 1))` equals `∑_{i < L} (d_i / 2^sh) * (2^w)^i`. -/
theorem swarParallelShr_eq_sum (L w sh : ℕ)
    (hL : L < 65536) (hsh_lt : sh < w)
    (d : ℕ → ℕ) (hd : ∀ i < L, d i < 2 ^ w) :
    let keepMask := repLimbMask L w (2 ^ (w - sh) - 1)
    (((∑ i ∈ Finset.range L, d i * (2 ^ w) ^ i) >>> sh) &&& keepMask) =
      ∑ i ∈ Finset.range L, (d i / 2 ^ sh) * (2 ^ w) ^ i := by
  intro keepMask
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hsh_lt
  have hcap_lt : 2 ^ (w - sh) - 1 < 2 ^ w :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le w sh))
  have hkeep_eq : keepMask = ∑ i ∈ Finset.range L, (2 ^ (w - sh) - 1) * (2 ^ w) ^ i :=
    repLimbMask_eq_sum L w (2 ^ (w - sh) - 1) hL hcap_lt
  have hq_lt : ∀ i < L, d i / 2 ^ sh < 2 ^ (w - sh) := by
    intro i hi
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hpow : 2 ^ (w - sh) * 2 ^ sh = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hsh_lt)]
    rw [hpow]; exact hd i hi
  apply Nat.eq_of_testBit_eq
  intro bitIdx
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hlt_tot : bitIdx < L * w
  · let k := bitIdx / w
    let r := bitIdx % w
    have hk_lt : k < L := (Nat.div_lt_iff_lt_mul hw).mpr hlt_tot
    have hr_lt : r < w := Nat.mod_lt bitIdx hw
    have hbit_eq : bitIdx = k * w + r := by
      dsimp [k, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod bitIdx w).symm
    rw [hbit_eq]
    have hmask_bit : keepMask.testBit (k * w + r) = decide (r < w - sh) := by
      rw [hkeep_eq, sum_mul_pow_testBit w hw L _ (fun _ _ => hcap_lt) k r hr_lt]
      simp [hk_lt, Nat.testBit_two_pow_sub_one]
    have hrhs_bit : (∑ i ∈ Finset.range L, (d i / 2 ^ sh) * (2 ^ w) ^ i).testBit (k * w + r) =
        (d k / 2 ^ sh).testBit r := by
      rw [sum_mul_pow_testBit w hw L (fun i => d i / 2 ^ sh)
        (fun i hi => lt_of_lt_of_le (hq_lt i hi)
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le w sh))) k r hr_lt]
      simp [hk_lt]
    rw [hmask_bit, hrhs_bit]
    by_cases hr_sub : r < w - sh
    · simp only [hr_sub, decide_true, Bool.and_true]
      have hshr_lt : sh + r < w := by omega
      have hadd_eq : sh + (k * w + r) = k * w + (sh + r) := by ring
      rw [hadd_eq, sum_mul_pow_testBit w hw L d hd k (sh + r) hshr_lt]
      simp [hk_lt, Nat.testBit_div_two_pow, add_comm r sh]
    · simp only [hr_sub, decide_false, Bool.and_false]
      have hge : w - sh ≤ r := not_lt.mp hr_sub
      exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (hq_lt k hk_lt) (Nat.pow_le_pow_right (by decide) hge))).symm
  · have hge_tot : L * w ≤ bitIdx := not_lt.mp hlt_tot
    have hmask_lt : keepMask < 2 ^ (L * w) := by
      rw [hkeep_eq]; exact sum_lt_pow_mul w L _ (fun _ _ => hcap_lt)
    have hrhs_lt : (∑ i ∈ Finset.range L, (d i / 2 ^ sh) * (2 ^ w) ^ i) < 2 ^ (L * w) :=
      sum_lt_pow_mul w L _ (fun i hi =>
        lt_of_lt_of_le (hq_lt i hi) (Nat.pow_le_pow_right (by decide) (Nat.sub_le w sh)))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask_lt (Nat.pow_le_pow_right (by decide) hge_tot)),
        Bool.and_false,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hrhs_lt (Nat.pow_le_pow_right (by decide) hge_tot))]

end TruthMines.RealGrothendieckConstant
