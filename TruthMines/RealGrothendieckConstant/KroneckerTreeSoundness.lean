import TruthMines.RealGrothendieckConstant.KroneckerPackingSoundness
import TruthMines.RealGrothendieckConstant.OuterHermiteWitnessTables

/-!
# Soundness of Divide-and-Conquer Kronecker Trees, Two's-Complement Packing, and Guarded SWAR Sums

Formal soundness theorems for all remaining pure-kernel data-structure codecs in
`OuterHermiteWitnessTables.lean`, `HermiteTableCodec.lean`, and `HeadContractionEngine.lean`:
1. `unpackFixedUintTree_length`: exact output length of fixed-width binary-tree witness unpackers.
2. `sumSqPacked36_sound`: `sumSqPacked36 count packed = ∑_{i < count} (packed36Coeff packed i)^2`.
3. `quadTreeCoeff_buildQuadTreeFromPacked36`: direct `36`-bit-to-`SignedQuadTree` semantic lookup.
4. `repLimbMask_eq_sum` and `packIntListPow2_sub_dvd`: exact modular congruence of `O(L log L)`
   biased two's-complement list packing (`packTreeConsume`, `packIntListWithMasks`, `packIntListPow2`).
5. `swarSumAbs_sound`: exactness and complete carry-overflow immunity of `swarSumAbs` whenever
   `swarGuardOk spec u = true`.
-/

open scoped BigOperators

namespace TruthMines.RealGrothendieckConstant

/-! ## 1. Fixed-Width Witness Unpacker Length & Arithmetic Slice Helpers -/

lemma unpackFixedUintTree_length (limbBits : ℕ) :
    ∀ (d count u : ℕ) (tailAcc : List ℕ),
      count ≤ 2 ^ d →
      (unpackFixedUintTree limbBits d count u tailAcc).length = count + tailAcc.length
  | 0, count, u, tailAcc, hle => by
      have hc : count = 0 ∨ count = 1 := by omega
      rcases hc with rfl | rfl <;> simp [unpackFixedUintTree, Nat.add_comm]
  | d + 1, count, u, tailAcc, hle => by
      simp only [unpackFixedUintTree, strictWitnessNat_eq]
      have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      by_cases hc0 : count = 0
      · subst hc0; simp
      · have hb0 : (count == 0) = false := beq_false_of_ne hc0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        by_cases hle_half : count ≤ 1 <<< d
        · simp only [hle_half, ↓reduceIte]
          rw [hsh] at hle_half
          exact unpackFixedUintTree_length limbBits d count u tailAcc hle_half
        · simp only [hle_half, ↓reduceIte]
          rw [hsh] at hle_half ⊢
          have hrem : count - 2 ^ d ≤ 2 ^ d := by rw [pow_succ] at hle; omega
          have ih_hi := unpackFixedUintTree_length limbBits d (count - 2 ^ d)
            (u >>> (2 ^ d * limbBits)) tailAcc hrem
          have ih_lo := unpackFixedUintTree_length limbBits d (2 ^ d)
            (u &&& (1 <<< (2 ^ d * limbBits) - 1))
            (unpackFixedUintTree limbBits d (count - 2 ^ d) (u >>> (2 ^ d * limbBits)) tailAcc)
            (le_refl _)
          rw [ih_lo, ih_hi]
          omega

/-- Pure division/modulo slice invariance: masking modulo `A * (B * C)` does not alter `(u / A) % B`. -/
lemma mod_mul_div_mod (u A B C : ℕ) (hA : 0 < A) :
    ((u % (A * (B * C))) / A) % B = (u / A) % B := by
  by_cases hBC : B * C = 0
  · rcases mul_eq_zero.mp hBC with rfl | rfl <;> simp
  · have hBC_pos : 0 < B * C := Nat.pos_of_ne_zero hBC
    have hdiv := (Nat.div_add_mod u (A * (B * C))).symm
    have hrew : A * (B * C) * (u / (A * (B * C))) + u % (A * (B * C)) =
        u % (A * (B * C)) + A * ((B * C) * (u / (A * (B * C)))) := by ring
    have hu_div : u / A =
        (u % (A * (B * C))) / A + (B * C) * (u / (A * (B * C))) := by
      conv_lhs => rw [hdiv, hrew]
      exact Nat.add_mul_div_left _ _ hA
    rw [hu_div]
    have hmulB : (u % (A * (B * C))) / A + (B * C) * (u / (A * (B * C))) =
        (u % (A * (B * C))) / A + B * (C * (u / (A * (B * C)))) := by ring
    rw [hmulB, Nat.add_mul_mod_self_left]

lemma packed36Coeff_shiftRight (u k idx : ℕ) :
    packed36Coeff (u >>> (k * 36)) idx = packed36Coeff u (k + idx) := by
  unfold packed36Coeff
  have hsh : (u >>> (k * 36)) >>> (36 * idx) = u >>> (36 * (k + idx)) := by
    rw [nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add]
    have hm : k * 36 + 36 * idx = 36 * (k + idx) := by ring
    rw [hm]
  rw [hsh]

lemma packed36Coeff_and_mask (u k idx : ℕ) (hidx : idx < k) :
    packed36Coeff (u &&& (1 <<< (k * 36) - 1)) idx = packed36Coeff u idx := by
  unfold packed36Coeff
  have hm1 : 1 <<< (k * 36) - 1 = 2 ^ (k * 36) - 1 := by simp [Nat.shiftLeft_eq]
  have hm36 : 1 <<< 36 - 1 = 2 ^ 36 - 1 := by simp [Nat.shiftLeft_eq]
  rw [hm1, hm36, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one,
      nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow]
  have hsplit : k * 36 = 36 * idx + (36 + 36 * (k - 1 - idx)) := by omega
  rw [hsplit, pow_add, pow_add]
  rw [mod_mul_div_mod u (2 ^ (36 * idx)) (2 ^ 36) (2 ^ (36 * (k - 1 - idx))) (by positivity)]

/-! ## 2. Soundness of `sumSqPacked36` and `buildQuadTreeFromPacked36` -/

lemma sumSqPacked36Aux_sound :
    ∀ (d count packed : ℕ),
      count ≤ 2 ^ d →
      ((sumSqPacked36Aux (1 <<< 36 - 1) d count packed : ℕ) : ℤ) =
        ∑ idx ∈ Finset.range count, (packed36Coeff packed idx) ^ 2
  | 0, count, packed, hle => by
      have hc : count = 0 ∨ count = 1 := by omega
      rcases hc with rfl | rfl
      · simp [sumSqPacked36Aux]
      · simp only [sumSqPacked36Aux, Finset.sum_range_one]
        have hd := decodeSlot36_sound (packed &&& (1 <<< 36 - 1))
        have hsq : (((decodeSlot36 (packed &&& (1 <<< 36 - 1))).2 : ℤ)) ^ 2 =
            (evalSignedLit (decodeSlot36 (packed &&& (1 <<< 36 - 1))).1
              (decodeSlot36 (packed &&& (1 <<< 36 - 1))).2) ^ 2 := by
          unfold evalSignedLit
          cases (decodeSlot36 (packed &&& (1 <<< 36 - 1))).1 <;> simp
        change (((decodeSlot36 (packed &&& (1 <<< 36 - 1))).2 *
          (decodeSlot36 (packed &&& (1 <<< 36 - 1))).2 : ℕ) : ℤ) = _
        rw [Nat.cast_mul, ← sq, hsq, hd]
        simp [packed36Coeff]
  | d + 1, count, packed, hle => by
      simp only [sumSqPacked36Aux]
      have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      by_cases hc0 : count = 0
      · subst hc0; simp
      · have hb0 : (count == 0) = false := beq_false_of_ne hc0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        by_cases hle_half : count ≤ 1 <<< d
        · simp only [hle_half, ↓reduceIte]
          rw [hsh] at hle_half
          exact sumSqPacked36Aux_sound d count packed hle_half
        · simp only [hle_half, ↓reduceIte, Nat.cast_add]
          rw [hsh] at hle_half ⊢
          have hrem : count - 2 ^ d ≤ 2 ^ d := by rw [pow_succ] at hle; omega
          rw [sumSqPacked36Aux_sound d (2 ^ d) _ (le_refl _),
              sumSqPacked36Aux_sound d (count - 2 ^ d) _ hrem]
          have hcnt : count = 2 ^ d + (count - 2 ^ d) := by omega
          conv_rhs => rw [hcnt, Finset.sum_range_add]
          congr 1
          · refine Finset.sum_congr rfl fun idx hidx => ?_
            rw [packed36Coeff_and_mask packed (2 ^ d) idx (Finset.mem_range.mp hidx)]
          · refine Finset.sum_congr rfl fun idx _ => ?_
            rw [packed36Coeff_shiftRight packed (2 ^ d) idx]

theorem sumSqPacked36_sound (count packed : ℕ) (hle : count ≤ 2048) :
    ((sumSqPacked36 count packed : ℕ) : ℤ) =
      ∑ idx ∈ Finset.range count, (packed36Coeff packed idx) ^ 2 :=
  sumSqPacked36Aux_sound 11 count packed (by simpa using hle)

lemma isZeroQuadTree_quadTreeCoeff :
    ∀ (d : ℕ) (t : SignedQuadTree) (idx : ℕ),
      isZeroQuadTree t = true → quadTreeCoeff d t idx = 0
  | 0, .zero, _, _ => rfl
  | _ + 1, .zero, _, _ => rfl
  | _, .quad _ _ _ _ _ _ _ _, _, h => by simp [isZeroQuadTree] at h
  | _, .node _ _ _, _, h => by simp [isZeroQuadTree] at h

theorem quadTreeCoeff_buildQuadTreeFromPacked36 (w totalSlots : ℕ) (htot : 4 ∣ totalSlots) :
    ∀ (d startSlot u idx : ℕ),
      4 ∣ startSlot →
      idx < 4 * 2 ^ d →
      quadTreeCoeff d (buildQuadTreeFromPacked36 totalSlots (mkPack36TreeSpec w d) startSlot u) idx =
        if startSlot + idx < totalSlots then packed36Coeff u idx else 0
  | 0, startSlot, u, idx, hstart, hidx => by
      simp only [mkPack36TreeSpec, buildQuadTreeFromPacked36]
      by_cases hge : startSlot ≥ totalSlots
      · have hnot : ¬ (startSlot + idx < totalSlots) := by omega
        simp [hge, hnot, quadTreeCoeff]
      · have hlt_all : startSlot + idx < totalSlots := by omega
        simp only [hge, ↓reduceIte, hlt_all]
        set z4 := 1 <<< 35 ||| 1 <<< 35 <<< 36 ||| 1 <<< 35 <<< 72 ||| 1 <<< 35 <<< 108
        set m36 := 1 <<< 36 - 1
        have h0 : evalSignedLit (decodeSlot36 (u &&& m36)).1 (decodeSlot36 (u &&& m36)).2 =
            packed36Coeff u 0 := by
          rw [decodeSlot36_sound]; simp [packed36Coeff, m36]
        have h1 : evalSignedLit (decodeSlot36 ((u >>> 36) &&& m36)).1
            (decodeSlot36 ((u >>> 36) &&& m36)).2 = packed36Coeff u 1 := by
          rw [decodeSlot36_sound]; simp [packed36Coeff, m36]
        have h2 : evalSignedLit (decodeSlot36 (((u >>> 36) >>> 36) &&& m36)).1
            (decodeSlot36 (((u >>> 36) >>> 36) &&& m36)).2 = packed36Coeff u 2 := by
          rw [decodeSlot36_sound]
          have hsh2 : (u >>> 36) >>> 36 = u >>> 72 := (Nat.shiftRight_add u 36 36).symm
          rw [hsh2]; simp [packed36Coeff, m36]
        have h3 : evalSignedLit (decodeSlot36 ((((u >>> 36) >>> 36) >>> 36) &&& m36)).1
            (decodeSlot36 ((((u >>> 36) >>> 36) >>> 36) &&& m36)).2 = packed36Coeff u 3 := by
          rw [decodeSlot36_sound]
          have hsh3 : ((u >>> 36) >>> 36) >>> 36 = u >>> 108 := by
            rw [← Nat.shiftRight_add, ← Nat.shiftRight_add]
          rw [hsh3]; simp [packed36Coeff, m36]
        split_ifs with huz ha0
        · have hu_eq : u = z4 := eq_of_beq huz
          simp only [quadTreeCoeff, hu_eq]
          have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> decide
        · simp only [quadTreeCoeff]
          simp only [Bool.and_eq_true, beq_iff_eq] at ha0
          rcases ha0 with ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩
          have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · rw [← h0, z0]; simp [evalSignedLit]
          · rw [← h1, z1]; simp [evalSignedLit]
          · rw [← h2, z2]; simp [evalSignedLit]
          · rw [← h3, z3]; simp [evalSignedLit]
        · simp only [quadTreeCoeff]
          have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact h2
          · exact h3
  | d + 1, startSlot, u, idx, hstart, hidx => by
      simp only [mkPack36TreeSpec, buildQuadTreeFromPacked36]
      have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      by_cases hge : startSlot ≥ totalSlots
      · have hnot : ¬ (startSlot + idx < totalSlots) := by omega
        simp [hge, hnot, quadTreeCoeff]
      · simp only [hge, ↓reduceIte]
        set lo := buildQuadTreeFromPacked36 totalSlots (mkPack36TreeSpec w d) startSlot
          (u &&& (1 <<< (4 * 1 <<< d * 36) - 1))
        set hi := buildQuadTreeFromPacked36 totalSlots (mkPack36TreeSpec w d)
          (startSlot + 4 * 1 <<< d) (u >>> (4 * 1 <<< d * 36))
        have hdvd_half : 4 ∣ 4 * 1 <<< d := ⟨1 <<< d, rfl⟩
        have ih_lo : ∀ i < 4 * 2 ^ d,
            quadTreeCoeff d lo i =
              if startSlot + i < totalSlots then packed36Coeff u i else 0 := by
          intro i hi_lt
          rw [quadTreeCoeff_buildQuadTreeFromPacked36 w totalSlots htot d startSlot _ i hstart hi_lt]
          rw [hsh]
          rw [packed36Coeff_and_mask u (4 * 2 ^ d) i hi_lt]
        have ih_hi : ∀ i < 4 * 2 ^ d,
            quadTreeCoeff d hi i =
              if startSlot + 4 * 2 ^ d + i < totalSlots then
                packed36Coeff u (4 * 2 ^ d + i)
              else 0 := by
          intro i hi_lt
          have hst2 : 4 ∣ startSlot + 4 * 1 <<< d := Nat.dvd_add hstart hdvd_half
          have h := quadTreeCoeff_buildQuadTreeFromPacked36 w totalSlots htot d
            (startSlot + 4 * 1 <<< d) (u >>> (4 * 1 <<< d * 36)) i hst2 hi_lt
          dsimp only [hi]
          rw [h, hsh, packed36Coeff_shiftRight u (4 * 2 ^ d) i]
        by_cases hz : (isZeroQuadTree lo && isZeroQuadTree hi) = true
        · simp only [hz, ↓reduceIte, quadTreeCoeff]
          simp only [Bool.and_eq_true] at hz
          by_cases hlt_half : idx < 4 * 2 ^ d
          · have h0 := isZeroQuadTree_quadTreeCoeff d lo idx hz.1
            rw [ih_lo idx hlt_half] at h0
            exact h0.symm
          · have hrem_lt : idx - 4 * 2 ^ d < 4 * 2 ^ d := by rw [pow_succ] at hidx; omega
            have h0 := isZeroQuadTree_quadTreeCoeff d hi (idx - 4 * 2 ^ d) hz.2
            rw [ih_hi (idx - 4 * 2 ^ d) hrem_lt] at h0
            have hadd1 : 4 * 2 ^ d + (idx - 4 * 2 ^ d) = idx := by omega
            have hadd2 : startSlot + 4 * 2 ^ d + (idx - 4 * 2 ^ d) = startSlot + idx := by omega
            rw [hadd1, hadd2] at h0
            exact h0.symm
        · simp only [hz, Bool.false_eq_true, ↓reduceIte, quadTreeCoeff, hsh]
          by_cases hlt_half : idx < 4 * 2 ^ d
          · simp only [hlt_half, ↓reduceIte]
            exact ih_lo idx hlt_half
          · simp only [hlt_half, ↓reduceIte]
            have hrem_lt : idx - 4 * 2 ^ d < 4 * 2 ^ d := by rw [pow_succ] at hidx; omega
            rw [ih_hi (idx - 4 * 2 ^ d) hrem_lt]
            have hadd1 : 4 * 2 ^ d + (idx - 4 * 2 ^ d) = idx := by omega
            have hadd2 : startSlot + 4 * 2 ^ d + (idx - 4 * 2 ^ d) = startSlot + idx := by omega
            rw [hadd1, hadd2]

/-! ## 3. Bitwise Radix Decomposition, `repLimbMask`, `packIntListPow2`, and `swarSumAbs` -/

lemma mul_two_pow_testBit :
    ∀ (s b a i : ℕ), a < 2 ^ s →
      (b * 2 ^ s + a).testBit i = (if i < s then a.testBit i else b.testBit (i - s))
  | 0, b, a, i, ha => by
      have ha0 : a = 0 := by simpa using ha
      subst ha0; simp
  | s + 1, b, a, 0, _ => by
      have h2 : b * 2 ^ (s + 1) + a = a + 2 * (b * 2 ^ s) := by ring
      rw [h2, Nat.testBit_zero, Nat.add_mul_mod_self_left, ← Nat.testBit_zero]
      simp
  | s + 1, b, a, i + 1, ha => by
      have hdiv : (b * 2 ^ (s + 1) + a) / 2 = b * 2 ^ s + a / 2 := by
        have h2 : b * 2 ^ (s + 1) + a = a + 2 * (b * 2 ^ s) := by ring
        rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]
      rw [Nat.testBit_succ, hdiv, Nat.testBit_succ]
      have ha2 : a / 2 < 2 ^ s := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using ha)
      rw [mul_two_pow_testBit s b (a / 2) i ha2]
      by_cases hi : i < s
      · have hi1 : i + 1 < s + 1 := Nat.succ_lt_succ hi
        simp [hi, hi1]
      · have hi1 : ¬ i + 1 < s + 1 := fun h => hi (Nat.lt_of_succ_lt_succ h)
        have hsub : i + 1 - (s + 1) = i - s := Nat.succ_sub_succ i s
        simp [hi, hi1, hsub]

lemma shiftLeft_or_eq_mul_add (b s a : ℕ) (ha : a < 2 ^ s) :
    (b <<< s) ||| a = b * 2 ^ s + a := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, mul_two_pow_testBit s b a i ha]
  have hb0 := mul_two_pow_testBit s b 0 i (by positivity)
  simp only [Nat.add_zero, Nat.zero_testBit] at hb0
  rw [hb0]
  by_cases hi : i < s
  · simp [hi]
  · have hge : s ≤ i := Nat.le_of_not_lt hi
    have halt : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge)
    have hfa : a.testBit i = false := Nat.testBit_lt_two_pow halt
    simp [hi, hfa]

lemma geom_sum_lt_pow (B : ℕ) (hB : 1 ≤ B) (v : ℕ) (hv : v < B) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, v * B ^ i) < B ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, pow_succ]
      have ih := geom_sum_lt_pow B hB v hv n
      have h1 : v + 1 ≤ B := hv
      nlinarith [Nat.one_le_pow n B hB]

lemma repLimbMaskAux_eq_sum :
    ∀ (fuel n stepW cur : ℕ),
      n < 2 ^ fuel →
      cur < 2 ^ stepW →
      repLimbMaskAux fuel n stepW cur =
        ∑ i ∈ Finset.range n, cur * (2 ^ stepW) ^ i
  | 0, n, _, _, hn, _ => by
      have hn0 : n = 0 := by simpa using hn
      subst hn0; simp [repLimbMaskAux]
  | fuel + 1, n, stepW, cur, hn, hcur => by
      simp only [repLimbMaskAux]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hb0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        have hcur2_eq : (cur <<< stepW) ||| cur = cur * 2 ^ stepW + cur :=
          shiftLeft_or_eq_mul_add cur stepW cur hcur
        have hcur2_lt : cur * 2 ^ stepW + cur < 2 ^ (stepW * 2) := by
          have hpow2 : 2 ^ (stepW * 2) = 2 ^ stepW * 2 ^ stepW := by
            rw [Nat.mul_two, pow_add]
          rw [hpow2]
          nlinarith
        have hn_half : n >>> 1 < 2 ^ fuel := by
          rw [nat_shiftRight_eq_div_pow, pow_one]
          exact Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn)
        rw [hcur2_eq]
        have ih := repLimbMaskAux_eq_sum fuel (n >>> 1) (stepW * 2)
          (cur * 2 ^ stepW + cur) hn_half hcur2_lt
        rw [ih]
        rw [nat_shiftRight_eq_div_pow, pow_one]
        have hpair : ∀ m : ℕ,
            (∑ i ∈ Finset.range m, (cur * 2 ^ stepW + cur) * (2 ^ (stepW * 2)) ^ i) =
              ∑ j ∈ Finset.range (2 * m), cur * (2 ^ stepW) ^ j := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              have h2m : 2 * (m + 1) = 2 * m + 2 := by ring
              rw [Finset.sum_range_succ, ihm, h2m, Finset.sum_range_add,
                  Finset.sum_range_succ, Finset.sum_range_one]
              have hp1 : (2 ^ (stepW * 2)) ^ m = (2 ^ stepW) ^ (2 * m) := by
                rw [← pow_mul, ← pow_mul]; congr 1; ring
              rw [hp1, add_zero, pow_succ]
              ring
        rw [hpair (n / 2)]
        have hbit : n &&& 1 = n % 2 := nat_and_two_pow_sub_one n 1
        rw [hbit]
        by_cases hodd : n % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte]
          rw [shiftLeft_or_eq_mul_add _ stepW cur hcur]
          have hn_decomp : n = 2 * (n / 2) + 1 := by omega
          conv_rhs => rw [hn_decomp, add_comm (2 * (n / 2)) 1, Finset.sum_range_add,
            Finset.sum_range_one, pow_zero, mul_one]
          rw [Finset.sum_mul]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add, pow_one]
          ring
        · have hev : n % 2 = 0 := by omega
          have hbf : (n % 2 == 1) = false := by rw [hev]; decide
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          have hn_decomp : n = 2 * (n / 2) := by omega
          conv_rhs => rw [hn_decomp]

theorem repLimbMask_eq_sum (count w val : ℕ) (hcnt : count < 65536) (hval : val < 2 ^ w) :
    repLimbMask count w val = ∑ i ∈ Finset.range count, val * (2 ^ w) ^ i :=
  repLimbMaskAux_eq_sum 16 count w val (by simpa using hcnt) hval

lemma evalRadixInt_append (base : ℤ) :
    ∀ (xs ys : List ℤ),
      evalRadixInt base (xs ++ ys) =
        evalRadixInt base xs + base ^ xs.length * evalRadixInt base ys
  | [], ys => by simp [evalRadixInt]
  | x :: xs, ys => by
      simp only [List.cons_append, evalRadixInt, List.length_cons, pow_succ']
      rw [evalRadixInt_append base xs ys]
      ring

lemma evalRadixInt_add_const (base c : ℤ) :
    ∀ (xs : List ℤ),
      evalRadixInt base (xs.map (fun x => c + x)) =
        (∑ i ∈ Finset.range xs.length, c * base ^ i) + evalRadixInt base xs
  | [] => by simp [evalRadixInt]
  | x :: xs => by
      simp only [List.map_cons, evalRadixInt, List.length_cons]
      rw [evalRadixInt_add_const base c xs]
      have hsum : (∑ i ∈ Finset.range (xs.length + 1), c * base ^ i) =
          c + base * ∑ i ∈ Finset.range xs.length, c * base ^ i := by
        rw [add_comm xs.length 1, Finset.sum_range_add, Finset.sum_range_one, pow_zero,
            mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add, pow_one]; ring
      rw [hsum]; ring

lemma packTreeConsume_sound (w biasVal : ℕ) :
    ∀ (d : ℕ) (vals : List ℤ),
      (∀ x ∈ vals, -(biasVal : ℤ) ≤ x) →
      let res := packTreeConsume w biasVal d vals
      vals = vals.take res.2.1 ++ res.2.2 ∧
      (res.2.2 = [] → res.2.1 = vals.length) ∧
      (vals.length ≤ 2 ^ d → res.2.2 = []) ∧
      (res.1 : ℤ) = evalRadixInt ((2 ^ w : ℕ) : ℤ) ((vals.take res.2.1).map (fun x => (biasVal : ℤ) + x))
  | _, [], _ => by simp [packTreeConsume, evalRadixInt]
  | 0, x :: rest, hbd => by
      have hx : -(biasVal : ℤ) ≤ x := hbd x List.mem_cons_self
      dsimp only [packTreeConsume]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro hr; simp [hr]
      · intro hlen
        have h0 : rest.length = 0 := by simp only [List.length_cons, pow_zero] at hlen; omega
        exact List.eq_nil_of_length_eq_zero h0
      · simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
          evalRadixInt, mul_zero, add_zero]
        split_ifs with hnn
        · rw [Nat.cast_add, Int.toNat_of_nonneg hnn]
        · have hneg_nn : 0 ≤ -x := by omega
          have hle_b : (-x).toNat ≤ biasVal := by
            have : ((-x).toNat : ℤ) = -x := Int.toNat_of_nonneg hneg_nn
            omega
          rw [Nat.cast_sub hle_b, Int.toNat_of_nonneg hneg_nn]; ring
  | d + 1, x :: xs, hbd => by
      set vals := x :: xs
      obtain ⟨hsplit1, hnil1, hle1, heval1⟩ := packTreeConsume_sound w biasVal d vals hbd
      set r1 := packTreeConsume w biasVal d vals
      change (let res := if r1.2.2.isEmpty then (r1.1, r1.2.1, [])
              else let r2 := packTreeConsume w biasVal d r1.2.2
                (r1.1 + (r2.1 <<< (r1.2.1 * w)), r1.2.1 + r2.2.1, r2.2.2)
              vals = vals.take res.2.1 ++ res.2.2 ∧
              (res.2.2 = [] → res.2.1 = vals.length) ∧
              (vals.length ≤ 2 ^ (d + 1) → res.2.2 = []) ∧
              (res.1 : ℤ) = evalRadixInt ((2 ^ w : ℕ) : ℤ)
                ((vals.take res.2.1).map (fun y => (biasVal : ℤ) + y)))
      split_ifs with hemp
      · have hr1_nil : r1.2.2 = [] := List.isEmpty_iff.mp hemp
        refine ⟨by simpa [hr1_nil] using hsplit1, fun _ => hnil1 hr1_nil, fun _ => rfl, heval1⟩
      ·
        dsimp only
        have hr1_ne : r1.2.2 ≠ [] := fun h => by simp [h] at hemp
        have hc1_eq : r1.2.1 = 2 ^ d := by
          have hc_eq : ∀ (dd : ℕ) (vs : List ℤ),
              (packTreeConsume w biasVal dd vs).2.2 ≠ [] →
              (packTreeConsume w biasVal dd vs).2.1 = 2 ^ dd := by
            intro dd
            induction dd with
            | zero =>
                intro vs hne0
                cases vs with
                | nil => simp [packTreeConsume] at hne0
                | cons v vr => simp [packTreeConsume]
            | succ dd ihd =>
                intro vs hne_s
                cases vs with
                | nil => simp [packTreeConsume] at hne_s
                | cons v vr =>
                    simp only [packTreeConsume] at hne_s ⊢
                    set sub1 := packTreeConsume w biasVal dd (v :: vr)
                    by_cases he_sub : sub1.2.2.isEmpty = true
                    · simp [he_sub] at hne_s
                    · simp only [he_sub, Bool.false_eq_true, ↓reduceIte] at hne_s ⊢
                      have hsub1_ne : sub1.2.2 ≠ [] := fun h => by simp [h] at he_sub
                      rw [ihd (v :: vr) hsub1_ne, ihd sub1.2.2 hne_s, pow_succ]
                      ring
          exact hc_eq d vals hr1_ne
        have hbd2 : ∀ y ∈ r1.2.2, -(biasVal : ℤ) ≤ y := by
          intro y hy
          apply hbd y
          rw [hsplit1]
          exact List.mem_append_right _ hy
        obtain ⟨hsplit2, hnil2, hle2, heval2⟩ := packTreeConsume_sound w biasVal d r1.2.2 hbd2
        set r2 := packTreeConsume w biasVal d r1.2.2
        have hlen_le1 : r1.2.1 ≤ vals.length := by
          by_contra hgt
          have hgt2 : vals.length ≤ 2 ^ d := by omega
          exact hr1_ne (hle1 hgt2)
        have hlen_take1 : (vals.take r1.2.1).length = r1.2.1 := List.length_take_of_le hlen_le1
        have htake_add : vals.take (r1.2.1 + r2.2.1) = vals.take r1.2.1 ++ r1.2.2.take r2.2.1 := by
          conv_lhs => rw [hsplit1]
          rw [List.take_append, hlen_take1, Nat.add_sub_cancel_left,
              List.take_of_length_le (by rw [hlen_take1]; omega)]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [htake_add, List.append_assoc, ← hsplit2, ← hsplit1]
        · intro hr2_nil
          have hc2 := hnil2 hr2_nil
          have hlen_all := congrArg List.length hsplit1
          rw [List.length_append, hlen_take1] at hlen_all
          omega
        · intro hlen_le
          apply hle2
          have hlen_all := congrArg List.length hsplit1
          rw [List.length_append, hlen_take1, hc1_eq] at hlen_all
          rw [pow_succ] at hlen_le
          omega
        · rw [Nat.cast_add, Nat.shiftLeft_eq, Nat.cast_mul]
          have hpow_cast : ((2 ^ (r1.2.1 * w) : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) ^ r1.2.1 := by
            rw [mul_comm r1.2.1 w, pow_mul, Nat.cast_pow]
          rw [hpow_cast, heval1, heval2, htake_add, List.map_append, evalRadixInt_append,
              List.length_map, hlen_take1]
          ring

theorem packIntListWithMasks_sub_dvd (w biasVal : ℕ) (hbw : biasVal < 2 ^ w)
    (vals : List ℤ) (hlen : vals.length ≤ 2048) (hbd : ∀ x ∈ vals, -(biasVal : ℤ) ≤ x) :
    let k := vals.length
    let modK := 1 <<< (k * w)
    let maskK := modK - 1
    let biasK := repLimbMask k w biasVal
    ((2 ^ w : ℕ) : ℤ) ^ k ∣
      ((packIntListWithMasks w biasVal modK maskK biasK vals : ℤ) -
        evalRadixInt ((2 ^ w : ℕ) : ℤ) vals) := by
  dsimp only
  unfold packIntListWithMasks
  by_cases hemp : vals.isEmpty = true
  · have hnil : vals = [] := List.isEmpty_iff.mp hemp
    subst hnil; simp [evalRadixInt]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hnil, hle, heval⟩ := packTreeConsume_sound w biasVal 11 vals hbd
    set res := packTreeConsume w biasVal 11 vals
    have hres_nil : res.2.2 = [] := hle (by simpa using hlen)
    have hc_eq : res.2.1 = vals.length := hnil hres_nil
    have htake_all : vals.take res.2.1 = vals := by rw [hc_eq, List.take_length]
    rw [htake_all] at heval
    rw [evalRadixInt_add_const] at heval
    have hmod_eq : 1 <<< (vals.length * w) = 2 ^ (vals.length * w) := by simp [Nat.shiftLeft_eq]
    rw [hmod_eq, nat_and_two_pow_sub_one]
    have hcnt65 : vals.length < 65536 := by omega
    have hbias_eq := repLimbMask_eq_sum vals.length w biasVal hcnt65 hbw
    have hbias_lt : repLimbMask vals.length w biasVal < 2 ^ (vals.length * w) := by
      rw [hbias_eq, mul_comm vals.length w, pow_mul]
      exact geom_sum_lt_pow (2 ^ w) Nat.one_le_two_pow biasVal hbw vals.length
    have hsub_le : repLimbMask vals.length w biasVal ≤ res.1 + 2 ^ (vals.length * w) := by omega
    set S := res.1 + 2 ^ (vals.length * w) - repLimbMask vals.length w biasVal
    have hmod_dvd : ((2 ^ (vals.length * w) : ℕ) : ℤ) ∣ ((S % 2 ^ (vals.length * w) : ℕ) : ℤ) - (S : ℤ) := by
      refine ⟨-(((S / 2 ^ (vals.length * w) : ℕ) : ℤ)), ?_⟩
      have hdiv := Nat.div_add_mod S (2 ^ (vals.length * w))
      have hdiv_z : ((2 ^ (vals.length * w) : ℕ) : ℤ) * ((S / 2 ^ (vals.length * w) : ℕ) : ℤ) +
          ((S % 2 ^ (vals.length * w) : ℕ) : ℤ) = (S : ℤ) := by exact_mod_cast hdiv
      linarith
    have hS_eq : (S : ℤ) - evalRadixInt ((2 ^ w : ℕ) : ℤ) vals = ((2 ^ (vals.length * w) : ℕ) : ℤ) := by
      dsimp [S]
      rw [Nat.cast_sub hsub_le, Nat.cast_add, heval, hbias_eq]
      push_cast
      linarith
    have hpow_eq : ((2 ^ w : ℕ) : ℤ) ^ vals.length = ((2 ^ (vals.length * w) : ℕ) : ℤ) := by
      push_cast; rw [← pow_mul, mul_comm w vals.length]
    rw [hpow_eq]
    have hdiff : ((S % 2 ^ (vals.length * w) : ℕ) : ℤ) - evalRadixInt ((2 ^ w : ℕ) : ℤ) vals =
        (((S % 2 ^ (vals.length * w) : ℕ) : ℤ) - (S : ℤ)) +
          ((S : ℤ) - evalRadixInt ((2 ^ w : ℕ) : ℤ) vals) := by ring
    rw [hdiff, hS_eq]
    exact dvd_add hmod_dvd (dvd_refl _)

theorem packIntListPow2_sub_dvd (w biasVal : ℕ) (hbw : biasVal < 2 ^ w)
    (vals : List ℤ) (hlen : vals.length ≤ 2048) (hbd : ∀ x ∈ vals, -(biasVal : ℤ) ≤ x) :
    ((2 ^ w : ℕ) : ℤ) ^ vals.length ∣
      ((packIntListPow2 w biasVal vals : ℤ) - evalRadixInt ((2 ^ w : ℕ) : ℤ) vals) := by
  unfold packIntListPow2
  dsimp only
  by_cases hk0 : vals.length == 0
  · have hnil : vals = [] := List.eq_nil_of_length_eq_zero (eq_of_beq hk0)
    subst hnil; simp [evalRadixInt]
  · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
    exact packIntListWithMasks_sub_dvd w biasVal hbw vals hlen hbd

/-! ## 4. Guarded Parallel SWAR `ℓ¹` Accumulator Soundness (`swarSumAbs_sound`) -/

/-- Radix-`2^w` limb `i` of a natural number `u`. -/
def natLimb (w u i : ℕ) : ℕ :=
  (u / 2 ^ (i * w)) % 2 ^ w

lemma natLimb_lt (w u i : ℕ) : natLimb w u i < 2 ^ w :=
  Nat.mod_lt _ (by positivity)

lemma nat_eq_sum_natLimb (w : ℕ) :
    ∀ (K u : ℕ), u < 2 ^ (K * w) →
      u = ∑ i ∈ Finset.range K, natLimb w u i * (2 ^ w) ^ i
  | 0, u, hu => by
      have hu0 : u = 0 := by simpa using hu
      subst hu0; simp
  | K + 1, u, hu => by
      have hdiv := (Nat.div_add_mod u (2 ^ (K * w))).symm
      have hhi_lt : u / 2 ^ (K * w) < 2 ^ w := by
        refine Nat.div_lt_of_lt_mul ?_
        have hp : 2 ^ (K * w) * 2 ^ w = 2 ^ ((K + 1) * w) := by
          rw [← pow_add]; congr 1; ring
        rwa [hp]
      have hlo_lt : u % 2 ^ (K * w) < 2 ^ (K * w) := Nat.mod_lt _ (by positivity)
      rw [Finset.sum_range_succ]
      have ih := nat_eq_sum_natLimb w K (u % 2 ^ (K * w)) hlo_lt
      have htop : natLimb w u K = u / 2 ^ (K * w) := by
        unfold natLimb; exact Nat.mod_eq_of_lt hhi_lt
      have hlow_limbs : ∀ i ∈ Finset.range K,
          natLimb w (u % 2 ^ (K * w)) i = natLimb w u i := by
        intro i hi
        have hi_lt : i < K := Finset.mem_range.mp hi
        unfold natLimb
        have hsp : K * w = i * w + (w + (K - 1 - i) * w) := by
          have : K = i + 1 + (K - 1 - i) := by omega
          conv_lhs => rw [this]
          ring
        rw [hsp, pow_add, pow_add]
        exact mod_mul_div_mod u (2 ^ (i * w)) (2 ^ w) (2 ^ ((K - 1 - i) * w)) (by positivity)
      have hsum_eq : (∑ i ∈ Finset.range K, natLimb w (u % 2 ^ (K * w)) i * (2 ^ w) ^ i) =
          ∑ i ∈ Finset.range K, natLimb w u i * (2 ^ w) ^ i :=
        Finset.sum_congr rfl fun i hi => by rw [hlow_limbs i hi]
      rw [← hsum_eq, ← ih, htop]
      have hp : (2 ^ w) ^ K = 2 ^ (K * w) := by rw [← pow_mul, mul_comm w K]
      rw [hp]
      conv_lhs => rw [hdiv]
      ring

lemma sum_lt_pow_mul (w K : ℕ) (a : ℕ → ℕ) (ha : ∀ i < K, a i < 2 ^ w) :
    ∑ i ∈ Finset.range K, a i * (2 ^ w) ^ i < 2 ^ (K * w) := by
  rw [mul_comm K w, pow_mul]
  induction K with
  | zero => simp
  | succ m ihm =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 : ∑ i ∈ Finset.range m, a i * (2 ^ w) ^ i < (2 ^ w) ^ m :=
        ihm (fun i hi => ha i (Nat.lt_succ_of_lt hi))
      have h2 : a m + 1 ≤ 2 ^ w := ha m (Nat.lt_succ_self m)
      have h3 : (a m + 1) * (2 ^ w) ^ m ≤ (2 ^ w) ^ m * 2 ^ w := by
        rw [mul_comm ((2 ^ w) ^ m) (2 ^ w)]
        exact Nat.mul_le_mul_right _ h2
      linarith

lemma sum_mul_pow_testBit (w : ℕ) (hw : 0 < w) :
    ∀ (K : ℕ) (a : ℕ → ℕ), (∀ i < K, a i < 2 ^ w) →
      ∀ (q r : ℕ), r < w →
        (∑ i ∈ Finset.range K, a i * (2 ^ w) ^ i).testBit (q * w + r) =
          if q < K then (a q).testBit r else false
  | 0, _, _, _, _, _ => by simp
  | K + 1, a, ha, q, r, hr => by
      rw [Finset.sum_range_succ]
      set lo := ∑ i ∈ Finset.range K, a i * (2 ^ w) ^ i
      have hlo_lt : lo < 2 ^ (K * w) :=
        sum_lt_pow_mul w K a (fun i hi => ha i (Nat.lt_succ_of_lt hi))
      have hpK : a K * (2 ^ w) ^ K = a K * 2 ^ (K * w) := by rw [← pow_mul, mul_comm w K]
      rw [add_comm lo, hpK, mul_two_pow_testBit (K * w) (a K) lo (q * w + r) hlo_lt]
      by_cases hqK : q < K
      · have hbit_lt : q * w + r < K * w := by
          have : q + 1 ≤ K := hqK
          nlinarith
        have hqK1 : q < K + 1 := Nat.lt_succ_of_lt hqK
        simp only [hbit_lt, ↓reduceIte, hqK1]
        have ih := sum_mul_pow_testBit w hw K a (fun i hi => ha i (Nat.lt_succ_of_lt hi)) q r hr
        simpa [hqK] using ih
      · have hbit_ge : ¬ (q * w + r < K * w) := by
          have : K ≤ q := not_lt.mp hqK
          nlinarith
        simp only [hbit_ge, ↓reduceIte]
        by_cases hq_eq : q = K
        · subst hq_eq
          have hsub : q * w + r - q * w = r := Nat.add_sub_cancel_left _ _
          simp [hsub]
        · have hq_gt : K + 1 ≤ q := by omega
          have hq_nlt : ¬ (q < K + 1) := not_lt.mpr hq_gt
          simp only [hq_nlt, ↓reduceIte]
          have hsub_ge : w ≤ q * w + r - K * w := by
            have hmul : (K + 1) * w ≤ q * w := Nat.mul_le_mul_right w hq_gt
            have hkw : (K + 1) * w = K * w + w := Nat.succ_mul K w
            omega
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (ha K (Nat.lt_succ_self K)) (Nat.pow_le_pow_right (by decide) hsub_ge))

lemma radix_and_eq (w : ℕ) (hw : 0 < w) (K : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ i < K, a i < 2 ^ w) (hb : ∀ i < K, b i < 2 ^ w) :
    (∑ i ∈ Finset.range K, a i * (2 ^ w) ^ i) &&& (∑ i ∈ Finset.range K, b i * (2 ^ w) ^ i) =
      ∑ i ∈ Finset.range K, (a i &&& b i) * (2 ^ w) ^ i := by
  have hab : ∀ i < K, (a i &&& b i) < 2 ^ w := fun i hi =>
    lt_of_le_of_lt Nat.and_le_left (ha i hi)
  apply Nat.eq_of_testBit_eq
  intro idx
  have hdiv : idx = (idx / w) * w + idx % w := by
    rw [mul_comm]; exact (Nat.div_add_mod idx w).symm
  have hrem : idx % w < w := Nat.mod_lt idx hw
  rw [hdiv, Nat.testBit_and,
      sum_mul_pow_testBit w hw K a ha (idx / w) (idx % w) hrem,
      sum_mul_pow_testBit w hw K b hb (idx / w) (idx % w) hrem,
      sum_mul_pow_testBit w hw K (fun i => a i &&& b i) hab (idx / w) (idx % w) hrem]
  by_cases hq : idx / w < K <;> simp [hq, Nat.testBit_and]

lemma and_repLimbMask_eq_self_imp (count w b u : ℕ)
    (hw : 0 < w) (hcnt : count < 65536) (hbw : b ≤ w)
    (heq : (u &&& repLimbMask count w (2 ^ b - 1)) = u) :
    u < 2 ^ (count * w) ∧ ∀ i < count, natLimb w u i < 2 ^ b := by
  have hmask_lt_w : 2 ^ b - 1 < 2 ^ w := by
    have hle : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hbw
    have hpos : 0 < 2 ^ b := by positivity
    omega
  have hrep := repLimbMask_eq_sum count w (2 ^ b - 1) hcnt hmask_lt_w
  have hrep_lt : repLimbMask count w (2 ^ b - 1) < 2 ^ (count * w) := by
    rw [hrep, mul_comm count w, pow_mul]
    exact geom_sum_lt_pow (2 ^ w) Nat.one_le_two_pow (2 ^ b - 1) hmask_lt_w count
  have hu_lt : u < 2 ^ (count * w) := by
    calc u = u &&& repLimbMask count w (2 ^ b - 1) := heq.symm
      _ ≤ repLimbMask count w (2 ^ b - 1) := Nat.and_le_right
      _ < 2 ^ (count * w) := hrep_lt
  refine ⟨hu_lt, fun i hi => ?_⟩
  have hu_sum := nat_eq_sum_natLimb w count u hu_lt
  have hand_eq : u &&& repLimbMask count w (2 ^ b - 1) =
      ∑ j ∈ Finset.range count, (natLimb w u j &&& (2 ^ b - 1)) * (2 ^ w) ^ j := by
    conv_lhs => rw [hu_sum, hrep]
    exact radix_and_eq w hw count (natLimb w u) (fun _ => 2 ^ b - 1)
      (fun j _ => natLimb_lt w u j) (fun _ _ => hmask_lt_w)
  rw [heq] at hand_eq
  -- Extract limb `i` from both sides:
  have hlimb_eq : natLimb w u i = natLimb w u i &&& (2 ^ b - 1) := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hrw : r < w
    · have h1 := sum_mul_pow_testBit w hw count (natLimb w u)
        (fun j _ => natLimb_lt w u j) i r hrw
      have h2 := sum_mul_pow_testBit w hw count (fun j => natLimb w u j &&& (2 ^ b - 1))
        (fun j _ => lt_of_le_of_lt Nat.and_le_left (natLimb_lt w u j)) i r hrw
      rw [← hu_sum] at h1
      rw [← hand_eq] at h2
      simpa [hi] using h1.symm.trans h2
    · have hge : w ≤ r := not_lt.mp hrw
      have hlt1 : natLimb w u i < 2 ^ r :=
        lt_of_lt_of_le (natLimb_lt w u i) (Nat.pow_le_pow_right (by decide) hge)
      have hlt2 : natLimb w u i &&& (2 ^ b - 1) < 2 ^ r :=
        lt_of_le_of_lt Nat.and_le_left hlt1
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  rw [hlimb_eq, nat_and_two_pow_sub_one]
  exact Nat.mod_lt _ (by positivity)

lemma sum_sub_sum_nonneg {ι : Type*} (S : Finset ι) (f g : ι → ℕ) (hle : ∀ i ∈ S, g i ≤ f i) :
    (∑ i ∈ S, f i) - (∑ i ∈ S, g i) = ∑ i ∈ S, (f i - g i) := by
  have h : (∑ i ∈ S, (f i - g i)) + ∑ i ∈ S, g i = ∑ i ∈ S, f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hle i hi)
  omega

lemma swarAbsPacked_eq_sum (count w biasBit depth u : ℕ)
    (hw : 1 < w) (hcnt : count < 65536) (hbw : biasBit + 1 ≤ w)
    (hu_lt : u < 2 ^ (count * w))
    (hlimbs : ∀ i < count, natLimb w u i < 2 ^ (biasBit + 1)) :
    swarAbsPacked (mkSwarSumSpec count w biasBit depth) u =
      ∑ i ∈ Finset.range count,
        (((natLimb w u i : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs) * (2 ^ w) ^ i := by
  set spec := mkSwarSumSpec count w biasBit depth
  have hw0 : 0 < w := by omega
  have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hmLow_eq : spec.mLow = 2 ^ (biasBit + 1) - 1 := by
    simp [spec, mkSwarSumSpec, Nat.shiftLeft_eq]
  have hmLow_lt : spec.mLow < 2 ^ w := by
    rw [hmLow_eq]
    have hle : 2 ^ (biasBit + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hbw
    have hpos : 0 < 2 ^ (biasBit + 1) := by positivity
    omega
  have hone_eq : spec.oneK = ∑ i ∈ Finset.range count, 1 * (2 ^ w) ^ i :=
    repLimbMask_eq_sum count w 1 hcnt h1_lt
  -- Express `u >>> biasBit` limb `i` mod `2`!
  let sBit : ℕ → ℕ := fun i => if 2 ^ biasBit ≤ natLimb w u i then 1 else 0
  have hsign_eq : ((u >>> biasBit) &&& spec.oneK) =
      ∑ i ∈ Finset.range count, sBit i * (2 ^ w) ^ i := by
    apply Nat.eq_of_testBit_eq
    intro idx
    have hdiv : idx = (idx / w) * w + idx % w := by
      rw [mul_comm]; exact (Nat.div_add_mod idx w).symm
    have hrem : idx % w < w := Nat.mod_lt idx hw0
    rw [hdiv, Nat.testBit_and, hone_eq,
        sum_mul_pow_testBit w hw0 count (fun _ => 1) (fun _ _ => h1_lt) (idx / w) (idx % w) hrem,
        sum_mul_pow_testBit w hw0 count sBit
          (fun i _ => by dsimp [sBit]; split_ifs <;> omega) (idx / w) (idx % w) hrem]
    by_cases hq : idx / w < count
    · simp only [hq, ↓reduceIte]
      by_cases hr0 : idx % w = 0
      · rw [hr0, Nat.add_zero]
        have h1_tb : (1 : ℕ).testBit 0 = true := rfl
        rw [h1_tb, Bool.and_true]
        rw [Nat.testBit_shiftRight]
        have hu_sum := nat_eq_sum_natLimb w count u hu_lt
        have hbias_lt_w : biasBit < w := by omega
        have htb_u := sum_mul_pow_testBit w hw0 count (natLimb w u)
          (fun j _ => natLimb_lt w u j) (idx / w) biasBit hbias_lt_w
        rw [← hu_sum, add_comm ((idx / w) * w) biasBit] at htb_u
        simp only [hq, ↓reduceIte] at htb_u
        rw [htb_u]
        -- For `v < 2 * 2^biasBit`, `v.testBit biasBit = decide (2^biasBit ≤ v)`:
        set v := natLimb w u (idx / w)
        have hv_lt : v < 2 ^ (biasBit + 1) := hlimbs (idx / w) hq
        dsimp [sBit]
        split_ifs with hge
        · have h1_tb' : (1 : ℕ).testBit 0 = true := rfl
          rw [h1_tb']
          have hv_decomp : v = 1 * 2 ^ biasBit + (v - 2 ^ biasBit) := by omega
          have hrem_lt : v - 2 ^ biasBit < 2 ^ biasBit := by rw [pow_succ'] at hv_lt; omega
          conv_lhs => rw [hv_decomp]
          rw [mul_two_pow_testBit biasBit 1 (v - 2 ^ biasBit) biasBit hrem_lt]
          simp
        ·
          have h0_tb : (0 : ℕ).testBit 0 = false := rfl
          rw [h0_tb]
          exact Nat.testBit_lt_two_pow (not_le.mp hge)
      · have h1_false : (1 : ℕ).testBit (idx % w) = false :=
          Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hr0)
        have hs_false : (sBit (idx / w)).testBit (idx % w) = false := by
          dsimp [sBit]
          split_ifs
          · exact h1_false
          · simp
        simp [h1_false, hs_false]
    · simp [hq]
  unfold swarAbsPacked
  dsimp only
  have hbias_eq : spec.biasBit = biasBit := rfl
  rw [hbias_eq, hsign_eq]
  have hneg_eq : spec.oneK - (∑ i ∈ Finset.range count, sBit i * (2 ^ w) ^ i) =
      ∑ i ∈ Finset.range count, (1 - sBit i) * (2 ^ w) ^ i := by
    rw [hone_eq, sum_sub_sum_nonneg]
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [sBit]; split_ifs <;> simp
    · intro i _
      dsimp [sBit]; split_ifs <;> simp
  rw [hneg_eq]
  have hposM : (∑ i ∈ Finset.range count, sBit i * (2 ^ w) ^ i) * spec.mLow =
      ∑ i ∈ Finset.range count, (sBit i * spec.mLow) * (2 ^ w) ^ i := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  have hnegM : (∑ i ∈ Finset.range count, (1 - sBit i) * (2 ^ w) ^ i) * spec.mLow =
      ∑ i ∈ Finset.range count, ((1 - sBit i) * spec.mLow) * (2 ^ w) ^ i := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hposM, hnegM]
  have hu_sum := nat_eq_sum_natLimb w count u hu_lt
  have hu_and_pos : u &&& (∑ i ∈ Finset.range count, (sBit i * spec.mLow) * (2 ^ w) ^ i) =
      ∑ i ∈ Finset.range count, (sBit i * natLimb w u i) * (2 ^ w) ^ i := by
    conv_lhs => rw [hu_sum]
    rw [radix_and_eq w hw0 count (natLimb w u) (fun i => sBit i * spec.mLow)
        (fun i _ => natLimb_lt w u i)
        (fun i _ => by dsimp [sBit]; split_ifs <;> simp [hmLow_lt])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hli : natLimb w u i < 2 ^ (biasBit + 1) := hlimbs i (Finset.mem_range.mp hi)
    dsimp [sBit]
    split_ifs <;> simp [hmLow_eq, Nat.mod_eq_of_lt hli]
  have hu_and_neg : u &&& (∑ i ∈ Finset.range count, ((1 - sBit i) * spec.mLow) * (2 ^ w) ^ i) =
      ∑ i ∈ Finset.range count, ((1 - sBit i) * natLimb w u i) * (2 ^ w) ^ i := by
    conv_lhs => rw [hu_sum]
    rw [radix_and_eq w hw0 count (natLimb w u) (fun i => (1 - sBit i) * spec.mLow)
        (fun i _ => natLimb_lt w u i)
        (fun i _ => by dsimp [sBit]; split_ifs <;> simp [hmLow_lt])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hli : natLimb w u i < 2 ^ (biasBit + 1) := hlimbs i (Finset.mem_range.mp hi)
    dsimp [sBit]
    split_ifs <;> simp [hmLow_eq, Nat.mod_eq_of_lt hli]
  rw [hu_and_pos, hu_and_neg]
  have hsh_pos : (∑ i ∈ Finset.range count, sBit i * (2 ^ w) ^ i) <<< biasBit =
      ∑ i ∈ Finset.range count, (sBit i * 2 ^ biasBit) * (2 ^ w) ^ i := by
    rw [Nat.shiftLeft_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsh_neg : (∑ i ∈ Finset.range count, (1 - sBit i) * (2 ^ w) ^ i) <<< biasBit =
      ∑ i ∈ Finset.range count, ((1 - sBit i) * 2 ^ biasBit) * (2 ^ w) ^ i := by
    rw [Nat.shiftLeft_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsh_pos, hsh_neg, sum_sub_sum_nonneg, sum_sub_sum_nonneg, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hdist : (sBit i * natLimb w u i - sBit i * 2 ^ biasBit) +
        ((1 - sBit i) * 2 ^ biasBit - (1 - sBit i) * natLimb w u i) =
        ((natLimb w u i : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs := by
      have habs_helper : ∀ (a b : ℕ),
          ((if b ≤ a then 1 else 0) * a - (if b ≤ a then 1 else 0) * b) +
            ((1 - if b ≤ a then 1 else 0) * b - (1 - if b ≤ a then 1 else 0) * a) =
            ((a : ℤ) - (b : ℤ)).natAbs := by
        intro a b
        split_ifs <;> simp <;> omega
      exact habs_helper (natLimb w u i) (2 ^ biasBit)
    rw [← Nat.sub_mul, ← Nat.sub_mul, ← add_mul, hdist]
  · intro i _
    apply Nat.mul_le_mul_right
    dsimp [sBit]; split_ifs with hge <;> omega
  · intro i _
    apply Nat.mul_le_mul_right
    dsimp [sBit]; split_ifs with hge <;> omega

lemma swarFoldStep_eq (w half : ℕ) (a : ℕ → ℕ) (ha : ∀ i < 2 * half, a i < 2 ^ w) :
    let s := ∑ i ∈ Finset.range (2 * half), a i * (2 ^ w) ^ i
    let sh := half * w
    (s &&& (1 <<< sh - 1)) + (s >>> sh) =
      ∑ i ∈ Finset.range half, (a i + a (half + i)) * (2 ^ w) ^ i := by
  dsimp only
  have hm : 1 <<< (half * w) - 1 = 2 ^ (half * w) - 1 := by simp [Nat.shiftLeft_eq]
  rw [hm, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
  have hsplit : 2 * half = half + half := by ring
  rw [hsplit, Finset.sum_range_add]
  set lo := ∑ i ∈ Finset.range half, a i * (2 ^ w) ^ i
  set hi := ∑ i ∈ Finset.range half, a (half + i) * (2 ^ w) ^ i
  have hlo_lt : lo < 2 ^ (half * w) :=
    sum_lt_pow_mul w half a (fun i hi_lt => ha i (by omega))
  have hfactor : ∑ x ∈ Finset.range half, a (half + x) * (2 ^ w) ^ (half + x) =
      2 ^ (half * w) * hi := by
    dsimp [hi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_add, ← pow_mul, mul_comm w half]
    ring
  rw [hfactor]
  have hpos : 0 < 2 ^ (half * w) := by positivity
  have hmod : (lo + 2 ^ (half * w) * hi) % 2 ^ (half * w) = lo := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
  have hdiv : (lo + 2 ^ (half * w) * hi) / 2 ^ (half * w) = hi := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [hmod, hdiv]
  dsimp [lo, hi]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Overflow-Free Parallel SWAR `ℓ¹` Soundness (`swarSumAbs_sound`)**:
Whenever `swarGuardOk (mkSwarSumSpec count w biasBit depth) u = true` (`1 < w`, `count < 65536`,
`count ≤ 2^depth`, `biasBit + 1 ≤ w`, `depth ≤ w`), `u < 2^(count * w)` and `swarSumAbs`
returns the exact sum of absolute differences `∑_{i=0}^{count-1} |(natLimb w u i : ℤ) - 2^biasBit|`
with zero cross-limb carry overflow. -/
theorem swarSumAbs_sound (count w biasBit depth u : ℕ)
    (hw : 1 < w) (hcnt : count < 65536) (hcnt_pow : count ≤ 2 ^ depth)
    (hbw : biasBit + 1 ≤ w) (hdw : depth ≤ w)
    (hguard : swarGuardOk (mkSwarSumSpec count w biasBit depth) u = true) :
    u < 2 ^ (count * w) ∧
      swarSumAbs (mkSwarSumSpec count w biasBit depth) u =
        ∑ i ∈ Finset.range count,
          (((natLimb w u i : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs) := by
  set spec := mkSwarSumSpec count w biasBit depth
  have hw0 : 0 < w := by omega
  unfold swarGuardOk at hguard
  simp only [Bool.and_eq_true, beq_iff_eq] at hguard
  rcases hguard with ⟨hlow, hcap⟩
  have hlow_eq : spec.lowMaskK = repLimbMask count w (2 ^ (biasBit + 1) - 1) := by
    simp [spec, mkSwarSumSpec, Nat.shiftLeft_eq]
  rw [hlow_eq] at hlow
  obtain ⟨hu_lt, hlimbs⟩ := and_repLimbMask_eq_self_imp count w (biasBit + 1) u hw0 hcnt hbw hlow
  refine ⟨hu_lt, ?_⟩
  have habs_eq := swarAbsPacked_eq_sum count w biasBit depth u hw hcnt hbw hu_lt hlimbs
  have hcap_eq : spec.capMaskK = repLimbMask count w (2 ^ (w - depth) - 1) := by
    simp [spec, mkSwarSumSpec, Nat.shiftLeft_eq]
  rw [hcap_eq] at hcap
  obtain ⟨habs_lt, habs_limbs⟩ := and_repLimbMask_eq_self_imp count w (w - depth)
    (swarAbsPacked spec u) hw0 hcnt (Nat.sub_le w depth) hcap
  let dVal : ℕ → ℕ := fun i =>
    if i < count then (((natLimb w u i : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs) else 0
  have hd_bd : ∀ i < 2 ^ depth, dVal i < 2 ^ (w - depth) := by
    intro i _
    dsimp [dVal]
    by_cases hi : i < count
    · simp only [hi, ↓reduceIte]
      have hd_lt_w : (((natLimb w u i : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs) < 2 ^ w := by
        have hli := hlimbs i hi
        have : (((natLimb w u i : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs) ≤ 2 ^ biasBit := by omega
        exact lt_of_le_of_lt this (Nat.pow_lt_pow_right (by decide) (by omega))
      -- Show `natLimb w (swarAbsPacked spec u) i` equals `dVal i`:
      have hlimb_d : natLimb w (swarAbsPacked spec u) i =
          (((natLimb w u i : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs) := by
        have hu2 := nat_eq_sum_natLimb w count (swarAbsPacked spec u) habs_lt
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hrw : r < w
        · have h1 := sum_mul_pow_testBit w hw0 count (natLimb w (swarAbsPacked spec u))
            (fun j _ => natLimb_lt w _ j) i r hrw
          have h2 := sum_mul_pow_testBit w hw0 count
            (fun j => (((natLimb w u j : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs))
            (fun j hj => by
              have hlj := hlimbs j hj
              have : (((natLimb w u j : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs) ≤ 2 ^ biasBit := by omega
              exact lt_of_le_of_lt this (Nat.pow_lt_pow_right (by decide) (by omega))) i r hrw
          rw [← hu2] at h1
          rw [← habs_eq] at h2
          simpa [hi] using h1.symm.trans h2
        · have hge : w ≤ r := not_lt.mp hrw
          rw [Nat.testBit_lt_two_pow
                (lt_of_lt_of_le (natLimb_lt w _ i) (Nat.pow_le_pow_right (by decide) hge)),
              Nat.testBit_lt_two_pow
                (lt_of_lt_of_le hd_lt_w (Nat.pow_le_pow_right (by decide) hge))]
      have hgoal := habs_limbs i hi
      rw [hlimb_d] at hgoal
      simpa using hgoal
    · simp only [hi, ↓reduceIte]; positivity
  have habs_pad : swarAbsPacked spec u = ∑ i ∈ Finset.range (2 ^ depth), dVal i * (2 ^ w) ^ i := by
    rw [habs_eq]
    have hsplit : 2 ^ depth = count + (2 ^ depth - count) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have htail0 : (∑ x ∈ Finset.range (2 ^ depth - count), dVal (count + x) * (2 ^ w) ^ (count + x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ¬ (count + x < count) := by omega
      simp [dVal, this]
    rw [htail0, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [dVal, Finset.mem_range.mp hi]
  -- Prove `swarFoldDown` by induction on the fold list:
  unfold swarSumAbs
  have hfolds_eq : spec.folds =
      (List.range depth).reverse.map (fun d => (1 <<< ((1 <<< d) * w) - 1, (1 <<< d) * w)) := by
    dsimp [spec, mkSwarSumSpec]
    have haux : ∀ (m : ℕ) (acc : List (ℕ × ℕ)),
        (mkSwarSumSpec.buildFolds w m acc).reverse =
          acc.reverse ++ (List.range m).reverse.map (fun d => (1 <<< ((1 <<< d) * w) - 1, (1 <<< d) * w)) := by
      intro m
      induction m with
      | zero => intro acc; simp [mkSwarSumSpec.buildFolds]
      | succ m ihm =>
          intro acc
          rw [mkSwarSumSpec.buildFolds, ihm]
          simp [List.range_succ, List.append_assoc]
    simpa using haux depth []
  rw [hfolds_eq, habs_pad]
  have hfold_ind : ∀ (m : ℕ), m ≤ depth →
      ∀ (a : ℕ → ℕ), (∀ i < 2 ^ m, a i < 2 ^ (w - m)) →
        swarFoldDown ((List.range m).reverse.map (fun d => (1 <<< ((1 <<< d) * w) - 1, (1 <<< d) * w)))
          (∑ i ∈ Finset.range (2 ^ m), a i * (2 ^ w) ^ i) =
          ∑ i ∈ Finset.range (2 ^ m), a i := by
    intro m
    induction m with
    | zero =>
        intro _ a _
        simp [swarFoldDown]
    | succ m ihm =>
        intro hm a ha
        simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, swarFoldDown]
        have hsh : 1 <<< m = 2 ^ m := by simp [Nat.shiftLeft_eq]
        rw [hsh]
        have ha_w : ∀ i < 2 * 2 ^ m, a i < 2 ^ w := fun i hi => by
          have : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
          exact lt_of_lt_of_le (ha i (by omega)) (Nat.pow_le_pow_right (by decide) (Nat.sub_le w _))
        have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        rw [hpow_m1, swarFoldStep_eq w (2 ^ m) a ha_w]
        have ha_next : ∀ i < 2 ^ m, a i + a (2 ^ m + i) < 2 ^ (w - m) := by
          intro i hi
          have h1 : a i < 2 ^ (w - (m + 1)) := ha i (by omega)
          have h2 : a (2 ^ m + i) < 2 ^ (w - (m + 1)) := ha (2 ^ m + i) (by omega)
          have h2p : 2 * 2 ^ (w - (m + 1)) = 2 ^ (w - m) := by
            have hsub : w - m = (w - (m + 1)) + 1 := by omega
            rw [hsub, pow_succ]; ring
          omega
        rw [ihm (Nat.le_of_succ_le hm) (fun i => a i + a (2 ^ m + i)) ha_next]
        rw [Finset.sum_add_distrib]
        have hsp2 : 2 * 2 ^ m = 2 ^ m + 2 ^ m := by ring
        rw [hsp2, Finset.sum_range_add]
  rw [hfold_ind depth (le_refl _) dVal hd_bd]
  have hsplit : 2 ^ depth = count + (2 ^ depth - count) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail0 : (∑ x ∈ Finset.range (2 ^ depth - count), dVal (count + x)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have : ¬ (count + x < count) := by omega
    simp [dVal, this]
  rw [htail0, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [dVal, Finset.mem_range.mp hi]

end TruthMines.RealGrothendieckConstant
