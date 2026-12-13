import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.RealGrothendieckConstant.SignedKroneckerDecoding
import TruthMines.RealGrothendieckConstant.HeadContractionEngine

/-!
# Soundness of `O(L log L)` Binary-Tree Kronecker Codec and Arithmetic Floor Shifts

Formal proofs connecting the fast `O(L log L)` pure-kernel codecs in `HermiteTableCodec.lean`
and `HeadContractionEngine.lean` to the canonical mathematical specifications:
1. `intShrFloor_bounds`: `0 ≤ c - 2^sh * intShrFloor sh c < 2^sh` for every `c : ℤ`.
2. `signedDecodeTree_eq_signedDecodePow2`: `signedDecodeTree (mkDecodeTreeSpec w d) count z`
   equals `signedDecodePow2 w (2^w - 1) (2^(w - 1)) (2^w) count z` for all `count ≤ 2^d` and `z : ℕ`.
3. `decodeSlot36_sound` and `unpackRow36_getD_eq`: exact bit-slot extraction semantics for
   `36`-bit biased (`+ 2^35`) factor and Hermite tables.
4. `buildQuadTreeFromPacked36_wellFormed`: structural well-formedness of direct
   `36`-bit-to-`SignedQuadTree` construction.
-/

open scoped BigOperators

namespace TruthMines.RealGrothendieckConstant

/-! ## 1. Exact Arithmetic Right-Shift Bounds (`intShrFloor`) -/

lemma intShrFloor_bounds (sh : ℕ) (c : ℤ) :
    0 ≤ c - ((2 ^ sh : ℕ) : ℤ) * intShrFloor sh c ∧
      c - ((2 ^ sh : ℕ) : ℤ) * intShrFloor sh c < ((2 ^ sh : ℕ) : ℤ) := by
  have hpos : 0 < 2 ^ sh := by positivity
  cases c with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, intShrFloor, nat_shiftRight_eq_div_pow]
      have hdiv : 2 ^ sh * (n / 2 ^ sh) + n % 2 ^ sh = n := Nat.div_add_mod n (2 ^ sh)
      have hdiv_z : ((2 ^ sh : ℕ) : ℤ) * ((n / 2 ^ sh : ℕ) : ℤ) + ((n % 2 ^ sh : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast hdiv
      have hmod_lt : ((n % 2 ^ sh : ℕ) : ℤ) < ((2 ^ sh : ℕ) : ℤ) := by
        exact_mod_cast Nat.mod_lt n hpos
      have hmod_nn : (0 : ℤ) ≤ ((n % 2 ^ sh : ℕ) : ℤ) := Nat.cast_nonneg _
      constructor <;> linarith
  | negSucc n =>
      simp only [intShrFloor, nat_shiftRight_eq_div_pow]
      have hns1 : Int.negSucc n = -((n : ℤ) + 1) := rfl
      have hns2 : Int.negSucc (n / 2 ^ sh) = -(((n / 2 ^ sh : ℕ) : ℤ) + 1) := rfl
      rw [hns1, hns2]
      have hdiv : 2 ^ sh * (n / 2 ^ sh) + n % 2 ^ sh = n := Nat.div_add_mod n (2 ^ sh)
      have hdiv_z : ((2 ^ sh : ℕ) : ℤ) * ((n / 2 ^ sh : ℕ) : ℤ) + ((n % 2 ^ sh : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast hdiv
      have hmod_lt : ((n % 2 ^ sh : ℕ) : ℤ) < ((2 ^ sh : ℕ) : ℤ) := by
        exact_mod_cast Nat.mod_lt n hpos
      have hmod_nn : (0 : ℤ) ≤ ((n % 2 ^ sh : ℕ) : ℤ) := Nat.cast_nonneg _
      constructor <;> linarith

/-! ## 2. Equivalence of `signedDecodeTree` and `signedDecodePow2` -/

/-- Remaining carry/quotient state after `k` steps of `signedStepPow2`. -/
def signedCarryPow2 (w maskW halfW : ℕ) (baseInt : ℤ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k + 1, z => signedCarryPow2 w maskW halfW baseInt k
      (signedStepPow2 w maskW halfW baseInt z).2

lemma signedCarryPow2_add (w maskW halfW : ℕ) (baseInt : ℤ) :
    ∀ (k1 k2 z : ℕ),
      signedCarryPow2 w maskW halfW baseInt (k1 + k2) z =
        signedCarryPow2 w maskW halfW baseInt k2
          (signedCarryPow2 w maskW halfW baseInt k1 z)
  | 0, k2, z => by simp [signedCarryPow2]
  | k1 + 1, k2, z => by
      simp only [Nat.succ_add, signedCarryPow2]
      exact signedCarryPow2_add w maskW halfW baseInt k1 k2 _

lemma signedDecodePow2_append (w maskW halfW : ℕ) (baseInt : ℤ) :
    ∀ (k1 k2 z : ℕ),
      signedDecodePow2 w maskW halfW baseInt (k1 + k2) z =
        signedDecodePow2 w maskW halfW baseInt k1 z ++
          signedDecodePow2 w maskW halfW baseInt k2
            (signedCarryPow2 w maskW halfW baseInt k1 z)
  | 0, k2, z => by simp [signedDecodePow2, signedCarryPow2]
  | k1 + 1, k2, z => by
      simp only [Nat.succ_add, signedDecodePow2, signedCarryPow2, List.cons_append]
      rw [signedDecodePow2_append w maskW halfW baseInt k1 k2]

lemma signedStepPow2_add_mul (w a b : ℕ) :
    signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) (a + 2 ^ w * b) =
      ((signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) a).1,
       (signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) a).2 + b) := by
  unfold signedStepPow2
  dsimp only
  rw [nat_and_two_pow_sub_one, nat_and_two_pow_sub_one,
      nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ w := by positivity
  have hmod : (a + 2 ^ w * b) % 2 ^ w = a % 2 ^ w := by
    rw [mul_comm, Nat.add_mul_mod_self_right]
  have hdiv : (a + 2 ^ w * b) / 2 ^ w = a / 2 ^ w + b := by
    rw [mul_comm, Nat.add_mul_div_right _ _ hpos]
  rw [hmod, hdiv]
  split_ifs <;> simp [Nat.add_right_comm]

lemma signedDecodeCarryPow2_add_mul (w : ℕ) :
    ∀ (k a b : ℕ),
      signedDecodePow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) k (a + 2 ^ (k * w) * b) =
        signedDecodePow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) k a ∧
      signedCarryPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) k (a + 2 ^ (k * w) * b) =
        signedCarryPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) k a + b
  | 0, a, b => by
      simp [signedDecodePow2, signedCarryPow2]
  | k + 1, a, b => by
      have hpow : a + 2 ^ ((k + 1) * w) * b = a + 2 ^ w * (2 ^ (k * w) * b) := by
        rw [Nat.succ_mul, add_comm (k * w) w, pow_add, mul_assoc]
      rw [hpow]
      simp only [signedDecodePow2, signedCarryPow2]
      rw [signedStepPow2_add_mul w a (2 ^ (k * w) * b)]
      dsimp only
      obtain ⟨ih_d, ih_c⟩ := signedDecodeCarryPow2_add_mul w k
        (signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) a).2 b
      exact ⟨congrArg _ ih_d, ih_c⟩

lemma signedDecodeTreeRev_eq (w : ℕ) :
    ∀ (d count z : ℕ) (accRev : List ℤ),
      count ≤ 2 ^ d →
      signedDecodeTreeRev (mkDecodeTreeSpec w d) count z accRev =
        (signedCarryPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) count z,
         (signedDecodePow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) count z).reverse ++ accRev)
  | 0, count, z, accRev, hle => by
      have hc : count = 0 ∨ count = 1 := by omega
      rcases hc with rfl | rfl
      · simp [mkDecodeTreeSpec, signedDecodeTreeRev, signedCarryPow2, signedDecodePow2,
          Nat.shiftLeft_eq]
      · simp [mkDecodeTreeSpec, signedDecodeTreeRev, signedCarryPow2, signedDecodePow2,
          Nat.shiftLeft_eq]
  | d + 1, count, z, accRev, hle => by
      simp only [mkDecodeTreeSpec, signedDecodeTreeRev]
      have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      by_cases hc0 : count = 0
      · subst hc0
        simp [signedCarryPow2, signedDecodePow2]
      · have hb0 : (count == 0) = false := beq_false_of_ne hc0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        by_cases hle_half : count ≤ 1 <<< d
        · simp only [hle_half, ↓reduceIte]
          rw [hsh] at hle_half
          exact signedDecodeTreeRev_eq w d count z accRev hle_half
        · simp only [hle_half, ↓reduceIte]
          rw [hsh] at hle_half ⊢
          set halfLen := 2 ^ d
          have hmask : 1 <<< (halfLen * w) - 1 = 2 ^ (halfLen * w) - 1 := by
            simp [Nat.shiftLeft_eq]
          rw [hmask, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
          set zLo := z % 2 ^ (halfLen * w)
          set zHi := z / 2 ^ (halfLen * w)
          have hz_eq : z = zLo + 2 ^ (halfLen * w) * zHi := by
            dsimp [zLo, zHi]; rw [add_comm]; exact (Nat.div_add_mod z _).symm
          have ih1 := signedDecodeTreeRev_eq w d halfLen zLo accRev (le_refl _)
          rw [ih1]
          have hrem_le : count - halfLen ≤ halfLen := by
            rw [pow_succ] at hle; omega
          have ih2 := signedDecodeTreeRev_eq w d (count - halfLen)
            (zHi + signedCarryPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) halfLen zLo)
            ((signedDecodePow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) halfLen zLo).reverse ++ accRev)
            hrem_le
          rw [ih2]
          have hsplit_cnt : count = halfLen + (count - halfLen) := by omega
          conv_rhs => rw [hsplit_cnt]
          rw [signedDecodePow2_append w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ)
                halfLen (count - halfLen) z,
              signedCarryPow2_add w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ)
                halfLen (count - halfLen) z,
              List.reverse_append, List.append_assoc]
          obtain ⟨hd_eq, hc_eq⟩ := signedDecodeCarryPow2_add_mul w halfLen zLo zHi
          rw [← hz_eq] at hd_eq hc_eq
          rw [hd_eq, hc_eq, add_comm zHi]

/-- **`O(L log L)` Binary-Tree Signed Decoder Equivalence**:
`signedDecodeTree` produces the exact same list as `signedDecodePow2` for every input `z`. -/
theorem signedDecodeTree_eq_signedDecodePow2 (w d count z : ℕ) (hle : count ≤ 2 ^ d) :
    signedDecodeTree (mkDecodeTreeSpec w d) count z =
      signedDecodePow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) count z := by
  unfold signedDecodeTree
  rw [signedDecodeTreeRev_eq w d count z [] hle]
  simp

/-! ## 3. `36`-Bit Biased Table Slot Extraction & Direct `SignedQuadTree` Construction -/

/-- Exact signed value stored in `36`-bit biased slot `idx` of `packed`. -/
def packed36Coeff (packed idx : ℕ) : ℤ :=
  ((((packed >>> (36 * idx)) &&& ((1 <<< 36) - 1)) : ℕ) : ℤ) - ((1 <<< 35 : ℕ) : ℤ)

lemma decodeSlot36_sound (v : ℕ) :
    evalSignedLit (decodeSlot36 v).1 (decodeSlot36 v).2 =
      (v : ℤ) - ((1 <<< 35 : ℕ) : ℤ) := by
  unfold decodeSlot36 evalSignedLit
  dsimp only
  by_cases hlt : v < 1 <<< 35
  · simp only [hlt, ↓reduceIte]
    rw [Nat.cast_sub (le_of_lt hlt)]
    ring
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.cast_sub (Nat.le_of_not_lt hlt)]

lemma unpackRow36Aux_length (m36 : ℕ) :
    ∀ (count packed : ℕ), (unpackRow36Aux m36 count packed).length = count
  | 0, _ => rfl
  | k + 1, packed => by
      simp only [unpackRow36Aux, List.length_cons]
      rw [unpackRow36Aux_length m36 k (packed >>> 36)]

lemma unpackRow36_length (count packed : ℕ) :
    (unpackRow36 count packed).length = count :=
  unpackRow36Aux_length ((1 <<< 36) - 1) count packed

lemma unpackRow36_getD_eq :
    ∀ (count packed idx : ℕ),
      idx < count →
      evalSignedLit ((unpackRow36 count packed).getD idx (false, 0)).1
        ((unpackRow36 count packed).getD idx (false, 0)).2 =
        packed36Coeff packed idx
  | 0, _, _, h => by omega
  | k + 1, packed, 0, _ => by
      simp only [unpackRow36, unpackRow36Aux, List.getD_cons_zero, decodeSlot36_sound,
        packed36Coeff, Nat.mul_zero, Nat.shiftRight_zero]
  | k + 1, packed, idx + 1, hlt => by
      simp only [unpackRow36, unpackRow36Aux, List.getD_cons_succ]
      have ih := unpackRow36_getD_eq k (packed >>> 36) idx (Nat.lt_of_succ_lt_succ hlt)
      unfold unpackRow36 at ih
      rw [ih]
      unfold packed36Coeff
      have hsh : (packed >>> 36) >>> (36 * idx) = packed >>> (36 * (idx + 1)) := by
        rw [nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← pow_add]
        have hmul : 36 + 36 * idx = 36 * (idx + 1) := by ring
        rw [hmul]
      rw [hsh]

lemma buildQuadTreeFromPacked36_wellFormed (w totalSlots : ℕ) :
    ∀ (d startSlot u : ℕ),
      WellFormedQuadTree w d
        (buildQuadTreeFromPacked36 totalSlots (mkPack36TreeSpec w d) startSlot u)
  | 0, startSlot, u => by
      simp only [mkPack36TreeSpec, buildQuadTreeFromPacked36]
      split_ifs <;> simp [WellFormedQuadTree]
  | d + 1, startSlot, u => by
      simp only [mkPack36TreeSpec, buildQuadTreeFromPacked36]
      by_cases hge : startSlot ≥ totalSlots
      · simp [hge, WellFormedQuadTree]
      · simp only [hge, ↓reduceIte]
        set lo := buildQuadTreeFromPacked36 totalSlots (mkPack36TreeSpec w d) startSlot
          (u &&& 1 <<< (4 * 1 <<< d * 36) - 1)
        set hi := buildQuadTreeFromPacked36 totalSlots (mkPack36TreeSpec w d)
          (startSlot + 4 * 1 <<< d) (u >>> (4 * 1 <<< d * 36))
        by_cases hz : (isZeroQuadTree lo && isZeroQuadTree hi) = true
        · simp [hz, WellFormedQuadTree]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, buildQuadTreeFromPacked36_wellFormed w totalSlots d startSlot _,
            buildQuadTreeFromPacked36_wellFormed w totalSlots d _ _⟩

end TruthMines.RealGrothendieckConstant
