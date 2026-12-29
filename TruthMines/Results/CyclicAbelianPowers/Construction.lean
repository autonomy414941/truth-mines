module

public import TruthMines.Results.CyclicAbelianPowers.Morphism

/-!
# Uniform Construction `buildG` and SWAR GMP Pure-Kernel Verifier for `1 ≤ n ≤ 279`

Defines the uniform binary word family `buildG W n s` of length `n ≥ 1` parameterized by a shift
`s : Nat` into a morphism iterate `W = τ^t(0)`:
- For odd `n = 2k + 1`: `w̄ ++ [0] ++ w`, where `w = (W.drop s).take k`.
- For even `n = 2k` with `k` odd: `w̄ ++ w`.
- For even `n = 2k` with `k ≥ 2` even: `(w̄.take (k - 1)) ++ [w[0]] ++ w` (flipping the last bit of
  `w̄` so the total zero-count `|G|₀ = k ± 1` is always odd, ruling out half-length period `m = k`).

Also implements a SIMD-within-a-bignum (SWAR) pure-kernel `Nat` verifier `checkSwarSix` packing
16-bit window zero-counts into GMP integers (`Nat.div`, `Nat.add`, `Nat.xor`, `Nat.lor`,
`Nat.land`), proving its soundness via `Nat.testBit` and certifying all lengths `1 ≤ n ≤ 279`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CyclicAbelianPowers

/-- Uniform candidate word of length `n` constructed from `w = (W.drop s).take (n / 2)`. -/
def buildG (W : List Bool) (n s : Nat) : List Bool :=
  let k := n / 2
  let w := (W.drop s).take k
  let bw := revComp w
  if n % 2 == 1 then
    bw ++ [false] ++ w
  else if k % 2 == 1 then
    bw ++ w
  else
    (bw.take (k - 1)) ++ [w.headD false] ++ w

theorem buildG_length (W : List Bool) (n s : Nat) (hn : 1 ≤ n)
    (hW : s + n / 2 ≤ W.length) :
    (buildG W n s).length = n := by
  unfold buildG
  dsimp only
  have hlen_w : (((W.drop s).take (n / 2)).length) = n / 2 := by simp; omega
  by_cases hodd : (n % 2 == 1) = true
  · simp only [hodd, ↓reduceIte, List.length_append, length_revComp, hlen_w, List.length_singleton]
    have h1 : n % 2 = 1 := beq_iff_eq.mp hodd
    omega
  · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
    have hev : n % 2 = 0 := by
      have hne : n % 2 ≠ 1 := fun he => hodd (beq_iff_eq.mpr he)
      omega
    by_cases hkodd : ((n / 2) % 2 == 1) = true
    · simp only [hkodd, ↓reduceIte, List.length_append, length_revComp, hlen_w]
      omega
    · simp only [hkodd, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_take,
        length_revComp, hlen_w, List.length_singleton]
      omega

/-- Decomposition `buildG W n s = L_pure ++ μ ++ w` where `L_pure` is a pure factor of `revComp W`,
`w` is a pure factor of `W` of length `k = n / 2`, and `|μ| ∈ {0, 1}`. -/
def buildGLPure (W : List Bool) (n s : Nat) : List Bool :=
  let k := n / 2
  let w := (W.drop s).take k
  let bw := revComp w
  if n % 2 == 1 then bw
  else if k % 2 == 1 then bw
  else bw.take (k - 1)

def buildGMid (W : List Bool) (n s : Nat) : List Bool :=
  let k := n / 2
  let w := (W.drop s).take k
  if n % 2 == 1 then [false]
  else if k % 2 == 1 then []
  else [w.headD false]

def buildGRPure (W : List Bool) (n s : Nat) : List Bool :=
  (W.drop s).take (n / 2)

theorem buildG_eq_parts (W : List Bool) (n s : Nat) :
    buildG W n s = buildGLPure W n s ++ buildGMid W n s ++ buildGRPure W n s := by
  unfold buildG buildGLPure buildGMid buildGRPure
  dsimp only
  by_cases h1 : (n % 2 == 1) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((n / 2) % 2 == 1) = true
    · simp [h2]
    · simp [h2]

/-! ## SWAR 16-Bit GMP Bignum Engine for Pure-Kernel Cyclic Avoidance Verification -/

/-- Packs `[b == false]` (`0` or `1`) into 16-bit slots of a single `Nat`. -/
def packBits16 : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 1) + 65536 * packBits16 bs

/-- `n` 16-bit slots each equal to `0x7FFF = 32767`. -/
def mask7FFF : Nat → Nat
  | 0 => 0
  | n + 1 => 32767 + 65536 * mask7FFF n

/-- `n` 16-bit slots each equal to `0x8000 = 32768`. -/
def mask8000 : Nat → Nat
  | 0 => 0
  | n + 1 => 32768 + 65536 * mask8000 n

/-- Simultaneous SWAR loop over `rem` consecutive periods starting at `m`, advancing window
zero-counts `wc` by `wc + (bCur / 65536)` and shift multiplier `mPow = 65536^m` by `* 65536`. -/
def swarLoopSix (rem : Nat) (m7 m8 : Nat) (wc bCur mPow : Nat) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
      let wc1 := wc / mPow
      let d0 := wc ^^^ wc1
      let d1 := d0 / mPow
      let d2 := d1 / mPow
      let d3 := d2 / mPow
      let d4 := d3 / mPow
      let e := d0 ||| (d1 ||| (d2 ||| (d3 ||| d4)))
      if !(((e + m7) &&& m8) == m8) then false
      else
        let bNext := bCur / 65536
        swarLoopSix r m7 m8 (wc + bNext) bNext (mPow * 65536)

/-- Fast SWAR cyclic abelian `6`-power checker (valid for `|w| < 32768`, guarded at `|w| < 16000`). -/
def checkSwarSix (w : List Bool) : Bool :=
  let n := w.length
  if n ≤ 1 then n == 1
  else if 16000 ≤ n then false
  else
    let ww2 := w ++ w
    let ww4 := ww2 ++ ww2
    let b0 := packBits16 ww4
    swarLoopSix (n / 2) (mask7FFF n) (mask8000 n) b0 b0 65536

/-- 16-bit slot `i` of a packed `Nat` (`(X / 65536^i) % 65536`). -/
def slot16 (X i : Nat) : Nat :=
  (X / 65536 ^ i) % 65536

theorem slot16_zero (X : Nat) : slot16 X 0 = X % 65536 := by
  simp [slot16]

theorem slot16_succ (X i : Nat) : slot16 X (i + 1) = slot16 (X / 65536) i := by
  unfold slot16
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]

theorem slot16_div_pow (X m i : Nat) : slot16 (X / 65536 ^ m) i = slot16 X (i + m) := by
  unfold slot16
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm m i]

theorem slot16_cons (a Y : Nat) (ha : a < 65536) :
    slot16 (a + 65536 * Y) 0 = a ∧ ∀ i, slot16 (a + 65536 * Y) (i + 1) = slot16 Y i := by
  have hdiv : (a + 65536 * Y) / 65536 = Y := by
    rw [Nat.mul_comm 65536 Y, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_zero_iff.mpr (Or.inr ha), Nat.zero_add]
  have hmod : (a + 65536 * Y) % 65536 = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  refine ⟨by rw [slot16_zero, hmod], fun i => by rw [slot16_succ, hdiv]⟩

theorem slot16_add_no_carry :
    ∀ (i X Y : Nat),
      (∀ j, j ≤ i → slot16 X j + slot16 Y j < 65536) →
      slot16 (X + Y) i = slot16 X i + slot16 Y i
  | 0, X, Y, h => by
      have h0 := h 0 (Nat.le_refl 0)
      simp only [slot16_zero] at h0 ⊢
      have hx := (Nat.div_add_mod X 65536).symm
      have hy := (Nat.div_add_mod Y 65536).symm
      have hsum : X + Y = (X % 65536 + Y % 65536) + 65536 * (X / 65536 + Y / 65536) := by omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  | i + 1, X, Y, h => by
      have h0 := h 0 (Nat.zero_le _)
      simp only [slot16_zero] at h0
      have hx := (Nat.div_add_mod X 65536).symm
      have hy := (Nat.div_add_mod Y 65536).symm
      have hsum : X + Y = (X % 65536 + Y % 65536) + 65536 * (X / 65536 + Y / 65536) := by omega
      have hdiv : (X + Y) / 65536 = X / 65536 + Y / 65536 := by
        rw [hsum, Nat.mul_comm 65536, Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_zero_iff.mpr (Or.inr h0), Nat.zero_add]
      rw [slot16_succ, hdiv, slot16_succ X i, slot16_succ Y i]
      apply slot16_add_no_carry i (X / 65536) (Y / 65536)
      intro j hj
      have hj1 := h (j + 1) (by omega)
      rwa [slot16_succ X j, slot16_succ Y j] at hj1

theorem testBit_slot16 (X i b : Nat) :
    (slot16 X i).testBit b = (decide (b < 16) && X.testBit (16 * i + b)) := by
  unfold slot16
  have hpow : 65536 ^ i = 2 ^ (16 * i) := by
    have h64 : (65536 : Nat) = 2 ^ 16 := by decide
    rw [h64, ← Nat.pow_mul]
  have h64 : (65536 : Nat) = 2 ^ 16 := by decide
  rw [hpow, h64, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hb : b < 16
  · simp [hb, Nat.add_comm (16 * i) b]
  · simp [hb]

theorem slot16_xor (X Y i : Nat) : slot16 (X ^^^ Y) i = (slot16 X i) ^^^ (slot16 Y i) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_slot16, Nat.testBit_xor, Nat.testBit_xor, testBit_slot16, testBit_slot16]
  cases decide (b < 16) <;> simp

theorem slot16_or (X Y i : Nat) : slot16 (X ||| Y) i = (slot16 X i) ||| (slot16 Y i) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_slot16, Nat.testBit_or, Nat.testBit_or, testBit_slot16, testBit_slot16]
  cases decide (b < 16) <;> simp

theorem slot16_and (X Y i : Nat) : slot16 (X &&& Y) i = (slot16 X i) &&& (slot16 Y i) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_slot16, Nat.testBit_and, Nat.testBit_and, testBit_slot16, testBit_slot16]
  cases decide (b < 16) <;> simp

theorem nat_xor_eq_zero_iff (a b : Nat) : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    have hk : (a ^^^ b).testBit k = false := by rw [h]; simp
    rw [Nat.testBit_xor] at hk
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp [ha, hb] at hk ⊢
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro k
    simp

theorem lt_32768_xor {a b : Nat} (ha : a < 32768) (hb : b < 32768) :
    (a ^^^ b) < 32768 := by
  have h15 : (32768 : Nat) = 2 ^ 15 := by decide
  rw [h15] at ha hb ⊢
  exact Nat.xor_lt_two_pow ha hb

theorem lt_32768_or {a b : Nat} (ha : a < 32768) (hb : b < 32768) :
    (a ||| b) < 32768 := by
  have h15 : (32768 : Nat) = 2 ^ 15 := by decide
  rw [h15] at ha hb ⊢
  exact Nat.or_lt_two_pow ha hb

theorem mask7FFF_slot :
    ∀ (n i : Nat), slot16 (mask7FFF n) i = if i < n then 32767 else 0
  | 0, _ => by simp [mask7FFF, slot16]
  | n + 1, 0 => by
      have hc := (slot16_cons 32767 (mask7FFF n) (by decide)).1
      simpa [mask7FFF] using hc
  | n + 1, i + 1 => by
      have hc := (slot16_cons 32767 (mask7FFF n) (by decide)).2 i
      simp only [mask7FFF]
      rw [hc, mask7FFF_slot n i]
      by_cases hlt : i < n <;> simp [hlt]

theorem mask8000_slot :
    ∀ (n i : Nat), slot16 (mask8000 n) i = if i < n then 32768 else 0
  | 0, _ => by simp [mask8000, slot16]
  | n + 1, 0 => by
      have hc := (slot16_cons 32768 (mask8000 n) (by decide)).1
      simpa [mask8000] using hc
  | n + 1, i + 1 => by
      have hc := (slot16_cons 32768 (mask8000 n) (by decide)).2 i
      simp only [mask8000]
      rw [hc, mask8000_slot n i]
      by_cases hlt : i < n <;> simp [hlt]

theorem and_32768_eq_32768 {x : Nat} (hx : x < 65536) (h : (x &&& 32768) = 32768) :
    32768 ≤ x := by
  have ht : (x &&& 32768).testBit 15 = true := by
    rw [h]; decide
  rw [Nat.testBit_and] at ht
  simp only [Bool.and_eq_true] at ht
  have hx15 := ht.1
  rw [Nat.testBit_eq_decide_div_mod_eq] at hx15
  have h15 : 2 ^ 15 = 32768 := by decide
  rw [h15, decide_eq_true_eq] at hx15
  omega

theorem swar_nonzero_slots {n e : Nat} (he : ∀ i, slot16 e i < 32768)
    (hok : ((e + mask7FFF n) &&& mask8000 n) = mask8000 n) :
    ∀ i, i < n → slot16 e i ≠ 0 := by
  intro i hi
  have hsl : slot16 ((e + mask7FFF n) &&& mask8000 n) i = slot16 (mask8000 n) i :=
    congrArg (fun X => slot16 X i) hok
  rw [slot16_and, mask8000_slot, ite_eq_left_iff.mpr (fun hni => absurd hi hni)] at hsl
  have hadd : slot16 (e + mask7FFF n) i = slot16 e i + 32767 := by
    rw [slot16_add_no_carry]
    · rw [mask7FFF_slot, ite_eq_left_iff.mpr (fun hni => absurd hi hni)]
    · intro j _
      have hej := he j
      rw [mask7FFF_slot]
      split <;> omega
  rw [hadd] at hsl
  have hei := he i
  have hge := and_32768_eq_32768 (by omega) hsl
  omega

theorem packBits16_slot :
    ∀ (xs : List Bool) (i : Nat),
      slot16 (packBits16 xs) i = ((xs.drop i).take 1).count false
  | [], _ => by simp [packBits16, slot16]
  | b :: bs, 0 => by
      have hlt : (if b then 0 else 1) < 65536 := by cases b <;> decide
      have hc := (slot16_cons (if b then 0 else 1) (packBits16 bs) hlt).1
      simp only [packBits16, List.drop_zero, List.take_succ_cons]
      rw [hc]
      cases b <;> rfl
  | b :: bs, i + 1 => by
      have hlt : (if b then 0 else 1) < 65536 := by cases b <;> decide
      have hc := (slot16_cons (if b then 0 else 1) (packBits16 bs) hlt).2 i
      simp only [packBits16, List.drop_succ_cons]
      rw [hc, packBits16_slot bs i]

theorem swarLoopSix_sound (xs : List Bool) (n : Nat) :
    ∀ (rem m : Nat) (wc bCur : Nat),
      1 ≤ m →
      m + rem ≤ 32767 →
      (∀ i, slot16 wc i = ((xs.drop i).take m).count false) →
      (∀ i, slot16 bCur i = ((xs.drop (i + (m - 1))).take 1).count false) →
      swarLoopSix rem (mask7FFF n) (mask8000 n) wc bCur (65536 ^ m) = true →
      ∀ p : Nat, m ≤ p → p < m + rem →
        ∀ st : Nat, st < n →
          ¬ (∀ j : Nat, j < 6 →
              ((xs.drop (st + j * p)).take p).count false =
                ((xs.drop st).take p).count false)
  | 0, m, _, _, _, _, _, _, _, p, hmp, hplt, _, _, _ => by omega
  | r + 1, m, wc, bCur, hm1, hmrem, hwc, hbCur, hloop, p, hmp, hplt, st, hst, hall => by
      unfold swarLoopSix at hloop
      dsimp only at hloop
      set mPow := 65536 ^ m
      set wc1 := wc / mPow
      set d0 := wc ^^^ wc1
      set d1 := d0 / mPow
      set d2 := d1 / mPow
      set d3 := d2 / mPow
      set d4 := d3 / mPow
      set e := d0 ||| (d1 ||| (d2 ||| (d3 ||| d4)))
      by_cases hcond : (((e + mask7FFF n) &&& mask8000 n) == mask8000 n) = true
      · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop
        have hok : ((e + mask7FFF n) &&& mask8000 n) = mask8000 n := beq_iff_eq.mp hcond
        by_cases hpm : p = m
        · subst hpm
          have hwc_lt : ∀ i, slot16 wc i < 32768 := by
            intro i
            rw [hwc i]
            have hle : ((xs.drop i).take p).count false ≤ ((xs.drop i).take p).length :=
              List.count_le_length
            have htl : ((xs.drop i).take p).length ≤ p := List.length_take_le _ _
            omega
          have hd0_lt : ∀ i, slot16 d0 i < 32768 := by
            intro i
            dsimp [d0, wc1, mPow]
            rw [slot16_xor, slot16_div_pow]
            exact lt_32768_xor (hwc_lt i) (hwc_lt (i + p))
          have he_lt : ∀ i, slot16 e i < 32768 := by
            intro i
            dsimp [e, d1, d2, d3, d4, mPow]
            repeat rw [slot16_or]
            repeat rw [slot16_div_pow]
            exact lt_32768_or (hd0_lt i)
              (lt_32768_or (hd0_lt (i + p))
                (lt_32768_or (hd0_lt (i + p + p))
                  (lt_32768_or (hd0_lt (i + p + p + p)) (hd0_lt (i + p + p + p + p)))))
          have hne := swar_nonzero_slots he_lt hok st hst
          apply hne
          have hd0_zero : ∀ t : Nat, t < 5 → slot16 d0 (st + t * p) = 0 := by
            intro t ht
            dsimp [d0, wc1, mPow]
            rw [slot16_xor, slot16_div_pow, nat_xor_eq_zero_iff, hwc (st + t * p),
              hwc (st + t * p + p)]
            have hc : st + t * p + p = st + (t + 1) * p := by rw [Nat.succ_mul, Nat.add_assoc]
            rw [hc, hall t (by omega), hall (t + 1) (by omega)]
          dsimp [e, d1, d2, d3, d4, mPow]
          repeat rw [slot16_or]
          repeat rw [slot16_div_pow]
          have z0 : slot16 d0 st = 0 := by simpa using hd0_zero 0 (by decide)
          have z1 := hd0_zero 1 (by decide)
          have z2 := hd0_zero 2 (by decide)
          have z3 := hd0_zero 3 (by decide)
          have z4 := hd0_zero 4 (by decide)
          have hc1 : st + p = st + 1 * p := by omega
          have hc2 : st + p + p = st + 2 * p := by omega
          have hc3 : st + p + p + p = st + 3 * p := by omega
          have hc4 : st + p + p + p + p = st + 4 * p := by omega
          rw [hc4, z4, hc3, z3, hc2, z2, hc1, z1, z0]
          rfl
        · -- Advance to m + 1
          let bNext := bCur / 65536
          have hbNext : ∀ i, slot16 bNext i = ((xs.drop (i + m)).take 1).count false := by
            intro i
            dsimp [bNext]
            have hs : slot16 (bCur / 65536) i = slot16 bCur (i + 1) := (slot16_succ bCur i).symm
            rw [hs, hbCur (i + 1)]
            have heq_idx : i + 1 + (m - 1) = i + m := by omega
            rw [heq_idx]
          have hwcNext : ∀ i, slot16 (wc + bNext) i = ((xs.drop i).take (m + 1)).count false := by
            intro i
            rw [slot16_add_no_carry]
            · rw [hwc i, hbNext i]
              by_cases hlong : i + m < xs.length
              · have hsplit : (xs.drop i).take (m + 1) =
                    (xs.drop i).take m ++ ((xs.drop (i + m)).take 1) := by
                  have h1 : xs.drop i = (xs.drop i).take m ++ (xs.drop i).drop m :=
                    (List.take_append_drop m (xs.drop i)).symm
                  conv_lhs => rw [h1, List.take_append]
                  have htm : ((xs.drop i).take m).length = m := by simp; omega
                  rw [htm, List.take_of_length_le (by rw [htm]; omega), List.drop_drop]
                  have hm1s : m + 1 - m = 1 := by omega
                  rw [hm1s]
                rw [hsplit, List.count_append]
              · have hnil : xs.drop (i + m) = [] := List.drop_eq_nil_of_le (by omega)
                have hle_m : (xs.drop i).length ≤ m := by simp; omega
                have ht_m1 : (xs.drop i).take (m + 1) = xs.drop i :=
                  List.take_of_length_le (by omega)
                have ht_m : (xs.drop i).take m = xs.drop i :=
                  List.take_of_length_le hle_m
                rw [hnil, ht_m1, ht_m]
                simp
            · intro j _
              rw [hwc j, hbNext j]
              have hle1 : ((xs.drop j).take m).count false ≤ m :=
                Nat.le_trans List.count_le_length (List.length_take_le _ _)
              have hle2 : ((xs.drop (j + m)).take 1).count false ≤ 1 :=
                Nat.le_trans List.count_le_length (List.length_take_le _ _)
              omega
          have hmPowNext : mPow * 65536 = 65536 ^ (m + 1) := by
            dsimp [mPow]; rw [Nat.pow_succ]
          rw [hmPowNext] at hloop
          exact swarLoopSix_sound xs n r (m + 1) (wc + bNext) bNext (by omega) (by omega)
            hwcNext (by simpa using hbNext) hloop p (by omega) (by omega) st hst hall
      · have hcf : (((e + mask7FFF n) &&& mask8000 n) == mask8000 n) = false :=
          Bool.eq_false_iff.mpr hcond
        simp [hcf] at hloop

theorem checkSwarSix_sound (w : List Bool) (hchk : checkSwarSix w = true) :
    AvoidsAbelianPowersCyclically 6 (w.map boolToFin2) := by
  unfold checkSwarSix at hchk
  dsimp only at hchk
  by_cases hle1 : w.length ≤ 1
  · simp only [hle1, ↓reduceIte, beq_iff_eq] at hchk
    have hw : 0 < (w.map boolToFin2).length := by simp [hchk]
    refine ⟨hw, fun u m hPow _ => ?_⟩
    have hm := hPow.2.1
    simp [hchk]; omega
  · simp only [hle1, ↓reduceIte] at hchk
    by_cases hbig : 16000 ≤ w.length
    · simp [hbig] at hchk
    · simp only [hbig, ↓reduceIte] at hchk
      have hw0 : 0 < w.length := by omega
      have hw : 0 < (w.map boolToFin2).length := by simp; omega
      rw [avoidsAbelianPowersCyclically_iff_half_period 6 (by decide) (w.map boolToFin2) hw]
      simp only [List.length_map]
      set ww4 := (w ++ w) ++ (w ++ w)
      have hww4_len : ww4.length = 4 * w.length := by simp [ww4]; omega
      set b0 := packBits16 ww4
      intro m hm1 hm2 st hst hall
      have hnot := swarLoopSix_sound ww4 w.length (w.length / 2) 1 b0 b0
        (Nat.le_refl 1) (by omega)
        (fun i => packBits16_slot ww4 i)
        (fun i => by simpa using packBits16_slot ww4 i)
        (by simpa using hchk)
        m hm1 (by omega) st hst
      apply hnot
      intro j hj
      have hsub_eq : ∀ t : Nat, t < 6 →
          (((ww4.drop (st + t * m)).take m).map boolToFin2) =
            sliceInfinite (periodicWord (w.map boolToFin2) hw) (st + t * m) m := by
        intro t ht
        have htm_le : (st + t * m) + m ≤ ww4.length := by
          rw [hww4_len]
          have h1 : (t + 1) * m ≤ 6 * (w.length / 2) := Nat.mul_le_mul (by omega) hm2
          rw [Nat.succ_mul] at h1; omega
        apply List.ext_getElem
        · simp; omega
        · intro idx hidx1 hidx2
          have hidx_m : idx < m := by simp at hidx2; exact hidx2
          simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
            sliceInfinite, List.getElem_range, periodicWord, List.length_map]
          have hlt4 : (st + t * m) + idx < ww4.length := by omega
          have hrep : ww4 = (List.replicate 4 w).flatten := by
            simp [ww4, List.replicate, List.append_assoc]
          have hlt_rep : (st + t * m) + idx < ((List.replicate 4 w).flatten).length := by
            rw [← hrep]; exact hlt4
          have hget := replicate_flatten_getElem w hw0 4 ((st + t * m) + idx) hlt_rep
          exact congrArg boolToFin2 (by simpa [hrep] using hget)
      have hsj := hsub_eq j hj
      have hs0 := hsub_eq 0 (by decide)
      simp only [Nat.zero_mul, Nat.add_zero] at hs0
      have hcnt_eq : (sliceInfinite (periodicWord (w.map boolToFin2) hw) (st + j * m) m).count 0 =
          (sliceInfinite (periodicWord (w.map boolToFin2) hw) st m).count 0 := (hall j hj) 0
      rw [← hsj, ← hs0, count_zero_map_boolToFin2, count_zero_map_boolToFin2] at hcnt_eq
      exact hcnt_eq

/-! ## Literal 300-Bit Prefix of `τ^6(0)` and Certified Small Lengths `1 ≤ n ≤ 279` -/

/-- Literal 300-bit prefix of `τ^6(0)`. -/
def tauSmallBaseLit : List Bool :=
  [false, true, false, false, false, true, true, false, true, false, false, false, true, false, false,
   false, true, false, false, false, true, true, false, true, true, false, true, false, false, false,
   true, true, false, true, false, false, false, true, false, false, false, true, false, false, false,
   true, true, false, true, false, false, false, true, false, false, false, true, false, false, false,
   true, true, false, true, false, false, false, true, false, false, false, true, false, false, false,
   true, true, false, true, true, false, true, false, false, false, true, true, false, true, true,
   false, true, false, false, false, true, true, false, true, false, false, false, true, false, false,
   false, true, false, false, false, true, true, false, true, true, false, true, false, false, false,
   true, true, false, true, false, false, false, true, false, false, false, true, false, false, false,
   true, true, false, true, false, false, false, true, false, false, false, true, false, false, false,
   true, true, false, true, false, false, false, true, false, false, false, true, false, false, false,
   true, true, false, true, true, false, true, false, false, false, true, true, false, true, false,
   false, false, true, false, false, false, true, false, false, false, true, true, false, true, false,
   false, false, true, false, false, false, true, false, false, false, true, true, false, true, false,
   false, false, true, false, false, false, true, false, false, false, true, true, false, true, true,
   false, true, false, false, false, true, true, false, true, false, false, false, true, false, false,
   false, true, false, false, false, true, true, false, true, false, false, false, true, false, false,
   false, true, false, false, false, true, true, false, true, false, false, false, true, false, false,
   false, true, false, false, false, true, true, false, true, true, false, true, false, false, false,
   true, true, false, true, true, false, true, false, false, false, true, true, false, true, false]

/-- Precomputed witness shifts `s_n ∈ [0, 6]` for `1 ≤ n ≤ 279` (0-indexed: entry `n - 1` is `s_n`). -/
def smallShifts1To279 : List Nat :=
  [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 6, 0, 2, 2, 5, 2, 1, 0, 2, 0, 0, 0,
   1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1,
   0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 5, 5, 2, 3, 1, 4, 0, 0, 0, 3, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0,
   0, 0, 1, 0, 5, 0, 0, 0, 5, 0, 5, 2, 2, 2, 0, 0, 1, 1, 3, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0,
   0, 1, 0, 0, 0, 0, 5, 0, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
   0, 5, 5, 4, 3, 3, 2, 3, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 5, 4, 3, 3, 2, 2, 1, 1, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1,
   0, 1, 0, 0, 0, 0, 5, 0, 4, 4, 5, 3, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def checkShiftSliceSwar : Nat → List Nat → Bool
  | _, [] => true
  | n, s :: ss =>
      let g := buildG tauSmallBaseLit n s
      (g.length == n) && checkSwarSix g && checkShiftSliceSwar (n + 1) ss

theorem checkShiftSliceSwar_sound :
    ∀ (startN : Nat) (shifts : List Nat),
      checkShiftSliceSwar startN shifts = true →
      ∀ (d : Nat), d < shifts.length →
        ∃ w : List (Fin 2), w.length = startN + d ∧ AvoidsAbelianPowersCyclically 6 w
  | _, [], _, _, hd => nomatch hd
  | startN, s :: ss, hchk, d, hd => by
      simp only [checkShiftSliceSwar, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hlen, hav⟩, hrest⟩
      cases d with
      | zero =>
          simp only [Nat.add_zero]
          exact ⟨(buildG tauSmallBaseLit startN s).map boolToFin2,
            by simp [hlen],
            checkSwarSix_sound _ hav⟩
      | succ d' =>
          have hd' : d' < ss.length := Nat.lt_of_succ_lt_succ hd
          rcases checkShiftSliceSwar_sound (startN + 1) ss hrest d' hd' with ⟨w, hwlen, hwav⟩
          refine ⟨w, ?_, hwav⟩
          omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem cert_small_1_to_279 : checkShiftSliceSwar 1 smallShifts1To279 = true := by
  decide

set_option maxRecDepth 20000 in
theorem exists_cyclic_six_avoiding_of_lt_280 :
    ∀ n : Nat, 1 ≤ n → n < 280 →
      ∃ w : List (Fin 2), w.length = n ∧ AvoidsAbelianPowersCyclically 6 w := by
  intro n hlo hhi
  have hslen : smallShifts1To279.length = 279 := by decide
  rcases checkShiftSliceSwar_sound 1 smallShifts1To279 cert_small_1_to_279 (n - 1) (by omega) with
    ⟨w, hwl, hwa⟩
  refine ⟨w, ?_, hwa⟩
  omega

end TruthMines.Results.CyclicAbelianPowers
