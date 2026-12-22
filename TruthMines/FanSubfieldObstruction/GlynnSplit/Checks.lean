import TruthMines.Core.Combinatorics.VanDerWaerden.BitWindows
import TruthMines.FanSubfieldObstruction.GlynnFastWords
import TruthMines.FanSubfieldObstruction.GlynnSplitWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

open GlynnFast GlynnSplitWords GlynnPacked
open TruthMines.Core.Combinatorics.VanDerWaerden (low allBelow allBelow_spec)

/-- The three simultaneous matrix products in a split-row witness. -/
structure Products (a b q : Nat → Nat × Nat) (p undo l r : Nat → Nat) : Prop where
  left_eq : ∀ j : Fin 77, checkRow 210 (p j.val) (wide a) (l j.val) (wide q j.val)
  right_eq : ∀ j : Fin 77, checkRow 210 (p j.val) (wide b) (r j.val) (wide q j.val)
  inverse_eq : ∀ j : Fin 77, checkRow 77 (undo j.val) (wide q) 1 (unitWord j)
  nonzero : ∀ j : Fin 77, coeff (l j.val) ≠ 0 ∨ coeff (r j.val) ≠ 0

/-! ### SWAR bitmask primitives -/

private theorem low_eq (w : Nat) : low w = 2 ^ w - 1 := by
  rw [low, Nat.shiftLeft_eq, Nat.one_mul]

private theorem lt_two_pow_of_testBit {x n : Nat} (h : ∀ b, n ≤ b → x.testBit b = false) :
    x < 2 ^ n := by
  have hz : x >>> n = 0 := Nat.eq_of_testBit_eq fun k => by
    rw [Nat.testBit_shiftRight, Nat.zero_testBit]; exact h (n + k) (by omega)
  rw [Nat.shiftRight_eq_div_pow] at hz
  exact (Nat.div_eq_zero_iff.mp hz).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos n))

private def repFast (p u : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, c =>
    if c == 0 then 0
    else
      let half := repFast p u fuel (c / 2)
      let dbl := half ||| (half <<< (p * (c / 2)))
      if c % 2 == 0 then dbl else u ||| (dbl <<< p)

private def repVal (p c u : Nat) : Nat := repFast p u 8 c

private theorem testBit_add_shiftLeft (u v p b : Nat) (hu : u < 2 ^ p) :
    (u + (v <<< p)).testBit b = if b < p then u.testBit b else v.testBit (b - p) := by
  rw [Nat.shiftLeft_eq]
  by_cases hb : b < p
  · rw [ite_eq_left hb, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ p = (2 * 2 ^ (p - b - 1)) * 2 ^ b := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)]
    have hmul : v * (2 * 2 ^ (p - b - 1)) = 2 * (v * 2 ^ (p - b - 1)) := by ring
    rw [hmul, Nat.add_mul_mod_self_left]
  · rw [ite_eq_right hb, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ b = 2 ^ p * 2 ^ (b - p) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p),
        Nat.div_eq_of_lt hu, Nat.zero_add]

private theorem testBit_repFast (p u : Nat) (hu : u < 2 ^ p) :
    ∀ fuel c, c < 2 ^ fuel → ∀ b,
      (repFast p u fuel c).testBit b = (decide (b < p * c) && u.testBit (b % p)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c hc b
    have h0 : c = 0 := by omega
    subst h0; simp [repFast]
  | succ fuel ih =>
    intro c hc b
    unfold repFast
    by_cases h0 : c = 0
    · subst h0; simp
    · have hne0 : (c == 0) = false := beq_false_of_ne h0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : c / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      set m := c / 2
      have hih : ∀ t, (repFast p u fuel m).testBit t = (decide (t < p * m) && u.testBit (t % p)) :=
        ih m hhalf
      have hdbl : ∀ t, (repFast p u fuel m ||| (repFast p u fuel m <<< (p * m))).testBit t =
          (decide (t < p * (2 * m)) && u.testBit (t % p)) := by
        intro t
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, hih t, hih (t - p * m)]
        by_cases ht1 : t < p * m
        · have hnot : ¬ p * m ≤ t := by omega
          have ht2 : t < p * (2 * m) := by
            have : p * (2 * m) = p * m + p * m := by ring
            omega
          simp [ht1, hnot, ht2]
        · have hge : p * m ≤ t := Nat.le_of_not_lt ht1
          have hsub : t - p * m < p * m ↔ t < p * (2 * m) := by
            have : p * (2 * m) = p * m + p * m := by ring
            omega
          have hmod : (t - p * m) % p = t % p := by
            conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mul_mod_self_left]
          simp [ht1, hge, hsub, hmod]
      by_cases hev : c % 2 = 0
      · have h2m : 2 * m = c := by omega
        simp only [hev, beq_self_eq_true, ↓reduceIte, hdbl, h2m]
      · have hne : (c % 2 == 0) = false := beq_false_of_ne hev
        have h2m : 2 * m + 1 = c := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, hdbl]
        by_cases hb : b < p
        · have hnot : ¬ p ≤ b := by omega
          have hlt : b < p * c := by
            have : p * 1 ≤ p * c := Nat.mul_le_mul_left p (by omega)
            omega
          simp [hnot, hlt, Nat.mod_eq_of_lt hb]
        · have hge : p ≤ b := Nat.le_of_not_lt hb
          have hu0 : u.testBit b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) hge))
          have hsub : b - p < p * (2 * m) ↔ b < p * c := by
            have : p * c = p + p * (2 * m) := by rw [← h2m]; ring
            omega
          have hmod : (b - p) % p = b % p := by
            conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mod_right]
          simp [hu0, hge, hsub, hmod]

private theorem testBit_repVal (p c u b : Nat) (hc : c < 256) (hu : u < 2 ^ p) :
    (repVal p c u).testBit b = (decide (b < p * c) && u.testBit (b % p)) :=
  testBit_repFast p u hu 8 c hc b

local macro "repOnes% " p:num c:num w:num : term => do
  let p := p.getNat
  let c := c.getNat
  let w := w.getNat
  let u := (1 <<< w) - 1
  let mut acc := 0
  for i in [:c] do
    acc := acc ||| (u <<< (p * i))
  return Lean.quote acc

local macro "rep2Ones% " p1:num c1:num p2:num c2:num w:num : term => do
  let p1 := p1.getNat
  let c1 := c1.getNat
  let p2 := p2.getNat
  let c2 := c2.getNat
  let w := w.getNat
  let u := (1 <<< w) - 1
  let mut inner := 0
  for j in [:c2] do
    inner := inner ||| (u <<< (p2 * j))
  let mut acc := 0
  for i in [:c1] do
    acc := acc ||| (inner <<< (p1 * i))
  return Lean.quote acc

private def m12_6 : Nat := repOnes% 12 77 6
private def m12_4 : Nat := repOnes% 12 77 4
private def m12_2 : Nat := repOnes% 12 77 2
private def m12_1 : Nat := repOnes% 12 77 1
private def m924  : Nat := repOnes% 924 1 924
private def m1848 : Nat := repOnes% 1848 1 1848
private def m8x77 : Nat := repOnes% 308 8 77
private def mRow4 : Nat := repOnes% 2464 1 1232
private def mRow2 : Nat := repOnes% 7392 2 616
private def mRow1 : Nat := repOnes% 3696 4 308
private def mS128 : Nat := rep2Ones% 1848 8 3072 1 128
private def mS64  : Nat := rep2Ones% 1848 8 1536 2 64
private def mS32  : Nat := rep2Ones% 1848 8 768 3 32
private def mS16  : Nat := rep2Ones% 1848 8 384 5 16
private def mS8   : Nat := rep2Ones% 1848 8 192 10 8
private def mS4   : Nat := rep2Ones% 1848 8 96 20 4
private def mS2   : Nat := rep2Ones% 1848 8 48 39 2
private def mS1   : Nat := rep2Ones% 1848 8 24 77 1

private theorem m12_6_eq : m12_6 = repVal 12 77 (2 ^ 6 - 1) := by rw [← low_eq]; rfl
private theorem m12_4_eq : m12_4 = repVal 12 77 (2 ^ 4 - 1) := by rw [← low_eq]; rfl
private theorem m12_2_eq : m12_2 = repVal 12 77 (2 ^ 2 - 1) := by rw [← low_eq]; rfl
private theorem m12_1_eq : m12_1 = repVal 12 77 (2 ^ 1 - 1) := by rw [← low_eq]; rfl
private theorem m924_eq  : m924 = 2 ^ 924 - 1 := by rw [← low_eq]; rfl
private theorem m1848_eq : m1848 = 2 ^ 1848 - 1 := by rw [← low_eq]; rfl
private theorem m8x77_eq : m8x77 = repVal 308 8 (2 ^ 77 - 1) := by rw [← low_eq]; rfl
private theorem mRow4_eq : mRow4 = repVal 2464 1 (2 ^ 1232 - 1) := by rw [← low_eq]; rfl
private theorem mRow2_eq : mRow2 = repVal 7392 2 (2 ^ 616 - 1) := by rw [← low_eq]; rfl
private theorem mRow1_eq : mRow1 = repVal 3696 4 (2 ^ 308 - 1) := by rw [← low_eq]; rfl
private theorem mS128_eq : mS128 = repVal 1848 8 (repVal 3072 1 (2 ^ 128 - 1)) := by rw [← low_eq]; rfl
private theorem mS64_eq  : mS64  = repVal 1848 8 (repVal 1536 2 (2 ^ 64 - 1)) := by rw [← low_eq]; rfl
private theorem mS32_eq  : mS32  = repVal 1848 8 (repVal 768 3 (2 ^ 32 - 1)) := by rw [← low_eq]; rfl
private theorem mS16_eq  : mS16  = repVal 1848 8 (repVal 384 5 (2 ^ 16 - 1)) := by rw [← low_eq]; rfl
private theorem mS8_eq   : mS8   = repVal 1848 8 (repVal 192 10 (2 ^ 8 - 1)) := by rw [← low_eq]; rfl
private theorem mS4_eq   : mS4   = repVal 1848 8 (repVal 96 20 (2 ^ 4 - 1)) := by rw [← low_eq]; rfl
private theorem mS2_eq   : mS2   = repVal 1848 8 (repVal 48 39 (2 ^ 2 - 1)) := by rw [← low_eq]; rfl
private theorem mS1_eq   : mS1   = repVal 1848 8 (repVal 24 77 (2 ^ 1 - 1)) := by rw [← low_eq]; rfl

/-! ### SWAR 8-row wide encoding verifier -/

private def spreadStep (x mask sh1 sh2 : Nat) : Nat :=
  (x &&& mask) ||| (((x >>> sh1) &&& mask) <<< sh2)

private def spreadHalf (x0 : Nat) : Nat :=
  let x := spreadStep x0 mRow4 1232 7392
  let x := spreadStep x mRow2 616 3696
  let x := spreadStep x mRow1 308 1848
  let x := spreadStep x mS128 128 1536
  let x := spreadStep x mS64 64 768
  let x := spreadStep x mS32 32 384
  let x := spreadStep x mS16 16 192
  let x := spreadStep x mS8 8 96
  let x := spreadStep x mS4 4 48
  let x := spreadStep x mS2 2 24
  spreadStep x mS1 1 12

private def spreadBlock8 (c8 : Nat) : Nat :=
  let re1 := c8 &&& m8x77
  let re2 := ((c8 >>> 77) &&& m8x77) &&& (m8x77 ^^^ re1)
  let im1 := (c8 >>> 154) &&& m8x77
  let im2 := ((c8 >>> 231) &&& m8x77) &&& (m8x77 ^^^ im1)
  spreadHalf (re1 ||| (im1 <<< 77)) ||| (spreadHalf (re2 ||| (im2 <<< 77)) <<< 1)

def checkWideBlocks (blocks : Nat → Nat × Nat) : Nat → Bool
  | 0 => true
  | q + 1 =>
    let b := blocks q
    (b.2 == spreadBlock8 b.1) && checkWideBlocks blocks q

private theorem checkWideBlocks_at (blocks : Nat → Nat × Nat) (m q : Nat)
    (h : checkWideBlocks blocks m = true) (hq : q < m) :
    (blocks q).2 = spreadBlock8 (blocks q).1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkWideBlocks, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem two_pow_sub_one_lt {w p : Nat} (h : w ≤ p) : 2 ^ w - 1 < 2 ^ p :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) (by decide)) (Nat.pow_le_pow_right (by decide) h)

private theorem div_two_mul_eq (u m : Nat) : u / (2 * m) = (u / m) / 2 := by
  rw [Nat.mul_comm 2 m, Nat.div_div_eq_div_mul]

private theorem mod_two_mul_eq (u m : Nat) :
    u % (2 * m) = if (u / m) % 2 = 0 then u % m else m + u % m := by
  have h1 : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  have h2 : u / m = 2 * (u / m / 2) + (u / m) % 2 := (Nat.div_add_mod (u / m) 2).symm
  by_cases hm : m = 0
  · subst hm; simp
  · have hlt : u % m < m := Nat.mod_lt u (Nat.pos_of_ne_zero hm)
    by_cases he : (u / m) % 2 = 0
    · rw [ite_eq_left he]
      have hu : u = (2 * m) * (u / m / 2) + u % m := by
        calc u = m * (2 * (u / m / 2) + 0) + u % m := by rw [← he, ← h2, ← h1]
          _ = (2 * m) * (u / m / 2) + u % m := by ring
      conv_lhs => rw [hu]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right he]
      have ho : (u / m) % 2 = 1 := by omega
      have hu : u = (2 * m) * (u / m / 2) + (m + u % m) := by
        calc u = m * (2 * (u / m / 2) + 1) + u % m := by rw [← ho, ← h2, ← h1]
          _ = (2 * m) * (u / m / 2) + (m + u % m) := by ring
      conv_lhs => rw [hu]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem testBit_m2 (s cnt : Nat) (hs : 0 < s) (hcnt : cnt < 256)
    (hfit : 24 * s * (cnt - 1) + s ≤ 1848) (b : Nat) :
    (repVal 1848 8 (repVal (24 * s) cnt (2 ^ s - 1))).testBit b =
      (decide (b < 14784) && decide (b % 1848 < 24 * s * cnt) && decide ((b % 1848) % (24 * s) < s)) := by
  have hu : 2 ^ s - 1 < 2 ^ (24 * s) := two_pow_sub_one_lt (by omega)
  have hinner : repVal (24 * s) cnt (2 ^ s - 1) < 2 ^ 1848 := by
    refine lt_two_pow_of_testBit fun t ht => ?_
    rw [testBit_repVal (24 * s) cnt _ t hcnt hu, Nat.testBit_two_pow_sub_one]
    by_cases hlt : t < 24 * s * cnt
    · have hcnt_pos : 0 < cnt := by
        rcases cnt with _ | k
        · simp at hlt
        · exact Nat.succ_pos k
      have hsub : 24 * s * (cnt - 1) + 24 * s = 24 * s * cnt := by
        have : cnt - 1 + 1 = cnt := by omega
        calc 24 * s * (cnt - 1) + 24 * s = 24 * s * (cnt - 1 + 1) := by ring
          _ = 24 * s * cnt := by rw [this]
      have hge_q : cnt - 1 ≤ t / (24 * s) := by
        by_contra hltq
        have h1 : t / (24 * s) + 1 ≤ cnt - 1 := by omega
        have h2 : 24 * s * (t / (24 * s)) + t % (24 * s) = t := Nat.div_add_mod t (24 * s)
        have h3 : t % (24 * s) < 24 * s := Nat.mod_lt t (by omega)
        have h4 : 24 * s * (t / (24 * s) + 1) ≤ 24 * s * (cnt - 1) := Nat.mul_le_mul_left _ h1
        have h5 : 24 * s * (t / (24 * s) + 1) = 24 * s * (t / (24 * s)) + 24 * s := by ring
        omega
      have heq_q : t / (24 * s) = cnt - 1 := by
        have h2 : 24 * s * (t / (24 * s)) ≤ t := by
          have := Nat.div_add_mod t (24 * s); omega
        by_contra hne
        have h1 : cnt ≤ t / (24 * s) := by omega
        have h3 : 24 * s * cnt ≤ 24 * s * (t / (24 * s)) := Nat.mul_le_mul_left _ h1
        omega
      have h2 : 24 * s * (cnt - 1) + t % (24 * s) = t := by
        rw [← heq_q]; exact Nat.div_add_mod t (24 * s)
      have hnot : ¬ t % (24 * s) < s := by omega
      simp [hlt, hnot]
    · simp [hlt]
  rw [testBit_repVal 1848 8 _ b (by decide) hinner,
      testBit_repVal (24 * s) cnt _ (b % 1848) hcnt hu,
      Nat.testBit_two_pow_sub_one]
  simp [Bool.and_assoc]

private theorem testBit_spread_step (x : Nat) (s cnt : Nat) (hs : 0 < s) (hs128 : s ≤ 128)
    (hcnt_lt : cnt < 256) (hcnt : 154 ≤ 2 * s * cnt) (hfit : 24 * s * (cnt - 1) + s ≤ 1848)
    (hrem1848 : 1848 % (24 * s) = 0 ∨ 2 * s ≤ 1848 % (24 * s))
    (f : Nat → Nat → Bool)
    (hx : ∀ b, x.testBit b =
      (decide (b < 14784) &&
       let r := b / 1848; let u := b % 1848
       let g := u / (24 * s); let off := u % (24 * s)
       let k := 2 * s * g + off
       decide (off < 2 * s) && decide (k < 154) && f r k)) :
    let m := repVal 1848 8 (repVal (24 * s) cnt (2 ^ s - 1))
    ∀ b, (spreadStep x m s (12 * s)).testBit b =
      (decide (b < 14784) &&
       let r := b / 1848; let u := b % 1848
       let g := u / (12 * s); let off := u % (12 * s)
       let k := s * g + off
       decide (off < s) && decide (k < 154) && f r k) := by
  intro m b
  unfold spreadStep
  have hm : ∀ t, m.testBit t =
      (decide (t < 14784) && decide (t % 1848 < 24 * s * cnt) && decide ((t % 1848) % (24 * s) < s)) :=
    testBit_m2 s cnt hs hcnt_lt hfit
  have h12_lt : 12 * s < 1848 := by omega
  have h24 : 24 * s = 2 * (12 * s) := by ring
  -- Wrap helper: whenever `t % 1848 ≥ 1848 - 12 * s`, `x.testBit (s + t) && m.testBit t = false`
  have hwrap : ∀ t, t < 14784 → 1848 - 12 * s ≤ t % 1848 →
      (x.testBit (s + t) && m.testBit t) = false := by
    intro t ht_lt ht_ge
    rw [hm t]
    by_cases hmo : (t % 1848) % (24 * s) < s
    · set u0 := t % 1848
      have hu0_lt : u0 < 1848 := Nat.mod_lt t (by omega)
      have hu0_s_lt : u0 + s < 1848 := by
        by_contra hge
        have hge' : 1848 - s ≤ u0 := by omega
        have hmod_ge : s ≤ u0 % (24 * s) := by
          have h18 := (Nat.div_add_mod 1848 (24 * s)).symm
          rcases hrem1848 with hz | h2s
          · rw [hz, Nat.add_zero] at h18
            have hq_pos : 0 < 1848 / (24 * s) := by
              by_contra hq0
              have hq_eq : 1848 / (24 * s) = 0 := Nat.eq_zero_of_not_pos hq0
              rw [hq_eq, Nat.mul_zero] at h18; omega
            have hu0_eq : u0 = 24 * s * (1848 / (24 * s) - 1) + (24 * s - (1848 - u0)) := by
              have hstep : 24 * s * (1848 / (24 * s) - 1) + 24 * s = 1848 := by
                have : 1848 / (24 * s) - 1 + 1 = 1848 / (24 * s) := by omega
                calc 24 * s * (1848 / (24 * s) - 1) + 24 * s
                    = 24 * s * (1848 / (24 * s) - 1 + 1) := by ring
                  _ = 24 * s * (1848 / (24 * s)) := by rw [this]
                  _ = 1848 := h18.symm
              omega
            rw [hu0_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hr_lt : 1848 % (24 * s) < 24 * s := Nat.mod_lt 1848 (by omega)
            have hu0_eq : u0 = 24 * s * (1848 / (24 * s)) + (1848 % (24 * s) - (1848 - u0)) := by
              omega
            rw [hu0_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
        omega
      rw [hx (s + t)]
      have hst_mod : (s + t) % 1848 = u0 + s := by
        have ht_eq : t = 1848 * (t / 1848) + u0 := (Nat.div_add_mod t 1848).symm
        have hst_eq : s + t = 1848 * (t / 1848) + (u0 + s) := by omega
        rw [hst_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hu0_s_lt]
      set g0 := u0 / (24 * s)
      set off0 := u0 % (24 * s)
      have hu0_eq : u0 = 24 * s * g0 + off0 := (Nat.div_add_mod u0 (24 * s)).symm
      have hus_eq : u0 + s = 24 * s * g0 + (off0 + s) := by omega
      have hdiv_us : (u0 + s) / (24 * s) = g0 := by
        rw [hus_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod_us : (u0 + s) % (24 * s) = off0 + s := by
        rw [hus_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hk_ge : 154 ≤ 2 * s * g0 + (off0 + s) := by
        have h12k : 12 * (2 * s * g0 + (off0 + s)) = u0 + 12 * s + 11 * off0 := by
          calc 12 * (2 * s * g0 + (off0 + s))
              = (24 * s * g0 + off0) + 12 * s + 11 * off0 := by ring
            _ = u0 + 12 * s + 11 * off0 := by rw [← hu0_eq]
        omega
      have hnotk : ¬ 2 * s * g0 + (off0 + s) < 154 := by omega
      simp [hst_mod, hdiv_us, hmod_us, hnotk]
    · simp [hmo]
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
      hx b, hm b]
  by_cases hb : b < 14784
  · set r := b / 1848
    set u := b % 1848
    have hu_lt : u < 1848 := Nat.mod_lt b (by omega)
    have hb_eq : b = 1848 * r + u := (Nat.div_add_mod b 1848).symm
    set g1 := u / (12 * s)
    set off1 := u % (12 * s)
    change _ = (decide (b < 14784) &&
      (decide (off1 < s) && decide (s * g1 + off1 < 154) && f r (s * g1 + off1)))
    have hoff1_lt : off1 < 12 * s := Nat.mod_lt u (by omega)
    have hu_eq : u = 12 * s * g1 + off1 := (Nat.div_add_mod u (12 * s)).symm
    by_cases hoff : off1 < s
    · by_cases hev : g1 % 2 = 0
      · have hg2 : u / (24 * s) = g1 / 2 := by rw [h24, div_two_mul_eq]
        have hoff2 : u % (24 * s) = off1 := by rw [h24, mod_two_mul_eq, ite_eq_left hev]
        have hk_eq : 2 * s * (u / (24 * s)) + u % (24 * s) = s * g1 + off1 := by
          rw [hg2, hoff2]
          have hg1 : 2 * (g1 / 2) = g1 := by omega
          calc 2 * s * (g1 / 2) + off1 = s * (2 * (g1 / 2)) + off1 := by ring
            _ = s * g1 + off1 := by rw [hg1]
        have hright_false : (decide (12 * s ≤ b) &&
            (x.testBit (s + (b - 12 * s)) && m.testBit (b - 12 * s))) = false := by
          by_cases h12 : 12 * s ≤ b
          · by_cases hu12 : 12 * s ≤ u
            · rw [hm (b - 12 * s)]
              have hrem : (b - 12 * s) % 1848 = u - 12 * s := by
                have : b - 12 * s = 1848 * r + (u - 12 * s) := by omega
                rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have hg1_pos : 1 ≤ g1 := by
                by_contra h0
                have hg0 : g1 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
                rw [hg0, Nat.mul_zero, Nat.zero_add] at hu_eq; omega
              have hu_sub : u - 12 * s = 12 * s * (g1 - 1) + off1 := by
                have : 12 * s * (g1 - 1) + 12 * s = 12 * s * g1 := by
                  have h1 : g1 - 1 + 1 = g1 := by omega
                  calc 12 * s * (g1 - 1) + 12 * s = 12 * s * (g1 - 1 + 1) := by ring
                    _ = 12 * s * g1 := by rw [h1]
                omega
              have hdiv_sub : (u - 12 * s) / (12 * s) = g1 - 1 := by
                rw [hu_sub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hoff1_lt, Nat.add_zero]
              have hodd : ¬ (g1 - 1) % 2 = 0 := by omega
              have hmod24 : (u - 12 * s) % (24 * s) = 12 * s + off1 := by
                rw [h24, mod_two_mul_eq, hdiv_sub, ite_eq_right hodd,
                    hu_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff1_lt]
              have hnot : ¬ (b - 12 * s) % 1848 % (24 * s) < s := by rw [hrem, hmod24]; omega
              simp [h12, hnot]
            · have hr_pos : 1 ≤ r := by
                by_contra h0
                have hr0 : r = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
                omega
              have hrem : (b - 12 * s) % 1848 = 1848 - 12 * s + u := by
                have : b - 12 * s = 1848 * (r - 1) + (1848 - 12 * s + u) := by omega
                rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have hw := hwrap (b - 12 * s) (by omega) (by omega)
              simp [h12, hw]
          · simp [h12]
        rw [hright_false, Bool.or_false]
        by_cases hk : s * g1 + off1 < 154
        · have hu_lt_cnt : u < 24 * s * cnt := by
            calc u = 12 * (s * g1) + off1 := by rw [hu_eq]; ring
              _ ≤ 12 * (s * g1 + off1) := by omega
              _ < 12 * 154 := by omega
              _ ≤ 12 * (2 * s * cnt) := Nat.mul_le_mul_left 12 hcnt
              _ = 24 * s * cnt := by ring
          dsimp only
          rw [hk_eq, hoff2]
          simp only [hb, hoff, hk, hu_lt_cnt, show off1 < 2 * s by omega,
                     decide_true, Bool.true_and, Bool.and_true]
        · dsimp only
          rw [hk_eq, hoff2]
          simp only [hb, hoff, hk, decide_true, decide_false,
                     Bool.and_false, Bool.false_and, Bool.true_and]
      · have hoff2 : u % (24 * s) = 12 * s + off1 := by rw [h24, mod_two_mul_eq, ite_eq_right hev]
        have hleft_false : ¬ u % (24 * s) < s := by rw [hoff2]; omega
        have hg1_pos : 1 ≤ g1 := by
          cases h : g1 with
          | zero => simp [h] at hev
          | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
        have hu12 : 12 * s ≤ u := by
          have : 12 * s * 1 ≤ 12 * s * g1 := Nat.mul_le_mul_left _ hg1_pos
          omega
        have h12 : 12 * s ≤ b := by omega
        have hlt_m : b - 12 * s < 14784 := by omega
        have hrem_m : (b - 12 * s) % 1848 = u - 12 * s := by
          have : b - 12 * s = 1848 * r + (u - 12 * s) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hu_sub : u - 12 * s = 24 * s * (g1 / 2) + off1 := by
          have hg1 : 2 * (g1 / 2) + 1 = g1 := by omega
          have : 12 * s * g1 = 24 * s * (g1 / 2) + 12 * s := by
            calc 12 * s * g1 = 12 * s * (2 * (g1 / 2) + 1) := by rw [hg1]
              _ = 24 * s * (g1 / 2) + 12 * s := by ring
          omega
        have hmod_m : (u - 12 * s) % (24 * s) = off1 := by
          rw [hu_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hsb_lt : s + (b - 12 * s) < 14784 := by omega
        have hsb_eq : s + (b - 12 * s) = 1848 * r + (u - 11 * s) := by omega
        have hsb_r : (s + (b - 12 * s)) / 1848 = r := by
          rw [hsb_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hsb_u : (s + (b - 12 * s)) % 1848 = u - 11 * s := by
          rw [hsb_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hu_sub11 : u - 11 * s = 24 * s * (g1 / 2) + (s + off1) := by omega
        have hsb_g : (u - 11 * s) / (24 * s) = g1 / 2 := by
          rw [hu_sub11, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (show s + off1 < 24 * s by omega), Nat.add_zero]
        have hsb_off : (u - 11 * s) % (24 * s) = s + off1 := by
          rw [hu_sub11, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hk_eq : 2 * s * (g1 / 2) + (s + off1) = s * g1 + off1 := by
          have hg1 : 2 * (g1 / 2) + 1 = g1 := by omega
          calc 2 * s * (g1 / 2) + (s + off1) = s * (2 * (g1 / 2) + 1) + off1 := by ring
            _ = s * g1 + off1 := by rw [hg1]
        rw [hx (s + (b - 12 * s)), hm (b - 12 * s)]
        by_cases hk : s * g1 + off1 < 154
        · have hu_m_lt : u - 12 * s < 24 * s * cnt := by
            calc u - 12 * s ≤ u := Nat.sub_le _ _
              _ = 12 * (s * g1) + off1 := by rw [hu_eq]; ring
              _ ≤ 12 * (s * g1 + off1) := by omega
              _ < 12 * 154 := by omega
              _ ≤ 12 * (2 * s * cnt) := Nat.mul_le_mul_left 12 hcnt
              _ = 24 * s * cnt := by ring
          dsimp only
          simp only [hb, hleft_false, h12, hlt_m, hrem_m, hmod_m, hu_m_lt, hoff,
                hsb_lt, hsb_r, hsb_u, hsb_g, hsb_off, hk_eq, hk, show s + off1 < 2 * s by omega,
                decide_true, decide_false, Bool.and_false, Bool.false_or, Bool.true_and, Bool.and_true]
        · dsimp only
          simp only [hb, hleft_false, h12, hlt_m, hrem_m, hmod_m, hoff,
                hsb_lt, hsb_r, hsb_u, hsb_g, hsb_off, hk_eq, hk,
                decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and]
    · have hleft_false : ¬ u % (24 * s) < s := by
        rw [h24, mod_two_mul_eq]; split_ifs <;> omega
      have hright_false : (decide (12 * s ≤ b) &&
          (x.testBit (s + (b - 12 * s)) && m.testBit (b - 12 * s))) = false := by
        by_cases h12 : 12 * s ≤ b
        · by_cases hu12 : 12 * s ≤ u
          · rw [hm (b - 12 * s)]
            have hrem : (b - 12 * s) % 1848 = u - 12 * s := by
              have : b - 12 * s = 1848 * r + (u - 12 * s) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hnot : ¬ (u - 12 * s) % (24 * s) < s := by
              have hg1_pos : 1 ≤ g1 := by
                by_contra h0
                have hg0 : g1 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
                rw [hg0, Nat.mul_zero, Nat.zero_add] at hu_eq; omega
              have hu_sub : u - 12 * s = 12 * s * (g1 - 1) + off1 := by
                have : 12 * s * (g1 - 1) + 12 * s = 12 * s * g1 := by
                  have h1 : g1 - 1 + 1 = g1 := by omega
                  calc 12 * s * (g1 - 1) + 12 * s = 12 * s * (g1 - 1 + 1) := by ring
                    _ = 12 * s * g1 := by rw [h1]
                omega
              have hmod12 : (u - 12 * s) % (12 * s) = off1 := by
                rw [hu_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff1_lt]
              rw [h24, mod_two_mul_eq, hmod12]; split_ifs <;> omega
            simp [h12, hrem, hnot]
          · have hr_pos : 1 ≤ r := by
              by_contra h0
              have hr0 : r = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
              omega
            have hrem : (b - 12 * s) % 1848 = 1848 - 12 * s + u := by
              have : b - 12 * s = 1848 * (r - 1) + (1848 - 12 * s + u) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hw := hwrap (b - 12 * s) (by omega) (by omega)
            simp [h12, hw]
        · simp [h12]
      dsimp only
      simp only [hb, hoff, hleft_false, hright_false,
                 decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
  · have hright_false : (decide (12 * s ≤ b) &&
        (x.testBit (s + (b - 12 * s)) && m.testBit (b - 12 * s))) = false := by
      by_cases h12 : 12 * s ≤ b
      · by_cases hlt : b - 12 * s < 14784
        · have hmod : (b - 12 * s) % 1848 = 1848 - 12 * s + (b - 14784) := by
            have : b - 12 * s = 1848 * 7 + (1848 - 12 * s + (b - 14784)) := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hw := hwrap (b - 12 * s) hlt (by omega)
          simp [h12, hw]
        · rw [hm (b - 12 * s)]; simp [h12, hlt]
      · simp [h12]
    simp only [hb, hright_false, decide_false, Bool.false_and, Bool.or_false]

private theorem testBit_row_expand (x0 : Nat) (f : Nat → Nat → Bool)
    (hx0 : ∀ b, x0.testBit b = (decide (b < 2464) && decide (b % 308 < 154) && f (b / 308) (b % 308))) :
    ∀ b, (spreadStep (spreadStep (spreadStep x0 mRow4 1232 7392) mRow2 616 3696) mRow1 308 1848).testBit b =
      (decide (b < 14784) &&
       let r := b / 1848; let u := b % 1848
       let g := u / 3072; let off := u % 3072
       let k := 256 * g + off
       decide (off < 256) && decide (k < 154) && f r k) := by
  let x1 := spreadStep x0 mRow4 1232 7392
  let x2 := spreadStep x1 mRow2 616 3696
  let x3 := spreadStep x2 mRow1 308 1848
  change ∀ b, x3.testBit b = _
  have hx1 : ∀ b, x1.testBit b =
      (decide (b < 14784) &&
       decide (b % 7392 < 1232) &&
       decide ((b % 7392) % 308 < 154) &&
       f (4 * (b / 7392) + (b % 7392) / 308) ((b % 7392) % 308)) := by
    intro b
    have hm4 : ∀ t, mRow4.testBit t = decide (t < 1232) := by
      intro t
      rw [mRow4_eq, testBit_repVal 2464 1 _ t (by decide) (two_pow_sub_one_lt (by decide)), Nat.testBit_two_pow_sub_one]
      by_cases h1 : t < 1232
      · simp [h1, show t < 2464 by omega, Nat.mod_eq_of_lt (show t < 2464 by omega)]
      · by_cases h2 : t < 2464
        · simp [h1, h2, Nat.mod_eq_of_lt h2]
        · simp [h1, h2]
    dsimp only [x1, spreadStep]
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
        Nat.testBit_shiftRight, hx0, hx0, hm4, hm4]
    by_cases h1 : b < 1232
    · have h2 : ¬ 7392 ≤ b := by omega
      have h3 : b < 2464 := by omega
      have h4 : b < 14784 := by omega
      simp [h1, h2, h3, h4, Nat.div_eq_of_lt (show b < 7392 by omega),
            Nat.mod_eq_of_lt (show b < 7392 by omega)]
    · by_cases h2 : 7392 ≤ b ∧ b < 8624
      · have hlt : b < 14784 := by omega
        have hdiv7 : b / 7392 = 1 := by omega
        have hmod7 : b % 7392 = b - 7392 := by omega
        have hsum : 1232 + (b - 7392) < 2464 := by omega
        have hmod308 : (1232 + (b - 7392)) % 308 = (b - 7392) % 308 := by omega
        have hdiv308 : (1232 + (b - 7392)) / 308 = 4 + (b - 7392) / 308 := by omega
        simp [h1, h2.1, show b - 7392 < 1232 by omega, hlt, hdiv7, hmod7, hsum, hmod308, hdiv308]
      · have hnot : ¬ (b < 14784 ∧ b % 7392 < 1232) := by omega
        by_cases hge : 7392 ≤ b
        · have hnot2 : ¬ b - 7392 < 1232 := by omega
          simp [h1, hge, hnot2]
          by_cases hlt : b < 14784
          · have : ¬ b % 7392 < 1232 := by omega
            simp [hlt, this]
          · simp [hlt]
        · simp [h1, hge]
          have : ¬ b % 7392 < 1232 := by omega
          simp [this]
  have hx2 : ∀ b, x2.testBit b =
      (decide (b < 14784) &&
       decide (b % 3696 < 616) &&
       decide ((b % 3696) % 308 < 154) &&
       f (2 * (b / 3696) + (b % 3696) / 308) ((b % 3696) % 308)) := by
    intro b
    have hm2 : ∀ t, mRow2.testBit t = (decide (t < 14784) && decide (t % 7392 < 616)) := by
      intro t
      rw [mRow2_eq, testBit_repVal 7392 2 _ t (by decide) (two_pow_sub_one_lt (by decide)), Nat.testBit_two_pow_sub_one]
    dsimp only [x2, spreadStep]
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
        Nat.testBit_shiftRight, hx1, hx1, hm2, hm2]
    by_cases hb : b < 14784
    · by_cases hu : b % 3696 < 616
      · by_cases hev : (b / 3696) % 2 = 0
        · have hmod7 : b % 7392 = b % 3696 := by omega
          have hdiv7 : b / 7392 = (b / 3696) / 2 := by omega
          have hrf : (decide (3696 ≤ b) && (x1.testBit (616 + (b - 3696)) && mRow2.testBit (b - 3696))) = false := by
            by_cases h36 : 3696 ≤ b
            · rw [hm2 (b - 3696)]
              have : ¬ (b - 3696) % 7392 < 616 := by omega
              simp [h36, this]
            · simp [h36]
          have hrf' : (decide (3696 ≤ b) &&
              ((decide (616 + (b - 3696) < 14784) && decide ((616 + (b - 3696)) % 7392 < 1232) &&
                decide (((616 + (b - 3696)) % 7392) % 308 < 154) &&
                f (4 * ((616 + (b - 3696)) / 7392) + ((616 + (b - 3696)) % 7392) / 308)
                  (((616 + (b - 3696)) % 7392) % 308)) &&
               (decide (b - 3696 < 14784) && decide ((b - 3696) % 7392 < 616)))) = false := by
            simpa only [hx1, hm2] using hrf
          rw [hrf', Bool.or_false]
          have h42 : 4 * (b / 7392) = 2 * (b / 3696) := by omega
          simp [hb, hu, hmod7, show b % 3696 < 1232 by omega, h42]
        · have h36 : 3696 ≤ b := by omega
          have hmod7 : b % 7392 = 3696 + b % 3696 := by omega
          have hnot7 : ¬ b % 7392 < 616 := by omega
          have hlt' : b - 3696 < 14784 := by omega
          have hm7' : (b - 3696) % 7392 = b % 3696 := by omega
          have hs_lt : 616 + (b - 3696) < 14784 := by omega
          have hs_m7 : (616 + (b - 3696)) % 7392 = 616 + b % 3696 := by omega
          have hs_d7 : (616 + (b - 3696)) / 7392 = (b / 3696) / 2 := by omega
          have hs_m308 : (616 + b % 3696) % 308 = (b % 3696) % 308 := by omega
          have hs_d308 : 4 * ((b / 3696) / 2) + (616 + b % 3696) / 308 =
              2 * (b / 3696) + (b % 3696) / 308 := by omega
          simp [hb, hu, hnot7, h36, hlt', hm7', hs_lt, hs_m7, hs_d7, hs_m308, hs_d308,
                show 616 + b % 3696 < 1232 by omega]
      · have hnl : ¬ b % 7392 < 616 := by omega
        have hnr : ¬ (3696 ≤ b ∧ (b - 3696) % 7392 < 616) := by omega
        by_cases h36 : 3696 ≤ b
        · have hnr' : ¬ (b - 3696) % 7392 < 616 := by omega
          simp [hb, hu, hnl, h36, hnr']
        · simp [hb, hu, hnl, h36]
    · have hnr : ¬ (3696 ≤ b ∧ b - 3696 < 14784 ∧ (b - 3696) % 7392 < 616) := by omega
      by_cases h36 : 3696 ≤ b
      · by_cases hlt' : b - 3696 < 14784
        · have hnr' : ¬ (b - 3696) % 7392 < 616 := by omega
          simp [hb, h36, hlt', hnr']
        · simp [hb, h36, hlt']
      · simp [hb, h36]
  intro b
  have hm1 : ∀ t, mRow1.testBit t = (decide (t < 14784) && decide (t % 3696 < 308)) := by
    intro t
    rw [mRow1_eq, testBit_repVal 3696 4 _ t (by decide) (two_pow_sub_one_lt (by decide)), Nat.testBit_two_pow_sub_one]
  dsimp only [x3, spreadStep]
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
      Nat.testBit_shiftRight, hx2, hx2, hm1, hm1]
  by_cases hb : b < 14784
  · have hu_lt : b % 1848 < 1848 := Nat.mod_lt b (by omega)
    have hg0 : (b % 1848) / 3072 = 0 := Nat.div_eq_of_lt (by omega)
    have hoff0 : (b % 1848) % 3072 = b % 1848 := Nat.mod_eq_of_lt (by omega)
    by_cases hu : b % 1848 < 154
    · by_cases hev : (b / 1848) % 2 = 0
      · have hm36 : b % 3696 = b % 1848 := by omega
        have hd36 : 2 * (b / 3696) = b / 1848 := by omega
        have hrf : ¬ (1848 ≤ b ∧ (b - 1848) % 3696 < 308) := by omega
        by_cases h18 : 1848 ≤ b
        · have hrf' : ¬ (b - 1848) % 3696 < 308 := by omega
          simp [hb, hg0, hoff0, hu, show b % 1848 < 256 by omega, hm36,
                show b % 1848 < 616 by omega, show b % 1848 < 308 by omega,
                Nat.div_eq_of_lt (show b % 1848 < 308 by omega),
                Nat.mod_eq_of_lt (show b % 1848 < 308 by omega), hd36, h18, hrf']
        · simp [hb, hg0, hoff0, hu, show b % 1848 < 256 by omega, hm36,
                show b % 1848 < 616 by omega, show b % 1848 < 308 by omega,
                Nat.div_eq_of_lt (show b % 1848 < 308 by omega),
                Nat.mod_eq_of_lt (show b % 1848 < 308 by omega), hd36, h18]
      · have h18 : 1848 ≤ b := by omega
        have hnl : ¬ b % 3696 < 308 := by omega
        have hlt' : b - 1848 < 14784 := by omega
        have hm36' : (b - 1848) % 3696 = b % 1848 := by omega
        have hs_lt : 308 + (b - 1848) < 14784 := by omega
        have hs_m36 : (308 + (b - 1848)) % 3696 = 308 + b % 1848 := by omega
        have hs_d36 : 2 * ((308 + (b - 1848)) / 3696) + (308 + b % 1848) / 308 = b / 1848 := by omega
        have hs_m308 : (308 + b % 1848) % 308 = b % 1848 := by omega
        have hs_div : (308 + b % 1848) / 308 = 1 := by omega
        have hs_d36' : 2 * ((308 + (b - 1848)) / 3696) + 1 = b / 1848 := by omega
        simp only [hb, hg0, hoff0, hu, show b % 1848 < 256 by omega, hnl, h18, hlt', hm36',
              show b % 1848 < 308 by omega, hs_lt, hs_m36,
              show 308 + b % 1848 < 616 by omega, hs_m308, hs_div, hs_d36',
              Nat.mul_zero, Nat.zero_add, decide_true, decide_false,
              Bool.and_false, Bool.false_or, Bool.true_and, Bool.and_true]
    · -- b % 1848 >= 154: both branches false
      by_cases h1 : b % 3696 < 308
      · have h1' : ¬ (b % 3696) % 308 < 154 := by omega
        by_cases h18 : 1848 ≤ b
        · have h2 : ¬ (b - 1848) % 3696 < 308 := by omega
          simp only [hb, hg0, hoff0, hu, h1, h1', h18, h2, Nat.mul_zero, Nat.zero_add,
                     decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
        · simp only [hb, hg0, hoff0, hu, h1, h1', h18, Nat.mul_zero, Nat.zero_add,
                     decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
      · by_cases h18 : 1848 ≤ b
        · by_cases h2 : (b - 1848) % 3696 < 308
          · have h2' : ¬ ((308 + (b - 1848)) % 3696) % 308 < 154 := by omega
            simp only [hb, hg0, hoff0, hu, h1, h18, h2, h2', Nat.mul_zero, Nat.zero_add,
                       decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
          · simp only [hb, hg0, hoff0, hu, h1, h18, h2, Nat.mul_zero, Nat.zero_add,
                       decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
        · simp only [hb, hg0, hoff0, hu, h1, h18, Nat.mul_zero, Nat.zero_add,
                     decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
  · by_cases h18 : 1848 ≤ b
    · by_cases hlt' : b - 1848 < 14784
      · have hnr' : ¬ (b - 1848) % 3696 < 308 := by omega
        simp [hb, h18, hlt', hnr']
      · simp [hb, h18, hlt']
    · simp [hb, h18]

private theorem testBit_spread (x0 : Nat) (f : Nat → Nat → Bool)
    (hx0 : ∀ b, x0.testBit b = (decide (b < 2464) && decide (b % 308 < 154) && f (b / 308) (b % 308))) :
    ∀ b, (spreadHalf x0).testBit b = (decide (b < 14784) && decide ((b % 1848) % 12 = 0) && f (b / 1848) ((b % 1848) / 12)) := by
  unfold spreadHalf
  dsimp only
  have h0 := testBit_row_expand x0 f hx0
  have h1 := testBit_spread_step _ 128 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f h0
  rw [← mS128_eq] at h1
  have h2 := testBit_spread_step _ 64 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f h1
  rw [← mS64_eq] at h2
  have h3 := testBit_spread_step _ 32 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f h2
  rw [← mS32_eq] at h3
  have h4 := testBit_spread_step _ 16 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f h3
  rw [← mS16_eq] at h4
  have h5 := testBit_spread_step _ 8 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f h4
  rw [← mS8_eq] at h5
  have h6 := testBit_spread_step _ 4 20 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f h5
  rw [← mS4_eq] at h6
  have h7 := testBit_spread_step _ 2 39 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f h6
  rw [← mS2_eq] at h7
  have h8 := testBit_spread_step _ 1 77 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f h7
  rw [← mS1_eq] at h8
  intro b
  specialize h8 b
  by_cases hb : b < 14784
  · have hdiv : (b % 1848) / 12 < 154 := by omega
    by_cases hm : (b % 1848) % 12 = 0
    · simpa [hb, hm, hdiv] using h8
    · have hnot : ¬ (b % 1848) % 12 < 1 := by omega
      simp only [hb, hm, hnot, decide_true, decide_false, Bool.and_false, Bool.false_and] at h8 ⊢
      exact h8
  · simpa [hb] using h8

private theorem bitsWord_12_lt (f : Nat → Nat) (n : Nat) (hf : ∀ j < n, f j < 4096) :
    bitsWord 12 f n < 2 ^ (12 * n) := by
  induction n with
  | zero => simp [bitsWord]
  | succ m ihm =>
    rw [bitsWord, Nat.shiftLeft_eq, Nat.mul_succ, pow_add]
    have h1 := ihm (fun j hj => hf j (by omega))
    have h2 : f m ≤ 4095 := Nat.le_sub_one_of_lt (hf m (by omega))
    have h3 : f m * 2 ^ (12 * m) ≤ 4095 * 2 ^ (12 * m) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ (12 * m) * 2 ^ 12 = 2 ^ (12 * m) + 4095 * 2 ^ (12 * m) := by ring
    omega

private theorem testBit_bitsWord_12 (f : Nat → Nat) (n : Nat) (hf : ∀ j < n, f j < 4096) (b : Nat) :
    (bitsWord 12 f n).testBit b = (decide (b < 12 * n) && (f (b / 12)).testBit (b % 12)) := by
  induction n with
  | zero => simp [bitsWord]
  | succ n ih =>
    rw [bitsWord, testBit_add_shiftLeft _ _ _ _ (bitsWord_12_lt f n (fun j hj => hf j (by omega)))]
    by_cases hb : b < 12 * n
    · rw [ite_eq_left hb, ih (fun j hj => hf j (by omega))]
      simp [hb, show b < 12 * (n + 1) by omega]
    · rw [ite_eq_right hb]
      by_cases hb2 : b < 12 * (n + 1)
      · have hdiv : b / 12 = n := by omega
        have hmod : b % 12 = b - 12 * n := by omega
        simp [hb2, hdiv, hmod]
      · have hge : 12 ≤ b - 12 * n := by omega
        have hltf : f n < 2 ^ (b - 12 * n) :=
          lt_of_lt_of_le (hf n (by omega)) (Nat.pow_le_pow_right Nat.two_pos hge)
        simp [hb2, Nat.testBit_lt_two_pow hltf]

private theorem testBit_encode (v : Row 77) (b : Nat) :
    (encode v).testBit b =
      (decide (b < 1848) &&
       let k := b / 12; let off := b % 12
       let p := if k < 77 then v.1 else v.2
       let j := if k < 77 then k else k - 77
       (if p.1.toNat.testBit j then 1 else if p.2.toNat.testBit j then 2 else 0).testBit off) := by
  unfold encode radix
  have hradix : 4096 ^ 77 = 2 ^ 924 := by
    rw [show (4096 : Nat) = 2 ^ 12 by rfl, ← pow_mul]
  rw [hradix, Nat.mul_comm (2 ^ 924), ← Nat.shiftLeft_eq]
  have hp1_lt : planeWord v.1 < 2 ^ 924 := by
    have h := bitsWord_12_lt (fun j => if v.1.1.toNat.testBit j then 1 else if v.1.2.toNat.testBit j then 2 else 0)
      77 (fun _ _ => by split_ifs <;> decide)
    simpa only [planeWord, show 12 * 77 = 924 by rfl] using h
  rw [testBit_add_shiftLeft _ _ _ _ hp1_lt]
  by_cases hb : b < 924
  · rw [ite_eq_left hb, planeWord, testBit_bitsWord_12 _ 77 (fun _ _ => by split_ifs <;> decide)]
    have hk : b / 12 < 77 := by omega
    simp [hb, show b < 1848 by omega, hk]
  · rw [ite_eq_right hb, planeWord, testBit_bitsWord_12 _ 77 (fun _ _ => by split_ifs <;> decide)]
    by_cases hb2 : b < 1848
    · have hk : ¬ b / 12 < 77 := by omega
      have hsub : (b - 924) / 12 = b / 12 - 77 := by omega
      have hmod : (b - 924) % 12 = b % 12 := by omega
      simp [hb2, hk, hsub, hmod, show b - 924 < 924 by omega]
    · have hnot : ¬ b - 924 < 924 := by omega
      simp [hb2, hnot]

private theorem testBit_m8x77 (b : Nat) :
    m8x77.testBit b = (decide (b < 2464) && decide (b % 308 < 77)) := by
  rw [m8x77_eq, testBit_repVal 308 8 _ b (by decide) (two_pow_sub_one_lt (by decide)), Nat.testBit_two_pow_sub_one]

/-- Soundness of the SWAR 8-row wide encoding verifier. -/
theorem wide_eq_of_checkWideBlocks {n : Nat} (blocks : Nat → Nat × Nat)
    (h : checkWideBlocks blocks ((n + 7) / 8) = true) (i : Fin n) :
    wide blocks i.val =
      encode ((BitVec.ofNat 77 (compact blocks i.val),
               BitVec.ofNat 77 (compact blocks i.val >>> 77)),
              (BitVec.ofNat 77 (compact blocks i.val >>> 154),
               BitVec.ofNat 77 (compact blocks i.val >>> 231))) := by
  have hq : i.val / 8 < (n + 7) / 8 := by have := i.isLt; omega
  have hblk := checkWideBlocks_at blocks ((n + 7) / 8) (i.val / 8) h hq
  set c8 := (blocks (i.val / 8)).1
  set r := i.val % 8
  have hr : r < 8 := Nat.mod_lt _ (by omega)
  let fe (row k : Nat) : Bool :=
    if k < 77 then c8.testBit (308 * row + k)
    else c8.testBit (308 * row + 154 + (k - 77))
  let fo (row k : Nat) : Bool :=
    if k < 77 then c8.testBit (308 * row + 77 + k) && !c8.testBit (308 * row + k)
    else c8.testBit (308 * row + 231 + (k - 77)) && !c8.testBit (308 * row + 154 + (k - 77))
  have he0 : ∀ b, ((c8 &&& m8x77) ||| (((c8 >>> 154) &&& m8x77) <<< 77)).testBit b =
      (decide (b < 2464) && decide (b % 308 < 154) && fe (b / 308) (b % 308)) := by
    intro b
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
        Nat.testBit_shiftRight, testBit_m8x77, testBit_m8x77]
    by_cases hb : b < 2464
    · by_cases h77 : b % 308 < 77
      · have hnot : ¬ (77 ≤ b ∧ (b - 77) % 308 < 77) := by omega
        have hb_eq : 308 * (b / 308) + b % 308 = b := Nat.div_add_mod b 308
        by_cases hge : 77 ≤ b
        · have h2 : ¬ (b - 77) % 308 < 77 := by omega
          simp [fe, hb, h77, show b % 308 < 154 by omega, hb_eq, hge, h2]
        · simp [fe, hb, h77, show b % 308 < 154 by omega, hb_eq, hge]
      · by_cases h154 : b % 308 < 154
        · have hge : 77 ≤ b := by omega
          have hlt' : b - 77 < 2464 := by omega
          have hm' : (b - 77) % 308 < 77 := by omega
          have hidx : 154 + (b - 77) = 308 * (b / 308) + 154 + (b % 308 - 77) := by omega
          simp [fe, hb, h77, h154, hge, hlt', hm', hidx]
        · have h2 : ¬ (77 ≤ b ∧ (b - 77) % 308 < 77) := by omega
          by_cases hge : 77 ≤ b
          · have h2' : ¬ (b - 77) % 308 < 77 := by omega
            simp [fe, hb, h77, h154, hge, h2']
          · simp [fe, hb, h77, h154, hge]
    · by_cases hge : 77 ≤ b
      · by_cases hlt' : b - 77 < 2464
        · have h2' : ¬ (b - 77) % 308 < 77 := by omega
          simp [hb, hge, hlt', h2']
        · simp [hb, hge, hlt']
      · simp [hb, hge]
  have ho0 : ∀ b, ((((c8 >>> 77) &&& m8x77) &&& (m8x77 ^^^ (c8 &&& m8x77))) |||
        (((((c8 >>> 231) &&& m8x77) &&& (m8x77 ^^^ ((c8 >>> 154) &&& m8x77)))) <<< 77)).testBit b =
      (decide (b < 2464) && decide (b % 308 < 154) && fo (b / 308) (b % 308)) := by
    intro b
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and,
        Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
        Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        testBit_m8x77, testBit_m8x77]
    by_cases hb : b < 2464
    · by_cases h77 : b % 308 < 77
      · have hb_eq : 308 * (b / 308) + b % 308 = b := Nat.div_add_mod b 308
        have h77_eq : 77 + b = 308 * (b / 308) + 77 + b % 308 := by omega
        by_cases hge : 77 ≤ b
        · have h2 : ¬ (b - 77) % 308 < 77 := by omega
          simp [fo, hb, h77, show b % 308 < 154 by omega, hb_eq, h77_eq, hge, h2]
        · simp [fo, hb, h77, show b % 308 < 154 by omega, hb_eq, h77_eq, hge]
      · by_cases h154 : b % 308 < 154
        · have hge : 77 ≤ b := by omega
          have hlt' : b - 77 < 2464 := by omega
          have hm' : (b - 77) % 308 < 77 := by omega
          have hidx1 : 154 + (b - 77) = 308 * (b / 308) + 154 + (b % 308 - 77) := by omega
          have hidx2 : 231 + (b - 77) = 308 * (b / 308) + 231 + (b % 308 - 77) := by omega
          simp [fo, hb, h77, h154, hge, hlt', hm', hidx1, hidx2]
        · by_cases hge : 77 ≤ b
          · have h2' : ¬ (b - 77) % 308 < 77 := by omega
            simp [fo, hb, h77, h154, hge, h2']
          · simp [fo, hb, h77, h154, hge]
    · by_cases hge : 77 ≤ b
      · by_cases hlt' : b - 77 < 2464
        · have h2' : ¬ (b - 77) % 308 < 77 := by omega
          simp [hb, hge, hlt', h2']
        · simp [hb, hge, hlt']
      · simp [hb, hge]
  have hsp_e := testBit_spread _ fe he0
  have hsp_o := testBit_spread _ fo ho0
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_encode]
  by_cases hb : b < 1848
  · rw [wide_testBit blocks i.val b hb, hblk]
    change (spreadBlock8 c8).testBit (1848 * r + b) = _
    unfold spreadBlock8
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hsp_e, hsp_o]
    have hidx_lt : 1848 * r + b < 14784 := by omega
    have hidx_div : (1848 * r + b) / 1848 = r := by omega
    have hidx_mod : (1848 * r + b) % 1848 = b := by omega
    -- Simplify compact testBits
    have hbit (p j : Nat) (hp : p < 4) (hj : j < 77) :
        (BitVec.ofNat 77 (compact blocks i.val >>> (77 * p))).toNat.testBit j =
          c8.testBit (308 * r + 77 * p + j) := by
      simp only [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
                 Nat.testBit_shiftRight]
      rw [compact_testBit blocks i.val (77 * p + j) (by omega)]
      have : 308 * r + (77 * p + j) = 308 * r + 77 * p + j := by omega
      rw [this]
    have hb0 (j : Nat) (hj : j < 77) :
        (BitVec.ofNat 77 (compact blocks i.val)).toNat.testBit j = c8.testBit (308 * r + j) := by
      simpa using hbit 0 j (by omega) hj
    have hb1 (j : Nat) (hj : j < 77) :
        (BitVec.ofNat 77 (compact blocks i.val >>> 77)).toNat.testBit j = c8.testBit (308 * r + 77 + j) := by
      simpa using hbit 1 j (by omega) hj
    have hb2 (j : Nat) (hj : j < 77) :
        (BitVec.ofNat 77 (compact blocks i.val >>> 154)).toNat.testBit j = c8.testBit (308 * r + 154 + j) := by
      simpa using hbit 2 j (by omega) hj
    have hb3 (j : Nat) (hj : j < 77) :
        (BitVec.ofNat 77 (compact blocks i.val >>> 231)).toNat.testBit j = c8.testBit (308 * r + 231 + j) := by
      simpa using hbit 3 j (by omega) hj
    by_cases hm0 : b % 12 = 0
    · have h1 : ¬ (1 ≤ 1848 * r + b ∧ ((1848 * r + b - 1) % 1848) % 12 = 0) := by omega
      have hrf : (decide (1 ≤ 1848 * r + b) &&
          (decide (1848 * r + b - 1 < 14784) &&
           decide (((1848 * r + b - 1) % 1848) % 12 = 0) &&
           fo ((1848 * r + b - 1) / 1848) (((1848 * r + b - 1) % 1848) / 12))) = false := by
        by_cases hge : 1 ≤ 1848 * r + b
        · have hne : ¬ ((1848 * r + b - 1) % 1848) % 12 = 0 := by omega
          simp only [hge, hne, decide_true, decide_false, Bool.and_false, Bool.false_and]
        · simp only [hge, decide_false, Bool.false_and]
      rw [hrf, Bool.or_false]
      simp only [hidx_lt, hidx_div, hidx_mod, hm0, hb, decide_true, Bool.true_and]
      by_cases hk : b / 12 < 77
      · simp only [fe, hk, ↓reduceIte, hb0 (b / 12) hk, hb1 (b / 12) hk]
        cases c8.testBit (308 * r + b / 12) <;> cases c8.testBit (308 * r + 77 + b / 12) <;> rfl
      · have hj : b / 12 - 77 < 77 := by omega
        simp only [fe, hk, ↓reduceIte, hb2 (b / 12 - 77) hj, hb3 (b / 12 - 77) hj]
        cases c8.testBit (308 * r + 154 + (b / 12 - 77)) <;>
          cases c8.testBit (308 * r + 231 + (b / 12 - 77)) <;> rfl
    · by_cases hm1 : b % 12 = 1
      · have hge : 1 ≤ 1848 * r + b := by omega
        have hlt' : 1848 * r + b - 1 < 14784 := by omega
        have hd' : (1848 * r + b - 1) / 1848 = r := by omega
        have hm' : (1848 * r + b - 1) % 1848 = b - 1 := by omega
        have hm12' : (b - 1) % 12 = 0 := by omega
        have hd12' : (b - 1) / 12 = b / 12 := by omega
        simp only [hidx_lt, hidx_div, hidx_mod, hge, hlt', hd', hm', hm12', hd12',
                   hb, hm1, decide_true, Bool.true_and, Bool.and_true]
        by_cases hk : b / 12 < 77
        · simp only [fo, hk, ↓reduceIte, hb0 (b / 12) hk, hb1 (b / 12) hk]
          cases c8.testBit (308 * r + b / 12) <;> cases c8.testBit (308 * r + 77 + b / 12) <;> rfl
        · have hj : b / 12 - 77 < 77 := by omega
          simp only [fo, hk, ↓reduceIte, hb2 (b / 12 - 77) hj, hb3 (b / 12 - 77) hj]
          cases c8.testBit (308 * r + 154 + (b / 12 - 77)) <;>
            cases c8.testBit (308 * r + 231 + (b / 12 - 77)) <;> rfl
      · have hge : 1 ≤ 1848 * r + b := by omega
        have hm' : ((1848 * r + b - 1) % 1848) % 12 ≠ 0 := by omega
        have hoff2 : 2 ≤ b % 12 := by omega
        simp only [hidx_lt, hidx_div, hidx_mod, hm0, hge, hm', hb, decide_true, decide_false,
                   Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and]
        symm
        split_ifs <;> exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide)
          (Nat.pow_le_pow_right Nat.two_pos hoff2))
  · rw [wide_testBit_ge blocks i.val b (Nat.le_of_not_lt hb), decide_eq_false hb, Bool.false_and]

/-! ### SWAR mod-3 reduction and fast row-product verifier -/

private def swarMod3 (x : Nat) : Nat :=
  let x1 := (x &&& m12_6) + ((x >>> 6) &&& m12_6)
  let x2 := (x1 &&& m12_4) + ((x1 >>> 4) &&& m12_4)
  let x3 := (x2 &&& m12_2) + ((x2 >>> 2) &&& m12_2) + ((x2 >>> 4) &&& m12_2)
  let x4 := (x3 &&& m12_2) + ((x3 >>> 2) &&& m12_2)
  let x5 := (x4 &&& m12_2) + ((x4 >>> 2) &&& m12_2)
  let is3 := (x5 &&& (x5 >>> 1)) &&& m12_1
  x5 ^^^ (is3 ||| (is3 <<< 1))

private def lm1 (a : Nat) : Nat := (a &&& 63) + ((a >>> 6) &&& 63)
private def lm2 (a : Nat) : Nat := (a &&& 15) + ((a >>> 4) &&& 15)
private def lm3 (a : Nat) : Nat := (a &&& 3) + ((a >>> 2) &&& 3) + ((a >>> 4) &&& 3)
private def lm4 (a : Nat) : Nat := (a &&& 3) + ((a >>> 2) &&& 3)
private def lm6 (a : Nat) : Nat :=
  let is3 := (a &&& (a >>> 1)) &&& 1
  a ^^^ (is3 ||| (is3 <<< 1))

private theorem lm1_spec (a : Nat) (ha : a < 4096) : lm1 a < 127 ∧ lm1 a % 3 = a % 3 := by
  unfold lm1
  rw [Nat.and_two_pow_sub_one_eq_mod a 6, Nat.and_two_pow_sub_one_eq_mod _ 6,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show a / 2 ^ 6 < 2 ^ 6 by omega)]
  omega

private theorem lm2_spec (a : Nat) (ha : a < 127) : lm2 a < 23 ∧ lm2 a % 3 = a % 3 := by
  unfold lm2
  rw [Nat.and_two_pow_sub_one_eq_mod a 4, Nat.and_two_pow_sub_one_eq_mod _ 4,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show a / 2 ^ 4 < 2 ^ 4 by omega)]
  omega

private theorem lm3_spec (a : Nat) (ha : a < 23) : lm3 a < 8 ∧ lm3 a % 3 = a % 3 := by
  have h : ∀ n : Fin 23, lm3 n.val < 8 ∧ lm3 n.val % 3 = n.val % 3 := by decide
  exact h ⟨a, ha⟩

private theorem lm4_spec (a : Nat) (ha : a < 8) : lm4 a < 5 ∧ lm4 a % 3 = a % 3 := by
  unfold lm4
  rw [Nat.and_two_pow_sub_one_eq_mod a 2, Nat.and_two_pow_sub_one_eq_mod _ 2,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show a / 2 ^ 2 < 2 ^ 2 by omega)]
  omega

private theorem lm4_spec2 (a : Nat) (ha : a < 5) : lm4 a < 4 ∧ lm4 a % 3 = a % 3 := by
  unfold lm4
  rw [Nat.and_two_pow_sub_one_eq_mod a 2, Nat.and_two_pow_sub_one_eq_mod _ 2,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show a / 2 ^ 2 < 2 ^ 2 by omega)]
  omega

private theorem lm6_spec (a : Nat) (ha : a < 4) : lm6 a = a % 3 := by
  match a with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => omega

private theorem bitsWord_12_of_lt (x : Nat) (hx : x < radix) :
    x = bitsWord 12 (fun j => lane x j) 77 := by
  have hradix : radix = 2 ^ 924 := by
    unfold radix; rw [show (4096 : Nat) = 2 ^ 12 by rfl, ← pow_mul]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_bitsWord_12 (fun j => lane x j) 77 (fun j _ => Nat.mod_lt _ (by omega))]
  by_cases hb : b < 924
  · simp only [hb, show 12 * 77 = 924 by rfl, decide_true, Bool.true_and, lane]
    rw [show (4096 : Nat) = 2 ^ 12 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hm : b % 12 < 12 := Nat.mod_lt _ (by omega)
    have hdiv : 12 * (b / 12) + b % 12 = b := Nat.div_add_mod b 12
    simp [hm, hdiv]
  · simp [hb, show 12 * 77 = 924 by rfl, Nat.testBit_lt_two_pow (lt_of_lt_of_le (hradix ▸ hx)
      (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hb)))]

private theorem bitsWord_12_add (f g : Nat → Nat) (n : Nat) :
    bitsWord 12 f n + bitsWord 12 g n = bitsWord 12 (fun j => f j + g j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitsWord, Nat.shiftLeft_eq]
    rw [← ih]
    ring

private theorem bitsWord_12_and_rep (f : Nat → Nat) (w : Nat) (hw : w ≤ 12)
    (hf : ∀ j < 77, f j < 4096) :
    bitsWord 12 f 77 &&& repVal 12 77 (2 ^ w - 1) =
      bitsWord 12 (fun j => f j &&& (2 ^ w - 1)) 77 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, testBit_bitsWord_12 f 77 hf,
      testBit_repVal 12 77 _ b (by decide) (two_pow_sub_one_lt hw),
      Nat.testBit_two_pow_sub_one,
      testBit_bitsWord_12 (fun j => f j &&& (2 ^ w - 1)) 77 (fun j _ => by
        rw [Nat.and_two_pow_sub_one_eq_mod]
        exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right Nat.two_pos hw))]
  by_cases hb : b < 924
  · simp only [show 12 * 77 = 924 by rfl, hb, decide_true, Bool.true_and,
               Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  · simp [show 12 * 77 = 924 by rfl, hb]

private theorem bitsWord_12_shiftRight_and_rep (f : Nat → Nat) (s w : Nat) (hsw : s + w ≤ 12)
    (hf : ∀ j < 77, f j < 4096) :
    (bitsWord 12 f 77 >>> s) &&& repVal 12 77 (2 ^ w - 1) =
      bitsWord 12 (fun j => (f j >>> s) &&& (2 ^ w - 1)) 77 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_bitsWord_12 f 77 hf,
      testBit_repVal 12 77 _ b (by decide) (two_pow_sub_one_lt (by omega)),
      Nat.testBit_two_pow_sub_one,
      testBit_bitsWord_12 (fun j => (f j >>> s) &&& (2 ^ w - 1)) 77 (fun j _ => by
        rw [Nat.and_two_pow_sub_one_eq_mod]
        exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right Nat.two_pos (show w ≤ 12 by omega)))]
  by_cases hb : b < 924
  · by_cases hm : b % 12 < w
    · have hs_lt : s + b < 924 := by omega
      have hs_div : (s + b) / 12 = b / 12 := by omega
      have hs_mod : (s + b) % 12 = s + b % 12 := by omega
      simp only [show 12 * 77 = 924 by rfl, hb, hm, hs_lt, hs_div, hs_mod, decide_true,
                 Bool.true_and, Bool.and_true, Nat.testBit_and, Nat.testBit_shiftRight,
                 Nat.testBit_two_pow_sub_one]
    · simp only [show 12 * 77 = 924 by rfl, hb, hm, decide_true, decide_false,
                 Bool.and_false, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  · simp [show 12 * 77 = 924 by rfl, hb]

private theorem bitsWord_12_and (f g : Nat → Nat) (hf : ∀ j < 77, f j < 4096)
    (hg : ∀ j < 77, g j < 4096) :
    bitsWord 12 f 77 &&& bitsWord 12 g 77 = bitsWord 12 (fun j => f j &&& g j) 77 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, testBit_bitsWord_12 f 77 hf, testBit_bitsWord_12 g 77 hg,
      testBit_bitsWord_12 (fun j => f j &&& g j) 77 (fun j hj => lt_of_le_of_lt Nat.and_le_left (hf j hj))]
  by_cases hb : b < 924 <;> simp [show 12 * 77 = 924 by rfl, hb]

private theorem bitsWord_12_or (f g : Nat → Nat) (hf : ∀ j < 77, f j < 4096)
    (hg : ∀ j < 77, g j < 4096) :
    bitsWord 12 f 77 ||| bitsWord 12 g 77 = bitsWord 12 (fun j => f j ||| g j) 77 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_or, testBit_bitsWord_12 f 77 hf, testBit_bitsWord_12 g 77 hg,
      testBit_bitsWord_12 (fun j => f j ||| g j) 77 (fun j hj => Nat.or_lt_two_pow (n := 12) (hf j hj) (hg j hj))]
  by_cases hb : b < 924 <;> simp [show 12 * 77 = 924 by rfl, hb]

private theorem bitsWord_12_xor (f g : Nat → Nat) (hf : ∀ j < 77, f j < 4096)
    (hg : ∀ j < 77, g j < 4096) :
    bitsWord 12 f 77 ^^^ bitsWord 12 g 77 = bitsWord 12 (fun j => f j ^^^ g j) 77 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_xor, testBit_bitsWord_12 f 77 hf, testBit_bitsWord_12 g 77 hg,
      testBit_bitsWord_12 (fun j => f j ^^^ g j) 77 (fun j hj => Nat.xor_lt_two_pow (n := 12) (hf j hj) (hg j hj))]
  by_cases hb : b < 924 <;> simp [show 12 * 77 = 924 by rfl, hb]

private theorem bitsWord_12_shiftLeft_1 (f : Nat → Nat) (hf : ∀ j < 77, f j < 2048) :
    bitsWord 12 f 77 <<< 1 = bitsWord 12 (fun j => f j <<< 1) 77 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_shiftLeft,
      testBit_bitsWord_12 f 77 (fun j hj => lt_of_lt_of_le (hf j hj) (by omega)),
      testBit_bitsWord_12 (fun j => f j <<< 1) 77 (fun j hj => by
        have := hf j hj; rw [Nat.shiftLeft_eq]; omega)]
  by_cases hb : b < 924
  · by_cases hm : b % 12 = 0
    · by_cases h1 : 1 ≤ b
      · have hlt' : b - 1 < 924 := by omega
        have hm' : (b - 1) % 12 = 11 := by omega
        have hd' : (b - 1) / 12 < 77 := by omega
        have hltf : f ((b - 1) / 12) < 2 ^ 11 := hf _ hd'
        simp [show 12 * 77 = 924 by rfl, hb, hm, h1, hlt', hm', Nat.testBit_lt_two_pow hltf]
      · simp [show 12 * 77 = 924 by rfl, hb, hm, h1]
    · have h1 : 1 ≤ b := by omega
      have hlt' : b - 1 < 924 := by omega
      have hd' : (b - 1) / 12 = b / 12 := by omega
      have hm' : (b - 1) % 12 = b % 12 - 1 := by omega
      have hge1 : 1 ≤ b % 12 := by omega
      simp [show 12 * 77 = 924 by rfl, hb, h1, hlt', hd', hm', hge1, Nat.testBit_shiftLeft]
  · by_cases h1 : 1 ≤ b
    · by_cases hlt' : b - 1 < 924
      · have hm' : (b - 1) % 12 = 11 := by omega
        have hd' : (b - 1) / 12 < 77 := by omega
        have hltf : f ((b - 1) / 12) < 2 ^ 11 := hf _ hd'
        simp [show 12 * 77 = 924 by rfl, hb, h1, hlt', hm', Nat.testBit_lt_two_pow hltf]
      · simp [show 12 * 77 = 924 by rfl, hb, h1, hlt']
    · simp [show 12 * 77 = 924 by rfl, hb, h1]

private theorem swarStep1 (f : Nat → Nat) (hf : ∀ j < 77, f j < 4096) :
    (bitsWord 12 f 77 &&& m12_6) + ((bitsWord 12 f 77 >>> 6) &&& m12_6) =
      bitsWord 12 (fun j => lm1 (f j)) 77 := by
  rw [m12_6_eq, bitsWord_12_and_rep f 6 (by omega) hf,
      bitsWord_12_shiftRight_and_rep f 6 6 (by omega) hf, bitsWord_12_add]
  rfl

private theorem swarStep2 (f : Nat → Nat) (hf : ∀ j < 77, f j < 4096) :
    (bitsWord 12 f 77 &&& m12_4) + ((bitsWord 12 f 77 >>> 4) &&& m12_4) =
      bitsWord 12 (fun j => lm2 (f j)) 77 := by
  rw [m12_4_eq, bitsWord_12_and_rep f 4 (by omega) hf,
      bitsWord_12_shiftRight_and_rep f 4 4 (by omega) hf, bitsWord_12_add]
  rfl

private theorem swarStep3 (f : Nat → Nat) (hf : ∀ j < 77, f j < 4096) :
    (bitsWord 12 f 77 &&& m12_2) + ((bitsWord 12 f 77 >>> 2) &&& m12_2) +
        ((bitsWord 12 f 77 >>> 4) &&& m12_2) =
      bitsWord 12 (fun j => lm3 (f j)) 77 := by
  rw [m12_2_eq, bitsWord_12_and_rep f 2 (by omega) hf,
      bitsWord_12_shiftRight_and_rep f 2 2 (by omega) hf,
      bitsWord_12_shiftRight_and_rep f 4 2 (by omega) hf,
      bitsWord_12_add, bitsWord_12_add]
  rfl

private theorem swarStep4 (f : Nat → Nat) (hf : ∀ j < 77, f j < 4096) :
    (bitsWord 12 f 77 &&& m12_2) + ((bitsWord 12 f 77 >>> 2) &&& m12_2) =
      bitsWord 12 (fun j => lm4 (f j)) 77 := by
  rw [m12_2_eq, bitsWord_12_and_rep f 2 (by omega) hf,
      bitsWord_12_shiftRight_and_rep f 2 2 (by omega) hf, bitsWord_12_add]
  rfl

private theorem swarStep6 (f : Nat → Nat) (hf : ∀ j < 77, f j < 4096) :
    let w := bitsWord 12 f 77
    let is3 := (w &&& (w >>> 1)) &&& m12_1
    w ^^^ (is3 ||| (is3 <<< 1)) = bitsWord 12 (fun j => lm6 (f j)) 77 := by
  dsimp only
  have his3_eq : (bitsWord 12 f 77 &&& (bitsWord 12 f 77 >>> 1)) &&& m12_1 =
      bitsWord 12 (fun j => (f j &&& (f j >>> 1)) &&& 1) 77 := by
    rw [m12_1_eq, Nat.and_assoc, bitsWord_12_shiftRight_and_rep f 1 1 (by omega) hf,
        bitsWord_12_and f (fun j => (f j >>> 1) &&& (2 ^ 1 - 1)) hf (fun j _ => by
          rw [Nat.and_two_pow_sub_one_eq_mod _ 1]; omega)]
    congr 1
    funext j
    exact (Nat.and_assoc _ _ _).symm
  rw [his3_eq]
  have his3_lt : ∀ j < 77, (f j &&& (f j >>> 1)) &&& 1 < 2048 := by
    intro j _; rw [Nat.and_two_pow_sub_one_eq_mod _ 1]; omega
  rw [bitsWord_12_shiftLeft_1 (fun j => (f j &&& (f j >>> 1)) &&& 1) his3_lt,
      bitsWord_12_or (fun j => (f j &&& (f j >>> 1)) &&& 1)
        (fun j => ((f j &&& (f j >>> 1)) &&& 1) <<< 1)
        (fun j hj => lt_of_lt_of_le (his3_lt j hj) (by omega))
        (fun j hj => by have := his3_lt j hj; rw [Nat.shiftLeft_eq]; omega),
      bitsWord_12_xor f
        (fun j => ((f j &&& (f j >>> 1)) &&& 1) ||| (((f j &&& (f j >>> 1)) &&& 1) <<< 1))
        hf (fun j hj => Nat.or_lt_two_pow (n := 12)
          (lt_of_lt_of_le (his3_lt j hj) (by omega))
          (by have := his3_lt j hj; rw [Nat.shiftLeft_eq]; omega))]
  rfl

private theorem swarMod3_eq (x : Nat) (hx : x < radix) :
    swarMod3 x = bitsWord 12 (fun j => lane x j % 3) 77 := by
  have h0 : x = bitsWord 12 (fun j => lane x j) 77 := bitsWord_12_of_lt x hx
  have hf0 : ∀ j < 77, lane x j < 4096 := fun j _ => Nat.mod_lt _ (by omega)
  have hf1 : ∀ j < 77, lm1 (lane x j) < 127 := fun j hj => (lm1_spec _ (hf0 j hj)).1
  have hf2 : ∀ j < 77, lm2 (lm1 (lane x j)) < 23 := fun j hj => (lm2_spec _ (hf1 j hj)).1
  have hf3 : ∀ j < 77, lm3 (lm2 (lm1 (lane x j))) < 8 := fun j hj => (lm3_spec _ (hf2 j hj)).1
  have hf4 : ∀ j < 77, lm4 (lm3 (lm2 (lm1 (lane x j)))) < 5 := fun j hj => (lm4_spec _ (hf3 j hj)).1
  have hf5 : ∀ j < 77, lm4 (lm4 (lm3 (lm2 (lm1 (lane x j))))) < 4 := fun j hj => (lm4_spec2 _ (hf4 j hj)).1
  unfold swarMod3
  dsimp only
  conv_lhs => rw [h0]
  rw [swarStep1 _ hf0,
      swarStep2 _ (fun j hj => lt_of_lt_of_le (hf1 j hj) (by omega)),
      swarStep3 _ (fun j hj => lt_of_lt_of_le (hf2 j hj) (by omega)),
      swarStep4 _ (fun j hj => lt_of_lt_of_le (hf3 j hj) (by omega)),
      swarStep4 _ (fun j hj => lt_of_lt_of_le (hf4 j hj) (by omega)),
      swarStep6 _ (fun j hj => lt_of_lt_of_le (hf5 j hj) (by omega))]
  refine bitsWord_congr 12 _ _ 77 fun m hm77 => ?_
  rw [lm6_spec _ (hf5 m hm77),
      (lm4_spec2 _ (hf4 m hm77)).2,
      (lm4_spec _ (hf3 m hm77)).2,
      (lm3_spec _ (hf2 m hm77)).2,
      (lm2_spec _ (hf1 m hm77)).2,
      (lm1_spec _ (hf0 m hm77)).2]

private theorem small_eq_of_swarMod3 (x y : Nat) (hx : x < radix) (hy : y < radix)
    (h : swarMod3 x = swarMod3 y) : small x = small y := by
  rw [swarMod3_eq x hx, swarMod3_eq y hy] at h
  have hlane : ∀ j < 77, lane x j % 3 = lane y j % 3 := by
    intro j hj
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 12
    · have hb := congrArg (fun t => t.testBit (12 * j + k)) h
      rw [testBit_bitsWord_12 _ 77 (fun _ _ => lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)),
          testBit_bitsWord_12 _ 77 (fun _ _ => lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))] at hb
      have hlt : 12 * j + k < 924 := by omega
      have hd : (12 * j + k) / 12 = j := by omega
      have hm : (12 * j + k) % 12 = k := by omega
      simpa [show 12 * 77 = 924 by rfl, hlt, hd, hm] using hb
    · have h2k : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.two_pos (by omega)
      have h1 : lane x j % 3 < 2 ^ k := by have := Nat.mod_lt (lane x j) (by omega : 0 < 3); omega
      have h2 : lane y j % 3 < 2 ^ k := by have := Nat.mod_lt (lane y j) (by omega : 0 < 3); omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  unfold small
  exact bitsWord_congr 2 _ _ 77 hlane

private def accEntry (d x s1 s2 t1 t2 : Nat) : Nat × Nat × Nat × Nat :=
  if d == 0 then (s1, s2, t1, t2)
  else
    let r := d % 3
    let im := (d / 3) % 3
    let s1 := if r == 1 then s1 + x else s1
    let s2 := if r == 2 then s2 + x else s2
    let t1 := if im == 1 then t1 + x else t1
    let t2 := if im == 2 then t2 + x else t2
    (s1, s2, t1, t2)

private def accBlock8Loop (rem c8 w8 : Nat) : Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, acc => acc
  | k + 1, acc =>
    let a := accBlock8Loop rem c8 w8 k acc
    if k < rem then
      accEntry ((c8 / pow2Fast (4 * k)) &&& 15) ((w8 / pow2Fast (1848 * k)) &&& m1848) a.1 a.2.1 a.2.2.1 a.2.2.2
    else a

private def accBlock8 (rem c8 w8 s1 s2 t1 t2 : Nat) : Nat × Nat × Nat × Nat :=
  if c8 == 0 then (s1, s2, t1, t2)
  else accBlock8Loop rem c8 w8 8 (s1, s2, t1, t2)

private def accAdd (a b : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def accOneBlock (n c : Nat) (A : Nat → Nat × Nat) (q : Nat) : Nat × Nat × Nat × Nat :=
  let c8 := (c / pow2Fast (32 * q)) &&& 0xFFFFFFFF
  if c8 == 0 then (0, 0, 0, 0)
  else accBlock8 (n - 8 * q) c8 (A q).2 0 0 0 0

private def accBlocksLin (n c : Nat) (A : Nat → Nat × Nat) (lo : Nat) : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0)
  | len + 1 => accAdd (accBlocksLin n c A lo len) (accOneBlock n c A (lo + len))

private def accBlocksTree (n c : Nat) (A : Nat → Nat × Nat) :
    Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, lo, len => accBlocksLin n c A lo len
  | fuel + 1, lo, len =>
    if len == 0 then (0, 0, 0, 0)
    else if len == 1 then accOneBlock n c A lo
    else
      let half := len / 2
      accAdd (accBlocksTree n c A fuel lo half) (accBlocksTree n c A fuel (lo + half) (len - half))

private def accBlocks (n c : Nat) (A : Nat → Nat × Nat) (m : Nat) : Nat × Nat × Nat × Nat :=
  accBlocksTree n c A 6 0 m

def checkRowFast (n c : Nat) (A : Nat → Nat × Nat) (d y : Nat) : Bool :=
  let a := accBlocks n c A ((n + 7) / 8)
  let acc0 := a.1 + 2 * a.2.1
  let acc1 := a.2.2.1 + 2 * a.2.2.2
  let reSum := (acc0 &&& m924) + 2 * (acc1 / pow2Fast 924)
  let imSum := (acc0 / pow2Fast 924) + (acc1 &&& m924)
  let yLo := y &&& m924
  let yHi := y / pow2Fast 924
  let dr := d % 3
  let di := (d / 3) % 3
  let rhsRe := dr * yLo + 2 * (di * yHi)
  let rhsIm := dr * yHi + di * yLo
  (swarMod3 reSum == swarMod3 rhsRe) && (swarMod3 imSum == swarMod3 rhsIm)

private def allRangeChecksAux (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, len => allBelow (fun i => p (lo + i)) len
  | fuel + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then p lo
    else
      let half := len / 2
      allRangeChecksAux p fuel lo half && allRangeChecksAux p fuel (lo + half) (len - half)

private theorem allRangeChecksAux_sound {p : Nat → Bool} :
    ∀ fuel lo len, allRangeChecksAux p fuel lo len = true → ∀ j, lo ≤ j → j < lo + len → p j = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len h j hj1 hj2
    simpa [Nat.add_sub_of_le hj1] using allBelow_spec h (show j - lo < len by omega)
  | succ fuel ih =>
    intro lo len h j hj1 hj2
    unfold allRangeChecksAux at h
    by_cases h0 : len = 0
    · omega
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : len = 1
      · have h1b : (len == 1) = true := beq_iff_eq.mpr h1
        simp only [h1b, ↓reduceIte] at h
        have : j = lo := by omega
        subst this; exact h
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hlt : j < lo + len / 2
        · exact ih lo (len / 2) h.1 j hj1 hlt
        · exact ih (lo + len / 2) (len - len / 2) h.2 j (by omega) (by omega)

private def allRangeChecks (p : Nat → Bool) (lo len : Nat) : Bool :=
  allRangeChecksAux p 10 lo len

private theorem allRangeChecks_sound {p : Nat → Bool} (len lo : Nat)
    (h : allRangeChecks p lo len = true) : ∀ j, lo ≤ j → j < lo + len → p j = true :=
  allRangeChecksAux_sound 10 lo len h

def checkRowsRange (n : Nat) (P : Nat → Nat) (A : Nat → Nat × Nat) (d y : Nat → Nat)
    (start len : Nat) : Bool :=
  allRangeChecks (fun j => checkRowFast n (P j) A (d j) (y j)) start len

private theorem planeWord_bound (p : Planes 77) : 4095 * planeWord p ≤ 2 * (radix - 1) := by
  unfold planeWord radix
  have h : ∀ m, 4095 * bitsWord 12
      (fun j => if p.1.toNat.testBit j then 1 else if p.2.toNat.testBit j then 2 else 0) m ≤
      2 * (4096 ^ m - 1) := by
    intro m
    induction m with
    | zero => simp [bitsWord]
    | succ m ih =>
      rw [bitsWord, Nat.shiftLeft_eq, pow_mul, show (2 : Nat) ^ 12 = 4096 by rfl, pow_succ]
      have hf : (if p.1.toNat.testBit m then 1 else if p.2.toNat.testBit m then 2 else 0) ≤ 2 := by
        split_ifs <;> omega
      have h1 : 1 ≤ 4096 ^ m := Nat.one_le_pow m 4096 (by omega)
      have h2 : 4095 * ((if p.1.toNat.testBit m then 1 else if p.2.toNat.testBit m then 2 else 0) * 4096 ^ m) ≤
          4095 * (2 * 4096 ^ m) :=
        Nat.mul_le_mul_left 4095 (Nat.mul_le_mul_right _ hf)
      omega
  exact h 77

private theorem encode_parts_bound (v : Row 77) :
    2047 * (encode v % radix) < radix ∧ 2047 * (encode v / radix) < radix := by
  have h1 := planeWord_bound v.1
  have h2 := planeWord_bound v.2
  have hp : 0 < radix := by unfold radix; exact Nat.pow_pos (by omega)
  have hlt1 : planeWord v.1 < radix := by omega
  have hmod : encode v % radix = planeWord v.1 := by
    rw [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
  have hdiv : encode v / radix = planeWord v.2 := by
    rw [encode, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt1, Nat.zero_add]
  rw [hmod, hdiv]
  constructor <;> omega

private theorem accEntry_spec (d x s1 s2 t1 t2 : Nat) :
    let a := accEntry d x s1 s2 t1 t2
    a.1 + 2 * a.2.1 = s1 + 2 * s2 + (if d = 0 then 0 else (d % 3) * x) ∧
    a.2.2.1 + 2 * a.2.2.2 = t1 + 2 * t2 + (if d = 0 then 0 else ((d / 3) % 3) * x) := by
  dsimp only [accEntry]
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, beq_iff_eq, ↓reduceIte]
    have hr : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    have hi : (d / 3) % 3 = 0 ∨ (d / 3) % 3 = 1 ∨ (d / 3) % 3 = 2 := by omega
    constructor
    · rcases hr with hr | hr | hr <;> simp [hr] <;> ring
    · rcases hi with hi | hi | hi <;> simp [hi] <;> ring

private theorem product_decomp (c : Nat) (M : Nat → Nat) (n : Nat) :
    ∃ s t : Nat,
      (∀ (acc0 acc1 : Nat),
        acc0 = (∑ j ∈ Finset.range n, if entry c j = 0 then 0 else (entry c j % 3) * M j) →
        acc1 = (∑ j ∈ Finset.range n, if entry c j = 0 then 0 else ((entry c j / 3) % 3) * M j) →
        s = acc0 ∧ t = acc1) ∧
      ((∀ j < n, 2047 * (M j % radix) < radix ∧ 2047 * (M j / radix) < radix) → n ≤ 300 →
        let reSum := s % radix + 2 * (t / radix)
        let imSum := s / radix + t % radix
        reSum < radix ∧ imSum < radix ∧ product c M n = reSum + radix * imSum) := by
  refine ⟨∑ j ∈ Finset.range n, if entry c j = 0 then 0 else (entry c j % 3) * M j,
          ∑ j ∈ Finset.range n, if entry c j = 0 then 0 else ((entry c j / 3) % 3) * M j,
          fun _ _ h0 h1 => ⟨h0.symm, h1.symm⟩, fun hM hn => ?_⟩
  have hradix_pos : 0 < radix := by unfold radix; exact Nat.pow_pos (by omega)
  have hsum_split : ∀ (f : Nat → Nat), (∀ j < n, f j ≤ 2) →
      (∑ j ∈ Finset.range n, f j * M j) =
        (∑ j ∈ Finset.range n, f j * (M j % radix)) +
          radix * (∑ j ∈ Finset.range n, f j * (M j / radix)) ∧
      (∑ j ∈ Finset.range n, f j * (M j % radix)) * 2047 ≤ 2 * n * radix ∧
      (∑ j ∈ Finset.range n, f j * (M j / radix)) * 2047 ≤ 2 * n * radix := by
    intro f hf
    have heq : ∑ j ∈ Finset.range n, f j * M j =
        (∑ j ∈ Finset.range n, f j * (M j % radix)) +
          radix * (∑ j ∈ Finset.range n, f j * (M j / radix)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdm := Nat.mod_add_div (M j) radix
      calc f j * M j = f j * (M j % radix + radix * (M j / radix)) := by rw [hdm]
        _ = f j * (M j % radix) + radix * (f j * (M j / radix)) := by ring
    have hbd (g : Nat → Nat) (hg : ∀ j < n, 2047 * g j < radix) :
        (∑ j ∈ Finset.range n, f j * g j) * 2047 ≤ 2 * n * radix := by
      calc (∑ j ∈ Finset.range n, f j * g j) * 2047
          = ∑ j ∈ Finset.range n, f j * (2047 * g j) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ _j ∈ Finset.range n, 2 * radix := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj' := Finset.mem_range.mp hj
              exact Nat.mul_le_mul (hf j hj') (Nat.le_of_lt (hg j hj'))
        _ = 2 * n * radix := by simp; ring
    exact ⟨heq, hbd (fun j => M j % radix) (fun j hj => (hM j hj).1),
                hbd (fun j => M j / radix) (fun j hj => (hM j hj).2)⟩
  let f0 : Nat → Nat := fun j => if entry c j = 0 then 0 else entry c j % 3
  let f1 : Nat → Nat := fun j => if entry c j = 0 then 0 else (entry c j / 3) % 3
  have hf0 : ∀ j < n, f0 j ≤ 2 := fun j _ => by
    dsimp [f0]; split_ifs <;> [omega; exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))]
  have hf1 : ∀ j < n, f1 j ≤ 2 := fun j _ => by
    dsimp [f1]; split_ifs <;> [omega; exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))]
  have hs0_eq : (∑ j ∈ Finset.range n, if entry c j = 0 then 0 else (entry c j % 3) * M j) =
      ∑ j ∈ Finset.range n, f0 j * M j :=
    Finset.sum_congr rfl fun j _ => by dsimp [f0]; split_ifs <;> simp
  have hs1_eq : (∑ j ∈ Finset.range n, if entry c j = 0 then 0 else ((entry c j / 3) % 3) * M j) =
      ∑ j ∈ Finset.range n, f1 j * M j :=
    Finset.sum_congr rfl fun j _ => by dsimp [f1]; split_ifs <;> simp
  obtain ⟨h0_eq, h0_lo, h0_hi⟩ := hsum_split f0 hf0
  obtain ⟨h1_eq, h1_lo, h1_hi⟩ := hsum_split f1 hf1
  set a0 := ∑ j ∈ Finset.range n, f0 j * (M j % radix)
  set b0 := ∑ j ∈ Finset.range n, f0 j * (M j / radix)
  set a1 := ∑ j ∈ Finset.range n, f1 j * (M j % radix)
  set b1 := ∑ j ∈ Finset.range n, f1 j * (M j / radix)
  have ha0_le : a0 * 2047 ≤ 600 * radix :=
    le_trans h0_lo (Nat.mul_le_mul_right radix (by omega))
  have ha1_le : a1 * 2047 ≤ 600 * radix :=
    le_trans h1_lo (Nat.mul_le_mul_right radix (by omega))
  have hb0_le : b0 * 2047 ≤ 600 * radix :=
    le_trans h0_hi (Nat.mul_le_mul_right radix (by omega))
  have hb1_le : b1 * 2047 ≤ 600 * radix :=
    le_trans h1_hi (Nat.mul_le_mul_right radix (by omega))
  have ha0_lt : a0 < radix := by omega
  have ha1_lt : a1 < radix := by omega
  have hs_mod : (∑ j ∈ Finset.range n, if entry c j = 0 then 0 else (entry c j % 3) * M j) % radix = a0 := by
    rw [hs0_eq, h0_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0_lt]
  have hs_div : (∑ j ∈ Finset.range n, if entry c j = 0 then 0 else (entry c j % 3) * M j) / radix = b0 := by
    rw [hs0_eq, h0_eq, Nat.add_mul_div_left _ _ hradix_pos, Nat.div_eq_of_lt ha0_lt, Nat.zero_add]
  have ht_mod : (∑ j ∈ Finset.range n, if entry c j = 0 then 0 else ((entry c j / 3) % 3) * M j) % radix = a1 := by
    rw [hs1_eq, h1_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1_lt]
  have ht_div : (∑ j ∈ Finset.range n, if entry c j = 0 then 0 else ((entry c j / 3) % 3) * M j) / radix = b1 := by
    rw [hs1_eq, h1_eq, Nat.add_mul_div_left _ _ hradix_pos, Nat.div_eq_of_lt ha1_lt, Nat.zero_add]
  have hprod : GlynnFast.product c M n = (a0 + 2 * b1) + radix * (b0 + a1) := by
    have hprod_ind : ∀ m, GlynnFast.product c M m =
        (∑ j ∈ Finset.range m, f0 j * (M j % radix) + 2 * ∑ j ∈ Finset.range m, f1 j * (M j / radix)) +
          radix * (∑ j ∈ Finset.range m, f0 j * (M j / radix) + ∑ j ∈ Finset.range m, f1 j * (M j % radix)) := by
      intro m
      induction m with
      | zero => simp [GlynnFast.product]
      | succ m ih =>
        rw [GlynnFast.product, ih, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ]
        split_ifs with hd
        · simp [f0, f1, hd]
        · simp only [f0, f1, hd, ↓reduceIte, mulWord]
          have hdm : M m = M m % radix + radix * (M m / radix) := (Nat.mod_add_div (M m) radix).symm
          conv_lhs => arg 2; arg 1; arg 2; rw [hdm]
          ring
    exact hprod_ind n
  rw [hs_mod, hs_div, ht_mod, ht_div]
  exact ⟨by omega, by omega, hprod⟩

private theorem accBlocks_spec (n c : Nat) (A : Nat → Nat × Nat) (m : Nat) (hm_bd : m ≤ 512) :
    let a := accBlocks n c A m
    let lim := min n (8 * m)
    a.1 + 2 * a.2.1 =
      (∑ j ∈ Finset.range lim, if entry c j = 0 then 0 else (entry c j % 3) * wide A j) ∧
    a.2.2.1 + 2 * a.2.2.2 =
      (∑ j ∈ Finset.range lim, if entry c j = 0 then 0 else ((entry c j / 3) % 3) * wide A j) := by
  let f0 : Nat → Nat := fun j => if entry c j = 0 then 0 else (entry c j % 3) * wide A j
  let f1 : Nat → Nat := fun j => if entry c j = 0 then 0 else ((entry c j / 3) % 3) * wide A j
  let blkSum (f : Nat → Nat) (q : Nat) : Nat :=
    ∑ r ∈ Finset.range 8, if 8 * q + r < n then f (8 * q + r) else 0
  have hone (q : Nat) (hq : q < 512) :
      let a := accOneBlock n c A q
      a.1 + 2 * a.2.1 = blkSum f0 q ∧ a.2.2.1 + 2 * a.2.2.2 = blkSum f1 q := by
    dsimp only [accOneBlock]
    set c8 := (c / pow2Fast (32 * q)) &&& 0xFFFFFFFF
    have hentry (r : Nat) (hr : r < 8) : entry c (8 * q + r) = (c8 / pow2Fast (4 * r)) &&& 15 := by
      unfold entry
      rw [show (16 : Nat) = 2 ^ 4 by rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
          pow2Fast_eq (4 * r) (by omega), ← Nat.shiftRight_eq_div_pow]
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hk : k < 4
      · dsimp only [c8]
        rw [pow2Fast_eq (32 * q) (by omega), ← Nat.shiftRight_eq_div_pow,
            Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        have hlt32 : 4 * r + k < 32 := by omega
        have hidx : 32 * q + (4 * r + k) = 4 * (8 * q + r) + k := by omega
        simp [hk, hlt32, hidx]
      · simp [hk]
    have hwide (r : Nat) (hr : r < 8) :
        wide A (8 * q + r) = ((A q).2 / pow2Fast (1848 * r)) &&& m1848 := by
      unfold wide
      have hand (k z : Nat) : z &&& (2 ^ k - 1) = z % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod z k
      have hmod (k z : Nat) (hk : k < 16384) : z % pow2Fast k = z % 2 ^ k := by
        rw [pow2Fast_eq k hk]
      have hd : (8 * q + r) / 8 = q := by omega
      have hm : (8 * q + r) % 8 = r := by omega
      rw [m1848_eq, hand 1848, hd, hm, hmod 1848 _ (by omega)]
    have hstep (r : Nat) (hr : r < 8) (s1 s2 t1 t2 : Nat) :
        let rem := n - 8 * q
        let b := if r < rem then
            accEntry ((c8 / pow2Fast (4 * r)) &&& 15) (((A q).2 / pow2Fast (1848 * r)) &&& m1848) s1 s2 t1 t2
          else (s1, s2, t1, t2)
        b.1 + 2 * b.2.1 = s1 + 2 * s2 + (if 8 * q + r < n then f0 (8 * q + r) else 0) ∧
        b.2.2.1 + 2 * b.2.2.2 = t1 + 2 * t2 + (if 8 * q + r < n then f1 (8 * q + r) else 0) := by
      dsimp only
      by_cases hlt : 8 * q + r < n
      · have hr' : r < n - 8 * q := by omega
        rw [ite_eq_left hr', ite_eq_left hlt, ite_eq_left hlt, ← hentry r hr, ← hwide r hr]
        exact accEntry_spec _ _ s1 s2 t1 t2
      · have hr' : ¬ r < n - 8 * q := by omega
        simp [hr', hlt]
    by_cases hc0 : c8 = 0
    · have hz : ∀ r < 8, entry c (8 * q + r) = 0 := by
        intro r hr; rw [hentry r hr, hc0]; simp
      simp only [hc0, beq_self_eq_true, ↓reduceIte]
      have hzb (f : Nat → Nat) (hf : ∀ r < 8, f (8 * q + r) = 0) : blkSum f q = 0 := by
        dsimp only [blkSum]
        apply Finset.sum_eq_zero
        intro r hr
        rw [hf r (Finset.mem_range.mp hr), ite_self]
      rw [hzb f0 (fun r hr => by simp [f0, hz r hr]), hzb f1 (fun r hr => by simp [f1, hz r hr])]
      exact ⟨rfl, rfl⟩
    · simp only [hc0, beq_iff_eq, ↓reduceIte, accBlock8]
      have hloop : ∀ k ≤ 8,
          let a := accBlock8Loop (n - 8 * q) c8 (A q).2 k (0, 0, 0, 0)
          a.1 + 2 * a.2.1 = (∑ r ∈ Finset.range k, if 8 * q + r < n then f0 (8 * q + r) else 0) ∧
          a.2.2.1 + 2 * a.2.2.2 = (∑ r ∈ Finset.range k, if 8 * q + r < n then f1 (8 * q + r) else 0) := by
        intro k hk
        induction k with
        | zero => simp [accBlock8Loop]
        | succ k ihk =>
          obtain ⟨ih1, ih2⟩ := ihk (by omega)
          dsimp only [accBlock8Loop]
          set cur := accBlock8Loop (n - 8 * q) c8 (A q).2 k (0, 0, 0, 0)
          have hs := hstep k (by omega) cur.1 cur.2.1 cur.2.2.1 cur.2.2.2
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          exact ⟨hs.1.trans (by rw [ih1]), hs.2.trans (by rw [ih2])⟩
      exact hloop 8 (le_refl 8)
  have hadd (a b : Nat × Nat × Nat × Nat) (u1 u2 v1 v2 : Nat)
      (ha : a.1 + 2 * a.2.1 = u1 ∧ a.2.2.1 + 2 * a.2.2.2 = u2)
      (hb : b.1 + 2 * b.2.1 = v1 ∧ b.2.2.1 + 2 * b.2.2.2 = v2) :
      (accAdd a b).1 + 2 * (accAdd a b).2.1 = u1 + v1 ∧
      (accAdd a b).2.2.1 + 2 * (accAdd a b).2.2.2 = u2 + v2 := by
    dsimp only [accAdd]; constructor <;> omega
  have hlin (lo len : Nat) (hbd : lo + len ≤ 512) :
      let a := accBlocksLin n c A lo len
      a.1 + 2 * a.2.1 = (∑ k ∈ Finset.range len, blkSum f0 (lo + k)) ∧
      a.2.2.1 + 2 * a.2.2.2 = (∑ k ∈ Finset.range len, blkSum f1 (lo + k)) := by
    induction len with
    | zero => simp [accBlocksLin]
    | succ len ih =>
      rw [accBlocksLin, Finset.sum_range_succ, Finset.sum_range_succ]
      exact hadd _ _ _ _ _ _ (ih (by omega)) (hone (lo + len) (by omega))
  have htree : ∀ fuel lo len, lo + len ≤ 512 →
      let a := accBlocksTree n c A fuel lo len
      a.1 + 2 * a.2.1 = (∑ k ∈ Finset.range len, blkSum f0 (lo + k)) ∧
      a.2.2.1 + 2 * a.2.2.2 = (∑ k ∈ Finset.range len, blkSum f1 (lo + k)) := by
    intro fuel
    induction fuel with
    | zero => intro lo len hbd; exact hlin lo len hbd
    | succ fuel ih =>
      intro lo len hbd
      unfold accBlocksTree
      by_cases h0 : len = 0
      · subst h0; simp
      · have h0b : (len == 0) = false := beq_false_of_ne h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : len = 1
        · subst h1; simpa [Finset.sum_range_one] using hone lo (by omega)
        · have h1b : (len == 1) = false := beq_false_of_ne h1
          simp only [h1b, Bool.false_eq_true, ↓reduceIte]
          have hsplit (f : Nat → Nat) :
              ∑ k ∈ Finset.range len, blkSum f (lo + k) =
                (∑ k ∈ Finset.range (len / 2), blkSum f (lo + k)) +
                (∑ k ∈ Finset.range (len - len / 2), blkSum f (lo + len / 2 + k)) := by
            conv_lhs => rw [show len = len / 2 + (len - len / 2) by omega]
            rw [Finset.sum_range_add]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Nat.add_assoc]
          rw [hsplit f0, hsplit f1]
          exact hadd _ _ _ _ _ _ (ih lo (len / 2) (by omega)) (ih (lo + len / 2) (len - len / 2) (by omega))
  have hsum_blk (f : Nat → Nat) (q : Nat) :
      (∑ k ∈ Finset.range q, blkSum f k) = ∑ j ∈ Finset.range (min n (8 * q)), f j := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 (k : Nat) :
          ∑ j ∈ Finset.range (min n (8 * q + (k + 1))), f j =
            (∑ j ∈ Finset.range (min n (8 * q + k)), f j) +
            (if 8 * q + k < n then f (8 * q + k) else 0) := by
        by_cases hk : 8 * q + k < n
        · have hmin1 : min n (8 * q + (k + 1)) = (8 * q + k) + 1 := by omega
          have hmin2 : min n (8 * q + k) = 8 * q + k := by omega
          rw [hmin1, hmin2, Finset.sum_range_succ, ite_eq_left hk]
        · have hmin1 : min n (8 * q + (k + 1)) = n := by omega
          have hmin2 : min n (8 * q + k) = n := by omega
          rw [hmin1, hmin2, ite_eq_right hk, Nat.add_zero]
      have hloop : ∀ k,
          (∑ j ∈ Finset.range (min n (8 * q)), f j) +
            (∑ r ∈ Finset.range k, if 8 * q + r < n then f (8 * q + r) else 0) =
          ∑ j ∈ Finset.range (min n (8 * q + k)), f j := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk => rw [Finset.sum_range_succ, ← Nat.add_assoc, ihk, h1 k]
      rw [show 8 * (q + 1) = 8 * q + 8 by omega]
      exact hloop 8
  have hres := htree 6 0 m (by omega)
  simp only [Nat.zero_add] at hres
  rw [hsum_blk f0 m, hsum_blk f1 m] at hres
  exact hres

/-- Soundness of the SWAR single-row matrix-product verifier. -/
theorem checkRow_of_checkRowFast {n : Nat} (hn : n ≤ 300) (c : Nat)
    (A : Nat → Nat × Nat) (hA : ∀ j : Fin n, ∃ v : Row 77, wide A j.val = encode v)
    (d y : Nat) (hy : ∃ v : Row 77, y = encode v)
    (h : checkRowFast n c A d y = true) :
    checkRow n c (wide A) d y := by
  have hradix : radix = 2 ^ 924 := by
    unfold radix; rw [show (4096 : Nat) = 2 ^ 12 by rfl, ← pow_mul]
  have hradix_pos : 0 < radix := by unfold radix; exact Nat.pow_pos (by omega)
  have hM : ∀ j < n, 2047 * (wide A j % radix) < radix ∧ 2047 * (wide A j / radix) < radix := by
    intro j hj
    obtain ⟨v, hv⟩ := hA ⟨j, hj⟩
    rw [hv]
    exact encode_parts_bound v
  obtain ⟨vy, hvy⟩ := hy
  have hy_bd := encode_parts_bound vy
  rw [← hvy] at hy_bd
  obtain ⟨s, t, hst, hdec⟩ := product_decomp c (wide A) n
  have hacc := accBlocks_spec n c A ((n + 7) / 8) (by omega)
  have hmin : min n (8 * ((n + 7) / 8)) = n := by omega
  rw [hmin] at hacc
  obtain ⟨hs_eq, ht_eq⟩ := hst _ _ hacc.1 hacc.2
  obtain ⟨hre_lt, him_lt, hprod_eq⟩ := hdec hM hn
  unfold checkRowFast at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hand_two_pow (k z : Nat) : z &&& (2 ^ k - 1) = z % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod z k
  have hand924 (z : Nat) : z &&& m924 = z % radix := by
    rw [m924_eq, hand_two_pow 924 z, ← hradix]
  have hdiv924 (z : Nat) : z / pow2Fast 924 = z / radix := by
    have hdiv (k : Nat) (hk : k < 16384) : z / pow2Fast k = z / 2 ^ k := by
      rw [pow2Fast_eq k hk]
    rw [hdiv 924 (by omega), ← hradix]
  simp only [hand924, hdiv924] at h
  rw [← hs_eq, ← ht_eq] at h
  have hrhs_re_lt : (d % 3) * (y % radix) + 2 * (((d / 3) % 3) * (y / radix)) < radix := by
    have h1 : d % 3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have h2 : (d / 3) % 3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have ha : (d % 3) * (y % radix) ≤ 2 * (y % radix) := Nat.mul_le_mul_right _ h1
    have hb : ((d / 3) % 3) * (y / radix) ≤ 2 * (y / radix) := Nat.mul_le_mul_right _ h2
    omega
  have hrhs_im_lt : (d % 3) * (y / radix) + ((d / 3) % 3) * (y % radix) < radix := by
    have h1 : d % 3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have h2 : (d / 3) % 3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have ha : (d % 3) * (y / radix) ≤ 2 * (y / radix) := Nat.mul_le_mul_right _ h1
    have hb : ((d / 3) % 3) * (y % radix) ≤ 2 * (y % radix) := Nat.mul_le_mul_right _ h2
    omega
  have hmul_eq : mulWord d y =
      ((d % 3) * (y % radix) + 2 * (((d / 3) % 3) * (y / radix))) +
        radix * ((d % 3) * (y / radix) + ((d / 3) % 3) * (y % radix)) := by
    unfold mulWord
    have hdm : y = y % radix + radix * (y / radix) := (Nat.mod_add_div y radix).symm
    conv_lhs => arg 1; arg 2; rw [hdm]
    ring
  have hre_small := small_eq_of_swarMod3 _ _ hre_lt hrhs_re_lt h.1
  have him_small := small_eq_of_swarMod3 _ _ him_lt hrhs_im_lt h.2
  unfold checkRow compressed
  rw [hprod_eq, hmul_eq,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hre_lt,
      Nat.add_mul_div_left _ _ hradix_pos, Nat.div_eq_of_lt hre_lt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrhs_re_lt,
      Nat.add_mul_div_left _ _ hradix_pos, Nat.div_eq_of_lt hrhs_re_lt, Nat.zero_add]
  exact Prod.ext hre_small him_small

/-- Soundness of `checkRowsRange` over `[start, start + len)`. -/
theorem checkRowsRange_sound {n : Nat} (hn : n ≤ 300) (P : Nat → Nat)
    (A : Nat → Nat × Nat) (hA : ∀ j : Fin n, ∃ v : Row 77, wide A j.val = encode v)
    (d y : Nat → Nat) (start len : Nat)
    (hy : ∀ j, start ≤ j → j < start + len → ∃ v : Row 77, y j = encode v)
    (h : checkRowsRange n P A d y start len = true) :
    ∀ j, start ≤ j → j < start + len → checkRow n (P j) (wide A) (d j) (y j) := by
  intro j h1 h2
  have hj := allRangeChecks_sound len start h j h1 h2
  exact checkRow_of_checkRowFast hn (P j) A hA (d j) (y j) (hy j h1 h2) hj

/-! ### Fast nonzero coefficient verifier -/

def checkNonzeroRange (l r : Nat → Nat) (k : Nat) : Bool :=
  allRangeChecks (fun j =>
    let lj := l j; let rj := r j
    (lj % 3 != 0) || ((lj / 3) % 3 != 0) || (rj % 3 != 0) || ((rj / 3) % 3 != 0)) 0 k

theorem nonzero_of_checkNonzeroRange (l r : Nat → Nat) (k : Nat)
    (h : checkNonzeroRange l r k = true) :
    ∀ j : Fin 77, j.val < k → coeff (l j.val) ≠ 0 ∨ coeff (r j.val) ≠ 0 := by
  intro j hj
  have hm := allRangeChecks_sound k 0 h j.val (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, bne_iff_ne] at hm
  have hne (d : Nat) (h0 : d % 3 ≠ 0 ∨ (d / 3) % 3 ≠ 0) : coeff d ≠ 0 := by
    intro hzero
    have hre := congrArg F9.re hzero
    have him := congrArg F9.im hzero
    have hre' : ((d % 3 : Nat) : ZMod 3).val = 0 := congrArg ZMod.val hre
    have him' : (((d / 3) % 3 : Nat) : ZMod 3).val = 0 := congrArg ZMod.val him
    rw [ZMod.val_natCast, Nat.mod_mod] at hre' him'
    rcases h0 with h1 | h2
    · exact h1 hre'
    · exact h2 him'
  rcases hm with ((h1 | h2) | h3) | h4
  · exact Or.inl (hne _ (Or.inl h1))
  · exact Or.inl (hne _ (Or.inr h2))
  · exact Or.inr (hne _ (Or.inl h3))
  · exact Or.inr (hne _ (Or.inr h4))

/-- Verify all four `Products` obligations using SWAR matrix-product and nonzero checks. -/
theorem Products.of_check {a b q : Nat → Nat × Nat} {p undo l r : Nat → Nat}
    {va vb : Fin 210 → Row 77} {vq : Fin 77 → Row 77}
    (ha : ∀ s : Fin 210, wide a s.val = encode (va s))
    (hb : ∀ s : Fin 210, wide b s.val = encode (vb s))
    (hq : ∀ j : Fin 77, wide q j.val = encode (vq j))
    (hl : checkRowsRange 210 p a l (wide q) 0 77 = true)
    (hr : checkRowsRange 210 p b r (wide q) 0 77 = true)
    (hi : checkRowsRange 77 undo q (fun _ => 1) (fun j => pow2Fast (12 * j)) 0 77 = true)
    (hnz : checkNonzeroRange l r 77 = true) :
    Products a b q p undo l r where
  left_eq j := checkRowsRange_sound (by omega) p a (fun s => ⟨va s, ha s⟩)
    l (wide q) 0 77 (fun k _ hk => ⟨vq ⟨k, hk⟩, hq ⟨k, hk⟩⟩) hl j.val (Nat.zero_le _) j.isLt
  right_eq j := checkRowsRange_sound (by omega) p b (fun s => ⟨vb s, hb s⟩)
    r (wide q) 0 77 (fun k _ hk => ⟨vq ⟨k, hk⟩, hq ⟨k, hk⟩⟩) hr j.val (Nat.zero_le _) j.isLt
  inverse_eq j := by
    have hunit (k : Nat) (hk : k < 77) : pow2Fast (12 * k) = unitWord ⟨k, hk⟩ := by
      unfold unitWord; rw [pow2Fast_eq _ (by omega), Nat.shiftLeft_eq, Nat.one_mul]
    simpa only [hunit j.val j.isLt] using
      checkRowsRange_sound (by omega) undo q (fun k => ⟨vq k, hq k⟩)
        (fun _ => 1) (fun k => pow2Fast (12 * k)) 0 77
        (fun k _ hk => ⟨GlynnBoundary.packedUnit ⟨k, hk⟩, (hunit k hk).trans (unitWord_eq_encode ⟨k, hk⟩)⟩)
        hi j.val (Nat.zero_le _) j.isLt
  nonzero j := nonzero_of_checkNonzeroRange l r 77 hnz j j.isLt

/-! ### SWAR 8-row height mixed-matrix verifier (shared by Glynn and NRC) -/

private def plus8 (a1 a2 b1 b2 : Nat) : Nat × Nat :=
  let az := m8x77 ^^^ (a1 ||| a2)
  let bz := m8x77 ^^^ (b1 ||| b2)
  let an := a2 &&& (m8x77 ^^^ a1)
  let bn := b2 &&& (m8x77 ^^^ b1)
  ((az &&& b1) ||| (a1 &&& bz) ||| (an &&& bn),
   (az &&& bn) ||| (an &&& bz) ||| (a1 &&& b1))

private def opp8 (a1 a2 : Nat) : Nat × Nat := (a2 &&& (m8x77 ^^^ a1), a1)

private def times8 (s a1 a2 : Nat) : Nat × Nat :=
  if s == 0 then (0, 0) else if s == 1 then (a1, a2) else opp8 a1 a2

private def scale8 (sr si r1 r2 i1 i2 : Nat) : Nat × Nat × Nat × Nat :=
  let t1 := times8 sr r1 r2
  let t2 := times8 si i1 i2
  let t2o := opp8 t2.1 t2.2
  let p1 := plus8 t1.1 t1.2 t2o.1 t2o.2
  let t3 := times8 sr i1 i2
  let t4 := times8 si r1 r2
  let p2 := plus8 t3.1 t3.2 t4.1 t4.2
  (p1.1, p1.2, p2.1, p2.2)

private def addRow8 (a b : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let p1 := plus8 a.1 a.2.1 b.1 b.2.1
  let p2 := plus8 a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2
  (p1.1, p1.2, p2.1, p2.2)

private def unpackBlock8 (w : Nat) : Nat × Nat × Nat × Nat :=
  (w &&& m8x77, (w >>> 77) &&& m8x77, (w >>> 154) &&& m8x77, (w >>> 231) &&& m8x77)

private def packBlock8 (r : Nat × Nat × Nat × Nat) : Nat :=
  r.1 ||| (r.2.1 <<< 77) ||| (r.2.2.1 <<< 154) ||| (r.2.2.2 <<< 231)

private def evalChartStep (basisWord : Nat → Nat → Nat) (q : Nat) (acc : Nat × Nat × Nat × Nat)
    (j d : Nat) : Nat × Nat × Nat × Nat :=
  let bw := unpackBlock8 (basisWord j (8 * q))
  addRow8 acc (scale8 (d % 3) ((d / 3) % 3) bw.1 bw.2.1 bw.2.2.1 bw.2.2.2)

private def evalChartLoop (n : Nat) (basisWord : Nat → Nat → Nat) (q : Nat) :
    Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0)
  | j + 1 => evalChartStep basisWord q (evalChartLoop n basisWord q j) j ((n / 9 ^ j) % 9)

private def evalChartBlock8 (n : Nat) (basisWord : Nat → Nat → Nat) (q : Nat) : Nat :=
  packBlock8 (evalChartLoop n basisWord q 5)

def checkMixedBlocks (n : Nat) (basisWord : Nat → Nat → Nat) (a : Nat → Nat × Nat) : Nat → Bool
  | 0 => true
  | q + 1 =>
    let lhs := (a q).1
    let rhs := evalChartBlock8 n basisWord q
    let ok :=
      if q < 26 then lhs == rhs
      else ((lhs ^^^ rhs) &&& ((1 <<< 616) - 1)) == 0
    ok && checkMixedBlocks n basisWord a q

private theorem plus8_testBit (a1 a2 b1 b2 : Nat) (p1 p2 : Planes 77) (r : Nat) (hr : r < 8)
    (ha1 : ∀ k < 77, a1.testBit (308 * r + k) = p1.1.getLsbD k)
    (ha2 : ∀ k < 77, a2.testBit (308 * r + k) = p1.2.getLsbD k)
    (hb1 : ∀ k < 77, b1.testBit (308 * r + k) = p2.1.getLsbD k)
    (hb2 : ∀ k < 77, b2.testBit (308 * r + k) = p2.2.getLsbD k) :
    (∀ k < 77, (plus8 a1 a2 b1 b2).1.testBit (308 * r + k) = (plus p1 p2).1.getLsbD k) ∧
    (∀ k < 77, (plus8 a1 a2 b1 b2).2.testBit (308 * r + k) = (plus p1 p2).2.getLsbD k) := by
  have hm (k : Nat) (hk : k < 77) : m8x77.testBit (308 * r + k) = true := by
    rw [testBit_m8x77]
    have h1 : 308 * r + k < 2464 := by omega
    have h2 : (308 * r + k) % 308 = k := by omega
    simp [h1, h2, hk]
  constructor <;> intro k hk <;>
    simp only [plus8, plus, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hm k hk, ha1 k hk, ha2 k hk, hb1 k hk, hb2 k hk, hk, decide_true, Bool.true_and,
      Bool.true_xor]

private theorem opp8_testBit (a1 a2 : Nat) (p : Planes 77) (r : Nat) (hr : r < 8)
    (ha1 : ∀ k < 77, a1.testBit (308 * r + k) = p.1.getLsbD k)
    (ha2 : ∀ k < 77, a2.testBit (308 * r + k) = p.2.getLsbD k) :
    (∀ k < 77, (opp8 a1 a2).1.testBit (308 * r + k) = (opposite p).1.getLsbD k) ∧
    (∀ k < 77, (opp8 a1 a2).2.testBit (308 * r + k) = (opposite p).2.getLsbD k) := by
  have hm (k : Nat) (hk : k < 77) : m8x77.testBit (308 * r + k) = true := by
    rw [testBit_m8x77]
    have h1 : 308 * r + k < 2464 := by omega
    have h2 : (308 * r + k) % 308 = k := by omega
    simp [h1, h2, hk]
  constructor <;> intro k hk <;>
    simp only [opp8, opposite, Nat.testBit_and, Nat.testBit_xor,
      BitVec.getLsbD_and, BitVec.getLsbD_not,
      hm k hk, ha1 k hk, ha2 k hk, hk, decide_true, Bool.true_and, Bool.true_xor]

private theorem times8_testBit (s : Nat) (hs : s < 3) (a1 a2 : Nat) (p : Planes 77) (r : Nat) (hr : r < 8)
    (ha1 : ∀ k < 77, a1.testBit (308 * r + k) = p.1.getLsbD k)
    (ha2 : ∀ k < 77, a2.testBit (308 * r + k) = p.2.getLsbD k) :
    (∀ k < 77, (times8 s a1 a2).1.testBit (308 * r + k) = (times (s : ZMod 3) p).1.getLsbD k) ∧
    (∀ k < 77, (times8 s a1 a2).2.testBit (308 * r + k) = (times (s : ZMod 3) p).2.getLsbD k) := by
  match s with
  | 0 => simp [times8, times]
  | 1 =>
    simp only [times8, times, Nat.cast_one, ↓reduceIte]
    exact ⟨ha1, ha2⟩
  | 2 =>
    have h20 : ((2 : Nat) : ZMod 3) ≠ 0 := by decide
    have h21 : ((2 : Nat) : ZMod 3) ≠ 1 := by decide
    simp only [times8, times, h20, h21, ↓reduceIte]
    exact opp8_testBit a1 a2 p r hr ha1 ha2
  | k + 3 => omega

private theorem scale8_testBit (d : Nat) (a1 a2 b1 b2 : Nat) (v : Row 77) (r : Nat) (hr : r < 8)
    (ha1 : ∀ k < 77, a1.testBit (308 * r + k) = v.1.1.getLsbD k)
    (ha2 : ∀ k < 77, a2.testBit (308 * r + k) = v.1.2.getLsbD k)
    (hb1 : ∀ k < 77, b1.testBit (308 * r + k) = v.2.1.getLsbD k)
    (hb2 : ∀ k < 77, b2.testBit (308 * r + k) = v.2.2.getLsbD k) :
    let sc := scale8 (d % 3) ((d / 3) % 3) a1 a2 b1 b2
    let sv := scale (coeff d) v
    (∀ k < 77, sc.1.testBit (308 * r + k) = sv.1.1.getLsbD k) ∧
    (∀ k < 77, sc.2.1.testBit (308 * r + k) = sv.1.2.getLsbD k) ∧
    (∀ k < 77, sc.2.2.1.testBit (308 * r + k) = sv.2.1.getLsbD k) ∧
    (∀ k < 77, sc.2.2.2.testBit (308 * r + k) = sv.2.2.getLsbD k) := by
  have ht1 := times8_testBit (d % 3) (Nat.mod_lt _ (by omega)) a1 a2 v.1 r hr ha1 ha2
  have ht2 := times8_testBit ((d / 3) % 3) (Nat.mod_lt _ (by omega)) b1 b2 v.2 r hr hb1 hb2
  have ht2o := opp8_testBit _ _ _ r hr ht2.1 ht2.2
  have hp1 := plus8_testBit _ _ _ _ _ _ r hr ht1.1 ht1.2 ht2o.1 ht2o.2
  have ht3 := times8_testBit (d % 3) (Nat.mod_lt _ (by omega)) b1 b2 v.2 r hr hb1 hb2
  have ht4 := times8_testBit ((d / 3) % 3) (Nat.mod_lt _ (by omega)) a1 a2 v.1 r hr ha1 ha2
  have hp2 := plus8_testBit _ _ _ _ _ _ r hr ht3.1 ht3.2 ht4.1 ht4.2
  exact ⟨hp1.1, hp1.2, hp2.1, hp2.2⟩

private theorem addRow8_testBit (a b : Nat × Nat × Nat × Nat) (u v : Row 77) (r : Nat) (hr : r < 8)
    (ha1 : ∀ k < 77, a.1.testBit (308 * r + k) = u.1.1.getLsbD k)
    (ha2 : ∀ k < 77, a.2.1.testBit (308 * r + k) = u.1.2.getLsbD k)
    (ha3 : ∀ k < 77, a.2.2.1.testBit (308 * r + k) = u.2.1.getLsbD k)
    (ha4 : ∀ k < 77, a.2.2.2.testBit (308 * r + k) = u.2.2.getLsbD k)
    (hb1 : ∀ k < 77, b.1.testBit (308 * r + k) = v.1.1.getLsbD k)
    (hb2 : ∀ k < 77, b.2.1.testBit (308 * r + k) = v.1.2.getLsbD k)
    (hb3 : ∀ k < 77, b.2.2.1.testBit (308 * r + k) = v.2.1.getLsbD k)
    (hb4 : ∀ k < 77, b.2.2.2.testBit (308 * r + k) = v.2.2.getLsbD k) :
    let c := addRow8 a b
    let w := add u v
    (∀ k < 77, c.1.testBit (308 * r + k) = w.1.1.getLsbD k) ∧
    (∀ k < 77, c.2.1.testBit (308 * r + k) = w.1.2.getLsbD k) ∧
    (∀ k < 77, c.2.2.1.testBit (308 * r + k) = w.2.1.getLsbD k) ∧
    (∀ k < 77, c.2.2.2.testBit (308 * r + k) = w.2.2.getLsbD k) := by
  have hp1 := plus8_testBit _ _ _ _ u.1 v.1 r hr ha1 ha2 hb1 hb2
  have hp2 := plus8_testBit _ _ _ _ u.2 v.2 r hr ha3 ha4 hb3 hb4
  exact ⟨hp1.1, hp1.2, hp2.1, hp2.2⟩

private theorem m8x77_and_bound (x : Nat) (b : Nat) (h : b % 308 ≥ 77 ∨ b ≥ 2464) :
    (x &&& m8x77).testBit b = false := by
  rw [Nat.testBit_and, testBit_m8x77]
  rcases h with h1 | h2
  · have : ¬ b % 308 < 77 := by omega
    simp [this]
  · have : ¬ b < 2464 := by omega
    simp [this]

private theorem packBlock8_masked (p : Nat × Nat × Nat × Nat)
    (h1 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → p.1.testBit b = false)
    (h2 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → p.2.1.testBit b = false)
    (h3 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → p.2.2.1.testBit b = false)
    (h4 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → p.2.2.2.testBit b = false)
    (r k : Nat) (hr : r < 8) (hk : k < 77) :
    (packBlock8 p).testBit (308 * r + k) = p.1.testBit (308 * r + k) ∧
    (packBlock8 p).testBit (308 * r + 77 + k) = p.2.1.testBit (308 * r + k) ∧
    (packBlock8 p).testBit (308 * r + 154 + k) = p.2.2.1.testBit (308 * r + k) ∧
    (packBlock8 p).testBit (308 * r + 231 + k) = p.2.2.2.testBit (308 * r + k) := by
  unfold packBlock8
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have z2 : (decide (77 ≤ 308 * r + k) && p.2.1.testBit (308 * r + k - 77)) = false := by
      by_cases hge : 77 ≤ 308 * r + k
      · rw [h2 _ (Or.inl (by omega))]; simp
      · simp [hge]
    have z3 : (decide (154 ≤ 308 * r + k) && p.2.2.1.testBit (308 * r + k - 154)) = false := by
      by_cases hge : 154 ≤ 308 * r + k
      · rw [h3 _ (Or.inl (by omega))]; simp
      · simp [hge]
    have z4 : (decide (231 ≤ 308 * r + k) && p.2.2.2.testBit (308 * r + k - 231)) = false := by
      by_cases hge : 231 ≤ 308 * r + k
      · rw [h4 _ (Or.inl (by omega))]; simp
      · simp [hge]
    simp [z2, z3, z4]
  · simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have z1 : p.1.testBit (308 * r + 77 + k) = false := h1 _ (Or.inl (by omega))
    have z3 : (decide (154 ≤ 308 * r + 77 + k) && p.2.2.1.testBit (308 * r + 77 + k - 154)) = false := by
      by_cases hge : 154 ≤ 308 * r + 77 + k
      · rw [h3 _ (Or.inl (by omega))]; simp
      · simp [hge]
    have z4 : (decide (231 ≤ 308 * r + 77 + k) && p.2.2.2.testBit (308 * r + 77 + k - 231)) = false := by
      by_cases hge : 231 ≤ 308 * r + 77 + k
      · rw [h4 _ (Or.inl (by omega))]; simp
      · simp [hge]
    have hge : 77 ≤ 308 * r + 77 + k := by omega
    have hsub : 308 * r + 77 + k - 77 = 308 * r + k := by omega
    simp [z1, z3, z4, hge, hsub]
  · simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have z1 : p.1.testBit (308 * r + 154 + k) = false := h1 _ (Or.inl (by omega))
    have z2 : p.2.1.testBit (308 * r + 154 + k - 77) = false := h2 _ (Or.inl (by omega))
    have z4 : (decide (231 ≤ 308 * r + 154 + k) && p.2.2.2.testBit (308 * r + 154 + k - 231)) = false := by
      by_cases hge : 231 ≤ 308 * r + 154 + k
      · rw [h4 _ (Or.inl (by omega))]; simp
      · simp [hge]
    have hge : 154 ≤ 308 * r + 154 + k := by omega
    have hsub : 308 * r + 154 + k - 154 = 308 * r + k := by omega
    simp [z1, z2, z4, hge, hsub]
  · simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have z1 : p.1.testBit (308 * r + 231 + k) = false := h1 _ (Or.inl (by omega))
    have z2 : p.2.1.testBit (308 * r + 231 + k - 77) = false := h2 _ (Or.inl (by omega))
    have z3 : p.2.2.1.testBit (308 * r + 231 + k - 154) = false := h3 _ (Or.inl (by omega))
    have hge : 231 ≤ 308 * r + 231 + k := by omega
    have hsub : 308 * r + 231 + k - 231 = 308 * r + k := by omega
    simp [z1, z2, z3, hge, hsub]

private theorem plus8_masked (a1 a2 b1 b2 : Nat)
    (ha1 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → a1.testBit b = false)
    (ha2 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → a2.testBit b = false)
    (hb1 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → b1.testBit b = false)
    (hb2 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → b2.testBit b = false) :
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → (plus8 a1 a2 b1 b2).1.testBit b = false) ∧
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → (plus8 a1 a2 b1 b2).2.testBit b = false) := by
  have hm (b : Nat) (hb : b % 308 ≥ 77 ∨ b ≥ 2464) : m8x77.testBit b = false := by
    rw [testBit_m8x77]
    rcases hb with h1 | h2
    · simp [show ¬ b % 308 < 77 by omega]
    · simp [show ¬ b < 2464 by omega]
  constructor <;> intro b hb <;>
    simp [plus8, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      hm b hb, ha1 b hb, ha2 b hb, hb1 b hb, hb2 b hb]

private theorem opp8_masked (a1 a2 : Nat)
    (ha1 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → a1.testBit b = false)
    (ha2 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → a2.testBit b = false) :
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → (opp8 a1 a2).1.testBit b = false) ∧
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → (opp8 a1 a2).2.testBit b = false) := by
  constructor <;> intro b hb <;> simp [opp8, Nat.testBit_and, ha1 b hb, ha2 b hb]

private theorem times8_masked (s a1 a2 : Nat)
    (ha1 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → a1.testBit b = false)
    (ha2 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → a2.testBit b = false) :
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → (times8 s a1 a2).1.testBit b = false) ∧
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → (times8 s a1 a2).2.testBit b = false) := by
  unfold times8
  split_ifs
  · exact ⟨fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _⟩
  · exact ⟨ha1, ha2⟩
  · exact opp8_masked a1 a2 ha1 ha2

private theorem scale8_masked (sr si r1 r2 i1 i2 : Nat)
    (hr1 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → r1.testBit b = false)
    (hr2 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → r2.testBit b = false)
    (hi1 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → i1.testBit b = false)
    (hi2 : ∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → i2.testBit b = false) :
    let sc := scale8 sr si r1 r2 i1 i2
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → sc.1.testBit b = false) ∧
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → sc.2.1.testBit b = false) ∧
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → sc.2.2.1.testBit b = false) ∧
    (∀ b, (b % 308 ≥ 77 ∨ b ≥ 2464) → sc.2.2.2.testBit b = false) := by
  have ht1 := times8_masked sr r1 r2 hr1 hr2
  have ht2 := times8_masked si i1 i2 hi1 hi2
  have ht2o := opp8_masked _ _ ht2.1 ht2.2
  have hp1 := plus8_masked _ _ _ _ ht1.1 ht1.2 ht2o.1 ht2o.2
  have ht3 := times8_masked sr i1 i2 hi1 hi2
  have ht4 := times8_masked si r1 r2 hr1 hr2
  have hp2 := plus8_masked _ _ _ _ ht3.1 ht3.2 ht4.1 ht4.2
  exact ⟨hp1.1, hp1.2, hp2.1, hp2.2⟩

private theorem addRow8_masked (a b : Nat × Nat × Nat × Nat)
    (ha1 : ∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → a.1.testBit x = false)
    (ha2 : ∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → a.2.1.testBit x = false)
    (ha3 : ∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → a.2.2.1.testBit x = false)
    (ha4 : ∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → a.2.2.2.testBit x = false)
    (hb1 : ∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → b.1.testBit x = false)
    (hb2 : ∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → b.2.1.testBit x = false)
    (hb3 : ∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → b.2.2.1.testBit x = false)
    (hb4 : ∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → b.2.2.2.testBit x = false) :
    let c := addRow8 a b
    (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → c.1.testBit x = false) ∧
    (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → c.2.1.testBit x = false) ∧
    (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → c.2.2.1.testBit x = false) ∧
    (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → c.2.2.2.testBit x = false) := by
  have hp1 := plus8_masked _ _ _ _ ha1 ha2 hb1 hb2
  have hp2 := plus8_masked _ _ _ _ ha3 ha4 hb3 hb4
  exact ⟨hp1.1, hp1.2, hp2.1, hp2.2⟩

private def prodLoop5 (c : Fin 5 → F9) (M : Fin 5 → Row 77) : Nat → Row 77
  | 0 => ((0, 0), (0, 0))
  | j + 1 =>
    if hj : j < 5 then add (prodLoop5 c M j) (scale (c ⟨j, hj⟩) (M ⟨j, hj⟩))
    else prodLoop5 c M j

/-- Soundness of the SWAR 8-row height mixed-matrix verifier (shared by Glynn and NRC). -/
theorem mixed_eq_of_checkMixedBlocks (n : Nat) (basisWord : Nat → Nat → Nat)
    (hshift : ∀ j < 5, ∀ s < 210, basisWord j s = basisWord j (8 * (s / 8)) >>> (308 * (s % 8)))
    (a : Nat → Nat × Nat) (h : checkMixedBlocks n basisWord a 27 = true)
    (c : Fin 5 → F9) (hc : ∀ j : Fin 5, c j = coeff ((n / 9 ^ j.val) % 9)) (s : Fin 210) :
    ((BitVec.ofNat 77 (compact a s.val), BitVec.ofNat 77 (compact a s.val >>> 77)),
     (BitVec.ofNat 77 (compact a s.val >>> 154), BitVec.ofNat 77 (compact a s.val >>> 231))) =
      GlynnPacked.product c (fun j : Fin 5 =>
        ((BitVec.ofNat 77 (basisWord j.val s.val), BitVec.ofNat 77 (basisWord j.val s.val >>> 77)),
         (BitVec.ofNat 77 (basisWord j.val s.val >>> 154), BitVec.ofNat 77 (basisWord j.val s.val >>> 231)))) := by
  set q := s.val / 8
  set r := s.val % 8
  have hq : q < 27 := by have := s.isLt; omega
  have hr : r < 8 := Nat.mod_lt _ (by omega)
  have hblk_at : ∀ m, checkMixedBlocks n basisWord a m = true → ∀ q' < m,
      (if q' < 26 then (a q').1 = evalChartBlock8 n basisWord q'
       else (((a q').1 ^^^ evalChartBlock8 n basisWord q') &&& ((1 <<< 616) - 1)) = 0) := by
    intro m hm
    induction m with
    | zero => intro _ hlt; omega
    | succ m ih =>
      simp only [checkMixedBlocks, Bool.and_eq_true] at hm
      intro q' hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact ih hm.2 q' hlt'
      · by_cases h26 : q' < 26
        · simp only [h26, ↓reduceIte, beq_iff_eq] at hm ⊢; exact hm.1
        · simp only [h26, ↓reduceIte, beq_iff_eq] at hm ⊢; exact hm.1
  have hblk := hblk_at 27 h q hq
  have htb_shl_sub_one (n i : Nat) : ((1 <<< n) - 1).testBit i = decide (i < n) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  have hbit_eq (off : Nat) (hoff : off < 308) :
      (a q).1.testBit (308 * r + off) = (evalChartBlock8 n basisWord q).testBit (308 * r + off) := by
    by_cases h26 : q < 26
    · rw [ite_eq_left h26] at hblk; rw [hblk]
    · rw [ite_eq_right h26] at hblk
      have hr2 : r < 2 := by have := s.isLt; omega
      have hlt616 : 308 * r + off < 616 := by omega
      have htb := congrArg (fun t => t.testBit (308 * r + off)) hblk
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
          htb_shl_sub_one 616] at htb
      simp only [hlt616, decide_true, Bool.and_true] at htb
      cases h1 : (a q).1.testBit (308 * r + off) <;>
        cases h2 : (evalChartBlock8 n basisWord q).testBit (308 * r + off) <;>
        simp_all
  let mkRow (j : Fin 5) : Row 77 :=
    ((BitVec.ofNat 77 (basisWord j.val s.val), BitVec.ofNat 77 (basisWord j.val s.val >>> 77)),
     (BitVec.ofNat 77 (basisWord j.val s.val >>> 154), BitVec.ofNat 77 (basisWord j.val s.val >>> 231)))
  have hbasis (j : Fin 5) :
      let bw := unpackBlock8 (basisWord j.val (8 * q))
      (∀ k < 77, bw.1.testBit (308 * r + k) = (mkRow j).1.1.getLsbD k) ∧
      (∀ k < 77, bw.2.1.testBit (308 * r + k) = (mkRow j).1.2.getLsbD k) ∧
      (∀ k < 77, bw.2.2.1.testBit (308 * r + k) = (mkRow j).2.1.getLsbD k) ∧
      (∀ k < 77, bw.2.2.2.testBit (308 * r + k) = (mkRow j).2.2.getLsbD k) := by
    have hsj := hshift j.val j.isLt s.val s.isLt
    have hm (k : Nat) (hk : k < 77) : m8x77.testBit (308 * r + k) = true := by
      rw [testBit_m8x77]
      have h1 : 308 * r + k < 2464 := by omega
      have h2 : (308 * r + k) % 308 = k := by omega
      simp [h1, h2, hk]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;>
      simp only [unpackBlock8, mkRow, Nat.testBit_and, Nat.testBit_shiftRight, hm k hk,
        Bool.and_true, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, hk,
        decide_true, Bool.true_and, hsj]
    · rfl
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
  have hbasis_m (j : Fin 5) :
      let bw := unpackBlock8 (basisWord j.val (8 * q))
      (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → bw.1.testBit x = false) ∧
      (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → bw.2.1.testBit x = false) ∧
      (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → bw.2.2.1.testBit x = false) ∧
      (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → bw.2.2.2.testBit x = false) :=
    ⟨fun x hx => m8x77_and_bound _ x hx, fun x hx => m8x77_and_bound _ x hx,
     fun x hx => m8x77_and_bound _ x hx, fun x hx => m8x77_and_bound _ x hx⟩
  -- Relate the 5-step accumulation in `evalChartLoop` to `GlynnPacked.product`
  have hprod_eq : GlynnPacked.product c mkRow = prodLoop5 c mkRow 5 := rfl
  have hloop : ∀ m ≤ 5,
      let t := evalChartLoop n basisWord q m
      let v := prodLoop5 c mkRow m
      ((∀ k < 77, t.1.testBit (308 * r + k) = v.1.1.getLsbD k) ∧
       (∀ k < 77, t.2.1.testBit (308 * r + k) = v.1.2.getLsbD k) ∧
       (∀ k < 77, t.2.2.1.testBit (308 * r + k) = v.2.1.getLsbD k) ∧
       (∀ k < 77, t.2.2.2.testBit (308 * r + k) = v.2.2.getLsbD k)) ∧
      ((∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → t.1.testBit x = false) ∧
       (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → t.2.1.testBit x = false) ∧
       (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → t.2.2.1.testBit x = false) ∧
       (∀ x, (x % 308 ≥ 77 ∨ x ≥ 2464) → t.2.2.2.testBit x = false)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨⟨fun _ _ => by simp [evalChartLoop, prodLoop5],
               fun _ _ => by simp [evalChartLoop, prodLoop5],
               fun _ _ => by simp [evalChartLoop, prodLoop5],
               fun _ _ => by simp [evalChartLoop, prodLoop5]⟩,
              ⟨fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _,
               fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _⟩⟩
    | succ m ihm =>
      obtain ⟨ht, hmsk⟩ := ihm (by omega)
      have hm5 : m < 5 := by omega
      let j : Fin 5 := ⟨m, hm5⟩
      have hsc := scale8_testBit ((n / 9 ^ m) % 9) _ _ _ _ (mkRow j) r hr
        (hbasis j).1 (hbasis j).2.1 (hbasis j).2.2.1 (hbasis j).2.2.2
      rw [← hc j] at hsc
      have hadd := addRow8_testBit (evalChartLoop n basisWord q m) _ (prodLoop5 c mkRow m) _ r hr
        ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2
      have hscm := scale8_masked ((n / 9 ^ m) % 9 % 3) ((n / 9 ^ m) % 9 / 3 % 3) _ _ _ _
        (hbasis_m j).1 (hbasis_m j).2.1 (hbasis_m j).2.2.1 (hbasis_m j).2.2.2
      have haddm := addRow8_masked (evalChartLoop n basisWord q m) _
        hmsk.1 hmsk.2.1 hmsk.2.2.1 hmsk.2.2.2 hscm.1 hscm.2.1 hscm.2.2.1 hscm.2.2.2
      refine ⟨?_, ?_⟩
      · simpa only [evalChartLoop, evalChartStep, prodLoop5, hm5, ↓reduceDIte] using hadd
      · simpa only [evalChartLoop, evalChartStep] using haddm
  obtain ⟨ht4, hm4⟩ := hloop 5 (le_refl 5)
  rw [hprod_eq]
  have hcomp_bit (p k : Nat) (hp : p < 4) (hk : k < 77) :
      (BitVec.ofNat 77 (compact a s.val >>> (77 * p))).getLsbD k =
        (evalChartBlock8 n basisWord q).testBit (308 * r + 77 * p + k) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, hk, decide_true,
      Bool.true_and, Nat.testBit_shiftRight]
    rw [compact_testBit a s.val (77 * p + k) (by omega), hbit_eq (77 * p + k) (by omega)]
    congr 1; omega
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hp := packBlock8_masked (evalChartLoop n basisWord q 5) hm4.1 hm4.2.1 hm4.2.2.1 hm4.2.2.2 r k hr hk
    simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, evalChartBlock8] using
      (hcomp_bit 0 k (by omega) hk).trans (hp.1.trans (ht4.1 k hk))
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hp := packBlock8_masked (evalChartLoop n basisWord q 5) hm4.1 hm4.2.1 hm4.2.2.1 hm4.2.2.2 r k hr hk
    simpa only [Nat.mul_one, evalChartBlock8] using
      (hcomp_bit 1 k (by omega) hk).trans (hp.2.1.trans (ht4.2.1 k hk))
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hp := packBlock8_masked (evalChartLoop n basisWord q 5) hm4.1 hm4.2.1 hm4.2.2.1 hm4.2.2.2 r k hr hk
    simpa only [evalChartBlock8] using
      (hcomp_bit 2 k (by omega) hk).trans (hp.2.2.1.trans (ht4.2.2.1 k hk))
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hp := packBlock8_masked (evalChartLoop n basisWord q 5) hm4.1 hm4.2.1 hm4.2.2.1 hm4.2.2.2 r k hr hk
    simpa only [evalChartBlock8] using
      (hcomp_bit 3 k (by omega) hk).trans (hp.2.2.2.trans (ht4.2.2.2 k hk))

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs
