module

public import TruthMines.Results.ShannonCapacitySevenCycle.ShardHelpers
public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator

/-!
# Soundness of `BitwiseSymmEvaluator` (`checkBwSymmBlockBatch_sound`)

Proves pure-kernel soundness of the `65536`-bit GMP delta-swap `256 × 256` block-transpose
symmetry verifier, establishing `FastSymmBlockOK nG sepByA blk` for all `blk ∈ blocks`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable section

/-! ## 1. Binary Shift-and-Or Packing Specifications (`packBits256`, `packRows256`) -/

private theorem bcond_zero_or_shift (lo hi s : ℕ) :
    bcond (Nat.beq hi 0) lo (lo ||| (hi <<< s)) = (lo ||| (hi <<< s)) := by
  simp only [bcond_eq_ite, nat_beq_eq_true]
  split_ifs with h0
  · subst h0; simp
  · rfl

private theorem packBitsJoin_testBit {halfCnt : ℕ} {sub : ℕ → ℕ} {f : ℕ → Bool}
    (hSub : ∀ base i, (sub base).testBit i = (decide (i < halfCnt) && f (base + i)))
    (base i : ℕ) :
    (packBitsJoin halfCnt sub base).testBit i =
      (decide (i < 2 * halfCnt) && f (base + i)) := by
  unfold packBitsJoin
  simp only [forceNat_eq, nat_add_eq]
  rw [bcond_zero_or_shift, Nat.testBit_or, Nat.testBit_shiftLeft, hSub, hSub]
  by_cases hlt : i < halfCnt
  · have hlt2 : i < 2 * halfCnt := by omega
    have hnge : ¬(i ≥ halfCnt) := by omega
    simp [hlt, hlt2, hnge]
  · have hge : i ≥ halfCnt := by omega
    have hadd : base + halfCnt + (i - halfCnt) = base + i := by omega
    rw [hadd]
    by_cases hlt2 : i < 2 * halfCnt
    · have hsubLt : i - halfCnt < halfCnt := by omega
      simp [hlt, hge, hlt2, hsubLt]
    · have hsubNlt : ¬(i - halfCnt < halfCnt) := by omega
      simp [hlt, hge, hlt2, hsubNlt]

theorem packBits256_testBit (f : ℕ → Bool) (base i : ℕ) :
    (packBits256 f base).testBit i = (decide (i < 256) && f (base + i)) := by
  have h1 : ∀ b j, (packBits1 f b).testBit j = (decide (j < 1) && f (b + j)) := by
    intro b j
    unfold packBits1
    rw [bcond_eq_ite]
    by_cases hj : j = 0
    · subst hj; cases f b <;> rfl
    · have hnlt : ¬(j < 1) := by omega
      have h1z : (1 : ℕ).testBit j = false := by
        rw [show (1 : ℕ) = 2 ^ 1 - 1 from rfl, Nat.testBit_two_pow_sub_one]
        simp [hnlt]
      cases f b <;> simp [hnlt, h1z]
  have h2 : ∀ b j, (packBits2 f b).testBit j = (decide (j < 2 * 1) && f (b + j)) :=
    packBitsJoin_testBit h1
  have h4 : ∀ b j, (packBits4 f b).testBit j = (decide (j < 2 * 2) && f (b + j)) :=
    packBitsJoin_testBit h2
  have h8 : ∀ b j, (packBits8 f b).testBit j = (decide (j < 2 * 4) && f (b + j)) :=
    packBitsJoin_testBit h4
  have h16 : ∀ b j, (packBits16 f b).testBit j = (decide (j < 2 * 8) && f (b + j)) :=
    packBitsJoin_testBit h8
  have h32 : ∀ b j, (packBits32 f b).testBit j = (decide (j < 2 * 16) && f (b + j)) :=
    packBitsJoin_testBit h16
  have h64 : ∀ b j, (packBits64 f b).testBit j = (decide (j < 2 * 32) && f (b + j)) :=
    packBitsJoin_testBit h32
  have h128 : ∀ b j, (packBits128 f b).testBit j = (decide (j < 2 * 64) && f (b + j)) :=
    packBitsJoin_testBit h64
  have h256 : ∀ b j, (packBits256 f b).testBit j = (decide (j < 2 * 128) && f (b + j)) :=
    packBitsJoin_testBit h128
  simpa using h256 base i

private theorem packRowsJoin_testBit {halfCnt shiftBits : ℕ} {sub : ℕ → ℕ}
    (rowBit : ℕ → ℕ → Bool)
    (hShift : shiftBits = 256 * halfCnt)
    (hSub : ∀ base p, (sub base).testBit p =
      (decide (p < 256 * halfCnt) && rowBit (base + p / 256) (p % 256)))
    (base p : ℕ) :
    (packRowsJoin halfCnt shiftBits sub base).testBit p =
      (decide (p < 256 * (2 * halfCnt)) && rowBit (base + p / 256) (p % 256)) := by
  unfold packRowsJoin
  simp only [forceNat_eq, nat_add_eq]
  rw [bcond_zero_or_shift, Nat.testBit_or, Nat.testBit_shiftLeft, hShift, hSub, hSub]
  by_cases hlt : p < 256 * halfCnt
  · have hlt2 : p < 256 * (2 * halfCnt) := by omega
    have hnge : ¬(p ≥ 256 * halfCnt) := by omega
    simp [hlt, hlt2, hnge]
  · have hge : p ≥ 256 * halfCnt := by omega
    set q := p - 256 * halfCnt
    have hpEq : p = q + 256 * halfCnt := by omega
    have hDiv : p / 256 = q / 256 + halfCnt := by
      rw [hpEq, Nat.mul_comm 256 halfCnt, Nat.add_mul_div_right _ _ (by decide : 0 < 256)]
    have hMod : p % 256 = q % 256 := by
      rw [hpEq, Nat.mul_comm 256 halfCnt, Nat.add_mul_mod_self_right]
    have hBase : base + halfCnt + q / 256 = base + p / 256 := by omega
    rw [hBase, ← hMod]
    by_cases hlt2 : p < 256 * (2 * halfCnt)
    · have hqLt : q < 256 * halfCnt := by omega
      simp [hlt, hge, hlt2, hqLt]
    · have hqNlt : ¬(q < 256 * halfCnt) := by omega
      simp [hlt, hge, hlt2, hqNlt]

theorem packRows256_testBit {f : ℕ → ℕ}
    (hf : ∀ u p, 256 ≤ p → (f u).testBit p = false) (base p : ℕ) :
    (packRows256 f base).testBit p =
      (decide (p < 65536) && (f (base + p / 256)).testBit (p % 256)) := by
  let rb (r c : ℕ) : Bool := (f r).testBit c
  have h1 : ∀ b q, (f b).testBit q =
      (decide (q < 256 * 1) && rb (b + q / 256) (q % 256)) := by
    intro b q
    dsimp only [rb]
    by_cases hq : q < 256
    · have hlt1 : q < 256 * 1 := by omega
      rw [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq, Nat.add_zero]
      simp [hlt1]
    · have hnlt1 : ¬(q < 256 * 1) := by omega
      rw [hf b q (by omega)]
      simp [hnlt1]
  have h2 : ∀ b q, (packRows2 f b).testBit q =
      (decide (q < 256 * 2) && rb (b + q / 256) (q % 256)) :=
    packRowsJoin_testBit rb (shiftBits := 256) rfl h1
  have h4 : ∀ b q, (packRows4 f b).testBit q =
      (decide (q < 256 * 4) && rb (b + q / 256) (q % 256)) :=
    packRowsJoin_testBit rb (shiftBits := 512) rfl h2
  have h8 : ∀ b q, (packRows8 f b).testBit q =
      (decide (q < 256 * 8) && rb (b + q / 256) (q % 256)) :=
    packRowsJoin_testBit rb (shiftBits := 1024) rfl h4
  have h16 : ∀ b q, (packRows16 f b).testBit q =
      (decide (q < 256 * 16) && rb (b + q / 256) (q % 256)) :=
    packRowsJoin_testBit rb (shiftBits := 2048) rfl h8
  have h32 : ∀ b q, (packRows32 f b).testBit q =
      (decide (q < 256 * 32) && rb (b + q / 256) (q % 256)) :=
    packRowsJoin_testBit rb (shiftBits := 4096) rfl h16
  have h64 : ∀ b q, (packRows64 f b).testBit q =
      (decide (q < 256 * 64) && rb (b + q / 256) (q % 256)) :=
    packRowsJoin_testBit rb (shiftBits := 8192) rfl h32
  have h128 : ∀ b q, (packRows128 f b).testBit q =
      (decide (q < 256 * 128) && rb (b + q / 256) (q % 256)) :=
    packRowsJoin_testBit rb (shiftBits := 16384) rfl h64
  have h256 : ∀ b q, (packRows256 f b).testBit q =
      (decide (q < 256 * 256) && rb (b + q / 256) (q % 256)) :=
    packRowsJoin_testBit rb (shiftBits := 32768) rfl h128
  simpa [rb] using h256 base p

/-! ## 2. Mask Specifications (`mkStrictLower256`, `mkDeltaMask256`) -/

private theorem strictLowerRow_testBit (i p : ℕ) :
    (strictLowerRow i).testBit p = decide (p < min i 256) := by
  unfold strictLowerRow
  simp only [bcond_eq_ite, nat_ble_eq_true, Nat.shiftLeft_eq, one_mul]
  have hEq : (if i ≤ 256 then i else 256) = min i 256 := by
    split_ifs with h <;> omega
  rw [hEq, Nat.testBit_two_pow_sub_one]

theorem mkStrictLower256_entry {i j : ℕ} (hi : i < 256) (hj : j < i) :
    mkStrictLower256.testBit (256 * i + j) = true := by
  unfold mkStrictLower256
  have hf : ∀ u p, 256 ≤ p → (strictLowerRow u).testBit p = false := by
    intro u p hp
    rw [strictLowerRow_testBit]
    simp; omega
  rw [packRows256_testBit hf 0 (256 * i + j)]
  have hj256 : j < 256 := by omega
  have hpLt : 256 * i + j < 65536 := by omega
  have hDiv : (256 * i + j) / 256 = i := by
    rw [Nat.mul_comm 256 i, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 256),
        Nat.div_eq_of_lt hj256, Nat.zero_add]
  have hMod : (256 * i + j) % 256 = j := by
    rw [Nat.mul_comm 256 i, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj256]
  rw [Nat.zero_add, hDiv, hMod, strictLowerRow_testBit]
  simp [hpLt, show j < min i 256 by omega]

private theorem mkDeltaMaskAux_testBit (k col p : ℕ)
    (hCol : ∀ j, col.testBit j = (decide (j < 256) && j.testBit k)) :
    (packRows256 (fun i => bcond (i.testBit k) 0 col) 0).testBit p =
      (decide (p < 65536) && (!(p / 256).testBit k && (p % 256).testBit k)) := by
  have hColHigh : ∀ q, 256 ≤ q → col.testBit q = false := by
    intro q hq
    rw [hCol]
    have : ¬(q < 256) := by omega
    simp [this]
  have hf : ∀ (i q : ℕ), 256 ≤ q → (bcond (i.testBit k) 0 col).testBit q = false := by
    intro i q hq
    rw [bcond_eq_ite]
    split_ifs
    · exact Nat.zero_testBit q
    · exact hColHigh q hq
  rw [packRows256_testBit hf 0 p, Nat.zero_add]
  by_cases hp : p < 65536
  · have hModLt : p % 256 < 256 := Nat.mod_lt p (by decide)
    rw [bcond_eq_ite]
    cases hik : (p / 256).testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, hp, decide_true]
      rw [hCol]
      simp [hModLt]
    · simp [hp]
  · simp [hp]

theorem mkDeltaMask256_testBit (k p : ℕ) :
    (mkDeltaMask256 k).testBit p =
      (decide (p < 65536) && (!(p / 256).testBit k && (p % 256).testBit k)) := by
  unfold mkDeltaMask256
  rw [forceNat_eq]
  apply mkDeltaMaskAux_testBit
  intro j
  simpa only [Nat.zero_add] using packBits256_testBit (fun x => x.testBit k) 0 j

/-! ## 3. `8`-Stage Delta-Swap Butterfly Transpose Specification -/

def checkAddSubPowBits : Bool :=
  (List.range 8).all fun k =>
    (List.range 256).all fun n =>
      if n.testBit k then
        decide (2 ^ k ≤ n) && decide (n - 2 ^ k < 256) &&
          (List.range 8).all fun r =>
            ((n - 2 ^ k).testBit r == (if r == k then false else n.testBit r))
      else
        decide (n + 2 ^ k < 256) &&
          (List.range 8).all fun r =>
            ((n + 2 ^ k).testBit r == (if r == k then true else n.testBit r))

private theorem checkAddSubPowBits_ok : checkAddSubPowBits = true := by
  decide +kernel

private theorem add_pow_two_bits {k n : ℕ} (hk : k < 8) (hn : n < 256)
    (hBit : n.testBit k = false) :
    n + 2 ^ k < 256 ∧
      ∀ r < 8, (n + 2 ^ k).testBit r = (if r = k then true else n.testBit r) := by
  have h1 := List.all_eq_true.mp checkAddSubPowBits_ok k (List.mem_range.mpr hk)
  have h2 := List.all_eq_true.mp h1 n (List.mem_range.mpr hn)
  simp only [hBit, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq] at h2
  refine ⟨h2.1, fun r hr => ?_⟩
  simpa using h2.2 r hr

private theorem sub_pow_two_bits {k n : ℕ} (hk : k < 8) (hn : n < 256)
    (hBit : n.testBit k = true) :
    2 ^ k ≤ n ∧ n - 2 ^ k < 256 ∧
      ∀ r < 8, (n - 2 ^ k).testBit r = (if r = k then false else n.testBit r) := by
  have h1 := List.all_eq_true.mp checkAddSubPowBits_ok k (List.mem_range.mpr hk)
  have h2 := List.all_eq_true.mp h1 n (List.mem_range.mpr hn)
  simp only [hBit, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq] at h2
  refine ⟨h2.1.1, h2.1.2, fun r hr => ?_⟩
  simpa using h2.2 r hr

def swapIJBit (k i j : ℕ) : ℕ × ℕ :=
  match i.testBit k, j.testBit k with
  | false, true => (i + 2 ^ k, j - 2 ^ k)
  | true, false => (i - 2 ^ k, j + 2 ^ k)
  | _, _ => (i, j)

private theorem swapIJBit_props {k i j : ℕ} (hk : k < 8) (hi : i < 256) (hj : j < 256) :
    (swapIJBit k i j).1 < 256 ∧
    (swapIJBit k i j).2 < 256 ∧
    (∀ r < 8, (swapIJBit k i j).1.testBit r = (if r = k then j.testBit k else i.testBit r)) ∧
    (∀ r < 8, (swapIJBit k i j).2.testBit r = (if r = k then i.testBit k else j.testBit r)) := by
  unfold swapIJBit
  cases hik : i.testBit k <;> cases hjk : j.testBit k
  · dsimp only
    refine ⟨hi, hj, fun r _ => ?_, fun r _ => ?_⟩
    · split_ifs with h
      · subst h; exact hik
      · rfl
    · split_ifs with h
      · subst h; exact hjk
      · rfl
  · dsimp only
    rcases add_pow_two_bits hk hi hik with ⟨hi', hBitsI⟩
    rcases sub_pow_two_bits hk hj hjk with ⟨_, hj', hBitsJ⟩
    exact ⟨hi', hj', hBitsI, hBitsJ⟩
  · dsimp only
    rcases sub_pow_two_bits hk hi hik with ⟨_, hi', hBitsI⟩
    rcases add_pow_two_bits hk hj hjk with ⟨hj', hBitsJ⟩
    exact ⟨hi', hj', hBitsI, hBitsJ⟩
  · dsimp only
    refine ⟨hi, hj, fun r _ => ?_, fun r _ => ?_⟩
    · split_ifs with h
      · subst h; exact hik
      · rfl
    · split_ifs with h
      · subst h; exact hjk
      · rfl

private theorem addr256_div_mod (i : ℕ) {j : ℕ} (hj : j < 256) :
    (256 * i + j) / 256 = i ∧ (256 * i + j) % 256 = j := by
  constructor
  · rw [Nat.mul_comm 256 i, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 256),
        Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.mul_comm 256 i, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem bwDeltaSwap_entry {k shift x i j : ℕ}
    (hk : k < 8) (hShift : shift = 255 * 2 ^ k) (hi : i < 256) (hj : j < 256) :
    (bwDeltaSwap (mkDeltaMask256 k) shift x).testBit (256 * i + j) =
      x.testBit (256 * (swapIJBit k i j).1 + (swapIJBit k i j).2) := by
  unfold bwDeltaSwap
  simp only [forceNat_eq]
  set m := mkDeltaMask256 k
  set t := (x ^^^ (x >>> shift)) &&& m
  set p := 256 * i + j
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft]
  have hpDivMod := addr256_div_mod i hj
  have hpLt : p < 65536 := by omega
  have hmP : m.testBit p = (!i.testBit k && j.testBit k) := by
    dsimp only [m]
    rw [mkDeltaMask256_testBit, hpDivMod.1, hpDivMod.2]
    simp [hpLt]
  have htBit : ∀ q, t.testBit q = ((x.testBit q ^^ x.testBit (q + shift)) && m.testBit q) := by
    intro q
    dsimp only [t]
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm shift q]
  have hDisj : ∀ q, q + shift = p → m.testBit q = true →
      i.testBit k = true ∧ j.testBit k = false ∧
      q = 256 * (i - 2 ^ k) + (j + 2 ^ k) := by
    intro q hqp hmq
    dsimp only [m] at hmq
    rw [mkDeltaMask256_testBit] at hmq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmq
    rcases hmq with ⟨hqLt, hqI, hqJ⟩
    set qi := q / 256
    set qj := q % 256
    have hqiLt : qi < 256 := by omega
    have hqjLt : qj < 256 := Nat.mod_lt q (by decide)
    have hqEq : q = 256 * qi + qj := (Nat.div_add_mod q 256).symm
    rcases add_pow_two_bits hk hqiLt hqI with ⟨_, hBitsQI⟩
    rcases sub_pow_two_bits hk hqjLt hqJ with ⟨hqjGe, hqj', hBitsQJ⟩
    have hSum : 256 * (qi + 2 ^ k) + (qj - 2 ^ k) = p := by omega
    have hDM := addr256_div_mod (qi + 2 ^ k) hqj'
    rw [hSum] at hDM
    have hDMp := addr256_div_mod i hj
    have hEqI : qi + 2 ^ k = i := by
      calc qi + 2 ^ k = p / 256 := hDM.1.symm
        _ = i := hDMp.1
    have hEqJ : qj - 2 ^ k = j := by
      calc qj - 2 ^ k = p % 256 := hDM.2.symm
        _ = j := hDMp.2
    have hikTrue : i.testBit k = true := by
      rw [← hEqI, hBitsQI k hk]; simp
    have hjkFalse : j.testBit k = false := by
      rw [← hEqJ, hBitsQJ k hk]; simp
    refine ⟨hikTrue, hjkFalse, ?_⟩
    omega
  unfold swapIJBit
  cases hik : i.testBit k <;> cases hjk : j.testBit k
  · have htP : t.testBit p = false := by rw [htBit, hmP, hik, hjk]; simp
    have hLo : (decide (p ≥ shift) && t.testBit (p - shift)) = false := by
      by_cases hge : p ≥ shift
      · rw [decide_eq_true hge, Bool.true_and, htBit]
        cases hmq : m.testBit (p - shift)
        · simp
        · rcases hDisj (p - shift) (by omega) hmq with ⟨h1, _, _⟩
          rw [hik] at h1; cases h1
      · simp [hge]
    rw [htP, hLo]; cases x.testBit p <;> rfl
  · rcases sub_pow_two_bits hk hj hjk with ⟨hjGe, _, _⟩
    have htP : t.testBit p = (x.testBit p ^^ x.testBit (p + shift)) := by
      rw [htBit, hmP, hik, hjk]; simp
    have hLo : (decide (p ≥ shift) && t.testBit (p - shift)) = false := by
      by_cases hge : p ≥ shift
      · rw [decide_eq_true hge, Bool.true_and, htBit]
        cases hmq : m.testBit (p - shift)
        · simp
        · rcases hDisj (p - shift) (by omega) hmq with ⟨h1, _, _⟩
          rw [hik] at h1; cases h1
      · simp [hge]
    have hAddr : p + shift = 256 * (i + 2 ^ k) + (j - 2 ^ k) := by dsimp only [p]; omega
    rw [htP, hLo, hAddr]
    cases x.testBit p <;> cases x.testBit (256 * (i + 2 ^ k) + (j - 2 ^ k)) <;> rfl
  · rcases sub_pow_two_bits hk hi hik with ⟨hiGe, _, hBI⟩
    rcases add_pow_two_bits hk hj hjk with ⟨hjAddLt, hBJ⟩
    have htP : t.testBit p = false := by rw [htBit, hmP, hik, hjk]; simp
    have hge : p ≥ shift := by dsimp only [p]; omega
    set q := 256 * (i - 2 ^ k) + (j + 2 ^ k)
    have hqp : p - shift = q := by dsimp only [p, q]; omega
    have hqAdd : q + shift = p := by dsimp only [p, q]; omega
    have hmq : m.testBit q = true := by
      dsimp only [m]
      rw [mkDeltaMask256_testBit]
      have hDM := addr256_div_mod (i - 2 ^ k) hjAddLt
      dsimp only [q]
      rw [hDM.1, hDM.2]
      have hqLt : 256 * (i - 2 ^ k) + (j + 2 ^ k) < 65536 := by omega
      have h1 : (i - 2 ^ k).testBit k = false := by rw [hBI k hk]; simp
      have h2 : (j + 2 ^ k).testBit k = true := by rw [hBJ k hk]; simp
      simp [hqLt, h1, h2]
    rw [htP, decide_eq_true hge, Bool.true_and, hqp, htBit, hmq, hqAdd, Bool.and_true]
    cases x.testBit q <;> cases x.testBit p <;> rfl
  · have htP : t.testBit p = false := by rw [htBit, hmP, hik, hjk]; simp
    have hLo : (decide (p ≥ shift) && t.testBit (p - shift)) = false := by
      by_cases hge : p ≥ shift
      · rw [decide_eq_true hge, Bool.true_and, htBit]
        cases hmq : m.testBit (p - shift)
        · simp
        · rcases hDisj (p - shift) (by omega) hmq with ⟨_, h2, _⟩
          rw [hjk] at h2; cases h2
      · simp [hge]
    rw [htP, hLo]; cases x.testBit p <;> rfl

private theorem lt_256_high_bit_false {n r : ℕ} (hn : n < 256) (hr : 8 ≤ r) :
    n.testBit r = false := by
  apply Nat.testBit_lt_two_pow
  calc n < 256 := hn
    _ = 2 ^ 8 := rfl
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr

private theorem transpose8_entry (matV : ℕ) {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    let x1 := bwDeltaSwap (mkDeltaMask256 0) 255 matV
    let x2 := bwDeltaSwap (mkDeltaMask256 1) 510 x1
    let x3 := bwDeltaSwap (mkDeltaMask256 2) 1020 x2
    let x4 := bwDeltaSwap (mkDeltaMask256 3) 2040 x3
    let x5 := bwDeltaSwap (mkDeltaMask256 4) 4080 x4
    let x6 := bwDeltaSwap (mkDeltaMask256 5) 8160 x5
    let x7 := bwDeltaSwap (mkDeltaMask256 6) 16320 x6
    let matVT := bwDeltaSwap (mkDeltaMask256 7) 32640 x7
    matVT.testBit (256 * i + j) = matV.testBit (256 * j + i) := by
  dsimp only
  let p7 := swapIJBit 7 i j
  have hp7 : p7.1 < 256 ∧ p7.2 < 256 ∧
      (∀ r < 8, p7.1.testBit r = (if r = 7 then j.testBit 7 else i.testBit r)) ∧
      (∀ r < 8, p7.2.testBit r = (if r = 7 then i.testBit 7 else j.testBit r)) :=
    swapIJBit_props (by decide) hi hj
  let p6 := swapIJBit 6 p7.1 p7.2
  have hp6 : p6.1 < 256 ∧ p6.2 < 256 ∧
      (∀ r < 8, p6.1.testBit r = (if r = 6 then p7.2.testBit 6 else p7.1.testBit r)) ∧
      (∀ r < 8, p6.2.testBit r = (if r = 6 then p7.1.testBit 6 else p7.2.testBit r)) :=
    swapIJBit_props (by decide) hp7.1 hp7.2.1
  let p5 := swapIJBit 5 p6.1 p6.2
  have hp5 : p5.1 < 256 ∧ p5.2 < 256 ∧
      (∀ r < 8, p5.1.testBit r = (if r = 5 then p6.2.testBit 5 else p6.1.testBit r)) ∧
      (∀ r < 8, p5.2.testBit r = (if r = 5 then p6.1.testBit 5 else p6.2.testBit r)) :=
    swapIJBit_props (by decide) hp6.1 hp6.2.1
  let p4 := swapIJBit 4 p5.1 p5.2
  have hp4 : p4.1 < 256 ∧ p4.2 < 256 ∧
      (∀ r < 8, p4.1.testBit r = (if r = 4 then p5.2.testBit 4 else p5.1.testBit r)) ∧
      (∀ r < 8, p4.2.testBit r = (if r = 4 then p5.1.testBit 4 else p5.2.testBit r)) :=
    swapIJBit_props (by decide) hp5.1 hp5.2.1
  let p3 := swapIJBit 3 p4.1 p4.2
  have hp3 : p3.1 < 256 ∧ p3.2 < 256 ∧
      (∀ r < 8, p3.1.testBit r = (if r = 3 then p4.2.testBit 3 else p4.1.testBit r)) ∧
      (∀ r < 8, p3.2.testBit r = (if r = 3 then p4.1.testBit 3 else p4.2.testBit r)) :=
    swapIJBit_props (by decide) hp4.1 hp4.2.1
  let p2 := swapIJBit 2 p3.1 p3.2
  have hp2 : p2.1 < 256 ∧ p2.2 < 256 ∧
      (∀ r < 8, p2.1.testBit r = (if r = 2 then p3.2.testBit 2 else p3.1.testBit r)) ∧
      (∀ r < 8, p2.2.testBit r = (if r = 2 then p3.1.testBit 2 else p3.2.testBit r)) :=
    swapIJBit_props (by decide) hp3.1 hp3.2.1
  let p1 := swapIJBit 1 p2.1 p2.2
  have hp1 : p1.1 < 256 ∧ p1.2 < 256 ∧
      (∀ r < 8, p1.1.testBit r = (if r = 1 then p2.2.testBit 1 else p2.1.testBit r)) ∧
      (∀ r < 8, p1.2.testBit r = (if r = 1 then p2.1.testBit 1 else p2.2.testBit r)) :=
    swapIJBit_props (by decide) hp2.1 hp2.2.1
  let p0 := swapIJBit 0 p1.1 p1.2
  have hp0 : p0.1 < 256 ∧ p0.2 < 256 ∧
      (∀ r < 8, p0.1.testBit r = (if r = 0 then p1.2.testBit 0 else p1.1.testBit r)) ∧
      (∀ r < 8, p0.2.testBit r = (if r = 0 then p1.1.testBit 0 else p1.2.testBit r)) :=
    swapIJBit_props (by decide) hp1.1 hp1.2.1
  rw [bwDeltaSwap_entry (k := 7) (by decide) (by decide) hi hj]
  change _ = _
  rw [bwDeltaSwap_entry (k := 6) (by decide) (by decide) hp7.1 hp7.2.1,
      bwDeltaSwap_entry (k := 5) (by decide) (by decide) hp6.1 hp6.2.1,
      bwDeltaSwap_entry (k := 4) (by decide) (by decide) hp5.1 hp5.2.1,
      bwDeltaSwap_entry (k := 3) (by decide) (by decide) hp4.1 hp4.2.1,
      bwDeltaSwap_entry (k := 2) (by decide) (by decide) hp3.1 hp3.2.1,
      bwDeltaSwap_entry (k := 1) (by decide) (by decide) hp2.1 hp2.2.1,
      bwDeltaSwap_entry (k := 0) (by decide) (by decide) hp1.1 hp1.2.1]
  have hEq1 : p0.1 = j := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 8
    · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp0.2.2.1, hp1.2.2.2, hp2.2.2.2, hp3.2.2.2, hp4.2.2.2, hp5.2.2.2, hp6.2.2.2, hp7.2.2.2]
      · simp [hp0.2.2.1, hp1.2.2.1, hp2.2.2.2, hp3.2.2.2, hp4.2.2.2, hp5.2.2.2, hp6.2.2.2, hp7.2.2.2]
      · simp [hp0.2.2.1, hp1.2.2.1, hp2.2.2.1, hp3.2.2.2, hp4.2.2.2, hp5.2.2.2, hp6.2.2.2, hp7.2.2.2]
      · simp [hp0.2.2.1, hp1.2.2.1, hp2.2.2.1, hp3.2.2.1, hp4.2.2.2, hp5.2.2.2, hp6.2.2.2, hp7.2.2.2]
      · simp [hp0.2.2.1, hp1.2.2.1, hp2.2.2.1, hp3.2.2.1, hp4.2.2.1, hp5.2.2.2, hp6.2.2.2, hp7.2.2.2]
      · simp [hp0.2.2.1, hp1.2.2.1, hp2.2.2.1, hp3.2.2.1, hp4.2.2.1, hp5.2.2.1, hp6.2.2.2, hp7.2.2.2]
      · simp [hp0.2.2.1, hp1.2.2.1, hp2.2.2.1, hp3.2.2.1, hp4.2.2.1, hp5.2.2.1, hp6.2.2.1, hp7.2.2.2]
      · simp [hp0.2.2.1, hp1.2.2.1, hp2.2.2.1, hp3.2.2.1, hp4.2.2.1, hp5.2.2.1, hp6.2.2.1, hp7.2.2.1]
    · rw [lt_256_high_bit_false hp0.1 (by omega), lt_256_high_bit_false hj (by omega)]
  have hEq2 : p0.2 = i := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 8
    · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp0.2.2.2, hp1.2.2.1, hp2.2.2.1, hp3.2.2.1, hp4.2.2.1, hp5.2.2.1, hp6.2.2.1, hp7.2.2.1]
      · simp [hp0.2.2.2, hp1.2.2.2, hp2.2.2.1, hp3.2.2.1, hp4.2.2.1, hp5.2.2.1, hp6.2.2.1, hp7.2.2.1]
      · simp [hp0.2.2.2, hp1.2.2.2, hp2.2.2.2, hp3.2.2.1, hp4.2.2.1, hp5.2.2.1, hp6.2.2.1, hp7.2.2.1]
      · simp [hp0.2.2.2, hp1.2.2.2, hp2.2.2.2, hp3.2.2.2, hp4.2.2.1, hp5.2.2.1, hp6.2.2.1, hp7.2.2.1]
      · simp [hp0.2.2.2, hp1.2.2.2, hp2.2.2.2, hp3.2.2.2, hp4.2.2.2, hp5.2.2.1, hp6.2.2.1, hp7.2.2.1]
      · simp [hp0.2.2.2, hp1.2.2.2, hp2.2.2.2, hp3.2.2.2, hp4.2.2.2, hp5.2.2.2, hp6.2.2.1, hp7.2.2.1]
      · simp [hp0.2.2.2, hp1.2.2.2, hp2.2.2.2, hp3.2.2.2, hp4.2.2.2, hp5.2.2.2, hp6.2.2.2, hp7.2.2.1]
      · simp [hp0.2.2.2, hp1.2.2.2, hp2.2.2.2, hp3.2.2.2, hp4.2.2.2, hp5.2.2.2, hp6.2.2.2, hp7.2.2.2]
    · rw [lt_256_high_bit_false hp0.2.1 (by omega), lt_256_high_bit_false hi (by omega)]
  change matV.testBit (256 * p0.1 + p0.2) = matV.testBit (256 * j + i)
  rw [hEq1, hEq2]

/-! ## 4. Block and Batch Soundness (`checkBwSymmBlockBatch_sound`) -/

private theorem packSepRow_testBit (nG band : ℕ) (sepByA : BST (BST ℕ)) (u p : ℕ) :
    (packSepRow (((1 : ℕ) <<< 256) - 1) nG band sepByA u).testBit p =
      (decide (u < nG) && (decide (p < 256) &&
        ((sepByA.getD .empty u).getD 0 band).testBit p)) := by
  unfold packSepRow
  simp only [bcond_eq_ite, nat_ble_eq_true, Nat.shiftLeft_eq, one_mul]
  by_cases hge : nG ≤ u
  · have hnlt : ¬(u < nG) := by omega
    simp [hge, hnlt]
  · have hlt : u < nG := by omega
    simp only [hge, ↓reduceIte, hlt, decide_true, Bool.true_and,
      Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem sepBit_iff_testBit (sepByA : BST (BST ℕ)) (u v : ℕ) :
    sepBit sepByA u v = true ↔
      u ≠ v ∧ ((sepByA.getD .empty u).getD 0 (v / 256)).testBit (v % 256) = true := by
  unfold sepBit
  simp [nat_div_eq, nat_mod_eq]

private theorem checkBwSymmBlockAux_sound {nG bU bV : ℕ} {sepByA : BST (BST ℕ)}
    (hOk : checkBwSymmBlockAux (((1 : ℕ) <<< 256) - 1) mkStrictLower256
      (mkDeltaMask256 0) (mkDeltaMask256 1) (mkDeltaMask256 2) (mkDeltaMask256 3)
      (mkDeltaMask256 4) (mkDeltaMask256 5) (mkDeltaMask256 6) (mkDeltaMask256 7)
      nG bU bV sepByA = true) :
    FastSymmBlockOK nG sepByA (bU, bV) := by
  intro hbLe u huNG huBand v hvLt hvBand hSepUV
  dsimp only at hbLe huBand hvBand
  unfold checkBwSymmBlockAux at hOk
  have hBleTrue : Nat.ble bV bU = true := (nat_ble_eq_true bV bU).mpr hbLe
  rw [hBleTrue] at hOk
  simp only [Bool.not_true, bcond_eq_ite, Bool.false_eq_true, ↓reduceIte,
    forceNat_eq, nat_mul_eq, nat_beq_eq_true] at hOk
  set m256 := ((1 : ℕ) <<< 256) - 1
  set i := u % 256
  set j := v % 256
  have hiLt : i < 256 := Nat.mod_lt u (by decide)
  have hjLt : j < 256 := Nat.mod_lt v (by decide)
  have huEq : bU * 256 + i = u := by
    dsimp only [i]; rw [← huBand, Nat.mul_comm]; exact Nat.div_add_mod u 256
  have hvEq : bV * 256 + j = v := by
    dsimp only [j]; rw [← hvBand, Nat.mul_comm]; exact Nat.div_add_mod v 256
  have hfHigh : ∀ band row q, 256 ≤ q → (packSepRow m256 nG band sepByA row).testBit q = false := by
    intro band row q hq
    dsimp only [m256]
    rw [packSepRow_testBit]
    have : ¬(q < 256) := by omega
    simp [this]
  set rawU := packRows256 (packSepRow m256 nG bV sepByA) (bU * 256)
  have hRawUBit : rawU.testBit (256 * i + j) = true := by
    dsimp only [rawU]
    rw [packRows256_testBit (hfHigh bV)]
    have hDM := addr256_div_mod i hjLt
    rw [hDM.1, hDM.2, huEq]
    dsimp only [m256]
    rw [packSepRow_testBit]
    have hSep := (sepBit_iff_testBit sepByA u v).mp hSepUV
    rw [hvBand] at hSep
    have hpLt : 256 * i + j < 65536 := by omega
    simp [hpLt, huNG, hjLt]; exact hSep.2
  set matU := if bU = bV then rawU &&& mkStrictLower256 else rawU
  have hMatUBit : matU.testBit (256 * i + j) = true := by
    dsimp only [matU]
    split_ifs with hEqB
    · subst hEqB
      have hji : j < i := by omega
      rw [Nat.testBit_and, hRawUBit, mkStrictLower256_entry hiLt hji]; rfl
    · exact hRawUBit
  have hMatUNZ : ¬(matU = 0) := by
    intro hZero
    rw [hZero, Nat.zero_testBit] at hMatUBit
    cases hMatUBit
  simp only [hMatUNZ, ↓reduceIte] at hOk
  set matV := packRows256 (packSepRow m256 nG bU sepByA) (bV * 256)
  set matVT :=
    bwDeltaSwap (mkDeltaMask256 7) 32640
      (bwDeltaSwap (mkDeltaMask256 6) 16320
        (bwDeltaSwap (mkDeltaMask256 5) 8160
          (bwDeltaSwap (mkDeltaMask256 4) 4080
            (bwDeltaSwap (mkDeltaMask256 3) 2040
              (bwDeltaSwap (mkDeltaMask256 2) 1020
                (bwDeltaSwap (mkDeltaMask256 1) 510
                  (bwDeltaSwap (mkDeltaMask256 0) 255 matV)))))))
  have hEqMat : (matU &&& matVT) = matU := (nat_beq_eq_true _ _).mp hOk
  have hAndBit : (matU &&& matVT).testBit (256 * i + j) = true := by
    rw [hEqMat]; exact hMatUBit
  rw [Nat.testBit_and, hMatUBit, Bool.true_and] at hAndBit
  rw [transpose8_entry matV hiLt hjLt] at hAndBit
  dsimp only [matV] at hAndBit
  rw [packRows256_testBit (hfHigh bU)] at hAndBit
  have hDM2 := addr256_div_mod j hiLt
  rw [hDM2.1, hDM2.2, hvEq] at hAndBit
  dsimp only [m256] at hAndBit
  rw [packSepRow_testBit] at hAndBit
  simp only [Bool.and_eq_true] at hAndBit
  rw [sepBit_iff_testBit]
  refine ⟨Nat.ne_of_lt hvLt, ?_⟩
  rw [huBand]
  exact hAndBit.2.2.2

private theorem checkBwSymmBlockBatchLoop_cons
    (m256 sl d0 d1 d2 d3 d4 d5 d6 d7 nG : ℕ) (sepByA : BST (BST ℕ))
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    checkBwSymmBlockBatchLoop m256 sl d0 d1 d2 d3 d4 d5 d6 d7 nG sepByA (p :: rest) =
      bcond (checkBwSymmBlockAux m256 sl d0 d1 d2 d3 d4 d5 d6 d7 nG p.1 p.2 sepByA)
        (checkBwSymmBlockBatchLoop m256 sl d0 d1 d2 d3 d4 d5 d6 d7 nG sepByA rest)
        false := rfl

private theorem checkBwSymmBlockBatchLoop_sound {nG : ℕ} {sepByA : BST (BST ℕ)} :
    ∀ {blocks : List (ℕ × ℕ)},
      checkBwSymmBlockBatchLoop (((1 : ℕ) <<< 256) - 1) mkStrictLower256
        (mkDeltaMask256 0) (mkDeltaMask256 1) (mkDeltaMask256 2) (mkDeltaMask256 3)
        (mkDeltaMask256 4) (mkDeltaMask256 5) (mkDeltaMask256 6) (mkDeltaMask256 7)
        nG sepByA blocks = true →
      ∀ blk ∈ blocks, FastSymmBlockOK nG sepByA blk
  | [], _, _, hMem => nomatch hMem
  | p :: rest, hOk, blk, hMem => by
      rw [checkBwSymmBlockBatchLoop_cons] at hOk
      cases h1 : checkBwSymmBlockAux (((1 : ℕ) <<< 256) - 1) mkStrictLower256
        (mkDeltaMask256 0) (mkDeltaMask256 1) (mkDeltaMask256 2) (mkDeltaMask256 3)
        (mkDeltaMask256 4) (mkDeltaMask256 5) (mkDeltaMask256 6) (mkDeltaMask256 7)
        nG p.1 p.2 sepByA
      · rw [h1] at hOk; simp [bcond_eq_ite] at hOk
      · rw [h1] at hOk
        simp only [bcond_eq_ite, ↓reduceIte] at hOk
        rcases List.mem_cons.mp hMem with rfl | htl
        · exact checkBwSymmBlockAux_sound h1
        · exact checkBwSymmBlockBatchLoop_sound hOk blk htl

theorem checkBwSymmBlockBatch_sound {nG : ℕ} {sepByA : BST (BST ℕ)}
    {blocks : List (ℕ × ℕ)}
    (hOk : checkBwSymmBlockBatch nG sepByA blocks = true) :
    ∀ blk ∈ blocks, FastSymmBlockOK nG sepByA blk := by
  unfold checkBwSymmBlockBatch at hOk
  simp only [forceNat_eq] at hOk
  exact checkBwSymmBlockBatchLoop_sound hOk

end

end TruthMines.ShannonCapacitySevenCycle
