module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator

/-!
# Soundness of `FastSymmEvaluator` and Zero-Reduction Shard Combinators for `C₇^{\boxtimes d}`

1. Proves soundness of the divide-and-conquer `256 × 256` block-transpose symmetry verifier
   (`checkFastSymmBlockBatch_sound` and `lowerSymm_of_fastBlocks`), yielding `LowerSymmRowOK`
   for all `u < nG`.
2. Provides zero-reduction structural combinators (`ProductTileCtx`, `tileRectOK_of_batch`,
   `fastSymmOK_append`, `validShape_of_fastShardedProduct`) assembling multi-shard
   product certificates into `ValidShape`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

open TruthMines.Core.Combinatorics

noncomputable section

/-! ## 1. Positional `baseEval` Polynomial Representation for `spreadFull` and `transEight` -/

private def baseEval (B : ℕ) (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => F 0 + B * baseEval B (fun i => F (i + 1)) n

private theorem baseEval_congr {B : ℕ} {F G : ℕ → ℕ} :
    ∀ {n : ℕ}, (∀ i < n, F i = G i) → baseEval B F n = baseEval B G n
  | 0, _ => rfl
  | n + 1, h => by
      dsimp only [baseEval]
      rw [h 0 (Nat.zero_lt_succ n),
          baseEval_congr (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

private theorem baseEval_zero (B : ℕ) : ∀ n : ℕ, baseEval B (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp [baseEval, baseEval_zero B n]

private theorem baseEval_lt {B : ℕ} (hB : 0 < B) :
    ∀ {n : ℕ} {F : ℕ → ℕ}, (∀ i < n, F i < B) → baseEval B F n < B ^ n
  | 0, _, _ => by simp [baseEval]
  | n + 1, F, hF => by
      dsimp only [baseEval]
      have h0 : F 0 < B := hF 0 (Nat.zero_lt_succ n)
      have hrec : baseEval B (fun i => F (i + 1)) n < B ^ n :=
        baseEval_lt hB (fun i hi => hF (i + 1) (Nat.succ_lt_succ hi))
      have hle : baseEval B (fun i => F (i + 1)) n + 1 ≤ B ^ n := hrec
      calc
        F 0 + B * baseEval B (fun i => F (i + 1)) n
            < B + B * baseEval B (fun i => F (i + 1)) n := Nat.add_lt_add_right h0 _
        _ = B * (baseEval B (fun i => F (i + 1)) n + 1) := by ring
        _ ≤ B * B ^ n := Nat.mul_le_mul_left B hle
        _ = B ^ (n + 1) := by rw [pow_succ']

private theorem baseEval_div_mod {B : ℕ} (hB : 0 < B) :
    ∀ {n : ℕ} {F : ℕ → ℕ}, (∀ i < n, F i < B) →
      ∀ i < n, (baseEval B F n / B ^ i) % B = F i
  | 0, _, _, _, hi => nomatch hi
  | n + 1, F, hF, 0, _ => by
      dsimp only [baseEval]
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hF 0 (Nat.zero_lt_succ n))]
  | n + 1, F, hF, i + 1, hi => by
      dsimp only [baseEval]
      have h0 : F 0 < B := hF 0 (Nat.zero_lt_succ n)
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, Nat.zero_add]
      exact baseEval_div_mod hB (fun j hj => hF (j + 1) (Nat.succ_lt_succ hj))
        i (Nat.lt_of_succ_lt_succ hi)

private theorem baseEval_linear (B c : ℕ) :
    ∀ (n : ℕ) (f g : ℕ → ℕ),
      baseEval B f n + c * baseEval B g n = baseEval B (fun i => f i + c * g i) n
  | 0, _, _ => by simp [baseEval]
  | n + 1, f, g => by
      dsimp only [baseEval]
      have ih := baseEval_linear B c n (fun i => f (i + 1)) (fun i => g (i + 1))
      calc
        (f 0 + B * baseEval B (fun i => f (i + 1)) n) +
            c * (g 0 + B * baseEval B (fun i => g (i + 1)) n)
            = (f 0 + c * g 0) +
              B * (baseEval B (fun i => f (i + 1)) n +
                   c * baseEval B (fun i => g (i + 1)) n) := by ring
        _ = (f 0 + c * g 0) +
              B * baseEval B (fun i => f (i + 1) + c * g (i + 1)) n := by rw [ih]

private theorem baseEval_append (B : ℕ) :
    ∀ (a b : ℕ) (f g : ℕ → ℕ),
      baseEval B f a + B ^ a * baseEval B g b =
        baseEval B (fun i => if i < a then f i else g (i - a)) (a + b)
  | 0, b, f, g => by
      simp only [baseEval, pow_zero, one_mul, zero_add, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  | a + 1, b, f, g => by
      have hlen : a + 1 + b = (a + b) + 1 := by omega
      rw [hlen]
      dsimp only [baseEval]
      simp only [Nat.zero_lt_succ, ↓reduceIte]
      have ih := baseEval_append B a b (fun i => f (i + 1)) g
      calc
        (f 0 + B * baseEval B (fun i => f (i + 1)) a) + B ^ (a + 1) * baseEval B g b
            = f 0 + B * (baseEval B (fun i => f (i + 1)) a + B ^ a * baseEval B g b) := by
                rw [pow_succ']; ring
        _ = f 0 + B * baseEval B (fun i => if i < a then f (i + 1) else g (i - a)) (a + b) := by
                rw [ih]
        _ = f 0 + B * baseEval B
              (fun i => if i + 1 < a + 1 then f (i + 1) else g (i + 1 - (a + 1))) (a + b) := by
                congr 2
                apply baseEval_congr
                intro i _
                by_cases hlt : i < a
                · have h1 : i + 1 < a + 1 := Nat.succ_lt_succ hlt
                  simp [hlt, h1]
                · have h1 : ¬ (i + 1 < a + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
                  have hsub : i + 1 - (a + 1) = i - a := Nat.succ_sub_succ_eq_sub i a
                  simp [hlt, h1, hsub]

private theorem div_pow_two_mod_eq {m k i : ℕ} (hi : i < k) :
    ((m % 2 ^ k) / 2 ^ i) % 2 = (m / 2 ^ i) % 2 := by
  obtain ⟨d, hd⟩ : ∃ d, k = i + 1 + d := ⟨k - (i + 1), by omega⟩
  rw [hd, pow_add, pow_succ, mul_assoc]
  set A := 2 ^ i
  set C := 2 * 2 ^ d
  have hA : 0 < A := by positivity
  have h1 : m % (A * C) = m % A + A * ((m / A) % C) := by
    have hq := (Nat.div_add_mod (m % (A * C)) A).symm
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, add_comm] at hq
    exact hq
  rw [h1, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt (Nat.mod_lt m hA), Nat.zero_add]
  dsimp only [C]
  exact Nat.mod_mul_right_mod (m / A) 2 (2 ^ d)

private theorem spreadJoin_eq_baseEval (k : ℕ) {twoK twoEightK : ℕ} {sub : ℕ → ℕ}
    (htwoK : twoK = 2 ^ k) (htwoEightK : twoEightK = 256 ^ k)
    (hSub : ∀ m, sub m = baseEval 256 (fun i => (m / 2 ^ i) % 2) k) (m : ℕ) :
    spreadJoin twoK twoEightK sub m = baseEval 256 (fun i => (m / 2 ^ i) % 2) (k + k) := by
  unfold spreadJoin
  simp only [bcond_eq_ite, forceNat_eq, nat_mod_eq, nat_div_eq, nat_add_eq, nat_mul_eq]
  cases h0 : Nat.beq m 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htwoK, htwoEightK, hSub, hSub, baseEval_append]
    apply baseEval_congr
    intro i _
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceIte]
      exact div_pow_two_mod_eq hlt
    · simp only [hlt, ↓reduceIte]
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
  · simp only [↓reduceIte]
    have hm : m = 0 := (nat_beq_eq_true m 0).mp h0
    subst hm
    have hZ : baseEval 256 (fun i => (0 / 2 ^ i) % 2) (k + k) =
        baseEval 256 (fun _ => 0) (k + k) :=
      baseEval_congr (fun _ _ => by simp)
    rw [hZ, baseEval_zero]

private theorem mkSpreadConsts_fields :
    mkSpreadConsts.twoThirtyTwo = 2 ^ 32 ∧
    mkSpreadConsts.twoSixtyFour = 2 ^ 64 ∧
    mkSpreadConsts.twoHundredTwentyEight = 2 ^ 128 ∧
    mkSpreadConsts.pFour = 256 ^ 4 ∧
    mkSpreadConsts.pEight = 256 ^ 8 ∧
    mkSpreadConsts.pSixteen = 256 ^ 16 ∧
    mkSpreadConsts.pThirtyTwo = 256 ^ 32 ∧
    mkSpreadConsts.pSixtyFour = 256 ^ 64 ∧
    mkSpreadConsts.pHundredTwentyEight = 256 ^ 128 := by
  unfold mkSpreadConsts
  simp only [forceNat_eq, nat_mul_eq, Nat.pow_eq]
  norm_num

private theorem spreadFull_eq_baseEval (m : ℕ) :
    spreadFull mkSpreadConsts m = baseEval 256 (fun i => (m / 2 ^ i) % 2) 256 := by
  have h1 : ∀ x, spreadOne x = baseEval 256 (fun i => (x / 2 ^ i) % 2) 1 := by
    intro x; simp [spreadOne, baseEval]
  have h2 : ∀ x, spreadTwo x = baseEval 256 (fun i => (x / 2 ^ i) % 2) 2 :=
    spreadJoin_eq_baseEval 1 rfl rfl h1
  have h4 : ∀ x, spreadFour x = baseEval 256 (fun i => (x / 2 ^ i) % 2) 4 :=
    spreadJoin_eq_baseEval 2 (by decide) (by decide) h2
  rcases mkSpreadConsts_fields with ⟨ht32, ht64, ht128, hp4, hp8, hp16, hp32, hp64, hp128⟩
  unfold spreadFull spreadTwoFiftySix spreadHundredTwentyEight spreadSixtyFour
    spreadThirtyTwo spreadSixteen spreadEight
  have h8 := spreadJoin_eq_baseEval 4 (twoK := 16) (by decide) hp4 h4
  have h16 := spreadJoin_eq_baseEval 8 (twoK := 256) (by decide) hp8 h8
  have h32 := spreadJoin_eq_baseEval 16 (twoK := 65536) (by decide) hp16 h16
  have h64 := spreadJoin_eq_baseEval 32 ht32 hp32 h32
  have h128 := spreadJoin_eq_baseEval 64 ht64 hp64 h64
  exact spreadJoin_eq_baseEval 128 ht128 hp128 h128 m

private theorem transJoin_eq_baseEval (len : ℕ) {twoHalf bU : ℕ} {sepByA : BST (BST ℕ)}
    {sub : ℕ → ℕ} (htwo : twoHalf = 2 ^ len)
    (hSub : ∀ v, sub v = baseEval 256
      (fun i => baseEval 2 (fun t => (((sepByA.getD .empty (v + t)).getD 0 bU) / 2 ^ i) % 2) len)
      256)
    (v : ℕ) :
    transJoin len twoHalf sub v = baseEval 256
      (fun i => baseEval 2
        (fun t => (((sepByA.getD .empty (v + t)).getD 0 bU) / 2 ^ i) % 2) (len + len))
      256 := by
  unfold transJoin
  simp only [forceNat_eq, nat_add_eq, nat_mul_eq]
  rw [hSub v, hSub (v + len), htwo, baseEval_linear]
  apply baseEval_congr
  intro i _
  rw [baseEval_append]
  apply baseEval_congr
  intro t _
  by_cases hlt : t < len
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hadd : v + len + (t - len) = v + t := by omega
    rw [hadd]

private theorem transEight_lane_bit (bU v : ℕ) (sepByA : BST (BST ℕ))
    {i t : ℕ} (hi : i < 256) (ht : t < 8) :
    (((transEight mkSpreadConsts bU sepByA v / 256 ^ i) % 256) / 2 ^ t) % 2 =
      (((sepByA.getD .empty (v + t)).getD 0 bU) / 2 ^ i) % 2 := by
  have h1 : ∀ w, transOne mkSpreadConsts bU sepByA w = baseEval 256
      (fun k => baseEval 2
        (fun r => (((sepByA.getD .empty (w + r)).getD 0 bU) / 2 ^ k) % 2) 1) 256 := by
    intro w
    unfold transOne
    rw [spreadFull_eq_baseEval]
    apply baseEval_congr
    intro k _; simp [baseEval]
  have h2 := transJoin_eq_baseEval 1 (twoHalf := 2) rfl h1
  have h4 := transJoin_eq_baseEval 2 (twoHalf := 4) (by decide) h2
  have h8 := transJoin_eq_baseEval 4 (twoHalf := 16) (by decide) h4 v
  unfold transEight transFour transTwo
  rw [h8]
  have hLaneLt : ∀ k < 256,
      baseEval 2 (fun r => (((sepByA.getD .empty (v + r)).getD 0 bU) / 2 ^ k) % 2) 8 < 256 := by
    intro k _
    have hlt := baseEval_lt (B := 2) (n := 8) (by decide)
      (F := fun r => (((sepByA.getD .empty (v + r)).getD 0 bU) / 2 ^ k) % 2)
      (fun _ _ => Nat.mod_lt _ (by decide))
    simpa using hlt
  rw [baseEval_div_mod (by decide) hLaneLt i hi]
  exact baseEval_div_mod (by decide)
    (fun _ _ => Nat.mod_lt _ (by decide)) t ht

/-! ## 2. Soundness of `bitsLeEight`, `runInitSymmRows`, `stepSymmStripRows`, and `runSymmStrips` -/

private def BitsLeSpec (k : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ lim mU mV, f lim mU mV = true →
    ∀ t < k, t < lim → (mU / 2 ^ t) % 2 = 1 → (mV / 2 ^ t) % 2 = 1

private theorem bitsLeOne_spec : BitsLeSpec 1 bitsLeOne := by
  intro lim mU mV hOk t ht1 htLim hBitU
  have ht0 : t = 0 := by omega
  subst ht0
  have hLimF : Nat.beq lim 0 = false := (nat_beq_eq_false lim 0).mpr (by omega)
  unfold bitsLeOne at hOk
  rw [hLimF] at hOk
  simp only [bcond_eq_ite, nat_mod_eq, Bool.false_eq_true, ↓reduceIte] at hOk
  simp only [pow_zero, Nat.div_one] at hBitU ⊢
  rw [hBitU] at hOk
  have hModV : mV % 2 < 2 := Nat.mod_lt mV (by decide)
  cases hV0 : mV % 2 with
  | zero => rw [hV0] at hOk; simp at hOk
  | succ r => omega

private theorem bitsLeJoin_spec (k : ℕ) {twoHalf : ℕ} {sub : ℕ → ℕ → ℕ → Bool}
    (htwo : twoHalf = 2 ^ k) (hSub : BitsLeSpec k sub) :
    BitsLeSpec (k + k) (bitsLeJoin k twoHalf sub) := by
  intro lim mU mV hOk t ht2k htLim hBitU
  unfold bitsLeJoin at hOk
  simp only [bcond_eq_ite, nat_mod_eq, nat_div_eq, nat_sub_eq] at hOk
  have hLim0F : Nat.beq lim 0 = false := (nat_beq_eq_false lim 0).mpr (by omega)
  by_cases hmU0 : mU = 0
  · subst hmU0; simp at hBitU
  · have hmU0F : Nat.beq mU 0 = false := (nat_beq_eq_false mU 0).mpr hmU0
    rw [hLim0F, hmU0F] at hOk
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hLo : sub lim (mU % twoHalf) (mV % twoHalf)
    · rw [hLo] at hOk; simp at hOk
    · rw [hLo] at hOk
      simp only [↓reduceIte] at hOk
      by_cases htk : t < k
      · have hU' : ((mU % twoHalf) / 2 ^ t) % 2 = 1 := by
          rw [htwo, div_pow_two_mod_eq htk]; exact hBitU
        have hV' := hSub lim (mU % twoHalf) (mV % twoHalf) hLo t htk htLim hU'
        rwa [htwo, div_pow_two_mod_eq htk] at hV'
      · have hLimGt : k < lim := by omega
        have hBleF : Nat.ble lim k = false := (nat_ble_eq_false lim k).mpr hLimGt
        rw [hBleF] at hOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        have htr : t - k < k := by omega
        have htrLim : t - k < lim - k := by omega
        have hEqT : k + (t - k) = t := by omega
        have hU' : ((mU / twoHalf) / 2 ^ (t - k)) % 2 = 1 := by
          rw [htwo, Nat.div_div_eq_div_mul, ← pow_add, hEqT]; exact hBitU
        have hV' := hSub (lim - k) (mU / twoHalf) (mV / twoHalf) hOk (t - k) htr htrLim hU'
        rwa [htwo, Nat.div_div_eq_div_mul, ← pow_add, hEqT] at hV'

private theorem bitsLeEight_spec : BitsLeSpec 8 bitsLeEight :=
  bitsLeJoin_spec 4 (by decide)
    (bitsLeJoin_spec 2 (by decide)
      (bitsLeJoin_spec 1 rfl bitsLeOne_spec))

private def rowMaskAtStrip (nG uBase vBandBase bV : ℕ) (sepByA : BST (BST ℕ))
    (s i : ℕ) : ℕ :=
  if nG ≤ uBase + i ∨ uBase + i ≤ vBandBase + s * 8 then 0
  else ((sepByA.getD .empty (uBase + i)).getD 0 bV) / 256 ^ s

private theorem revList_eq_reverse_append {α : Type} :
    ∀ (xs acc : List α), revList xs acc = xs.reverse ++ acc
  | [], acc => by rw [revList_nil]; simp
  | x :: rxs, acc => by
      rw [revList_cons, revList_eq_reverse_append rxs (x :: acc)]
      simp [List.reverse_cons, List.append_assoc]

private def InitRowsInv (nG uBase vBandBase bV : ℕ) (sepByA : BST (BST ℕ)) :
    InitSymmRowsState → Prop
  | .done anyNZ res =>
      res = (List.range 256).map (rowMaskAtStrip nG uBase vBandBase bV sepByA 0) ∧
      (anyNZ = false → ∀ i < 256, rowMaskAtStrip nG uBase vBandBase bV sepByA 0 i = 0)
  | .cont i anyNZ acc =>
      i ≤ 256 ∧
      acc.reverse = (List.range i).map (rowMaskAtStrip nG uBase vBandBase bV sepByA 0) ∧
      (anyNZ = false → ∀ k < i, rowMaskAtStrip nG uBase vBandBase bV sepByA 0 k = 0)

private theorem initSymmRowsStep_inv (nG uBase vBandBase bV : ℕ) (sepByA : BST (BST ℕ))
    (st : InitSymmRowsState) (hst : InitRowsInv nG uBase vBandBase bV sepByA st) :
    InitRowsInv nG uBase vBandBase bV sepByA
      (initSymmRowsStep nG uBase vBandBase bV sepByA st) := by
  cases st with
  | done z r => exact hst
  | cont i anyNZ acc =>
      rcases hst with ⟨_, hAcc, hZero⟩
      dsimp only [initSymmRowsStep]
      simp only [bcond_eq_ite, forceNat_eq, nat_add_eq]
      cases hDone : Nat.ble 256 i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hiLt : i < 256 := (nat_ble_eq_false 256 i).mp hDone
        have hmEq : (if (Nat.ble nG (uBase + i) || Nat.ble (uBase + i) vBandBase) = true
            then 0 else (sepByA.getD .empty (uBase + i)).getD 0 bV) =
            rowMaskAtStrip nG uBase vBandBase bV sepByA 0 i := by
          unfold rowMaskAtStrip
          simp only [Nat.zero_mul, Nat.add_zero, pow_zero, Nat.div_one]
          by_cases hCond : nG ≤ uBase + i ∨ uBase + i ≤ vBandBase
          · have hB : (Nat.ble nG (uBase + i) || Nat.ble (uBase + i) vBandBase) = true := by
              simp only [Bool.or_eq_true, nat_ble_eq_true]; exact hCond
            rw [hB]; simp [hCond]
          · have hB : (Nat.ble nG (uBase + i) || Nat.ble (uBase + i) vBandBase) = false := by
              simp only [Bool.or_eq_false_iff, nat_ble_eq_false]; omega
            rw [hB]; simp [hCond]
        rw [hmEq]
        set m := rowMaskAtStrip nG uBase vBandBase bV sepByA 0 i
        refine ⟨by omega, ?_, ?_⟩
        · rw [List.reverse_cons, hAcc, List.range_succ, List.map_append, List.map_singleton]
        · intro hNZF k hk
          cases hM0 : Nat.beq m 0
          · simp [hM0] at hNZF
          · simp only [hM0, ↓reduceIte] at hNZF
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hkLt
            · exact (nat_beq_eq_true m 0).mp hM0
            · exact hZero hNZF k hkLt
      · simp only [↓reduceIte, InitRowsInv]
        have hiGe : 256 ≤ i := (nat_ble_eq_true 256 i).mp hDone
        have hiEq : i = 256 := by omega
        subst hiEq
        rw [revList_eq_reverse_append, List.append_nil, hAcc]
        exact ⟨rfl, hZero⟩

private theorem runInitSymmRows_leaf (step : InitSymmRowsState → InitSymmRowsState)
    (s : InitSymmRowsState) : runInitSymmRows step .leaf s = step s := rfl

private theorem runInitSymmRows_node (step : InitSymmRowsState → InitSymmRowsState)
    (l r : BLoop) (s : InitSymmRowsState) :
    runInitSymmRows step (.node l r) s =
      match runInitSymmRows step l s with
      | .done z res => .done z res
      | .cont i z acc => runInitSymmRows step r (.cont i z acc) := rfl

private theorem runInitSymmRows_inv (step : InitSymmRowsState → InitSymmRowsState)
    (P : InitSymmRowsState → Prop) (hStep : ∀ s, P s → P (step s)) :
    ∀ (t : BLoop) (s : InitSymmRowsState), P s → P (runInitSymmRows step t s)
  | .leaf, s, hs => by rw [runInitSymmRows_leaf]; exact hStep s hs
  | .node l r, s, hs => by
      rw [runInitSymmRows_node]
      have hL := runInitSymmRows_inv step P hStep l s hs
      cases hOut : runInitSymmRows step l s with
      | done z res => rw [hOut] at hL; exact hL
      | cont i z acc => rw [hOut] at hL; exact runInitSymmRows_inv step P hStep r _ hL

private theorem stepSymmStripRows_nil (uBase stripVBase i curT : ℕ) (anyNZ : Bool)
    (acc : List ℕ) :
    stepSymmStripRows uBase stripVBase [] i curT anyNZ acc = some (anyNZ, revList acc []) := rfl

private theorem stepSymmStripRows_cons (uBase stripVBase mU : ℕ) (rms : List ℕ)
    (i curT : ℕ) (anyNZ : Bool) (acc : List ℕ) :
    stepSymmStripRows uBase stripVBase (mU :: rms) i curT anyNZ acc =
      (forceNat (Nat.mod curT 256) fun byteV =>
       forceNat (Nat.div curT 256) fun nxtT =>
       forceNat (Nat.add i 1) fun i' =>
       bcond (Nat.beq mU 0)
         (stepSymmStripRows uBase stripVBase rms i' nxtT anyNZ (0 :: acc))
         (forceNat (Nat.add uBase i) fun u =>
          bcond (Nat.ble u stripVBase)
            (stepSymmStripRows uBase stripVBase rms i' nxtT anyNZ (0 :: acc))
            (forceNat (Nat.mod mU 256) fun byteU =>
             forceNat (Nat.div mU 256) fun nxtMU =>
             let lim := Nat.sub u stripVBase
             bcond (bitsLeEight lim byteU byteV)
               (let anyNZ' := bcond (Nat.beq nxtMU 0) anyNZ true
                stepSymmStripRows uBase stripVBase rms i' nxtT anyNZ' (nxtMU :: acc))
               none))) := rfl

private theorem stepSymmStripRows_spec (uBase stripVBase : ℕ) :
    ∀ (ms : List ℕ) (i curT : ℕ) (anyNZ : Bool) (acc : List ℕ)
      (outNZ : Bool) (outMs : List ℕ),
      stepSymmStripRows uBase stripVBase ms i curT anyNZ acc = some (outNZ, outMs) →
      outMs = acc.reverse ++
        (List.range ms.length).map
          (fun k => if uBase + (i + k) ≤ stripVBase then 0 else ms.getD k 0 / 256) ∧
      (outNZ = false → anyNZ = false ∧
        ∀ k < ms.length, (if uBase + (i + k) ≤ stripVBase then 0 else ms.getD k 0 / 256) = 0) ∧
      ∀ k < ms.length,
        stripVBase < uBase + (i + k) →
          ∀ t < 8, t < (uBase + (i + k)) - stripVBase →
            ((ms.getD k 0 % 256) / 2 ^ t) % 2 = 1 →
            (((curT / 256 ^ k) % 256) / 2 ^ t) % 2 = 1
  | [], _, _, anyNZ, acc, outNZ, outMs, h => by
      rw [stepSymmStripRows_nil, revList_eq_reverse_append, List.append_nil] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, fun hF => ⟨hF, fun _ hk => nomatch hk⟩, fun _ hk => nomatch hk⟩
  | mU :: rms, i, curT, anyNZ, acc, outNZ, outMs, h => by
      rw [stepSymmStripRows_cons] at h
      simp only [bcond_eq_ite, forceNat_eq, nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at h
      let nextVal : ℕ := if uBase + i ≤ stripVBase then 0 else mU / 256
      have hFinish : ∀ {nextNZ : Bool},
          stepSymmStripRows uBase stripVBase rms (i + 1) (curT / 256) nextNZ (nextVal :: acc) =
            some (outNZ, outMs) →
          (nextNZ = false → anyNZ = false ∧ nextVal = 0) →
          (stripVBase < uBase + i →
            ∀ t < 8, t < (uBase + i) - stripVBase →
              ((mU % 256) / 2 ^ t) % 2 = 1 →
              ((curT % 256) / 2 ^ t) % 2 = 1) →
          outMs = acc.reverse ++
            (List.range (mU :: rms).length).map
              (fun k => if uBase + (i + k) ≤ stripVBase then 0 else (mU :: rms).getD k 0 / 256) ∧
          (outNZ = false → anyNZ = false ∧
            ∀ k < (mU :: rms).length,
              (if uBase + (i + k) ≤ stripVBase then 0 else (mU :: rms).getD k 0 / 256) = 0) ∧
          ∀ k < (mU :: rms).length,
            stripVBase < uBase + (i + k) →
              ∀ t < 8, t < (uBase + (i + k)) - stripVBase →
                (((mU :: rms).getD k 0 % 256) / 2 ^ t) % 2 = 1 →
                (((curT / 256 ^ k) % 256) / 2 ^ t) % 2 = 1 := by
        intro nextNZ hRec hNZImp hHeadOk
        rcases stepSymmStripRows_spec uBase stripVBase rms (i + 1) (curT / 256)
            nextNZ (nextVal :: acc) outNZ outMs hRec with ⟨hEqOut, hZeroTail, hTailOk⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hEqOut, List.reverse_cons, List.append_assoc, List.length_cons,
              List.range_succ_eq_map]
          simp only [List.map_cons, Nat.add_zero, List.getD_cons_zero, List.singleton_append,
            List.map_map]
          congr 2
          apply List.map_congr_left
          intro k' _
          dsimp only [Function.comp]
          have hAdd : i + 1 + k' = i + (k' + 1) := by omega
          rw [hAdd]; rfl
        · intro hOutF
          rcases hZeroTail hOutF with ⟨hNextF, hZTail⟩
          rcases hNZImp hNextF with ⟨hAnyF, hNV0⟩
          refine ⟨hAnyF, fun k hk => ?_⟩
          cases k with
          | zero => simpa [nextVal] using hNV0
          | succ k' =>
              have hk' : k' < rms.length := Nat.lt_of_succ_lt_succ hk
              have hAdd : i + 1 + k' = i + (k' + 1) := by omega
              simpa [hAdd] using hZTail k' hk'
        · intro k hk
          cases k with
          | zero =>
              simp only [Nat.add_zero, List.getD_cons_zero, pow_zero, Nat.div_one]
              exact hHeadOk
          | succ k' =>
              have hk' : k' < rms.length := Nat.lt_of_succ_lt_succ hk
              have hSp := hTailOk k' hk'
              have hAdd : i + 1 + k' = i + (k' + 1) := by omega
              have hPow : (curT / 256) / 256 ^ k' = curT / 256 ^ (k' + 1) := by
                rw [Nat.div_div_eq_div_mul, ← pow_succ']
              rw [hAdd, hPow] at hSp
              simpa using hSp
      cases hmU0 : Nat.beq mU 0
      · rw [hmU0] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hLe : Nat.ble (uBase + i) stripVBase
        · rw [hLe] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hBits : bitsLeEight (uBase + i - stripVBase) (mU % 256) (curT % 256)
          · rw [hBits] at h; simp at h
          · rw [hBits] at h
            simp only [↓reduceIte] at h
            have hLt : stripVBase < uBase + i := (nat_ble_eq_false _ _).mp hLe
            have hNV : mU / 256 = nextVal := by
              dsimp only [nextVal]; have hNot : ¬ (uBase + i ≤ stripVBase) := by omega
              simp [hNot]
            have hRec : stepSymmStripRows uBase stripVBase rms (i + 1) (curT / 256)
                (if Nat.beq nextVal 0 = true then anyNZ else true) (nextVal :: acc) =
                some (outNZ, outMs) := by
              simpa only [hNV] using h
            exact hFinish hRec
              (fun hNZF => by
                cases hQ0 : Nat.beq nextVal 0
                · simp [hQ0] at hNZF
                · simp only [hQ0, ↓reduceIte] at hNZF
                  exact ⟨hNZF, (nat_beq_eq_true nextVal 0).mp hQ0⟩)
              (fun _ t ht8 htLim hBitU =>
                bitsLeEight_spec (uBase + i - stripVBase) (mU % 256) (curT % 256)
                  hBits t ht8 htLim hBitU)
        · rw [hLe] at h
          simp only [↓reduceIte] at h
          have hLeP : uBase + i ≤ stripVBase := (nat_ble_eq_true _ _).mp hLe
          have hNV : nextVal = 0 := by simp [nextVal, hLeP]
          have hRec : stepSymmStripRows uBase stripVBase rms (i + 1) (curT / 256)
              anyNZ (nextVal :: acc) = some (outNZ, outMs) := by
            simpa only [hNV] using h
          exact hFinish hRec
            (fun hNZF => ⟨hNZF, hNV⟩)
            (fun hLt => by omega)
      · rw [hmU0] at h
        simp only [↓reduceIte] at h
        have hmEq0 : mU = 0 := (nat_beq_eq_true mU 0).mp hmU0
        have hNV : nextVal = 0 := by simp [nextVal, hmEq0]
        have hRec : stepSymmStripRows uBase stripVBase rms (i + 1) (curT / 256)
            anyNZ (nextVal :: acc) = some (outNZ, outMs) := by
          simpa only [hNV] using h
        exact hFinish hRec
          (fun hNZF => ⟨hNZF, hNV⟩)
          (fun _ _ _ _ hBitU => by simp [hmEq0] at hBitU)

private def BlockPrefixOK (nG uBase vBandBase bU bV : ℕ) (sepByA : BST (BST ℕ)) (numBits : ℕ) :
    Prop :=
  ∀ i < 256, uBase + i < nG →
    ∀ off < numBits, vBandBase + off < uBase + i →
      (((sepByA.getD .empty (uBase + i)).getD 0 bV) / 2 ^ off) % 2 = 1 →
      (((sepByA.getD .empty (vBandBase + off)).getD 0 bU) / 2 ^ i) % 2 = 1

private def SymmStripInv (nG uBase vBandBase bU bV : ℕ) (sepByA : BST (BST ℕ)) :
    SymmStripState → Prop
  | .ok => BlockPrefixOK nG uBase vBandBase bU bV sepByA 256
  | .fail => True
  | .cont s ms =>
      s ≤ 32 ∧
      ms.length = 256 ∧
      (∀ i < 256, nG ≤ uBase + i → ms.getD i 0 = 0) ∧
      (∀ i < 256, uBase + i < nG → vBandBase + s * 8 < uBase + i →
        ms.getD i 0 = ((sepByA.getD .empty (uBase + i)).getD 0 bV) / 256 ^ s) ∧
      BlockPrefixOK nG uBase vBandBase bU bV sepByA (s * 8)

private theorem getD_map_range (f : ℕ → ℕ) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem pow_byte_eq_pow_two (s : ℕ) : 256 ^ s = 2 ^ (s * 8) := by
  have h256 : (256 : ℕ) = 2 ^ 8 := by decide
  rw [h256, ← pow_mul, Nat.mul_comm]

private theorem symmStripStep_inv (nG uBase vBandBase bU bV : ℕ) (sepByA : BST (BST ℕ))
    (st : SymmStripState) (hst : SymmStripInv nG uBase vBandBase bU bV sepByA st) :
    SymmStripInv nG uBase vBandBase bU bV sepByA
      (symmStripStep mkSpreadConsts uBase vBandBase bU sepByA st) := by
  cases st with
  | ok => exact hst
  | fail => exact trivial
  | cont s ms =>
      rcases hst with ⟨_, hLen, hGeNG, hAct, hPref⟩
      dsimp only [symmStripStep]
      simp only [bcond_eq_ite, forceNat_eq, nat_add_eq, nat_mul_eq]
      cases hDone : Nat.ble 32 s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsLt : s < 32 := (nat_ble_eq_false 32 s).mp hDone
        set stripVBase := vBandBase + s * 8
        set T := transEight mkSpreadConsts bU sepByA stripVBase
        cases hStep : stepSymmStripRows uBase stripVBase ms 0 T false [] with
        | none => exact trivial
        | some pair =>
            rcases pair with ⟨anyNZ, nxtMs⟩
            dsimp only
            rcases stepSymmStripRows_spec uBase stripVBase ms 0 T false [] anyNZ nxtMs hStep with
              ⟨hOutEq, hZeroImp, hCheck⟩
            simp only [List.reverse_nil, List.nil_append, Nat.zero_add, hLen] at hOutEq hZeroImp hCheck
            have hNextPref : BlockPrefixOK nG uBase vBandBase bU bV sepByA ((s + 1) * 8) := by
              intro i hi huLt off hoffLt hvLt hBitU
              by_cases hOld : off < s * 8
              · exact hPref i hi huLt off hOld hvLt hBitU
              · have hStripLt : stripVBase < uBase + i := by dsimp only [stripVBase]; omega
                have hMsEq : ms.getD i 0 =
                    ((sepByA.getD .empty (uBase + i)).getD 0 bV) / 256 ^ s :=
                  hAct i hi huLt hStripLt
                set t := off - s * 8
                have ht8 : t < 8 := by omega
                have htLim : t < (uBase + i) - stripVBase := by dsimp only [stripVBase]; omega
                have hOffEq : s * 8 + t = off := by omega
                have h256eq : (256 : ℕ) = 2 ^ 8 := by decide
                have hBitByte : ((ms.getD i 0 % 256) / 2 ^ t) % 2 = 1 := by
                  rw [hMsEq]
                  have hMod256 : (((sepByA.getD .empty (uBase + i)).getD 0 bV / 256 ^ s) % 256 / 2 ^ t) % 2 =
                      (((sepByA.getD .empty (uBase + i)).getD 0 bV / 256 ^ s) % 2 ^ 8 / 2 ^ t) % 2 := by
                    rw [← h256eq]
                  rw [hMod256, div_pow_two_mod_eq (k := 8) ht8, pow_byte_eq_pow_two,
                      Nat.div_div_eq_div_mul, ← pow_add, hOffEq]
                  exact hBitU
                have hBitT := hCheck i hi hStripLt t ht8 htLim hBitByte
                rw [transEight_lane_bit bU stripVBase sepByA hi ht8] at hBitT
                have hvEq : stripVBase + t = vBandBase + off := by
                  dsimp only [stripVBase]; omega
                rwa [hvEq] at hBitT
            cases anyNZ
            · simp only [Bool.false_eq_true, ↓reduceIte, SymmStripInv]
              have hAllZero := (hZeroImp rfl).2
              intro i hi huLt off _ hvLt hBitU
              by_cases hInNext : off < (s + 1) * 8
              · exact hNextPref i hi huLt off hInNext hvLt hBitU
              · have hGtCur : stripVBase < uBase + i := by dsimp only [stripVBase]; omega
                have hNotLe : ¬ (uBase + i ≤ stripVBase) := by omega
                have hZ := hAllZero i hi
                simp only [hNotLe, ↓reduceIte] at hZ
                have hPowSucc : 256 ^ s * 256 = 256 ^ (s + 1) := by rw [pow_succ]
                rw [hAct i hi huLt hGtCur, Nat.div_div_eq_div_mul, hPowSucc,
                    pow_byte_eq_pow_two] at hZ
                have hOffSplit : off = (s + 1) * 8 + (off - (s + 1) * 8) := by omega
                rw [hOffSplit, pow_add, ← Nat.div_div_eq_div_mul, hZ] at hBitU
                simp at hBitU
            · simp only [↓reduceIte, SymmStripInv]
              refine ⟨by omega, ?_, ?_, ?_, hNextPref⟩
              · rw [hOutEq, List.length_map, List.length_range]
              · intro i hi hGe
                rw [hOutEq, getD_map_range _ hi, hGeNG i hi hGe]
                simp
              · intro i hi huLt hGtNext
                have hGtCur : stripVBase < uBase + i := by dsimp only [stripVBase]; omega
                have hNotLe : ¬ (uBase + i ≤ stripVBase) := by omega
                have hPowSucc : 256 ^ s * 256 = 256 ^ (s + 1) := by rw [pow_succ]
                rw [hOutEq, getD_map_range _ hi]
                simp only [hNotLe, ↓reduceIte]
                rw [hAct i hi huLt hGtCur, Nat.div_div_eq_div_mul, hPowSucc]
      · simp only [↓reduceIte, SymmStripInv]
        have hsGe : 32 ≤ s := (nat_ble_eq_true 32 s).mp hDone
        have hsEq : s = 32 := by omega
        subst hsEq
        simpa using hPref

private theorem runSymmStrips_leaf (step : SymmStripState → SymmStripState)
    (s : SymmStripState) : runSymmStrips step .leaf s = step s := rfl

private theorem runSymmStrips_node (step : SymmStripState → SymmStripState)
    (l r : BLoop) (s : SymmStripState) :
    runSymmStrips step (.node l r) s =
      match runSymmStrips step l s with
      | .ok => .ok
      | .fail => .fail
      | .cont s' ms' => runSymmStrips step r (.cont s' ms') := rfl

private theorem runSymmStrips_inv (step : SymmStripState → SymmStripState)
    (P : SymmStripState → Prop) (hStep : ∀ s, P s → P (step s)) :
    ∀ (t : BLoop) (s : SymmStripState), P s → P (runSymmStrips step t s)
  | .leaf, s, hs => by rw [runSymmStrips_leaf]; exact hStep s hs
  | .node l r, s, hs => by
      rw [runSymmStrips_node]
      have hL := runSymmStrips_inv step P hStep l s hs
      cases hOut : runSymmStrips step l s with
      | ok => rw [hOut] at hL; exact hL
      | fail => rw [hOut] at hL; exact hL
      | cont s' ms' => rw [hOut] at hL; exact runSymmStrips_inv step P hStep r _ hL

theorem checkFastSymmBlockAux_sound {nG bU bV : ℕ} {sepByA : BST (BST ℕ)}
    (hbV : bV ≤ bU)
    (hOk : checkFastSymmBlockAux mkSpreadConsts nG bU bV sepByA = true) :
    ∀ u < nG, u / 256 = bU →
      ∀ v < u, v / 256 = bV →
        sepBit sepByA u v = true → sepBit sepByA v u = true := by
  unfold checkFastSymmBlockAux at hOk
  have hBleT : Nat.ble bV bU = true := (nat_ble_eq_true bV bU).mpr hbV
  rw [hBleT] at hOk
  simp only [Bool.not_true, bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, forceNat_eq,
    nat_mul_eq] at hOk
  set uBase := bU * 256
  set vBandBase := bV * 256
  have hInit := runInitSymmRows_inv
    (initSymmRowsStep nG uBase vBandBase bV sepByA)
    (InitRowsInv nG uBase vBandBase bV sepByA)
    (initSymmRowsStep_inv nG uBase vBandBase bV sepByA)
    bLoop9 (.cont 0 false [])
    ⟨by decide, rfl, fun _ _ hk => nomatch hk⟩
  have hPref256 : BlockPrefixOK nG uBase vBandBase bU bV sepByA 256 := by
    cases hRun : runInitSymmRows (initSymmRowsStep nG uBase vBandBase bV sepByA)
        bLoop9 (.cont 0 false []) with
    | cont _ _ _ => rw [hRun] at hOk; simp at hOk
    | done anyNZ ms =>
        rw [hRun] at hOk hInit
        rcases hInit with ⟨hMsDef, hZeroImp⟩
        cases anyNZ
        · intro i hi huLt off _ hvLt hBitU
          have hZ := hZeroImp rfl i hi
          unfold rowMaskAtStrip at hZ
          simp only [Nat.zero_mul, Nat.add_zero, pow_zero, Nat.div_one] at hZ
          have hNotCond : ¬ (nG ≤ uBase + i ∨ uBase + i ≤ vBandBase) := by omega
          simp only [hNotCond, ↓reduceIte] at hZ
          rw [hZ] at hBitU; simp at hBitU
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
          have hStartInv : SymmStripInv nG uBase vBandBase bU bV sepByA (.cont 0 ms) := by
            refine ⟨by decide, ?_, ?_, ?_, fun _ _ _ _ hoff => nomatch hoff⟩
            · rw [hMsDef, List.length_map, List.length_range]
            · intro i hi hGe
              rw [hMsDef, getD_map_range _ hi]
              unfold rowMaskAtStrip; simp [hGe]
            · intro i hi huLt hGt
              rw [hMsDef, getD_map_range _ hi]
              unfold rowMaskAtStrip
              simp only [Nat.zero_mul, Nat.add_zero] at hGt ⊢
              have hNot : ¬ (nG ≤ uBase + i ∨ uBase + i ≤ vBandBase) := by omega
              simp [hNot]
          have hStr := runSymmStrips_inv
            (symmStripStep mkSpreadConsts uBase vBandBase bU sepByA)
            (SymmStripInv nG uBase vBandBase bU bV sepByA)
            (symmStripStep_inv nG uBase vBandBase bU bV sepByA)
            bLoop6 (.cont 0 ms) hStartInv
          cases hSOut : runSymmStrips (symmStripStep mkSpreadConsts uBase vBandBase bU sepByA)
              bLoop6 (.cont 0 ms) with
          | ok => rw [hSOut] at hStr; exact hStr
          | fail => rw [hSOut] at hOk; simp at hOk
          | cont _ _ => rw [hSOut] at hOk; simp at hOk
  intro u huLt huDiv v hvLt hvDiv hSepUV
  set i := u % 256
  set off := v % 256
  have hiLt : i < 256 := Nat.mod_lt u (by decide)
  have hoffLt : off < 256 := Nat.mod_lt v (by decide)
  have huEq : uBase + i = u := by
    dsimp only [uBase, i]; rw [← huDiv, Nat.mul_comm]; exact Nat.div_add_mod u 256
  have hvEq : vBandBase + off = v := by
    dsimp only [vBandBase, off]; rw [← hvDiv, Nat.mul_comm]; exact Nat.div_add_mod v 256
  unfold sepBit at hSepUV ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_div_eq, nat_mod_eq,
    testBit_eq_div_pow_mod, nat_beq_eq_true] at hSepUV ⊢
  have hvNeU : Nat.beq v u = false := (nat_beq_eq_false v u).mpr (Nat.ne_of_lt hvLt)
  refine ⟨hvNeU, ?_⟩
  rw [hvDiv] at hSepUV
  rw [huDiv]
  have hBitV := hPref256 i hiLt (by omega) off hoffLt (by omega)
    (by simpa only [huEq] using hSepUV.2)
  simpa only [hvEq] using hBitV

/-! ## 3. Batch and Block-Coverage Soundness & Sharded Product Assembly -/

def FastSymmBlockOK (nG : ℕ) (sepByA : BST (BST ℕ)) (blk : ℕ × ℕ) : Prop :=
  blk.2 ≤ blk.1 →
    ∀ u < nG, u / 256 = blk.1 →
      ∀ v < u, v / 256 = blk.2 →
        sepBit sepByA u v = true → sepBit sepByA v u = true

private theorem checkFastSymmBlockBatchAux_cons (sc : SpreadConsts) (nG : ℕ)
    (sepByA : BST (BST ℕ)) (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    checkFastSymmBlockBatchAux sc nG sepByA (p :: rest) =
      bcond (checkFastSymmBlockAux sc nG p.1 p.2 sepByA)
        (checkFastSymmBlockBatchAux sc nG sepByA rest) false := rfl

private theorem checkFastSymmBlockBatchAux_sound {nG : ℕ} {sepByA : BST (BST ℕ)} :
    ∀ {blocks : List (ℕ × ℕ)},
      checkFastSymmBlockBatchAux mkSpreadConsts nG sepByA blocks = true →
      ∀ blk ∈ blocks, FastSymmBlockOK nG sepByA blk
  | [], _, _, hMem => nomatch hMem
  | p :: rest, hOk, blk, hMem => by
      rw [checkFastSymmBlockBatchAux_cons] at hOk
      cases h1 : checkFastSymmBlockAux mkSpreadConsts nG p.1 p.2 sepByA
      · rw [h1] at hOk; simp [bcond_eq_ite] at hOk
      · rw [h1] at hOk
        simp only [bcond_eq_ite, ↓reduceIte] at hOk
        rcases List.mem_cons.mp hMem with rfl | htl
        · intro hbV
          exact checkFastSymmBlockAux_sound hbV h1
        · exact checkFastSymmBlockBatchAux_sound hOk blk htl

theorem checkFastSymmBlockBatch_sound {nG : ℕ} {sepByA : BST (BST ℕ)}
    {blocks : List (ℕ × ℕ)}
    (hOk : checkFastSymmBlockBatch nG sepByA blocks = true) :
    ∀ blk ∈ blocks, FastSymmBlockOK nG sepByA blk :=
  checkFastSymmBlockBatchAux_sound hOk

theorem fastSymmOK_append {nG : ℕ} {sepByA : BST (BST ℕ)} {bs₁ bs₂ : List (ℕ × ℕ)}
    (h₁ : ∀ b ∈ bs₁, FastSymmBlockOK nG sepByA b)
    (h₂ : ∀ b ∈ bs₂, FastSymmBlockOK nG sepByA b) :
    ∀ b ∈ bs₁ ++ bs₂, FastSymmBlockOK nG sepByA b := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact h₁ b h
  · exact h₂ b h

private theorem checkSymmBlocksCover_go_sound (nG : ℕ) :
    ∀ (blocks : List (ℕ × ℕ)) (curBU curBV : ℕ),
      curBV ≤ curBU →
      checkSymmBlocksCover.go nG curBU curBV blocks = true →
      ∃ hiBU : ℕ, nG ≤ hiBU * 256 ∧
        ∀ bU bV, bV ≤ bU → bU < hiBU →
          (curBU < bU ∨ (bU = curBU ∧ curBV ≤ bV)) →
          (bU, bV) ∈ blocks
  | [], _, _, _, h => by simp [checkSymmBlocksCover.go] at h
  | (bU, bV) :: rest, curBU, curBV, hCurLe, h => by
      unfold checkSymmBlocksCover.go at h
      cases hEq : Bool.and (Nat.beq bU curBU) (Nat.beq bV curBV)
      · rw [hEq] at h; simp at h
      · rw [hEq] at h
        simp only [↓reduceIte] at h
        simp only [Bool.and_eq_true, nat_beq_eq_true] at hEq
        rcases hEq with ⟨hEqU, hEqV⟩
        rw [← hEqU, ← hEqV] at hCurLe h ⊢
        cases hDiag : Nat.ble bU bV
        · rw [hDiag] at h
          simp only [Bool.false_eq_true, ↓reduceIte, nat_add_eq] at h
          have hLt : bV < bU := (nat_ble_eq_false bU bV).mp hDiag
          rcases checkSymmBlocksCover_go_sound nG rest bU (bV + 1) (by omega) h with
            ⟨hiBU, hNG, hTail⟩
          refine ⟨hiBU, hNG, fun xU xV hxLe hxLt hAfter => ?_⟩
          rcases hAfter with hGt | ⟨hEqXU, hGeV⟩
          · exact List.mem_cons_of_mem _ (hTail xU xV hxLe hxLt (Or.inl hGt))
          · rcases Nat.eq_or_lt_of_le hGeV with hEqXV | hGtV
            · rw [hEqXU, ← hEqXV]; exact List.mem_cons_self
            · rw [hEqXU]; exact List.mem_cons_of_mem _ (hTail bU xV (by omega) (by omega) (Or.inr ⟨rfl, hGtV⟩))
        · rw [hDiag] at h
          simp only [↓reduceIte, nat_add_eq] at h
          have hGe : bU ≤ bV := (nat_ble_eq_true bU bV).mp hDiag
          have hBVeq : bV = bU := by omega
          rw [hBVeq]
          cases rest with
          | nil =>
              simp only [nat_ble_eq_true, nat_mul_eq] at h
              refine ⟨bU + 1, h, fun xU xV hxLe hxLt hAfter => ?_⟩
              rcases hAfter with hGt | ⟨hEqXU, hGeV⟩
              · omega
              · have hxV : xV = bU := by omega
                rw [hEqXU, hxV]; exact List.mem_cons_self
          | cons hd tl =>
              rcases checkSymmBlocksCover_go_sound nG (hd :: tl) (bU + 1) 0
                  (Nat.zero_le _) h with ⟨hiBU, hNG, hTail⟩
              refine ⟨hiBU, hNG, fun xU xV hxLe hxLt hAfter => ?_⟩
              rcases hAfter with hGt | ⟨hEqXU, hGeV⟩
              · rcases Nat.eq_or_lt_of_le (show bU + 1 ≤ xU by omega) with hEqNext | hGt2
                · rw [← hEqNext]
                  exact List.mem_cons_of_mem _
                    (hTail (bU + 1) xV (by omega) (by omega) (Or.inr ⟨rfl, Nat.zero_le _⟩))
                · exact List.mem_cons_of_mem _ (hTail xU xV hxLe hxLt (Or.inl hGt2))
              · have hxV : xV = bU := by omega
                rw [hEqXU, hxV]; exact List.mem_cons_self

theorem lowerSymm_of_fastBlocks {nG : ℕ} {sepByA : BST (BST ℕ)} {blocks : List (ℕ × ℕ)}
    (hCov : checkSymmBlocksCover nG blocks = true)
    (hBlocks : ∀ blk ∈ blocks, FastSymmBlockOK nG sepByA blk) :
    ∀ u < nG, LowerSymmRowOK sepByA u := by
  unfold checkSymmBlocksCover at hCov
  by_cases hnG0 : nG = 0
  · subst hnG0; intro _ hu; nomatch hu
  · have hnGF : Nat.beq nG 0 = false := (nat_beq_eq_false nG 0).mpr hnG0
    rw [hnGF] at hCov
    simp only [Bool.false_eq_true, ↓reduceIte] at hCov
    rcases checkSymmBlocksCover_go_sound nG blocks 0 0 (le_refl 0) hCov with ⟨hiBU, hNG, hAll⟩
    intro u hu v hv hSep
    have hbLe : v / 256 ≤ u / 256 := Nat.div_le_div_right (Nat.le_of_lt hv)
    have hbLt : u / 256 < hiBU := by omega
    have hAfter : 0 < u / 256 ∨ (u / 256 = 0 ∧ 0 ≤ v / 256) := by
      rcases Nat.eq_zero_or_pos (u / 256) with h0 | hPos
      · exact Or.inr ⟨h0, Nat.zero_le _⟩
      · exact Or.inl hPos
    have hMem : (u / 256, v / 256) ∈ blocks := hAll (u / 256) (v / 256) hbLe hbLt hAfter
    exact hBlocks (u / 256, v / 256) hMem hbLe u hu rfl v hv rfl hSep

/-- Packages `RPackedSoundProp` and row bounds for multi-shard tile proofs. -/
def ProductTileCtx (nL nR nG : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ))
    (rowsPacked : BST ℕ) : Prop :=
  RPackedSoundProp nR sepRPacked sepRByA ∧
  (∀ u < nG, ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u), p.1 < nL ∧ p.2 < nR)

/-! ## Soundness of `checkFastRPackedBatch` -/

def FastRRowOK (nR : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ)) (b : ℕ) : Prop :=
  (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
  ∀ y ∈ decodeU16 (sepRPacked.getD 0 b), y < nR ∧ sepBit sepRByA b y = true

private def RRowListOK (nR selfB : ℕ) (sepRByA : BST (BST ℕ)) (minB : ℕ) (xs : List ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧
  ∀ y ∈ xs, minB ≤ y ∧ y < nR ∧ sepBit sepRByA selfB y = true

private def FastRRowInv (nR selfB : ℕ) (sepRByA : BST (BST ℕ)) (nInit : ℕ) :
    FastRRowState → Prop
  | .ok => RRowListOK nR selfB sepRByA 0 (decodeU16 nInit)
  | .fail => True
  | .cont n minB curBand bandMask =>
      bandMask = (sepRByA.getD .empty selfB).getD 0 curBand ∧
      (RRowListOK nR selfB sepRByA minB (decodeU16 n) →
       RRowListOK nR selfB sepRByA 0 (decodeU16 nInit))

private theorem fastRRowStep_inv {nR selfB nInit : ℕ} {powBST : BST ℕ}
    (hPow : ∀ off < 256, powBST.getD 1 off = 2 ^ off)
    {sepRByA : BST (BST ℕ)} (st : FastRRowState)
    (hst : FastRRowInv nR selfB sepRByA nInit st) :
    FastRRowInv nR selfB sepRByA nInit
      (fastRRowStep nR selfB powBST (sepRByA.getD .empty selfB) st) := by
  cases st with
  | ok => exact hst
  | fail => trivial
  | cont n minB curBand bandMask =>
      rcases hst with ⟨hMaskEq, hBack⟩
      unfold fastRRowStep
      dsimp only
      cases hn : Nat.beq n 0
      · simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte]
        have hnNe : n ≠ 0 := (nat_beq_eq_false n 0).mp hn
        cases hr : Nat.beq (Nat.mod n 65536) 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hrNe : n % 65536 ≠ 0 := (nat_beq_eq_false (n % 65536) 0).mp hr
          cases hGuard :
              Bool.or (Bool.not (Nat.ble minB (Nat.sub (Nat.mod n 65536) 1)))
                (Bool.or (Bool.not (Nat.ble (Nat.add (Nat.sub (Nat.mod n 65536) 1) 1) nR))
                         (Nat.beq selfB (Nat.sub (Nat.mod n 65536) 1)))
          · simp only [Bool.false_eq_true, ↓reduceIte, forceNat_eq,
              nat_div_eq, nat_mod_eq, nat_sub_eq, nat_add_eq]
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_sub_eq, nat_mod_eq,
              nat_add_eq] at hGuard
            rcases hGuard with ⟨hMinBle, hLtBle, hNeBeq⟩
            have hMinLe : minB ≤ n % 65536 - 1 := Nat.le_of_ble_eq_true hMinBle
            have hLtNR : n % 65536 - 1 < nR := Nat.le_of_ble_eq_true hLtBle
            have hSelfNe : selfB ≠ n % 65536 - 1 := (nat_beq_eq_false _ _).mp hNeBeq
            let bVal := n % 65536 - 1
            let bMask :=
              if (Nat.beq (bVal / 256) curBand) = true then bandMask
              else (sepRByA.getD .empty selfB).getD 0 (bVal / 256)
            have hBMaskEq : bMask = (sepRByA.getD .empty selfB).getD 0 (bVal / 256) := by
              dsimp only [bMask]
              cases hEqB : Nat.beq (bVal / 256) curBand
              · rfl
              · simp [Nat.eq_of_beq_eq_true hEqB, hMaskEq]
            cases hBit :
                Bool.not
                  (Nat.beq
                    (((if (Nat.beq (bVal / 256) curBand) = true then bandMask
                       else (sepRByA.getD .empty selfB).getD 0 (bVal / 256)) /
                      powBST.getD 1 (bVal % 256)) % 2) 1)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.not_eq_false'] at hBit
              change FastRRowInv nR selfB sepRByA nInit
                (.cont (n / 65536) (bVal + 1) (bVal / 256) bMask)
              refine ⟨hBMaskEq, fun hTail => hBack ?_⟩
              rw [decodeU16_step hnNe hrNe]
              change RRowListOK nR selfB sepRByA minB (bVal :: decodeU16 (n / 65536))
              have hSep : sepBit sepRByA selfB bVal = true := by
                unfold sepBit
                have hSelfBeqF : Nat.beq selfB bVal = false :=
                  (nat_beq_eq_false selfB bVal).mpr hSelfNe
                rw [hSelfBeqF, Bool.not_false, Bool.true_and]
                simp only [nat_div_eq, nat_mod_eq]
                rw [testBit_eq_div_pow_mod, ← hPow (bVal % 256) (Nat.mod_lt bVal (by decide)),
                    ← hBMaskEq]
                exact hBit
              refine ⟨List.Pairwise.cons (fun y hy => ?_) hTail.1, fun y hy => ?_⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self bVal) (hTail.2 y hy).1
              · rcases List.mem_cons.mp hy with rfl | htl
                · exact ⟨hMinLe, hLtNR, hSep⟩
                · rcases hTail.2 y htl with ⟨hy1, hy2, hy3⟩
                  exact ⟨by omega, hy2, hy3⟩
            · trivial
          · trivial
        · simp only [↓reduceIte, FastRRowInv]
          have hr0 : n % 65536 = 0 := Nat.eq_of_beq_eq_true hr
          apply hBack
          rw [decodeU16_of_mod_zero n hr0]
          exact ⟨List.Pairwise.nil, fun _ h => nomatch h⟩
      · simp only [bcond_eq_ite, ↓reduceIte, FastRRowInv]
        have hn0 : n = 0 := Nat.eq_of_beq_eq_true hn
        apply hBack
        rw [hn0, decodeU16_zero]
        exact ⟨List.Pairwise.nil, fun _ h => nomatch h⟩

private theorem runFastRRow_leaf (step : FastRRowState → FastRRowState) (s : FastRRowState) :
    runFastRRow step .leaf s = step s := rfl

private theorem runFastRRow_node (step : FastRRowState → FastRRowState)
    (l r : BLoop) (s : FastRRowState) :
    runFastRRow step (.node l r) s =
      match runFastRRow step l s with
      | .ok => .ok
      | .fail => .fail
      | .cont n minB curBand bandMask =>
          runFastRRow step r (.cont n minB curBand bandMask) := rfl

private theorem runFastRRow_inv (step : FastRRowState → FastRRowState)
    (P : FastRRowState → Prop) (hStep : ∀ s, P s → P (step s)) :
    ∀ (t : BLoop) (st : FastRRowState), P st → P (runFastRRow step t st)
  | .leaf, st, hst => by rw [runFastRRow_leaf]; exact hStep st hst
  | .node l r, st, hst => by
      rw [runFastRRow_node]
      have hL := runFastRRow_inv step P hStep l st hst
      cases hOut : runFastRRow step l st with
      | ok => rw [hOut] at hL; exact hL
      | fail => rw [hOut] at hL; exact hL
      | cont n minB curBand bandMask =>
          rw [hOut] at hL
          exact runFastRRow_inv step P hStep r (.cont n minB curBand bandMask) hL

private theorem checkFastRPackedRow_sound {nR selfB : ℕ} {powBST sepRPacked : BST ℕ}
    (hPow : ∀ off < 256, powBST.getD 1 off = 2 ^ off)
    {sepRByA : BST (BST ℕ)}
    (h : checkFastRPackedRow nR selfB powBST sepRPacked sepRByA = true) :
    FastRRowOK nR sepRPacked sepRByA selfB := by
  unfold checkFastRPackedRow at h
  dsimp only at h
  cases hn0 : Nat.beq (sepRPacked.getD 0 selfB) 0
  · rw [hn0] at h
    simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, seqBST_eq] at h
    have hInv := runFastRRow_inv
      (fastRRowStep nR selfB powBST (sepRByA.getD .empty selfB))
      (FastRRowInv nR selfB sepRByA (sepRPacked.getD 0 selfB))
      (fastRRowStep_inv hPow) bLoop13
      (.cont (sepRPacked.getD 0 selfB) 0 0 ((sepRByA.getD .empty selfB).getD 0 0))
      ⟨rfl, id⟩
    cases hRun : runFastRRow
        (fastRRowStep nR selfB powBST (sepRByA.getD .empty selfB)) bLoop13
        (.cont (sepRPacked.getD 0 selfB) 0 0 ((sepRByA.getD .empty selfB).getD 0 0)) with
    | ok =>
        rw [hRun] at hInv
        exact ⟨hInv.1.imp (fun hlt => Nat.ne_of_lt hlt),
          fun y hy => ⟨(hInv.2 y hy).2.1, (hInv.2 y hy).2.2⟩⟩
    | fail => rw [hRun] at h; simp at h
    | cont _ _ _ _ => rw [hRun] at h; simp at h
  · have hZero : sepRPacked.getD 0 selfB = 0 := Nat.eq_of_beq_eq_true hn0
    unfold FastRRowOK
    rw [hZero, decodeU16_zero]
    exact ⟨List.nodup_nil, fun _ hy => nomatch hy⟩

private def FastRRangeInv (nR bLo bEnd : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ)) :
    FastRRangeState → Prop
  | .ok => ∀ b, bLo ≤ b → b < bEnd → FastRRowOK nR sepRPacked sepRByA b
  | .fail => True
  | .cont cur =>
      bLo ≤ cur ∧ ∀ b, bLo ≤ b → b < min cur bEnd → FastRRowOK nR sepRPacked sepRByA b

private theorem runFastRRange_leaf (step : FastRRangeState → FastRRangeState)
    (s : FastRRangeState) : runFastRRange step .leaf s = step s := rfl

private theorem runFastRRange_node (step : FastRRangeState → FastRRangeState)
    (l r : BLoop) (s : FastRRangeState) :
    runFastRRange step (.node l r) s =
      match runFastRRange step l s with
      | .ok => .ok
      | .fail => .fail
      | .cont b => runFastRRange step r (.cont b) := rfl

private theorem runFastRRange_inv (step : FastRRangeState → FastRRangeState)
    (P : FastRRangeState → Prop) (hStep : ∀ s, P s → P (step s)) :
    ∀ (t : BLoop) (st : FastRRangeState), P st → P (runFastRRange step t st)
  | .leaf, st, hst => by rw [runFastRRange_leaf]; exact hStep st hst
  | .node l r, st, hst => by
      rw [runFastRRange_node]
      have hL := runFastRRange_inv step P hStep l st hst
      cases hOut : runFastRRange step l st with
      | ok => rw [hOut] at hL; exact hL
      | fail => rw [hOut] at hL; exact hL
      | cont b =>
          rw [hOut] at hL
          exact runFastRRange_inv step P hStep r (.cont b) hL

theorem checkFastRPackedRange_sound {nR bLo bCnt : ℕ} {sepRPacked : BST ℕ}
    {sepRByA : BST (BST ℕ)}
    (h : checkFastRPackedRange nR bLo bCnt sepRPacked sepRByA = true) :
    ∀ b, bLo ≤ b → b < min nR (bLo + bCnt) → FastRRowOK nR sepRPacked sepRByA b := by
  unfold checkFastRPackedRange at h
  rw [seqBST_eq, capRangeEnd_eq_min] at h
  generalize min nR (bLo + bCnt) = bEnd at h ⊢
  have hStep : ∀ s, FastRRangeInv nR bLo bEnd sepRPacked sepRByA s →
      FastRRangeInv nR bLo bEnd sepRPacked sepRByA
        (fastRRangeStep nR bEnd pow256BST sepRPacked sepRByA s) := by
    intro s hs
    cases s with
    | ok => exact hs
    | fail => trivial
    | cont cur =>
        rcases hs with ⟨hLoLe, hPrev⟩
        unfold fastRRangeStep
        dsimp only
        cases hDone : Nat.ble bEnd cur
        · simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte]
          cases hRow : checkFastRPackedRow nR cur pow256BST sepRPacked sepRByA
          · simp only [Bool.false_eq_true, ↓reduceIte, FastRRangeInv]
          · simp only [↓reduceIte, forceNat_eq, nat_add_eq, FastRRangeInv]
            have hLtEnd : cur < bEnd := (nat_ble_eq_false bEnd cur).mp hDone
            have hCurOK := checkFastRPackedRow_sound pow256BST_spec hRow
            refine ⟨by omega, fun b hb1 hb2 => ?_⟩
            rcases Nat.eq_or_lt_of_le (show b ≤ cur by omega) with rfl | hbLt
            · exact hCurOK
            · exact hPrev b hb1 (lt_min hbLt (by omega))
        · simp only [bcond_eq_ite, ↓reduceIte, FastRRangeInv]
          have hGe : bEnd ≤ cur := Nat.le_of_ble_eq_true hDone
          intro b hb1 hb2
          exact hPrev b hb1 (lt_min (lt_of_lt_of_le hb2 hGe) hb2)
  have hInv := runFastRRange_inv
    (fastRRangeStep nR bEnd pow256BST sepRPacked sepRByA)
    (FastRRangeInv nR bLo bEnd sepRPacked sepRByA)
    hStep bLoop13 (.cont bLo)
    ⟨le_refl bLo, fun b hb1 hb2 => by omega⟩
  cases hRun : runFastRRange (fastRRangeStep nR bEnd pow256BST sepRPacked sepRByA)
      bLoop13 (.cont bLo) with
  | ok => rw [hRun] at hInv; exact hInv
  | fail => rw [hRun] at h; simp at h
  | cont _ => rw [hRun] at h; simp at h

theorem checkFastRPackedBatch_sound {nR : ℕ} {sepRPacked : BST ℕ}
    {sepRByA : BST (BST ℕ)} {chunks : List (ℕ × ℕ)}
    (h : checkFastRPackedBatch nR sepRPacked sepRByA chunks = true) :
    ∀ p ∈ chunks, ∀ b, p.1 ≤ b → b < min nR (p.1 + p.2) →
      FastRRowOK nR sepRPacked sepRByA b := by
  induction chunks with
  | nil => intro _ hm; nomatch hm
  | cons hd tl ih =>
      change bcond (checkFastRPackedRange nR hd.1 hd.2 sepRPacked sepRByA)
        (checkFastRPackedBatch nR sepRPacked sepRByA tl) false = true at h
      cases hHd : checkFastRPackedRange nR hd.1 hd.2 sepRPacked sepRByA
      · rw [hHd] at h; simp [bcond_eq_ite] at h
      · rw [hHd] at h; simp only [bcond_eq_ite, ↓reduceIte] at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact checkFastRPackedRange_sound hHd
        · exact ih h p htl

theorem fastRPack_append {nR : ℕ} {sepRPacked : BST ℕ} {sepRByA : BST (BST ℕ)}
    {xs ys : List (ℕ × ℕ)}
    (hx : ∀ p ∈ xs, ∀ b, p.1 ≤ b → b < min nR (p.1 + p.2) →
      FastRRowOK nR sepRPacked sepRByA b)
    (hy : ∀ p ∈ ys, ∀ b, p.1 ≤ b → b < min nR (p.1 + p.2) →
      FastRRowOK nR sepRPacked sepRByA b) :
    ∀ p ∈ xs ++ ys, ∀ b, p.1 ≤ b → b < min nR (p.1 + p.2) →
      FastRRowOK nR sepRPacked sepRByA b := by
  intro p hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact hx p h1
  · exact hy p h2

theorem rPackedSound_of_fastChunks {nR : ℕ} {sepRPacked : BST ℕ}
    {sepRByA : BST (BST ℕ)} {chunks : List (ℕ × ℕ)}
    (hCov : checkRangeCovers nR 0 chunks = true)
    (hChunks : ∀ p ∈ chunks, ∀ b, p.1 ≤ b → b < min nR (p.1 + p.2) →
      FastRRowOK nR sepRPacked sepRByA b) :
    RPackedSoundProp nR sepRPacked sepRByA :=
  checkRangeCovers_sound 0 chunks hCov (fun _ h => by simp at h) hChunks

theorem rPackedSound_of_fastBatch {nR : ℕ} {sepRPacked : BST ℕ}
    {sepRByA : BST (BST ℕ)} {chunks : List (ℕ × ℕ)}
    (hCov : checkRangeCovers nR 0 chunks = true)
    (hBatch : checkFastRPackedBatch nR sepRPacked sepRByA chunks = true) :
    RPackedSoundProp nR sepRPacked sepRByA :=
  rPackedSound_of_fastChunks hCov (checkFastRPackedBatch_sound hBatch)

theorem tileRectOK_of_batch
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {sepRPacked rowsPacked : BST ℕ}
    {nL nR nG : ℕ} {specs : List TileSpec} {rects : List (ℕ × ℕ × ℕ × ℕ)}
    (hCtx : ProductTileCtx nL nR nG sepRPacked sepRByA rowsPacked)
    (hEq : tileSpecRects specs = rects)
    (hBatch : checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG specs = true) :
    ∀ rect ∈ rects, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG rect := by
  rw [← hEq]
  exact checkProductTileBatch_sound hCtx.1 hCtx.2 hBatch

/-- Row-index bound invariant shared across shard-local tile certificates (no `sepRPacked` field). -/
def ProductRowsBound (nL nR nG : ℕ) (rowsPacked : BST ℕ) : Prop :=
  ∀ u < nG, ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u), p.1 < nL ∧ p.2 < nR

theorem rPackedSound_of_fastAll {nR : ℕ} {locSepR : BST ℕ} {sepRByA : BST (BST ℕ)}
    (h : checkFastRPackedRange nR 0 nR locSepR sepRByA = true) :
    RPackedSoundProp nR locSepR sepRByA := by
  intro b hb
  exact checkFastRPackedRange_sound h b (Nat.zero_le b) (by simpa using hb)

theorem tileRectOK_of_localShard
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {locSepR rowsPacked : BST ℕ}
    {nL nR nG : ℕ} {specs : List TileSpec} {rects : List (ℕ × ℕ × ℕ × ℕ)}
    (hRows : ProductRowsBound nL nR nG rowsPacked)
    (hEq : tileSpecRects specs = rects)
    (hOk : checkLocalProductTileShard nR nG sepLByA sepRByA locSepR rowsPacked sepGByA specs = true) :
    ∀ rect ∈ rects, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG rect := by
  unfold checkLocalProductTileShard at hOk
  cases hROk : checkFastRPackedRange nR 0 nR locSepR sepRByA
  · rw [hROk] at hOk; simp [bcond_eq_ite] at hOk
  · rw [hROk] at hOk
    simp only [bcond_eq_ite, ↓reduceIte] at hOk
    rw [← hEq]
    exact checkProductTileBatch_sound (rPackedSound_of_fastAll hROk) hRows hOk

theorem checkDirectProductBatch_sound {nG : ℕ} {sepLByA sepRByA : BST (BST ℕ)}
    {rowsPacked sepUpperPacked : BST ℕ} {chunks : List (ℕ × ℕ)}
    (h : checkDirectProductBatch nG sepLByA sepRByA rowsPacked sepUpperPacked chunks = true) :
    ∀ c ∈ chunks, ∀ u, c.1 ≤ u → u < min nG (c.1 + c.2) →
      DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u := by
  induction chunks with
  | nil => intro _ hm; nomatch hm
  | cons hd tl ih =>
      change bcond (checkDirectProductRange nG hd.1 hd.2 sepLByA sepRByA rowsPacked sepUpperPacked)
        (checkDirectProductBatch nG sepLByA sepRByA rowsPacked sepUpperPacked tl) false = true at h
      cases hHd : checkDirectProductRange nG hd.1 hd.2 sepLByA sepRByA rowsPacked sepUpperPacked
      · rw [hHd] at h; simp [bcond_eq_ite] at h
      · rw [hHd] at h; simp only [bcond_eq_ite, ↓reduceIte] at h
        intro c hc
        rcases List.mem_cons.mp hc with rfl | htl
        · exact checkDirectProductRange_sound hHd
        · exact ih h c htl

theorem directProd_append {nG : ℕ} {sepLByA sepRByA : BST (BST ℕ)}
    {rowsPacked sepUpperPacked : BST ℕ} {xs ys : List (ℕ × ℕ)}
    (hx : ∀ c ∈ xs, ∀ u, c.1 ≤ u → u < min nG (c.1 + c.2) →
      DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u)
    (hy : ∀ c ∈ ys, ∀ u, c.1 ≤ u → u < min nG (c.1 + c.2) →
      DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u) :
    ∀ c ∈ xs ++ ys, ∀ u, c.1 ≤ u → u < min nG (c.1 + c.2) →
      DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · exact hx c h1
  · exact hy c h2

theorem validShape_of_shardedDirectProduct {dL dR d nL nR nG : ℕ}
    {sizesL sizesR sizesG rowsPacked sepUpperPacked : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)}
    {sizeChunks symmChunks dirChunks : List (ℕ × ℕ)}
    (hd : dL + dR = d)
    (hL : ValidShape dL nL sizesL sepLByA)
    (hR : ValidShape dR nR sizesR sepRByA)
    (hSzCov : checkRangeCovers nG 0 sizeChunks = true)
    (hSzBatch : checkProductSizesBatch nL nR nG sizesL sizesR sizesG rowsPacked sizeChunks = true)
    (hSymmCov : checkRangeCovers nG 0 symmChunks = true)
    (hSymmBatch : checkBandsMatchUpperBatch nG sepUpperPacked sepGByA symmChunks = true)
    (hDirCov : checkRangeCovers nG 0 dirChunks = true)
    (hDir : ∀ c ∈ dirChunks, ∀ u, c.1 ≤ u → u < min nG (c.1 + c.2) →
      DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u) :
    ValidShape d nG sizesG sepGByA := by
  have hSizes : ∀ u < nG, ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u :=
    checkRangeCovers_sound 0 sizeChunks hSzCov (fun _ h => by simp at h)
      (checkProductSizesBatch_sound hSzBatch)
  have hSymm : ∀ u < nG, SymmRowOK nG sepUpperPacked sepGByA u :=
    checkRangeCovers_sound 0 symmChunks hSymmCov (fun _ h => by simp at h)
      (checkBandsMatchUpperBatch_sound hSymmBatch)
  have hDirAll : ∀ u < nG, DirectProdRowOK nG sepLByA sepRByA rowsPacked sepUpperPacked u :=
    checkRangeCovers_sound 0 dirChunks hDirCov (fun _ h => by simp at h) hDir
  exact validShape_of_product_core hd hL hR hSizes hSymm
    (fun u hu => (hDirAll u hu).1)
    (fun u hu v hv => ((hDirAll u hu).2 v hv).2)

/-- Closed multi-shard product soundness theorem using `FastSymmEvaluator` block symmetry shards
and binary-tree `TileRectOK` shards. -/
theorem validShape_of_fastShardedProduct {dL dR d nL nR nG : ℕ}
    {sizesL sizesR sizesG sepRPacked rowsPacked : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)}
    {sizeChunks symmBlocks : List (ℕ × ℕ)}
    {tileRects : List (ℕ × ℕ × ℕ × ℕ)}
    (hd : dL + dR = d)
    (hL : ValidShape dL nL sizesL sepLByA)
    (hR : ValidShape dR nR sizesR sepRByA)
    (hSzCov : checkRangeCovers nG 0 sizeChunks = true)
    (hSzBatch : checkProductSizesBatch nL nR nG sizesL sizesR sizesG rowsPacked sizeChunks = true)
    (hROk : RPackedSoundProp nR sepRPacked sepRByA)
    (hSymmCov : checkSymmBlocksCover nG symmBlocks = true)
    (hSymmBlocks : ∀ blk ∈ symmBlocks, FastSymmBlockOK nG sepGByA blk)
    (hTileCov : checkTileListCovers nG tileRects = true)
    (hTiles : ProductTileCtx nL nR nG sepRPacked sepRByA rowsPacked →
      ∀ rect ∈ tileRects, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG rect) :
    ValidShape d nG sizesG sepGByA := by
  have hSizes : ∀ u < nG, ProdRowSizeOK nL nR sizesL sizesR sizesG rowsPacked u :=
    checkRangeCovers_sound 0 sizeChunks hSzCov (fun _ h => by simp at h)
      (checkProductSizesBatch_sound hSzBatch)
  have hLowerSymm : ∀ u < nG, LowerSymmRowOK sepGByA u :=
    lowerSymm_of_fastBlocks hSymmCov hSymmBlocks
  have hCtx : ProductTileCtx nL nR nG sepRPacked sepRByA rowsPacked :=
    ⟨hROk, fun u hu => (hSizes u hu).2.1⟩
  have hRects := hTiles hCtx
  let PairOK (u v : ℕ) : Prop :=
    (u < v → sepBit sepGByA u v = true →
      ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u),
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 v),
        sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) ∧
    (u = v →
      ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u),
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 u),
        p ≠ q → sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true)
  have hAllUV : ∀ u v, u ≤ v → v < nG → PairOK u v := by
    refine checkTileListCovers_sound hTileCov (fun rect hMem u v _ hIn => ?_)
    rcases rect with ⟨uLo, uCnt, vLo, V⟩
    dsimp only [InTileRect] at hIn
    rcases hIn with ⟨hu1, hu2, hv1, hv2⟩
    have hT := hRects (uLo, uCnt, vLo, V) hMem u hu1 hu2
    refine ⟨fun huv hSep => hT.1 v hv1 hv2 huv hSep, fun huvEq => ?_⟩
    subst huvEq
    exact hT.2 hv1 hv2
  rcases hL with ⟨wordsL, hIntraL, hCardL, hSepL⟩
  rcases hR with ⟨wordsR, hIntraR, hCardR, hSepR⟩
  let F := prodPairWords hd wordsL wordsR
  let words (u : ℕ) : Finset (Fin d → Fin 7) :=
    unionTerms F (unpackPairsFO (rowsPacked.getD 0 u))
  have hPairToWordSep : ∀ {p q : ℕ × ℕ},
      p.1 < nL ∧ p.2 < nR → q.1 < nL ∧ q.2 < nR →
      (sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) →
      ∀ f ∈ F p, ∀ g ∈ F q, WordSeparated (SimpleGraph.cycleGraph 7) f g := by
    intro p q hpB hqB hOr
    apply prodPairWords_cross_sep hd
    rcases hOr with hSL | hSR
    · exact Or.inl (hSepL p.1 hpB.1 q.1 hqB.1 hSL)
    · exact Or.inr (hSepR p.2 hpB.2 q.2 hqB.2 hSR)
  have hIntraPair : ∀ u < nG,
      (unpackPairsFO (rowsPacked.getD 0 u)).Pairwise
        (fun p q => sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) := by
    intro u hu
    have hNodup : (unpackPairsFO (rowsPacked.getD 0 u)).Nodup := (hSizes u hu).1
    have hNePair : (unpackPairsFO (rowsPacked.getD 0 u)).Pairwise (· ≠ ·) :=
      List.nodup_iff_pairwise_ne.mp hNodup
    have hDiag := (hAllUV u u (le_refl u) hu).2 rfl
    exact List.Pairwise.imp_of_mem (fun {p q} hp hq hne => hDiag p hp q hq hne) hNePair
  refine ⟨words, ?_, ?_, ?_⟩
  · intro u hu
    rcases hSizes u hu with ⟨_, hBnd, _⟩
    refine unionTerms_intra_sep ?_ ?_
    · intro p hp
      rcases hBnd p hp with ⟨ha, hb⟩
      exact prodPairWords_intra_sep hd (hIntraL p.1 ha) (hIntraR p.2 hb)
    · exact List.Pairwise.imp_of_mem
        (fun {p q} hp hq hpq => hPairToWordSep (hBnd p hp) (hBnd q hq) hpq)
        (hIntraPair u hu)
  · intro u hu
    rcases hSizes u hu with ⟨_, hBnd, hSzEq⟩
    have hPairSep := List.Pairwise.imp_of_mem
      (fun {p q} hp hq hpq => hPairToWordSep (hBnd p hp) (hBnd q hq) hpq)
      (hIntraPair u hu)
    dsimp only [words]
    rw [unionTerms_card (G := SimpleGraph.cycleGraph 7) hPairSep, hSzEq]
    congr 1
    apply List.map_congr_left
    intro p hp
    rcases hBnd p hp with ⟨ha, hb⟩
    dsimp only [F]
    rw [prodPairWords_card, hCardL p.1 ha, hCardR p.2 hb]
  · intro u hu v hv hSep
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hBndU := (hSizes u hu).2.1
      have hBndV := (hSizes v hv).2.1
      have hUP := (hAllUV u v (Nat.le_of_lt huv) hv).1 huv hSep
      exact unionTerms_cross_sep (fun p hp q hq =>
        hPairToWordSep (hBndU p hp) (hBndV q hq) (hUP p hp q hq))
    · unfold sepBit at hSep; simp at hSep
    · have hRev : sepBit sepGByA v u = true := hLowerSymm u hu v hvu hSep
      have hBndU := (hSizes u hu).2.1
      have hBndV := (hSizes v hv).2.1
      have hUP := (hAllUV v u (Nat.le_of_lt hvu) hu).1 hvu hRev
      intro f hf g hg
      exact (unionTerms_cross_sep
        (fun p hp q hq => hPairToWordSep (hBndV p hp) (hBndU q hq) (hUP p hp q hq))
        g hg f hf).symm

/-- Closed multi-shard product soundness theorem for shard-local `locSepR` tile certificates
(completely eliminating global `sepRPacked` and global `checkRPackedSound`). -/
theorem validShape_of_localShardedProduct {dL dR d nL nR nG : ℕ}
    {sizesL sizesR sizesG rowsPacked : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)}
    {sizeChunks symmBlocks : List (ℕ × ℕ)}
    {tileRects : List (ℕ × ℕ × ℕ × ℕ)}
    (hd : dL + dR = d)
    (hL : ValidShape dL nL sizesL sepLByA)
    (hR : ValidShape dR nR sizesR sepRByA)
    (hSzCov : checkRangeCovers nG 0 sizeChunks = true)
    (hSzBatch : checkProductSizesBatch nL nR nG sizesL sizesR sizesG rowsPacked sizeChunks = true)
    (hSymmCov : checkSymmBlocksCover nG symmBlocks = true)
    (hSymmBlocks : ∀ blk ∈ symmBlocks, FastSymmBlockOK nG sepGByA blk)
    (hTileCov : checkTileListCovers nG tileRects = true)
    (hTiles : ProductRowsBound nL nR nG rowsPacked →
      ∀ rect ∈ tileRects, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG rect) :
    ValidShape d nG sizesG sepGByA := by
  have hROkEmpty : RPackedSoundProp nR (@BST.empty ℕ) sepRByA := by
    intro b _
    rw [BST.getD_empty, decodeU16_zero]
    exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  exact validShape_of_fastShardedProduct hd hL hR hSzCov hSzBatch hROkEmpty
    hSymmCov hSymmBlocks hTileCov (fun hCtx => hTiles hCtx.2)

end

end TruthMines.ShannonCapacitySevenCycle
