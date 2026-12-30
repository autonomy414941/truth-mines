module

public import TruthMines.Results.EuclideanRamseySimplices.HarmonicCapBound
public import TruthMines.Results.EuclideanRamseySimplices.GolayChecker
public import TruthMines.Results.EuclideanRamseySimplices.LinkSphereE8

import TruthMines.Results.EuclideanRamseySimplices.GolayCert
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 196,560-Vertex Leech Minimal Shell on `S²³` and Recursive Cap Bounds (`k ∈ {5, 6}`)

Constructs the `196,560 = 97,152 + 1,104 + 98,304` minimal vectors of the Leech lattice `Λ₂₄`
normalized onto `S²³ ⊂ ℝ²⁴` (`leechSphere24D`) from the extended binary Golay code `𝒢₂₄`, proves
via the even rootless lattice subgroup `L₂₄ = √8 Λ₂₄ ⊂ ℤ²⁴` that distinct pairwise inner products
lie in `{-1, -1/2, -1/4, 0, 1/4, 1/2}`, and applies `HarmonicCapBound` to establish
`IsSphericalCliqueFreeCode m 196560 leechSphere24D A_m` for
`(m, A_m) ∈ {(4, 4977), (5, 8892)}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

noncomputable section

open scoped BigOperators
open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Geometry.EuclideanPeriodization

/-! ## Section 1: Golay Code `𝒢₂₄` Linearity, Weights, and Table Bridge Lemmas -/

@[inline] def bitInt (b : Bool) : ℤ := if b then 1 else 0

private theorem bitInt_sq (b : Bool) : (bitInt b) ^ 2 = bitInt b := by
  cases b <;> rfl

private theorem bitInt_nonneg (b : Bool) : 0 ≤ bitInt b := by
  cases b <;> norm_num [bitInt]

private theorem listLenNat_eq_L {α : Type} : ∀ (xs : List α) (acc : Nat),
    listLenNat xs acc = xs.length + acc
  | [], acc => by simp [listLenNat]
  | _ :: xs, acc => by
    simp only [listLenNat, nat_add_def, listLenNat_eq_L xs (acc + 1), List.length_cons]
    omega

private theorem listNthNat_eq_L {α : Type} : ∀ (xs : List α) (cur target : Nat),
    cur ≤ target → listNthNat xs cur target = xs[target - cur]?
  | [], _, _, _ => by simp [listNthNat]
  | x :: xs, cur, target, hle => by
    unfold listNthNat
    by_cases hct : cur = target
    · subst hct; simp
    · have hbeq : Nat.beq cur target = false := by
        rw [nat_beq_def, beq_eq_false_iff_ne]; exact hct
      have hlt : cur + 1 ≤ target := by omega
      have hsub : target - cur = (target - (cur + 1)) + 1 := by omega
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, nat_add_def, listNthNat_eq_L xs (cur + 1) target hlt,
        hsub, List.getElem?_cons_succ]

private theorem xorRows_zero : ∀ rows : List Nat, xorRows 0 rows = false
  | [] => rfl
  | _ :: rs => by simp [xorRows, xorRows_zero rs]

private theorem golayBit_zero (k : Nat) : golayBit 0 k = false :=
  xorRows_zero (golayColRows k)

private theorem xorRows_xor (m1 m2 : Nat) :
    ∀ rows : List Nat, xorRows (m1 ^^^ m2) rows = (xorRows m1 rows ^^ xorRows m2 rows)
  | [] => rfl
  | r :: rs => by
    simp only [xorRows, Nat.testBit_xor, xorRows_xor m1 m2 rs]
    cases m1.testBit r <;> cases m2.testBit r <;> cases xorRows m1 rs <;> cases xorRows m2 rs <;> rfl

private theorem golayBit_xor (m1 m2 k : Nat) :
    golayBit (m1 ^^^ m2) k = (golayBit m1 k ^^ golayBit m2 k) :=
  xorRows_xor m1 m2 (golayColRows k)

private theorem golayBit_testBit_lt_12 (msg : Nat) {k : Nat} (hk : k < 12) :
    golayBit msg k = msg.testBit k := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [golayBit, golayColRows, xorRows]

private theorem nat_eq_of_golayBit_eq {m1 m2 : Nat} (h1 : m1 < 4096) (h2 : m2 < 4096)
    (heq : ∀ k : Fin 24, golayBit m1 k.1 = golayBit m2 k.1) : m1 = m2 := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 12
  · have hk := heq ⟨r, by omega⟩
    rwa [golayBit_testBit_lt_12 m1 hr, golayBit_testBit_lt_12 m2 hr] at hk
  · have hp : 4096 = 2 ^ 12 := by norm_num
    have ha : m1 < 2 ^ r := lt_of_lt_of_le (hp ▸ h1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hb : m2 < 2 ^ r := lt_of_lt_of_le (hp ▸ h2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

private theorem checkAllTrue24_at {msg : Nat} :
    ∀ n : Nat, checkAllTrue24 msg n = true → ∀ k < n, golayBit msg k = true
  | 0, _, k, hk => by omega
  | n + 1, h, k, hk => by
    unfold checkAllTrue24 at h
    rw [Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact checkAllTrue24_at n h.2 k (by omega)

private theorem golayBit_4095 (k : Fin 24) : golayBit 4095 k.1 = true :=
  checkAllTrue24_at 24 golay_all_ones_4095_valid k.1 k.2

private theorem checkGolayRange_at :
    ∀ (cur n : Nat), checkGolayRange cur n = true →
      ∀ m, cur ≤ m → m < cur + n → isAllowedGolayWeight (golayWeight m) = true
  | _, 0, _, _, h1, h2 => by omega
  | cur, n + 1, h, m, h1, h2 => by
    unfold checkGolayRange at h
    rw [Bool.and_eq_true, nat_add_def] at h
    by_cases hcm : m = cur
    · subst hcm; exact h.1
    · exact checkGolayRange_at (cur + 1) n h.2 m (by omega) (by omega)

private theorem golayWeight_cases {msg : Nat} (h : msg < 4096) :
    golayWeight msg = 0 ∨ golayWeight msg = 8 ∨ golayWeight msg = 12 ∨
    golayWeight msg = 16 ∨ golayWeight msg = 24 := by
  have hall : isAllowedGolayWeight (golayWeight msg) = true := by
    by_cases h2 : msg < 2048
    · exact checkGolayRange_at 0 2048 golay_weights_0_2048_valid msg (Nat.zero_le _) h2
    · exact checkGolayRange_at 2048 2048 golay_weights_2048_4096_valid msg (by omega) (by omega)
  unfold isAllowedGolayWeight at hall
  simp only [Bool.or_eq_true, nat_beq_def, beq_iff_eq] at hall
  tauto

private theorem four_dvd_golayWeight {msg : Nat} (h : msg < 4096) :
    (4 : ℤ) ∣ (golayWeight msg : ℤ) := by
  rcases golayWeight_cases h with hw | hw | hw | hw | hw <;> rw [hw] <;> norm_num

private theorem golayWeight_ge_eight_of_ne_zero {msg : Nat} (h : msg < 4096) (hne : msg ≠ 0) :
    8 ≤ golayWeight msg := by
  rcases golayWeight_cases h with hw | hw | hw | hw | hw
  · exfalso
    apply hne
    refine nat_eq_of_golayBit_eq h (by omega) fun k => ?_
    rw [golayBit_zero]
    have hsum0 : countTruePrefix (golayBit msg) 24 = 0 := hw
    have hmono : ∀ n : Nat, k.1 < n → golayBit msg k.1 = true → 1 ≤ countTruePrefix (golayBit msg) n := by
      intro n hkn htrue
      induction n with
      | zero => omega
      | succ n' ih =>
        unfold countTruePrefix
        rw [nat_add_def]
        by_cases hkn' : k.1 = n'
        · subst hkn'; simp [htrue]
        · have := ih (by omega)
          omega
    by_contra htr
    rw [Bool.not_eq_false] at htr
    have := hmono 24 k.2 htr
    omega
  · omega
  · omega
  · omega
  · omega

private theorem countTruePrefix_eq_sum_bitInt (f : Nat → Bool) :
    ∀ n : Nat, (countTruePrefix f n : ℤ) = ∑ k ∈ Finset.range n, bitInt (f k)
  | 0 => by simp [countTruePrefix]
  | n + 1 => by
    rw [Finset.sum_range_succ]
    unfold countTruePrefix
    rw [nat_add_def, Nat.cast_add, countTruePrefix_eq_sum_bitInt f n]
    cases f n <;> simp [bitInt]

private theorem sum_fin24_bitInt_golay (msg : Nat) :
    (∑ k : Fin 24, bitInt (golayBit msg k.1)) = (golayWeight msg : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => bitInt (golayBit msg k)) 24]
  exact (countTruePrefix_eq_sum_bitInt (golayBit msg) 24).symm

/-! ### Lookup Soundness for `octadMsgGet` (`759` octads) and `pair24Get` (`276` pairs) -/

private theorem checkStrictIncLt_at {ub : Nat} :
    ∀ (prev : Nat) (xs : List Nat),
      checkStrictIncLt ub prev xs = true →
      ∀ (k : Nat) (hk : k < xs.length),
        prev < xs[k]'hk ∧ xs[k]'hk < ub ∧
        ∀ (j : Nat) (hj : j < xs.length), k < j → xs[k]'hk < xs[j]'hj
  | _, [], _, k, hk => by simp at hk
  | prev, x :: xs, h, 0, _ => by
    unfold checkStrictIncLt at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    refine ⟨h.1.1, h.1.2, fun j hj h0j => ?_⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
    have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
    exact (checkStrictIncLt_at x xs h.2 j' hj').1
  | prev, x :: xs, h, k + 1, hk => by
    unfold checkStrictIncLt at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    have ih := checkStrictIncLt_at x xs h.2 k hk'
    refine ⟨lt_trans h.1.1 ih.1, ih.2.1, fun j hj hkj => ?_⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
    have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
    exact ih.2.2 j' hj' (by omega)

private theorem checkAllOctads_at :
    ∀ (xs : List Nat), checkAllOctads xs = true →
      ∀ (k : Nat) (hk : k < xs.length), golayWeight (xs[k]'hk) = 8
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => by
    unfold checkAllOctads at h
    simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq] at h
    exact h.1
  | _ :: xs, h, k + 1, hk => by
    unfold checkAllOctads at h
    simp only [Bool.and_eq_true] at h
    exact checkAllOctads_at xs h.2 k (Nat.lt_of_succ_lt_succ hk)

private theorem octadMsgGet_props :
    (∀ i < 759, octadMsgGet i < 4096 ∧ golayWeight (octadMsgGet i) = 8) ∧
    (∀ i < 759, ∀ j < 759, octadMsgGet i = octadMsgGet j → i = j) := by
  have h := golay_octads_759_valid
  unfold checkOctadTable759 at h
  simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq, listLenNat_eq_L, Nat.add_zero] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hinc⟩, hoct⟩
  have hlen : octadMsgs759.length = 759 := by unfold octadMsgs759; simp [h0, h1, h2, h3]
  have hget : ∀ (i : Nat) (hi : i < 759), octadMsgGet i = octadMsgs759[i]'(by rw [hlen]; exact hi) := by
    intro i hi
    have hlt : i < octadMsgs759.length := by rw [hlen]; exact hi
    unfold octadMsgGet
    have hq : (if Nat.blt i 380 then
                 if Nat.blt i 190 then listNthNat octadQ0 0 i else listNthNat octadQ1 190 i
               else
                 if Nat.blt i 570 then listNthNat octadQ2 380 i else listNthNat octadQ3 570 i) =
              octadMsgs759[i]? := by
      unfold octadMsgs759
      by_cases ha : i < 380
      · have hba : Nat.blt i 380 = true := Nat.blt_eq.mpr ha
        by_cases hb : i < 190
        · have hbb : Nat.blt i 190 = true := Nat.blt_eq.mpr hb
          simp only [hba, hbb, ↓reduceIte, listNthNat_eq_L octadQ0 0 i (Nat.zero_le _), Nat.sub_zero,
            List.append_assoc]
          rw [List.getElem?_append_left (by omega)]
        · have hbb : Nat.blt i 190 = false := Bool.eq_false_iff.mpr (fun x => hb (Nat.blt_eq.mp x))
          simp only [hba, hbb, ↓reduceIte, Bool.false_eq_true, listNthNat_eq_L octadQ1 190 i (by omega),
            List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), h0]
      · have hba : Nat.blt i 380 = false := Bool.eq_false_iff.mpr (fun x => ha (Nat.blt_eq.mp x))
        by_cases hc : i < 570
        · have hbc : Nat.blt i 570 = true := Nat.blt_eq.mpr hc
          simp only [hba, hbc, ↓reduceIte, Bool.false_eq_true, listNthNat_eq_L octadQ2 380 i (by omega),
            List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega), h0, h1]
          have hidx : i - 380 = i - 190 - 190 := by omega
          rw [hidx]
        · have hbc : Nat.blt i 570 = false := Bool.eq_false_iff.mpr (fun x => hc (Nat.blt_eq.mp x))
          simp only [hba, hbc, ↓reduceIte, Bool.false_eq_true, listNthNat_eq_L octadQ3 570 i (by omega),
            List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_right (by omega), h0, h1, h2]
          have hidx : i - 570 = i - 190 - 190 - 190 := by omega
          rw [hidx]
    dsimp only
    rw [hq, List.getElem?_eq_getElem hlt]
  cases hm_list : octadMsgs759 with
  | nil => rw [hm_list] at hlen; simp at hlen
  | cons x0 xs =>
    rw [hm_list] at hinc
    simp only [Bool.and_eq_true, Nat.blt_eq] at hinc
    have hlt_all : ∀ k (hk : k < octadMsgs759.length), octadMsgs759[k]'hk < 4096 := by
      intro k hk
      cases k with
      | zero => simpa [hm_list] using hinc.1
      | succ k' =>
        have hk' : k' < xs.length := by rw [hm_list] at hk; exact Nat.lt_of_succ_lt_succ hk
        have := (checkStrictIncLt_at x0 xs hinc.2 k' hk').2.1
        simpa [hm_list] using this
    have hmono : ∀ a b (ha : a < octadMsgs759.length) (hb : b < octadMsgs759.length),
        a < b → octadMsgs759[a]'ha < octadMsgs759[b]'hb := by
      intro a b ha hb hab
      cases a with
      | zero =>
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0) with ⟨b', rfl⟩
        have hb' : b' < xs.length := by rw [hm_list] at hb; exact Nat.lt_of_succ_lt_succ hb
        have := (checkStrictIncLt_at x0 xs hinc.2 b' hb').1
        simpa [hm_list] using this
      | succ a' =>
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0) with ⟨b', rfl⟩
        have ha' : a' < xs.length := by rw [hm_list] at ha; exact Nat.lt_of_succ_lt_succ ha
        have hb' : b' < xs.length := by rw [hm_list] at hb; exact Nat.lt_of_succ_lt_succ hb
        have := (checkStrictIncLt_at x0 xs hinc.2 a' ha').2.2 b' hb' (by omega)
        simpa [hm_list] using this
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · have hlt : i < octadMsgs759.length := by rw [hlen]; exact hi
      rw [hget i hi]
      exact ⟨hlt_all i hlt, checkAllOctads_at octadMsgs759 hoct i hlt⟩
    · have hlt_i : i < octadMsgs759.length := by rw [hlen]; exact hi
      have hlt_j : j < octadMsgs759.length := by rw [hlen]; exact hj
      rw [hget i hi, hget j hj] at hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (hmono i j hlt_i hlt_j hlt).ne
      · rfl
      · exact absurd hij.symm (hmono j i hlt_j hlt_i hgt).ne

private theorem checkPairsAux_at :
    ∀ (prevCode : Nat) (ps : List (Nat × Nat)),
      checkPairsAux prevCode ps = true →
      ∀ (k : Nat) (hk : k < ps.length),
        (ps[k]'hk).1 < (ps[k]'hk).2 ∧ (ps[k]'hk).2 < 24 ∧
        prevCode < 24 * (ps[k]'hk).1 + (ps[k]'hk).2 ∧
        ∀ (j : Nat) (hj : j < ps.length), k < j →
          24 * (ps[k]'hk).1 + (ps[k]'hk).2 < 24 * (ps[j]'hj).1 + (ps[j]'hj).2
  | _, [], _, k, hk => by simp at hk
  | prevCode, (a, b) :: rest, h, 0, _ => by
    unfold checkPairsAux at h
    simp only [Bool.and_eq_true, Nat.blt_eq, nat_add_def, nat_mul_def] at h
    refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun j hj h0j => ?_⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
    have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
    exact (checkPairsAux_at (24 * a + b) rest h.2 j' hj').2.2.1
  | prevCode, (a, b) :: rest, h, k + 1, hk => by
    unfold checkPairsAux at h
    simp only [Bool.and_eq_true, Nat.blt_eq, nat_add_def, nat_mul_def] at h
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    have ih := checkPairsAux_at (24 * a + b) rest h.2 k hk'
    refine ⟨ih.1, ih.2.1, lt_trans h.1.2 ih.2.2.1, fun j hj hkj => ?_⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
    have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
    exact ih.2.2.2 j' hj' (by omega)

private theorem pair24Get_props :
    (∀ i < 276, (pair24Get i).1 < (pair24Get i).2 ∧ (pair24Get i).2 < 24) ∧
    (∀ i < 276, ∀ j < 276, pair24Get i = pair24Get j → i = j) := by
  have h := golay_pairs_276_valid
  unfold checkPairsTable276 at h
  simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq, listLenNat_eq_L, Nat.add_zero] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hp⟩
  have hlen : pairs24List276.length = 276 := by unfold pairs24List276; simp [h0, h1, h2, h3]
  have hget : ∀ (i : Nat) (hi : i < 276), pair24Get i = pairs24List276[i]'(by rw [hlen]; exact hi) := by
    intro i hi
    have hlt : i < pairs24List276.length := by rw [hlen]; exact hi
    unfold pair24Get
    have hq : (if Nat.blt i 138 then
                 if Nat.blt i 69 then listNthNat pair24Q0 0 i else listNthNat pair24Q1 69 i
               else
                 if Nat.blt i 207 then listNthNat pair24Q2 138 i else listNthNat pair24Q3 207 i) =
              pairs24List276[i]? := by
      unfold pairs24List276
      by_cases ha : i < 138
      · have hba : Nat.blt i 138 = true := Nat.blt_eq.mpr ha
        by_cases hb : i < 69
        · have hbb : Nat.blt i 69 = true := Nat.blt_eq.mpr hb
          simp only [hba, hbb, ↓reduceIte, listNthNat_eq_L pair24Q0 0 i (Nat.zero_le _), Nat.sub_zero,
            List.append_assoc]
          rw [List.getElem?_append_left (by omega)]
        · have hbb : Nat.blt i 69 = false := Bool.eq_false_iff.mpr (fun x => hb (Nat.blt_eq.mp x))
          simp only [hba, hbb, ↓reduceIte, Bool.false_eq_true, listNthNat_eq_L pair24Q1 69 i (by omega),
            List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), h0]
      · have hba : Nat.blt i 138 = false := Bool.eq_false_iff.mpr (fun x => ha (Nat.blt_eq.mp x))
        by_cases hc : i < 207
        · have hbc : Nat.blt i 207 = true := Nat.blt_eq.mpr hc
          simp only [hba, hbc, ↓reduceIte, Bool.false_eq_true, listNthNat_eq_L pair24Q2 138 i (by omega),
            List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega), h0, h1]
          have hidx : i - 138 = i - 69 - 69 := by omega
          rw [hidx]
        · have hbc : Nat.blt i 207 = false := Bool.eq_false_iff.mpr (fun x => hc (Nat.blt_eq.mp x))
          simp only [hba, hbc, ↓reduceIte, Bool.false_eq_true, listNthNat_eq_L pair24Q3 207 i (by omega),
            List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_right (by omega), h0, h1, h2]
          have hidx : i - 207 = i - 69 - 69 - 69 := by omega
          rw [hidx]
    dsimp only
    rw [hq, List.getElem?_eq_getElem hlt]
  cases hp_list : pairs24List276 with
  | nil => rw [hp_list] at hlen; simp at hlen
  | cons p0 rest =>
    rcases p0 with ⟨a0, b0⟩
    rw [hp_list] at hp
    simp only [Bool.and_eq_true, Nat.blt_eq, nat_add_def, nat_mul_def] at hp
    have hbounds : ∀ k (hk : k < pairs24List276.length),
        (pairs24List276[k]'hk).1 < (pairs24List276[k]'hk).2 ∧ (pairs24List276[k]'hk).2 < 24 := by
      intro k hk
      cases k with
      | zero => simpa [hp_list] using ⟨hp.1.1, hp.1.2⟩
      | succ k' =>
        have hk' : k' < rest.length := by rw [hp_list] at hk; exact Nat.lt_of_succ_lt_succ hk
        have := checkPairsAux_at (24 * a0 + b0) rest hp.2 k' hk'
        simpa [hp_list] using ⟨this.1, this.2.1⟩
    have hcode_mono : ∀ u v (hu : u < pairs24List276.length) (hv : v < pairs24List276.length),
        u < v →
        24 * (pairs24List276[u]'hu).1 + (pairs24List276[u]'hu).2 <
        24 * (pairs24List276[v]'hv).1 + (pairs24List276[v]'hv).2 := by
      intro u v hu hv huv
      cases u with
      | zero =>
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0) with ⟨v', rfl⟩
        have hv' : v' < rest.length := by rw [hp_list] at hv; exact Nat.lt_of_succ_lt_succ hv
        have := (checkPairsAux_at (24 * a0 + b0) rest hp.2 v' hv').2.2.1
        simpa [hp_list] using this
      | succ u' =>
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0) with ⟨v', rfl⟩
        have hu' : u' < rest.length := by rw [hp_list] at hu; exact Nat.lt_of_succ_lt_succ hu
        have hv' : v' < rest.length := by rw [hp_list] at hv; exact Nat.lt_of_succ_lt_succ hv
        have := (checkPairsAux_at (24 * a0 + b0) rest hp.2 u' hu').2.2.2 v' hv' (by omega)
        simpa [hp_list] using this
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · have hlt : i < pairs24List276.length := by rw [hlen]; exact hi
      rw [hget i hi]
      exact hbounds i hlt
    · have hlt_i : i < pairs24List276.length := by rw [hlen]; exact hi
      have hlt_j : j < pairs24List276.length := by rw [hlen]; exact hj
      rw [hget i hi, hget j hj] at hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hm := hcode_mono i j hlt_i hlt_j hlt
        rw [hij] at hm; exact absurd hm (lt_irrefl _)
      · rfl
      · have hm := hcode_mono j i hlt_j hlt_i hgt
        rw [hij] at hm; exact absurd hm (lt_irrefl _)

/-! ## Section 2: Integral Leech Lattice Subgroup `L₂₄ = √8 Λ₂₄ ⊂ ℤ²⁴` -/

/-- The integral Leech lattice `L₂₄ = √8 Λ₂₄ ⊂ ℤ²⁴`: integer vectors congruent mod `4` to
`m + 2 c` (`c ∈ 𝒢₂₄`, `m ∈ {0, 1}`) with coordinate sum congruent to `4 m` mod `8`. -/
def InLeechIntLattice (u : Fin 24 → ℤ) : Prop :=
  ∃ (msg : ℕ), msg < 4096 ∧
    ∃ (m : ℕ), (m = 0 ∨ m = 1) ∧
      (∀ k : Fin 24, (4 : ℤ) ∣ u k - ((m : ℤ) + 2 * bitInt (golayBit msg k.1))) ∧
      (8 : ℤ) ∣ (∑ k : Fin 24, u k) - 4 * (m : ℤ)

private theorem leech_neg {u : Fin 24 → ℤ} (hu : InLeechIntLattice u) :
    InLeechIntLattice (fun k => -u k) := by
  rcases hu with ⟨msg, hmsg, m, hm, hmod4, hsum8⟩
  have h2_12 : (4096 : ℕ) = 2 ^ 12 := by norm_num
  rcases hm with rfl | rfl
  · refine ⟨msg, hmsg, 0, Or.inl rfl, fun k => ?_, ?_⟩
    · have hk := hmod4 k
      dsimp only; push_cast
      have hlin : -u k - ((0 : ℤ) + 2 * bitInt (golayBit msg k.1)) =
          -(u k - ((0 : ℤ) + 2 * bitInt (golayBit msg k.1))) -
          4 * bitInt (golayBit msg k.1) := by ring
      rw [hlin]
      exact dvd_sub (dvd_neg.mpr hk) ⟨bitInt (golayBit msg k.1), by ring⟩
    · simp only [Nat.cast_zero, mul_zero, sub_zero, Finset.sum_neg_distrib] at hsum8 ⊢
      exact dvd_neg.mpr hsum8
  · refine ⟨msg ^^^ 4095, h2_12 ▸ Nat.xor_lt_two_pow (h2_12 ▸ hmsg) (by norm_num),
      1, Or.inr rfl, fun k => ?_, ?_⟩
    · have hk := hmod4 k
      dsimp only; push_cast
      rw [golayBit_xor, golayBit_4095 k]
      have hbit : (4 : ℤ) ∣ -((1 : ℤ) + 2 * bitInt (golayBit msg k.1)) -
          ((1 : ℤ) + 2 * bitInt (golayBit msg k.1 ^^ true)) := by
        cases golayBit msg k.1 <;> norm_num [bitInt]
      have hlin : -u k - ((1 : ℤ) + 2 * bitInt (golayBit msg k.1 ^^ true)) =
          -(u k - ((1 : ℤ) + 2 * bitInt (golayBit msg k.1))) +
          (-((1 : ℤ) + 2 * bitInt (golayBit msg k.1)) -
            ((1 : ℤ) + 2 * bitInt (golayBit msg k.1 ^^ true))) := by ring
      rw [hlin]
      exact dvd_add (dvd_neg.mpr hk) hbit
    · simp only [Nat.cast_one, mul_one, Finset.sum_neg_distrib] at hsum8 ⊢
      have hlin : -(∑ x : Fin 24, u x) - 4 = -((∑ x : Fin 24, u x) - 4) - 8 := by ring
      rw [hlin]
      exact dvd_sub (dvd_neg.mpr hsum8) ⟨1, by ring⟩

private theorem leech_add {u v : Fin 24 → ℤ}
    (hu : InLeechIntLattice u) (hv : InLeechIntLattice v) :
    InLeechIntLattice (fun k => u k + v k) := by
  rcases hu with ⟨msg1, hmsg1, m1, hm1, hmod1, hsum1⟩
  rcases hv with ⟨msg2, hmsg2, m2, hm2, hmod2, hsum2⟩
  have h2_12 : (4096 : ℕ) = 2 ^ 12 := by norm_num
  have hxor12 : msg1 ^^^ msg2 < 4096 :=
    h2_12 ▸ Nat.xor_lt_two_pow (h2_12 ▸ hmsg1) (h2_12 ▸ hmsg2)
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
  · refine ⟨msg1 ^^^ msg2, hxor12, 0, Or.inl rfl, fun k => ?_, ?_⟩
    · dsimp only; push_cast
      rw [golayBit_xor]
      have hbit : (4 : ℤ) ∣ 2 * bitInt (golayBit msg1 k.1) + 2 * bitInt (golayBit msg2 k.1) -
          2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1) := by
        cases golayBit msg1 k.1 <;> cases golayBit msg2 k.1 <;> norm_num [bitInt]
      have hlin : (u k + v k) - (0 + 2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1)) =
          (u k - (0 + 2 * bitInt (golayBit msg1 k.1))) +
          (v k - (0 + 2 * bitInt (golayBit msg2 k.1))) +
          (2 * bitInt (golayBit msg1 k.1) + 2 * bitInt (golayBit msg2 k.1) -
            2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1)) := by ring
      rw [hlin]
      exact dvd_add (dvd_add (hmod1 k) (hmod2 k)) hbit
    · simp only [Nat.cast_zero, mul_zero, sub_zero, Finset.sum_add_distrib] at hsum1 hsum2 ⊢
      exact dvd_add hsum1 hsum2
  · refine ⟨msg1 ^^^ msg2, hxor12, 1, Or.inr rfl, fun k => ?_, ?_⟩
    · dsimp only; push_cast
      rw [golayBit_xor]
      have hbit : (4 : ℤ) ∣ 2 * bitInt (golayBit msg1 k.1) + 2 * bitInt (golayBit msg2 k.1) -
          2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1) := by
        cases golayBit msg1 k.1 <;> cases golayBit msg2 k.1 <;> norm_num [bitInt]
      have hlin : (u k + v k) - (1 + 2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1)) =
          (u k - (0 + 2 * bitInt (golayBit msg1 k.1))) +
          (v k - (1 + 2 * bitInt (golayBit msg2 k.1))) +
          (2 * bitInt (golayBit msg1 k.1) + 2 * bitInt (golayBit msg2 k.1) -
            2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1)) := by ring
      rw [hlin]
      exact dvd_add (dvd_add (hmod1 k) (hmod2 k)) hbit
    · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero,
        Finset.sum_add_distrib] at hsum1 hsum2 ⊢
      have hlin : (∑ x : Fin 24, u x + ∑ x : Fin 24, v x) - 4 =
          (∑ x : Fin 24, u x) + ((∑ x : Fin 24, v x) - 4) := by ring
      rw [hlin]; exact dvd_add hsum1 hsum2
  · refine ⟨msg1 ^^^ msg2, hxor12, 1, Or.inr rfl, fun k => ?_, ?_⟩
    · dsimp only; push_cast
      rw [golayBit_xor]
      have hbit : (4 : ℤ) ∣ 2 * bitInt (golayBit msg1 k.1) + 2 * bitInt (golayBit msg2 k.1) -
          2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1) := by
        cases golayBit msg1 k.1 <;> cases golayBit msg2 k.1 <;> norm_num [bitInt]
      have hlin : (u k + v k) - (1 + 2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1)) =
          (u k - (1 + 2 * bitInt (golayBit msg1 k.1))) +
          (v k - (0 + 2 * bitInt (golayBit msg2 k.1))) +
          (2 * bitInt (golayBit msg1 k.1) + 2 * bitInt (golayBit msg2 k.1) -
            2 * bitInt (golayBit msg1 k.1 ^^ golayBit msg2 k.1)) := by ring
      rw [hlin]
      exact dvd_add (dvd_add (hmod1 k) (hmod2 k)) hbit
    · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero,
        Finset.sum_add_distrib] at hsum1 hsum2 ⊢
      have hlin : (∑ x : Fin 24, u x + ∑ x : Fin 24, v x) - 4 =
          ((∑ x : Fin 24, u x) - 4) + (∑ x : Fin 24, v x) := by ring
      rw [hlin]; exact dvd_add hsum1 hsum2
  · refine ⟨(msg1 ^^^ msg2) ^^^ 4095,
      h2_12 ▸ Nat.xor_lt_two_pow (h2_12 ▸ hxor12) (by norm_num),
      0, Or.inl rfl, fun k => ?_, ?_⟩
    · dsimp only; push_cast
      rw [golayBit_xor, golayBit_xor, golayBit_4095 k]
      have hbit : (4 : ℤ) ∣ 2 + 2 * bitInt (golayBit msg1 k.1) + 2 * bitInt (golayBit msg2 k.1) -
          2 * bitInt ((golayBit msg1 k.1 ^^ golayBit msg2 k.1) ^^ true) := by
        cases golayBit msg1 k.1 <;> cases golayBit msg2 k.1 <;> norm_num [bitInt]
      have hlin : (u k + v k) -
          (0 + 2 * bitInt ((golayBit msg1 k.1 ^^ golayBit msg2 k.1) ^^ true)) =
          (u k - (1 + 2 * bitInt (golayBit msg1 k.1))) +
          (v k - (1 + 2 * bitInt (golayBit msg2 k.1))) +
          (2 + 2 * bitInt (golayBit msg1 k.1) + 2 * bitInt (golayBit msg2 k.1) -
            2 * bitInt ((golayBit msg1 k.1 ^^ golayBit msg2 k.1) ^^ true)) := by ring
      rw [hlin]
      exact dvd_add (dvd_add (hmod1 k) (hmod2 k)) hbit
    · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero,
        Finset.sum_add_distrib] at hsum1 hsum2 ⊢
      have hlin : ∑ x : Fin 24, u x + ∑ x : Fin 24, v x =
          ((∑ x : Fin 24, u x) - 4) + ((∑ x : Fin 24, v x) - 4) + 8 := by ring
      rw [hlin]; exact dvd_add (dvd_add hsum1 hsum2) ⟨1, by ring⟩

private theorem leech_sub {u v : Fin 24 → ℤ}
    (hu : InLeechIntLattice u) (hv : InLeechIntLattice v) :
    InLeechIntLattice (fun k => u k - v k) := by
  have heq : (fun k : Fin 24 => u k - v k) = fun k => u k + (-v k) := by ext; ring
  rw [heq]
  exact leech_add hu (leech_neg hv)

private theorem sixteen_dvd_and_min_norm {u : Fin 24 → ℤ} (hu : InLeechIntLattice u) :
    ((16 : ℤ) ∣ ∑ k : Fin 24, (u k) ^ 2) ∧
    ((∃ k : Fin 24, u k ≠ 0) → 32 ≤ ∑ k : Fin 24, (u k) ^ 2) := by
  rcases hu with ⟨msg, hmsg, m, hm, hmod4, hsum8⟩
  choose a ha using hmod4
  have hu_eq : ∀ k : Fin 24, u k = (m : ℤ) + 2 * bitInt (golayBit msg k.1) + 4 * a k := by
    intro k; linarith [ha k]
  rcases four_dvd_golayWeight hmsg with ⟨w, hw⟩
  have hdiv16 : (16 : ℤ) ∣ ∑ k : Fin 24, (u k) ^ 2 := by
    rcases hm with rfl | rfl
    · have hterm : ∀ k : Fin 24, (u k) ^ 2 =
          4 * bitInt (golayBit msg k.1) +
          16 * (bitInt (golayBit msg k.1) * a k + (a k) ^ 2) := by
        intro k
        rw [hu_eq k]
        simp only [Nat.cast_zero, zero_add]
        have hbsq := bitInt_sq (golayBit msg k.1)
        linear_combination 4 * hbsq
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin24_bitInt_golay, hw]
      refine ⟨w + ∑ k : Fin 24, (bitInt (golayBit msg k.1) * a k + (a k) ^ 2), ?_⟩
      ring
    · simp only [Nat.cast_one, mul_one] at hsum8
      have hsum_u : (∑ k : Fin 24, u k) - 4 = 20 + 8 * w + 4 * (∑ k : Fin 24, a k) := by
        simp_rw [hu_eq, Nat.cast_one, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_fin24_bitInt_golay, hw]
        simp [Finset.sum_const]
        ring
      rw [hsum_u] at hsum8
      rcases hsum8 with ⟨q, hq⟩
      have ha_odd : ∑ k : Fin 24, a k = 2 * q - 2 * w - 5 := by omega
      have hterm : ∀ k : Fin 24, (u k) ^ 2 =
          1 + 8 * bitInt (golayBit msg k.1) + 8 * a k +
          16 * (bitInt (golayBit msg k.1) * a k + (a k) ^ 2) := by
        intro k
        rw [hu_eq k]
        simp only [Nat.cast_one]
        have hbsq := bitInt_sq (golayBit msg k.1)
        linear_combination 4 * hbsq
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin24_bitInt_golay, hw, ha_odd]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine ⟨w + q - 1 + ∑ k : Fin 24, (bitInt (golayBit msg k.1) * a k + (a k) ^ 2), ?_⟩
      ring
  refine ⟨hdiv16, fun ⟨k0, hk0⟩ => ?_⟩
  rcases hdiv16 with ⟨t, ht⟩
  have hpos : 0 < ∑ k : Fin 24, (u k) ^ 2 := by
    have hk0_pos : 0 < (u k0) ^ 2 := sq_pos_of_ne_zero hk0
    have hnn : ∀ k ∈ (Finset.univ.erase k0), 0 ≤ (u k) ^ 2 := fun _ _ => sq_nonneg _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    linarith [Finset.sum_nonneg hnn]
  have ht_ge1 : 1 ≤ t := by linarith
  by_cases ht2 : 2 ≤ t
  · linarith
  · have ht1 : t = 1 := by omega
    exfalso
    have h16 : (∑ k : Fin 24, (u k) ^ 2) = 16 := by linarith
    rcases hm with rfl | rfl
    · by_cases hmsg0 : msg = 0
      · subst hmsg0
        have hu4 : ∀ k : Fin 24, u k = 4 * a k := by
          intro k; simpa [golayBit_zero, bitInt] using hu_eq k
        have hsq_a : (∑ k : Fin 24, (a k) ^ 2) = 1 := by
          have : (∑ k : Fin 24, (u k) ^ 2) = 16 * (∑ k : Fin 24, (a k) ^ 2) := by
            simp_rw [hu4]
            have : ∀ k : Fin 24, (4 * a k) ^ 2 = 16 * (a k) ^ 2 := fun _ => by ring
            simp_rw [this, ← Finset.mul_sum]
          linarith
        have heven_a : (2 : ℤ) ∣ ∑ k : Fin 24, a k := by
          have hsum0 : (∑ k : Fin 24, u k) - 4 * ((0 : ℕ) : ℤ) = 4 * (∑ k : Fin 24, a k) := by
            simp_rw [hu4, ← Finset.mul_sum]
            ring
          rw [hsum0] at hsum8
          rcases hsum8 with ⟨r, hr⟩
          exact ⟨r, by linarith⟩
        have hdiff_even : (2 : ℤ) ∣ ∑ k : Fin 24, ((a k) ^ 2 - a k) := by
          refine Finset.dvd_sum fun k _ => ?_
          rcases Int.even_or_odd (a k) with ⟨c, hc⟩ | ⟨c, hc⟩
          · refine ⟨2 * c ^ 2 - c, ?_⟩; rw [hc]; ring
          · refine ⟨2 * c ^ 2 + c, ?_⟩; rw [hc]; ring
        have hsq_even : (2 : ℤ) ∣ ∑ k : Fin 24, (a k) ^ 2 := by
          have : (∑ k : Fin 24, (a k) ^ 2) =
              (∑ k : Fin 24, ((a k) ^ 2 - a k)) + (∑ k : Fin 24, a k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [this]
          exact dvd_add hdiff_even heven_a
        rw [hsq_a] at hsq_even
        norm_num at hsq_even
      · have hwt8 : 8 ≤ golayWeight msg := golayWeight_ge_eight_of_ne_zero hmsg hmsg0
        have hpt : ∀ k : Fin 24, 4 * bitInt (golayBit msg k.1) ≤ (u k) ^ 2 := by
          intro k
          rw [hu_eq k]
          cases golayBit msg k.1
          · dsimp [bitInt]; linarith [sq_nonneg ((0 : ℤ) + 2 * 0 + 4 * a k)]
          · dsimp [bitInt]
            have : 1 ≤ (1 + 2 * a k) ^ 2 := by
              have hne1 : 1 + 2 * a k ≠ 0 := by omega
              exact sq_pos_of_ne_zero hne1
            nlinarith
        have hge32 : 32 ≤ ∑ k : Fin 24, (u k) ^ 2 := by
          calc (32 : ℤ) ≤ 4 * (golayWeight msg : ℤ) := by omega
            _ = ∑ k : Fin 24, 4 * bitInt (golayBit msg k.1) := by
                rw [← Finset.mul_sum, sum_fin24_bitInt_golay]
            _ ≤ ∑ k : Fin 24, (u k) ^ 2 := Finset.sum_le_sum fun k _ => hpt k
        linarith
    · have hpt : ∀ k : Fin 24, 1 ≤ (u k) ^ 2 := by
        intro k
        rw [hu_eq k]
        simp only [Nat.cast_one]
        have hodd : (1 : ℤ) + 2 * bitInt (golayBit msg k.1) + 4 * a k ≠ 0 := by
          cases golayBit msg k.1 <;> simp [bitInt] <;> omega
        have hp : 0 < ((1 : ℤ) + 2 * bitInt (golayBit msg k.1) + 4 * a k) ^ 2 :=
          sq_pos_of_ne_zero hodd
        omega
      have hge24 : 24 ≤ ∑ k : Fin 24, (u k) ^ 2 := by
        calc (24 : ℤ) = ∑ _k : Fin 24, (1 : ℤ) := by simp
          _ ≤ ∑ k : Fin 24, (u k) ^ 2 := Finset.sum_le_sum fun k _ => hpt k
      linarith

/-! ## Section 3: Explicit 196,560-Vector Leech Minimal Shell (`97,152 + 1,104 + 98,304`) -/

def leechShapeAVec (m : ℕ) (k : Fin 24) : ℤ :=
  let msg := octadMsgGet (m / 128)
  let sm := m % 128
  let rk := countTruePrefix (golayBit msg) k.1
  if golayBit msg k.1 then
    if hr : rk < 8 then 2 * signInt (e8HalfSpinBit sm ⟨rk, hr⟩) else 0
  else 0

def leechShapeBVec (m : ℕ) (k : Fin 24) : ℤ :=
  let p := pair24Get (m / 4)
  let s1 := signInt ((m % 4).testBit 0)
  let s2 := signInt ((m % 4).testBit 1)
  4 * ((if k.1 = p.1 then s1 else 0) + (if k.1 = p.2 then s2 else 0))

def leechShapeCVec (m : ℕ) (k : Fin 24) : ℤ :=
  let msg := m / 24
  let j := m % 24
  let base : ℤ := if golayBit msg k.1 then -1 else 1
  if k.1 = j then -3 * base else base

/-- The `196,560` minimal vectors of `L₂₄ = √8 Λ₂₄` in `ℤ²⁴` of Euclidean squared norm `32`:
* `0 .. 97,151` (`97,152 = 759 × 128`): Shape A (`(±2)⁸ 0¹⁶` on octads with even `-2` count),
* `97,152 .. 98,255` (`1,104 = 276 × 4`): Shape B (`(±4)² 0²²`),
* `98,256 .. 196,559` (`98,304 = 4,096 × 24`): Shape C (`(∓3)¹ (±1)²³` over `𝒢₂₄`). -/
def leechIntVec (i : Fin 196560) (k : Fin 24) : ℤ :=
  if i.1 < 97152 then leechShapeAVec i.1 k
  else if i.1 < 98256 then leechShapeBVec (i.1 - 97152) k
  else leechShapeCVec (i.1 - 98256) k

/-- The `196,560` unit vectors of the Leech minimal shell on `S²³ ⊂ ℝ²⁴`. -/
def leechSphere24D (i : Fin 196560) : Space 24 :=
  WithLp.toLp 2 (fun k : Fin 24 => (leechIntVec i k : ℝ) / Real.sqrt 32)

def leechNonEdges : List ℝ := [-1, -1 / 2, -1 / 4, 0, 1 / 4]

/-! ### Prefix-Rank Lemmas and Properties of Shapes A, B, C -/

private theorem countTruePrefix_mono (f : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    countTruePrefix f a ≤ countTruePrefix f b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b' ih =>
    by_cases hab : a = b' + 1
    · subst hab; exact le_rfl
    · have hle := ih (by omega)
      have hstep : countTruePrefix f (b' + 1) = countTruePrefix f b' + (if f b' then 1 else 0) := by
        simp only [countTruePrefix, nat_add_def]
      omega

private theorem countTruePrefix_lt_of_true (f : Nat → Bool) {k n : Nat}
    (hkn : k < n) (ht : f k = true) :
    countTruePrefix f k < countTruePrefix f n := by
  have h1 : countTruePrefix f (k + 1) = countTruePrefix f k + 1 := by
    simp only [countTruePrefix, nat_add_def, ht, ↓reduceIte]
  have h2 := countTruePrefix_mono f (by omega : k + 1 ≤ n)
  omega

private theorem sum_range_countTruePrefix {α : Type*} [AddCommMonoid α]
    (f : Nat → Bool) (g : Nat → α) :
    ∀ n : Nat,
      (∑ k ∈ Finset.range n, if f k then g (countTruePrefix f k) else 0) =
        ∑ r ∈ Finset.range (countTruePrefix f n), g r
  | 0 => by simp [countTruePrefix]
  | n + 1 => by
    rw [Finset.sum_range_succ]
    simp only [countTruePrefix, nat_add_def]
    cases hfn : f n
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero,
        sum_range_countTruePrefix f g n]
    · simp only [↓reduceIte, Finset.sum_range_succ, sum_range_countTruePrefix f g n]

private theorem exists_countTruePrefix_eq (f : Nat → Bool) :
    ∀ (n r : Nat), r < countTruePrefix f n →
      ∃ k < n, f k = true ∧ countTruePrefix f k = r
  | 0, _, hr => by simp [countTruePrefix] at hr
  | n + 1, r, hr => by
    simp only [countTruePrefix, nat_add_def] at hr
    cases hfn : f n
    · rw [hfn] at hr
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hr
      rcases exists_countTruePrefix_eq f n r hr with ⟨k, hkn, hfk, hcnt⟩
      exact ⟨k, by omega, hfk, hcnt⟩
    · rw [hfn] at hr
      simp only [↓reduceIte] at hr
      by_cases hlt : r < countTruePrefix f n
      · rcases exists_countTruePrefix_eq f n r hlt with ⟨k, hkn, hfk, hcnt⟩
        exact ⟨k, by omega, hfk, hcnt⟩
      · have heq : r = countTruePrefix f n := by omega
        subst heq
        exact ⟨n, by omega, hfn, rfl⟩

private theorem shapeA_props {m : ℕ} (hm : m < 97152) :
    InLeechIntLattice (leechShapeAVec m) ∧
    (∑ k : Fin 24, (leechShapeAVec m k) ^ 2) = 32 ∧
    (∀ k : Fin 24, (2 : ℤ) ∣ leechShapeAVec m k ∧ (leechShapeAVec m k) ^ 2 ≤ 4) := by
  have hoct_lt : m / 128 < 759 := by omega
  have ⟨hmsg_lt, hwt8⟩ := octadMsgGet_props.1 (m / 128) hoct_lt
  set msg := octadMsgGet (m / 128)
  set sm := m % 128
  have hval : ∀ k : Fin 24,
      leechShapeAVec m k =
        if golayBit msg k.1 then
          2 * signInt (e8HalfSpinBit sm ⟨min (countTruePrefix (golayBit msg) k.1) 7, by omega⟩)
        else 0 := by
    intro k
    unfold leechShapeAVec
    change (if golayBit msg k.1 then
      if hr : countTruePrefix (golayBit msg) k.1 < 8 then
        2 * signInt (e8HalfSpinBit sm ⟨countTruePrefix (golayBit msg) k.1, hr⟩) else 0
      else 0) = _
    by_cases hgb : golayBit msg k.1 = true
    · have hrk : countTruePrefix (golayBit msg) k.1 < 8 := by
        have hlt := countTruePrefix_lt_of_true (golayBit msg) k.2 hgb
        unfold golayWeight at hwt8
        omega
      have hmin : min (countTruePrefix (golayBit msg) k.1) 7 = countTruePrefix (golayBit msg) k.1 :=
        Nat.min_eq_left (by omega)
      simp only [hgb, ↓reduceIte, hrk, ↓reduceDIte]
      have hfin : (⟨countTruePrefix (golayBit msg) k.1, hrk⟩ : Fin 8) =
          ⟨min (countTruePrefix (golayBit msg) k.1) 7, by omega⟩ := Fin.ext hmin.symm
      rw [hfin]
    · simp [hgb]
  have hmem : InLeechIntLattice (leechShapeAVec m) := by
    refine ⟨msg, hmsg_lt, 0, Or.inl rfl, fun k => ?_, ?_⟩
    · rw [hval k]
      by_cases hgb : golayBit msg k.1 = true
      · simp only [hgb, ↓reduceIte, bitInt, Nat.cast_zero, zero_add, mul_one]
        cases e8HalfSpinBit sm ⟨min (countTruePrefix (golayBit msg) k.1) 7, by omega⟩ <;>
          norm_num [signInt]
      · simp [hgb, bitInt]
    · simp only [Nat.cast_zero, mul_zero, sub_zero]
      simp_rw [hval]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => if golayBit msg k then
          2 * signInt (e8HalfSpinBit sm ⟨min (countTruePrefix (golayBit msg) k) 7, by omega⟩)
          else 0) 24,
        sum_range_countTruePrefix (golayBit msg)
          (fun r => 2 * signInt (e8HalfSpinBit sm ⟨min r 7, by omega⟩)) 24]
      change (8 : ℤ) ∣ ∑ r ∈ Finset.range (golayWeight msg),
        2 * signInt (e8HalfSpinBit sm ⟨min r 7, by omega⟩)
      rw [hwt8]
      have hsum8 : (∑ r ∈ Finset.range 8, 2 * signInt (e8HalfSpinBit sm ⟨min r 7, by omega⟩)) =
          2 * (∑ r : Fin 8, signInt (e8HalfSpinBit sm r)) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hmin : min r.1 7 = r.1 := Nat.min_eq_left (by omega)
        have hfin : (⟨min r.1 7, by omega⟩ : Fin 8) = r := Fin.ext hmin
        rw [hfin]
      rw [hsum8]
      have h4 : (4 : ℤ) ∣ ∑ r : Fin 8, signInt (e8HalfSpinBit sm r) := by
        rw [Fin.sum_univ_eight]
        dsimp [e8HalfSpinBit]
        cases sm.testBit 0 <;> cases sm.testBit 1 <;> cases sm.testBit 2 <;>
          cases sm.testBit 3 <;> cases sm.testBit 4 <;> cases sm.testBit 5 <;>
          cases sm.testBit 6 <;> norm_num [signInt]
      rcases h4 with ⟨q, hq⟩
      exact ⟨q, by omega⟩
  have hnorm : (∑ k : Fin 24, (leechShapeAVec m k) ^ 2) = 32 := by
    have hsq : ∀ k : Fin 24, (leechShapeAVec m k) ^ 2 =
        if golayBit msg k.1 then
          (fun _ : Nat => (4 : ℤ)) (countTruePrefix (golayBit msg) k.1)
        else 0 := by
      intro k
      rw [hval k]
      by_cases hgb : golayBit msg k.1 = true
      · simp only [hgb, ↓reduceIte]
        cases e8HalfSpinBit sm ⟨min (countTruePrefix (golayBit msg) k.1) 7, by omega⟩ <;>
          norm_num [signInt]
      · simp [hgb]
    simp_rw [hsq]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => if golayBit msg k then (fun _ : Nat => (4 : ℤ)) (countTruePrefix (golayBit msg) k) else 0) 24,
      sum_range_countTruePrefix (golayBit msg) (fun _ => (4 : ℤ)) 24]
    change (∑ _r ∈ Finset.range (golayWeight msg), (4 : ℤ)) = 32
    rw [hwt8]; norm_num
  refine ⟨hmem, hnorm, fun k => ?_⟩
  rw [hval k]
  by_cases hgb : golayBit msg k.1 = true
  · simp only [hgb, ↓reduceIte]
    cases e8HalfSpinBit sm ⟨min (countTruePrefix (golayBit msg) k.1) 7, by omega⟩ <;>
      simp [signInt]
  · simp [hgb]

private theorem shapeA_inj {m1 m2 : ℕ} (hm1 : m1 < 97152) (hm2 : m2 < 97152)
    (heq : leechShapeAVec m1 = leechShapeAVec m2) : m1 = m2 := by
  have hfun : ∀ k : Fin 24, leechShapeAVec m1 k = leechShapeAVec m2 k := congr_fun heq
  have ho1 : m1 / 128 < 759 := by omega
  have ho2 : m2 / 128 < 759 := by omega
  have ⟨hmsg1_lt, hwt1⟩ := octadMsgGet_props.1 (m1 / 128) ho1
  have ⟨hmsg2_lt, hwt2⟩ := octadMsgGet_props.1 (m2 / 128) ho2
  have hsupp : ∀ (m : ℕ), m / 128 < 759 → ∀ k : Fin 24,
      leechShapeAVec m k ≠ 0 ↔ golayBit (octadMsgGet (m / 128)) k.1 = true := by
    intro m ho k
    have ⟨_, hwt⟩ := octadMsgGet_props.1 (m / 128) ho
    unfold leechShapeAVec
    by_cases hgb : golayBit (octadMsgGet (m / 128)) k.1 = true
    · have hrk : countTruePrefix (golayBit (octadMsgGet (m / 128))) k.1 < 8 := by
        have hlt := countTruePrefix_lt_of_true (golayBit (octadMsgGet (m / 128))) k.2 hgb
        unfold golayWeight at hwt; omega
      simp only [hgb, ↓reduceIte, hrk, ↓reduceDIte, iff_true]
      cases e8HalfSpinBit (m % 128) ⟨countTruePrefix (golayBit (octadMsgGet (m / 128))) k.1, hrk⟩ <;>
        norm_num [signInt]
    · simp [hgb]
  have hmsg_eq : octadMsgGet (m1 / 128) = octadMsgGet (m2 / 128) := by
    refine nat_eq_of_golayBit_eq hmsg1_lt hmsg2_lt fun k => ?_
    by_cases h1 : golayBit (octadMsgGet (m1 / 128)) k.1 = true
    · have hnz := (hsupp m1 ho1 k).mpr h1
      rw [hfun k] at hnz
      rw [h1, (hsupp m2 ho2 k).mp hnz]
    · have hz : leechShapeAVec m1 k = 0 := by
        by_contra hnz; exact h1 ((hsupp m1 ho1 k).mp hnz)
      rw [hfun k] at hz
      have h2 : golayBit (octadMsgGet (m2 / 128)) k.1 = false := by
        by_contra h2t
        rw [Bool.not_eq_false] at h2t
        exact (hsupp m2 ho2 k).mpr h2t hz
      have h1f : golayBit (octadMsgGet (m1 / 128)) k.1 = false :=
        Bool.eq_false_iff.mpr h1
      rw [h1f, h2]
  have hoct_eq : m1 / 128 = m2 / 128 := octadMsgGet_props.2 (m1 / 128) ho1 (m2 / 128) ho2 hmsg_eq
  have hsm_eq : m1 % 128 = m2 % 128 := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 7
    · have hr8 : r < countTruePrefix (golayBit (octadMsgGet (m1 / 128))) 24 := by
        change r < golayWeight (octadMsgGet (m1 / 128)); omega
      rcases exists_countTruePrefix_eq (golayBit (octadMsgGet (m1 / 128))) 24 r hr8 with
        ⟨k, hk24, hgb, hrk⟩
      have hfk := hfun ⟨k, hk24⟩
      unfold leechShapeAVec at hfk
      dsimp only at hfk
      rw [← hmsg_eq] at hfk
      have hr8' : r < 8 := by omega
      simp only [hgb, ↓reduceIte, hrk, hr8', ↓reduceDIte, e8HalfSpinBit, hr] at hfk
      cases b1 : (m1 % 128).testBit r <;> cases b2 : (m2 % 128).testBit r <;>
        simp [signInt, b1, b2] at hfk <;> rfl
    · have h2 : 128 ≤ 2 ^ r := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt m1 (by omega)) h2),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt m2 (by omega)) h2)]
  omega

private theorem shapeB_props {m : ℕ} (hm : m < 1104) :
    InLeechIntLattice (leechShapeBVec m) ∧
    (∑ k : Fin 24, (leechShapeBVec m k) ^ 2) = 32 ∧
    (2 : ℤ) ∣ leechShapeBVec m 0 ∧
    ∃ k : Fin 24, (leechShapeBVec m k) ^ 2 = 16 := by
  have hp_lt : m / 4 < 276 := by omega
  have ⟨hab, hb24⟩ := pair24Get_props.1 (m / 4) hp_lt
  let aF : Fin 24 := ⟨(pair24Get (m / 4)).1, by omega⟩
  let bF : Fin 24 := ⟨(pair24Get (m / 4)).2, hb24⟩
  have hne : aF ≠ bF := fun h => hab.ne (congr_arg Fin.val h)
  have hmem : InLeechIntLattice (leechShapeBVec m) := by
    refine ⟨0, by omega, 0, Or.inl rfl, fun k => ?_, ?_⟩
    · simp only [golayBit_zero]
      dsimp [leechShapeBVec, bitInt]
      exact ⟨(if k.1 = (pair24Get (m / 4)).1 then signInt ((m % 4).testBit 0) else 0) +
             (if k.1 = (pair24Get (m / 4)).2 then signInt ((m % 4).testBit 1) else 0), by ring⟩
    · simp only [Nat.cast_zero, mul_zero, sub_zero]
      have hterm : ∀ k : Fin 24, leechShapeBVec m k =
          (if k = aF then 4 * signInt ((m % 4).testBit 0) else 0) +
          (if k = bF then 4 * signInt ((m % 4).testBit 1) else 0) := by
        intro k
        unfold leechShapeBVec
        have hka : (k.1 = (pair24Get (m / 4)).1) ↔ (k = aF) :=
          ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩
        have hkb : (k.1 = (pair24Get (m / 4)).2) ↔ (k = bF) :=
          ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩
        simp only [hka, hkb]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      cases (m % 4).testBit 0 <;> cases (m % 4).testBit 1 <;> norm_num [signInt]
  have hsq_pt : ∀ k : Fin 24, (leechShapeBVec m k) ^ 2 =
      (if k = aF then 16 else 0) + (if k = bF then 16 else 0) := by
    intro k
    unfold leechShapeBVec
    have hka : (k.1 = (pair24Get (m / 4)).1) ↔ (k = aF) :=
      ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩
    have hkb : (k.1 = (pair24Get (m / 4)).2) ↔ (k = bF) :=
      ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩
    simp only [hka, hkb]
    by_cases h1 : k = aF
    · subst h1
      simp only [↓reduceIte, hne, add_zero]
      cases (m % 4).testBit 0 <;> norm_num [signInt]
    · by_cases h2 : k = bF
      · subst h2
        simp only [h1, ↓reduceIte, zero_add]
        cases (m % 4).testBit 1 <;> norm_num [signInt]
      · simp [h1, h2]
  have hnorm : (∑ k : Fin 24, (leechShapeBVec m k) ^ 2) = 32 := by
    simp_rw [hsq_pt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hev0 : (2 : ℤ) ∣ leechShapeBVec m 0 := by
    dsimp [leechShapeBVec]
    exact ⟨2 * ((if (0 : Nat) = (pair24Get (m / 4)).1 then signInt ((m % 4).testBit 0) else 0) +
                (if (0 : Nat) = (pair24Get (m / 4)).2 then signInt ((m % 4).testBit 1) else 0)), by ring⟩
  refine ⟨hmem, hnorm, hev0, ⟨aF, ?_⟩⟩
  rw [hsq_pt aF]
  simp [hne]

private theorem shapeB_inj {m1 m2 : ℕ} (hm1 : m1 < 1104) (hm2 : m2 < 1104)
    (heq : leechShapeBVec m1 = leechShapeBVec m2) : m1 = m2 := by
  have hfun : ∀ k : Fin 24, leechShapeBVec m1 k = leechShapeBVec m2 k := congr_fun heq
  have hp1_lt : m1 / 4 < 276 := by omega
  have hp2_lt : m2 / 4 < 276 := by omega
  have ⟨hab1, hb1_24⟩ := pair24Get_props.1 (m1 / 4) hp1_lt
  have ⟨hab2, hb2_24⟩ := pair24Get_props.1 (m2 / 4) hp2_lt
  have hnz : ∀ (m : ℕ), m / 4 < 276 → ∀ k : Fin 24,
      leechShapeBVec m k ≠ 0 ↔ k.1 = (pair24Get (m / 4)).1 ∨ k.1 = (pair24Get (m / 4)).2 := by
    intro m hp k
    have ⟨hab, _⟩ := pair24Get_props.1 (m / 4) hp
    unfold leechShapeBVec
    by_cases h1 : k.1 = (pair24Get (m / 4)).1
    · rw [h1]; simp only [↓reduceIte, hab.ne, add_zero, true_or, iff_true]
      cases (m % 4).testBit 0 <;> norm_num [signInt]
    · by_cases h2 : k.1 = (pair24Get (m / 4)).2
      · simp only [h1, ↓reduceIte, zero_add]
        rw [h2]; simp only [↓reduceIte, or_true, iff_true]
        cases (m % 4).testBit 1 <;> norm_num [signInt]
      · simp [h1, h2]
  have hp_set : ∀ r < 24,
      (r = (pair24Get (m1 / 4)).1 ∨ r = (pair24Get (m1 / 4)).2) ↔
      (r = (pair24Get (m2 / 4)).1 ∨ r = (pair24Get (m2 / 4)).2) := by
    intro r hr
    have h1 := hnz m1 hp1_lt ⟨r, hr⟩
    have h2 := hnz m2 hp2_lt ⟨r, hr⟩
    dsimp only at h1 h2
    rw [← h1, ← h2, hfun ⟨r, hr⟩]
  have hp_pair : pair24Get (m1 / 4) = pair24Get (m2 / 4) := by
    have hA := (hp_set (pair24Get (m1 / 4)).1 (by omega)).mp (Or.inl rfl)
    have hB := (hp_set (pair24Get (m1 / 4)).2 hb1_24).mp (Or.inr rfl)
    have hC := (hp_set (pair24Get (m2 / 4)).1 (by omega)).mpr (Or.inl rfl)
    have hD := (hp_set (pair24Get (m2 / 4)).2 hb2_24).mpr (Or.inr rfl)
    refine Prod.ext ?_ ?_
    · rcases hA with h1 | h1
      · exact h1
      · rcases hC with h2 | h2
        · exact h2.symm
        · omega
    · rcases hB with h1 | h1
      · rcases hD with h2 | h2 <;> omega
      · exact h1
  have hdiv_eq : m1 / 4 = m2 / 4 := pair24Get_props.2 (m1 / 4) hp1_lt (m2 / 4) hp2_lt hp_pair
  have hs0 : signInt ((m1 % 4).testBit 0) = signInt ((m2 % 4).testBit 0) := by
    have h := hfun ⟨(pair24Get (m1 / 4)).1, by omega⟩
    unfold leechShapeBVec at h
    dsimp only at h
    rw [← hp_pair] at h
    simp only [↓reduceIte, hab1.ne, add_zero] at h
    omega
  have hs1 : signInt ((m1 % 4).testBit 1) = signInt ((m2 % 4).testBit 1) := by
    have h := hfun ⟨(pair24Get (m1 / 4)).2, hb1_24⟩
    unfold leechShapeBVec at h
    dsimp only at h
    rw [← hp_pair] at h
    simp only [hab1.ne', ↓reduceIte, zero_add] at h
    omega
  have hb0 : (m1 % 4).testBit 0 = (m2 % 4).testBit 0 := by
    cases b1 : (m1 % 4).testBit 0 <;> cases b2 : (m2 % 4).testBit 0 <;>
      simp [signInt, b1, b2] at hs0 <;> rfl
  have hb1 : (m1 % 4).testBit 1 = (m2 % 4).testBit 1 := by
    cases b1 : (m1 % 4).testBit 1 <;> cases b2 : (m2 % 4).testBit 1 <;>
      simp [signInt, b1, b2] at hs1 <;> rfl
  have hmod_eq : m1 % 4 = m2 % 4 := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r = 0
    · subst hr; exact hb0
    · by_cases hr' : r = 1
      · subst hr'; exact hb1
      · have h2 : 4 ≤ 2 ^ r := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt m1 (by omega)) h2),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt m2 (by omega)) h2)]
  omega

private theorem shapeC_props {m : ℕ} (hm : m < 98304) :
    InLeechIntLattice (leechShapeCVec m) ∧
    (∑ k : Fin 24, (leechShapeCVec m k) ^ 2) = 32 ∧
    ¬ ((2 : ℤ) ∣ leechShapeCVec m 0) := by
  have hmsg_lt : m / 24 < 4096 := by omega
  let jF : Fin 24 := ⟨m % 24, Nat.mod_lt m (by omega)⟩
  have hmem : InLeechIntLattice (leechShapeCVec m) := by
    refine ⟨m / 24, hmsg_lt, 1, Or.inr rfl, fun k => ?_, ?_⟩
    · unfold leechShapeCVec
      simp only [Nat.cast_one]
      by_cases hkj : k.1 = m % 24 <;> cases golayBit (m / 24) k.1 <;>
        simp [hkj, bitInt]
    · simp only [Nat.cast_one, mul_one]
      have hterm : ∀ k : Fin 24, leechShapeCVec m k =
          (1 - 2 * bitInt (golayBit (m / 24) k.1)) -
          (if k = jF then 4 * (if golayBit (m / 24) jF.1 then (-1 : ℤ) else 1) else 0) := by
        intro k
        unfold leechShapeCVec
        have hkj : (k.1 = m % 24) ↔ (k = jF) :=
          ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩
        simp only [hkj]
        by_cases hk : k = jF
        · subst hk; simp only [↓reduceIte]; cases golayBit (m / 24) jF.1 <;> norm_num [bitInt]
        · simp only [hk, ↓reduceIte, sub_zero]
          cases golayBit (m / 24) k.1 <;> norm_num [bitInt]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_fin24_bitInt_golay, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rcases four_dvd_golayWeight hmsg_lt with ⟨w, hw⟩
      rw [hw]
      cases golayBit (m / 24) jF.1
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨3 - w - 1, by ring⟩
      · simp only [↓reduceIte]; exact ⟨3 - w, by ring⟩
  have hnorm : (∑ k : Fin 24, (leechShapeCVec m k) ^ 2) = 32 := by
    have hsq : ∀ k : Fin 24, (leechShapeCVec m k) ^ 2 =
        1 + (if k = jF then 8 else 0) := by
      intro k
      unfold leechShapeCVec
      have hkj : (k.1 = m % 24) ↔ (k = jF) :=
        ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩
      simp only [hkj]
      by_cases hk : k = jF <;> cases golayBit (m / 24) k.1 <;> simp [hk]
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hodd0 : ¬ ((2 : ℤ) ∣ leechShapeCVec m 0) := by
    dsimp [leechShapeCVec]
    rintro ⟨c, hc⟩
    by_cases hj : (0 : Nat) = m % 24 <;> cases hgb : golayBit (m / 24) 0 <;>
      simp [hj, hgb] at hc <;> omega
  exact ⟨hmem, hnorm, hodd0⟩

private theorem shapeC_inj {m1 m2 : ℕ} (hm1 : m1 < 98304) (hm2 : m2 < 98304)
    (heq : leechShapeCVec m1 = leechShapeCVec m2) : m1 = m2 := by
  have hfun : ∀ k : Fin 24, leechShapeCVec m1 k = leechShapeCVec m2 k := congr_fun heq
  have h9 : ∀ (m : ℕ) (k : Fin 24), (leechShapeCVec m k) ^ 2 = 9 ↔ k.1 = m % 24 := by
    intro m k
    unfold leechShapeCVec
    by_cases hkj : k.1 = m % 24 <;> cases golayBit (m / 24) k.1 <;> simp [hkj]
  have hj_eq : m1 % 24 = m2 % 24 := by
    let j1 : Fin 24 := ⟨m1 % 24, Nat.mod_lt m1 (by omega)⟩
    have hsq1 : (leechShapeCVec m1 j1) ^ 2 = 9 := (h9 m1 j1).mpr rfl
    rw [hfun j1] at hsq1
    exact (h9 m2 j1).mp hsq1
  have hmsg_eq : m1 / 24 = m2 / 24 := by
    refine nat_eq_of_golayBit_eq (by omega) (by omega) fun k => ?_
    have hk := hfun k
    unfold leechShapeCVec at hk
    dsimp only at hk
    rw [hj_eq] at hk
    cases b1 : golayBit (m1 / 24) k.1 <;> cases b2 : golayBit (m2 / 24) k.1
    · rfl
    · rw [b1, b2] at hk; by_cases hkj : k.1 = m2 % 24 <;> simp [hkj] at hk
    · rw [b1, b2] at hk; by_cases hkj : k.1 = m2 % 24 <;> simp [hkj] at hk
    · rfl
  omega

private theorem leechIntVec_eq_A {i : Fin 196560} (hA : i.1 < 97152) :
    leechIntVec i = leechShapeAVec i.1 := by
  ext k; simp [leechIntVec, hA]

private theorem leechIntVec_eq_B {i : Fin 196560} (hA : ¬ i.1 < 97152) (hB : i.1 < 98256) :
    leechIntVec i = leechShapeBVec (i.1 - 97152) := by
  ext k; simp [leechIntVec, hA, hB]

private theorem leechIntVec_eq_C {i : Fin 196560} (hA : ¬ i.1 < 97152) (hB : ¬ i.1 < 98256) :
    leechIntVec i = leechShapeCVec (i.1 - 98256) := by
  ext k; simp [leechIntVec, hA, hB]

private theorem leechIntVec_all_props :
    (∀ i : Fin 196560, InLeechIntLattice (leechIntVec i) ∧
      (∑ k : Fin 24, (leechIntVec i k) ^ 2) = 32) ∧
    Function.Injective leechIntVec := by
  have hpt : ∀ i : Fin 196560,
      InLeechIntLattice (leechIntVec i) ∧ (∑ k : Fin 24, (leechIntVec i k) ^ 2) = 32 := by
    intro i
    by_cases hA : i.1 < 97152
    · rw [leechIntVec_eq_A hA]
      exact ⟨(shapeA_props hA).1, (shapeA_props hA).2.1⟩
    · by_cases hB : i.1 < 98256
      · rw [leechIntVec_eq_B hA hB]
        have hm : i.1 - 97152 < 1104 := by omega
        exact ⟨(shapeB_props hm).1, (shapeB_props hm).2.1⟩
      · rw [leechIntVec_eq_C hA hB]
        have hm : i.1 - 98256 < 98304 := by omega
        exact ⟨(shapeC_props hm).1, (shapeC_props hm).2.1⟩
  refine ⟨hpt, fun i j hij => ?_⟩
  by_cases hiA : i.1 < 97152
  · by_cases hjA : j.1 < 97152
    · rw [leechIntVec_eq_A hiA, leechIntVec_eq_A hjA] at hij
      exact Fin.ext (shapeA_inj hiA hjA hij)
    · by_cases hjB : j.1 < 98256
      · exfalso
        rw [leechIntVec_eq_A hiA, leechIntVec_eq_B hjA hjB] at hij
        rcases (shapeB_props (by omega : j.1 - 97152 < 1104)).2.2.2 with ⟨k, hk16⟩
        have hle4 := ((shapeA_props hiA).2.2 k).2
        rw [congr_fun hij k] at hle4
        omega
      · exfalso
        rw [leechIntVec_eq_A hiA, leechIntVec_eq_C hjA hjB] at hij
        have hev := ((shapeA_props hiA).2.2 0).1
        rw [congr_fun hij 0] at hev
        exact (shapeC_props (by omega : j.1 - 98256 < 98304)).2.2 hev
  · by_cases hiB : i.1 < 98256
    · by_cases hjA : j.1 < 97152
      · exfalso
        rw [leechIntVec_eq_B hiA hiB, leechIntVec_eq_A hjA] at hij
        rcases (shapeB_props (by omega : i.1 - 97152 < 1104)).2.2.2 with ⟨k, hk16⟩
        have hle4 := ((shapeA_props hjA).2.2 k).2
        rw [← congr_fun hij k] at hle4
        omega
      · by_cases hjB : j.1 < 98256
        · rw [leechIntVec_eq_B hiA hiB, leechIntVec_eq_B hjA hjB] at hij
          have heq := shapeB_inj (by omega) (by omega) hij
          exact Fin.ext (by omega)
        · exfalso
          rw [leechIntVec_eq_B hiA hiB, leechIntVec_eq_C hjA hjB] at hij
          have hev := (shapeB_props (by omega : i.1 - 97152 < 1104)).2.2.1
          rw [congr_fun hij 0] at hev
          exact (shapeC_props (by omega : j.1 - 98256 < 98304)).2.2 hev
    · by_cases hjA : j.1 < 97152
      · exfalso
        rw [leechIntVec_eq_C hiA hiB, leechIntVec_eq_A hjA] at hij
        have hev := ((shapeA_props hjA).2.2 0).1
        rw [← congr_fun hij 0] at hev
        exact (shapeC_props (by omega : i.1 - 98256 < 98304)).2.2 hev
      · by_cases hjB : j.1 < 98256
        · exfalso
          rw [leechIntVec_eq_C hiA hiB, leechIntVec_eq_B hjA hjB] at hij
          have hev := (shapeB_props (by omega : j.1 - 97152 < 1104)).2.2.1
          rw [← congr_fun hij 0] at hev
          exact (shapeC_props (by omega : i.1 - 98256 < 98304)).2.2 hev
        · rw [leechIntVec_eq_C hiA hiB, leechIntVec_eq_C hjA hjB] at hij
          have heq := shapeC_inj (by omega) (by omega) hij
          exact Fin.ext (by omega)

/-! ## Section 4: Spherical Half-Code Certification on `S²³` and Recursive Cap Bounds -/

theorem isSphericalHalfCode_leechSphere24D :
    IsSphericalHalfCode leechSphere24D leechNonEdges := by
  have hs32 : (Real.sqrt 32) ^ 2 = 32 := Real.sq_sqrt (by norm_num)
  have ⟨hprops, hinj⟩ := leechIntVec_all_props
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hsq : ‖leechSphere24D i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      unfold leechSphere24D
      have hterm : ∀ k : Fin 24, ‖(leechIntVec i k : ℝ) / Real.sqrt 32‖ ^ 2 =
          ((leechIntVec i k : ℝ) ^ 2) * (1 / 32 : ℝ) := by
        intro k
        rw [Real.norm_eq_abs, sq_abs, div_pow, hs32]
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hsum : (∑ k : Fin 24, (leechIntVec i k : ℝ) ^ 2) = 32 := by
        exact_mod_cast (hprops i).2
      rw [hsum]; norm_num
    nlinarith [norm_nonneg (leechSphere24D i)]
  · have ⟨hiL, hiN⟩ := hprops i
    have ⟨hjL, hjN⟩ := hprops j
    have hsubL := leech_sub hiL hjL
    have haddL := leech_add hiL hjL
    have ⟨hdiv_sub, hmin_sub⟩ := sixteen_dvd_and_min_norm hsubL
    have ⟨_, hmin_add⟩ := sixteen_dvd_and_min_norm haddL
    have hexp_sub : (∑ k : Fin 24, (leechIntVec i k - leechIntVec j k) ^ 2) =
        64 - 2 * (∑ k : Fin 24, leechIntVec i k * leechIntVec j k) := by
      have : ∀ k : Fin 24, (leechIntVec i k - leechIntVec j k) ^ 2 =
          (leechIntVec i k) ^ 2 + (leechIntVec j k) ^ 2 -
          2 * (leechIntVec i k * leechIntVec j k) := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hiN, hjN]
      norm_num
    have hexp_add : (∑ k : Fin 24, (leechIntVec i k + leechIntVec j k) ^ 2) =
        64 + 2 * (∑ k : Fin 24, leechIntVec i k * leechIntVec j k) := by
      have : ∀ k : Fin 24, (leechIntVec i k + leechIntVec j k) ^ 2 =
          (leechIntVec i k) ^ 2 + (leechIntVec j k) ^ 2 +
          2 * (leechIntVec i k * leechIntVec j k) := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hiN, hjN]
      norm_num
    have hne_sub : ∃ k : Fin 24, leechIntVec i k - leechIntVec j k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hij
      apply hinj
      ext k
      have := hall k
      omega
    have hge32_sub := hmin_sub hne_sub
    rw [hexp_sub] at hdiv_sub hge32_sub
    rcases hdiv_sub with ⟨s, hs⟩
    let q : ℤ := 4 - s
    have hdot : (∑ k : Fin 24, leechIntVec i k * leechIntVec j k) = 8 * q := by omega
    have hq_le2 : q ≤ 2 := by omega
    have hq_cases : q = 2 ∨ q = -4 ∨ q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 := by
      by_cases hne_add : ∃ k : Fin 24, leechIntVec i k + leechIntVec j k ≠ 0
      · have hge32_add := hmin_add hne_add
        rw [hexp_add, hdot] at hge32_add
        omega
      · have hall0 : ∀ k : Fin 24, leechIntVec i k + leechIntVec j k = 0 := by
          intro k
          by_contra hnk
          exact hne_add ⟨k, hnk⟩
        have hsum0 : (∑ k : Fin 24, (leechIntVec i k + leechIntVec j k) ^ 2) = 0 := by
          simp [hall0]
        rw [hexp_add, hdot] at hsum0
        omega
    have hinner : inner ℝ (leechSphere24D i) (leechSphere24D j) = (q : ℝ) / 4 := by
      rw [PiLp.inner_apply]
      unfold leechSphere24D
      have hterm : ∀ k : Fin 24,
          inner ℝ ((leechIntVec i k : ℝ) / Real.sqrt 32) ((leechIntVec j k : ℝ) / Real.sqrt 32) =
            ((leechIntVec i k : ℝ) * (leechIntVec j k : ℝ)) * (1 / 32 : ℝ) := by
        intro k
        simp only [RCLike.inner_apply, conj_trivial]
        calc ((leechIntVec j k : ℝ) / Real.sqrt 32) * ((leechIntVec i k : ℝ) / Real.sqrt 32)
          _ = ((leechIntVec i k : ℝ) * (leechIntVec j k : ℝ)) / ((Real.sqrt 32) ^ 2) := by ring
          _ = ((leechIntVec i k : ℝ) * (leechIntVec j k : ℝ)) * (1 / 32 : ℝ) := by rw [hs32]; ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hqR : (∑ k : Fin 24, (leechIntVec i k : ℝ) * (leechIntVec j k : ℝ)) = 8 * (q : ℝ) := by
        exact_mod_cast hdot
      rw [hqR]; ring
    rw [hinner]
    rcases hq_cases with hq | hq | hq | hq | hq | hq <;> rw [hq]
    · left; norm_num
    · right; norm_num [leechNonEdges]
    · right; norm_num [leechNonEdges]
    · right; norm_num [leechNonEdges]
    · right; norm_num [leechNonEdges]
    · right; norm_num [leechNonEdges]

private theorem leech_cap_r3_m2 : CapBoundHolds leechSphere24D 3 2 6 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_leechSphere24D (capBoundHolds_one leechSphere24D 4) (5 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [leechNonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem leech_cap_r2_m2 : CapBoundHolds leechSphere24D 2 2 9 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_leechSphere24D (capBoundHolds_one leechSphere24D 3) (8 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (3 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [leechNonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem leech_cap_r2_m3 : CapBoundHolds leechSphere24D 2 3 27 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_leechSphere24D (leech_cap_r3_m2) (8 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (3 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [leechNonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem leech_cap_r1_m3 : CapBoundHolds leechSphere24D 1 3 97 := by
  refine capBoundHolds_step_hyperplane (by norm_num) isSphericalHalfCode_leechSphere24D (leech_cap_r2_m2) (1771 / 225 : ℝ) (23 : ℝ) (23 : ℝ) (0 : ℝ) (0 : ℝ) (46 / 9 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [leechNonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem leech_cap_r1_m4 : CapBoundHolds leechSphere24D 1 4 189 := by
  refine capBoundHolds_step_hyperplane (by norm_num) isSphericalHalfCode_leechSphere24D (leech_cap_r2_m3) (1771 / 225 : ℝ) (23 : ℝ) (23 : ℝ) (0 : ℝ) (0 : ℝ) (46 / 9 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [leechNonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem leech_cap_r0_m4 : CapBoundHolds leechSphere24D 0 4 4977 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_leechSphere24D (leech_cap_r1_m3) (928 / 77 : ℝ) (5304 / 77 : ℝ) (7696 / 33 : ℝ) (4992 / 11 : ℝ) (3328 / 11 : ℝ) (468 / 11 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [leechNonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

private theorem leech_cap_r0_m5 : CapBoundHolds leechSphere24D 0 5 8892 := by
  refine capBoundHolds_step_ambient (by norm_num) isSphericalHalfCode_leechSphere24D (leech_cap_r1_m4) (928 / 77 : ℝ) (5304 / 77 : ℝ) (7696 / 33 : ℝ) (4992 / 11 : ℝ) (3328 / 11 : ℝ) (468 / 11 : ℝ)
    (by norm_num) ?_ (by norm_num [gegenbauerPoly5, capShift])
    (by norm_num [gegenbauerPoly5, capShift])
  intro t ht
  simp only [leechNonEdges, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [gegenbauerPoly5, capShift]

theorem isSphericalCliqueFreeCode_leech_m4 :
    IsSphericalCliqueFreeCode 4 196560 leechSphere24D 4977 :=
  isSphericalCliqueFreeCode_of_capBoundHolds_zero isSphericalHalfCode_leechSphere24D leech_cap_r0_m4

theorem isSphericalCliqueFreeCode_leech_m5 :
    IsSphericalCliqueFreeCode 5 196560 leechSphere24D 8892 :=
  isSphericalCliqueFreeCode_of_capBoundHolds_zero isSphericalHalfCode_leechSphere24D leech_cap_r0_m5

end

end TruthMines.Results.EuclideanRamseySimplices

end
