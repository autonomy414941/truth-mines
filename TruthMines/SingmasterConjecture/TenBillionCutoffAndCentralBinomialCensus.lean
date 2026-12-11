import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Factorial.Basic
import TruthMines.SingmasterConjecture.FibonacciCollisionsAndInteriorSharpness

/-!
# Certified Ten-Billion (`10^10`) Multiplicity Classification and Central Binomial Census (`m ≤ 34`)

Combines column-inversion monotonicity (`choose_strictMono_row` and `leftHalf_col_inj`) with a
division-free, `WellFounded`-free pure-kernel bracket verifier (`decide +kernel`, zero `native_decide`)
using only C++ GMP kernel primitives (`+`, `-`, `*`, `==`, `Nat.ble`) to establish:

1. **Exact Multiplicity of All Seven High-Multiplicity Entries Below `10^10`**:
   `N(3003) = 8`, and `N(t) = 6` for `t ∈ {120, 210, 1540, 7140, 11628, 24310}`.
2. **Complete `2 ≤ t ≤ 10,000,000,000` (`10^10`) Classification Theorem**:
   Across all ten billion integers `2 ≤ t ≤ 10^10`:
   - `pascalMultiplicity t ≤ 8`,
   - `5 ≤ pascalMultiplicity t ↔ t ∈ {120, 210, 1540, 3003, 7140, 11628, 24310}`,
   - `7 ≤ pascalMultiplicity t ↔ t = 3003` (`3003` is the unique entry with `N(t) ≥ 7` up to `10^10`),
   - `pascalMultiplicity t ≠ 5 ∧ pascalMultiplicity t ≠ 7` (no entry has multiplicity `5` or `7` up to `10^10`).
3. **Central Binomial Multiplicity-Three Census Through `C(68, 34) > 2.84 × 10^19`**:
   For every `2 ≤ m ≤ 34`, `pascalMultiplicity (Nat.choose (2 * m) m) = 3`.
-/

set_option autoImplicit false

namespace TruthMines.SingmasterConjecture

/-! ## Division-Free Kernel-Primitive Binomial Scaling and Bracket Verifiers -/

/-- Exact multiplicative relationship `k! * C(n, k) = n.descFactorial k`. -/
theorem factorial_mul_choose_eq_descFactorial :
    ∀ (n k : ℕ), k.factorial * Nat.choose n k = n.descFactorial k
  | _, 0 => by simp
  | 0, k + 1 => by
      rw [Nat.choose_zero_succ, Nat.mul_zero, Nat.zero_descFactorial_succ]
  | n + 1, k + 1 => by
      calc
        (k + 1).factorial * Nat.choose (n + 1) (k + 1)
            = k.factorial * ((k + 1) * Nat.choose (n + 1) (k + 1)) := by
              rw [Nat.factorial_succ]; ring
        _ = k.factorial * ((n + 1) * Nat.choose n k) := by
              rw [succ_mul_choose_succ_eq n k]
        _ = (n + 1) * (k.factorial * Nat.choose n k) := by ring
        _ = (n + 1) * n.descFactorial k := by
              rw [factorial_mul_choose_eq_descFactorial n k]
        _ = (n + 1).descFactorial (k + 1) := (succ_descFactorial_succ_eq n k).symm

/-- Direct structural descending factorial with unrolled `k = 2, 3` fast paths. -/
def fastDesc : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, 1 => n
  | n, 2 => (n - 1) * n
  | n, 3 => (n - 2) * ((n - 1) * n)
  | n, k + 1 => (n - k) * fastDesc n k

theorem fastDesc_eq_descFactorial (n : ℕ) :
    ∀ k : ℕ, fastDesc n k = n.descFactorial k
  | 0 => rfl
  | 1 => by simp [fastDesc]
  | 2 => by
      change (n - 1) * n = (n - 1) * (n * 1)
      ring
  | 3 => by
      change (n - 2) * ((n - 1) * n) = (n - 2) * ((n - 1) * (n * 1))
      ring
  | k + 4 => by
      change (n - (k + 3)) * fastDesc n (k + 3) = (n - (k + 3)) * n.descFactorial (k + 3)
      rw [fastDesc_eq_descFactorial n (k + 3)]

/-- Direct structural factorial using only kernel primitive `*`. -/
def fastFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * fastFact k

theorem fastFact_eq_factorial :
    ∀ k : ℕ, fastFact k = k.factorial
  | 0 => rfl
  | k + 1 => by
      dsimp [fastFact]
      rw [fastFact_eq_factorial k, Nat.factorial_succ]

/-- `fastDesc n k = fastFact k * C(n, k)` without any division. -/
theorem fastDesc_eq_fastFact_mul_choose (n k : ℕ) :
    fastDesc n k = fastFact k * Nat.choose n k := by
  rw [fastDesc_eq_descFactorial, fastFact_eq_factorial, factorial_mul_choose_eq_descFactorial]

/-- Kernel-primitive strict inequality `a < b` backed directly by `Nat.ble (a + 1) b`. -/
def natBlt (a b : ℕ) : Bool :=
  Nat.ble (a + 1) b

theorem natBlt_eq_true_iff {a b : ℕ} :
    natBlt a b = true ↔ a < b := by
  dsimp [natBlt]
  rw [Nat.ble_eq]
  omega

/-- Division-free binary lifting over a precomputed descending list of power-of-two step sizes. -/
def binaryLift : List ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ
  | [], _, cur, _ => cur
  | step :: rest, evalFn, cur, target =>
      let cand := cur + step
      if Nat.ble (evalFn cand) target then
        binaryLift rest evalFn cand target
      else
        binaryLift rest evalFn cur target

theorem le_binaryLift :
    ∀ (steps : List ℕ) (evalFn : ℕ → ℕ) (cur target : ℕ),
      cur ≤ binaryLift steps evalFn cur target
  | [], _, cur, _ => le_refl cur
  | step :: rest, evalFn, cur, target => by
      dsimp only [binaryLift]
      split_ifs
      · exact le_trans (Nat.le_add_right cur step) (le_binaryLift rest evalFn (cur + step) target)
      · exact le_binaryLift rest evalFn cur target

def stepsSmall : List ℕ :=
  [256, 128, 64, 32, 16, 8, 4, 2, 1]

def stepsMed : List ℕ :=
  [4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1]

def stepsColTwoTenBillion : List ℕ :=
  [131072, 65536, 32768, 16384, 8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1]

/-- Weak monotonicity of `n ↦ C(n, k)` for `1 ≤ k ≤ n₁ ≤ n₂`. -/
theorem choose_mono_row {k nLeft nRight : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ nLeft) (hle : nLeft ≤ nRight) :
    Nat.choose nLeft k ≤ Nat.choose nRight k := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (choose_strictMono_row hk hkn hlt)

/-- Division-free direct witness bracket check certifying `∀ n₁ ≥ 2 * k₁, C(n₁, k₁) ≠ C(n₂, k₂)`
from a single precomputed row witness `w`. -/
def checkDirectBracket (kOne fTwo dTwo w : ℕ) : Bool :=
  let target := fastFact kOne * dTwo
  Nat.ble (2 * kOne) w &&
    natBlt (fTwo * fastDesc w kOne) target &&
    natBlt target (fTwo * fastDesc (w + 1) kOne)

theorem checkDirectBracket_sound {kOne kTwo nTwo w : ℕ} (hkOne : 1 ≤ kOne)
    (h : checkDirectBracket kOne (fastFact kTwo) (fastDesc nTwo kTwo) w = true) :
    ∀ nOne : ℕ, 2 * kOne ≤ nOne → Nat.choose nOne kOne ≠ Nat.choose nTwo kTwo := by
  simp only [checkDirectBracket, Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true_iff] at h
  rcases h with ⟨⟨hwGe, hLoB⟩, hHiB⟩
  have hFactor : fastFact kOne * fastDesc nTwo kTwo =
      (fastFact kTwo * fastFact kOne) * Nat.choose nTwo kTwo := by
    rw [fastDesc_eq_fastFact_mul_choose]; ring
  have hScale : ∀ r : ℕ, fastFact kTwo * fastDesc r kOne =
      (fastFact kTwo * fastFact kOne) * Nat.choose r kOne := by
    intro r; rw [fastDesc_eq_fastFact_mul_choose]; ring
  rw [hFactor, hScale w] at hLoB
  rw [hFactor, hScale (w + 1)] at hHiB
  have hLo : Nat.choose w kOne < Nat.choose nTwo kTwo :=
    lt_of_mul_lt_mul_left hLoB (Nat.zero_le _)
  have hHi : Nat.choose nTwo kTwo < Nat.choose (w + 1) kOne :=
    lt_of_mul_lt_mul_left hHiB (Nat.zero_le _)
  intro nOne hnOne
  by_cases hnw : nOne ≤ w
  · have hLe := choose_mono_row hkOne (by omega) hnw
    omega
  · have hGe := choose_mono_row hkOne (by omega) (by omega : w + 1 ≤ nOne)
    omega

/-- Division-free column non-membership check against an unscaled value `t`. -/
def colMissUnscaled (steps : List ℕ) (k t : ℕ) : Bool :=
  let fk := fastFact k
  let scaledT := fk * t
  if natBlt scaledT (fastDesc (2 * k) k) then
    true
  else
    let m := binaryLift steps (fun r => fastDesc r k) (2 * k) scaledT
    natBlt (fastDesc m k) scaledT && natBlt scaledT (fastDesc (m + 1) k)

theorem colMissUnscaled_sound {steps : List ℕ} {k t : ℕ} (hk : 1 ≤ k)
    (h : colMissUnscaled steps k t = true) :
    ∀ n : ℕ, 2 * k ≤ n → Nat.choose n k ≠ t := by
  dsimp only [colMissUnscaled] at h
  split_ifs at h with hSmall
  · rw [natBlt_eq_true_iff, fastDesc_eq_fastFact_mul_choose] at hSmall
    have htLt : t < Nat.choose (2 * k) k :=
      lt_of_mul_lt_mul_left hSmall (Nat.zero_le _)
    intro n hn
    have hLe := choose_mono_row hk (by omega) hn
    omega
  · rw [Bool.and_eq_true, natBlt_eq_true_iff, natBlt_eq_true_iff] at h
    set m : ℕ := binaryLift steps (fun r => fastDesc r k) (2 * k) (fastFact k * t)
    have hmGe : 2 * k ≤ m := le_binaryLift steps (fun r => fastDesc r k) (2 * k) (fastFact k * t)
    rw [fastDesc_eq_fastFact_mul_choose m k, fastDesc_eq_fastFact_mul_choose (m + 1) k] at h
    have hLo : Nat.choose m k < t := lt_of_mul_lt_mul_left h.1 (Nat.zero_le _)
    have hHi : t < Nat.choose (m + 1) k := lt_of_mul_lt_mul_left h.2 (Nat.zero_le _)
    intro n hn
    by_cases hnm : n ≤ m
    · have hLe := choose_mono_row hk (by omega) hnm
      omega
    · have hGe := choose_mono_row hk (by omega) (by omega : m + 1 ≤ n)
      omega

/-- Division-free cross-multiplied non-membership check via `binaryLift`. -/
def colMissCross (steps : List ℕ) (kOne fTwo dTwo : ℕ) : Bool :=
  let target := fastFact kOne * dTwo
  if natBlt target (fTwo * fastDesc (2 * kOne) kOne) then
    true
  else
    let m := binaryLift steps (fun r => fTwo * fastDesc r kOne) (2 * kOne) target
    natBlt (fTwo * fastDesc m kOne) target &&
      natBlt target (fTwo * fastDesc (m + 1) kOne)

theorem colMissCross_sound {steps : List ℕ} {kOne kTwo nTwo : ℕ}
    (hkOne : 1 ≤ kOne)
    (h : colMissCross steps kOne (fastFact kTwo) (fastDesc nTwo kTwo) = true) :
    ∀ nOne : ℕ, 2 * kOne ≤ nOne → Nat.choose nOne kOne ≠ Nat.choose nTwo kTwo := by
  dsimp only [colMissCross] at h
  have hFactor : fastFact kOne * fastDesc nTwo kTwo =
      (fastFact kTwo * fastFact kOne) * Nat.choose nTwo kTwo := by
    rw [fastDesc_eq_fastFact_mul_choose]; ring
  have hScale : ∀ r : ℕ, fastFact kTwo * fastDesc r kOne =
      (fastFact kTwo * fastFact kOne) * Nat.choose r kOne := by
    intro r; rw [fastDesc_eq_fastFact_mul_choose]; ring
  split_ifs at h with hSmall
  · rw [natBlt_eq_true_iff, hFactor, hScale] at hSmall
    have htLt : Nat.choose nTwo kTwo < Nat.choose (2 * kOne) kOne :=
      lt_of_mul_lt_mul_left hSmall (Nat.zero_le _)
    intro nOne hnOne
    have hLe := choose_mono_row hkOne (by omega) hnOne
    omega
  · rw [Bool.and_eq_true, natBlt_eq_true_iff, natBlt_eq_true_iff] at h
    set m : ℕ := binaryLift steps (fun r => fastFact kTwo * fastDesc r kOne)
      (2 * kOne) (fastFact kOne * fastDesc nTwo kTwo)
    have hmGe : 2 * kOne ≤ m :=
      le_binaryLift steps (fun r => fastFact kTwo * fastDesc r kOne)
        (2 * kOne) (fastFact kOne * fastDesc nTwo kTwo)
    rw [hFactor, hScale m, hScale (m + 1)] at h
    have hLo : Nat.choose m kOne < Nat.choose nTwo kTwo :=
      lt_of_mul_lt_mul_left h.1 (Nat.zero_le _)
    have hHi : Nat.choose nTwo kTwo < Nat.choose (m + 1) kOne :=
      lt_of_mul_lt_mul_left h.2 (Nat.zero_le _)
    intro nOne hnOne
    by_cases hnm : nOne ≤ m
    · have hLe := choose_mono_row hkOne (by omega) hnm
      omega
    · have hGe := choose_mono_row hkOne (by omega) (by omega : m + 1 ≤ nOne)
      omega

def allFromCount : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | cnt + 1, cur, pred => pred cur && allFromCount cnt (cur + 1) pred

theorem allFromCount_sound :
    ∀ {cnt start : ℕ} {pred : ℕ → Bool},
      allFromCount cnt start pred = true →
      ∀ {x : ℕ}, start ≤ x → x < start + cnt → pred x = true
  | 0, _, _, _, _, hLo, hHi => by omega
  | cnt + 1, start, pred, h, x, hLo, hHi => by
      dsimp [allFromCount] at h
      rw [Bool.and_eq_true] at h
      by_cases hEq : x = start
      · subst hEq
        exact h.1
      · exact allFromCount_sound h.2 (by omega) (by omega)

/-! ## Exact Multiplicity of the Seven Sporadic / Lind–Singmaster Values Below `10^10` -/

def tenBillionBound : ℕ := 10000000000

def highMultiplicitySevenSet : Finset ℕ :=
  {120, 210, 1540, 3003, 7140, 11628, 24310}

def isScaledHighMultiplicitySeven (fk d : ℕ) : Bool :=
  (d == fk * 120) || (d == fk * 210) || (d == fk * 1540) || (d == fk * 3003) ||
    (d == fk * 7140) || (d == fk * 11628) || (d == fk * 24310)

theorem isScaledHighMultiplicitySeven_iff (n k : ℕ) :
    isScaledHighMultiplicitySeven (fastFact k) (fastDesc n k) = true ↔
      Nat.choose n k ∈ highMultiplicitySevenSet := by
  have hFkPos : 0 < fastFact k := by
    rw [fastFact_eq_factorial]; exact Nat.factorial_pos k
  have hEq : ∀ v : ℕ, (fastDesc n k == fastFact k * v) = true ↔ Nat.choose n k = v := by
    intro v
    rw [beq_iff_eq, fastDesc_eq_fastFact_mul_choose]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hFkPos h, fun h => by rw [h]⟩
  simp only [isScaledHighMultiplicitySeven, highMultiplicitySevenSet, Bool.or_eq_true, hEq,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

def tenBillionRowCap (k : ℕ) : ℕ :=
  match k with
  | 3 => 3915
  | 4 => 701
  | 5 => 262
  | 6 => 141
  | 7 => 93
  | 8 => 70
  | 9 => 57
  | 10 => 49
  | 11 => 44
  | 12 => 41
  | 13 => 39
  | 14 => 38
  | 15 => 37
  | 16 => 36
  | 17 => 36
  | 18 => 36
  | _ => 0

theorem tenBillionRowCap_ge_two_mul {k : ℕ} (hkThree : 3 ≤ k) (_hkHi : k ≤ 18) :
    2 * k ≤ tenBillionRowCap k := by
  have h : allFromCount 16 3 (fun j => Nat.ble (2 * j) (tenBillionRowCap j)) = true := by
    decide +kernel
  have hJ := allFromCount_sound h hkThree (by omega : k < 3 + 16)
  exact Nat.ble_eq.mp hJ

theorem tenBillionRowCap_exceeds :
    allFromCount 16 3 (fun k =>
      natBlt (fastFact k * tenBillionBound) (fastDesc (tenBillionRowCap k + 1) k)) = true ∧
      natBlt (fastFact 19 * tenBillionBound) (fastDesc 38 19) = true := by
  decide +kernel

theorem col_and_row_le_tenBillionRowCap {n k : ℕ}
    (hkThree : 3 ≤ k) (hLeft : 2 * k ≤ n) (hLe : Nat.choose n k ≤ tenBillionBound) :
    k ≤ 18 ∧ n ≤ tenBillionRowCap k := by
  obtain ⟨hCaps, hNineteen⟩ := tenBillionRowCap_exceeds
  rw [natBlt_eq_true_iff, fastDesc_eq_fastFact_mul_choose] at hNineteen
  have hC19Gt : tenBillionBound < Nat.choose 38 19 :=
    lt_of_mul_lt_mul_left hNineteen (Nat.zero_le _)
  have hkLe : k ≤ 18 := by
    by_contra hGt
    have hkGe : 19 ≤ k := by omega
    have hC19 : Nat.choose 38 19 ≤ Nat.choose (2 * k) k := by
      rcases eq_or_lt_of_le hkGe with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (centralChoose_strictMono hlt)
    have hCn : Nat.choose (2 * k) k ≤ Nat.choose n k :=
      choose_mono_row (by omega) (by omega) hLeft
    omega
  refine ⟨hkLe, ?_⟩
  have hCapBool := allFromCount_sound hCaps hkThree (by omega : k < 3 + 16)
  rw [natBlt_eq_true_iff, fastDesc_eq_fastFact_mul_choose] at hCapBool
  have hCapGt : tenBillionBound < Nat.choose (tenBillionRowCap k + 1) k :=
    lt_of_mul_lt_mul_left hCapBool (Nat.zero_le _)
  have hCapGeK : k ≤ tenBillionRowCap k + 1 := by
    have hTwo := tenBillionRowCap_ge_two_mul hkThree hkLe
    omega
  by_contra hRowGt
  have hGeSucc : tenBillionRowCap k + 1 ≤ n := by omega
  have hMono := choose_mono_row (by omega) hCapGeK hGeSucc
  omega

theorem pascalMultiplicity_eq_two_mul_of_strictLeft_eq {t : ℕ}
    {s : Finset (ℕ × ℕ)} (hLeftEq : strictLeftSolutionSet t = s)
    (hNoCentral : ∀ m : ℕ, 1 ≤ m → Nat.choose (2 * m) m ≠ t) :
    pascalMultiplicity t = 2 * s.card := by
  have hCentZero : (centralSolutionSet t).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨n, m⟩ hm
    simp only [centralSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff] at hm
    exact hNoCentral m hm.1.1 (hm.2 ▸ hm.1.2.2)
  rw [pascalMultiplicity_eq_two_mul_strictLeft_add_central, hLeftEq, hCentZero, Nat.add_zero]

theorem strictLeft_and_noCentral_of_eight_col_cert {t : ℕ}
    (htBound : t < Nat.choose 18 9)
    {s : Finset (ℕ × ℕ)}
    (hsSub : ∀ p ∈ s, 1 ≤ p.2 ∧ 2 * p.2 < p.1 ∧ Nat.choose p.1 p.2 = t)
    (hNoCentralLeEight : ∀ m : ℕ, 1 ≤ m → m ≤ 8 → Nat.choose (2 * m) m ≠ t)
    (hColCover : ∀ k : ℕ, 1 ≤ k → k ≤ 8 →
      (∃ n : ℕ, (n, k) ∈ s) ∨ colMissUnscaled stepsSmall k t = true) :
    strictLeftSolutionSet t = s ∧ (∀ m : ℕ, 1 ≤ m → Nat.choose (2 * m) m ≠ t) := by
  have hNoCent : ∀ m : ℕ, 1 ≤ m → Nat.choose (2 * m) m ≠ t := by
    intro m hmPos
    by_cases hmLe : m ≤ 8
    · exact hNoCentralLeEight m hmPos hmLe
    · have hGe : Nat.choose 18 9 ≤ Nat.choose (2 * m) m := by
        rcases eq_or_lt_of_le (by omega : 9 ≤ m) with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (centralChoose_strictMono hlt)
      omega
  refine ⟨?_, hNoCent⟩
  ext ⟨n, k⟩
  simp only [strictLeftSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff]
  constructor
  · rintro ⟨⟨hkPos, _, hch⟩, hTwoK⟩
    have hkLeEight : k ≤ 8 := by
      by_contra hGt
      have hC9 : Nat.choose 18 9 ≤ Nat.choose (2 * k) k := by
        rcases eq_or_lt_of_le (by omega : 9 ≤ k) with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (centralChoose_strictMono hlt)
      have hCn : Nat.choose (2 * k) k ≤ Nat.choose n k :=
        choose_mono_row hkPos (by omega) (by omega)
      omega
    rcases hColCover k hkPos hkLeEight with ⟨nWit, hnWit⟩ | hMiss
    · obtain ⟨_, hTwoWit, hChWit⟩ := hsSub (nWit, k) hnWit
      have hEqN : n = nWit :=
        choose_row_inj hkPos (by omega) (by omega) (hch.trans hChWit.symm)
      subst hEqN
      exact hnWit
    · exfalso
      exact colMissUnscaled_sound hkPos hMiss n (by omega) hch
  · intro hMem
    obtain ⟨hkPos, hTwoK, hch⟩ := hsSub (n, k) hMem
    exact ⟨⟨hkPos, by omega, hch⟩, hTwoK⟩

def pairwiseNeBool : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && pairwiseNeBool xs

theorem nodup_of_pairwiseNeBool :
    ∀ {xs : List (ℕ × ℕ)}, pairwiseNeBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      dsimp [pairwiseNeBool] at h
      rw [Bool.and_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, nodup_of_pairwiseNeBool h.2⟩
      intro hxMem
      have hNe := List.all_eq_true.mp h.1 x hxMem
      simp at hNe

def checkSporadicListCert (t : ℕ) (wits : List (ℕ × ℕ)) : Bool :=
  pairwiseNeBool wits &&
  natBlt (fastFact 9 * t) (fastDesc 18 9) &&
  wits.all (fun p =>
    Nat.ble 1 p.2 && natBlt (2 * p.2) p.1 && (fastDesc p.1 p.2 == fastFact p.2 * t)) &&
  allFromCount 8 1 (fun m => fastDesc (2 * m) m != fastFact m * t) &&
  allFromCount 8 1 (fun k =>
    wits.any (fun p => p.2 == k) || colMissUnscaled stepsSmall k t)

theorem pascalMultiplicity_of_checkSporadicListCert {t : ℕ} {wits : List (ℕ × ℕ)}
    (hCert : checkSporadicListCert t wits = true) :
    pascalMultiplicity t = 2 * wits.length := by
  simp only [checkSporadicListCert, Bool.and_eq_true] at hCert
  rcases hCert with ⟨⟨⟨⟨hNodupB, htLtB⟩, hAllW⟩, hNoCentB⟩, hColsB⟩
  have hNodup : wits.Nodup := nodup_of_pairwiseNeBool hNodupB
  rw [natBlt_eq_true_iff, fastDesc_eq_fastFact_mul_choose] at htLtB
  have htLt : t < Nat.choose 18 9 := lt_of_mul_lt_mul_left htLtB (Nat.zero_le _)
  let s : Finset (ℕ × ℕ) := wits.toFinset
  have hCardEq : s.card = wits.length := List.toFinset_card_of_nodup hNodup
  rw [← hCardEq]
  have hsSub : ∀ p ∈ s, 1 ≤ p.2 ∧ 2 * p.2 < p.1 ∧ Nat.choose p.1 p.2 = t := by
    intro p hp
    have hpL : p ∈ wits := List.mem_toFinset.mp hp
    have hP := List.all_eq_true.mp hAllW p hpL
    simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true_iff, beq_iff_eq,
      fastDesc_eq_fastFact_mul_choose] at hP
    have hFkPos : 0 < fastFact p.2 := by
      rw [fastFact_eq_factorial]; exact Nat.factorial_pos p.2
    exact ⟨hP.1.1, hP.1.2, Nat.eq_of_mul_eq_mul_left hFkPos hP.2⟩
  have hNoCentLe : ∀ m : ℕ, 1 ≤ m → m ≤ 8 → Nat.choose (2 * m) m ≠ t := by
    intro m hm1 hm8
    have hM := allFromCount_sound hNoCentB hm1 (by omega : m < 1 + 8)
    simp only [bne_iff_ne, ne_eq, fastDesc_eq_fastFact_mul_choose] at hM
    intro hEq
    exact hM (by rw [hEq])
  have hCover : ∀ k : ℕ, 1 ≤ k → k ≤ 8 →
      (∃ n : ℕ, (n, k) ∈ s) ∨ colMissUnscaled stepsSmall k t = true := by
    intro k hk1 hk8
    have hK := allFromCount_sound hColsB hk1 (by omega : k < 1 + 8)
    rw [Bool.or_eq_true] at hK
    rcases hK with hAny | hMiss
    · obtain ⟨⟨nWit, kWit⟩, hpMem, hEqK⟩ := List.any_eq_true.mp hAny
      rw [beq_iff_eq] at hEqK
      dsimp at hEqK
      subst hEqK
      exact Or.inl ⟨nWit, List.mem_toFinset.mpr hpMem⟩
    · exact Or.inr hMiss
  obtain ⟨hLeftEq, hNoCent⟩ :=
    strictLeft_and_noCentral_of_eight_col_cert htLt hsSub hNoCentLe hCover
  exact pascalMultiplicity_eq_two_mul_of_strictLeft_eq hLeftEq hNoCent

/-- **Exact Record Multiplicity `N(3003) = 8`**. -/
theorem pascalMultiplicity_three_thousand_three :
    pascalMultiplicity 3003 = 8 :=
  pascalMultiplicity_of_checkSporadicListCert (t := 3003)
    (wits := [(3003, 1), (78, 2), (15, 5), (14, 6)]) (by decide +kernel)

/-- Exact multiplicity `N(t) = 6` for each of the six sporadic values below `10^10`. -/
theorem pascalMultiplicity_six_sporadics :
    pascalMultiplicity 120 = 6 ∧
    pascalMultiplicity 210 = 6 ∧
    pascalMultiplicity 1540 = 6 ∧
    pascalMultiplicity 7140 = 6 ∧
    pascalMultiplicity 11628 = 6 ∧
    pascalMultiplicity 24310 = 6 :=
  ⟨pascalMultiplicity_of_checkSporadicListCert (t := 120) (wits := [(120, 1), (16, 2), (10, 3)]) (by decide +kernel),
   pascalMultiplicity_of_checkSporadicListCert (t := 210) (wits := [(210, 1), (21, 2), (10, 4)]) (by decide +kernel),
   pascalMultiplicity_of_checkSporadicListCert (t := 1540) (wits := [(1540, 1), (56, 2), (22, 3)]) (by decide +kernel),
   pascalMultiplicity_of_checkSporadicListCert (t := 7140) (wits := [(7140, 1), (120, 2), (36, 3)]) (by decide +kernel),
   pascalMultiplicity_of_checkSporadicListCert (t := 11628) (wits := [(11628, 1), (153, 2), (19, 5)]) (by decide +kernel),
   pascalMultiplicity_of_checkSporadicListCert (t := 24310) (wits := [(24310, 1), (221, 2), (17, 8)]) (by decide +kernel)⟩

/-! ## Complete `10^10` Division-Free Chunked Scan -/

def checkTenBillionPair (n k : ℕ) : Bool :=
  let fk := fastFact k
  let d := fastDesc n k
  if natBlt (fk * tenBillionBound) d || isScaledHighMultiplicitySeven fk d then
    true
  else
    colMissCross stepsColTwoTenBillion 2 fk d &&
      allFromCount (k - 3) 3 (fun kPrev => colMissCross stepsMed kPrev fk d)

private theorem colThreeChunkAlpha_holds :
    allFromCount 1000 6 (fun n => checkTenBillionPair n 3) = true := by decide +kernel

private theorem colThreeChunkBeta_holds :
    allFromCount 1000 1006 (fun n => checkTenBillionPair n 3) = true := by decide +kernel

private theorem colThreeChunkGamma_holds :
    allFromCount 1000 2006 (fun n => checkTenBillionPair n 3) = true := by decide +kernel

private theorem colThreeChunkDelta_holds :
    allFromCount 910 3006 (fun n => checkTenBillionPair n 3) = true := by decide +kernel

private theorem colsFourToEighteen_holds :
    allFromCount 15 4 (fun k =>
      allFromCount (tenBillionRowCap k + 1 - 2 * k) (2 * k) (fun n =>
        checkTenBillionPair n k)) = true := by decide +kernel

theorem checkTenBillionPair_holds {n k : ℕ}
    (hkThree : 3 ≤ k) (hkHi : k ≤ 18) (hnLo : 2 * k ≤ n) (hnHi : n ≤ tenBillionRowCap k) :
    checkTenBillionPair n k = true := by
  by_cases hkEq : k = 3
  · subst hkEq
    have hnCap : n ≤ 3915 := hnHi
    by_cases hA : n < 1006
    · exact allFromCount_sound colThreeChunkAlpha_holds hnLo (by omega)
    · by_cases hB : n < 2006
      · exact allFromCount_sound colThreeChunkBeta_holds (by omega) (by omega)
      · by_cases hC : n < 3006
        · exact allFromCount_sound colThreeChunkGamma_holds (by omega) (by omega)
        · exact allFromCount_sound colThreeChunkDelta_holds (by omega) (by omega)
  · have hkFour : 4 ≤ k := by omega
    have hK := allFromCount_sound colsFourToEighteen_holds hkFour (by omega : k < 4 + 15)
    exact allFromCount_sound hK hnLo (by omega : n < 2 * k + (tenBillionRowCap k + 1 - 2 * k))

theorem no_two_nontrivial_leftColumns_of_not_mem_seven {t : ℕ}
    (htLe : t ≤ tenBillionBound) (htNotMem : t ∉ highMultiplicitySevenSet)
    {nOne kOne nTwo kTwo : ℕ}
    (hOne : (nOne, kOne) ∈ leftHalfSolutionSet t)
    (hTwo : (nTwo, kTwo) ∈ leftHalfSolutionSet t)
    (hkOneGe : 2 ≤ kOne) (hkLt : kOne < kTwo) :
    False := by
  simp only [leftHalfSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff] at hOne hTwo
  have hkTwoThree : 3 ≤ kTwo := by omega
  obtain ⟨hkTwoLe, hnTwoLe⟩ :=
    col_and_row_le_tenBillionRowCap hkTwoThree hTwo.2 (hTwo.1.2.2 ▸ htLe)
  have hPairValid := checkTenBillionPair_holds hkTwoThree hkTwoLe hTwo.2 hnTwoLe
  dsimp only [checkTenBillionPair] at hPairValid
  have hCondFalse :
      (natBlt (fastFact kTwo * tenBillionBound) (fastDesc nTwo kTwo) ||
        isScaledHighMultiplicitySeven (fastFact kTwo) (fastDesc nTwo kTwo)) = false := by
    rw [Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · cases hA : natBlt (fastFact kTwo * tenBillionBound) (fastDesc nTwo kTwo)
      · rfl
      · exfalso
        rw [natBlt_eq_true_iff, fastDesc_eq_fastFact_mul_choose, hTwo.1.2.2] at hA
        have hGt := lt_of_mul_lt_mul_left hA (Nat.zero_le _)
        omega
    · cases hB : isScaledHighMultiplicitySeven (fastFact kTwo) (fastDesc nTwo kTwo)
      · rfl
      · exfalso
        have hIn := (isScaledHighMultiplicitySeven_iff nTwo kTwo).mp hB
        rw [hTwo.1.2.2] at hIn
        exact htNotMem hIn
  change (if (natBlt (fastFact kTwo * tenBillionBound) (fastDesc nTwo kTwo) ||
    isScaledHighMultiplicitySeven (fastFact kTwo) (fastDesc nTwo kTwo)) = true then true else _) = true
    at hPairValid
  rw [hCondFalse] at hPairValid
  dsimp at hPairValid
  rw [Bool.and_eq_true] at hPairValid
  have hEqT : Nat.choose nOne kOne = Nat.choose nTwo kTwo :=
    hOne.1.2.2.trans hTwo.1.2.2.symm
  by_cases hkOneEqTwo : kOne = 2
  · subst hkOneEqTwo
    exact colMissCross_sound (by omega) hPairValid.1 nOne hOne.2 hEqT
  · have hkOneGeThree : 3 ≤ kOne := by omega
    have hMissPrev :=
      allFromCount_sound hPairValid.2 hkOneGeThree (by omega : kOne < 3 + (kTwo - 3))
    exact colMissCross_sound (by omega) hMissPrev nOne hOne.2 hEqT

theorem pascalMultiplicity_le_four_of_not_mem_seven {t : ℕ}
    (htTwo : 2 ≤ t) (htLe : t ≤ tenBillionBound) (htNotMem : t ∉ highMultiplicitySevenSet) :
    pascalMultiplicity t ≤ 4 := by
  by_cases hTwoEq : t = 2
  · subst hTwoEq
    have hCard : pascalMultiplicity 2 = 1 := by decide
    omega
  let sGeTwo : Finset (ℕ × ℕ) := (strictLeftSolutionSet t).filter (fun p => 2 ≤ p.2)
  let sEqOne : Finset (ℕ × ℕ) := (strictLeftSolutionSet t).filter (fun p => p.2 = 1)
  have hEqOneCard : sEqOne.card ≤ 1 := by
    rw [Finset.card_le_one]
    rintro ⟨nA, kA⟩ hA ⟨nB, kB⟩ hB
    simp only [sEqOne, strictLeftSolutionSet, Finset.mem_filter] at hA hB
    apply leftHalf_col_inj
    · simp only [leftHalfSolutionSet, Finset.mem_filter]; exact ⟨hA.1.1, by omega⟩
    · simp only [leftHalfSolutionSet, Finset.mem_filter]; exact ⟨hB.1.1, by omega⟩
    · dsimp; omega
  have hGeTwoCard : sGeTwo.card ≤ 1 := by
    rw [Finset.card_le_one]
    rintro ⟨nA, kA⟩ hA ⟨nB, kB⟩ hB
    simp only [sGeTwo, strictLeftSolutionSet, Finset.mem_filter] at hA hB
    have hMemLA : (nA, kA) ∈ leftHalfSolutionSet t := by
      simp only [leftHalfSolutionSet, Finset.mem_filter]; exact ⟨hA.1.1, by omega⟩
    have hMemLB : (nB, kB) ∈ leftHalfSolutionSet t := by
      simp only [leftHalfSolutionSet, Finset.mem_filter]; exact ⟨hB.1.1, by omega⟩
    rcases lt_trichotomy kA kB with hlt | hEqK | hgt
    · exact False.elim (no_two_nontrivial_leftColumns_of_not_mem_seven htLe htNotMem hMemLA hMemLB hA.2 hlt)
    · exact leftHalf_col_inj hMemLA hMemLB hEqK
    · exact False.elim (no_two_nontrivial_leftColumns_of_not_mem_seven htLe htNotMem hMemLB hMemLA hB.2 hgt)
  have hStrictUnion : strictLeftSolutionSet t = sEqOne ∪ sGeTwo := by
    ext ⟨n, k⟩
    simp only [Finset.mem_union, sEqOne, sGeTwo, strictLeftSolutionSet, Finset.mem_filter,
      mem_pascalSolutionSet_iff]
    constructor
    · rintro ⟨⟨hk, hlt, hch⟩, hTwoK⟩
      by_cases hkOne : k = 1
      · exact Or.inl ⟨⟨⟨hk, hlt, hch⟩, hTwoK⟩, hkOne⟩
      · exact Or.inr ⟨⟨⟨hk, hlt, hch⟩, hTwoK⟩, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hCentLe := card_centralSolutionSet_le_one t
  by_cases hCentZero : (centralSolutionSet t).card = 0
  · have hCardStrict : (strictLeftSolutionSet t).card ≤ 2 := by
      rw [hStrictUnion]
      exact le_trans (Finset.card_union_le _ _) (by omega)
    rw [pascalMultiplicity_eq_two_mul_strictLeft_add_central, hCentZero]
    omega
  · have hCentOne : (centralSolutionSet t).card = 1 := by omega
    obtain ⟨m, hmPos, hmCh⟩ := (card_centralSolutionSet_eq_one_iff t).mp hCentOne
    have hmGeTwo : 2 ≤ m := by
      by_contra hNotTwo
      have hmEqOne : m = 1 := by omega
      subst hmEqOne
      norm_num at hmCh
      omega
    have hCentLeft : (2 * m, m) ∈ leftHalfSolutionSet t := by
      simp only [leftHalfSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff]
      exact ⟨⟨by omega, by omega, hmCh⟩, by omega⟩
    have hsGeTwoEmpty : sGeTwo = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨n, k⟩ hnk
      simp only [sGeTwo, strictLeftSolutionSet, Finset.mem_filter] at hnk
      have hnkLeft : (n, k) ∈ leftHalfSolutionSet t := by
        simp only [leftHalfSolutionSet, Finset.mem_filter]; exact ⟨hnk.1.1, by omega⟩
      rcases lt_trichotomy k m with hlt | hEqK | hgt
      · exact no_two_nontrivial_leftColumns_of_not_mem_seven htLe htNotMem hnkLeft hCentLeft hnk.2 hlt
      · have hPairEq := leftHalf_col_inj hnkLeft hCentLeft hEqK
        simp only [Prod.mk.injEq] at hPairEq
        omega
      · exact no_two_nontrivial_leftColumns_of_not_mem_seven htLe htNotMem hCentLeft hnkLeft hmGeTwo hgt
    rw [pascalMultiplicity_eq_two_mul_strictLeft_add_central, hCentOne, hStrictUnion,
      hsGeTwoEmpty, Finset.union_empty]
    omega

/-- **Complete `10^10` (`10,000,000,000`) Pascal Multiplicity Classification Theorem**:
For every integer `2 ≤ t ≤ 10^10`:
1. `pascalMultiplicity t ≤ 8`,
2. `5 ≤ pascalMultiplicity t ↔ t ∈ {120, 210, 1540, 3003, 7140, 11628, 24310}`,
3. `7 ≤ pascalMultiplicity t ↔ t = 3003`,
4. `pascalMultiplicity t ≠ 5 ∧ pascalMultiplicity t ≠ 7`. -/
theorem ten_billion_multiplicity_classification {t : ℕ}
    (htTwo : 2 ≤ t) (htLe : t ≤ tenBillionBound) :
    pascalMultiplicity t ≤ 8 ∧
      (5 ≤ pascalMultiplicity t ↔ t ∈ highMultiplicitySevenSet) ∧
      (7 ≤ pascalMultiplicity t ↔ t = 3003) ∧
      pascalMultiplicity t ≠ 5 ∧
      pascalMultiplicity t ≠ 7 := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := pascalMultiplicity_six_sporadics
  have hEight := pascalMultiplicity_three_thousand_three
  by_cases hMem : t ∈ highMultiplicitySevenSet
  · simp only [highMultiplicitySevenSet, Finset.mem_insert, Finset.mem_singleton] at hMem ⊢
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · have hLeFour := pascalMultiplicity_le_four_of_not_mem_seven htTwo htLe hMem
    have hNeThreeThousandThree : t ≠ 3003 := by
      rintro rfl
      exact hMem (by simp [highMultiplicitySevenSet])
    refine ⟨by omega, ⟨fun hGe => absurd hGe (by omega), fun hIn => absurd hIn hMem⟩,
      ⟨fun hGe => absurd hGe (by omega), fun hEq => absurd hEq hNeThreeThousandThree⟩,
      by omega, by omega⟩

/-! ## Central Binomial Multiplicity-Three Census Through `m = 34` (`C(68, 34) > 2.84 × 10^19`) -/

def centralBracketList (m : ℕ) : List ℕ :=
  match m with
  | 2 => []
  | 3 => [6]
  | 4 => [12, 8]
  | 5 => [22, 12, 10]
  | 6 => [43, 18, 13, 12]
  | 7 => [83, 28, 18, 15, 14]
  | 8 => [160, 43, 25, 19, 17, 16]
  | 9 => [312, 67, 34, 24, 20, 18, 18]
  | 10 => [608, 104, 47, 31, 25, 22, 20, 20]
  | 11 => [1188, 162, 65, 40, 30, 26, 23, 22, 22]
  | 12 => [2326, 254, 91, 52, 37, 31, 27, 25, 24, 24]
  | 13 => [4561, 397, 127, 67, 46, 37, 31, 29, 27, 26, 26]
  | 14 => [8957, 623, 177, 88, 57, 44, 37, 33, 30, 29, 28, 28]
  | 15 => [17613, 977, 248, 115, 71, 53, 43, 37, 34, 32, 31, 30, 30]
  | 16 => [34672, 1534, 348, 150, 89, 63, 50, 43, 38, 36, 34, 33, 32, 32]
  | 17 => [68317, 2411, 487, 196, 111, 76, 59, 49, 43, 40, 37, 36, 35, 34, 34]
  | 18 => [134723, 3791, 684, 257, 139, 92, 69, 57, 49, 44, 41, 39, 37, 36, 36, 36]
  | 19 => [265877, 5964, 961, 337, 174, 111, 81, 65, 55, 49, 45, 42, 41, 39, 38, 38, 38]
  | 20 => [525065, 9387, 1350, 442, 217, 134, 96, 75, 63, 55, 50, 46, 44, 42, 41, 40, 40, 40]
  | 21 => [1037553, 14782, 1897, 580, 272, 163, 113, 87, 72, 62, 55, 51, 48, 46, 44, 43, 42, 42, 42]
  | 22 => [2051389, 23285, 2667, 761, 341, 197, 134, 101, 81, 69, 61, 56, 52, 49, 47, 46, 45, 44, 44, 44]
  | 23 => [4057938, 36693, 3750, 999, 427, 239, 158, 116, 93, 78, 68, 61, 57, 53, 51, 49, 48, 47, 46, 46, 46]
  | 24 => [8030891, 57839, 5275, 1312, 536, 290, 187, 135, 106, 88, 76, 68, 62, 58, 55, 52, 51, 50, 49, 48, 48, 48]
  | 25 => [15900353, 91197, 7423, 1724, 673, 352, 221, 156, 120, 99, 84, 74, 68, 63, 59, 56, 54, 53, 52, 51, 50, 50, 50]
  | 26 => [31493445, 143832, 10446, 2266, 844, 427, 262, 182, 138, 111, 94, 82, 74, 68, 64, 60, 58, 56, 54, 53, 53, 52, 52, 52]
  | 27 => [62400952, 226901, 14703, 2978, 1060, 519, 310, 211, 157, 125, 104, 91, 81, 74, 69, 65, 62, 59, 58, 56, 55, 55, 54, 54, 54]
  | 28 => [123682582, 358025, 20700, 3915, 1331, 631, 367, 245, 180, 141, 116, 100, 89, 80, 74, 69, 66, 63, 61, 59, 58, 57, 57, 56, 56, 56]
  | 29 => [245223435, 565044, 29147, 5147, 1671, 766, 435, 284, 205, 159, 130, 111, 97, 87, 80, 75, 70, 67, 65, 63, 61, 60, 59, 58, 58, 58, 58]
  | 30 => [486342640, 891940, 41047, 6769, 2099, 931, 516, 331, 235, 180, 145, 122, 106, 95, 86, 80, 75, 72, 69, 66, 64, 63, 62, 61, 60, 60, 60, 60]
  | 31 => [964809155, 1408212, 57813, 8902, 2638, 1132, 611, 384, 269, 203, 162, 135, 117, 103, 94, 86, 81, 76, 73, 70, 68, 66, 65, 64, 63, 62, 62, 62, 62]
  | 32 => [1914483816, 2223694, 81438, 11709, 3314, 1376, 725, 447, 308, 229, 181, 150, 128, 113, 101, 93, 86, 81, 77, 74, 72, 70, 68, 67, 66, 65, 64, 64, 64, 64]
  | 33 => [3799849585, 3511975, 114731, 15402, 4164, 1674, 860, 520, 352, 259, 202, 166, 140, 123, 110, 100, 92, 87, 82, 78, 75, 73, 71, 70, 69, 68, 67, 66, 66, 66, 66]
  | 34 => [7543612063, 5547449, 161654, 20263, 5233, 2035, 1020, 605, 403, 293, 226, 183, 154, 134, 119, 108, 99, 92, 87, 83, 80, 77, 75, 73, 72, 70, 70, 69, 68, 68, 68, 68]
  | _ => []

def checkBracketListFrom : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | kCur, fm, dm, w :: rest =>
      checkDirectBracket kCur fm dm w && checkBracketListFrom (kCur + 1) fm dm rest

theorem checkBracketListFrom_sound :
    ∀ {kCur kTwo nTwo : ℕ} {ws : List ℕ},
      1 ≤ kCur →
      checkBracketListFrom kCur (fastFact kTwo) (fastDesc nTwo kTwo) ws = true →
      ∀ {k : ℕ}, kCur ≤ k → k < kCur + ws.length →
      ∀ n : ℕ, 2 * k ≤ n → Nat.choose n k ≠ Nat.choose nTwo kTwo
  | _, _, _, [], _, _, _, hkLo, hkHi => by simp at hkHi; omega
  | kCur, kTwo, nTwo, w :: rest, hkPos, h, k, hkLo, hkHi => by
      dsimp [checkBracketListFrom] at h
      rw [Bool.and_eq_true] at h
      by_cases hEq : k = kCur
      · subst hEq
        exact checkDirectBracket_sound hkPos h.1
      · refine checkBracketListFrom_sound (by omega) h.2 (by omega) ?_
        simp only [List.length_cons] at hkHi
        omega

def allCentralDirectValid : Bool :=
  allFromCount 33 2 (fun m =>
    let ws := centralBracketList m
    (ws.length == m - 2) &&
      checkBracketListFrom 2 (fastFact m) (fastDesc (2 * m) m) ws)

theorem allCentralDirectValid_holds :
    allCentralDirectValid = true := by
  decide +kernel

/-- **Central Binomial Exact Multiplicity-Three Theorem (`2 ≤ m ≤ 34`)**:
Every central binomial coefficient `C(2m, m)` for `2 ≤ m ≤ 34` (reaching
`C(68, 34) = 28,453,041,475,240,576,740 > 2.84 × 10^19`) has exact Pascal multiplicity `3`. -/
theorem pascalMultiplicity_centralChoose_eq_three {m : ℕ}
    (hmTwo : 2 ≤ m) (hmHi : m ≤ 34) :
    pascalMultiplicity (Nat.choose (2 * m) m) = 3 := by
  set t : ℕ := Nat.choose (2 * m) m
  have htGeSix : 6 ≤ t := by
    have hSix : (6 : ℕ) = Nat.choose (2 * 2) 2 := by decide
    rw [hSix]
    rcases eq_or_lt_of_le hmTwo with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (centralChoose_strictMono hlt)
  have hCentOne : (centralSolutionSet t).card = 1 :=
    (card_centralSolutionSet_eq_one_iff t).mpr ⟨m, by omega, rfl⟩
  have hMValid :=
    allFromCount_sound allCentralDirectValid_holds hmTwo (by omega : m < 2 + 33)
  dsimp only at hMValid
  change (_ && _) = true at hMValid
  rw [Bool.and_eq_true, beq_iff_eq] at hMValid
  have hStrictSingleton : strictLeftSolutionSet t = {(t, 1)} := by
    ext ⟨n, k⟩
    simp only [strictLeftSolutionSet, Finset.mem_filter, mem_pascalSolutionSet_iff,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hkPos, _, hch⟩, hTwoK⟩
      by_cases hkOne : k = 1
      · subst hkOne
        rw [Nat.choose_one_right] at hch
        exact ⟨hch, rfl⟩
      · exfalso
        have hkLtM : k < m := by
          by_contra hGeM
          have hC : Nat.choose (2 * m) m ≤ Nat.choose (2 * k) k := by
            rcases eq_or_lt_of_le (by omega : m ≤ k) with rfl | hlt
            · exact le_refl _
            · exact le_of_lt (centralChoose_strictMono hlt)
          have hStrict : Nat.choose (2 * k) k < Nat.choose n k :=
            choose_strictMono_row hkPos (by omega) hTwoK
          omega
        have hkHi : k < 2 + (centralBracketList m).length := by
          rw [hMValid.1]; omega
        exact checkBracketListFrom_sound (by omega) hMValid.2 (by omega : 2 ≤ k) hkHi n
          (by omega) hch
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨by omega, by omega, Nat.choose_one_right t⟩, by omega⟩
  rw [pascalMultiplicity_eq_two_mul_strictLeft_add_central, hCentOne, hStrictSingleton,
    Finset.card_singleton]

end TruthMines.SingmasterConjecture
