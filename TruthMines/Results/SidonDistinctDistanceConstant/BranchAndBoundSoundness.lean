module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Verification.PureKernelStreamSoundness
public import TruthMines.Results.SidonDistinctDistanceConstant.CertificateChecker
public import TruthMines.Results.SidonDistinctDistanceConstant.LindstromDifferenceBound

/-!
# Bitmask Branch-and-Bound Checker and Pure-Kernel Soundness

Proves pure-kernel soundness of the Mathlib-free bitmask certificate tree verifier
(`verifyMaskTree`) over positive Sidon finite sets `F ⊆ ℕ⁺` (`certScale = 10^{12}`,
`leafStepCutoff = 90`, `explicitTailCutoff = 8000`, `midBlockCutoff = 32000`):

* **Exact `O(1)` bitmask conflict and free-difference certification (`allBitsSet`, `skipOnes`)**:
  `usedMask` records pairwise differences `{x - y : y < x ∈ chosen}` and `conflictMask` records
  excluded candidates `{s + d : s ∈ chosen, d ∈ usedDiffs}`, replacing witness lists by constant-time
  bit-range masks and deterministic greedy lower-bound closure (`leafLoop`).
* **Shifted and telescoping Lindström bounds (`checkLindList`, `checkTailList`)**:
  combines `(aFirst - 1) + lindstromLower m`, `aFirst + fdSum`, `prevA + g`, and
  `lindstromLower n` across the first `90` indices with exact elementwise Lindström bounds on
  `[91, 8000]` and two-block odd-order telescoping (`halfOrder = 50` on `[8001, 32000]` and
  `halfOrder = 150` on `[32001, ∞)`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant

/-! ## Fixed-Point, Bitmask, and Table Soundness -/

export TruthMines.Core.Verification.PureKernelStream (
  withNat_eq withVal_eq maxNat_eq_max
  bitIsSet_iff_testBit allBitsSet_sound skipOnes_ge_and_set
  addNewDiffs_testBit shiftOrList_testBit
)

theorem one_div_le_recipUpper_div_scale {x : ℕ} (hx : 1 ≤ x) :
    (1 : ℝ) / (x : ℝ) ≤ (recipUpper x : ℝ) / (certScale : ℝ) :=
  TruthMines.Core.Verification.PureKernelStream.one_div_le_recipUpperScale_div_scale (by unfold certScale; decide) hx

theorem one_div_le_recipUpper_of_le {lb x : ℕ} (hlb : 1 ≤ lb) (hle : lb ≤ x) :
    (1 : ℝ) / (x : ℝ) ≤ (recipUpper lb : ℝ) / (certScale : ℝ) :=
  TruthMines.Core.Verification.PureKernelStream.one_div_le_recipUpperScale_of_le
    (by unfold certScale; decide) hlb hle

private theorem sum_div_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

/-- Verifies `lindList` against `lindstromLower (k + 1)`. -/
def checkLindList : ℕ → List ℕ → Bool
  | _, [] => true
  | k, l :: ls => Nat.ble l (lindstromLower (k + 1)) && checkLindList (k + 1) ls

/-- Remaining list of Lindström element lower bounds starting from `(k + 1)`. -/
def LindRemValid : ℕ → List ℕ → Prop
  | _, [] => True
  | k, l :: ls => l ≤ lindstromLower (k + 1) ∧ LindRemValid (k + 1) ls

theorem checkLindList_sound :
    ∀ (k : ℕ) (ls : List ℕ), checkLindList k ls = true → LindRemValid k ls
  | _, [], _ => trivial
  | k, l :: ls, h => by
    simp only [checkLindList, Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1, checkLindList_sound (k + 1) ls h.2⟩

/-- Scaled upper bound (`⌈(100/99)*(24000/(7950*31950))*10^{12}⌉ + ⌈(300/299)*(1/31850)*10^{12}⌉`)
on the two-block telescoping tail for `0`-indexed positions `i ≥ 8000`. -/
def asymptoticTailScaled : ℕ := 126943858

def fastStepBound (k r : Nat) : Nat :=
  if Nat.ble 1 r && Nat.blt r k then
    withVal (Nat.sub (Nat.mul r k) (Nat.div (Nat.mul r (Nat.add r 1)) 2)) fun t =>
    withVal (Nat.mul (Nat.mul 6 r) (Nat.add r 1)) fun den =>
    let num := Nat.add (Nat.mul (Nat.mul 6 t) (Nat.add t 1))
      (Nat.mul (Nat.mul (Nat.mul (Nat.sub r 1) r) (Nat.add r 1)) (Nat.add r 2))
    Nat.add 1 (Nat.div (Nat.sub (Nat.add num den) 1) den)
  else 1

private theorem fastStepBound_eq (k r : ℕ) : fastStepBound k r = lindstromStepBound k r := by
  unfold fastStepBound lindstromStepBound
  have hdiv : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
  simp only [withVal_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, hdiv]

def fastLowerWithRoot (k root : Nat) : Nat :=
  withVal (Nat.add 1 (Nat.div (Nat.mul k (Nat.sub k 1)) 2)) fun b0 =>
  withVal (fastStepBound k (Nat.sub root 1)) fun b1 =>
  withVal (fastStepBound k root) fun b2 =>
  withVal (fastStepBound k (Nat.add root 1)) fun b3 =>
  withVal (fastStepBound k (Nat.add root 2)) fun b4 =>
    maxNat b0 (maxNat (maxNat b1 b2) (maxNat b3 b4))

private theorem fastLowerWithRoot_pos (k root : ℕ) : 1 ≤ fastLowerWithRoot k root := by
  unfold fastLowerWithRoot
  simp only [withVal_eq, Nat.add_eq, maxNat_eq_max]
  exact le_trans (Nat.le_add_right 1 _) (le_max_left _ _)

private theorem fastLowerWithRoot_le_elemAt {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {i : ℕ} (hi : i < F.card) (root : ℕ) :
    fastLowerWithRoot (i + 1) root ≤ elemAt F i := by
  let prefixSet := (Finset.range (i + 1)).image (elemAt F)
  have hsub : prefixSet ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    exact elemAt_mem (by omega)
  have hinj : Set.InjOn (elemAt F) (Finset.range (i + 1) : Set ℕ) := by
    intro u hu v hv heq
    simp only [Finset.mem_coe, Finset.mem_range] at hu hv
    rcases lt_trichotomy u v with hlt | h | hgt
    · exact absurd heq (ne_of_lt (elemAt_strictMono hlt (by omega)))
    · exact h
    · exact absurd heq (ne_of_gt (elemAt_strictMono hgt (by omega)))
  have hcard : prefixSet.card = i + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsidon_pre : IsPositiveSidonFinset prefixSet := isPositiveSidonFinset_subset hF hsub
  have hlast_le : elemAt prefixSet (prefixSet.card - 1) ≤ elemAt F i := by
    have hmem : elemAt prefixSet (prefixSet.card - 1) ∈ prefixSet := elemAt_mem (by omega)
    rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
    rw [Finset.mem_range] at hu
    rw [← heq]
    exact elemAt_mono (by omega) hi
  have hbin : 1 + (i + 1) * i / 2 ≤ elemAt prefixSet (prefixSet.card - 1) := by
    have hraw := binomial_span_le_elemAt hsidon_pre (u := 0) (m := i) (by omega)
    have hzero_pos : 1 ≤ elemAt prefixSet 0 := elemAt_pos hsidon_pre (by omega)
    have hle_ends : elemAt prefixSet 0 ≤ elemAt prefixSet i := elemAt_mono (Nat.zero_le _) (by omega)
    rw [Nat.zero_add] at hraw
    have hidx : prefixSet.card - 1 = i := by omega
    rw [hidx]
    have hcomm : (i + 1) * i = i * (i + 1) := Nat.mul_comm _ _
    rw [hcomm]
    omega
  have hstep : ∀ r : ℕ, fastStepBound (i + 1) r ≤ elemAt F i := by
    intro r
    rw [fastStepBound_eq, ← hcard]
    exact le_trans (lindstromStepBound_le_last hsidon_pre (by omega) r) hlast_le
  unfold fastLowerWithRoot
  have hdiv : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
  simp only [withVal_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, hdiv, Nat.add_sub_cancel, maxNat_eq_max]
  exact max_le (le_trans hbin hlast_le)
    (max_le (max_le (hstep _) (hstep _)) (max_le (hstep _) (hstep _)))

/-- Sums `recipUpper (fastLowerWithRoot (start + 1) nextRoot)` with `O(1)` incremental root updates. -/
def sumFastInc : Nat → Nat → Nat → Nat → Nat
  | _, _, 0, acc => acc
  | start, root, rem + 1, acc =>
    withVal (Nat.add start 1) fun s1 =>
    withVal (Nat.add root 1) fun r1 =>
    withVal (if Nat.ble (Nat.mul r1 r1) s1 then r1 else root) fun nextRoot =>
    withVal (fastLowerWithRoot s1 nextRoot) fun lb =>
    withVal (Nat.add acc (Nat.div (Nat.sub (Nat.add certScale lb) 1) lb)) fun acc' =>
      sumFastInc s1 nextRoot rem acc'

private theorem sumFastInc_bound {F : Finset ℕ} (hF : IsPositiveSidonFinset F) :
    ∀ (rem start root acc : ℕ),
      (acc : ℝ) / (certScale : ℝ) +
        (∑ i ∈ Finset.Ico start (min F.card (start + rem)), (1 : ℝ) / (elemAt F i : ℝ)) ≤
        (sumFastInc start root rem acc : ℝ) / (certScale : ℝ)
  | 0, start, root, acc => by
    simp only [sumFastInc, Nat.add_zero]
    have hmin : min F.card start ≤ start := min_le_right _ _
    rw [Finset.Ico_eq_empty_of_le hmin, Finset.sum_empty, add_zero]
  | rem + 1, start, root, acc => by
    unfold sumFastInc
    have hdiv : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
    simp only [withVal_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, hdiv]
    let nextRoot := if Nat.ble ((root + 1) * (root + 1)) (start + 1) then root + 1 else root
    let lb := fastLowerWithRoot (start + 1) nextRoot
    let ru := (certScale + lb - 1) / lb
    change (acc : ℝ) / (certScale : ℝ) +
        (∑ i ∈ Finset.Ico start (min F.card (start + (rem + 1))), (1 : ℝ) / (elemAt F i : ℝ)) ≤
      (sumFastInc (start + 1) nextRoot rem (acc + ru) : ℝ) / (certScale : ℝ)
    have ih := sumFastInc_bound hF rem (start + 1) nextRoot (acc + ru)
    have hassoc : start + 1 + rem = start + (rem + 1) := by omega
    rw [hassoc] at ih
    have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
    by_cases hlt : start < F.card
    · have hmin_gt : start < min F.card (start + (rem + 1)) := lt_min hlt (by omega)
      rw [← Finset.insert_Ico_add_one_left_eq_Ico hmin_gt, Finset.sum_insert (by simp)]
      have hru_eq : ru = recipUpper lb := rfl
      have hterm : (1 : ℝ) / (elemAt F start : ℝ) ≤ (ru : ℝ) / (certScale : ℝ) := by
        rw [hru_eq]
        exact one_div_le_recipUpper_of_le (fastLowerWithRoot_pos (start + 1) nextRoot)
          (fastLowerWithRoot_le_elemAt hF hlt nextRoot)
      have hadd_acc : (acc : ℝ) / (certScale : ℝ) + (ru : ℝ) / (certScale : ℝ) =
          ((acc + ru : ℕ) : ℝ) / (certScale : ℝ) := by push_cast; ring
      linarith
    · have hmin_le : min F.card (start + (rem + 1)) ≤ start :=
        le_trans (min_le_left _ _) (Nat.le_of_not_lt hlt)
      have hmin_le2 : min F.card (start + (rem + 1)) ≤ start + 1 := by omega
      rw [Finset.Ico_eq_empty_of_le hmin_le, Finset.sum_empty, add_zero]
      rw [Finset.Ico_eq_empty_of_le hmin_le2, Finset.sum_empty, add_zero] at ih
      have hle_acc : (acc : ℝ) / (certScale : ℝ) ≤ ((acc + ru : ℕ) : ℝ) / (certScale : ℝ) := by
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast (Nat.le_add_right acc ru)
      exact le_trans hle_acc ih

/-- Verifies `tailList` against `asymptoticTailScaled + sumFastInc`. -/
def checkTailList : ℕ → List ℕ → Bool
  | _, [] => true
  | k, [tLast] =>
    Nat.beq k leafStepCutoff &&
    Nat.ble (asymptoticTailScaled +
      sumFastInc leafStepCutoff 9 (explicitTailCutoff - leafStepCutoff) 0) tLast
  | k, t :: tNext :: rest =>
    Nat.ble (tNext + recipUpper (lindstromLower (k + 1))) t &&
    checkTailList (k + 1) (tNext :: rest)

/-- Remaining list of scaled tail bounds starting from index `k`. -/
def TailRemValid : ℕ → List ℕ → Prop
  | _, [] => True
  | k, t :: ts =>
    (∀ F : Finset ℕ, IsPositiveSidonFinset F →
      ∑ i ∈ Finset.Ico k F.card, (1 : ℝ) / (elemAt F i : ℝ) ≤ (t : ℝ) / (certScale : ℝ)) ∧
    TailRemValid (k + 1) ts

private theorem asymptotic_tail_ico_le {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    (hgt : explicitTailCutoff < F.card) :
    ∑ i ∈ Finset.Ico explicitTailCutoff F.card, (1 : ℝ) / (elemAt F i : ℝ) ≤
      (asymptoticTailScaled : ℝ) / (certScale : ℝ) := by
  by_cases hmid : F.card ≤ midBlockCutoff
  · have hsum_eq : Finset.Ico explicitTailCutoff F.card =
        Finset.Ico explicitTailCutoff (explicitTailCutoff + (F.card - explicitTailCutoff)) := by
      rw [Nat.add_sub_of_le (le_of_lt hgt)]
    rw [hsum_eq]
    have htele := odd_order_reciprocal_sum_Ico_le hF (halfOrder := 50) (a := explicitTailCutoff)
      (by omega) (by unfold explicitTailCutoff; omega) (F.card - explicitTailCutoff) (by omega)
    have hsub_le :
        (1 : ℝ) / ((midBlockCutoff - 50 : ℕ) : ℝ) ≤
          (1 : ℝ) / ((explicitTailCutoff + (F.card - explicitTailCutoff) - 50 : ℕ) : ℝ) := by
      apply one_div_le_one_div_of_le
      · have hpos : 0 < explicitTailCutoff + (F.card - explicitTailCutoff) - 50 := by
          unfold explicitTailCutoff at *; omega
        exact_mod_cast hpos
      · have hle_nat : explicitTailCutoff + (F.card - explicitTailCutoff) - 50 ≤
            midBlockCutoff - 50 := by
          unfold explicitTailCutoff midBlockCutoff at *; omega
        exact_mod_cast hle_nat
    have hnum_bound :
        ((2 * 50 : ℕ) : ℝ) / ((2 * 50 - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((explicitTailCutoff - 50 : ℕ) : ℝ) -
            (1 : ℝ) / ((midBlockCutoff - 50 : ℕ) : ℝ)) ≤
          (asymptoticTailScaled : ℝ) / (certScale : ℝ) := by
      unfold explicitTailCutoff midBlockCutoff asymptoticTailScaled certScale
      norm_num
    have hcoeff_nonneg : (0 : ℝ) ≤ ((2 * 50 : ℕ) : ℝ) / ((2 * 50 - 1 : ℕ) : ℝ) := by norm_num
    have hmono := mul_le_mul_of_nonneg_left
      (sub_le_sub_left hsub_le ((1 : ℝ) / ((explicitTailCutoff - 50 : ℕ) : ℝ))) hcoeff_nonneg
    exact le_trans htele (le_trans hmono hnum_bound)
  · have hmid_lt : midBlockCutoff < F.card := Nat.lt_of_not_ge hmid
    have hsplit := (Finset.sum_Ico_consecutive (f := fun i => (1 : ℝ) / (elemAt F i : ℝ))
      (by unfold explicitTailCutoff midBlockCutoff; omega : explicitTailCutoff ≤ midBlockCutoff)
      (le_of_lt hmid_lt)).symm
    rw [hsplit]
    have hlow_eq : midBlockCutoff = explicitTailCutoff + 24000 := by
      unfold midBlockCutoff explicitTailCutoff; norm_num
    have htele_low :
        ∑ i ∈ Finset.Ico explicitTailCutoff midBlockCutoff, (1 : ℝ) / (elemAt F i : ℝ) ≤
          ((2 * 50 : ℕ) : ℝ) / ((2 * 50 - 1 : ℕ) : ℝ) *
            ((1 : ℝ) / ((explicitTailCutoff - 50 : ℕ) : ℝ) -
              (1 : ℝ) / ((midBlockCutoff - 50 : ℕ) : ℝ)) := by
      rw [hlow_eq]
      exact odd_order_reciprocal_sum_Ico_le hF (halfOrder := 50) (a := explicitTailCutoff)
        (by omega) (by unfold explicitTailCutoff; omega) 24000
        (by rw [← hlow_eq]; exact le_of_lt hmid_lt)
    have hhigh_eq : Finset.Ico midBlockCutoff F.card =
        Finset.Ico midBlockCutoff (midBlockCutoff + (F.card - midBlockCutoff)) := by
      rw [Nat.add_sub_of_le (le_of_lt hmid_lt)]
    have htele_high :
        ∑ i ∈ Finset.Ico midBlockCutoff F.card, (1 : ℝ) / (elemAt F i : ℝ) ≤
          ((2 * 150 : ℕ) : ℝ) / ((2 * 150 - 1 : ℕ) : ℝ) *
            ((1 : ℝ) / ((midBlockCutoff - 150 : ℕ) : ℝ)) := by
      rw [hhigh_eq]
      have hraw := odd_order_reciprocal_sum_Ico_le hF (halfOrder := 150) (a := midBlockCutoff)
        (by omega) (by unfold midBlockCutoff; omega) (F.card - midBlockCutoff) (by omega)
      have hnonneg_sub :
          (0 : ℝ) ≤ (1 : ℝ) / ((midBlockCutoff + (F.card - midBlockCutoff) - 150 : ℕ) : ℝ) := by
        positivity
      have hcoeff_pos : (0 : ℝ) ≤ ((2 * 150 : ℕ) : ℝ) / ((2 * 150 - 1 : ℕ) : ℝ) := by norm_num
      have hdrop := mul_le_mul_of_nonneg_left
        (sub_le_self ((1 : ℝ) / ((midBlockCutoff - 150 : ℕ) : ℝ)) hnonneg_sub) hcoeff_pos
      exact le_trans hraw hdrop
    have hnum_both :
        ((2 * 50 : ℕ) : ℝ) / ((2 * 50 - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((explicitTailCutoff - 50 : ℕ) : ℝ) -
            (1 : ℝ) / ((midBlockCutoff - 50 : ℕ) : ℝ)) +
        ((2 * 150 : ℕ) : ℝ) / ((2 * 150 - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((midBlockCutoff - 150 : ℕ) : ℝ)) ≤
          (asymptoticTailScaled : ℝ) / (certScale : ℝ) := by
      unfold explicitTailCutoff midBlockCutoff asymptoticTailScaled certScale
      norm_num
    linarith

theorem checkTailList_sound :
    ∀ (k : ℕ) (ts : List ℕ), checkTailList k ts = true → TailRemValid k ts
  | _, [], _ => trivial
  | k, [tLast], h => by
    simp only [checkTailList, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with ⟨rfl, hle⟩
    refine ⟨?_, trivial⟩
    intro F hF
    have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
    have hinc := sumFastInc_bound hF (explicitTailCutoff - leafStepCutoff) leafStepCutoff 9 0
    have hadd : leafStepCutoff + (explicitTailCutoff - leafStepCutoff) = explicitTailCutoff := by
      unfold leafStepCutoff explicitTailCutoff; omega
    rw [hadd] at hinc
    simp only [Nat.cast_zero, zero_div, zero_add] at hinc
    by_cases hcard_le : F.card ≤ explicitTailCutoff
    · rw [Nat.min_eq_left hcard_le] at hinc
      have hdiv :
          (sumFastInc leafStepCutoff 9 (explicitTailCutoff - leafStepCutoff) 0 : ℝ) /
            (certScale : ℝ) ≤ (tLast : ℝ) / (certScale : ℝ) := by
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast (show sumFastInc leafStepCutoff 9
          (explicitTailCutoff - leafStepCutoff) 0 ≤ tLast by omega)
      exact le_trans hinc hdiv
    · have hcard_gt : explicitTailCutoff < F.card := Nat.lt_of_not_ge hcard_le
      rw [Nat.min_eq_right (le_of_lt hcard_gt)] at hinc
      have hsplit := (Finset.sum_Ico_consecutive (f := fun i => (1 : ℝ) / (elemAt F i : ℝ))
        (by unfold leafStepCutoff explicitTailCutoff; omega : leafStepCutoff ≤ explicitTailCutoff)
        (le_of_lt hcard_gt)).symm
      rw [hsplit]
      have hasymp := asymptotic_tail_ico_le hF hcard_gt
      have htot_real :
          (asymptoticTailScaled : ℝ) / (certScale : ℝ) +
          (sumFastInc leafStepCutoff 9 (explicitTailCutoff - leafStepCutoff) 0 : ℝ) /
            (certScale : ℝ) ≤ (tLast : ℝ) / (certScale : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast hle
      linarith
  | k, t :: tNext :: rest, h => by
    simp only [checkTailList, Bool.and_eq_true, Nat.ble_eq] at h
    have ih := checkTailList_sound (k + 1) (tNext :: rest) h.2
    refine ⟨?_, ih⟩
    intro F hF
    have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
    by_cases hlt : k < F.card
    · rw [← Finset.insert_Ico_add_one_left_eq_Ico hlt, Finset.sum_insert (by simp)]
      have hfirst : (1 : ℝ) / (elemAt F k : ℝ) ≤
          (recipUpper (lindstromLower (k + 1)) : ℝ) / (certScale : ℝ) :=
        one_div_le_recipUpper_of_le (lindstromLower_pos (k + 1)) (lindstromLower_le_elemAt hF hlt)
      have hrest := ih.1 F hF
      have hcomb :
          (recipUpper (lindstromLower (k + 1)) : ℝ) / (certScale : ℝ) +
            (tNext : ℝ) / (certScale : ℝ) ≤ (t : ℝ) / (certScale : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast (show recipUpper (lindstromLower (k + 1)) + tNext ≤ t by omega)
      linarith
    · have hemp : Finset.Ico k F.card = ∅ := Finset.Ico_eq_empty hlt
      rw [hemp, Finset.sum_empty]
      positivity

/-! ## Prefix State, Leaf Loop, and Branch-and-Bound Soundness -/

/-- State invariant connecting a branch-and-bound prefix `(chosen, usedMask, conflictMask)`
to an arbitrary positive Sidon set `F`. -/
structure PrefixStateValid (F : Finset ℕ) (chosen : List ℕ)
    (usedMask conflictMask lastChosen curSum nextCand : ℕ) : Prop where
  hmem : ∀ s ∈ chosen, s ∈ F ∧ 1 ≤ s ∧ s ≤ lastChosen
  hnodup : chosen.Nodup
  hlast_lt : lastChosen < nextCand
  hpos_cand : 1 ≤ nextCand
  hfilter : F.filter (· < nextCand) = chosen.toFinset
  hsum : ∑ s ∈ chosen.toFinset, (1 : ℝ) / (s : ℝ) ≤ (curSum : ℝ) / (certScale : ℝ)
  hused : ∀ d : ℕ, usedMask.testBit d = true →
    ∃ x ∈ chosen, ∃ y ∈ chosen, y < x ∧ x - y = d
  hconf : ∀ z : ℕ, conflictMask.testBit z = true → lastChosen < z → z ∉ F

private theorem elemAt_injective_on (F : Finset ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i < F.card) :
    Set.InjOn (elemAt F) (S : Set ℕ) := by
  intro a ha b hb heq
  simp only [Finset.mem_coe] at ha hb
  rcases lt_trichotomy a b with hlt | h | hgt
  · exact absurd heq (ne_of_lt (elemAt_strictMono hlt (hS b hb)))
  · exact h
  · exact absurd heq (ne_of_gt (elemAt_strictMono hgt (hS a ha)))

private theorem prefixState_card_le {F : Finset ℕ} {chosen : List ℕ}
    {usedMask conflictMask lastChosen curSum nextCand : ℕ}
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand) :
    chosen.length ≤ F.card := by
  have hcard : (F.filter (· < nextCand)).card = chosen.length := by
    rw [hst.hfilter, List.toFinset_card_of_nodup hst.hnodup]
  rw [← hcard]
  exact Finset.card_filter_le F _

private theorem prefixState_elemAt_ge_nextCand {F : Finset ℕ} {chosen : List ℕ}
    {usedMask conflictMask lastChosen curSum nextCand : ℕ}
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand)
    {i : ℕ} (hlo : chosen.length ≤ i) (hhi : i < F.card) :
    nextCand ≤ elemAt F i := by
  by_contra hnot
  rw [not_le] at hnot
  let pre := (Finset.range (i + 1)).image (elemAt F)
  have hsub : pre ⊆ F.filter (· < nextCand) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    exact Finset.mem_filter.mpr ⟨elemAt_mem (by omega),
      lt_of_le_of_lt (elemAt_mono (by omega) hhi) hnot⟩
  have hinj := elemAt_injective_on F (Finset.range (i + 1)) (fun u hu => by
    rw [Finset.mem_range] at hu; omega)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, hst.hfilter,
    List.toFinset_card_of_nodup hst.hnodup] at hle
  omega

private theorem prefixState_image_range_eq {F : Finset ℕ} {chosen : List ℕ}
    {usedMask conflictMask lastChosen curSum nextCand : ℕ}
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand) :
    (Finset.range chosen.length).image (elemAt F) = chosen.toFinset := by
  have hk_le := prefixState_card_le hst
  have hinj := elemAt_injective_on F (Finset.range chosen.length) (fun u hu => by
    rw [Finset.mem_range] at hu; omega)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [← hst.hfilter]
    refine Finset.mem_filter.mpr ⟨elemAt_mem (by omega), ?_⟩
    by_contra hnot
    rw [not_lt] at hnot
    let tailImg := (Finset.Ico i F.card).image (elemAt F)
    have hdisj : Disjoint (F.filter (· < nextCand)) tailImg := by
      rw [Finset.disjoint_left]
      intro y hy htail
      have hlt_y := (Finset.mem_filter.mp hy).2
      rcases Finset.mem_image.mp htail with ⟨j, hj, rfl⟩
      rw [Finset.mem_Ico] at hj
      have hge_y := le_trans hnot (elemAt_mono hj.1 hj.2)
      omega
    have hsub_union : F.filter (· < nextCand) ∪ tailImg ⊆ F := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact (Finset.mem_filter.mp hy1).1
      · rcases Finset.mem_image.mp hy2 with ⟨j, hj, rfl⟩
        exact elemAt_mem (Finset.mem_Ico.mp hj).2
    have hinj_tail := elemAt_injective_on F (Finset.Ico i F.card) (fun j hj =>
      (Finset.mem_Ico.mp hj).2)
    have hcard_u := Finset.card_le_card hsub_union
    rw [Finset.card_union_of_disjoint hdisj, hst.hfilter,
      List.toFinset_card_of_nodup hst.hnodup,
      Finset.card_image_of_injOn hinj_tail, Nat.card_Ico] at hcard_u
    omega
  · rw [List.toFinset_card_of_nodup hst.hnodup, Finset.card_image_of_injOn hinj, Finset.card_range]

private theorem prefixState_split_reciprocalSum {F : Finset ℕ} {chosen : List ℕ}
    {usedMask conflictMask lastChosen curSum nextCand : ℕ}
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand) :
    finsetReciprocalSum F =
      (∑ s ∈ chosen.toFinset, (1 : ℝ) / (s : ℝ)) +
        ∑ i ∈ Finset.Ico chosen.length F.card, (1 : ℝ) / (elemAt F i : ℝ) := by
  have hk_le := prefixState_card_le hst
  rw [finsetReciprocalSum_eq_sum_elemAt F]
  have hrange_eq : Finset.range F.card = Finset.Ico 0 F.card := by ext i; simp
  rw [hrange_eq, ← Finset.sum_Ico_consecutive (f := fun i => (1 : ℝ) / (elemAt F i : ℝ)) (Nat.zero_le chosen.length) hk_le]
  congr 1
  have hrange_k : Finset.Ico 0 chosen.length = Finset.range chosen.length := by ext i; simp
  rw [hrange_k, ← prefixState_image_range_eq hst]
  have hinj := elemAt_injective_on F (Finset.range chosen.length) (fun u hu => by
    rw [Finset.mem_range] at hu; omega)
  exact (Finset.sum_image (f := fun s : ℕ => (1 : ℝ) / (s : ℝ))
    fun a ha b hb h => hinj ha hb h).symm

/-- Any positive difference between elements of `F` strictly above `lastChosen` has bit `0`
(i.e. `false`) in `usedMask`. -/
private theorem usedMask_false_of_above_lastChosen {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen : List ℕ} {usedMask conflictMask lastChosen curSum nextCand : ℕ}
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand)
    {u v : ℕ} (hu : u ∈ F) (hv : v ∈ F) (hlast : lastChosen < u) (huv : u < v) :
    usedMask.testBit (v - u) = false := by
  by_contra hnot
  have htrue : usedMask.testBit (v - u) = true := Bool.eq_true_of_not_eq_false hnot
  rcases hst.hused (v - u) htrue with ⟨x, hx, y, hy, hyx, hdiff⟩
  have hxF := (hst.hmem x hx).1
  have hyF := (hst.hmem y hy).1
  have hx_le := (hst.hmem x hx).2.2
  have heq := diff_inj_of_isPositiveSidonSet hF hyF hxF hu hv hyx huv hdiff
  rcases heq with ⟨_, rfl⟩
  omega

/-- Shifted Lindström lower bound starting from an intermediate index `k` where `aFirst ≤ elemAt F k`. -/
private theorem shifted_from_aFirst_le_elemAt {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {k idx aFirst : ℕ} (haPos : 1 ≤ aFirst) (hk_le : k ≤ idx) (hhi : idx < F.card)
    (haFirst : aFirst ≤ elemAt F k) :
    (aFirst - 1) + lindstromLower (idx - k + 1) ≤ elemAt F idx := by
  let sub := (Finset.Icc k idx).image (elemAt F)
  have hsub_F : sub ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_Icc] at hu
    exact elemAt_mem (by omega)
  have hinj := elemAt_injective_on F (Finset.Icc k idx) (fun u hu => by
    rw [Finset.mem_Icc] at hu; omega)
  have hcard : sub.card = idx - k + 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hgt : ∀ x ∈ sub, aFirst - 1 < x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_Icc] at hu
    have hle_u := le_trans haFirst (elemAt_mono hu.1 (by omega))
    omega
  have hshift := isPositiveSidonFinset_shift (isPositiveSidonFinset_subset hF hsub_F)
    (aFirst - 1) hgt
  let sh := sub.image (fun x => x - (aFirst - 1))
  have hsh_card : sh.card = idx - k + 1 := by
    dsimp [sh]; rw [hshift.2, hcard]
  have hle_last := lindstromLower_le_last hshift.1 (by omega)
  have hlast_mem : elemAt sh (sh.card - 1) ∈ sh := elemAt_mem (by omega)
  rcases Finset.mem_image.mp hlast_mem with ⟨x, hx, heq_sh⟩
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  rw [Finset.mem_Icc] at hu
  have hu_le := elemAt_mono hu.2 hhi
  have hu_gt : aFirst - 1 < elemAt F u := by
    have := le_trans haFirst (elemAt_mono hu.1 (by omega)); omega
  change lindstromLower sh.card ≤ elemAt sh (sh.card - 1) at hle_last
  rw [← heq_sh, hsh_card] at hle_last
  omega

/-- Invariant tracking the `t` smallest positive differences avoiding `usedMask` collected up to
`curD`. -/
def FreeAccValid (usedMask t curD fdSum : ℕ) : Prop :=
  ∃ fs : Finset ℕ,
    fs.card = t ∧
    (∑ x ∈ fs, x = fdSum) ∧
    (∀ x ∈ fs, 1 ≤ x ∧ x < curD) ∧
    (∀ d : ℕ, 1 ≤ d → d < curD → d ∉ fs → usedMask.testBit d = true)

private theorem freeAcc_init (usedMask : ℕ) : FreeAccValid usedMask 0 1 0 :=
  ⟨∅, Finset.card_empty, Finset.sum_empty, fun _ hx => by simp at hx,
    fun _ h1 h2 _ => absurd h2 (by omega)⟩

private theorem freeAcc_step {usedMask t curD fdSum fNext : ℕ}
    (hcur_pos : 1 ≤ curD) (hf : FreeAccValid usedMask t curD fdSum)
    (hle : curD ≤ fNext)
    (hskip : ∀ d : ℕ, curD ≤ d → d < fNext → usedMask.testBit d = true) :
    FreeAccValid usedMask (t + 1) (fNext + 1) (fdSum + fNext) := by
  rcases hf with ⟨fs, hcard, hsum, hpos, hcomp⟩
  have hnot_mem : fNext ∉ fs := fun hmem => by
    have := (hpos fNext hmem).2; omega
  refine ⟨insert fNext fs, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnot_mem, hcard]
  · rw [Finset.sum_insert hnot_mem, hsum]; omega
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · omega
    · have := hpos x hx'; omega
  · intro d hd1 hd_lt hd_not
    have hne : d ≠ fNext := fun h => hd_not (h ▸ Finset.mem_insert_self _ _)
    have hd_not_fs : d ∉ fs := fun h => hd_not (Finset.mem_insert_of_mem h)
    by_cases hlt_cur : d < curD
    · exact hcomp d hd1 hlt_cur hd_not_fs
    · exact hskip d (by omega) (by omega)

private theorem sum_ge_of_freeAccValid {usedMask t curD fdSum : ℕ}
    (hf : FreeAccValid usedMask t curD fdSum) {D : Finset ℕ}
    (hD_card : D.card = t)
    (hD_free : ∀ δ ∈ D, 1 ≤ δ ∧ usedMask.testBit δ = false) :
    fdSum ≤ ∑ δ ∈ D, δ := by
  rcases hf with ⟨fs, hcard, hsum, hpos, hcomp⟩
  let B := fs \ D
  let C := D \ fs
  have hB_eq : (fs ∩ D) ∪ B = fs := by
    ext x; simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hxD : x ∈ D <;> simp [hxD]
  have hC_eq : (fs ∩ D) ∪ C = D := by
    ext x; simp only [C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hxF : x ∈ fs <;> simp [hxF]
  have hdisjB : Disjoint (fs ∩ D) B := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisjC : Disjoint (fs ∩ D) C := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hcardB := Finset.card_union_of_disjoint hdisjB
  have hcardC := Finset.card_union_of_disjoint hdisjC
  rw [hB_eq, hcard] at hcardB
  rw [hC_eq, hD_card] at hcardC
  have hBC_card : B.card = C.card := by omega
  have hB_le : ∑ b ∈ B, b ≤ B.card * (curD - 1) := by
    have hpt : ∀ b ∈ B, b ≤ curD - 1 := fun b hb => by
      have := hpos b (Finset.mem_sdiff.mp hb).1; omega
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hpt
  have hC_ge : C.card * curD ≤ ∑ c ∈ C, c := by
    have hpt : ∀ c ∈ C, curD ≤ c := fun c hc => by
      rcases Finset.mem_sdiff.mp hc with ⟨hcD, hcNot⟩
      obtain ⟨hpos_c, hfalse_c⟩ := hD_free c hcD
      by_contra hlt
      have htrue := hcomp c hpos_c (by omega) hcNot
      rw [hfalse_c] at htrue
      exact Bool.false_ne_true htrue
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hpt
  have hBC_sum : ∑ b ∈ B, b ≤ ∑ c ∈ C, c := by
    have hmul : C.card * (curD - 1) ≤ C.card * curD :=
      Nat.mul_le_mul_left C.card (Nat.sub_le curD 1)
    rw [hBC_card] at hB_le
    exact le_trans hB_le (le_trans hmul hC_ge)
  have hsum_fs := Finset.sum_union hdisjB (f := fun x => x)
  have hsum_D := Finset.sum_union hdisjC (f := fun x => x)
  rw [hB_eq, hsum] at hsum_fs
  rw [hC_eq] at hsum_D
  omega

private theorem telescoping_adj_diffs {F : Finset ℕ} (k : ℕ) :
    ∀ (t : ℕ), k + t < F.card →
      ∑ u ∈ Finset.range t, (elemAt F (k + u + 1) - elemAt F (k + u)) =
        elemAt F (k + t) - elemAt F k
  | 0, _ => by simp
  | t + 1, hlt => by
    rw [Finset.sum_range_succ, telescoping_adj_diffs k t (by omega)]
    have h1 : elemAt F k ≤ elemAt F (k + t) := elemAt_mono (by omega) (by omega)
    have h2 : elemAt F (k + t) ≤ elemAt F (k + (t + 1)) := elemAt_mono (by omega) hlt
    have hassoc : k + t + 1 = k + (t + 1) := by omega
    rw [hassoc]
    omega

private theorem freeAcc_span_le_elemAt {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen : List ℕ} {usedMask conflictMask lastChosen curSum nextCand : ℕ}
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand)
    {t curD fdSum : ℕ} (hf : FreeAccValid usedMask t curD fdSum)
    (hlt : chosen.length + t < F.card) :
    fdSum ≤ elemAt F (chosen.length + t) - elemAt F chosen.length := by
  let k := chosen.length
  let diffFn := fun u : ℕ => elemAt F (k + u + 1) - elemAt F (k + u)
  let D := (Finset.range t).image diffFn
  have hinj : Set.InjOn diffFn (Finset.range t : Set ℕ) := by
    intro u hu v hv heq
    simp only [Finset.mem_coe, Finset.mem_range] at hu hv
    have hu1 : elemAt F (k + u + 1) ∈ F := elemAt_mem (by omega)
    have hu0 : elemAt F (k + u) ∈ F := elemAt_mem (by omega)
    have hv1 : elemAt F (k + v + 1) ∈ F := elemAt_mem (by omega)
    have hv0 : elemAt F (k + v) ∈ F := elemAt_mem (by omega)
    have hlt_u : elemAt F (k + u) < elemAt F (k + u + 1) := elemAt_strictMono (by omega) (by omega)
    have hlt_v : elemAt F (k + v) < elemAt F (k + v + 1) := elemAt_strictMono (by omega) (by omega)
    have hpair := diff_inj_of_isPositiveSidonSet hF hu0 hu1 hv0 hv1 hlt_u hlt_v heq
    have hidx_eq := elemAt_injective_on F (Finset.range F.card)
      (fun i hi => Finset.mem_range.mp hi)
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k + u < F.card)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k + v < F.card))) hpair.1
    omega
  have hD_card : D.card = t := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hD_free : ∀ δ ∈ D, 1 ≤ δ ∧ usedMask.testBit δ = false := by
    intro δ hδ
    rcases Finset.mem_image.mp hδ with ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    have hlt_u : elemAt F (k + u) < elemAt F (k + u + 1) := elemAt_strictMono (by omega) (by omega)
    have hge_next := prefixState_elemAt_ge_nextCand hst (i := k + u) (by omega) (by omega)
    have hlast_lt_u : lastChosen < elemAt F (k + u) := lt_of_lt_of_le hst.hlast_lt hge_next
    dsimp only [diffFn]
    exact ⟨by omega, usedMask_false_of_above_lastChosen hF hst
      (elemAt_mem (by omega)) (elemAt_mem (by omega)) hlast_lt_u hlt_u⟩
  have hle_sum := sum_ge_of_freeAccValid hf hD_card hD_free
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)] at hle_sum
  exact le_trans hle_sum (le_of_eq (telescoping_adj_diffs k t hlt))

private theorem skipConflict_le_of_mem {F : Finset ℕ} {chosen : List ℕ}
    {usedMask conflictMask lastChosen curSum nextCand : ℕ}
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand)
    {lb x : ℕ} (hlast_lt : lastChosen < lb) (hxF : x ∈ F) (hlb : lb ≤ x) :
    (if Nat.ble lb (2 * lastChosen) then
      skipOnes conflictMask (2 * lastChosen) (2 * lastChosen + 1 - lb) lb
    else lb) ≤ x := by
  split_ifs with hble
  · obtain ⟨hge, hset⟩ := skipOnes_ge_and_set conflictMask (2 * lastChosen)
      (2 * lastChosen + 1 - lb) lb
    by_contra hlt
    rw [not_le] at hlt
    have hbit := hset x hlb hlt
    exact hst.hconf x hbit (by omega) hxF
  · exact hlb

private theorem leafLoop_sound {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen : List ℕ} {usedMask conflictMask lastChosen curSum nextCand target : ℕ}
    (htarget : 1 ≤ target)
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand)
    {aFirst g : ℕ} (haFirst_pos : 1 ≤ aFirst) (haFirst_gt : lastChosen < aFirst)
    (haFirst_le : chosen.length < F.card → aFirst ≤ elemAt F chosen.length)
    (hg_free : ∀ d : ℕ, 1 ≤ d → d < g → usedMask.testBit d = true) :
    ∀ (lindRem tailRem lindShift : List ℕ) (t prevA fdSum curD acc : ℕ),
      1 ≤ t →
      1 ≤ curD →
      LindRemValid (chosen.length + t) lindRem →
      TailRemValid (chosen.length + t + 1) tailRem →
      LindRemValid t lindShift →
      FreeAccValid usedMask (t - 1) curD fdSum →
      (chosen.length + t - 1 < F.card → prevA ≤ elemAt F (chosen.length + t - 1)) →
      (∑ s ∈ chosen.toFinset, (1 : ℝ) / (s : ℝ)) +
        (∑ i ∈ Finset.Ico chosen.length (min F.card (chosen.length + t)),
          (1 : ℝ) / (elemAt F i : ℝ)) ≤ (acc : ℝ) / (certScale : ℝ) →
      leafLoop conflictMask usedMask lastChosen target aFirst g lindShift
        lindRem tailRem prevA fdSum curD acc = true →
      finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [leafLoop] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [leafLoop] at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [leafLoop] at h
  | lNext :: lindMore, tNext :: tailMore, lsHead :: lsMore,
      t, prevA, fdSum, curD, acc, ht_pos, hcur_pos, hlind, htail, hshift, hfree, hprev, hacc, h => by
    unfold leafLoop at h
    simp only [withNat_eq] at h
    let fNext := if Nat.ble curD lastChosen then
        skipOnes usedMask lastChosen (lastChosen + 1 - curD) curD
      else curD
    let fdSum' := fdSum + fNext
    let lb := maxNat (maxNat (prevA + g) (aFirst + fdSum'))
      (maxNat ((aFirst - 1) + lsHead) lNext)
    let aNext := if Nat.ble lb (2 * lastChosen) then
        skipOnes conflictMask (2 * lastChosen) (2 * lastChosen + 1 - lb) lb
      else lb
    let acc' := acc + recipUpper aNext
    change (if Nat.blt (acc' + tNext) target then true else
      leafLoop conflictMask usedMask lastChosen target aFirst g lsMore
        lindMore tailMore aNext fdSum' (fNext + 1) acc') = true at h
    have hfNext_spec : curD ≤ fNext ∧ ∀ d : ℕ, curD ≤ d → d < fNext → usedMask.testBit d = true := by
      dsimp only [fNext]
      split_ifs with hble
      · exact skipOnes_ge_and_set usedMask lastChosen (lastChosen + 1 - curD) curD
      · exact ⟨le_rfl, fun _ h1 h2 => absurd h2 (not_lt_of_ge h1)⟩
    have hfree' : FreeAccValid usedMask t (fNext + 1) fdSum' := by
      have h1 := freeAcc_step hcur_pos hfree hfNext_spec.1 hfNext_spec.2
      have hsub : t - 1 + 1 = t := by omega
      rw [hsub] at h1
      exact h1
    have haNext_pos : 1 ≤ aNext := by
      have hlb_ge : aFirst ≤ lb := by
        dsimp only [lb]
        rw [maxNat_eq_max, maxNat_eq_max, maxNat_eq_max]
        have : aFirst ≤ aFirst + fdSum' := Nat.le_add_right _ _
        exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
      dsimp only [aNext]
      split_ifs with hble
      · exact le_trans haFirst_pos (le_trans hlb_ge (skipOnes_ge_and_set _ _ _ _).1)
      · exact le_trans haFirst_pos hlb_ge
    have haNext_bound : chosen.length + t < F.card → aNext ≤ elemAt F (chosen.length + t) := by
      intro hlt_card
      have hprev_le := hprev (by omega)
      have haFirst_k := haFirst_le (by omega)
      have hlt_adj : elemAt F (chosen.length + t - 1) < elemAt F (chosen.length + t) :=
        elemAt_strictMono (by omega) hlt_card
      have hlast_prev : lastChosen < elemAt F (chosen.length + t - 1) := by
        have hge := prefixState_elemAt_ge_nextCand hst (i := chosen.length + t - 1) (by omega) (by omega)
        exact lt_of_lt_of_le hst.hlast_lt hge
      have hdiff_false := usedMask_false_of_above_lastChosen hF hst
        (elemAt_mem (by omega)) (elemAt_mem hlt_card) hlast_prev hlt_adj
      have hg_le_diff : g ≤ elemAt F (chosen.length + t) - elemAt F (chosen.length + t - 1) := by
        by_contra hlt_g
        have htrue := hg_free (elemAt F (chosen.length + t) - elemAt F (chosen.length + t - 1)) (by omega) (by omega)
        rw [hdiff_false] at htrue
        exact Bool.false_ne_true htrue
      have hb1 : prevA + g ≤ elemAt F (chosen.length + t) := by omega
      have hspan := freeAcc_span_le_elemAt hF hst hfree' hlt_card
      have hb2 : aFirst + fdSum' ≤ elemAt F (chosen.length + t) := by omega
      have hsh := shifted_from_aFirst_le_elemAt hF haFirst_pos (k := chosen.length)
        (idx := chosen.length + t) (by omega) hlt_card haFirst_k
      have hidx_sub : chosen.length + t - chosen.length + 1 = t + 1 := by omega
      rw [hidx_sub] at hsh
      have hb3 : (aFirst - 1) + lsHead ≤ elemAt F (chosen.length + t) :=
        le_trans (Nat.add_le_add_left hshift.1 _) hsh
      have hb4 : lNext ≤ elemAt F (chosen.length + t) :=
        le_trans hlind.1 (lindstromLower_le_elemAt hF hlt_card)
      have hlb_le : lb ≤ elemAt F (chosen.length + t) := by
        dsimp only [lb]
        rw [maxNat_eq_max, maxNat_eq_max, maxNat_eq_max]
        exact max_le (max_le hb1 hb2) (max_le hb3 hb4)
      have hlb_gt_last : lastChosen < lb := by
        have : aFirst ≤ lb := by
          dsimp only [lb]
          rw [maxNat_eq_max, maxNat_eq_max, maxNat_eq_max]
          exact le_trans (Nat.le_add_right aFirst fdSum')
            (le_trans (le_max_right _ _) (le_max_left _ _))
        exact lt_of_lt_of_le haFirst_gt this
      exact skipConflict_le_of_mem hst hlb_gt_last (elemAt_mem hlt_card) hlb_le
    have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
    have hacc' :
        (∑ s ∈ chosen.toFinset, (1 : ℝ) / (s : ℝ)) +
          (∑ i ∈ Finset.Ico chosen.length (min F.card (chosen.length + (t + 1))),
            (1 : ℝ) / (elemAt F i : ℝ)) ≤ (acc' : ℝ) / (certScale : ℝ) := by
      by_cases hlt_card : chosen.length + t < F.card
      · have hmin1 : min F.card (chosen.length + t) = chosen.length + t :=
          Nat.min_eq_right (le_of_lt hlt_card)
        have hmin2 : min F.card (chosen.length + (t + 1)) = (chosen.length + t) + 1 := by
          have : chosen.length + (t + 1) ≤ F.card := by omega
          rw [Nat.min_eq_right this]; omega
        rw [hmin1] at hacc
        rw [hmin2, Finset.sum_Ico_succ_top (by omega : chosen.length ≤ chosen.length + t)]
        have hterm := one_div_le_recipUpper_of_le haNext_pos (haNext_bound hlt_card)
        have hadd_acc : (acc : ℝ) / (certScale : ℝ) + (recipUpper aNext : ℝ) / (certScale : ℝ) =
            (acc' : ℝ) / (certScale : ℝ) := by
          dsimp only [acc']; push_cast; ring
        linarith
      · have hmin_eq : min F.card (chosen.length + (t + 1)) = min F.card (chosen.length + t) := by
          have h1 : F.card ≤ chosen.length + t := by omega
          have h2 : F.card ≤ chosen.length + (t + 1) := by omega
          rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
        rw [hmin_eq]
        have hle_acc : (acc : ℝ) / (certScale : ℝ) ≤ (acc' : ℝ) / (certScale : ℝ) := by
          apply div_le_div_of_nonneg_right _ hscale_pos
          dsimp only [acc']
          exact_mod_cast (Nat.le_add_right acc (recipUpper aNext))
        exact le_trans hacc hle_acc
    split_ifs at h with hdone
    · rw [Nat.blt_eq] at hdone
      rw [prefixState_split_reciprocalSum hst]
      have hsplit_rem :
          ∑ i ∈ Finset.Ico chosen.length F.card, (1 : ℝ) / (elemAt F i : ℝ) =
            (∑ i ∈ Finset.Ico chosen.length (min F.card (chosen.length + (t + 1))),
              (1 : ℝ) / (elemAt F i : ℝ)) +
            (∑ i ∈ Finset.Ico (min F.card (chosen.length + (t + 1))) F.card,
              (1 : ℝ) / (elemAt F i : ℝ)) := by
        have hk_le := prefixState_card_le hst
        exact (Finset.sum_Ico_consecutive (f := fun i => (1 : ℝ) / (elemAt F i : ℝ))
          (le_min hk_le (by omega)) (min_le_left _ _)).symm
      rw [hsplit_rem]
      have htail_part :
          ∑ i ∈ Finset.Ico (min F.card (chosen.length + (t + 1))) F.card,
            (1 : ℝ) / (elemAt F i : ℝ) ≤ (tNext : ℝ) / (certScale : ℝ) := by
        by_cases hle_c : F.card ≤ chosen.length + (t + 1)
        · rw [Nat.min_eq_left hle_c, Finset.Ico_self, Finset.sum_empty]
          positivity
        · have hgt_c : chosen.length + (t + 1) < F.card := Nat.lt_of_not_ge hle_c
          rw [Nat.min_eq_right (le_of_lt hgt_c)]
          have hassoc : chosen.length + (t + 1) = chosen.length + t + 1 := by omega
          rw [hassoc]
          exact htail.1 F hF
      have hfin_le :
          (acc' : ℝ) / (certScale : ℝ) + (tNext : ℝ) / (certScale : ℝ) ≤
            ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast (show acc' + tNext ≤ target - 1 by omega)
      linarith
    · have hassoc1 : chosen.length + (t + 1) = chosen.length + t + 1 := by omega
      have hassoc2 : chosen.length + (t + 1) - 1 = chosen.length + t := by omega
      exact leafLoop_sound hF htarget hst haFirst_pos haFirst_gt haFirst_le hg_free
        lindMore tailMore lsMore (t + 1) aNext fdSum' (fNext + 1) acc'
        (by omega) (by omega)
        (by rw [hassoc1]; exact hlind.2)
        (by rw [hassoc1]; exact htail.2)
        hshift.2
        (by simpa using hfree')
        (by rw [hassoc2]; exact haNext_bound)
        hacc' h

private theorem checkMaskLeaf_sound {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen : List ℕ} {usedMask conflictMask lastChosen curSum nextCand target : ℕ}
    (htarget : 1 ≤ target)
    (hst : PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand)
    {lindShiftFull lindRem tailRem : List ℕ}
    (hlindFull : LindRemValid 0 lindShiftFull)
    (hlind : LindRemValid chosen.length lindRem)
    (htail : TailRemValid chosen.length tailRem)
    (h : checkMaskLeaf conflictMask usedMask lastChosen target curSum nextCand
      lindShiftFull lindRem tailRem = true) :
    finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
  unfold checkMaskLeaf at h
  have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
  cases tailRem with
  | nil => simp at h
  | cons t0 tail1 =>
    dsimp only at h
    split_ifs at h with ht0
    · rw [Nat.blt_eq] at ht0
      rw [prefixState_split_reciprocalSum hst]
      have h1 := hst.hsum
      have h2 := htail.1 F hF
      have h3 : (curSum : ℝ) / (certScale : ℝ) + (t0 : ℝ) / (certScale : ℝ) ≤
          ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast (show curSum + t0 ≤ target - 1 by omega)
      linarith
    · cases lindRem with
      | nil => simp at h
      | cons l1 lindMore =>
        cases tail1 with
        | nil => simp at h
        | cons t1 tailMore =>
          cases lindShiftFull with
          | nil => simp at h
          | cons ls0 lindShift2 =>
            dsimp only at h
            simp only [withNat_eq] at h
            let req1 := maxNat nextCand l1
            let aFirst := if Nat.ble req1 (2 * lastChosen) then
                skipOnes conflictMask (2 * lastChosen) (2 * lastChosen + 1 - req1) req1
              else req1
            let acc1 := curSum + recipUpper aFirst
            let g := skipOnes usedMask lastChosen lastChosen 1
            change (if Nat.blt (acc1 + t1) target then true
              else leafLoop conflictMask usedMask lastChosen target aFirst g lindShift2
                lindMore tailMore aFirst 0 1 acc1) = true at h
            have hreq1_ge : nextCand ≤ req1 := by
              dsimp only [req1]; rw [maxNat_eq_max]; exact le_max_left _ _
            have haFirst_ge_req : req1 ≤ aFirst := by
              dsimp only [aFirst]
              split_ifs
              · exact (skipOnes_ge_and_set _ _ _ _).1
              · exact le_rfl
            have haFirst_pos : 1 ≤ aFirst :=
              le_trans hst.hpos_cand (le_trans hreq1_ge haFirst_ge_req)
            have haFirst_gt : lastChosen < aFirst :=
              lt_of_lt_of_le hst.hlast_lt (le_trans hreq1_ge haFirst_ge_req)
            have haFirst_le : chosen.length < F.card → aFirst ≤ elemAt F chosen.length := by
              intro hlt_c
              have hge_next := prefixState_elemAt_ge_nextCand hst le_rfl hlt_c
              have hge_l1 := le_trans hlind.1 (lindstromLower_le_elemAt hF hlt_c)
              have hreq_le : req1 ≤ elemAt F chosen.length := by
                dsimp only [req1]; rw [maxNat_eq_max]; exact max_le hge_next hge_l1
              exact skipConflict_le_of_mem hst (lt_of_lt_of_le hst.hlast_lt hreq1_ge)
                (elemAt_mem hlt_c) hreq_le
            have hacc1 :
                (∑ s ∈ chosen.toFinset, (1 : ℝ) / (s : ℝ)) +
                  (∑ i ∈ Finset.Ico chosen.length (min F.card (chosen.length + 1)),
                    (1 : ℝ) / (elemAt F i : ℝ)) ≤ (acc1 : ℝ) / (certScale : ℝ) := by
              by_cases hlt_c : chosen.length < F.card
              · have hmin : min F.card (chosen.length + 1) = chosen.length + 1 :=
                  Nat.min_eq_right (by omega)
                rw [hmin, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
                have hterm := one_div_le_recipUpper_of_le haFirst_pos (haFirst_le hlt_c)
                have hsum_pre := hst.hsum
                have hadd : (curSum : ℝ) / (certScale : ℝ) +
                    (recipUpper aFirst : ℝ) / (certScale : ℝ) = (acc1 : ℝ) / (certScale : ℝ) := by
                  dsimp only [acc1]; push_cast; ring
                linarith
              · have hmin : min F.card (chosen.length + 1) = F.card :=
                  Nat.min_eq_left (by omega)
                have hk_le := prefixState_card_le hst
                have heq_c : F.card = chosen.length := by omega
                rw [hmin, heq_c, Finset.Ico_self, Finset.sum_empty, add_zero]
                have hle_acc : (curSum : ℝ) / (certScale : ℝ) ≤ (acc1 : ℝ) / (certScale : ℝ) := by
                  apply div_le_div_of_nonneg_right _ hscale_pos
                  dsimp only [acc1]
                  exact_mod_cast (Nat.le_add_right curSum (recipUpper aFirst))
                exact le_trans hst.hsum hle_acc
            split_ifs at h with ht1
            · rw [Nat.blt_eq] at ht1
              rw [prefixState_split_reciprocalSum hst]
              have hsplit_rem :
                  ∑ i ∈ Finset.Ico chosen.length F.card, (1 : ℝ) / (elemAt F i : ℝ) =
                    (∑ i ∈ Finset.Ico chosen.length (min F.card (chosen.length + 1)),
                      (1 : ℝ) / (elemAt F i : ℝ)) +
                    (∑ i ∈ Finset.Ico (min F.card (chosen.length + 1)) F.card,
                      (1 : ℝ) / (elemAt F i : ℝ)) := by
                have hk_le := prefixState_card_le hst
                exact (Finset.sum_Ico_consecutive (f := fun i => (1 : ℝ) / (elemAt F i : ℝ))
                  (le_min hk_le (by omega)) (min_le_left _ _)).symm
              rw [hsplit_rem]
              have htail1_bound :
                  ∑ i ∈ Finset.Ico (min F.card (chosen.length + 1)) F.card,
                    (1 : ℝ) / (elemAt F i : ℝ) ≤ (t1 : ℝ) / (certScale : ℝ) := by
                by_cases hle_c : F.card ≤ chosen.length + 1
                · rw [Nat.min_eq_left hle_c, Finset.Ico_self, Finset.sum_empty]; positivity
                · rw [Nat.min_eq_right (le_of_lt (Nat.lt_of_not_ge hle_c))]
                  exact htail.2.1 F hF
              have hfin : (acc1 : ℝ) / (certScale : ℝ) + (t1 : ℝ) / (certScale : ℝ) ≤
                  ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
                rw [← add_div]
                apply div_le_div_of_nonneg_right _ hscale_pos
                exact_mod_cast (show acc1 + t1 ≤ target - 1 by omega)
              linarith
            · have hg_free : ∀ d : ℕ, 1 ≤ d → d < g → usedMask.testBit d = true :=
                (skipOnes_ge_and_set usedMask lastChosen lastChosen 1).2
              exact leafLoop_sound hF htarget hst haFirst_pos haFirst_gt haFirst_le hg_free
                lindMore tailMore lindShift2 1 aFirst 0 1 acc1
                le_rfl le_rfl hlind.2 htail.2.2 hlindFull.2 (freeAcc_init usedMask)
                (by simpa using haFirst_le) hacc1 h

theorem verifyMaskTree_sound {target : ℕ} (htarget : 1 ≤ target)
    {lindShiftFull : List ℕ} (hlindFull : LindRemValid 0 lindShiftFull) :
    ∀ (tree : MaskTree) (F : Finset ℕ), IsPositiveSidonFinset F →
      ∀ (chosen : List ℕ) (usedMask conflictMask lastChosen curSum nextCand : ℕ)
        (lindRem tailRem : List ℕ),
        PrefixStateValid F chosen usedMask conflictMask lastChosen curSum nextCand →
        LindRemValid chosen.length lindRem →
        TailRemValid chosen.length tailRem →
        verifyMaskTree target lindShiftFull tree chosen usedMask conflictMask
          lastChosen curSum nextCand lindRem tailRem = true →
        finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ)
  | .lf, F, hF, chosen, usedMask, conflictMask, lastChosen, curSum, nextCand,
      lindRem, tailRem, hst, hlind, htail, h =>
    checkMaskLeaf_sound hF htarget hst hlindFull hlind htail h
  | .br cand takeChild skipSibling, F, hF, chosen, usedMask, conflictMask,
      lastChosen, curSum, nextCand, lindRem, tailRem, hst, hlind, htail, h => by
    unfold verifyMaskTree at h
    cases lindRem with
    | nil => simp at h
    | cons lHead lindNext =>
      cases tailRem with
      | nil => simp at h
      | cons tZero tailRest =>
        dsimp only at h
        simp only [withNat_eq, Bool.and_eq_true] at h
        have hblt := h.1.1.1
        have hble := h.1.1.2
        have hbits := h.1.2
        have htake := h.2.1
        have hskip := h.2.2
        have hlast_cand : lastChosen < cand := Nat.blt_eq.mp hblt
        have hnext_cand : nextCand ≤ cand := Nat.ble_eq.mp hble
        have hlast_next : lastChosen < nextCand := hst.hlast_lt
        have hgap_none : ∀ z : ℕ, nextCand ≤ z → z < cand → z ∉ F := by
          intro z hlo hhi
          exact hst.hconf z (allBitsSet_sound hbits z hlo hhi) (by omega)
        have hfilter_cand : F.filter (· < cand) = chosen.toFinset := by
          rw [← hst.hfilter]
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxF, hlt⟩
            refine ⟨hxF, ?_⟩
            by_contra hge
            exact hgap_none x (by omega) hlt hxF
          · rintro ⟨hxF, hlt⟩
            exact ⟨hxF, by omega⟩
        by_cases hcandF : cand ∈ F
        · -- Take branch: `cand ∈ F`
          let newDiffs := addNewDiffs cand chosen 0
          let nextUsed := Nat.lor usedMask newDiffs
          let nextConflict := shiftOrList newDiffs chosen
            (Nat.lor conflictMask (Nat.shiftLeft nextUsed cand))
          have hcand_not_chosen : cand ∉ chosen := fun hmem => by
            have := (hst.hmem cand hmem).2.2; omega
          have hnext_mem : ∀ s ∈ cand :: chosen, s ∈ F ∧ 1 ≤ s ∧ s ≤ cand := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨hcandF, by omega, le_rfl⟩
            · obtain ⟨h1, h2, h3⟩ := hst.hmem s hs'
              exact ⟨h1, h2, by omega⟩
          have hnext_nodup : (cand :: chosen).Nodup :=
            List.nodup_cons.mpr ⟨hcand_not_chosen, hst.hnodup⟩
          have hnext_filter : F.filter (· < cand + 1) = (cand :: chosen).toFinset := by
            rw [List.toFinset_cons, ← hfilter_cand]
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hxF, hlt⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
              · exact Or.inl rfl
              · exact Or.inr ⟨hxF, hlt'⟩
            · rintro (rfl | ⟨hxF, hlt⟩)
              · exact ⟨hcandF, by omega⟩
              · exact ⟨hxF, by omega⟩
          have hnext_sum :
              ∑ s ∈ (cand :: chosen).toFinset, (1 : ℝ) / (s : ℝ) ≤
                ((curSum + recipUpper cand : ℕ) : ℝ) / (certScale : ℝ) := by
            rw [List.toFinset_cons, Finset.sum_insert (by simpa using hcand_not_chosen)]
            have h1 := one_div_le_recipUpper_div_scale (x := cand) (by omega)
            have h2 := hst.hsum
            have h3 : (recipUpper cand : ℝ) / (certScale : ℝ) +
                (curSum : ℝ) / (certScale : ℝ) =
                ((curSum + recipUpper cand : ℕ) : ℝ) / (certScale : ℝ) := by
              push_cast; ring
            linarith
          have hnewDiffs_spec : ∀ d : ℕ, newDiffs.testBit d = true →
              ∃ s ∈ chosen, cand - s = d := by
            intro d hd
            rcases (addNewDiffs_testBit cand chosen 0 d).mp hd with h0 | hs
            · rw [Nat.zero_testBit] at h0; cases h0
            · exact hs
          have hnext_used : ∀ d : ℕ, nextUsed.testBit d = true →
              ∃ x ∈ cand :: chosen, ∃ y ∈ cand :: chosen, y < x ∧ x - y = d := by
            intro d hd
            have hor : (usedMask ||| newDiffs).testBit d = true := hd
            rw [Nat.testBit_or, Bool.or_eq_true] at hor
            rcases hor with hold | hnew
            · rcases hst.hused d hold with ⟨x, hx, y, hy, hyx, heq⟩
              exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hyx, heq⟩
            · rcases hnewDiffs_spec d hnew with ⟨s, hs, rfl⟩
              have hs_le := (hst.hmem s hs).2.2
              exact ⟨cand, List.mem_cons_self, s, List.mem_cons_of_mem _ hs, by omega, rfl⟩
          have hnext_conf : ∀ z : ℕ, nextConflict.testBit z = true → cand < z → z ∉ F := by
            intro z hz hgt hzF
            rcases (shiftOrList_testBit newDiffs chosen
              (Nat.lor conflictMask (Nat.shiftLeft nextUsed cand)) z).mp hz with hbase | hsh
            · have hor : (conflictMask ||| (nextUsed <<< cand)).testBit z = true := hbase
              rw [Nat.testBit_or, Bool.or_eq_true] at hor
              rcases hor with hold | huc
              · exact hst.hconf z hold (by omega) hzF
              · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at huc
                rcases hnext_used (z - cand) huc.2 with ⟨x, hx, y, hy, hyx, hdiff⟩
                have hxF := (hnext_mem x hx).1
                have hyF := (hnext_mem y hy).1
                have hx_le := (hnext_mem x hx).2.2
                have heq := diff_inj_of_isPositiveSidonSet hF hyF hxF hcandF hzF hyx hgt hdiff
                rcases heq with ⟨_, rfl⟩
                omega
            · rcases hsh with ⟨s, hs, hs_le, hnd⟩
              rcases hnewDiffs_spec (z - s) hnd with ⟨u, hu, hcu⟩
              have hsF := (hst.hmem s hs).1
              have huF := (hst.hmem u hu).1
              have hs_bound := (hst.hmem s hs).2.2
              have hu_bound := (hst.hmem u hu).2.2
              have heq := diff_inj_of_isPositiveSidonSet hF huF hcandF hsF hzF
                (by omega) (by omega) hcu
              rcases heq with ⟨_, rfl⟩
              omega
          have hst_take : PrefixStateValid F (cand :: chosen) nextUsed nextConflict
              cand (curSum + recipUpper cand) (cand + 1) :=
            ⟨hnext_mem, hnext_nodup, by omega, by omega, hnext_filter,
              hnext_sum, hnext_used, hnext_conf⟩
          exact verifyMaskTree_sound htarget hlindFull takeChild F hF (cand :: chosen)
            nextUsed nextConflict cand (curSum + recipUpper cand) (cand + 1)
            lindNext tailRest hst_take hlind.2 htail.2 htake
        · -- Skip branch: `cand ∉ F`
          have hskip_filter : F.filter (· < cand + 1) = chosen.toFinset := by
            rw [← hfilter_cand]
            ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxF, hlt⟩
              refine ⟨hxF, ?_⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
              · exact absurd hxF hcandF
              · exact hlt'
            · rintro ⟨hxF, hlt⟩
              exact ⟨hxF, by omega⟩
          have hst_skip : PrefixStateValid F chosen usedMask conflictMask
              lastChosen curSum (cand + 1) :=
            ⟨hst.hmem, hst.hnodup, by omega, by omega, hskip_filter,
              hst.hsum, hst.hused, hst.hconf⟩
          exact verifyMaskTree_sound htarget hlindFull skipSibling F hF chosen
            usedMask conflictMask lastChosen curSum (cand + 1)
            (lHead :: lindNext) (tZero :: tailRest) hst_skip hlind htail hskip

/-- Top-level pure-kernel soundness theorem for `verifyMaskTree` starting from the empty prefix. -/
theorem finsetReciprocalSum_le_of_verifyMaskTree
    {target : ℕ} {lindFull tailFull : List ℕ} {tree : MaskTree}
    (htarget : 1 ≤ target)
    (hlind : LindRemValid 0 lindFull)
    (htail : TailRemValid 0 tailFull)
    (hcert : verifyMaskTree target lindFull tree [] 0 0 0 0 1 lindFull tailFull = true) :
    ∀ F : Finset ℕ, IsPositiveSidonFinset F →
      finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
  intro F hF
  have hfilter0 : F.filter (· < 1) = ([] : List ℕ).toFinset := by
    ext x
    simp only [Finset.mem_filter, List.toFinset_nil, Finset.notMem_empty, iff_false, not_and]
    intro hxF
    have hpos := hF.1 x hxF
    omega
  have hst0 : PrefixStateValid F [] 0 0 0 0 1 :=
    ⟨fun _ h => absurd h List.not_mem_nil,
     List.nodup_nil,
     by omega,
     by omega,
     hfilter0,
     by simp,
     (fun d hd => by rw [Nat.zero_testBit] at hd; cases hd),
     (fun z hz _ => by rw [Nat.zero_testBit] at hz; cases hz)⟩
  exact verifyMaskTree_sound htarget hlind tree F hF [] 0 0 0 0 1 lindFull tailFull
    hst0 hlind htail hcert

set_option maxRecDepth 16384 in
theorem sidonLindstromTable_valid : LindRemValid 0 sidonLindstromTable :=
  checkLindList_sound 0 sidonLindstromTable rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem sidonTailTable_valid : TailRemValid 0 sidonTailTable :=
  checkTailList_sound 0 sidonTailTable rfl

end TruthMines.Results.SidonDistinctDistanceConstant
