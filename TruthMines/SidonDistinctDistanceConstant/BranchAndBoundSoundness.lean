module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.SidonDistinctDistanceConstant.CertificateChecker
public import TruthMines.SidonDistinctDistanceConstant.LindstromDifferenceBound

/-!
# Witness-Guided Branch-and-Bound Checker and Pure-Kernel Soundness

To bound `finsetReciprocalSum F = ∑_{s ∈ F} 1 / s` across all positive Sidon finite sets `F ⊆ ℕ⁺`
without carrying large candidate lists inside Lean's kernel reducer, we design a compact
first-order witness certificate tree (`CertTree`) over the initial interval `[1, certCutoff]`
(`certCutoff = 1000`, integer fixed-point scale `certScale = 10^{12}`):

* **Conflict witnesses (`isConflictWitness`, `checkRangeConflicts`)**: each excluded integer `z`
  above `chosen` carries a single element `c ∈ chosen` (`c < z`) such that `z - c ∈ usedDiffs`,
  proving `z ∉ F` in `O(|chosen| + |usedDiffs|)` comparisons via `diff_inj_of_isPositiveSidonSet`.
* **Free-difference prefix witnesses (`checkFreePrefix`)**: at each leaf, `freeDiffs` lists the
  smallest positive differences avoiding `usedDiffs`, certified by checking that every skipped
  integer in `[1, f_m]` belongs to `usedDiffs`. For any Sidon extension `y₀ < y₁ < ⋯ < y_t` above
  `chosen`, `y_t - y₀` is the sum of `t` distinct positive differences outside `usedDiffs`, so
  `y_t ≥ y₀ + ∑_{u < t} f_u` and `y_{u+1} ≥ y_u + f₀`.
* **Two-block telescoping tail (`checkTailList`)**: combines exact elementwise bounds
  `max (certCutoff + lindstromLower (n - k)) (lindstromLower n)` for `k + 1 ≤ n ≤ 1000` with
  `odd_order_reciprocal_sum_Ico_le` on `[1001, 5000]` (`halfOrder = 23`, `r = 45`) and `[5001, ∞)`
  (`halfOrder = 70`, `r = 139`).

Every checker function uses primitive first-order structural recursion (`Nat.rec`, `List.rec`,
`CertTree.rec`) on lists of length at most `91`, enabling fast pure-kernel `rfl` verification.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SidonDistinctDistanceConstant

/-- Verifies `lindList` against `lindstromLower (k + 1)`. -/
def checkLindList : ℕ → List ℕ → Bool
  | _, [] => true
  | k, l :: ls => Nat.ble l (lindstromLower (k + 1)) && checkLindList (k + 1) ls

/-- Scaled upper bound (`⌈(46/45)*(4000/(977*4977)) * 10^{12}⌉ + ⌈(140/139)*(1/4930) * 10^{12}⌉`)
on the two-block telescoping tail for `1`-indexed positions `n ≥ 1001`. -/
def asymptoticTailScaled : ℕ := 1045196621

/-- Sums `recipUpper (max (certCutoff + lindstromLower (n - k)) (lindstromLower n))` over
`n = explicitTailCutoff - rem + 1 .. explicitTailCutoff` in primitive `Nat.rec`. -/
def explicitTailSumScaled (k : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | rem + 1, acc =>
    let n := explicitTailCutoff - rem
    let lb := maxNat (certCutoff + lindstromLower (n - k)) (lindstromLower n)
    explicitTailSumScaled k rem (acc + recipUpper lb)

/-- Verifies `tailList` against `asymptoticTailScaled + explicitTailSumScaled`. -/
def checkTailList : ℕ → List ℕ → Bool
  | _, [] => true
  | k, t :: ts =>
    Nat.ble (k + 1) explicitTailCutoff &&
    Nat.ble (asymptoticTailScaled + explicitTailSumScaled k (explicitTailCutoff - k) 0) t &&
    checkTailList (k + 1) ts

/-! ## Fixed-Point and Table Soundness -/

theorem memNat_iff {x : ℕ} {ys : List ℕ} : memNat x ys = true ↔ x ∈ ys := by
  induction ys with
  | nil => simp [memNat]
  | cons y rest ih =>
    simp [memNat, Bool.or_eq_true, ih]

theorem maxNat_eq_max (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp [hb, Nat.max_eq_right h]
  · have hlt : b < a := Nat.lt_of_not_ge h
    have hnb : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)
    rw [hnb]
    simp [Nat.max_eq_left (le_of_lt hlt)]

theorem one_div_le_recipUpper_div_scale {x : ℕ} (hx : 1 ≤ x) :
    (1 : ℝ) / (x : ℝ) ≤ (recipUpper x : ℝ) / (certScale : ℝ) := by
  have hmod := Nat.div_add_mod (certScale + x - 1) x
  have hlt : (certScale + x - 1) % x < x := Nat.mod_lt _ (by omega)
  have hmul_nat : certScale ≤ recipUpper x * x := by
    unfold recipUpper
    rw [Nat.mul_comm]
    omega
  have hx_real : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hscale_real : (0 : ℝ) < (certScale : ℝ) := by
    unfold certScale
    norm_num
  rw [div_le_div_iff₀ hx_real hscale_real, one_mul]
  exact_mod_cast hmul_nat

theorem one_div_le_recipUpper_of_le {lb x : ℕ} (hlb : 1 ≤ lb) (hle : lb ≤ x) :
    (1 : ℝ) / (x : ℝ) ≤ (recipUpper lb : ℝ) / (certScale : ℝ) := by
  have hlb_real : (0 : ℝ) < (lb : ℝ) := by exact_mod_cast hlb
  have hle_real : (lb : ℝ) ≤ (x : ℝ) := by exact_mod_cast hle
  exact le_trans (one_div_le_one_div_of_le hlb_real hle_real) (one_div_le_recipUpper_div_scale hlb)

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

/-- Remaining list of scaled tail bounds starting from prefix cardinality `k`. -/
def TailRemValid : ℕ → List ℕ → Prop
  | _, [] => True
  | k, t :: ts =>
    (∀ F : Finset ℕ, IsPositiveSidonFinset F →
      (F.filter (· ≤ certCutoff)).card = k →
      ∑ s ∈ F.filter (certCutoff < ·), (1 : ℝ) / (s : ℝ) ≤ (t : ℝ) / (certScale : ℝ)) ∧
    TailRemValid (k + 1) ts

private theorem explicitTailSumScaled_eq (k : ℕ) :
    ∀ (rem acc : ℕ), rem ≤ explicitTailCutoff →
      explicitTailSumScaled k rem acc =
        acc + ∑ i ∈ Finset.Ico (explicitTailCutoff - rem) explicitTailCutoff,
          recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k)) (lindstromLower (i + 1)))
  | 0, acc, _ => by simp [explicitTailSumScaled]
  | rem + 1, acc, hle => by
    simp only [explicitTailSumScaled]
    rw [explicitTailSumScaled_eq k rem _ (by omega)]
    have hlo_lt : explicitTailCutoff - (rem + 1) < explicitTailCutoff - rem := by omega
    have hsplit :
        ∑ i ∈ Finset.Ico (explicitTailCutoff - (rem + 1)) explicitTailCutoff,
          recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k)) (lindstromLower (i + 1))) =
        recipUpper (maxNat (certCutoff + lindstromLower (explicitTailCutoff - rem - k))
          (lindstromLower (explicitTailCutoff - rem))) +
        ∑ i ∈ Finset.Ico (explicitTailCutoff - rem) explicitTailCutoff,
          recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k)) (lindstromLower (i + 1))) := by
      have hsucc : explicitTailCutoff - (rem + 1) + 1 = explicitTailCutoff - rem := by omega
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega),
        Finset.sum_insert (by simp), hsucc]
    rw [hsplit]
    omega

private theorem filter_gt_eq_image_Ico {F : Finset ℕ} {cutoff k : ℕ}
    (hk : (F.filter (· ≤ cutoff)).card = k) :
    F.filter (cutoff < ·) = (Finset.Ico k F.card).image (elemAt F) := by
  have hk_le : k ≤ F.card := by
    rw [← hk]
    exact Finset.card_filter_le F _
  have hgt : ∀ i : ℕ, k ≤ i → i < F.card → cutoff < elemAt F i := by
    intro i hlo hhi
    by_contra hnot
    rw [not_lt] at hnot
    let pre := (Finset.range (i + 1)).image (elemAt F)
    have hsub : pre ⊆ F.filter (· ≤ cutoff) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [Finset.mem_range] at hu
      exact Finset.mem_filter.mpr ⟨elemAt_mem (by omega), le_trans (elemAt_mono (by omega) hhi) hnot⟩
    have hinj : Set.InjOn (elemAt F) (Finset.range (i + 1) : Set ℕ) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with hlt | h | hgt
      · exact absurd heq (ne_of_lt (elemAt_strictMono hlt (by omega)))
      · exact h
      · exact absurd heq (ne_of_gt (elemAt_strictMono hgt (by omega)))
    have hle_card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hk] at hle_card
    omega
  have hinj_ico : Set.InjOn (elemAt F) (Finset.Ico k F.card : Set ℕ) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    rcases lt_trichotomy a b with hlt | h | hgt
    · exact absurd heq (ne_of_lt (elemAt_strictMono hlt hb.2))
    · exact h
    · exact absurd heq (ne_of_gt (elemAt_strictMono hgt ha.2))
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_filter.mpr ⟨elemAt_mem hi.2, hgt i hi.1 hi.2⟩
  · rw [Finset.card_image_of_injOn hinj_ico, Nat.card_Ico]
    have hpart := Finset.card_filter_add_card_filter_not (s := F) (p := (· ≤ cutoff))
    have hneg_eq : F.filter (fun x => ¬ x ≤ cutoff) = F.filter (cutoff < ·) := by
      ext x
      simp [not_le]
    rw [hneg_eq, hk] at hpart
    omega

private theorem asymptotic_tail_ico_le {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    (hgt : explicitTailCutoff < F.card) :
    ∑ i ∈ Finset.Ico explicitTailCutoff F.card, (1 : ℝ) / (elemAt F i : ℝ) ≤
      (asymptoticTailScaled : ℝ) / (certScale : ℝ) := by
  by_cases hmid : F.card ≤ midBlockCutoff
  · have hsum_eq : Finset.Ico explicitTailCutoff F.card =
        Finset.Ico explicitTailCutoff (explicitTailCutoff + (F.card - explicitTailCutoff)) := by
      rw [Nat.add_sub_of_le (le_of_lt hgt)]
    rw [hsum_eq]
    have htele := odd_order_reciprocal_sum_Ico_le hF (halfOrder := 23) (a := explicitTailCutoff)
      (by omega) (by unfold explicitTailCutoff; omega) (F.card - explicitTailCutoff) (by omega)
    have hsub_le :
        (1 : ℝ) / ((midBlockCutoff - 23 : ℕ) : ℝ) ≤
          (1 : ℝ) / ((explicitTailCutoff + (F.card - explicitTailCutoff) - 23 : ℕ) : ℝ) := by
      apply one_div_le_one_div_of_le
      · have hpos : 0 < explicitTailCutoff + (F.card - explicitTailCutoff) - 23 := by
          unfold explicitTailCutoff at *
          omega
        exact_mod_cast hpos
      · have hle_nat : explicitTailCutoff + (F.card - explicitTailCutoff) - 23 ≤
            midBlockCutoff - 23 := by
          unfold explicitTailCutoff midBlockCutoff at *
          omega
        exact_mod_cast hle_nat
    have hnum_bound :
        ((2 * 23 : ℕ) : ℝ) / ((2 * 23 - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((explicitTailCutoff - 23 : ℕ) : ℝ) -
            (1 : ℝ) / ((midBlockCutoff - 23 : ℕ) : ℝ)) ≤
          (asymptoticTailScaled : ℝ) / (certScale : ℝ) := by
      unfold explicitTailCutoff midBlockCutoff asymptoticTailScaled certScale
      norm_num
    have hcoeff_nonneg : (0 : ℝ) ≤ ((2 * 23 : ℕ) : ℝ) / ((2 * 23 - 1 : ℕ) : ℝ) := by norm_num
    have hmono :
        ((2 * 23 : ℕ) : ℝ) / ((2 * 23 - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((explicitTailCutoff - 23 : ℕ) : ℝ) -
            (1 : ℝ) / ((explicitTailCutoff + (F.card - explicitTailCutoff) - 23 : ℕ) : ℝ)) ≤
        ((2 * 23 : ℕ) : ℝ) / ((2 * 23 - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((explicitTailCutoff - 23 : ℕ) : ℝ) -
            (1 : ℝ) / ((midBlockCutoff - 23 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hsub_le _) hcoeff_nonneg
    exact le_trans htele (le_trans hmono hnum_bound)
  · have hmid_lt : midBlockCutoff < F.card := Nat.lt_of_not_ge hmid
    have hsplit := (Finset.sum_Ico_consecutive (f := fun i => (1 : ℝ) / (elemAt F i : ℝ))
      (by unfold explicitTailCutoff midBlockCutoff; omega : explicitTailCutoff ≤ midBlockCutoff)
      (le_of_lt hmid_lt)).symm
    rw [hsplit]
    have hlow_eq : midBlockCutoff = explicitTailCutoff + 4000 := by
      unfold midBlockCutoff explicitTailCutoff; norm_num
    have htele_low :
        ∑ i ∈ Finset.Ico explicitTailCutoff midBlockCutoff, (1 : ℝ) / (elemAt F i : ℝ) ≤
          ((2 * 23 : ℕ) : ℝ) / ((2 * 23 - 1 : ℕ) : ℝ) *
            ((1 : ℝ) / ((explicitTailCutoff - 23 : ℕ) : ℝ) -
              (1 : ℝ) / ((midBlockCutoff - 23 : ℕ) : ℝ)) := by
      rw [hlow_eq]
      exact odd_order_reciprocal_sum_Ico_le hF (halfOrder := 23) (a := explicitTailCutoff)
        (by omega) (by unfold explicitTailCutoff; omega) 4000
        (by rw [← hlow_eq]; exact le_of_lt hmid_lt)
    have hhigh_eq : Finset.Ico midBlockCutoff F.card =
        Finset.Ico midBlockCutoff (midBlockCutoff + (F.card - midBlockCutoff)) := by
      rw [Nat.add_sub_of_le (le_of_lt hmid_lt)]
    have htele_high :
        ∑ i ∈ Finset.Ico midBlockCutoff F.card, (1 : ℝ) / (elemAt F i : ℝ) ≤
          ((2 * 70 : ℕ) : ℝ) / ((2 * 70 - 1 : ℕ) : ℝ) *
            ((1 : ℝ) / ((midBlockCutoff - 70 : ℕ) : ℝ)) := by
      rw [hhigh_eq]
      have hraw := odd_order_reciprocal_sum_Ico_le hF (halfOrder := 70) (a := midBlockCutoff)
        (by omega) (by unfold midBlockCutoff; omega) (F.card - midBlockCutoff) (by omega)
      have hnonneg_sub :
          (0 : ℝ) ≤ (1 : ℝ) / ((midBlockCutoff + (F.card - midBlockCutoff) - 70 : ℕ) : ℝ) := by
        positivity
      have hcoeff_pos : (0 : ℝ) ≤ ((2 * 70 : ℕ) : ℝ) / ((2 * 70 - 1 : ℕ) : ℝ) := by norm_num
      have hdrop :
          ((2 * 70 : ℕ) : ℝ) / ((2 * 70 - 1 : ℕ) : ℝ) *
            ((1 : ℝ) / ((midBlockCutoff - 70 : ℕ) : ℝ) -
              (1 : ℝ) / ((midBlockCutoff + (F.card - midBlockCutoff) - 70 : ℕ) : ℝ)) ≤
          ((2 * 70 : ℕ) : ℝ) / ((2 * 70 - 1 : ℕ) : ℝ) *
            ((1 : ℝ) / ((midBlockCutoff - 70 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hnonneg_sub) hcoeff_pos
      exact le_trans hraw hdrop
    have hnum_both :
        ((2 * 23 : ℕ) : ℝ) / ((2 * 23 - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((explicitTailCutoff - 23 : ℕ) : ℝ) -
            (1 : ℝ) / ((midBlockCutoff - 23 : ℕ) : ℝ)) +
        ((2 * 70 : ℕ) : ℝ) / ((2 * 70 - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((midBlockCutoff - 70 : ℕ) : ℝ)) ≤
          (asymptoticTailScaled : ℝ) / (certScale : ℝ) := by
      unfold explicitTailCutoff midBlockCutoff asymptoticTailScaled certScale
      norm_num
    linarith

private theorem sum_div_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

theorem checkTailList_sound :
    ∀ (k : ℕ) (ts : List ℕ), checkTailList k ts = true → TailRemValid k ts
  | _, [], _ => trivial
  | k, t :: ts, h => by
    simp only [checkTailList, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨hk_lt, ht_le⟩, hrest⟩
    refine ⟨?_, checkTailList_sound (k + 1) ts hrest⟩
    intro F hF hk_card
    have himg := filter_gt_eq_image_Ico hk_card
    have hinj_ico : Set.InjOn (elemAt F) (Finset.Ico k F.card : Set ℕ) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      rcases lt_trichotomy a b with hlt | h' | hgt
      · exact absurd heq (ne_of_lt (elemAt_strictMono hlt hb.2))
      · exact h'
      · exact absurd heq (ne_of_gt (elemAt_strictMono hgt ha.2))
    rw [himg, Finset.sum_image (fun a ha b hb h' => hinj_ico ha hb h')]
    have hexp_eq := explicitTailSumScaled_eq k (explicitTailCutoff - k) 0 (Nat.sub_le _ _)
    have hsub_cancel : explicitTailCutoff - (explicitTailCutoff - k) = k := by omega
    rw [Nat.zero_add, hsub_cancel] at hexp_eq
    have hterm_explicit : ∀ i : ℕ, k ≤ i → i < F.card →
        (1 : ℝ) / (elemAt F i : ℝ) ≤
          (recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k))
            (lindstromLower (i + 1))) : ℝ) / (certScale : ℝ) := by
      intro i hlo hhi
      have hsh := shifted_lindstromLower_le_elemAt hF certCutoff (by rw [hk_card]; exact hlo) hhi
      rw [hk_card] at hsh
      have hlind := lindstromLower_le_elemAt hF hhi
      have hmax_le : maxNat (certCutoff + lindstromLower (i + 1 - k)) (lindstromLower (i + 1)) ≤
          elemAt F i := by
        rw [maxNat_eq_max]
        exact max_le hsh hlind
      have hmax_pos : 1 ≤ maxNat (certCutoff + lindstromLower (i + 1 - k)) (lindstromLower (i + 1)) := by
        rw [maxNat_eq_max]
        exact le_trans (lindstromLower_pos (i + 1)) (le_max_right _ _)
      exact one_div_le_recipUpper_of_le hmax_pos hmax_le
    have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
    by_cases hle_exp : F.card ≤ explicitTailCutoff
    · have hstep_sum :
          ∑ i ∈ Finset.Ico k F.card, (1 : ℝ) / (elemAt F i : ℝ) ≤
            ∑ i ∈ Finset.Ico k F.card,
              (recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k))
                (lindstromLower (i + 1))) : ℝ) / (certScale : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        exact hterm_explicit i hi.1 hi.2
      have hsub_ico : Finset.Ico k F.card ⊆ Finset.Ico k explicitTailCutoff :=
        Finset.Ico_subset_Ico_right hle_exp
      have hmore_ico :
          ∑ i ∈ Finset.Ico k F.card,
            (recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k))
              (lindstromLower (i + 1))) : ℝ) / (certScale : ℝ) ≤
          ∑ i ∈ Finset.Ico k explicitTailCutoff,
            (recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k))
              (lindstromLower (i + 1))) : ℝ) / (certScale : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ => by positivity
      have hcast_exp :
          ∑ i ∈ Finset.Ico k explicitTailCutoff,
            (recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k))
              (lindstromLower (i + 1))) : ℝ) / (certScale : ℝ) =
          (explicitTailSumScaled k (explicitTailCutoff - k) 0 : ℝ) / (certScale : ℝ) := by
        rw [hexp_eq, sum_div_const, Nat.cast_sum]
      have ht_bound :
          (explicitTailSumScaled k (explicitTailCutoff - k) 0 : ℝ) / (certScale : ℝ) ≤
            (t : ℝ) / (certScale : ℝ) := by
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast le_trans (Nat.le_add_left _ _) ht_le
      linarith
    · have hgt_exp : explicitTailCutoff < F.card := Nat.lt_of_not_ge hle_exp
      have hsplit := (Finset.sum_Ico_consecutive (f := fun i => (1 : ℝ) / (elemAt F i : ℝ))
        (by omega : k ≤ explicitTailCutoff) (le_of_lt hgt_exp)).symm
      rw [hsplit]
      have hpart_exp :
          ∑ i ∈ Finset.Ico k explicitTailCutoff, (1 : ℝ) / (elemAt F i : ℝ) ≤
            (explicitTailSumScaled k (explicitTailCutoff - k) 0 : ℝ) / (certScale : ℝ) := by
        calc
          ∑ i ∈ Finset.Ico k explicitTailCutoff, (1 : ℝ) / (elemAt F i : ℝ) ≤
              ∑ i ∈ Finset.Ico k explicitTailCutoff,
                (recipUpper (maxNat (certCutoff + lindstromLower (i + 1 - k))
                  (lindstromLower (i + 1))) : ℝ) / (certScale : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_Ico] at hi
            exact hterm_explicit i hi.1 (lt_trans hi.2 hgt_exp)
          _ = (explicitTailSumScaled k (explicitTailCutoff - k) 0 : ℝ) / (certScale : ℝ) := by
            rw [hexp_eq, sum_div_const, Nat.cast_sum]
      have hpart_asym := asymptotic_tail_ico_le hF hgt_exp
      have hsum_div :
          (asymptoticTailScaled : ℝ) / (certScale : ℝ) +
            (explicitTailSumScaled k (explicitTailCutoff - k) 0 : ℝ) / (certScale : ℝ) ≤
          (t : ℝ) / (certScale : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast ht_le
      linarith

/-! ## Conflict, Free-Difference, and Witness-Tree Soundness -/

/-- Every entry of `usedDiffs` is a positive difference `b - a` (`a < b`) of elements of `chosen`. -/
def UsedDiffsSound (chosen usedDiffs : List ℕ) : Prop :=
  ∀ d ∈ usedDiffs, ∃ a ∈ chosen, ∃ b ∈ chosen, a < b ∧ d = b - a

private theorem prependDiffs_sound_aux {cand : ℕ} {chosen : List ℕ} :
    ∀ (ss acc : List ℕ),
      (∀ s ∈ ss, s ∈ chosen ∧ s < cand) →
      UsedDiffsSound (cand :: chosen) acc →
      UsedDiffsSound (cand :: chosen) (prependDiffs cand ss acc)
  | [], acc, _, hacc => hacc
  | s :: ss, acc, hss, hacc => by
    apply prependDiffs_sound_aux ss ((cand - s) :: acc)
    · intro u hu
      exact hss u (List.mem_cons_of_mem s hu)
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · have hs := hss s (List.mem_cons_self)
        exact ⟨s, List.mem_cons_of_mem cand hs.1, cand, List.mem_cons_self, hs.2, rfl⟩
      · exact hacc d hmem

theorem prependDiffs_sound {cand : ℕ} {chosen usedDiffs : List ℕ}
    (hused : UsedDiffsSound chosen usedDiffs) (hlt : ∀ s ∈ chosen, s < cand) :
    UsedDiffsSound (cand :: chosen) (prependDiffs cand chosen usedDiffs) := by
  apply prependDiffs_sound_aux chosen usedDiffs
  · intro s hs
    exact ⟨hs, hlt s hs⟩
  · intro d hd
    rcases hused d hd with ⟨a, ha, b, hb, hab, hdiff⟩
    exact ⟨a, List.mem_cons_of_mem cand ha, b, List.mem_cons_of_mem cand hb, hab, hdiff⟩

theorem isConflictWitness_sound {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen usedDiffs : List ℕ} {lastChosen z c : ℕ}
    (hsub : ∀ s ∈ chosen, s ∈ F) (hle : ∀ s ∈ chosen, s ≤ lastChosen)
    (hused : UsedDiffsSound chosen usedDiffs) (hz_gt : lastChosen < z)
    (hw : isConflictWitness chosen usedDiffs z c = true) :
    z ∉ F := by
  simp only [isConflictWitness, Bool.and_eq_true, memNat_iff, Nat.blt_eq] at hw
  rcases hw with ⟨⟨hc_mem, hcz⟩, hdiff_mem⟩
  rcases hused (z - c) hdiff_mem with ⟨a, ha_mem, b, hb_mem, hab, hdiff_eq⟩
  intro hz_mem
  have heq := diff_inj_of_isPositiveSidonSet hF
    (hsub c hc_mem) hz_mem (hsub a ha_mem) (hsub b hb_mem) hcz hab hdiff_eq
  have hb_le : b ≤ lastChosen := hle b hb_mem
  omega

theorem checkRangeConflicts_sound {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen usedDiffs : List ℕ} {lastChosen : ℕ}
    (hsub : ∀ s ∈ chosen, s ∈ F) (hle : ∀ s ∈ chosen, s ≤ lastChosen)
    (hused : UsedDiffsSound chosen usedDiffs) :
    ∀ (ws : List ℕ) (lo hi : ℕ), lastChosen < lo →
      checkRangeConflicts chosen usedDiffs lo hi ws = true →
      ∀ z ∈ F, lo ≤ z → hi ≤ z
  | [], lo, hi, _, h, z, _, hlo => by
    simp only [checkRangeConflicts, Nat.ble_eq] at h
    omega
  | c :: cs, lo, hi, hlt, h, z, hz_mem, hlo => by
    simp only [checkRangeConflicts] at h
    by_cases hhi : Nat.ble hi lo = true
    · have hhi' : hi ≤ lo := Nat.ble_eq.mp hhi
      omega
    · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at h
      have hnot_lo : lo ∉ F := isConflictWitness_sound hF hsub hle hused hlt h.1
      have hne : z ≠ lo := fun heq => hnot_lo (heq ▸ hz_mem)
      exact checkRangeConflicts_sound hF hsub hle hused cs (lo + 1) hi (by omega) h.2 z hz_mem
        (by omega)

theorem allUsedFrom_sound {usedDiffs : List ℕ} :
    ∀ (rem start : ℕ), allUsedFrom usedDiffs start rem = true →
      ∀ d : ℕ, start ≤ d → d < start + rem → d ∈ usedDiffs
  | 0, _, _, _, hlo, hhi => by omega
  | rem + 1, start, h, d, hlo, hhi => by
    simp only [allUsedFrom, Bool.and_eq_true, memNat_iff] at h
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact h.1
    · exact allUsedFrom_sound rem (start + 1) h.2 d (by omega) (by omega)

/-- Any `pref.length` distinct positive integers `G` all `≥ curD` and outside `usedDiffs` have sum
at least `pref.sum` whenever `checkFreePrefix usedDiffs curD (pref ++ rest) = true`. -/
theorem free_prefix_sum_le_gaps {usedDiffs : List ℕ} :
    ∀ (pref : List ℕ) (curD : ℕ) (rest : List ℕ) (G : Finset ℕ),
      checkFreePrefix usedDiffs curD (pref ++ rest) = true →
      (∀ d ∈ G, curD ≤ d ∧ d ∉ usedDiffs) →
      pref.length = G.card →
      pref.sum ≤ ∑ d ∈ G, d
  | [], _, _, _, _, _, _ => Nat.zero_le _
  | f :: ps, curD, rest, G, hfree, hG, hcard => by
    simp only [List.cons_append, checkFreePrefix, Bool.and_eq_true, Nat.ble_eq] at hfree
    rcases hfree with ⟨⟨hcur_le, hall⟩, hnext⟩
    have hused_below : ∀ d : ℕ, curD ≤ d → d < f → d ∈ usedDiffs := by
      intro d hd_lo hd_hi
      have hbound : d < curD + (f - curD) := by omega
      exact allUsedFrom_sound (f - curD) curD hall d hd_lo hbound
    have hG_ne : G.Nonempty := Finset.card_pos.mp (by simp at hcard; omega)
    let minG := G.min' hG_ne
    have hmin_mem : minG ∈ G := Finset.min'_mem G hG_ne
    have hmin_prop := hG minG hmin_mem
    have hf_le_min : f ≤ minG := by
      by_contra hlt
      rw [not_le] at hlt
      exact hmin_prop.2 (hused_below minG hmin_prop.1 hlt)
    let G' := G.erase minG
    have hG'_card : ps.length = G'.card := by
      rw [Finset.card_erase_of_mem hmin_mem]
      simp at hcard
      omega
    have hG'_prop : ∀ d ∈ G', f + 1 ≤ d ∧ d ∉ usedDiffs := by
      intro d hd
      have hd_mem : d ∈ G := Finset.mem_of_mem_erase hd
      have hd_ne : d ≠ minG := Finset.ne_of_mem_erase hd
      have hmin_le : minG ≤ d := Finset.min'_le G d hd_mem
      exact ⟨by omega, (hG d hd_mem).2⟩
    have ih := free_prefix_sum_le_gaps ps (f + 1) rest G' hnext hG'_prop hG'_card
    have hsum_split : (∑ d ∈ G', d) + minG = ∑ d ∈ G, d :=
      Finset.sum_erase_add G (fun d => d) hmin_mem
    simp only [List.sum_cons]
    omega

private theorem consecutive_gaps_card_and_sum {E : Finset ℕ} (hE : IsPositiveSidonFinset E) :
    ∀ (t : ℕ), t < E.card →
      let gaps := (Finset.range t).image (fun v => elemAt E (v + 1) - elemAt E v)
      gaps.card = t ∧ ∑ d ∈ gaps, d = elemAt E t - elemAt E 0 := by
  intro t ht
  dsimp only
  let gapFn : ℕ → ℕ := fun v => elemAt E (v + 1) - elemAt E v
  have hinj : Set.InjOn gapFn (Finset.range t : Set ℕ) := by
    intro u hu v hv heq
    simp only [Finset.mem_coe, Finset.mem_range] at hu hv
    have hu_lt : u < u + 1 := Nat.lt_succ_self u
    have hv_lt : v < v + 1 := Nat.lt_succ_self v
    have hu_hi : u + 1 < E.card := by omega
    have hv_hi : v + 1 < E.card := by omega
    have hdiff := diff_inj_of_isPositiveSidonSet hE
      (elemAt_mem (Nat.lt_trans hu_lt hu_hi)) (elemAt_mem hu_hi)
      (elemAt_mem (Nat.lt_trans hv_lt hv_hi)) (elemAt_mem hv_hi)
      (elemAt_strictMono hu_lt hu_hi) (elemAt_strictMono hv_lt hv_hi) heq
    rcases lt_trichotomy u v with hlt | h | hgt
    · exact absurd hdiff.1 (ne_of_lt (elemAt_strictMono hlt (Nat.lt_trans hv_lt hv_hi)))
    · exact h
    · exact absurd hdiff.1 (ne_of_gt (elemAt_strictMono hgt (Nat.lt_trans hu_lt hu_hi)))
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · rw [Finset.sum_image (fun u hu v hv h => hinj hu hv h)]
    clear hinj
    induction t with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hlo : elemAt E 0 ≤ elemAt E m := elemAt_mono (Nat.zero_le _) (by omega)
      have hhi : elemAt E m ≤ elemAt E (m + 1) := elemAt_mono (Nat.le_succ _) ht
      dsimp only [gapFn]
      omega

private theorem lindstromLower_le_extSet_elemAt {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {nextCand : ℕ} {u : ℕ}
    (hu : u < (F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)).card) :
    lindstromLower ((F.filter (· < nextCand)).card + u + 1) ≤
      elemAt (F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)) u := by
  set lowSet := F.filter (· < nextCand)
  set extSet := F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)
  let subExt := (Finset.range (u + 1)).image (elemAt extSet)
  have hinj : Set.InjOn (elemAt extSet) (Finset.range (u + 1) : Set ℕ) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with hlt | h | hgt
    · exact absurd heq (ne_of_lt (elemAt_strictMono hlt (by omega)))
    · exact h
    · exact absurd heq (ne_of_gt (elemAt_strictMono hgt (by omega)))
  have hsub_ext : subExt ⊆ extSet := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rw [Finset.mem_range] at hv
    exact elemAt_mem (by omega)
  have hdisj : Disjoint lowSet subExt := by
    rw [Finset.disjoint_left]
    intro x hlow hsub
    have hlt : x < nextCand := (Finset.mem_filter.mp hlow).2
    have hge : nextCand ≤ x := (Finset.mem_filter.mp (hsub_ext hsub)).2.1
    omega
  let comb := lowSet ∪ subExt
  have hcomb_sub : comb ⊆ F :=
    Finset.union_subset (Finset.filter_subset _ F)
      (Finset.Subset.trans hsub_ext (Finset.filter_subset _ F))
  have hcomb_card : comb.card = lowSet.card + u + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Finset.card_range]
    omega
  have hcomb_sidon : IsPositiveSidonFinset comb := isPositiveSidonFinset_subset hF hcomb_sub
  have hle_last := lindstromLower_le_last hcomb_sidon (by omega)
  rw [hcomb_card] at hle_last
  have hlast_mem : elemAt comb (comb.card - 1) ∈ comb := elemAt_mem (by omega)
  have hlast_le : elemAt comb (comb.card - 1) ≤ elemAt extSet u := by
    rcases Finset.mem_union.mp hlast_mem with hlow | hsub
    · have hlt : elemAt comb (comb.card - 1) < nextCand := (Finset.mem_filter.mp hlow).2
      have hge : nextCand ≤ elemAt extSet u := (Finset.mem_filter.mp (elemAt_mem hu)).2.1
      omega
    · rcases Finset.mem_image.mp hsub with ⟨v, hv, heq⟩
      rw [Finset.mem_range] at hv
      rw [← heq]
      exact elemAt_mono (by omega) hu
  rw [hcomb_card] at hlast_le
  exact le_trans hle_last hlast_le

private theorem ext_diff_not_mem_usedDiffs {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen usedDiffs : List ℕ} {lastChosen : ℕ}
    (hsub : ∀ s ∈ chosen, s ∈ F) (hle : ∀ s ∈ chosen, s ≤ lastChosen)
    (hused : UsedDiffsSound chosen usedDiffs)
    {x y : ℕ} (hx : x ∈ F) (hy : y ∈ F) (hlx : lastChosen < x) (hxy : x < y) :
    y - x ∉ usedDiffs := by
  intro hmem
  rcases hused (y - x) hmem with ⟨a, ha, b, hb, hab, hdiff⟩
  have heq := diff_inj_of_isPositiveSidonSet hF hx hy (hsub a ha) (hsub b hb) hxy hab hdiff
  have hb_le : b ≤ lastChosen := hle b hb
  omega

private theorem finsetReciprocalSum_split_three (F : Finset ℕ) {nextCand : ℕ}
    (hnext : nextCand ≤ certCutoff + 1) :
    let lowSet := F.filter (· < nextCand)
    let extSet := F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)
    let highSet := F.filter (certCutoff < ·)
    (F.filter (· ≤ certCutoff)).card = lowSet.card + extSet.card ∧
      finsetReciprocalSum F =
        finsetReciprocalSum lowSet + finsetReciprocalSum extSet +
          ∑ s ∈ highSet, (1 : ℝ) / (s : ℝ) := by
  intro lowSet extSet highSet
  have hdisj_le : Disjoint lowSet extSet := by
    rw [Finset.disjoint_left]
    intro z hz_low hz_ext
    have hlt := (Finset.mem_filter.mp hz_low).2
    have hge := (Finset.mem_filter.mp hz_ext).2.1
    omega
  have hunion_le : F.filter (· ≤ certCutoff) = lowSet ∪ extSet := by
    ext z
    simp only [lowSet, extSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hz, hle⟩
      rcases lt_or_ge z nextCand with hlt | hge
      · exact Or.inl ⟨hz, hlt⟩
      · exact Or.inr ⟨hz, hge, hle⟩
    · rintro (⟨hz, hlt⟩ | ⟨hz, _, hle⟩)
      · exact ⟨hz, by omega⟩
      · exact ⟨hz, hle⟩
  have hdisj_hi : Disjoint (F.filter (· ≤ certCutoff)) highSet := by
    rw [Finset.disjoint_left]
    intro z hz_le hz_hi
    have hle := (Finset.mem_filter.mp hz_le).2
    have hgt := (Finset.mem_filter.mp hz_hi).2
    omega
  have hunion_all : F = F.filter (· ≤ certCutoff) ∪ highSet := by
    ext z
    simp only [highSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      rcases le_or_gt z certCutoff with hle | hgt
      · exact Or.inl ⟨hz, hle⟩
      · exact Or.inr ⟨hz, hgt⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  refine ⟨?_, ?_⟩
  · rw [hunion_le, Finset.card_union_of_disjoint hdisj_le]
  · unfold finsetReciprocalSum
    conv_lhs => rw [hunion_all]
    rw [Finset.sum_union hdisj_hi, hunion_le, Finset.sum_union hdisj_le]

private theorem checkLeafSteps_sound {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen usedDiffs : List ℕ} {lastChosen target nextCand aFirst g : ℕ}
    (htarget : 1 ≤ target) (hnext_le : nextCand ≤ certCutoff + 1)
    (hsub : ∀ s ∈ chosen, s ∈ F) (hle : ∀ s ∈ chosen, s ≤ lastChosen)
    (hlast_lt : lastChosen < nextCand) (hused : UsedDiffsSound chosen usedDiffs)
    (hlow_card : (F.filter (· < nextCand)).card = chosen.length)
    (haFirst_ge : nextCand ≤ aFirst)
    (haFirst_le : aFirst ≤ elemAt (F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)) 0)
    (hg_min : ∀ d : ℕ, 1 ≤ d → d < g → d ∈ usedDiffs)
    {fullFree : List ℕ} (hfree_all : checkFreePrefix usedDiffs 1 fullFree = true) :
    ∀ (steps : List GreedyStepCert) (endWits freeCur : List ℕ)
      (pref : List ℕ) (u prevA fdSum curAcc tPrev : ℕ)
      (lindCur tailCur : List ℕ),
      1 ≤ u →
      u ≤ (F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)).card →
      fullFree = pref ++ freeCur →
      pref.length = u - 1 →
      fdSum = pref.sum →
      prevA ≤ elemAt (F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)) (u - 1) →
      finsetReciprocalSum (F.filter (· < nextCand)) +
          ∑ v ∈ Finset.range u,
            (1 : ℝ) / (elemAt (F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)) v : ℝ) ≤
        (curAcc : ℝ) / (certScale : ℝ) →
      curAcc + tPrev < target →
      (∀ F' : Finset ℕ, IsPositiveSidonFinset F' →
        (F'.filter (· ≤ certCutoff)).card = chosen.length + u →
        ∑ s ∈ F'.filter (certCutoff < ·), (1 : ℝ) / (s : ℝ) ≤ (tPrev : ℝ) / (certScale : ℝ)) →
      LindRemValid (chosen.length + u) lindCur →
      TailRemValid (chosen.length + u + 1) tailCur →
      checkLeafSteps chosen usedDiffs target aFirst g steps endWits
        freeCur prevA fdSum curAcc lindCur tailCur = true →
      finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
  set lowSet := F.filter (· < nextCand)
  set extSet := F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)
  intro steps
  induction steps with
  | nil =>
    intro endWits freeCur pref u prevA fdSum curAcc tPrev lindCur tailCur
      hu_pos hu_le hfull hpref_len hfd_eq hprev_le hacc_le hlt_target htPrev hlind _ hchk
    rcases eq_or_lt_of_le hu_le with rfl | hu_lt
    · have hsplit := finsetReciprocalSum_split_three F hnext_le
      have hext_eq := finsetReciprocalSum_eq_sum_elemAt extSet
      have hcard_le : (F.filter (· ≤ certCutoff)).card = chosen.length + extSet.card := by
        rw [hsplit.1, hlow_card]
      have hhigh_le := htPrev F hF hcard_le
      have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
      have hnat_le : curAcc + tPrev ≤ target - 1 := by omega
      have hdiv_le : (curAcc : ℝ) / (certScale : ℝ) + (tPrev : ℝ) / (certScale : ℝ) ≤
          ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast hnat_le
      rw [hsplit.2, hext_eq]
      linarith
    · cases freeCur with
      | nil => simp [checkLeafSteps] at hchk
      | cons fNext freeMore =>
        cases lindCur with
        | nil => simp [checkLeafSteps] at hchk
        | cons lNext lindNext =>
          simp only [checkLeafSteps] at hchk
          set y := elemAt extSet u
          have hy_mem : y ∈ extSet := elemAt_mem hu_lt
          have hy_F : y ∈ F := (Finset.mem_filter.mp hy_mem).1
          have hy_bounds := (Finset.mem_filter.mp hy_mem).2
          have hprev_mem : elemAt extSet (u - 1) ∈ extSet := elemAt_mem (by omega)
          have hprev_F : elemAt extSet (u - 1) ∈ F := (Finset.mem_filter.mp hprev_mem).1
          have hprev_ge : nextCand ≤ elemAt extSet (u - 1) := (Finset.mem_filter.mp hprev_mem).2.1
          have hprev_lt_y : elemAt extSet (u - 1) < y := elemAt_strictMono (by omega) hu_lt
          have hnot_used := ext_diff_not_mem_usedDiffs hF hsub hle hused
            hprev_F hy_F (by omega) hprev_lt_y
          have hg_le_diff : g ≤ y - elemAt extSet (u - 1) := by
            by_contra hlt_g
            rw [not_le] at hlt_g
            exact hnot_used (hg_min (y - elemAt extSet (u - 1)) (by omega) hlt_g)
          have hreq_g : prevA + g ≤ y := by omega
          have hext_sidon : IsPositiveSidonFinset extSet :=
            isPositiveSidonFinset_subset hF (Finset.filter_subset _ F)
          have hgaps := consecutive_gaps_card_and_sum hext_sidon u hu_lt
          let gaps := (Finset.range u).image (fun v => elemAt extSet (v + 1) - elemAt extSet v)
          have hgaps_prop : ∀ d ∈ gaps, 1 ≤ d ∧ d ∉ usedDiffs := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨v, hv, rfl⟩
            rw [Finset.mem_range] at hv
            have hv_mem : elemAt extSet v ∈ extSet := elemAt_mem (by omega)
            have hvs_mem : elemAt extSet (v + 1) ∈ extSet := elemAt_mem (by omega)
            have hv_lt : elemAt extSet v < elemAt extSet (v + 1) :=
              elemAt_strictMono (Nat.lt_succ_self v) (by omega)
            refine ⟨by omega, ext_diff_not_mem_usedDiffs hF hsub hle hused
              (Finset.mem_filter.mp hv_mem).1 (Finset.mem_filter.mp hvs_mem).1 ?_ hv_lt⟩
            have hv_ge := (Finset.mem_filter.mp hv_mem).2.1
            omega
          let pref' := pref ++ [fNext]
          have hfull' : fullFree = pref' ++ freeMore := by
            rw [hfull]
            simp [pref']
          have hfree' : checkFreePrefix usedDiffs 1 (pref' ++ freeMore) = true :=
            hfull' ▸ hfree_all
          have hpref'_len : pref'.length = gaps.card := by
            rw [List.length_append, List.length_singleton, hpref_len, hgaps.1]
            omega
          have hsum_gaps := free_prefix_sum_le_gaps pref' 1 freeMore gaps hfree' hgaps_prop hpref'_len
          rw [hgaps.2] at hsum_gaps
          have hpref'_sum : pref'.sum = fdSum + fNext := by
            simp [pref', hfd_eq]
          have hzero_le_y : elemAt extSet 0 ≤ y := elemAt_mono (Nat.zero_le _) hu_lt
          have hreq_fd : aFirst + (fdSum + fNext) ≤ y := by omega
          have hlNext_le : lNext ≤ y := by
            have hl := hlind.1
            have hl_ext := lindstromLower_le_extSet_elemAt hF hu_lt
            rw [hlow_card] at hl_ext
            exact le_trans hl hl_ext
          let reqEnd := maxNat (prevA + g) (maxNat (aFirst + (fdSum + fNext)) lNext)
          have hreq_le_y : reqEnd ≤ y := by
            dsimp only [reqEnd]
            rw [maxNat_eq_max, maxNat_eq_max]
            exact max_le hreq_g (max_le hreq_fd hlNext_le)
          have hlast_lt_req : lastChosen < reqEnd := by
            have hlo_req : lastChosen + 1 ≤ aFirst + (fdSum + fNext) := by omega
            have hmid_req : aFirst + (fdSum + fNext) ≤ reqEnd := by
              dsimp only [reqEnd]
              rw [maxNat_eq_max, maxNat_eq_max]
              exact le_trans (le_max_left _ _) (le_max_right _ _)
            omega
          have hhi_le := checkRangeConflicts_sound hF hsub hle hused endWits reqEnd (certCutoff + 1)
            hlast_lt_req hchk y hy_F hreq_le_y
          omega
  | cons step moreSteps ih =>
    rcases step with ⟨aNext, gapWits⟩
    intro endWits freeCur pref u prevA fdSum curAcc tPrev lindCur tailCur
      hu_pos hu_le hfull hpref_len hfd_eq hprev_le hacc_le hlt_target htPrev hlind htail hchk
    rcases eq_or_lt_of_le hu_le with rfl | hu_lt
    · have hsplit := finsetReciprocalSum_split_three F hnext_le
      have hext_eq := finsetReciprocalSum_eq_sum_elemAt extSet
      have hcard_le : (F.filter (· ≤ certCutoff)).card = chosen.length + extSet.card := by
        rw [hsplit.1, hlow_card]
      have hhigh_le := htPrev F hF hcard_le
      have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
      have hnat_le : curAcc + tPrev ≤ target - 1 := by omega
      have hdiv_le : (curAcc : ℝ) / (certScale : ℝ) + (tPrev : ℝ) / (certScale : ℝ) ≤
          ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast hnat_le
      rw [hsplit.2, hext_eq]
      linarith
    · cases freeCur with
      | nil => simp [checkLeafSteps] at hchk
      | cons fNext freeMore =>
        cases lindCur with
        | nil => simp [checkLeafSteps] at hchk
        | cons lNext lindNext =>
          cases tailCur with
          | nil => simp [checkLeafSteps] at hchk
          | cons tNext tailNext =>
            simp only [checkLeafSteps, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
            rcases hchk with ⟨⟨⟨hreq_aNext, _⟩, hrange⟩, hlt_next, hmore⟩
            set y := elemAt extSet u with hy_def
            have hy_mem : y ∈ extSet := elemAt_mem hu_lt
            have hy_F : y ∈ F := (Finset.mem_filter.mp hy_mem).1
            have hprev_mem : elemAt extSet (u - 1) ∈ extSet := elemAt_mem (by omega)
            have hprev_F : elemAt extSet (u - 1) ∈ F := (Finset.mem_filter.mp hprev_mem).1
            have hprev_ge : nextCand ≤ elemAt extSet (u - 1) := (Finset.mem_filter.mp hprev_mem).2.1
            have hprev_lt_y : elemAt extSet (u - 1) < y := elemAt_strictMono (by omega) hu_lt
            have hnot_used := ext_diff_not_mem_usedDiffs hF hsub hle hused
              hprev_F hy_F (by omega) hprev_lt_y
            have hg_le_diff : g ≤ y - elemAt extSet (u - 1) := by
              by_contra hlt_g
              rw [not_le] at hlt_g
              exact hnot_used (hg_min (y - elemAt extSet (u - 1)) (by omega) hlt_g)
            have hreq_g : prevA + g ≤ y := by omega
            have hext_sidon : IsPositiveSidonFinset extSet :=
              isPositiveSidonFinset_subset hF (Finset.filter_subset _ F)
            have hgaps := consecutive_gaps_card_and_sum hext_sidon u hu_lt
            let gaps := (Finset.range u).image (fun v => elemAt extSet (v + 1) - elemAt extSet v)
            have hgaps_prop : ∀ d ∈ gaps, 1 ≤ d ∧ d ∉ usedDiffs := by
              intro d hd
              rcases Finset.mem_image.mp hd with ⟨v, hv, rfl⟩
              rw [Finset.mem_range] at hv
              have hv_mem : elemAt extSet v ∈ extSet := elemAt_mem (by omega)
              have hvs_mem : elemAt extSet (v + 1) ∈ extSet := elemAt_mem (by omega)
              have hv_lt : elemAt extSet v < elemAt extSet (v + 1) :=
                elemAt_strictMono (Nat.lt_succ_self v) (by omega)
              refine ⟨by omega, ext_diff_not_mem_usedDiffs hF hsub hle hused
                (Finset.mem_filter.mp hv_mem).1 (Finset.mem_filter.mp hvs_mem).1 ?_ hv_lt⟩
              have hv_ge := (Finset.mem_filter.mp hv_mem).2.1
              omega
            let pref' := pref ++ [fNext]
            have hfull' : fullFree = pref' ++ freeMore := by
              rw [hfull]
              simp [pref']
            have hfree' : checkFreePrefix usedDiffs 1 (pref' ++ freeMore) = true :=
              hfull' ▸ hfree_all
            have hpref'_len : pref'.length = gaps.card := by
              rw [List.length_append, List.length_singleton, hpref_len, hgaps.1]
              omega
            have hsum_gaps := free_prefix_sum_le_gaps pref' 1 freeMore gaps hfree' hgaps_prop hpref'_len
            rw [hgaps.2] at hsum_gaps
            have hpref'_sum : pref'.sum = fdSum + fNext := by
              simp [pref', hfd_eq]
            have hzero_le_y : elemAt extSet 0 ≤ y := elemAt_mono (Nat.zero_le _) hu_lt
            have hreq_fd : aFirst + (fdSum + fNext) ≤ y := by omega
            have hlNext_le : lNext ≤ y := by
              have hl := hlind.1
              have hl_ext := lindstromLower_le_extSet_elemAt hF hu_lt
              rw [hlow_card] at hl_ext
              exact le_trans hl hl_ext
            let req := maxNat (prevA + g) (maxNat (aFirst + (fdSum + fNext)) lNext)
            have hreq_le_y : req ≤ y := by
              dsimp only [req]
              rw [maxNat_eq_max, maxNat_eq_max]
              exact max_le hreq_g (max_le hreq_fd hlNext_le)
            have hlast_lt_req : lastChosen < req := by
              have ha_le_req : aFirst + (fdSum + fNext) ≤ req := by
                dsimp only [req]
                rw [maxNat_eq_max, maxNat_eq_max]
                exact le_trans (le_max_left _ _) (le_max_right _ _)
              omega
            have haNext_le_y : aNext ≤ y :=
              checkRangeConflicts_sound hF hsub hle hused gapWits req aNext
                hlast_lt_req hrange y hy_F hreq_le_y
            have haNext_pos : 1 ≤ aNext := by omega
            have hy_recip : (1 : ℝ) / (y : ℝ) ≤ (recipUpper aNext : ℝ) / (certScale : ℝ) :=
              one_div_le_recipUpper_of_le haNext_pos haNext_le_y
            have hacc_next :
                finsetReciprocalSum lowSet +
                  ∑ v ∈ Finset.range (u + 1), (1 : ℝ) / (elemAt extSet v : ℝ) ≤
                ((curAcc + recipUpper aNext : ℕ) : ℝ) / (certScale : ℝ) := by
              rw [Finset.sum_range_succ, ← hy_def, Nat.cast_add, add_div]
              linarith
            exact ih endWits freeMore pref' (u + 1) aNext (fdSum + fNext)
              (curAcc + recipUpper aNext) tNext lindNext tailNext
              (by omega) (by omega) hfull'
              (by rw [List.length_append, List.length_singleton, hpref_len]; omega)
              hpref'_sum.symm
              (by simpa [← hy_def] using haNext_le_y)
              hacc_next hlt_next htail.1 hlind.2 htail.2 hmore

private theorem checkLeaf_sound {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {chosen usedDiffs : List ℕ} {lastChosen target curSum nextCand : ℕ}
    {freeDiffs : List ℕ} {steps : List GreedyStepCert} {endWits lindRem tailRem : List ℕ}
    (htarget : 1 ≤ target) (hnext_le : nextCand ≤ certCutoff + 1)
    (hchosen_eq : F.filter (· < nextCand) = chosen.toFinset)
    (hnodup : chosen.Nodup)
    (hle : ∀ s ∈ chosen, s ≤ lastChosen)
    (hlast_lt : lastChosen < nextCand)
    (hused : UsedDiffsSound chosen usedDiffs)
    (hsum_low : finsetReciprocalSum (F.filter (· < nextCand)) ≤ (curSum : ℝ) / (certScale : ℝ))
    (hlind : LindRemValid chosen.length lindRem)
    (htail : TailRemValid chosen.length tailRem)
    (hchk : checkLeaf chosen usedDiffs target curSum nextCand
      freeDiffs steps endWits lindRem tailRem = true) :
    finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
  have hsub : ∀ s ∈ chosen, s ∈ F := by
    intro s hs
    have hmem : s ∈ F.filter (· < nextCand) := by
      rw [hchosen_eq]
      exact List.mem_toFinset.mpr hs
    exact (Finset.mem_filter.mp hmem).1
  have hlow_card : (F.filter (· < nextCand)).card = chosen.length := by
    rw [hchosen_eq, List.toFinset_card_of_nodup hnodup]
  set extSet := F.filter (fun z => nextCand ≤ z ∧ z ≤ certCutoff)
  cases tailRem with
  | nil => simp [checkLeaf] at hchk
  | cons tZero tailRest =>
    simp only [checkLeaf, Bool.and_eq_true, Nat.blt_eq] at hchk
    rcases hchk with ⟨hlt_zero, hrest_leaf⟩
    by_cases hext_empty : extSet.card = 0
    · have hsplit := finsetReciprocalSum_split_three F hnext_le
      have hext_eq_empty : extSet = ∅ := Finset.card_eq_zero.mp hext_empty
      have hcard_le : (F.filter (· ≤ certCutoff)).card = chosen.length := by
        rw [hsplit.1, hlow_card, hext_empty, Nat.add_zero]
      have hhigh_le := htail.1 F hF hcard_le
      have hext_sum_zero : finsetReciprocalSum extSet = 0 := by
        simp [finsetReciprocalSum, hext_eq_empty]
      have hscale_pos : (0 : ℝ) ≤ (certScale : ℝ) := by unfold certScale; norm_num
      have hnat_le : curSum + tZero ≤ target - 1 := by omega
      have hdiv_le : (curSum : ℝ) / (certScale : ℝ) + (tZero : ℝ) / (certScale : ℝ) ≤
          ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hscale_pos
        exact_mod_cast hnat_le
      rw [hsplit.2, hext_sum_zero, add_zero]
      linarith
    · have hext_pos : 0 < extSet.card := Nat.pos_of_ne_zero hext_empty
      set yZero := elemAt extSet 0 with hyZero_def
      have hyZero_mem : yZero ∈ extSet := elemAt_mem hext_pos
      have hyZero_F : yZero ∈ F := (Finset.mem_filter.mp hyZero_mem).1
      have hyZero_bounds := (Finset.mem_filter.mp hyZero_mem).2
      have hlind_zero := lindstromLower_le_extSet_elemAt hF hext_pos
      rw [hlow_card, Nat.add_zero] at hlind_zero
      cases steps with
      | nil =>
        cases lindRem with
        | nil => simp at hrest_leaf
        | cons lFirst lindMore =>
          have hlFirst_le : lFirst ≤ yZero := le_trans hlind.1 hlind_zero
          let reqFirst := maxNat nextCand lFirst
          have hreq_le : reqFirst ≤ yZero := by
            dsimp only [reqFirst]
            rw [maxNat_eq_max]
            exact max_le hyZero_bounds.1 hlFirst_le
          have hlast_req : lastChosen < reqFirst := by
            have hle_req : nextCand ≤ reqFirst := by
              dsimp only [reqFirst]
              rw [maxNat_eq_max]
              exact le_max_left _ _
            omega
          have hhi_le := checkRangeConflicts_sound hF hsub hle hused endWits
            reqFirst (certCutoff + 1) hlast_req hrest_leaf yZero hyZero_F hreq_le
          omega
      | cons firstStep moreSteps =>
        rcases firstStep with ⟨aFirst, gapWitsFirst⟩
        cases lindRem with
        | nil => simp at hrest_leaf
        | cons lFirst lindMore =>
          cases tailRest with
          | nil => simp at hrest_leaf
          | cons tFirst tailMore =>
            rcases freeDiffs with _ | ⟨g, freeRest⟩
            · simp at hrest_leaf
            · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hrest_leaf
              rcases hrest_leaf with ⟨⟨⟨hreq_aFirst, _⟩, hrange_first⟩, ⟨hlt_first, hfree_ok⟩, hgo⟩
              have hlFirst_le : lFirst ≤ yZero := le_trans hlind.1 hlind_zero
              let reqFirst := maxNat nextCand lFirst
              have hnext_req : nextCand ≤ reqFirst := by
                dsimp only [reqFirst]
                rw [maxNat_eq_max]
                exact le_max_left _ _
              have hreq_le : reqFirst ≤ yZero := by
                dsimp only [reqFirst]
                rw [maxNat_eq_max]
                exact max_le hyZero_bounds.1 hlFirst_le
              have hlast_req : lastChosen < reqFirst := by omega
              have haFirst_ge : nextCand ≤ aFirst := le_trans hnext_req hreq_aFirst
              have haFirst_le : aFirst ≤ yZero :=
                checkRangeConflicts_sound hF hsub hle hused gapWitsFirst reqFirst aFirst
                  hlast_req hrange_first yZero hyZero_F hreq_le
              have haFirst_pos : 1 ≤ aFirst := by omega
              have hyZero_recip : (1 : ℝ) / (yZero : ℝ) ≤
                  (recipUpper aFirst : ℝ) / (certScale : ℝ) :=
                one_div_le_recipUpper_of_le haFirst_pos haFirst_le
              have hacc_first :
                  finsetReciprocalSum (F.filter (· < nextCand)) +
                    ∑ v ∈ Finset.range 1, (1 : ℝ) / (elemAt extSet v : ℝ) ≤
                  ((curSum + recipUpper aFirst : ℕ) : ℝ) / (certScale : ℝ) := by
                rw [Finset.sum_range_one, ← hyZero_def, Nat.cast_add, add_div]
                linarith
              have hfree_head := hfree_ok
              simp only [checkFreePrefix, Bool.and_eq_true, Nat.ble_eq] at hfree_head
              rcases hfree_head with ⟨⟨hg_pos, hall_g⟩, _⟩
              have hg_min : ∀ d : ℕ, 1 ≤ d → d < g → d ∈ usedDiffs := by
                intro d hd_lo hd_hi
                exact allUsedFrom_sound (g - 1) 1 hall_g d hd_lo (by omega)
              exact checkLeafSteps_sound hF htarget hnext_le hsub hle hlast_lt hused
                hlow_card haFirst_ge (by simpa [← hyZero_def] using haFirst_le)
                hg_min hfree_ok moreSteps endWits (g :: freeRest) [] 1 aFirst 0
                (curSum + recipUpper aFirst) tFirst lindMore tailMore
                le_rfl hext_pos rfl rfl rfl (by simpa [← hyZero_def] using haFirst_le)
                hacc_first hlt_first htail.2.1 hlind.2 htail.2.2 hgo

/-- Inductive soundness of `verifyCompactTree` at arbitrary tree depth. -/
theorem verifyCompactTree_sound {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {target : ℕ} (htarget : 1 ≤ target) :
    ∀ (tree : CertTree) (chosen usedDiffs : List ℕ) (lastChosen curSum nextCand : ℕ)
      (lindRem tailRem : List ℕ),
      nextCand ≤ certCutoff + 1 →
      F.filter (· < nextCand) = chosen.toFinset →
      chosen.Nodup →
      (∀ s ∈ chosen, s ≤ lastChosen) →
      lastChosen < nextCand →
      UsedDiffsSound chosen usedDiffs →
      finsetReciprocalSum (F.filter (· < nextCand)) ≤ (curSum : ℝ) / (certScale : ℝ) →
      LindRemValid chosen.length lindRem →
      TailRemValid chosen.length tailRem →
      verifyCompactTree target tree chosen usedDiffs lastChosen curSum nextCand lindRem tailRem =
        true →
      finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
  intro tree
  induction tree with
  | lf freeDiffs steps endWits =>
    intro chosen usedDiffs lastChosen curSum nextCand lindRem tailRem
      hnext_le hchosen_eq hnodup hle hlast_lt hused hsum_low hlind htail hchk
    exact checkLeaf_sound hF htarget hnext_le hchosen_eq hnodup hle hlast_lt hused
      hsum_low hlind htail hchk
  | br cand skipWits takeChild skipSibling ihTake ihSkip =>
    intro chosen usedDiffs lastChosen curSum nextCand lindRem tailRem
      _ hchosen_eq hnodup hle hlast_lt hused hsum_low hlind htail hchk
    cases lindRem with
    | nil => simp [verifyCompactTree] at hchk
    | cons lHead lindNext =>
      cases tailRem with
      | nil => simp [verifyCompactTree] at hchk
      | cons tZero tailRest =>
        simp only [verifyCompactTree, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨_, hlast_cand⟩, hnext_cand⟩, hcand_cut⟩, hskip_range⟩,
          htake_ok, hskip_ok⟩
        have hsub : ∀ s ∈ chosen, s ∈ F := by
          intro s hs
          have hmem : s ∈ F.filter (· < nextCand) := by
            rw [hchosen_eq]
            exact List.mem_toFinset.mpr hs
          exact (Finset.mem_filter.mp hmem).1
        have hno_gap := checkRangeConflicts_sound hF hsub hle hused skipWits nextCand cand
          hlast_lt hskip_range
        have hfilt_cand : F.filter (· < cand) = F.filter (· < nextCand) := by
          ext z
          simp only [Finset.mem_filter]
          constructor
          · intro ⟨hz, hlt⟩
            by_contra hnot
            push Not at hnot
            have hge : nextCand ≤ z := hnot hz
            have hcand_le := hno_gap z hz hge
            omega
          · intro ⟨hz, hlt⟩
            exact ⟨hz, by omega⟩
        by_cases hmem_cand : cand ∈ F
        · have hfilt_succ : F.filter (· < cand + 1) = (cand :: chosen).toFinset := by
            ext z
            simp only [Finset.mem_filter, List.toFinset_cons, Finset.mem_insert]
            constructor
            · intro ⟨hz, hlt⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hzc | hlt'
              · exact Or.inl hzc
              · right
                have hz_low : z ∈ F.filter (· < cand) := Finset.mem_filter.mpr ⟨hz, hlt'⟩
                rw [hfilt_cand, hchosen_eq] at hz_low
                exact hz_low
            · rintro (hzc | hz_old)
              · rw [hzc]; exact ⟨hmem_cand, Nat.lt_succ_self cand⟩
              · rw [← hchosen_eq, ← hfilt_cand] at hz_old
                have hz_p := Finset.mem_filter.mp hz_old
                exact ⟨hz_p.1, Nat.lt_trans hz_p.2 (Nat.lt_succ_self cand)⟩
          have hnot_chosen : cand ∉ chosen := by
            intro hc
            have hle_c := hle cand hc
            omega
          have hnodup_next : (cand :: chosen).Nodup := List.nodup_cons.mpr ⟨hnot_chosen, hnodup⟩
          have hle_next : ∀ s ∈ cand :: chosen, s ≤ cand := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs_old
            · exact le_rfl
            · exact le_of_lt (lt_of_le_of_lt (hle s hs_old) hlast_cand)
          have hlt_chosen : ∀ s ∈ chosen, s < cand := fun s hs =>
            lt_of_le_of_lt (hle s hs) hlast_cand
          have hused_next : UsedDiffsSound (cand :: chosen) (prependDiffs cand chosen usedDiffs) :=
            prependDiffs_sound hused hlt_chosen
          have hinsert_eq : F.filter (· < cand + 1) = insert cand (F.filter (· < cand)) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · intro ⟨hz, hlt⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hzc | hlt'
              · exact Or.inl hzc
              · exact Or.inr ⟨hz, hlt'⟩
            · rintro (hzc | ⟨hz, hlt'⟩)
              · rw [hzc]; exact ⟨hmem_cand, Nat.lt_succ_self cand⟩
              · exact ⟨hz, Nat.lt_trans hlt' (Nat.lt_succ_self cand)⟩
          have hnot_in_filt : cand ∉ F.filter (· < cand) := by simp
          have hcand_recip : (1 : ℝ) / (cand : ℝ) ≤ (recipUpper cand : ℝ) / (certScale : ℝ) :=
            one_div_le_recipUpper_div_scale (by omega)
          have hsum_next :
              finsetReciprocalSum (F.filter (· < cand + 1)) ≤
                ((curSum + recipUpper cand : ℕ) : ℝ) / (certScale : ℝ) := by
            unfold finsetReciprocalSum at hsum_low ⊢
            rw [hinsert_eq, Finset.sum_insert hnot_in_filt, hfilt_cand, Nat.cast_add, add_div]
            linarith
          exact ihTake (cand :: chosen)
            (prependDiffs cand chosen usedDiffs) cand (curSum + recipUpper cand) (cand + 1)
            lindNext tailRest (by omega) hfilt_succ hnodup_next hle_next (Nat.lt_succ_self cand)
            hused_next hsum_next hlind.2 htail.2 htake_ok
        · have hfilt_succ : F.filter (· < cand + 1) = chosen.toFinset := by
            rw [← hchosen_eq, ← hfilt_cand]
            ext z
            simp only [Finset.mem_filter]
            constructor
            · intro ⟨hz, hlt⟩
              refine ⟨hz, ?_⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hzc | hlt'
              · exact absurd (hzc ▸ hz) hmem_cand
              · exact hlt'
            · intro ⟨hz, hlt'⟩
              exact ⟨hz, Nat.lt_trans hlt' (Nat.lt_succ_self cand)⟩
          have hsum_skip :
              finsetReciprocalSum (F.filter (· < cand + 1)) ≤ (curSum : ℝ) / (certScale : ℝ) := by
            have heq_f : F.filter (· < cand + 1) = F.filter (· < nextCand) := by
              rw [hfilt_succ, hchosen_eq]
            rw [heq_f]
            exact hsum_low
          exact ihSkip chosen usedDiffs lastChosen curSum
            (cand + 1) (lHead :: lindNext) (tZero :: tailRest) (by omega) hfilt_succ hnodup hle
            (by omega) hused hsum_skip hlind htail hskip_ok

/-- **Root Certificate Soundness Theorem**:
If `checkLindList 0 lindList = true`, `checkTailList 0 tailList = true`, and
`verifyCompactTree target tree [] [] 0 0 1 lindList tailList = true` (`1 ≤ target`), then every
positive Sidon `Finset F` satisfies
`finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ)`. -/
theorem finsetReciprocalSum_le_of_verifyCompactTree
    {target : ℕ} (htarget : 1 ≤ target)
    {tree : CertTree} {lindList tailList : List ℕ}
    (hlind : checkLindList 0 lindList = true)
    (htail : checkTailList 0 tailList = true)
    (htree : verifyCompactTree target tree [] [] 0 0 1 lindList tailList = true)
    (F : Finset ℕ) (hF : IsPositiveSidonFinset F) :
    finsetReciprocalSum F ≤ ((target - 1 : ℕ) : ℝ) / (certScale : ℝ) := by
  have hfilt_one : F.filter (· < 1) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hz
    have hpos := hF.1 z hz
    omega
  have hsum_zero : finsetReciprocalSum (F.filter (· < 1)) ≤ ((0 : ℕ) : ℝ) / (certScale : ℝ) := by
    rw [hfilt_one]
    simp [finsetReciprocalSum]
  exact verifyCompactTree_sound hF htarget tree [] [] 0 0 1 lindList tailList
    (by unfold certCutoff; omega)
    (by simpa using hfilt_one)
    List.nodup_nil
    (by intro _ hs; cases hs)
    Nat.one_pos
    (by intro _ hd; cases hd)
    hsum_zero
    (checkLindList_sound 0 lindList hlind)
    (checkTailList_sound 0 tailList htail)
    htree

theorem sidonLindstromTable_valid :
    checkLindList 0 sidonLindstromTable = true := rfl

private def buildLindTable (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | rem + 1 => lindstromLower start :: buildLindTable (start + 1) rem

private def zipTailSumScaled : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, acc => zipTailSumScaled as bs (acc + recipUpper (maxNat (certCutoff + a) b))
  | _, _, acc => acc

private def checkTailListFastLoop (fullTable : List ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | k, curHead :: nextSlice, t :: ts =>
    Nat.ble (k + 1) explicitTailCutoff &&
    Nat.ble (asymptoticTailScaled + zipTailSumScaled fullTable (curHead :: nextSlice) 0) t &&
    checkTailListFastLoop fullTable (k + 1) nextSlice ts
  | _, [], _ :: _ => false

private theorem zipTailSumScaled_eq_explicit (k : ℕ) :
    ∀ (rem bigRem acc : ℕ), rem ≤ bigRem → k + rem ≤ explicitTailCutoff →
      zipTailSumScaled
        (buildLindTable (explicitTailCutoff - rem + 1 - k) bigRem)
        (buildLindTable (explicitTailCutoff - rem + 1) rem) acc =
      explicitTailSumScaled k rem acc
  | 0, bigRem, acc, _, _ => by
    cases bigRem <;> rfl
  | _ + 1, 0, _, hle, _ => by omega
  | rem + 1, bigRem + 1, acc, _, hk => by
    have hstart_left :
        explicitTailCutoff - (rem + 1) + 1 - k = explicitTailCutoff - rem - k := by omega
    have hstart_right :
        explicitTailCutoff - (rem + 1) + 1 = explicitTailCutoff - rem := by omega
    have hnext_left :
        explicitTailCutoff - rem - k + 1 = explicitTailCutoff - rem + 1 - k := by omega
    unfold buildLindTable zipTailSumScaled explicitTailSumScaled
    rw [hstart_left, hstart_right, hnext_left]
    exact zipTailSumScaled_eq_explicit k rem bigRem _ (by omega) (by omega)

private theorem checkTailListFastLoop_imp_checkTailList :
    ∀ (ts : List ℕ) (k rem : ℕ),
      k + rem = explicitTailCutoff →
      checkTailListFastLoop (buildLindTable 1 explicitTailCutoff) k
        (buildLindTable (k + 1) rem) ts = true →
      checkTailList k ts = true
  | [], _, _, _, _ => rfl
  | _ :: _, _, 0, _, h => by simp [buildLindTable, checkTailListFastLoop] at h
  | t :: ts, k, rem + 1, hkrem, h => by
    have hcons : buildLindTable (k + 1) (rem + 1) =
        lindstromLower (k + 1) :: buildLindTable (k + 1 + 1) rem := rfl
    rw [hcons] at h
    unfold checkTailListFastLoop at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hble_k, hble_t⟩, hrest⟩
    have hzip := zipTailSumScaled_eq_explicit k (rem + 1) explicitTailCutoff 0
      (by omega) (by omega)
    have hsub_rem : explicitTailCutoff - k = rem + 1 := by omega
    have hleft_one : explicitTailCutoff - (rem + 1) + 1 - k = 1 := by omega
    have hright_k : explicitTailCutoff - (rem + 1) + 1 = k + 1 := by omega
    rw [hleft_one, hright_k, hcons] at hzip
    rw [hzip, ← hsub_rem] at hble_t
    have ih := checkTailListFastLoop_imp_checkTailList ts (k + 1) rem (by omega) hrest
    unfold checkTailList
    rw [hble_k, hble_t, ih]
    rfl

private theorem checkTailList_append :
    ∀ (as bs : List ℕ) (k : ℕ),
      checkTailList k as = true →
      checkTailList (k + as.length) bs = true →
      checkTailList k (as ++ bs) = true
  | [], bs, k, _, hbs => by simpa using hbs
  | a :: as, bs, k, has, hbs => by
    rw [List.cons_append]
    unfold checkTailList at has ⊢
    simp only [Bool.and_eq_true] at has ⊢
    rcases has with ⟨⟨ha_lt, ha_le⟩, ha_rest⟩
    refine ⟨⟨ha_lt, ha_le⟩, checkTailList_append as bs (k + 1) ha_rest ?_⟩
    have hidx : (k + 1) + as.length = k + (a :: as).length := by
      simp only [List.length_cons]; omega
    rw [hidx]; exact hbs

private def sidonTailFirstHalf : List ℕ :=
  [55573152744, 55571498988, 55562710211, 55539366727, 55494915707,
   55423445718, 55319545890, 55178611324, 54997064089, 54771006157,
   54499429303, 54179185615, 53810014690, 53391795252, 52925408660,
   52410439381, 51849675323, 51241913756, 50593626741, 49901458639]

private def sidonTailSecondHalf : List ℕ :=
  [49172993504, 48410163878, 47612079281, 46783429806, 45932339408,
   45049726874, 44152060805, 43230327479, 42292241175, 41342573558,
   40381942622, 39405380122, 38422095952, 37432976268, 36439927608,
   35443911671, 34445907678, 33446906678, 32478852466, 31563939382,
   30698138516]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem sidonTailFirstHalf_fast :
    checkTailListFastLoop (buildLindTable 1 explicitTailCutoff) 0
      (buildLindTable 1 1000) sidonTailFirstHalf = true := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem sidonTailSecondHalf_fast :
    checkTailListFastLoop (buildLindTable 1 explicitTailCutoff) 20
      (buildLindTable 21 980) sidonTailSecondHalf = true := rfl

theorem sidonTailTable_valid :
    checkTailList 0 sidonTailTable = true := by
  have htable : sidonTailTable = sidonTailFirstHalf ++ sidonTailSecondHalf := rfl
  have hlen : 0 + sidonTailFirstHalf.length = 20 := rfl
  have hfirst : checkTailList 0 sidonTailFirstHalf = true :=
    checkTailListFastLoop_imp_checkTailList sidonTailFirstHalf 0 1000
      (by unfold explicitTailCutoff; omega) sidonTailFirstHalf_fast
  have hsecond : checkTailList (0 + sidonTailFirstHalf.length) sidonTailSecondHalf = true := by
    rw [hlen]
    exact checkTailListFastLoop_imp_checkTailList sidonTailSecondHalf 20 980
      (by unfold explicitTailCutoff; omega) sidonTailSecondHalf_fast
  rw [htable]
  exact checkTailList_append sidonTailFirstHalf sidonTailSecondHalf 0 hfirst hsecond

end TruthMines.SidonDistinctDistanceConstant
