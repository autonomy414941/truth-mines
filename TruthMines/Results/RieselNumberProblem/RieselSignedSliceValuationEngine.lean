module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Choose.Sum
public import TruthMines.Results.RieselNumberProblem.MinimumCoveringCardinalityBarrier
public import TruthMines.Results.SierpinskiSelfridgeCoverings.PrimeSliceValuationEngine

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RieselNumberProblem

open TruthMines.Results.SierpinskiSelfridgeCoverings

/-!
# Signed-Slice Valuation Engine for Riesel Prime Coverings

Unconditional pure-`ℕ` valuation and counting engine bounding the number of high-order primes
(`P^2 ∣ multOrderTwo r` and `P^3 ∣ multOrderTwo r`) in any finite Riesel prime covering set `S`
of an odd multiplier `k ≥ 1` whenever a signed difference `Q = |k - 2^e|` is prime and an odd
prime `P` divides `multOrderTwo Q`.

Unlike Sierpiński numbers (`k + 2^e` always positive), Riesel candidates `k` admit both
`k > 2^e` (`Q = k - 2^e`, e.g. `k = 31859, 129007`) and `k < 2^e` (`Q = 2^e - k`, e.g.
`k = 23669, 81041, 121889`). Both regimes satisfy the exact same modular congruence
`k^h ≡ 2^(e*h) [MOD r]` whenever `multOrderTwo r ∣ (n + e) * h`.
-/

/-- Unsigned difference `|k - 2^e|` for Riesel signed-slice reductions. -/
def rieselSliceDiff (k e : ℕ) : ℕ :=
  if k ≤ 2 ^ e then 2 ^ e - k else k - 2 ^ e

theorem rieselSliceDiff_le_max (k e : ℕ) : rieselSliceDiff k e ≤ max k (2 ^ e) := by
  unfold rieselSliceDiff
  split_ifs
  · exact le_trans (Nat.sub_le _ _) (le_max_right _ _)
  · exact le_trans (Nat.sub_le _ _) (le_max_left _ _)

theorem rieselSliceDiff_pos_of_odd {k e : ℕ} (hk : Odd k) (he : 1 ≤ e) :
    0 < rieselSliceDiff k e := by
  unfold rieselSliceDiff
  have hne : k ≠ 2 ^ e := by
    intro h
    have heven : Even (2 ^ e) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rw [← h] at heven
    exact (Nat.not_odd_iff_even.mpr heven) hk
  split_ifs <;> omega

theorem dvd_rieselSliceDiff_iff_modEq {r k e : ℕ} :
    r ∣ rieselSliceDiff k e ↔ k ≡ 2 ^ e [MOD r] := by
  unfold rieselSliceDiff
  split_ifs with h
  · exact (Nat.modEq_iff_dvd' h).symm
  · exact (Nat.modEq_iff_dvd' (Nat.le_of_not_ge h)).symm.trans Nat.ModEq.comm

/-- Signed-slice congruence lifting for Riesel terms: if `r` is an odd prime dividing
`k * 2^n - 1` (`1 ≤ k`) and `multOrderTwo r ∣ (n + e) * h`, then
`r ∣ rieselSliceDiff (k^h) (e*h)`. -/
theorem dvd_rieselSliceDiff_pow_of_multOrderTwo_dvd {r k n e h : ℕ}
    (hk : 1 ≤ k) (hodd_r : Odd r)
    (hdvd_term : r ∣ k * 2 ^ n - 1)
    (hord_dvd : multOrderTwo r ∣ (n + e) * h) :
    r ∣ rieselSliceDiff (k ^ h) (e * h) := by
  rw [dvd_rieselSliceDiff_iff_modEq]
  have hge1 : 1 ≤ k * 2 ^ n := Nat.mul_le_mul hk Nat.one_le_two_pow
  have hmod1 : k * 2 ^ n ≡ 1 [MOD r] := ((Nat.modEq_iff_dvd' hge1).mpr hdvd_term).symm
  have hpow1 : (k * 2 ^ n) ^ h ≡ 1 ^ h [MOD r] := hmod1.pow h
  rw [one_pow, mul_pow] at hpow1
  have hmul2e : k ^ h * (2 ^ n) ^ h * 2 ^ (e * h) ≡ 1 * 2 ^ (e * h) [MOD r] :=
    hpow1.mul_right (2 ^ (e * h))
  have hexp : (2 ^ n) ^ h * 2 ^ (e * h) = 2 ^ ((n + e) * h) := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [mul_assoc, hexp, one_mul] at hmul2e
  have h2_mod1 : 2 ^ ((n + e) * h) ≡ 1 [MOD r] :=
    (two_pow_modEq_one_iff_multOrderTwo_dvd hodd_r).mpr hord_dvd
  have hkh_mod : k ^ h * 2 ^ ((n + e) * h) ≡ k ^ h * 1 [MOD r] :=
    h2_mod1.mul_left (k ^ h)
  rw [mul_one] at hkh_mod
  exact hkh_mod.symm.trans hmul2e

/-- Fast pure-`ℕ` Riesel signed-slice candidate divisor check for `q = 2*h*j + 1`:
tests `k^h ≡ (2^e)^h [MOD q]` directly via `powModBin`. -/
def isRieselSliceCandidateDivisor (k twoPowE h j : ℕ) : Bool :=
  let q := 2 * h * j + 1
  if (q % 3 == 0 && Nat.ble 4 q) || (q % 5 == 0 && Nat.ble 6 q) ||
     (q % 7 == 0 && Nat.ble 8 q) || (q % 11 == 0 && Nat.ble 12 q) ||
     (q % 13 == 0 && Nat.ble 14 q) || (q % 17 == 0 && Nat.ble 18 q) ||
     (q % 19 == 0 && Nat.ble 20 q) || (q % 23 == 0 && Nat.ble 24 q) then
    false
  else
    powModBin k h q 32 == powModBin twoPowE h q 32

def checkRieselSliceLeaf (k twoPowE h bound : ℕ) (allowed : List ℕ) (j : ℕ) : Bool :=
  if Nat.ble 1 j && Nat.ble j bound then
    if isRieselSliceCandidateDivisor k twoPowE h j then listContainsNat allowed j else true
  else true

def checkRieselSliceTree (k twoPowE h bound : ℕ) (allowed : List ℕ) : ℕ → ℕ → Bool
  | 0, base => checkRieselSliceLeaf k twoPowE h bound allowed base
  | d + 1, base =>
      if Nat.ble (bound + 1) base then true
      else
        checkRieselSliceTree k twoPowE h bound allowed d base &&
          checkRieselSliceTree k twoPowE h bound allowed d (base + pow2Rec d)

theorem riesel_prime_cand_true_of_dvd {k e h j : ℕ}
    (hp : Nat.Prime (2 * h * j + 1))
    (hdvd : (2 * h * j + 1) ∣ rieselSliceDiff (k ^ h) (e * h)) :
    isRieselSliceCandidateDivisor k (2 ^ e) h j = true := by
  set q := 2 * h * j + 1
  unfold isRieselSliceCandidateDivisor
  have hwheel_false :
      ((q % 3 == 0 && Nat.ble 4 q) || (q % 5 == 0 && Nat.ble 6 q) ||
       (q % 7 == 0 && Nat.ble 8 q) || (q % 11 == 0 && Nat.ble 12 q) ||
       (q % 13 == 0 && Nat.ble 14 q) || (q % 17 == 0 && Nat.ble 18 q) ||
       (q % 19 == 0 && Nat.ble 20 q) || (q % 23 == 0 && Nat.ble 24 q)) = false := by
    by_contra htr
    have htr' : ((q % 3 == 0 && Nat.ble 4 q) || (q % 5 == 0 && Nat.ble 6 q) ||
       (q % 7 == 0 && Nat.ble 8 q) || (q % 11 == 0 && Nat.ble 12 q) ||
       (q % 13 == 0 && Nat.ble 14 q) || (q % 17 == 0 && Nat.ble 18 q) ||
       (q % 19 == 0 && Nat.ble 20 q) || (q % 23 == 0 && Nat.ble 24 q)) = true :=
      Bool.eq_true_of_not_eq_false htr
    have hbad : ∀ d : ℕ, 1 < d → (q % d == 0 && Nat.ble (d + 1) q) = true → False := by
      intro d hd1 hb
      rcases Bool.and_eq_true_iff.mp hb with ⟨hm, hle⟩
      have hdvd_d : d ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)
      have hlt_d : d < q := Nat.le_of_ble_eq_true hle
      rcases (Nat.dvd_prime hp).mp hdvd_d with rfl | rfl <;> omega
    rcases Bool.or_eq_true_iff.mp htr' with h7 | h23
    · rcases Bool.or_eq_true_iff.mp h7 with h6 | h19
      · rcases Bool.or_eq_true_iff.mp h6 with h5 | h17
        · rcases Bool.or_eq_true_iff.mp h5 with h4 | h13
          · rcases Bool.or_eq_true_iff.mp h4 with h3 | h11
            · rcases Bool.or_eq_true_iff.mp h3 with h2 | h_7
              · rcases Bool.or_eq_true_iff.mp h2 with h_3 | h_5
                · exact hbad 3 (by decide) h_3
                · exact hbad 5 (by decide) h_5
              · exact hbad 7 (by decide) h_7
            · exact hbad 11 (by decide) h11
          · exact hbad 13 (by decide) h13
        · exact hbad 17 (by decide) h17
      · exact hbad 19 (by decide) h19
    · exact hbad 23 (by decide) h23
  change (if ((q % 3 == 0 && Nat.ble 4 q) || (q % 5 == 0 && Nat.ble 6 q) ||
       (q % 7 == 0 && Nat.ble 8 q) || (q % 11 == 0 && Nat.ble 12 q) ||
       (q % 13 == 0 && Nat.ble 14 q) || (q % 17 == 0 && Nat.ble 18 q) ||
       (q % 19 == 0 && Nat.ble 20 q) || (q % 23 == 0 && Nat.ble 24 q)) then false
     else (powModBin k h q 32 == powModBin (2 ^ e) h q 32)) = true
  rw [hwheel_false]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  rw [powModBin_eq k 32 h q, powModBin_eq (2 ^ e) 32 h q, ← pow_mul]
  exact dvd_rieselSliceDiff_iff_modEq.mp hdvd

theorem mem_allowed_of_checkRieselSliceTree {k twoPowE h bound : ℕ} {allowed : List ℕ} :
    ∀ {depth base j : ℕ}, base ≤ j → j < base + 2 ^ depth → 1 ≤ j → j ≤ bound →
      isRieselSliceCandidateDivisor k twoPowE h j = true →
      checkRieselSliceTree k twoPowE h bound allowed depth base = true →
      j ∈ allowed
  | 0, base, j, hle, hlt, hj1, hjb, hcand, hchk => by
      have hjeq : j = base := by simp at hlt; omega
      subst hjeq
      unfold checkRieselSliceTree checkRieselSliceLeaf at hchk
      rw [Nat.ble_eq_true_of_le hj1, Nat.ble_eq_true_of_le hjb, hcand] at hchk
      exact mem_of_listContainsNat (by simpa using hchk)
  | depth + 1, base, j, hle, hlt, hj1, hjb, hcand, hchk => by
      unfold checkRieselSliceTree at hchk
      by_cases hble : Nat.ble (bound + 1) base = true
      · have := Nat.le_of_ble_eq_true hble; omega
      · have hnot : Nat.ble (bound + 1) base = false := Bool.eq_false_iff.mpr hble
        rw [hnot] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases Bool.and_eq_true_iff.mp hchk with ⟨hL, hR⟩
        by_cases hmid : j < base + 2 ^ depth
        · exact mem_allowed_of_checkRieselSliceTree hle hmid hj1 hjb hcand hL
        · rw [pow2Rec_eq depth] at hR
          have hltR : j < (base + 2 ^ depth) + 2 ^ depth := by
            rw [Nat.pow_succ] at hlt; omega
          exact mem_allowed_of_checkRieselSliceTree (Nat.le_of_not_lt hmid) hltR hj1 hjb hcand hR

/-- Pure-analytic rational-window cardinality cap for Riesel signed slices (zero scan loops):
if `B₀ = (2 * h * s) / 3 ≥ 1`, `u * (h / w + 1) ≤ s`, `k ≤ M`, `2^e ≤ M`, `Odd k`, `1 ≤ e`,
and `2 * M^w < B₀^u` (`w ≥ 1`), then any set `T` of distinct primes dividing
`rieselSliceDiff (k^h) (e*h)` with `2*h ∣ r - 1` has `T.card < s`. -/
theorem card_lt_of_riesel_zero_loop_window {T : Finset ℕ} {k e h s u w M : ℕ}
    (hk_odd : Odd k) (he1 : 1 ≤ e)
    (hh : 1 ≤ h) (hs : 1 ≤ s) (hw : 1 ≤ w)
    (hkM : k ≤ M) (heM : 2 ^ e ≤ M)
    (huq : u * (h / w + 1) ≤ s)
    (hBpos : 1 ≤ (2 * h * s) / 3)
    (hwin : 2 * M ^ w < ((2 * h * s) / 3) ^ u)
    (hprime : ∀ r ∈ T, Nat.Prime r)
    (hdvd : ∀ r ∈ T, r ∣ rieselSliceDiff (k ^ h) (e * h))
    (hcong : ∀ r ∈ T, 2 * h ∣ r - 1) :
    T.card < s := by
  by_contra hge
  have hcard : s ≤ T.card := Nat.le_of_not_lt hge
  have hA_pos : 0 < rieselSliceDiff (k ^ h) (e * h) :=
    rieselSliceDiff_pos_of_odd (Odd.pow hk_odd) (Nat.mul_pos he1 hh)
  have hlt_A := mul_pow_factorial_lt_of_congruent_primes hA_pos hh hs hcard hprime hdvd hcong
  set B₀ := (2 * h * s) / 3
  have h3B : 3 * B₀ ≤ 2 * h * s := Nat.mul_div_le (2 * h * s) 3
  have hB_le_fac : B₀ ^ s ≤ (2 * h) ^ s * Nat.factorial s := by
    have h3pos : 0 < 3 ^ s := by positivity
    suffices hmul : 3 ^ s * B₀ ^ s ≤ 3 ^ s * ((2 * h) ^ s * Nat.factorial s) from
      Nat.le_of_mul_le_mul_left hmul h3pos
    calc
      3 ^ s * B₀ ^ s = (3 * B₀) ^ s := by rw [mul_pow]
      _ ≤ (2 * h * s) ^ s := Nat.pow_le_pow_left h3B s
      _ = (2 * h) ^ s * s ^ s := by rw [mul_pow]
      _ ≤ (2 * h) ^ s * (3 ^ s * Nat.factorial s) :=
          Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_factorial s)
      _ = 3 ^ s * ((2 * h) ^ s * Nat.factorial s) := by ring
  let q := h / w + 1
  have hq_pos : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le (h / w))
  have h_le_wq : h ≤ w * q := by
    have hdiv := Nat.div_add_mod h w
    have hmod : h % w < w := Nat.mod_lt h hw
    have hwq : w * q = w * (h / w) + w := by dsimp [q]; ring
    omega
  have hM_pos : 1 ≤ M := le_trans Nat.one_le_two_pow heM
  have hA_le : rieselSliceDiff (k ^ h) (e * h) ≤ 2 * M ^ (w * q) := by
    have hk_le : k ^ h ≤ M ^ h := Nat.pow_le_pow_left hkM h
    have he_le : 2 ^ (e * h) ≤ M ^ h := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left heM h
    have hMh_le : M ^ h ≤ M ^ (w * q) := Nat.pow_le_pow_right hM_pos h_le_wq
    have hdiff_le := rieselSliceDiff_le_max (k ^ h) (e * h)
    omega
  have h2_le_2q : 2 ≤ 2 ^ q := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_pos
  have h2Mwq : 2 * M ^ (w * q) < B₀ ^ s := by
    calc
      2 * M ^ (w * q) = 2 * (M ^ w) ^ q := by rw [pow_mul]
      _ ≤ 2 ^ q * (M ^ w) ^ q := Nat.mul_le_mul_right _ h2_le_2q
      _ = (2 * M ^ w) ^ q := by rw [mul_pow]
      _ < (B₀ ^ u) ^ q := Nat.pow_lt_pow_left hwin (Nat.succ_ne_zero (h / w))
      _ = B₀ ^ (u * q) := by rw [← pow_mul]
      _ ≤ B₀ ^ s := Nat.pow_le_pow_right hBpos huq
  exact Nat.lt_irrefl _ (lt_trans h2Mwq (lt_of_le_of_lt hB_le_fac (lt_of_lt_of_le hlt_A hA_le)))

/-- Bounded-scan rational-window cardinality cap for Riesel signed slices using a balanced binary
verification tree of depth `depth` (`bound < 1 + 2^depth`). -/
theorem card_lt_of_riesel_scanned_window {T : Finset ℕ} {k e h bound depth s u w M : ℕ}
    {allowed : List ℕ}
    (hk_odd : Odd k) (he1 : 1 ≤ e)
    (hh : 1 ≤ h) (hw : 1 ≤ w) (hCs : allowed.length < s)
    (hcov_scan : bound < 1 + 2 ^ depth)
    (hcheck : checkRieselSliceTree k (2 ^ e) h bound allowed depth 1 = true)
    (hkM : k ≤ M) (heM : 2 ^ e ≤ M)
    (huq : u * (h / w + 1) ≤ s - allowed.length)
    (hwin : 2 * M ^ w < (2 * h * (bound + 1)) ^ u)
    (hprime : ∀ r ∈ T, Nat.Prime r)
    (hdvd : ∀ r ∈ T, r ∣ rieselSliceDiff (k ^ h) (e * h))
    (hcong : ∀ r ∈ T, 2 * h ∣ r - 1) :
    T.card < s := by
  classical
  by_contra hge
  have hcard : s ≤ T.card := Nat.le_of_not_lt hge
  rcases Finset.exists_subset_card_eq hcard with ⟨T₀, hT₀_sub, hT₀_card⟩
  have hA_pos : 0 < rieselSliceDiff (k ^ h) (e * h) :=
    rieselSliceDiff_pos_of_odd (Odd.pow hk_odd) (Nat.mul_pos he1 hh)
  have hprod_le_A : (∏ r ∈ T₀, r) ≤ rieselSliceDiff (k ^ h) (e * h) :=
    Nat.le_of_dvd hA_pos (prod_primes_dvd (fun r hr => hprime r (hT₀_sub hr))
      (fun r hr => hdvd r (hT₀_sub hr)))
  set C := allowed.length
  set T_low := T₀.filter (fun r => r ≤ 2 * h * bound + 1)
  set T_high := T₀.filter (fun r => ¬ r ≤ 2 * h * bound + 1)
  have hlow_le_C : T_low.card ≤ C := by
    let g : ℕ → ℕ := fun r => (r - 1) / (2 * h)
    have hg_maps : Set.MapsTo g ↑T_low ↑allowed.toFinset := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrT₀, hr_le⟩
      have hr_p : Nat.Prime r := hprime r (hT₀_sub hrT₀)
      have hr_gt1 : 1 < r := hr_p.one_lt
      have hmul : 2 * h * g r = r - 1 := Nat.mul_div_cancel' (hcong r (hT₀_sub hrT₀))
      have hgr_ge1 : 1 ≤ g r := by
        by_contra h0; have : g r = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      have hgr_le : g r ≤ bound := by
        have hle_mul : 2 * h * g r ≤ 2 * h * bound := by omega
        exact Nat.le_of_mul_le_mul_left hle_mul (by omega)
      have hreq : 2 * h * g r + 1 = r := by omega
      have hcand : isRieselSliceCandidateDivisor k (2 ^ e) h (g r) = true :=
        riesel_prime_cand_true_of_dvd (hreq.symm ▸ hr_p) (hreq.symm ▸ hdvd r (hT₀_sub hrT₀))
      exact List.mem_toFinset.mpr
        (mem_allowed_of_checkRieselSliceTree hgr_ge1 (lt_of_le_of_lt hgr_le hcov_scan)
          hgr_ge1 hgr_le hcand hcheck)
    have hg_inj : Set.InjOn g ↑T_low := by
      intro r₁ hr₁ r₂ hr₂ heq
      rcases Finset.mem_filter.mp hr₁ with ⟨h1, _⟩
      rcases Finset.mem_filter.mp hr₂ with ⟨h2, _⟩
      have m1 : 2 * h * g r₁ = r₁ - 1 := Nat.mul_div_cancel' (hcong r₁ (hT₀_sub h1))
      have m2 : 2 * h * g r₂ = r₂ - 1 := Nat.mul_div_cancel' (hcong r₂ (hT₀_sub h2))
      have p1 : 1 < r₁ := (hprime r₁ (hT₀_sub h1)).one_lt
      have p2 : 1 < r₂ := (hprime r₂ (hT₀_sub h2)).one_lt
      have e1 : 2 * h * g r₁ + 1 = r₁ := by omega
      have e2 : 2 * h * g r₂ + 1 = r₂ := by omega
      rw [← e1, ← e2, heq]
    exact le_trans (Finset.card_le_card_of_injOn g hg_maps hg_inj) (List.toFinset_card_le allowed)
  have hsum_cards : T_low.card + T_high.card = s := by
    rw [Finset.card_filter_add_card_filter_not, hT₀_card]
  have hhigh_ge : s - C ≤ T_high.card := by omega
  have hhigh_nonempty : T_high.Nonempty := Finset.card_pos.mp (by omega)
  have hhigh_gt : ∀ r ∈ T_high, 2 * h * (bound + 1) < r := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrT₀, hr_gt⟩
    rcases hcong r (hT₀_sub hrT₀) with ⟨j, hj⟩
    have hr_gt1 : 1 < r := (hprime r (hT₀_sub hrT₀)).one_lt
    have hmul_lt : 2 * h * bound < 2 * h * j := by omega
    have hbj : bound < j := Nat.lt_of_mul_lt_mul_left hmul_lt
    have hle_j : 2 * h * (bound + 1) ≤ 2 * h * j := Nat.mul_le_mul_left (2 * h) (by omega)
    omega
  have hB1_pos : 1 ≤ 2 * h * (bound + 1) := by
    have : 1 ≤ 2 * h := by omega
    exact Nat.mul_le_mul this (Nat.succ_le_succ (Nat.zero_le bound))
  have hprod_gt : (2 * h * (bound + 1)) ^ (s - C) < ∏ r ∈ T₀, r := by
    have hpos_low : 1 ≤ ∏ r ∈ T_low, r :=
      Finset.one_le_prod fun r hr => (hprime r (hT₀_sub (Finset.mem_filter.mp hr).1)).pos
    rcases hhigh_nonempty with ⟨r₀, hr₀⟩
    have hhigh_strict : (2 * h * (bound + 1)) ^ T_high.card < ∏ r ∈ T_high, r := by
      have hcard_er : T_high.card = (T_high.erase r₀).card + 1 := by
        have := Finset.card_erase_add_one hr₀; omega
      have hnot₀ : r₀ ∉ T_high.erase r₀ := by simp
      conv_lhs => rw [hcard_er, Nat.pow_succ, mul_comm]
      conv_rhs => rw [← Finset.insert_erase hr₀, Finset.prod_insert hnot₀]
      have hpos_pow : 0 < (2 * h * (bound + 1)) ^ (T_high.erase r₀).card := by positivity
      have hle_er : (2 * h * (bound + 1)) ^ (T_high.erase r₀).card ≤ ∏ r ∈ T_high.erase r₀, r := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun r hr =>
          Nat.le_of_lt (hhigh_gt r (Finset.mem_of_mem_erase hr))
      calc
        (2 * h * (bound + 1)) * (2 * h * (bound + 1)) ^ (T_high.erase r₀).card
            < r₀ * (2 * h * (bound + 1)) ^ (T_high.erase r₀).card :=
            Nat.mul_lt_mul_of_pos_right (hhigh_gt r₀ hr₀) hpos_pow
        _ ≤ r₀ * ∏ r ∈ T_high.erase r₀, r := Nat.mul_le_mul_left r₀ hle_er
    have hpow_mono : (2 * h * (bound + 1)) ^ (s - C) ≤ (2 * h * (bound + 1)) ^ T_high.card :=
      Nat.pow_le_pow_right hB1_pos hhigh_ge
    have hsplit_prod : (∏ r ∈ T_low, r) * (∏ r ∈ T_high, r) = ∏ r ∈ T₀, r :=
      Finset.prod_filter_mul_prod_filter_not T₀ (fun r => r ≤ 2 * h * bound + 1) id
    calc
      (2 * h * (bound + 1)) ^ (s - C)
          ≤ 1 * (2 * h * (bound + 1)) ^ T_high.card := by simpa using hpow_mono
      _ < (∏ r ∈ T_low, r) * (∏ r ∈ T_high, r) :=
          Nat.mul_lt_mul_of_le_of_lt hpos_low hhigh_strict
            (lt_of_lt_of_le Nat.zero_lt_one hpos_low)
      _ = ∏ r ∈ T₀, r := hsplit_prod
  let q := h / w + 1
  have hq_pos : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le (h / w))
  have h_le_wq : h ≤ w * q := by
    have hdiv := Nat.div_add_mod h w
    have hmod : h % w < w := Nat.mod_lt h hw
    have hwq : w * q = w * (h / w) + w := by dsimp [q]; ring
    omega
  have hM_pos : 1 ≤ M := le_trans Nat.one_le_two_pow heM
  have hA_le : rieselSliceDiff (k ^ h) (e * h) ≤ 2 * M ^ (w * q) := by
    have hk_le : k ^ h ≤ M ^ h := Nat.pow_le_pow_left hkM h
    have he_le : 2 ^ (e * h) ≤ M ^ h := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left heM h
    have hMh_le : M ^ h ≤ M ^ (w * q) := Nat.pow_le_pow_right hM_pos h_le_wq
    have hdiff_le := rieselSliceDiff_le_max (k ^ h) (e * h)
    omega
  have h2_le_2q : 2 ≤ 2 ^ q := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_pos
  have h2Mwq : 2 * M ^ (w * q) < (2 * h * (bound + 1)) ^ (s - C) := by
    calc
      2 * M ^ (w * q) = 2 * (M ^ w) ^ q := by rw [pow_mul]
      _ ≤ 2 ^ q * (M ^ w) ^ q := Nat.mul_le_mul_right _ h2_le_2q
      _ = (2 * M ^ w) ^ q := by rw [mul_pow]
      _ < ((2 * h * (bound + 1)) ^ u) ^ q :=
          Nat.pow_lt_pow_left hwin (Nat.succ_ne_zero (h / w))
      _ = (2 * h * (bound + 1)) ^ (u * q) := by rw [← pow_mul]
      _ ≤ (2 * h * (bound + 1)) ^ (s - C) := Nat.pow_le_pow_right hB1_pos huq
  exact Nat.lt_irrefl _ (lt_trans h2Mwq (lt_of_lt_of_le hprod_gt (le_trans hprod_le_A hA_le)))

/-- Shared fiber cardinality lemma for Riesel coverings: if `d ∣ P^L` (`P^L = d * q`, `0 < d`),
then for any odd prime `r` with `d ∣ multOrderTwo r`, at most `q` indices `c ∈ range (P^L)`
with `n_of c % (P^L) = c` can satisfy `r ∣ k * 2^(n_of c) - 1`. -/
theorem card_riesel_fiber_le_of_dvd_multOrderTwo {k P L d q r : ℕ} {n_of r_of : ℕ → ℕ}
    (hk : 1 ≤ k) (hd : 0 < d) (hPL : P ^ L = d * q) (hr_p : Nat.Prime r) (hr2 : r ≠ 2)
    (hd_ord : d ∣ multOrderTwo r)
    (hn_mod : ∀ c ∈ Finset.range (P ^ L), n_of c % (P ^ L) = c)
    (hr_dvd : ∀ c ∈ Finset.range (P ^ L), r_of c = r → r ∣ k * 2 ^ (n_of c) - 1) :
    ((Finset.range (P ^ L)).filter (fun c => r_of c = r)).card ≤ q := by
  classical
  set F := (Finset.range (P ^ L)).filter (fun c => r_of c = r)
  by_cases hne : F.Nonempty
  · rcases hne with ⟨c₀, hc₀⟩
    rcases Finset.mem_filter.mp hc₀ with ⟨hc₀_rng, hc₀_eq⟩
    have hsub : F ⊆ (Finset.range (d * q)).filter (fun c => c % d = c₀ % d) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, hc_eq⟩
      refine Finset.mem_filter.mpr ⟨hPL ▸ hc_rng, ?_⟩
      have hmeq_ord : n_of c ≡ n_of c₀ [MOD multOrderTwo r] :=
        riesel_residue_unique_mod_multOrderTwo hk hr_p hr2
          (hr_dvd c hc_rng hc_eq) (hr_dvd c₀ hc₀_rng hc₀_eq)
      have hmeq_d : n_of c ≡ n_of c₀ [MOD d] := Nat.ModEq.of_dvd hd_ord hmeq_ord
      have hd_PL : d ∣ P ^ L := ⟨q, hPL⟩
      have hm1 : n_of c % d = c % d := by
        calc
          n_of c % d = (n_of c % P ^ L) % d := (Nat.mod_mod_of_dvd _ hd_PL).symm
          _ = c % d := by rw [hn_mod c hc_rng]
      have hm2 : n_of c₀ % d = c₀ % d := by
        calc
          n_of c₀ % d = (n_of c₀ % P ^ L) % d := (Nat.mod_mod_of_dvd _ hd_PL).symm
          _ = c₀ % d := by rw [hn_mod c₀ hc₀_rng]
      rw [← hm1, ← hm2]
      exact hmeq_d
    exact le_trans (Finset.card_le_card hsub) (card_filter_mod_eq_le hd)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- CRT Signed-Slice Covering Map for Riesel coverings: constructs `P^L` positive exponents
`n_of c` covering all residues modulo `P^L` and congruent to `-e` modulo the prime-to-`P` order
product `U`, forcing every covering prime `r_of c ∈ S` to satisfy `P ∣ multOrderTwo (r_of c)`
and prime-power `rieselSliceDiff` divisibility. -/
theorem exists_riesel_crt_covering_map {k e P L : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k)
    (hcov : IsRieselPrimeCoveringSet k S)
    (hQ : Nat.Prime (rieselSliceDiff k e))
    (hP : Nat.Prime P) (hP3 : 3 ≤ P)
    (hPQ : P ∣ multOrderTwo (rieselSliceDiff k e)) :
    ∃ (n_of r_of : ℕ → ℕ),
      (∀ c ∈ Finset.range (P ^ L), 1 ≤ n_of c ∧ n_of c % (P ^ L) = c) ∧
      (∀ c ∈ Finset.range (P ^ L),
        r_of c ∈ S.filter (· ≠ 2) ∧
        Nat.Prime (r_of c) ∧
        Odd (r_of c) ∧
        r_of c ∣ k * 2 ^ (n_of c) - 1 ∧
        P ∣ multOrderTwo (r_of c)) ∧
      (∀ c ∈ Finset.range (P ^ L), ∀ a : ℕ, 1 ≤ a →
        P ^ a ∣ multOrderTwo (r_of c) →
        ¬ (P ^ (a + 1) ∣ multOrderTwo (r_of c)) →
        r_of c ∣ rieselSliceDiff (k ^ (P ^ a)) (e * P ^ a) ∧ 2 * P ^ a ∣ r_of c - 1) := by
  classical
  set S_odd := S.filter (· ≠ 2)
  have hS_odd_spec : ∀ p ∈ S_odd, Nat.Prime p ∧ p ≠ 2 ∧ Odd p ∧ 0 < multOrderTwo p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hp2⟩
    have hpr : Nat.Prime p := hcov.1 p hpS
    have hodd : Odd p := odd_of_prime_ne_two hpr hp2
    exact ⟨hpr, hp2, hodd, (multOrderTwo_spec hodd).1⟩
  let u_part : ℕ → ℕ := fun p => (stripPrime P (multOrderTwo p)).2
  set U := ∏ p ∈ S_odd, u_part p
  have hU_pos : 1 ≤ U := by
    refine Finset.one_le_prod fun p hp => ?_
    have hord_pos := (hS_odd_spec p hp).2.2.2
    exact (stripPrime_spec hP.one_lt hord_pos).2.2
  have hcop_PU : Nat.Coprime P U := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hord_pos := (hS_odd_spec p hp).2.2.2
    have hndvd := (stripPrime_spec hP.one_lt hord_pos).2.1
    exact hP.coprime_iff_not_dvd.mpr hndvd
  have hcop_PL_U : Nat.Coprime (P ^ L) U := hcop_PU.pow_left L
  have hPL_pos : 1 ≤ P ^ L := Nat.one_le_pow L P hP.pos
  have hex_n : ∀ c : ℕ, ∃ n : ℕ, 1 ≤ n ∧ (c < P ^ L → n % (P ^ L) = c ∧ U ∣ n + e) := by
    intro c
    by_cases hc : c < P ^ L
    · rcases exists_pos_exponent_mod_and_dvd hPL_pos hU_pos hc hcop_PL_U with ⟨n, hn1, hmod, hdvd⟩
      exact ⟨n, hn1, fun _ => ⟨hmod, hdvd⟩⟩
    · exact ⟨1, le_refl 1, fun h => absurd h hc⟩
  choose n_of hn_of using hex_n
  have hex_r : ∀ c : ℕ, ∃ r ∈ S_odd, r ∣ k * 2 ^ (n_of c) - 1 := by
    intro c
    have hn1 : 1 ≤ n_of c := (hn_of c).1
    rcases hcov.2 (n_of c) hn1 with ⟨r, hrS, hrdvd⟩
    have hr2 : r ≠ 2 := by
      intro h2; subst h2
      exact not_two_dvd_rieselTerm hk hn1 hrdvd
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, hr2⟩, hrdvd⟩
  choose r_of hr_mem hr_dvd using hex_r
  refine ⟨n_of, r_of, ?_, ?_, ?_⟩
  · intro c hc
    have hlt : c < P ^ L := Finset.mem_range.mp hc
    exact ⟨(hn_of c).1, ((hn_of c).2 hlt).1⟩
  · intro c hc
    have hlt : c < P ^ L := Finset.mem_range.mp hc
    have hU_dvd : U ∣ n_of c + e := ((hn_of c).2 hlt).2
    obtain ⟨hr_p, hr2, hr_odd, hr_ord_pos⟩ := hS_odd_spec (r_of c) (hr_mem c)
    refine ⟨hr_mem c, hr_p, hr_odd, hr_dvd c, ?_⟩
    by_contra hP_ndvd
    obtain ⟨hstrip_eq, _, _⟩ := stripPrime_spec hP.one_lt hr_ord_pos
    have hv0 : (stripPrime P (multOrderTwo (r_of c))).1 = 0 := by
      by_contra hv_ne
      have hPdvd : P ∣ P ^ (stripPrime P (multOrderTwo (r_of c))).1 :=
        dvd_pow_self P hv_ne
      exact hP_ndvd (hstrip_eq ▸ dvd_mul_of_dvd_left hPdvd _)
    have hu_eq : u_part (r_of c) = multOrderTwo (r_of c) := by
      change (stripPrime P (multOrderTwo (r_of c))).2 = multOrderTwo (r_of c)
      rw [hv0, pow_zero, one_mul] at hstrip_eq
      exact hstrip_eq
    have hord_dvd_U : multOrderTwo (r_of c) ∣ U :=
      hu_eq ▸ Finset.dvd_prod_of_mem u_part (hr_mem c)
    have hord_dvd_ne : multOrderTwo (r_of c) ∣ n_of c + e := dvd_trans hord_dvd_U hU_dvd
    have hdvd_Q : r_of c ∣ rieselSliceDiff k e := by
      simpa using dvd_rieselSliceDiff_pow_of_multOrderTwo_dvd (h := 1) hk hr_odd (hr_dvd c)
        (by simpa using hord_dvd_ne)
    have hreq_Q : r_of c = rieselSliceDiff k e := (hQ.dvd_iff_eq hr_p.ne_one).mp hdvd_Q |>.symm
    exact hP_ndvd (hreq_Q.symm ▸ hPQ)
  · intro c hc a _ hPa_dvd hPa1_ndvd
    have hlt : c < P ^ L := Finset.mem_range.mp hc
    have hU_dvd : U ∣ n_of c + e := ((hn_of c).2 hlt).2
    obtain ⟨hr_p, hr2, hr_odd, hr_ord_pos⟩ := hS_odd_spec (r_of c) (hr_mem c)
    obtain ⟨hstrip_eq, _, _⟩ := stripPrime_spec hP.one_lt hr_ord_pos
    have hv_le_a : (stripPrime P (multOrderTwo (r_of c))).1 ≤ a := by
      by_contra hgt
      have hge : a + 1 ≤ (stripPrime P (multOrderTwo (r_of c))).1 := by omega
      have hpow_dvd : P ^ (a + 1) ∣ P ^ (stripPrime P (multOrderTwo (r_of c))).1 :=
        Nat.pow_dvd_pow P hge
      exact hPa1_ndvd (hstrip_eq ▸ dvd_mul_of_dvd_left hpow_dvd _)
    have hord_dvd_PaU : multOrderTwo (r_of c) ∣ P ^ a * U := by
      rw [← hstrip_eq]
      exact mul_dvd_mul (Nat.pow_dvd_pow P hv_le_a) (Finset.dvd_prod_of_mem u_part (hr_mem c))
    have hPaU_dvd : P ^ a * U ∣ (n_of c + e) * P ^ a := by
      rw [mul_comm (P ^ a) U]
      exact mul_dvd_mul_right hU_dvd (P ^ a)
    have hdvd_pol : r_of c ∣ rieselSliceDiff (k ^ (P ^ a)) (e * P ^ a) :=
      dvd_rieselSliceDiff_pow_of_multOrderTwo_dvd hk hr_odd (hr_dvd c)
        (dvd_trans hord_dvd_PaU hPaU_dvd)
    have h2_dvd : 2 ∣ r_of c - 1 := by
      rcases hr_odd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have hPa_pred : P ^ a ∣ r_of c - 1 :=
      dvd_trans hPa_dvd (multOrderTwo_dvd_pred hr_p hr2)
    have hodd_P : Odd P := odd_of_prime_ne_two hP (by omega)
    have hodd_Pa : Odd (P ^ a) := Odd.pow hodd_P
    have hcop_2Pa : Nat.Coprime 2 (P ^ a) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        rcases hodd_Pa with ⟨m, hm⟩; omega))
    exact ⟨hdvd_pol, hcop_2Pa.mul_dvd_of_dvd_of_dvd h2_dvd hPa_pred⟩

/-- Second-Order Signed-Slice Lower Bound (`P^2 ∣ multOrderTwo r`) for Riesel coverings. -/
theorem card_primes_sq_dvd_multOrderTwo_riesel_ge {k e P s₁ : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k)
    (hcov : IsRieselPrimeCoveringSet k S)
    (hQ : Nat.Prime (rieselSliceDiff k e))
    (hP : Nat.Prime P) (hP3 : 3 ≤ P)
    (hPQ : P ∣ multOrderTwo (rieselSliceDiff k e))
    (hs₁_pos : 1 ≤ s₁)
    (hcap₁ : ∀ T : Finset ℕ,
      (∀ r ∈ T, Nat.Prime r) →
      (∀ r ∈ T, r ∣ rieselSliceDiff (k ^ P) (e * P)) →
      (∀ r ∈ T, 2 * P ∣ r - 1) →
      T.card < s₁) :
    (P - (s₁ - 1)) * P ≤ (S.filter (fun r => r ≠ 2 ∧ P ^ 2 ∣ multOrderTwo r)).card := by
  classical
  obtain ⟨n_of, r_of, hn_spec, hr_spec, hlift_spec⟩ :=
    exists_riesel_crt_covering_map (L := 2) hk hcov hQ hP hP3 hPQ
  set C_all := Finset.range (P ^ 2)
  set S_odd := S.filter (· ≠ 2)
  set B₁ := (S_odd.filter (fun r => P ∣ multOrderTwo r ∧ ¬ (P ^ 2 ∣ multOrderTwo r))).filter
      (fun r => (C_all.filter (fun c => r_of c = r)).Nonempty)
  set S₂ := S_odd.filter (fun r => P ^ 2 ∣ multOrderTwo r)
  have hB₁_lt : B₁.card < s₁ := by
    refine hcap₁ B₁ ?_ ?_ ?_
    · intro r hr
      exact hcov.1 r (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP_r, hP2_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      simpa using (hlift_spec c hc_rng 1 (le_refl 1) (by simpa using hP_r) hP2_r).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP_r, hP2_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      simpa using (hlift_spec c hc_rng 1 (le_refl 1) (by simpa using hP_r) hP2_r).2
  have hcover : C_all ⊆ (B₁ ∪ S₂).biUnion (fun r => C_all.filter (fun c => r_of c = r)) := by
    intro c hc
    obtain ⟨hr_mem, _, _, _, hP_ord⟩ := hr_spec c hc
    refine Finset.mem_biUnion.mpr ⟨r_of c, ?_, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    by_cases hP2 : P ^ 2 ∣ multOrderTwo (r_of c)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_mem, hP2⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩⟩)
      exact Finset.mem_filter.mpr ⟨hr_mem, hP_ord, hP2⟩
  have hdisj_B₁_S₂ : Disjoint B₁ S₂ := by
    rw [Finset.disjoint_left]
    intro r hrB hrS
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hrB).1).2.2 (Finset.mem_filter.mp hrS).2
  have hsum_B₁ : ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card ≤ (s₁ - 1) * P := by
    calc
      ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ B₁, P := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hr_odd_mem, hP_r, _⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_riesel_fiber_le_of_dvd_multOrderTwo hk hP.pos (by ring : P ^ 2 = P * P)
              (hcov.1 r hrS) hr2 hP_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = B₁.card * P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s₁ - 1) * P := Nat.mul_le_mul_right P (by omega)
  have hsum_S₂ : ∑ r ∈ S₂, (C_all.filter (fun c => r_of c = r)).card ≤ S₂.card := by
    calc
      ∑ r ∈ S₂, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ S₂, 1 := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp hr with ⟨hr_odd_mem, hP2_r⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_riesel_fiber_le_of_dvd_multOrderTwo hk
              (Nat.pos_of_ne_zero (pow_ne_zero 2 hP.ne_zero))
              (by ring : P ^ 2 = P ^ 2 * 1) (hcov.1 r hrS) hr2 hP2_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = S₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hP2_le : P ^ 2 ≤ (s₁ - 1) * P + S₂.card := by
    calc
      P ^ 2 = C_all.card := (Finset.card_range (P ^ 2)).symm
      _ ≤ ((B₁ ∪ S₂).biUnion (fun r => C_all.filter (fun c => r_of c = r))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ r ∈ B₁ ∪ S₂, (C_all.filter (fun c => r_of c = r)).card :=
          Finset.card_biUnion_le
      _ = ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card +
            ∑ r ∈ S₂, (C_all.filter (fun c => r_of c = r)).card :=
          Finset.sum_union hdisj_B₁_S₂
      _ ≤ (s₁ - 1) * P + S₂.card := Nat.add_le_add hsum_B₁ hsum_S₂
  have hS₂_sub : S₂ ⊆ S.filter (fun r => r ≠ 2 ∧ P ^ 2 ∣ multOrderTwo r) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_odd, hP2⟩
    rcases Finset.mem_filter.mp hr_odd with ⟨hrS, hr2⟩
    exact Finset.mem_filter.mpr ⟨hrS, hr2, hP2⟩
  have hS₂_le : S₂.card ≤ (S.filter (fun r => r ≠ 2 ∧ P ^ 2 ∣ multOrderTwo r)).card :=
    Finset.card_le_card hS₂_sub
  have hsub_mul : (P - (s₁ - 1)) * P = P ^ 2 - (s₁ - 1) * P := by
    rw [Nat.sub_mul, sq]
  let _ := hs₁_pos
  omega

/-- Third-Order Signed-Slice Lower Bound (`P^3 ∣ multOrderTwo r`) for Riesel coverings. -/
theorem card_primes_cube_dvd_multOrderTwo_riesel_ge {k e P s₁ s₂ : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k)
    (hcov : IsRieselPrimeCoveringSet k S)
    (hQ : Nat.Prime (rieselSliceDiff k e))
    (hP : Nat.Prime P) (hP3 : 3 ≤ P)
    (hPQ : P ∣ multOrderTwo (rieselSliceDiff k e))
    (hs₁_pos : 1 ≤ s₁) (hs₂_pos : 1 ≤ s₂)
    (hcap₁ : ∀ T : Finset ℕ,
      (∀ r ∈ T, Nat.Prime r) →
      (∀ r ∈ T, r ∣ rieselSliceDiff (k ^ P) (e * P)) →
      (∀ r ∈ T, 2 * P ∣ r - 1) →
      T.card < s₁)
    (hcap₂ : ∀ T : Finset ℕ,
      (∀ r ∈ T, Nat.Prime r) →
      (∀ r ∈ T, r ∣ rieselSliceDiff (k ^ (P ^ 2)) (e * P ^ 2)) →
      (∀ r ∈ T, 2 * P ^ 2 ∣ r - 1) →
      T.card < s₂) :
    (P ^ 2 - (s₁ - 1) * P - (s₂ - 1)) * P ≤
      (S.filter (fun r => r ≠ 2 ∧ P ^ 3 ∣ multOrderTwo r)).card := by
  classical
  obtain ⟨n_of, r_of, hn_spec, hr_spec, hlift_spec⟩ :=
    exists_riesel_crt_covering_map (L := 3) hk hcov hQ hP hP3 hPQ
  set C_all := Finset.range (P ^ 3)
  set S_odd := S.filter (· ≠ 2)
  set B₁ := (S_odd.filter (fun r => P ∣ multOrderTwo r ∧ ¬ (P ^ 2 ∣ multOrderTwo r))).filter
      (fun r => (C_all.filter (fun c => r_of c = r)).Nonempty)
  set B₂ := (S_odd.filter (fun r => P ^ 2 ∣ multOrderTwo r ∧ ¬ (P ^ 3 ∣ multOrderTwo r))).filter
      (fun r => (C_all.filter (fun c => r_of c = r)).Nonempty)
  set S₃ := S_odd.filter (fun r => P ^ 3 ∣ multOrderTwo r)
  have hB₁_lt : B₁.card < s₁ := by
    refine hcap₁ B₁ ?_ ?_ ?_
    · intro r hr
      exact hcov.1 r (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP_r, hP2_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      simpa using (hlift_spec c hc_rng 1 (le_refl 1) (by simpa using hP_r) hP2_r).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP_r, hP2_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      simpa using (hlift_spec c hc_rng 1 (le_refl 1) (by simpa using hP_r) hP2_r).2
  have hB₂_lt : B₂.card < s₂ := by
    refine hcap₂ B₂ ?_ ?_ ?_
    · intro r hr
      exact hcov.1 r (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP2_r, hP3_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      exact (hlift_spec c hc_rng 2 (by decide) hP2_r hP3_r).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP2_r, hP3_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      exact (hlift_spec c hc_rng 2 (by decide) hP2_r hP3_r).2
  have hcover : C_all ⊆ ((B₁ ∪ B₂) ∪ S₃).biUnion (fun r => C_all.filter (fun c => r_of c = r)) := by
    intro c hc
    obtain ⟨hr_mem, _, _, _, hP_ord⟩ := hr_spec c hc
    refine Finset.mem_biUnion.mpr ⟨r_of c, ?_, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    by_cases hP3 : P ^ 3 ∣ multOrderTwo (r_of c)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_mem, hP3⟩)
    · by_cases hP2 : P ^ 2 ∣ multOrderTwo (r_of c)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr_mem, hP2, hP3⟩,
          ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr_mem, hP_ord, hP2⟩,
          ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩⟩
  have hdisj_B₁_B₂ : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2.1
  have hdisj_B₁₂_S₃ : Disjoint (B₁ ∪ B₂) S₃ := by
    rw [Finset.disjoint_left]
    intro r hr12 hr3
    have hP3 := (Finset.mem_filter.mp hr3).2
    rcases Finset.mem_union.mp hr12 with hr1 | hr2
    · have hP2_dvd_P3 : P ^ 2 ∣ P ^ 3 := ⟨P, by ring⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2.2 (dvd_trans hP2_dvd_P3 hP3)
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2.2 hP3
  have hsum_B₁ : ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card ≤ (s₁ - 1) * P ^ 2 := by
    calc
      ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ B₁, P ^ 2 := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hr_odd_mem, hP_r, _⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_riesel_fiber_le_of_dvd_multOrderTwo hk hP.pos (by ring : P ^ 3 = P * P ^ 2)
              (hcov.1 r hrS) hr2 hP_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = B₁.card * P ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s₁ - 1) * P ^ 2 := Nat.mul_le_mul_right (P ^ 2) (by omega)
  have hsum_B₂ : ∑ r ∈ B₂, (C_all.filter (fun c => r_of c = r)).card ≤ (s₂ - 1) * P := by
    calc
      ∑ r ∈ B₂, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ B₂, P := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hr_odd_mem, hP2_r, _⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_riesel_fiber_le_of_dvd_multOrderTwo hk
              (Nat.pos_of_ne_zero (pow_ne_zero 2 hP.ne_zero))
              (by ring : P ^ 3 = P ^ 2 * P) (hcov.1 r hrS) hr2 hP2_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = B₂.card * P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s₂ - 1) * P := Nat.mul_le_mul_right P (by omega)
  have hsum_S₃ : ∑ r ∈ S₃, (C_all.filter (fun c => r_of c = r)).card ≤ S₃.card := by
    calc
      ∑ r ∈ S₃, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ S₃, 1 := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp hr with ⟨hr_odd_mem, hP3_r⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_riesel_fiber_le_of_dvd_multOrderTwo hk
              (Nat.pos_of_ne_zero (pow_ne_zero 3 hP.ne_zero))
              (by ring : P ^ 3 = P ^ 3 * 1) (hcov.1 r hrS) hr2 hP3_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = S₃.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hP3_le : P ^ 3 ≤ ((s₁ - 1) * P + (s₂ - 1)) * P + S₃.card := by
    calc
      P ^ 3 = C_all.card := (Finset.card_range (P ^ 3)).symm
      _ ≤ (((B₁ ∪ B₂) ∪ S₃).biUnion (fun r => C_all.filter (fun c => r_of c = r))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ r ∈ (B₁ ∪ B₂) ∪ S₃, (C_all.filter (fun c => r_of c = r)).card :=
          Finset.card_biUnion_le
      _ = ∑ r ∈ B₁ ∪ B₂, (C_all.filter (fun c => r_of c = r)).card +
            ∑ r ∈ S₃, (C_all.filter (fun c => r_of c = r)).card :=
          Finset.sum_union hdisj_B₁₂_S₃
      _ = (∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card +
            ∑ r ∈ B₂, (C_all.filter (fun c => r_of c = r)).card) +
            ∑ r ∈ S₃, (C_all.filter (fun c => r_of c = r)).card := by
          rw [Finset.sum_union hdisj_B₁_B₂]
      _ ≤ ((s₁ - 1) * P ^ 2 + (s₂ - 1) * P) + S₃.card :=
          Nat.add_le_add (Nat.add_le_add hsum_B₁ hsum_B₂) hsum_S₃
      _ = ((s₁ - 1) * P + (s₂ - 1)) * P + S₃.card := by ring
  have hS₃_sub : S₃ ⊆ S.filter (fun r => r ≠ 2 ∧ P ^ 3 ∣ multOrderTwo r) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_odd, hP3⟩
    rcases Finset.mem_filter.mp hr_odd with ⟨hrS, hr2⟩
    exact Finset.mem_filter.mpr ⟨hrS, hr2, hP3⟩
  have hS₃_le : S₃.card ≤ (S.filter (fun r => r ≠ 2 ∧ P ^ 3 ∣ multOrderTwo r)).card :=
    Finset.card_le_card hS₃_sub
  have hsub_mul : (P ^ 2 - (s₁ - 1) * P - (s₂ - 1)) * P =
      P ^ 3 - ((s₁ - 1) * P + (s₂ - 1)) * P := by
    rw [Nat.sub_sub, Nat.sub_mul]
    ring_nf
  let _ := hs₁_pos
  let _ := hs₂_pos
  omega

end TruthMines.Results.RieselNumberProblem
