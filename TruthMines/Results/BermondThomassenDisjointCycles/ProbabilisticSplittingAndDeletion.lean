module

public import TruthMines.Results.BermondThomassenDisjointCycles.FractionalCyclePacking


/-!
# Probabilistic Vertex-Splitting Certificates and Potential Cycle Deletion

This module connects the structural minimum-counterexample order bounds and the fractional
cycle-distribution theorem to two constructive upper-bound engines for `ValidOutDegreeThreshold`:

1. **Outward-rounded `2^128` fixed-point 2-type weighted random vertex splitting**
   (`validOutDegreeThreshold_of_checkSplit128_uncond` and
   `validOutDegreeThreshold_of_checkSplit128_oriented`), proved via exact finite product-sum
   identities over `Fin n → Fin W` and interleaved Euclidean-division moment generating functions.
2. **Closed-form symbolic `q`-th moment potential cycle deletion** for all `k ≥ 2^19 = 524288`
   (`validOutDegreeThreshold_thirteen_mul_of_ge_two_pow_nineteen`), combining a uniform
   `t`-coloring concentration step with `exists_cycle_distribution_le_two_div` to delete
   `m = (2 * k + 2) / 3` pairwise disjoint directed cycles while preserving minimum out-degree
   above `13 * (k - m)`.
-/

@[expose] public section

namespace TruthMines.Results.BermondThomassenDisjointCycles

open scoped BigOperators
open Classical

/-! ### Outward-rounded `2^128`-scaled integer arithmetic -/

/-- Fixed-point scale `2^128` for outward-rounded rational and MGF upper bounds. -/
def SCALE128 : ℕ := 2 ^ 128

private theorem scale128_pos_real : (0 : ℝ) < (SCALE128 : ℝ) := by
  dsimp [SCALE128]; positivity

/-- Outward-rounded fixed-point product `⌈a * b / 2^128⌉`. -/
def mulUb128 (a b : ℕ) : ℕ :=
  (a * b + SCALE128 - 1) / SCALE128

/-- Outward-rounded fixed-point fraction `⌈num * 2^128 / den⌉`. -/
def fracUb128 (num den : ℕ) : ℕ :=
  (num * SCALE128 + den - 1) / den

/-- Structural unary fallback for `powUb128Aux` (never reached for `e < 2^64`). -/
def powUb128Slow : ℕ → ℕ → ℕ → ℕ
  | res, _, 0 => res
  | res, base, k + 1 => powUb128Slow (mulUb128 res base) base k

/-- Fuel-bounded structural binary exponentiation matching iterative outward-rounded squaring. -/
def powUb128Aux : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, res, _, 0 => res
  | 0, res, base, m + 1 => powUb128Slow res base (m + 1)
  | fuel + 1, res, base, m + 1 =>
    let n := m + 1
    powUb128Aux fuel
      (if n % 2 = 1 then mulUb128 res base else res)
      (if 0 < n / 2 then mulUb128 base base else base)
      (n / 2)

/-- Outward-rounded `e`-th power `(x / 2^128)^e` scaled by `2^128`. -/
def powUb128 (x e : ℕ) : ℕ :=
  powUb128Aux 64 SCALE128 x e

/-- Fast `O(j)` binomial coefficient `C(n, j)` for kernel evaluation. -/
def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (fastChoose n j * (n - j)) / (j + 1)

private theorem fastChoose_eq_choose (n : ℕ) : ∀ j : ℕ, fastChoose n j = n.choose j
  | 0 => by simp [fastChoose]
  | j + 1 => by
    rw [fastChoose, fastChoose_eq_choose n j, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos j)

private theorem ceil_div_mul_ge (A B : ℕ) (hB : 0 < B) :
    A ≤ ((A + B - 1) / B) * B := by
  have hmod : (A + B - 1) % B < B := Nat.mod_lt _ hB
  have hdiv := Nat.div_add_mod (A + B - 1) B
  rw [mul_comm]
  omega

private theorem fracUb128_ge (num den : ℕ) (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (fracUb128 num den : ℝ) / (SCALE128 : ℝ) := by
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hS_r : (0 : ℝ) < (SCALE128 : ℝ) := scale128_pos_real
  rw [div_le_div_iff₀ hden_r hS_r]
  have hnat : num * SCALE128 ≤ fracUb128 num den * den := by
    dsimp [fracUb128]
    exact ceil_div_mul_ge (num * SCALE128) den hden
  exact_mod_cast hnat

private theorem mulUb128_ge {x y : ℝ} {a b : ℕ}
    (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (SCALE128 : ℝ))
    (hy : y ≤ (b : ℝ) / (SCALE128 : ℝ)) :
    x * y ≤ (mulUb128 a b : ℝ) / (SCALE128 : ℝ) := by
  have hS : (0 : ℝ) < (SCALE128 : ℝ) := scale128_pos_real
  have hS_pos_nat : 0 < SCALE128 := by dsimp [SCALE128]; positivity
  calc
    x * y ≤ ((a : ℝ) / (SCALE128 : ℝ)) * ((b : ℝ) / (SCALE128 : ℝ)) :=
      mul_le_mul hx hy hy0 (div_nonneg (Nat.cast_nonneg a) (le_of_lt hS))
    _ = ((a * b : ℕ) : ℝ) / ((SCALE128 : ℝ) * (SCALE128 : ℝ)) := by
      push_cast; rw [div_mul_div_comm]
    _ ≤ (mulUb128 a b : ℝ) / (SCALE128 : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hS hS) hS]
      have hnat : a * b ≤ mulUb128 a b * SCALE128 :=
        ceil_div_mul_ge (a * b) SCALE128 hS_pos_nat
      have hnat_r : ((a * b : ℕ) : ℝ) ≤ (mulUb128 a b : ℝ) * (SCALE128 : ℝ) := by
        exact_mod_cast hnat
      nlinarith

private theorem powUb128Slow_ge :
    ∀ (k res base : ℕ) {r x : ℝ},
      0 ≤ r → 0 ≤ x →
      r ≤ (res : ℝ) / (SCALE128 : ℝ) →
      x ≤ (base : ℝ) / (SCALE128 : ℝ) →
      r * x ^ k ≤ (powUb128Slow res base k : ℝ) / (SCALE128 : ℝ)
  | 0, res, _, _, _, _, _, hres, _ => by
    simpa [powUb128Slow] using hres
  | k + 1, res, base, r, x, hr0, hx0, hres, hbase => by
    simp only [powUb128Slow]
    have hstep : (r * x) * x ^ k ≤ (powUb128Slow (mulUb128 res base) base k : ℝ) / (SCALE128 : ℝ) :=
      powUb128Slow_ge k (mulUb128 res base) base (mul_nonneg hr0 hx0) hx0
        (mulUb128_ge hr0 hx0 hres hbase) hbase
    have heq : r * x ^ (k + 1) = (r * x) * x ^ k := by rw [pow_succ]; ring
    rw [heq]
    exact hstep

private theorem powUb128Aux_ge :
    ∀ (fuel n res base : ℕ) {r x : ℝ},
      0 ≤ r → 0 ≤ x →
      r ≤ (res : ℝ) / (SCALE128 : ℝ) →
      x ≤ (base : ℝ) / (SCALE128 : ℝ) →
      r * x ^ n ≤ (powUb128Aux fuel res base n : ℝ) / (SCALE128 : ℝ)
  | _, 0, res, _, _, _, _, _, hres, _ => by
    simpa [powUb128Aux] using hres
  | 0, m + 1, res, base, _, _, hr0, hx0, hres, hbase => by
    simp only [powUb128Aux]
    exact powUb128Slow_ge (m + 1) res base hr0 hx0 hres hbase
  | fuel + 1, m + 1, res, base, r, x, hr0, hx0, hres, hbase => by
    simp only [powUb128Aux]
    let n := m + 1
    let res' := if n % 2 = 1 then mulUb128 res base else res
    let n' := n / 2
    let base' := if 0 < n' then mulUb128 base base else base
    have hdecomp : n = 2 * n' + n % 2 := (Nat.div_add_mod n 2).symm
    have hgoal : r * x ^ n = (r * x ^ (n % 2)) * (x ^ 2) ^ n' := by
      conv_lhs => rw [hdecomp]
      rw [pow_add, pow_mul]
      ring
    have hr' : r * x ^ (n % 2) ≤ (res' : ℝ) / (SCALE128 : ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
      · dsimp [res']; rw [hm0]; simpa using hres
      · dsimp [res']; rw [hm1]; simp only [↓reduceIte, pow_one]
        exact mulUb128_ge hr0 hx0 hres hbase
    have hr'_nn : 0 ≤ r * x ^ (n % 2) := mul_nonneg hr0 (pow_nonneg hx0 _)
    by_cases hn'0 : n' = 0
    · change r * x ^ n ≤ (powUb128Aux fuel res' base' n' : ℝ) / (SCALE128 : ℝ)
      rw [hgoal, hn'0, pow_zero, mul_one]
      cases fuel <;> simpa [powUb128Aux] using hr'
    · have hn'_pos : 0 < n' := Nat.pos_of_ne_zero hn'0
      have hb' : x ^ 2 ≤ (base' : ℝ) / (SCALE128 : ℝ) := by
        dsimp [base']
        simp only [hn'_pos, ↓reduceIte, sq]
        exact mulUb128_ge hx0 hx0 hbase hbase
      change r * x ^ n ≤ (powUb128Aux fuel res' base' n' : ℝ) / (SCALE128 : ℝ)
      rw [hgoal]
      exact powUb128Aux_ge fuel n' res' base' hr'_nn (sq_nonneg x) hr' hb'

private theorem powUb128_ge {x : ℝ} {a : ℕ} (e : ℕ)
    (hx0 : 0 ≤ x) (hx : x ≤ (a : ℝ) / (SCALE128 : ℝ)) :
    x ^ e ≤ (powUb128 a e : ℝ) / (SCALE128 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (SCALE128 : ℝ) / (SCALE128 : ℝ) := by
    rw [div_self (ne_of_gt scale128_pos_real)]
  simpa [powUb128] using powUb128Aux_ge 64 e SCALE128 a zero_le_one hx0 h1 hx

/-! ### Exact and interleaved-MGF binomial tail bounds -/

private def binomTail (r d : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)

/-- Outward-rounded `2^128` upper bound on `ℙ(Bin(r, pNum / pDen) < d)`. -/
def binomTailUb128 (r d pNum pDen : ℕ) (useExact : Bool) : ℕ :=
  if d = 0 then 0
  else if useExact then
    ((List.range d).map (fun j =>
      fastChoose r j *
        mulUb128 (powUb128 (fracUb128 pNum pDen) j)
          (powUb128 (fracUb128 (pDen - pNum) pDen) (r - j)))).sum
  else if d - 1 = 0 then
    powUb128 (fracUb128 (pDen - pNum) pDen) r
  else if pDen ≤ pNum ∨ r * pNum ≤ (d - 1) * pDen then
    SCALE128
  else
    mulUb128
      (powUb128
        (mulUb128
          (fracUb128 ((r - (d - 1)) * pNum) ((d - 1) * (pDen - pNum)))
          (powUb128 (fracUb128 ((pDen - pNum) * r) (pDen * (r - (d - 1)))) (r / (d - 1))))
        (d - 1))
      (powUb128 (fracUb128 ((pDen - pNum) * r) (pDen * (r - (d - 1)))) (r % (d - 1)))

private theorem list_range_map_sum_eq_finset_sum (d : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f).sum = ∑ j ∈ Finset.range d, f j := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem binomTail_le_one (r d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail r d p ≤ 1 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hsub : binomTail r d p ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j) := by
    dsimp [binomTail]
    by_cases hdr : d ≤ r + 1
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdr) ?_
      intro j _ _
      positivity
    · have hr_le : r + 1 ≤ d := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hr_le]
      have hzero : ∑ j ∈ Finset.Ico (r + 1) d,
          (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hgt : r < j := by have := (Finset.mem_Ico.mp hj).1; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hzero, add_zero]
  refine hsub.trans (le_of_eq ?_)
  have hpow := add_pow p (1 - p) r
  have hpq : p + (1 - p) = 1 := by ring
  rw [hpq, one_pow] at hpow
  conv_rhs => rw [hpow]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem binomTail_le_binomTailUb128 (r d pNum pDen : ℕ) (useExact : Bool)
    (hden : 0 < pDen) (hle : pNum ≤ pDen) :
    binomTail r d ((pNum : ℝ) / (pDen : ℝ)) ≤
      (binomTailUb128 r d pNum pDen useExact : ℝ) / (SCALE128 : ℝ) := by
  let p : ℝ := (pNum : ℝ) / (pDen : ℝ)
  have hden_r : (0 : ℝ) < (pDen : ℝ) := by exact_mod_cast hden
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_r)
  have hp1 : p ≤ 1 := (div_le_one hden_r).mpr (by exact_mod_cast hle)
  have h1mp : 1 - p = ((pDen - pNum : ℕ) : ℝ) / (pDen : ℝ) := by
    dsimp [p]
    rw [Nat.cast_sub hle]
    field_simp [ne_of_gt hden_r]
  have hq0 : 0 ≤ 1 - p := by linarith
  rw [binomTailUb128]
  by_cases hd0 : d = 0
  · subst hd0; simp [binomTail]
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let m := d - 1
    have hdm : d = m + 1 := by omega
    cases useExact with
    | true =>
      simp only [↓reduceIte]
      rw [list_range_map_sum_eq_finset_sum]
      push_cast
      have hrhs_sum :
          (∑ x ∈ Finset.range d,
            (fastChoose r x : ℝ) *
              (mulUb128 (powUb128 (fracUb128 pNum pDen) x)
                (powUb128 (fracUb128 (pDen - pNum) pDen) (r - x)) : ℝ)) / (SCALE128 : ℝ) =
          ∑ x ∈ Finset.range d,
            (fastChoose r x : ℝ) *
              ((mulUb128 (powUb128 (fracUb128 pNum pDen) x)
                (powUb128 (fracUb128 (pDen - pNum) pDen) (r - x)) : ℝ) / (SCALE128 : ℝ)) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_eq_mul_inv, mul_assoc]
      rw [hrhs_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [fastChoose_eq_choose]
      have hp_ub := powUb128_ge j hp0 (fracUb128_ge pNum pDen hden)
      have hq_ub : (1 - p) ^ (r - j) ≤
          (powUb128 (fracUb128 (pDen - pNum) pDen) (r - j) : ℝ) / (SCALE128 : ℝ) := by
        rw [h1mp]
        exact powUb128_ge (r - j) (by rw [← h1mp]; exact hq0) (fracUb128_ge (pDen - pNum) pDen hden)
      have hmul_ub := mulUb128_ge (pow_nonneg hp0 j) (pow_nonneg hq0 (r - j)) hp_ub hq_ub
      have hch_nn : (0 : ℝ) ≤ (r.choose j : ℝ) := Nat.cast_nonneg _
      calc
        (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)
            = (r.choose j : ℝ) * (p ^ j * (1 - p) ^ (r - j)) := by ring
        _ ≤ (r.choose j : ℝ) *
            ((mulUb128 (powUb128 (fracUb128 pNum pDen) j)
              (powUb128 (fracUb128 (pDen - pNum) pDen) (r - j)) : ℝ) / (SCALE128 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_ub hch_nn
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hm0 : d - 1 = 0
      · simp only [hm0, ↓reduceIte]
        have hd1 : d = 1 := by omega
        simp only [hd1, binomTail, Finset.range_one, Finset.sum_singleton,
          Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
        rw [h1mp]
        exact powUb128_ge r (by rw [← h1mp]; exact hq0) (fracUb128_ge (pDen - pNum) pDen hden)
      · simp only [hm0, ↓reduceIte]
        by_cases hcap : pDen ≤ pNum ∨ r * pNum ≤ (d - 1) * pDen
        · simp only [hcap, ↓reduceIte, div_self (ne_of_gt scale128_pos_real)]
          exact binomTail_le_one r d hp0 hp1
        · simp only [hcap, ↓reduceIte]
          push Not at hcap
          obtain ⟨hp_lt, hmr_lt⟩ := hcap
          have hm_pos : 0 < m := by omega
          have hmr : m < r := by nlinarith
          have hpNum_pos : 0 < pNum := by
            by_contra hpz
            have : pNum = 0 := by omega
            rw [this, mul_zero] at hmr_lt
            omega
          let wNum : ℕ := (r - m) * pNum
          let wDen : ℕ := m * (pDen - pNum)
          have hwDen_pos : 0 < wDen := Nat.mul_pos hm_pos (by omega)
          have hwDen_lt_wNum : wDen < wNum := by
            dsimp [wDen, wNum]
            zify [hle, le_of_lt hmr]
            linarith [show (m : ℤ) * (pDen : ℤ) < (r : ℤ) * (pNum : ℤ) by exact_mod_cast hmr_lt]
          let w : ℝ := (wNum : ℝ) / (wDen : ℝ)
          have hwDen_r : (0 : ℝ) < (wDen : ℝ) := by exact_mod_cast hwDen_pos
          have hw_gt1 : 1 < w := (one_lt_div hwDen_r).mpr (by exact_mod_cast hwDen_lt_wNum)
          have hw_pos : 0 < w := lt_trans zero_lt_one hw_gt1
          let bNum : ℕ := (pDen - pNum) * r
          let bDen : ℕ := pDen * (r - m)
          have hbDen_pos : 0 < bDen := Nat.mul_pos hden (by omega)
          let b : ℝ := (bNum : ℝ) / (bDen : ℝ)
          have hb_pos : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hb_eq : p * w⁻¹ + (1 - p) = b := by
            have hrm_r : (0 : ℝ) < ((r - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - m)
            have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
            have hdiff_r : (0 : ℝ) < ((pDen - pNum : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < pDen - pNum)
            dsimp [p, w, b, wNum, wDen, bNum, bDen]
            rw [h1mp]
            push_cast
            rw [Nat.cast_sub (le_of_lt hmr), Nat.cast_sub hle] at *
            field_simp [ne_of_gt hden_r, ne_of_gt hrm_r, ne_of_gt hm_r,
              ne_of_gt (show (0 : ℝ) < (pNum : ℝ) by exact_mod_cast hpNum_pos),
              ne_of_gt (show (0 : ℝ) < (pDen : ℝ) - (pNum : ℝ) by
                simpa [Nat.cast_sub hle] using hdiff_r)]
            ring
          have hmgf : binomTail r d p ≤ w ^ m * b ^ r := by
            dsimp [binomTail]
            rw [hdm]
            calc
              ∑ j ∈ Finset.range (m + 1), (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)
                  ≤ ∑ j ∈ Finset.range (m + 1),
                      w ^ m * ((p * w⁻¹) ^ j * (1 - p) ^ (r - j) * (r.choose j : ℝ)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hw_pow : (1 : ℝ) ≤ w ^ (m - j) := one_le_pow₀ (le_of_lt hw_gt1)
                have hw_split : w ^ (m - j) = w ^ m * (w⁻¹) ^ j := by
                  have hmj : m - j + j = m := Nat.sub_add_cancel hj_le
                  have h1 : w ^ m = w ^ (m - j) * w ^ j := by rw [← pow_add, hmj]
                  have h2 : w ^ j * (w⁻¹) ^ j = 1 := by
                    rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hw_pos), one_pow]
                  calc
                    w ^ (m - j) = w ^ (m - j) * (w ^ j * (w⁻¹) ^ j) := by rw [h2, mul_one]
                    _ = (w ^ (m - j) * w ^ j) * (w⁻¹) ^ j := by ring
                    _ = w ^ m * (w⁻¹) ^ j := by rw [h1]
                rw [hw_split] at hw_pow
                have hterm_nn : 0 ≤ (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j) := by positivity
                calc
                  (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)
                      ≤ ((r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)) * (w ^ m * (w⁻¹) ^ j) :=
                    le_mul_of_one_le_right hterm_nn hw_pow
                  _ = w ^ m * ((p * w⁻¹) ^ j * (1 - p) ^ (r - j) * (r.choose j : ℝ)) := by
                    rw [mul_pow]; ring
              _ ≤ ∑ j ∈ Finset.range (r + 1),
                    w ^ m * ((p * w⁻¹) ^ j * (1 - p) ^ (r - j) * (r.choose j : ℝ)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega : m + 1 ≤ r + 1)) ?_
                intro j _ _
                have : 0 ≤ w⁻¹ := inv_nonneg.mpr (le_of_lt hw_pos)
                positivity
              _ = w ^ m * (p * w⁻¹ + (1 - p)) ^ r := by
                rw [← Finset.mul_sum, ← add_pow]
              _ = w ^ m * b ^ r := by rw [hb_eq]
          have hinterleave : w ^ m * b ^ r = (w * b ^ (r / m)) ^ m * b ^ (r % m) := by
            have hr_div : r = m * (r / m) + r % m := (Nat.div_add_mod r m).symm
            conv_lhs => rw [hr_div]
            rw [pow_add, pow_mul', mul_pow]
            ring
          refine hmgf.trans ?_
          rw [hinterleave]
          have hw_ub : w ≤ (fracUb128 wNum wDen : ℝ) / (SCALE128 : ℝ) :=
            fracUb128_ge wNum wDen hwDen_pos
          have hb_ub : b ≤ (fracUb128 bNum bDen : ℝ) / (SCALE128 : ℝ) :=
            fracUb128_ge bNum bDen hbDen_pos
          have hbq_ub := powUb128_ge (r / m) hb_pos hb_ub
          have hwbq_ub := mulUb128_ge (le_of_lt hw_pos) (pow_nonneg hb_pos _) hw_ub hbq_ub
          have hpow_m_ub :=
            powUb128_ge m (mul_nonneg (le_of_lt hw_pos) (pow_nonneg hb_pos _)) hwbq_ub
          have hbrem_ub := powUb128_ge (r % m) hb_pos hb_ub
          exact mulUb128_ge
            (pow_nonneg (mul_nonneg (le_of_lt hw_pos) (pow_nonneg hb_pos _)) m)
            (pow_nonneg hb_pos _) hpow_m_ub hbrem_ub

/-! ### Finite product-sum identity and 2-type weighted random vertex splitting -/

private theorem sum_prod_finset_fn {U α : Type*} [Fintype U] [DecidableEq U]
    [Fintype α] [DecidableEq α]
    (S : Finset U) (h : U → α → ℝ) :
    (∑ f : U → α, ∏ u ∈ S, h u (f u)) =
      ((Fintype.card α : ℝ) ^ (Fintype.card U - S.card)) *
        ∏ u ∈ S, (∑ a : α, h u a) := by
  let g : U → α → ℝ := fun u a => if u ∈ S then h u a else 1
  have hlhs : (∑ f : U → α, ∏ u ∈ S, h u (f u)) = ∑ f : U → α, ∏ u : U, g u (f u) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp [g]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext u; simp
  rw [hlhs, ← Fintype.prod_sum]
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have hcompl : (∏ u ∈ Finset.univ \ S, ∑ a : α, g u a) =
      (Fintype.card α : ℝ) ^ (Fintype.card U - S.card) := by
    have hcongr : (∏ u ∈ Finset.univ \ S, ∑ a : α, g u a) =
        ∏ _u ∈ Finset.univ \ S, (Fintype.card α : ℝ) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have hnot : u ∉ S := (Finset.mem_sdiff.mp hu).2
      simp [g, hnot]
    rw [hcongr, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hS : (∏ u ∈ S, ∑ a : α, g u a) = ∏ u ∈ S, ∑ a : α, h u a := by
    refine Finset.prod_congr rfl fun u hu => ?_
    simp [g, hu]
  rw [hcompl, hS]

private theorem sum_fin_add_ite {R : Type*} [AddCommMonoid R] (c₁ c₂ : ℕ) (A B : R) :
    (∑ i : Fin (c₁ + c₂), if i.1 < c₁ then A else B) = c₁ • A + c₂ • B := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin c₁, if (Fin.castAdd c₂ i).1 < c₁ then A else B) = c₁ • A := by
    simp [Fin.is_lt]
  have h2 : (∑ j : Fin c₂, if (Fin.natAdd c₁ j).1 < c₁ then A else B) = c₂ • B := by
    simp
  rw [h1, h2]

private def blockIdx {c₁ w₁ c₂ w₂ : ℕ} (x : Fin (c₁ * w₁ + c₂ * w₂)) : Fin (c₁ + c₂) :=
  if hx : x.1 < c₁ * w₁ then
    have hw₁ : 0 < w₁ := by
      by_contra h
      have : w₁ = 0 := by omega
      simp [this] at hx
    have hdiv : x.1 / w₁ < c₁ :=
      (Nat.div_lt_iff_lt_mul hw₁).mpr (by simpa [mul_comm] using hx)
    ⟨x.1 / w₁, by omega⟩
  else
    have hlt₂ : x.1 - c₁ * w₁ < c₂ * w₂ := by have := x.2; omega
    have hw₂ : 0 < w₂ := by
      by_contra h
      have : w₂ = 0 := by omega
      simp [this] at hlt₂
    have hdiv₂ : (x.1 - c₁ * w₁) / w₂ < c₂ :=
      (Nat.div_lt_iff_lt_mul hw₂).mpr (by simpa [mul_comm] using hlt₂)
    ⟨c₁ + (x.1 - c₁ * w₁) / w₂, by omega⟩

private theorem pairwise_take {α : Type*} {R : α → α → Prop} :
    ∀ (k : ℕ) {l : List α}, l.Pairwise R → (l.take k).Pairwise R
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | k + 1, _ :: _tl, h =>
    let ⟨h1, h2⟩ := List.pairwise_cons.mp h
    List.pairwise_cons.mpr ⟨fun b hb => h1 b (List.mem_of_mem_take hb), pairwise_take k h2⟩

private theorem card_blockFinset {c₁ w₁ c₂ w₂ : ℕ}
    (hw₁_pos : 0 < c₁ → 0 < w₁) (hw₂_pos : 0 < c₂ → 0 < w₂)
    (i : Fin (c₁ + c₂)) :
    ((Finset.univ : Finset (Fin (c₁ * w₁ + c₂ * w₂))).filter
      (fun x => blockIdx x = i)).card = (if i.1 < c₁ then w₁ else w₂) := by
  by_cases hi : i.1 < c₁
  · simp only [hi, ↓reduceIte]
    have hw₁ : 0 < w₁ := hw₁_pos (by omega)
    have hcard_u : w₁ = (Finset.univ : Finset (Fin w₁)).card := by simp
    conv_rhs => rw [hcard_u]
    refine (Finset.card_bij (s := (Finset.univ : Finset (Fin w₁)))
      (t := (Finset.univ : Finset (Fin (c₁ * w₁ + c₂ * w₂))).filter (fun x => blockIdx x = i))
      (fun (t : Fin w₁) _ => (⟨i.1 * w₁ + t.1, by have := t.2; nlinarith⟩ :
        Fin (c₁ * w₁ + c₂ * w₂))) ?_ ?_ ?_).symm
    · intro t _
      have hlt : i.1 * w₁ + t.1 < c₁ * w₁ := by have := t.2; nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      simp only [blockIdx, hlt, ↓reduceDIte]
      rw [add_comm, Nat.add_mul_div_right _ _ hw₁, Nat.div_eq_of_lt t.2, zero_add]
    · intro t₁ _ t₂ _ h
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)
    · intro x hx
      have hbi : blockIdx x = i := (Finset.mem_filter.mp hx).2
      have hbi_val : (blockIdx x).1 = i.1 := congrArg Fin.val hbi
      have hlt : x.1 < c₁ * w₁ := by
        by_contra hge
        simp only [blockIdx, hge, ↓reduceDIte] at hbi_val
        have hge_c1 : c₁ ≤ c₁ + (x.1 - c₁ * w₁) / w₂ := Nat.le_add_right _ _
        omega
      simp only [blockIdx, hlt, ↓reduceDIte] at hbi_val
      refine ⟨⟨x.1 % w₁, Nat.mod_lt _ hw₁⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp
      have hdm := Nat.div_add_mod x.1 w₁
      rw [← hbi_val, mul_comm (x.1 / w₁) w₁, hdm]
  · simp only [hi, ↓reduceIte]
    have hc₂_pos : 0 < c₂ := by have := i.2; omega
    have hw₂ : 0 < w₂ := hw₂_pos hc₂_pos
    have hi_sub : i.1 - c₁ + 1 ≤ c₂ := by have := i.2; omega
    have hcard_u : w₂ = (Finset.univ : Finset (Fin w₂)).card := by simp
    conv_rhs => rw [hcard_u]
    refine (Finset.card_bij (s := (Finset.univ : Finset (Fin w₂)))
      (t := (Finset.univ : Finset (Fin (c₁ * w₁ + c₂ * w₂))).filter (fun x => blockIdx x = i))
      (fun (t : Fin w₂) _ =>
        (⟨c₁ * w₁ + (i.1 - c₁) * w₂ + t.1, by have := t.2; nlinarith⟩ :
          Fin (c₁ * w₁ + c₂ * w₂))) ?_ ?_ ?_).symm
    · intro t _
      have hnot_lt : ¬ (c₁ * w₁ + (i.1 - c₁) * w₂ + t.1 < c₁ * w₁) := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      simp only [blockIdx, hnot_lt, ↓reduceDIte]
      have hsub : c₁ * w₁ + (i.1 - c₁) * w₂ + t.1 - c₁ * w₁ = t.1 + (i.1 - c₁) * w₂ := by omega
      rw [hsub, Nat.add_mul_div_right _ _ hw₂, Nat.div_eq_of_lt t.2, zero_add]
      omega
    · intro t₁ _ t₂ _ h
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)
    · intro x hx
      have hbi : blockIdx x = i := (Finset.mem_filter.mp hx).2
      have hbi_val : (blockIdx x).1 = i.1 := congrArg Fin.val hbi
      have hnot_lt : ¬ (x.1 < c₁ * w₁) := by
        intro hlt
        simp only [blockIdx, hlt, ↓reduceDIte] at hbi_val
        have hw₁ : 0 < w₁ := by
          by_contra h; have : w₁ = 0 := by omega
          simp [this] at hlt
        have : x.1 / w₁ < c₁ := (Nat.div_lt_iff_lt_mul hw₁).mpr (by simpa [mul_comm] using hlt)
        omega
      simp only [blockIdx, hnot_lt, ↓reduceDIte] at hbi_val
      have hdiv_eq : (x.1 - c₁ * w₁) / w₂ = i.1 - c₁ := by omega
      refine ⟨⟨(x.1 - c₁ * w₁) % w₂, Nat.mod_lt _ hw₂⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp
      have hdm := Nat.div_add_mod (x.1 - c₁ * w₁) w₂
      rw [← hdiv_eq, mul_comm ((x.1 - c₁ * w₁) / w₂) w₂, add_assoc, hdm]
      omega

/-- Outward-rounded `2^128` union-bound total for 2-type weighted random vertex splitting. -/
def splitTotalUb128 (r nMin nMax c₁ d₁ w₁ : ℕ) (ex₁ : Bool)
    (c₂ d₂ w₂ : ℕ) (ex₂ : Bool) : ℕ :=
  let W := c₁ * w₁ + c₂ * w₂
  let t₁ := if 0 < c₁ then binomTailUb128 r d₁ w₁ W ex₁ else 0
  let t₂ := if 0 < c₂ then binomTailUb128 r d₂ w₂ W ex₂ else 0
  let e₁ := if 0 < c₁ then powUb128 (fracUb128 (W - w₁) W) nMin else 0
  let e₂ := if 0 < c₂ then powUb128 (fracUb128 (W - w₂) W) nMin else 0
  let perV :=
    (if 0 < c₁ then mulUb128 (fracUb128 (c₁ * w₁) W) t₁ else 0) +
    (if 0 < c₂ then mulUb128 (fracUb128 (c₂ * w₂) W) t₂ else 0)
  nMax * perV + c₁ * e₁ + c₂ * e₂

/-- Outward-rounded `2^128` certificate predicate for 2-type weighted random vertex splitting. -/
def checkSplit128 (k r c₁ k₁ d₁ w₁ : ℕ) (ex₁ : Bool)
    (c₂ k₂ d₂ w₂ : ℕ) (ex₂ : Bool) (isOriented : Bool) (dPrev : ℕ) : Bool :=
  decide (2 ≤ k) &&
  decide (2 * k - 1 ≤ r) &&
  decide (k ≤ c₁ * k₁ + c₂ * k₂) &&
  decide (0 < c₁ * w₁ + c₂ * w₂) &&
  decide (0 < c₁ → 0 < w₁) &&
  decide (0 < c₂ → 0 < w₂) &&
  (!isOriented || decide (dPrev + 2 ≤ r)) &&
  decide (splitTotalUb128 r
    (if isOriented then 2 * r + 1 else 2 * r - 2 * k + 3)
    (if isOriented then (k - 1) * (r * r - r + 1) else (k - 1) * (r + 1) * (r + 1))
    c₁ d₁ w₁ ex₁ c₂ d₂ w₂ ex₂ < SCALE128)

private theorem false_of_split128_counterexample
    {k r n nMin nMax c₁ k₁ d₁ w₁ c₂ k₂ d₂ w₂ : ℕ} {ex₁ ex₂ : Bool}
    (_hk : 2 ≤ k) (_hr : 2 * k - 1 ≤ r)
    (hsum_k : k ≤ c₁ * k₁ + c₂ * k₂)
    (hW_pos : 0 < c₁ * w₁ + c₂ * w₂)
    (hw₁_pos : 0 < c₁ → 0 < w₁) (hw₂_pos : 0 < c₂ → 0 < w₂)
    (hvalid₁ : 0 < c₁ → ValidOutDegreeThreshold k₁ d₁)
    (hvalid₂ : 0 < c₂ → ValidOutDegreeThreshold k₂ d₂)
    (hn_min_pos : 1 ≤ nMin) (hn_low : nMin ≤ n) (hn_high : n ≤ nMax)
    (D : Digraph (Fin n)) (hreg : ∀ v, D.outDegree v = r) (hno : ¬ D.HasDisjointCycles k)
    (hub : splitTotalUb128 r nMin nMax c₁ d₁ w₁ ex₁ c₂ d₂ w₂ ex₂ < SCALE128) : False := by
  let W : ℕ := c₁ * w₁ + c₂ * w₂
  have hW_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hn_pos : 0 < n := by omega
  have hr1_le_n : r + 1 ≤ n := by
    let v₀ : Fin n := ⟨0, hn_pos⟩
    have := D.outDegree_le_card_sub_one v₀
    rw [hreg v₀, Fintype.card_fin] at this
    omega
  let B : Fin (c₁ + c₂) → Finset (Fin W) := fun i =>
    Finset.univ.filter (fun x : Fin W => blockIdx x = i)
  let sz : Fin (c₁ + c₂) → ℕ := fun i => if i.1 < c₁ then w₁ else w₂
  let reqDeg : Fin (c₁ + c₂) → ℕ := fun i => if i.1 < c₁ then d₁ else d₂
  let reqCyc : Fin (c₁ + c₂) → ℕ := fun i => if i.1 < c₁ then k₁ else k₂
  have hB_card : ∀ i : Fin (c₁ + c₂), (B i).card = sz i :=
    fun i => card_blockFinset hw₁_pos hw₂_pos i
  have hsz_le_W : ∀ i : Fin (c₁ + c₂), sz i ≤ W := by
    intro i
    have := Finset.card_le_univ (B i)
    rwa [hB_card i, Fintype.card_fin] at this
  have hbad_all : ∀ f : Fin n → Fin W,
      (∃ i : Fin (c₁ + c₂), ∀ v : Fin n, f v ∉ B i) ∨
      (∃ v : Fin n,
        ((D.outNeighbors v).filter (fun u => blockIdx (f u) = blockIdx (f v))).card <
          reqDeg (blockIdx (f v))) := by
    intro f
    by_contra hgood
    push Not at hgood
    obtain ⟨hne_all, hdeg_all⟩ := hgood
    let col : Fin n → Fin (c₁ + c₂) := fun v => blockIdx (f v)
    have hpart_cyc : ∀ i : Fin (c₁ + c₂),
        (D.induce (fun v => col v = i)).HasDisjointCycles (reqCyc i) := by
      intro i
      obtain ⟨v_i, hv_i⟩ := hne_all i
      have hv_col : col v_i = i := (Finset.mem_filter.mp hv_i).2
      have : Nonempty {v : Fin n // col v = i} := ⟨⟨v_i, hv_col⟩⟩
      have hvalid_i : ValidOutDegreeThreshold (reqCyc i) (reqDeg i) := by
        dsimp [reqCyc, reqDeg]
        by_cases hi : i.1 < c₁
        · simp only [hi, ↓reduceIte]; exact hvalid₁ (by omega)
        · simp only [hi, ↓reduceIte]; exact hvalid₂ (by have := i.2; omega)
      refine HasDisjointCycles.of_validOutDegreeThreshold _ hvalid_i ?_
      intro ⟨v, hv⟩
      have himg : ((D.induce (fun z => col z = i)).outNeighbors ⟨v, hv⟩).image Subtype.val =
          (D.outNeighbors v).filter (fun u => col u = col v) := by
        ext u
        simp only [Finset.mem_image, Digraph.mem_outNeighbors, Digraph.induce, Finset.mem_filter]
        constructor
        · rintro ⟨⟨u', hu'⟩, hadj, rfl⟩; exact ⟨hadj, hu'.trans hv.symm⟩
        · rintro ⟨hadj, hcol⟩; exact ⟨⟨u, hcol.trans hv⟩, hadj, rfl⟩
      have hcard_eq : ((D.outNeighbors v).filter (fun u => col u = col v)).card =
          (D.induce (fun z => col z = i)).outDegree ⟨v, hv⟩ := by
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]; rfl
      rw [← hcard_eq, ← hv]
      exact hdeg_all v
    have hglued := Digraph.HasDisjointCycles.of_coloring col reqCyc hpart_cyc
    have hsum_req : (∑ i : Fin (c₁ + c₂), reqCyc i) = c₁ * k₁ + c₂ * k₂ := by
      simpa [reqCyc] using sum_fin_add_ite c₁ c₂ k₁ k₂
    rw [hsum_req] at hglued
    obtain ⟨cs, hlen_cs, hcyc_cs, hpw_cs⟩ := hglued
    have htake : D.HasDisjointCycles k :=
      ⟨cs.take k, by simp [hlen_cs, hsum_k],
       fun c hc => hcyc_cs c (List.mem_of_mem_take hc),
       pairwise_take k hpw_cs⟩
    exact hno htake
  let emptyInd : Fin (c₁ + c₂) → (Fin n → Fin W) → ℝ := fun i f =>
    ∏ v : Fin n, (if f v ∈ B i then (0 : ℝ) else 1)
  let degInd : Fin n → (Fin n → Fin W) → ℝ := fun v f =>
    if ((D.outNeighbors v).filter (fun u => blockIdx (f u) = blockIdx (f v))).card <
        reqDeg (blockIdx (f v)) then (1 : ℝ) else 0
  have h1_le_ind : ∀ f : Fin n → Fin W,
      (1 : ℝ) ≤ (∑ i : Fin (c₁ + c₂), emptyInd i f) + (∑ v : Fin n, degInd v f) := by
    intro f
    have hemp_nn : ∀ i : Fin (c₁ + c₂), 0 ≤ emptyInd i f := fun i =>
      Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num
    have hdeg_nn : ∀ v : Fin n, 0 ≤ degInd v f := fun v => by
      dsimp [degInd]; split_ifs <;> norm_num
    rcases hbad_all f with ⟨i₀, hi₀⟩ | ⟨v₀, hv₀⟩
    · have hi₀_eq : emptyInd i₀ f = 1 :=
        Finset.prod_eq_one fun v _ => by simp [hi₀ v]
      have h1 : (1 : ℝ) ≤ ∑ i : Fin (c₁ + c₂), emptyInd i f := by
        rw [← hi₀_eq]
        exact Finset.single_le_sum (fun i _ => hemp_nn i) (Finset.mem_univ i₀)
      have h2 : (0 : ℝ) ≤ ∑ v : Fin n, degInd v f := Finset.sum_nonneg (fun v _ => hdeg_nn v)
      linarith
    · have hv₀_eq : degInd v₀ f = 1 := by simp [degInd, hv₀]
      have h1 : (0 : ℝ) ≤ ∑ i : Fin (c₁ + c₂), emptyInd i f :=
        Finset.sum_nonneg (fun i _ => hemp_nn i)
      have h2 : (1 : ℝ) ≤ ∑ v : Fin n, degInd v f := by
        rw [← hv₀_eq]
        exact Finset.single_le_sum (fun v _ => hdeg_nn v) (Finset.mem_univ v₀)
      linarith
  have htotal_count :
      (W : ℝ) ^ n ≤
        (∑ i : Fin (c₁ + c₂), ∑ f : Fin n → Fin W, emptyInd i f) +
        (∑ v : Fin n, ∑ f : Fin n → Fin W, degInd v f) := by
    have hlhs : (∑ _f : Fin n → Fin W, (1 : ℝ)) = (W : ℝ) ^ n := by
      simp [Fintype.card_fin]
    rw [← hlhs]
    calc
      (∑ f : Fin n → Fin W, (1 : ℝ))
          ≤ ∑ f : Fin n → Fin W,
              ((∑ i : Fin (c₁ + c₂), emptyInd i f) + (∑ v : Fin n, degInd v f)) :=
        Finset.sum_le_sum fun f _ => h1_le_ind f
      _ = (∑ f : Fin n → Fin W, ∑ i : Fin (c₁ + c₂), emptyInd i f) +
          (∑ f : Fin n → Fin W, ∑ v : Fin n, degInd v f) := Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin W)))]
  have hempty_eval : ∀ i : Fin (c₁ + c₂),
      (∑ f : Fin n → Fin W, emptyInd i f) / (W : ℝ) ^ n ≤
        (((W - sz i : ℕ) : ℝ) / (W : ℝ)) ^ nMin := by
    intro i
    have hsum_i := sum_prod_finset_fn (Finset.univ : Finset (Fin n))
      (fun (_ : Fin n) (a : Fin W) => if a ∈ B i then (0 : ℝ) else 1)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul] at hsum_i
    have hnotB_sum : ∀ S_B : Finset (Fin W),
        (∑ a : Fin W, if a ∈ S_B then (0 : ℝ) else 1) = ((W - S_B.card : ℕ) : ℝ) := by
      intro S_B
      have hflip : (∑ a : Fin W, if a ∈ S_B then (0 : ℝ) else 1) =
          ∑ a : Fin W, if a ∉ S_B then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S_B <;> simp [ha]
      rw [hflip, ← Finset.sum_filter]
      have hflt : Finset.univ.filter (fun a : Fin W => a ∉ S_B) = Finset.univ \ S_B := by
        ext a; simp
      rw [hflt, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hprod_eq : (∏ _v : Fin n, ∑ a : Fin W, if a ∈ B i then (0 : ℝ) else 1) =
        ((W - sz i : ℕ) : ℝ) ^ n := by
      rw [hnotB_sum (B i), hB_card i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (∑ f : Fin n → Fin W, ∏ v ∈ Finset.univ, if f v ∈ B i then (0 : ℝ) else 1) / (W : ℝ) ^ n ≤ _
    rw [hsum_i, hprod_eq, ← div_pow]
    have hbase0 : 0 ≤ ((W - sz i : ℕ) : ℝ) / (W : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hW_r)
    have hbase1 : ((W - sz i : ℕ) : ℝ) / (W : ℝ) ≤ 1 :=
      (div_le_one hW_r).mpr (by exact_mod_cast Nat.sub_le W (sz i))
    exact pow_le_pow_of_le_one hbase0 hbase1 hn_low
  have hdeg_eval : ∀ v : Fin n,
      (∑ f : Fin n → Fin W, degInd v f) / (W : ℝ) ^ n ≤
        ((c₁ * w₁ : ℕ) : ℝ) / (W : ℝ) * binomTail r d₁ ((w₁ : ℝ) / (W : ℝ)) +
        ((c₂ * w₂ : ℕ) : ℝ) / (W : ℝ) * binomTail r d₂ ((w₂ : ℝ) / (W : ℝ)) := by
    intro v
    let N : Finset (Fin n) := D.outNeighbors v
    have hN_card : N.card = r := hreg v
    have hvN : v ∉ N := fun h => D.loopless v (D.mem_outNeighbors.mp h)
    let S : Finset (Fin n) := insert v N
    have hS_card : S.card = r + 1 := by rw [Finset.card_insert_of_notMem hvN, hN_card]
    let prodTerm : Fin W → Finset (Fin n) → (Fin n → Fin W) → ℝ := fun x T f =>
      ∏ u ∈ S,
        if u = v then (if f u = x then (1 : ℝ) else 0)
        else if u ∈ T then (if f u ∈ B (blockIdx x) then 1 else 0)
        else (if f u ∈ B (blockIdx x) then 0 else 1)
    have hpw_deg : ∀ f : Fin n → Fin W,
        degInd v f ≤ ∑ x : Fin W, ∑ j ∈ Finset.range (reqDeg (blockIdx x)),
          ∑ T ∈ N.powersetCard j, prodTerm x T f := by
      intro f
      have hpt_nn : ∀ x T, 0 ≤ prodTerm x T f := fun x T =>
        Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num
      dsimp [degInd]
      split_ifs with hlt_deg
      · let x₀ : Fin W := f v
        let T₀ : Finset (Fin n) := N.filter (fun u => blockIdx (f u) = blockIdx x₀)
        let j₀ : ℕ := T₀.card
        have hj₀_mem : j₀ ∈ Finset.range (reqDeg (blockIdx x₀)) := Finset.mem_range.mpr hlt_deg
        have hT₀_mem : T₀ ∈ N.powersetCard j₀ :=
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ N, rfl⟩
        have h1_eq : prodTerm x₀ T₀ f = 1 := by
          refine Finset.prod_eq_one fun u hu => ?_
          rcases Finset.mem_insert.mp hu with rfl | huN
          · simp [x₀]
          · have hne_uv : u ≠ v := fun heq => hvN (heq ▸ huN)
            simp only [hne_uv, ↓reduceIte]
            by_cases huT : u ∈ T₀
            · have hbi : blockIdx (f u) = blockIdx x₀ := (Finset.mem_filter.mp huT).2
              have hfuB : f u ∈ B (blockIdx x₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩
              simp [huT, hfuB]
            · have hnotB : f u ∉ B (blockIdx x₀) := by
                intro hfuB
                exact huT (Finset.mem_filter.mpr ⟨huN, (Finset.mem_filter.mp hfuB).2⟩)
              simp [huT, hnotB]
        rw [← h1_eq]
        refine le_trans (Finset.single_le_sum (f := fun T => prodTerm x₀ T f)
          (fun T _ => hpt_nn x₀ T) hT₀_mem) ?_
        refine le_trans (Finset.single_le_sum
          (f := fun j => ∑ T ∈ N.powersetCard j, prodTerm x₀ T f)
          (fun _ _ => Finset.sum_nonneg (fun T _ => hpt_nn x₀ T)) hj₀_mem) ?_
        exact Finset.single_le_sum
          (f := fun x => ∑ j ∈ Finset.range (reqDeg (blockIdx x)),
            ∑ T ∈ N.powersetCard j, prodTerm x T f)
          (fun x _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun T _ => hpt_nn x T)))
          (Finset.mem_univ x₀)
      · exact Finset.sum_nonneg fun x _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun T _ => hpt_nn x T
    have hpt_sum : ∀ (x : Fin W) {j : ℕ} {T : Finset (Fin n)},
        T ∈ N.powersetCard j →
        (∑ f : Fin n → Fin W, prodTerm x T f) =
          (W : ℝ) ^ (n - (r + 1)) *
            ((sz (blockIdx x) : ℝ) ^ j * ((W - sz (blockIdx x) : ℕ) : ℝ) ^ (r - j)) := by
      intro x j T hT
      obtain ⟨hT_sub, hT_card⟩ := Finset.mem_powersetCard.mp hT
      have hspf := sum_prod_finset_fn S (fun (u : Fin n) (a : Fin W) =>
        if u = v then (if a = x then (1 : ℝ) else 0)
        else if u ∈ T then (if a ∈ B (blockIdx x) then 1 else 0)
        else (if a ∈ B (blockIdx x) then 0 else 1))
      simp only [Fintype.card_fin, hS_card] at hspf
      change (∑ f : Fin n → Fin W, prodTerm x T f) = _ at hspf
      rw [hspf]
      refine congrArg ((W : ℝ) ^ (n - (r + 1)) * ·) ?_
      rw [Finset.prod_insert hvN]
      have hv_sum : (∑ a : Fin W, if v = v then (if a = x then (1 : ℝ) else 0)
          else if v ∈ T then (if a ∈ B (blockIdx x) then 1 else 0)
          else (if a ∈ B (blockIdx x) then 0 else 1)) = 1 := by simp
      rw [hv_sum, one_mul, ← Finset.prod_sdiff hT_sub]
      have hNT_prod : (∏ u ∈ N \ T,
          ∑ a : Fin W, if u = v then (if a = x then (1 : ℝ) else 0)
          else if u ∈ T then (if a ∈ B (blockIdx x) then 1 else 0)
          else (if a ∈ B (blockIdx x) then 0 else 1)) =
          ((W - sz (blockIdx x) : ℕ) : ℝ) ^ (r - j) := by
        have hcongr : (∏ u ∈ N \ T,
            ∑ a : Fin W, if u = v then (if a = x then (1 : ℝ) else 0)
            else if u ∈ T then (if a ∈ B (blockIdx x) then 1 else 0)
            else (if a ∈ B (blockIdx x) then 0 else 1)) =
            ∏ _u ∈ N \ T, ((W - sz (blockIdx x) : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have huN : u ∈ N := (Finset.mem_sdiff.mp hu).1
          have hu_notT : u ∉ T := (Finset.mem_sdiff.mp hu).2
          have hne_uv : u ≠ v := fun heq => hvN (heq ▸ huN)
          simp only [hne_uv, hu_notT, ↓reduceIte]
          have hflip : (∑ a : Fin W, if a ∈ B (blockIdx x) then (0 : ℝ) else 1) =
              ∑ a : Fin W, if a ∉ B (blockIdx x) then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ B (blockIdx x) <;> simp [ha]
          rw [hflip, ← Finset.sum_filter]
          have hflt : Finset.univ.filter (fun a : Fin W => a ∉ B (blockIdx x)) =
              Finset.univ \ B (blockIdx x) := by ext a; simp
          rw [hflt, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, hB_card, nsmul_eq_mul, mul_one]
        rw [hcongr, Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub,
          hN_card, hT_card]
      have hT_prod : (∏ u ∈ T,
          ∑ a : Fin W, if u = v then (if a = x then (1 : ℝ) else 0)
          else if u ∈ T then (if a ∈ B (blockIdx x) then 1 else 0)
          else (if a ∈ B (blockIdx x) then 0 else 1)) =
          (sz (blockIdx x) : ℝ) ^ j := by
        have hcongr : (∏ u ∈ T,
            ∑ a : Fin W, if u = v then (if a = x then (1 : ℝ) else 0)
            else if u ∈ T then (if a ∈ B (blockIdx x) then 1 else 0)
            else (if a ∈ B (blockIdx x) then 0 else 1)) =
            ∏ _u ∈ T, (sz (blockIdx x) : ℝ) := by
          refine Finset.prod_congr rfl fun u hu => ?_
          have hne_uv : u ≠ v := fun heq => hvN (heq ▸ hT_sub hu)
          simp only [hne_uv, hu, ↓reduceIte]
          rw [← Finset.sum_filter]
          have : Finset.univ.filter (fun a : Fin W => a ∈ B (blockIdx x)) = B (blockIdx x) := by
            ext a; simp
          simp [this, hB_card]
        rw [hcongr, Finset.prod_const, hT_card]
      rw [hNT_prod, hT_prod, mul_comm]
    have hsum_deg_le :
        (∑ f : Fin n → Fin W, degInd v f) ≤
        ∑ x : Fin W, (W : ℝ) ^ (n - 1) *
          binomTail r (reqDeg (blockIdx x)) ((sz (blockIdx x) : ℝ) / (W : ℝ)) := by
      calc
        (∑ f : Fin n → Fin W, degInd v f)
            ≤ ∑ f : Fin n → Fin W, ∑ x : Fin W,
                ∑ j ∈ Finset.range (reqDeg (blockIdx x)),
                  ∑ T ∈ N.powersetCard j, prodTerm x T f :=
          Finset.sum_le_sum fun f _ => hpw_deg f
        _ = ∑ x : Fin W, ∑ f : Fin n → Fin W,
              ∑ j ∈ Finset.range (reqDeg (blockIdx x)),
                ∑ T ∈ N.powersetCard j, prodTerm x T f := Finset.sum_comm
        _ = ∑ x : Fin W, (W : ℝ) ^ (n - 1) *
              binomTail r (reqDeg (blockIdx x)) ((sz (blockIdx x) : ℝ) / (W : ℝ)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          have hswap2 :
              (∑ j ∈ Finset.range (reqDeg (blockIdx x)),
                ∑ f : Fin n → Fin W, ∑ T ∈ N.powersetCard j, prodTerm x T f) =
              ∑ j ∈ Finset.range (reqDeg (blockIdx x)),
                ∑ T ∈ N.powersetCard j, ∑ f : Fin n → Fin W, prodTerm x T f :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap2]
          dsimp [binomTail]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hT_const : (∑ T ∈ N.powersetCard j, ∑ f : Fin n → Fin W, prodTerm x T f) =
              (r.choose j : ℝ) * ((W : ℝ) ^ (n - (r + 1)) *
                ((sz (blockIdx x) : ℝ) ^ j * ((W - sz (blockIdx x) : ℕ) : ℝ) ^ (r - j))) := by
            have hc : ∀ T ∈ N.powersetCard j,
                (∑ f : Fin n → Fin W, prodTerm x T f) =
                  (W : ℝ) ^ (n - (r + 1)) *
                    ((sz (blockIdx x) : ℝ) ^ j * ((W - sz (blockIdx x) : ℕ) : ℝ) ^ (r - j)) :=
              fun T hT => hpt_sum x hT
            rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, hN_card,
              nsmul_eq_mul]
          rw [hT_const]
          have h1mp : 1 - (sz (blockIdx x) : ℝ) / (W : ℝ) =
              ((W - sz (blockIdx x) : ℕ) : ℝ) / (W : ℝ) := by
            rw [Nat.cast_sub (hsz_le_W (blockIdx x))]
            field_simp [ne_of_gt hW_r]
          rw [h1mp, div_pow, div_pow]
          by_cases hjr : j ≤ r
          · have hWr : (W : ℝ) ^ j * (W : ℝ) ^ (r - j) = (W : ℝ) ^ r := by
              rw [← pow_add, Nat.add_sub_of_le hjr]
            have hWn1 : (W : ℝ) ^ (n - 1) = (W : ℝ) ^ (n - (r + 1)) * (W : ℝ) ^ r := by
              rw [← pow_add, show n - (r + 1) + r = n - 1 by omega]
            rw [hWn1]
            have hWj_ne : (W : ℝ) ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hW_r)
            have hWrj_ne : (W : ℝ) ^ (r - j) ≠ 0 := pow_ne_zero (r - j) (ne_of_gt hW_r)
            rw [← hWr]
            field_simp [hWj_ne, hWrj_ne]
          · have hgt : r < j := by omega
            simp [Nat.choose_eq_zero_of_lt hgt]
    have hWn_pos : (0 : ℝ) < (W : ℝ) ^ n := pow_pos hW_r n
    have hdiv_le := (div_le_div_iff_of_pos_right hWn_pos).mpr hsum_deg_le
    refine hdiv_le.trans (le_of_eq ?_)
    have hWn_split : (W : ℝ) ^ n = (W : ℝ) ^ (n - 1) * (W : ℝ) := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    rw [hWn_split, ← Finset.mul_sum]
    have hcancel :
        ((W : ℝ) ^ (n - 1) *
          ∑ x : Fin W, binomTail r (reqDeg (blockIdx x)) ((sz (blockIdx x) : ℝ) / (W : ℝ))) /
        ((W : ℝ) ^ (n - 1) * (W : ℝ)) =
        (∑ x : Fin W, binomTail r (reqDeg (blockIdx x)) ((sz (blockIdx x) : ℝ) / (W : ℝ))) /
          (W : ℝ) :=
      mul_div_mul_left _ _ (pow_ne_zero (n - 1) (ne_of_gt hW_r))
    rw [hcancel]
    let fibF : Fin (c₁ + c₂) → ℝ := fun i =>
      binomTail r (reqDeg i) ((sz i : ℝ) / (W : ℝ))
    have hfiber : (∑ x : Fin W, fibF (blockIdx x)) =
        ∑ i : Fin (c₁ + c₂), (sz i : ℝ) * fibF i := by
      calc
        (∑ x : Fin W, fibF (blockIdx x))
            = ∑ x : Fin W, ∑ i : Fin (c₁ + c₂),
                if blockIdx x = i then fibF i else 0 := by
          refine Finset.sum_congr rfl fun x _ => by simp
        _ = ∑ i : Fin (c₁ + c₂), ∑ x : Fin W,
              if blockIdx x = i then fibF i else 0 := Finset.sum_comm
        _ = ∑ i : Fin (c₁ + c₂), (sz i : ℝ) * fibF i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          change (∑ _x ∈ B i, fibF i) = _
          rw [Finset.sum_const, hB_card i, nsmul_eq_mul]
    change (∑ x : Fin W, fibF (blockIdx x)) / (W : ℝ) = _
    rw [hfiber]
    have hsplit_i : (∑ i : Fin (c₁ + c₂), (sz i : ℝ) * fibF i) =
        (c₁ : ℝ) * ((w₁ : ℝ) * binomTail r d₁ ((w₁ : ℝ) / (W : ℝ))) +
        (c₂ : ℝ) * ((w₂ : ℝ) * binomTail r d₂ ((w₂ : ℝ) / (W : ℝ))) := by
      have heq_fn : (fun i : Fin (c₁ + c₂) => (sz i : ℝ) * fibF i) =
          (fun i : Fin (c₁ + c₂) =>
            if i.1 < c₁ then (w₁ : ℝ) * binomTail r d₁ ((w₁ : ℝ) / (W : ℝ))
            else (w₂ : ℝ) * binomTail r d₂ ((w₂ : ℝ) / (W : ℝ))) := by
        ext i; dsimp [sz, fibF, reqDeg]; split_ifs <;> rfl
      rw [heq_fn, sum_fin_add_ite, nsmul_eq_mul, nsmul_eq_mul]
    rw [hsplit_i]
    push_cast
    ring
  have hWn_pos : (0 : ℝ) < (W : ℝ) ^ n := pow_pos hW_r n
  have h1_le_tot : (1 : ℝ) ≤
      (∑ i : Fin (c₁ + c₂), (∑ f : Fin n → Fin W, emptyInd i f) / (W : ℝ) ^ n) +
      (∑ v : Fin n, (∑ f : Fin n → Fin W, degInd v f) / (W : ℝ) ^ n) := by
    have hdiv := (div_le_div_iff_of_pos_right hWn_pos).mpr htotal_count
    rw [div_self (ne_of_gt hWn_pos), add_div] at hdiv
    simpa [div_eq_mul_inv, ← Finset.sum_mul] using hdiv
  let e₁ : ℕ := if 0 < c₁ then powUb128 (fracUb128 (W - w₁) W) nMin else 0
  let e₂ : ℕ := if 0 < c₂ then powUb128 (fracUb128 (W - w₂) W) nMin else 0
  let t₁ : ℕ := if 0 < c₁ then binomTailUb128 r d₁ w₁ W ex₁ else 0
  let t₂ : ℕ := if 0 < c₂ then binomTailUb128 r d₂ w₂ W ex₂ else 0
  let perV : ℕ :=
    (if 0 < c₁ then mulUb128 (fracUb128 (c₁ * w₁) W) t₁ else 0) +
    (if 0 < c₂ then mulUb128 (fracUb128 (c₂ * w₂) W) t₂ else 0)
  have hemp_tot :
      (∑ i : Fin (c₁ + c₂), (∑ f : Fin n → Fin W, emptyInd i f) / (W : ℝ) ^ n) ≤
        ((c₁ * e₁ + c₂ * e₂ : ℕ) : ℝ) / (SCALE128 : ℝ) := by
    calc
      (∑ i : Fin (c₁ + c₂), (∑ f : Fin n → Fin W, emptyInd i f) / (W : ℝ) ^ n)
          ≤ ∑ i : Fin (c₁ + c₂), (((W - sz i : ℕ) : ℝ) / (W : ℝ)) ^ nMin :=
        Finset.sum_le_sum fun i _ => hempty_eval i
      _ = (c₁ : ℝ) * (((W - w₁ : ℕ) : ℝ) / (W : ℝ)) ^ nMin +
          (c₂ : ℝ) * (((W - w₂ : ℕ) : ℝ) / (W : ℝ)) ^ nMin := by
        have heq_fn : (fun i : Fin (c₁ + c₂) => (((W - sz i : ℕ) : ℝ) / (W : ℝ)) ^ nMin) =
            (fun i : Fin (c₁ + c₂) =>
              if i.1 < c₁ then (((W - w₁ : ℕ) : ℝ) / (W : ℝ)) ^ nMin
              else (((W - w₂ : ℕ) : ℝ) / (W : ℝ)) ^ nMin) := by
          ext i; dsimp [sz]; split_ifs <;> rfl
        rw [heq_fn, sum_fin_add_ite, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (c₁ : ℝ) * ((e₁ : ℝ) / (SCALE128 : ℝ)) +
          (c₂ : ℝ) * ((e₂ : ℝ) / (SCALE128 : ℝ)) := by
        refine add_le_add ?_ ?_
        · by_cases hc₁ : 0 < c₁
          · dsimp [e₁]; simp only [hc₁, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left
              (powUb128_ge nMin (div_nonneg (Nat.cast_nonneg _) (le_of_lt hW_r))
                (fracUb128_ge (W - w₁) W hW_pos))
              (Nat.cast_nonneg c₁)
          · have : c₁ = 0 := by omega
            simp [this]
        · by_cases hc₂ : 0 < c₂
          · dsimp [e₂]; simp only [hc₂, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left
              (powUb128_ge nMin (div_nonneg (Nat.cast_nonneg _) (le_of_lt hW_r))
                (fracUb128_ge (W - w₂) W hW_pos))
              (Nat.cast_nonneg c₂)
          · have : c₂ = 0 := by omega
            simp [this]
      _ = ((c₁ * e₁ + c₂ * e₂ : ℕ) : ℝ) / (SCALE128 : ℝ) := by push_cast; ring
  have hperV_ub :
      ((c₁ * w₁ : ℕ) : ℝ) / (W : ℝ) * binomTail r d₁ ((w₁ : ℝ) / (W : ℝ)) +
      ((c₂ * w₂ : ℕ) : ℝ) / (W : ℝ) * binomTail r d₂ ((w₂ : ℝ) / (W : ℝ)) ≤
        (perV : ℝ) / (SCALE128 : ℝ) := by
    have hbt_nn : ∀ d p_n, p_n ≤ W → 0 ≤ binomTail r d ((p_n : ℝ) / (W : ℝ)) := by
      intro d p_n hp_le
      dsimp [binomTail]
      refine Finset.sum_nonneg fun _ _ => ?_
      have hp0 : (0 : ℝ) ≤ (p_n : ℝ) / (W : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hW_r)
      have hp1 : (p_n : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW_r).mpr (by exact_mod_cast hp_le)
      have hq0 : 0 ≤ 1 - (p_n : ℝ) / (W : ℝ) := by linarith
      positivity
    dsimp [perV]
    push_cast
    rw [add_div]
    refine add_le_add ?_ ?_
    · by_cases hc₁ : 0 < c₁
      · simp only [hc₁, ↓reduceIte]
        have hw₁_le : w₁ ≤ W := by dsimp [W]; nlinarith
        have hbt₁ : binomTail r d₁ ((w₁ : ℝ) / (W : ℝ)) ≤ (t₁ : ℝ) / (SCALE128 : ℝ) := by
          dsimp [t₁]; simp only [hc₁, ↓reduceIte]
          exact binomTail_le_binomTailUb128 r d₁ w₁ W ex₁ hW_pos hw₁_le
        have hfrac₁ : ((c₁ : ℝ) * (w₁ : ℝ)) / (W : ℝ) ≤
            (fracUb128 (c₁ * w₁) W : ℝ) / (SCALE128 : ℝ) := by
          simpa using fracUb128_ge (c₁ * w₁) W hW_pos
        exact mulUb128_ge (by positivity) (hbt_nn d₁ w₁ hw₁_le) hfrac₁ hbt₁
      · have : c₁ = 0 := by omega
        simp [this]
    · by_cases hc₂ : 0 < c₂
      · simp only [hc₂, ↓reduceIte]
        have hw₂_le : w₂ ≤ W := by dsimp [W]; nlinarith
        have hbt₂ : binomTail r d₂ ((w₂ : ℝ) / (W : ℝ)) ≤ (t₂ : ℝ) / (SCALE128 : ℝ) := by
          dsimp [t₂]; simp only [hc₂, ↓reduceIte]
          exact binomTail_le_binomTailUb128 r d₂ w₂ W ex₂ hW_pos hw₂_le
        have hfrac₂ : ((c₂ : ℝ) * (w₂ : ℝ)) / (W : ℝ) ≤
            (fracUb128 (c₂ * w₂) W : ℝ) / (SCALE128 : ℝ) := by
          simpa using fracUb128_ge (c₂ * w₂) W hW_pos
        exact mulUb128_ge (by positivity) (hbt_nn d₂ w₂ hw₂_le) hfrac₂ hbt₂
      · have : c₂ = 0 := by omega
        simp [this]
  have hdeg_tot :
      (∑ v : Fin n, (∑ f : Fin n → Fin W, degInd v f) / (W : ℝ) ^ n) ≤
        ((nMax * perV : ℕ) : ℝ) / (SCALE128 : ℝ) := by
    calc
      (∑ v : Fin n, (∑ f : Fin n → Fin W, degInd v f) / (W : ℝ) ^ n)
          ≤ ∑ _v : Fin n, ((perV : ℝ) / (SCALE128 : ℝ)) :=
        Finset.sum_le_sum fun v _ => (hdeg_eval v).trans hperV_ub
      _ = (n : ℝ) * ((perV : ℝ) / (SCALE128 : ℝ)) := by simp [Fintype.card_fin]
      _ ≤ (nMax : ℝ) * ((perV : ℝ) / (SCALE128 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn_high)
          (div_nonneg (Nat.cast_nonneg _) (le_of_lt scale128_pos_real))
      _ = ((nMax * perV : ℕ) : ℝ) / (SCALE128 : ℝ) := by push_cast; ring
  have hub_unfold : nMax * perV + c₁ * e₁ + c₂ * e₂ < SCALE128 := hub
  have h1_lt_1 : (1 : ℝ) < 1 := by
    have hlt_r : ((nMax * perV + c₁ * e₁ + c₂ * e₂ : ℕ) : ℝ) < (SCALE128 : ℝ) := by
      exact_mod_cast hub_unfold
    have hdiv_lt : ((nMax * perV + c₁ * e₁ + c₂ * e₂ : ℕ) : ℝ) / (SCALE128 : ℝ) < 1 :=
      (div_lt_one scale128_pos_real).mpr hlt_r
    have hsum_ub :
        ((c₁ * e₁ + c₂ * e₂ : ℕ) : ℝ) / (SCALE128 : ℝ) +
          ((nMax * perV : ℕ) : ℝ) / (SCALE128 : ℝ) =
        ((nMax * perV + c₁ * e₁ + c₂ * e₂ : ℕ) : ℝ) / (SCALE128 : ℝ) := by
      push_cast; ring
    linarith
  linarith

/-- Unconditional 2-type weighted random vertex splitting theorem certified by `checkSplit128`. -/
theorem validOutDegreeThreshold_of_checkSplit128_uncond
    {k r c₁ k₁ d₁ w₁ c₂ k₂ d₂ w₂ : ℕ} {ex₁ ex₂ : Bool}
    (hvalid₁ : 0 < c₁ → ValidOutDegreeThreshold k₁ d₁)
    (hvalid₂ : 0 < c₂ → ValidOutDegreeThreshold k₂ d₂)
    (hcert : checkSplit128 k r c₁ k₁ d₁ w₁ ex₁ c₂ k₂ d₂ w₂ ex₂ false 0 = true) :
    ValidOutDegreeThreshold k r := by
  by_contra hnot
  simp only [checkSplit128, Bool.not_false, Bool.true_or, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨hk, hr⟩, hsum_k⟩, hW_pos⟩, hw₁⟩, hw₂⟩, hub⟩
  obtain ⟨n, D, hn_low, hn_high, hreg, hno⟩ :=
    exists_minCounterexample_bounds_unconditional hk hr hnot
  have hn_high' : n ≤ (k - 1) * (r + 1) * (r + 1) := by
    simpa [Nat.mul_assoc, sq] using hn_high
  exact false_of_split128_counterexample hk hr hsum_k hW_pos hw₁ hw₂
    hvalid₁ hvalid₂ (by omega) hn_low hn_high' D hreg hno hub

/-- Oriented-counterexample 2-type weighted random vertex splitting theorem certified by
`checkSplit128` using a previously verified `(k - 1)` threshold `dPrev`. -/
theorem validOutDegreeThreshold_of_checkSplit128_oriented
    {k r c₁ k₁ d₁ w₁ c₂ k₂ d₂ w₂ dPrev : ℕ} {ex₁ ex₂ : Bool}
    (hprev : ValidOutDegreeThreshold (k - 1) dPrev)
    (hvalid₁ : 0 < c₁ → ValidOutDegreeThreshold k₁ d₁)
    (hvalid₂ : 0 < c₂ → ValidOutDegreeThreshold k₂ d₂)
    (hcert : checkSplit128 k r c₁ k₁ d₁ w₁ ex₁ c₂ k₂ d₂ w₂ ex₂ true dPrev = true) :
    ValidOutDegreeThreshold k r := by
  by_contra hnot
  simp only [checkSplit128, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hk, hr⟩, hsum_k⟩, hW_pos⟩, hw₁⟩, hw₂⟩, hr_prev⟩, hub⟩
  obtain ⟨n, D, hn_low, hn_high, hreg, _, hno⟩ :=
    exists_minCounterexample_bounds_oriented hk hprev hr_prev hnot
  have hn_high' : n ≤ (k - 1) * (r * r - r + 1) := by
    simpa [sq] using hn_high
  exact false_of_split128_counterexample hk hr hsum_k hW_pos hw₁ hw₂
    hvalid₁ hvalid₂ (by omega) hn_low hn_high' D hreg hno hub

/-- Monotonicity of `ValidOutDegreeThreshold`: decreasing target cycle count `k` or increasing
minimum out-degree threshold `d` preserves validity. -/
theorem ValidOutDegreeThreshold.mono {k₁ k₂ d₁ d₂ : ℕ}
    (hk : k₁ ≤ k₂) (hd : d₂ ≤ d₁) (h : ValidOutDegreeThreshold k₂ d₂) :
    ValidOutDegreeThreshold k₁ d₁ := by
  intro n hn D hdeg
  obtain ⟨cs, hlen, hcyc, hpw⟩ := h n hn D (fun v => le_trans hd (hdeg v))
  exact ⟨cs.take k₁, by simp [hlen, hk],
    fun c hc => hcyc c (List.mem_of_mem_take hc),
    pairwise_take k₁ hpw⟩

/-! ### Elementary rational power bounds and symbolic potential cycle deletion (`k ≥ 2^19`) -/

private theorem one_add_mul_le_pow {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
    have h1x : 0 ≤ 1 + x := by linarith
    have hstep := mul_le_mul_of_nonneg_right (one_add_mul_le_pow hx n) h1x
    rw [pow_succ]
    refine le_trans ?_ hstep
    push_cast
    nlinarith [sq_nonneg x]

private theorem geom_sum_mul_sub_one (u : ℝ) :
    ∀ q : ℕ, (u - 1) * (∑ r ∈ Finset.range q, u ^ r) = u ^ q - 1
  | 0 => by simp
  | q + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_sum_mul_sub_one u q, pow_succ]
    ring

private theorem inv_one_sub_pow_le {ρ : ℝ} (q : ℕ) (hρ0 : 0 ≤ ρ) (hqρ : (q : ℝ) * ρ < 1) :
    ((1 - ρ)⁻¹) ^ q ≤ (1 - (q : ℝ) * ρ)⁻¹ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have hρ_lt1 : ρ < 1 := by nlinarith
    have h1mρ : 0 < 1 - ρ := by linarith
    let u : ℝ := (1 - ρ)⁻¹
    have hu_ge1 : 1 ≤ u := by
      dsimp [u]
      rw [le_inv_comm₀ zero_lt_one h1mρ]
      linarith
    have hu_sub : u - 1 = ρ * u := by
      dsimp [u]; field_simp [ne_of_gt h1mρ]; ring
    have hsum_le : ∑ r ∈ Finset.range q, u ^ r ≤ (q : ℝ) * u ^ (q - 1) := by
      calc
        ∑ r ∈ Finset.range q, u ^ r
            ≤ ∑ _r ∈ Finset.range q, u ^ (q - 1) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_le : r ≤ q - 1 := by have := Finset.mem_range.mp hr; omega
          exact pow_le_pow_right₀ hu_ge1 hr_le
        _ = (q : ℝ) * u ^ (q - 1) := by simp
    have hdiff : u ^ q - 1 ≤ (q : ℝ) * ρ * u ^ q := by
      have hu_nn : 0 ≤ u - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le hu_nn
      rw [geom_sum_mul_sub_one] at hmul
      have hu_pow : u * u ^ (q - 1) = u ^ q := by
        rw [← pow_succ', show q - 1 + 1 = q by omega]
      calc
        u ^ q - 1 ≤ (u - 1) * ((q : ℝ) * u ^ (q - 1)) := hmul
        _ = (q : ℝ) * ρ * (u * u ^ (q - 1)) := by rw [hu_sub]; ring
        _ = (q : ℝ) * ρ * u ^ q := by rw [hu_pow]
    have h1mqρ : 0 < 1 - (q : ℝ) * ρ := by linarith
    have hlin : u ^ q * (1 - (q : ℝ) * ρ) ≤ 1 := by linarith
    have := (le_div_iff₀ h1mqρ).mpr hlin
    simpa [u, one_div] using this

private theorem inv_one_sub_pow_le_linear {x : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hx0 : 0 ≤ x) (hx_ub : (5 : ℝ) * (q : ℝ) * x ≤ 1) :
    ((1 - x)⁻¹) ^ q ≤ 1 + (25 / 16 : ℝ) * (q : ℝ) * x := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqx_le : (q : ℝ) * x ≤ 1 / 5 := by linarith
  have hx_le : x ≤ 1 / 5 := by nlinarith
  have h1mx_ge : (4 / 5 : ℝ) ≤ 1 - x := by linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  let u : ℝ := (1 - x)⁻¹
  have hu_ge1 : 1 ≤ u := by
    dsimp [u]; rw [le_inv_comm₀ zero_lt_one h1mx_pos]; linarith
  have huq_le : u ^ q ≤ 5 / 4 := by
    have h1 := inv_one_sub_pow_le q hx0 (by linarith : (q : ℝ) * x < 1)
    have h2 : (1 - (q : ℝ) * x)⁻¹ ≤ (5 / 4 : ℝ) := by
      have hpos : (0 : ℝ) < 1 - (q : ℝ) * x := by linarith
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    exact h1.trans h2
  have huq1_le : u ^ (q - 1) ≤ 5 / 4 :=
    (pow_le_pow_right₀ hu_ge1 (Nat.sub_le q 1)).trans huq_le
  have husub_le : u - 1 ≤ (5 / 4 : ℝ) * x := by
    have h_eq : u - 1 = x / (1 - x) := by dsimp [u]; field_simp [ne_of_gt h1mx_pos]; ring
    rw [h_eq, div_le_iff₀ h1mx_pos]
    nlinarith
  have hsum_le : ∑ r ∈ Finset.range q, u ^ r ≤ (q : ℝ) * (5 / 4 : ℝ) := by
    calc
      ∑ r ∈ Finset.range q, u ^ r ≤ ∑ _r ∈ Finset.range q, (5 / 4 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_le : r ≤ q - 1 := by have := Finset.mem_range.mp hr; omega
        exact (pow_le_pow_right₀ hu_ge1 hr_le).trans huq1_le
      _ = (q : ℝ) * (5 / 4 : ℝ) := by simp
  have hdiff : u ^ q - 1 ≤ (25 / 16 : ℝ) * (q : ℝ) * x := by
    rw [← geom_sum_mul_sub_one u q]
    have h1 : (u - 1) * (∑ r ∈ Finset.range q, u ^ r) ≤
        ((5 / 4 : ℝ) * x) * ((q : ℝ) * (5 / 4 : ℝ)) :=
      mul_le_mul husub_le hsum_le
        (Finset.sum_nonneg fun _ _ => pow_nonneg (by linarith) _)
        (by positivity)
    linarith
  dsimp [u] at hdiff
  linarith

private theorem sub_one_div_pow_le_half (M : ℕ) (hM : 2 ≤ M) :
    (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hbase_eq : 1 - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) := by
    field_simp [ne_of_gt hM_pos]
  have hinv_eq : 1 + 1 / ((M : ℝ) - 1) = (M : ℝ) / ((M : ℝ) - 1) := by
    field_simp [ne_of_gt hM1_pos]; ring
  have hbern := one_add_mul_le_pow (x := 1 / ((M : ℝ) - 1)) (div_nonneg zero_le_one (le_of_lt hM1_pos)) M
  rw [hinv_eq] at hbern
  have hgt2 : (2 : ℝ) ≤ 1 + (M : ℝ) * (1 / ((M : ℝ) - 1)) := by
    have : (1 : ℝ) ≤ (M : ℝ) / ((M : ℝ) - 1) := (one_le_div hM1_pos).mpr (by linarith)
    linarith [show (M : ℝ) * (1 / ((M : ℝ) - 1)) = (M : ℝ) / ((M : ℝ) - 1) by ring]
  have h2_le : (2 : ℝ) ≤ ((M : ℝ) / ((M : ℝ) - 1)) ^ M := le_trans hgt2 hbern
  have hprod_one :
      (((M : ℝ) - 1) / (M : ℝ)) ^ M * ((M : ℝ) / ((M : ℝ) - 1)) ^ M = 1 := by
    rw [← mul_pow]
    have : (((M : ℝ) - 1) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - 1)) = 1 := by
      field_simp [ne_of_gt hM_pos, ne_of_gt hM1_pos]
    rw [this, one_pow]
  rw [hbase_eq]
  have hnn : 0 ≤ (((M : ℝ) - 1) / (M : ℝ)) ^ M := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2_le hnn
  rw [hprod_one] at hmul
  linarith

private def twoPowIdx (k : ℕ) : ℕ :=
  if _ : k < 2 then 1 else twoPowIdx (k / 2) + 1
termination_by k
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem twoPowIdx_spec :
    ∀ k : ℕ, 1 ≤ k →
      1 ≤ twoPowIdx k ∧ 2 ^ (twoPowIdx k - 1) ≤ k ∧ k < 2 ^ (twoPowIdx k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [twoPowIdx]
    by_cases hlt : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1; simp
    · simp only [hlt, ↓reduceDIte]
      have hk2 : 1 ≤ k / 2 := by omega
      have hdiv_lt : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨hL1, hlo, hhi⟩ := ih (k / 2) hdiv_lt hk2
      refine ⟨by omega, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]
        have hsub : twoPowIdx (k / 2) = (twoPowIdx (k / 2) - 1) + 1 := by omega
        rw [hsub, pow_succ]
        have := Nat.div_add_mod k 2
        omega
      · rw [pow_succ]
        have := Nat.div_add_mod k 2
        have := Nat.mod_lt k (by decide : 0 < 2)
        omega

private theorem poly_le_two_pow_large :
    ∀ L : ℕ, 20 ≤ L →
      60 * L + 160 < 2 ^ L ∧
      15 * (60 * L + 160) * (4 * L + 9) ≤ 2 ^ (L + 1) := by
  intro L hL
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction i with
  | zero => decide
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep1 : 60 * (20 + (j + 1)) + 160 < 2 ^ (20 + (j + 1)) := by
      have hpow : 2 ^ (20 + (j + 1)) = 2 * 2 ^ (20 + j) := by
        rw [show 20 + (j + 1) = (20 + j) + 1 by omega, pow_succ]; ring
      have hgt60 : 60 < 2 ^ (20 + j) := by omega
      omega
    have hstep2 : 15 * (60 * (20 + (j + 1)) + 160) * (4 * (20 + (j + 1)) + 9) ≤
        2 ^ (20 + (j + 1) + 1) := by
      have hpow : 2 ^ (20 + (j + 1) + 1) = 2 * 2 ^ (20 + j + 1) := by
        rw [show 20 + (j + 1) + 1 = (20 + j + 1) + 1 by omega, pow_succ]; ring
      rw [hpow]
      have hpoly : 15 * (60 * (20 + (j + 1)) + 160) * (4 * (20 + (j + 1)) + 9) ≤
          2 * (15 * (60 * (20 + j) + 160) * (4 * (20 + j) + 9)) := by
        nlinarith
      exact le_trans hpoly (Nat.mul_le_mul_left 2 ih2)
    exact ⟨hstep1, hstep2⟩

private theorem exists_good_uniform_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (H : Digraph V) {q B : ℕ} (hq : 1 ≤ q)
    (hdeg : ∀ u : V, (15 * (10 * q)) * B ≤ H.outDegree u)
    (hunion : 2 * Fintype.card V * (10 * q) < 2 ^ B) :
    ∃ col : V → Fin (10 * q),
      ∀ (u : V) (i : Fin (10 * q)),
        H.outDegree u ≤ 2 * (10 * q) * ((H.outNeighbors u).filter (fun w => col w = i)).card ∧
        (10 * q) * ((H.outNeighbors u).filter (fun w => col w = i)).card ≤ 2 * H.outDegree u := by
  let t : ℕ := 10 * q
  have ht_ge10 : 10 ≤ t := by dsimp [t]; omega
  have ht_pos : 0 < t := by omega
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have ht_ge10_r : (10 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge10
  let m_v : ℕ := Fintype.card V
  have htv_pos : (0 : ℝ) < (t : ℝ) ^ m_v := pow_pos ht_r m_v
  have hmgf_eq : ∀ (u : V) (i : Fin t) (c : ℝ),
      (∑ f : V → Fin t, c ^ ((H.outNeighbors u).filter (fun w => f w = i)).card) /
        (t : ℝ) ^ m_v =
      (1 - 1 / (t : ℝ) + c / (t : ℝ)) ^ (H.outDegree u) := by
    intro u i c
    let N := H.outNeighbors u
    have hN_le : N.card ≤ m_v := Finset.card_le_univ N
    have hprod_c : ∀ f : V → Fin t,
        c ^ (N.filter (fun w => f w = i)).card =
          ∏ w ∈ N, (if f w = i then c else 1) := by
      intro f
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hspf := sum_prod_finset_fn N (fun (_ : V) (a : Fin t) => if a = i then c else 1)
    simp only [Fintype.card_fin] at hspf
    have hsum_a : (∑ a : Fin t, if a = i then c else 1) = c + (t : ℝ) - 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have her : (∑ a ∈ Finset.univ.erase i, if a = i then c else 1) = ((t - 1 : ℕ) : ℝ) := by
        have hc_er : ∀ a ∈ Finset.univ.erase i, (if a = i then c else (1 : ℝ)) = 1 :=
          fun a ha => by simp [(Finset.mem_erase.mp ha).1]
        rw [Finset.sum_congr rfl hc_er, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      rw [her, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      ring
    have hlhs_rw : (∑ f : V → Fin t, c ^ (N.filter (fun w => f w = i)).card) =
        (t : ℝ) ^ (m_v - N.card) * (c + (t : ℝ) - 1) ^ N.card := by
      calc
        (∑ f : V → Fin t, c ^ (N.filter (fun w => f w = i)).card)
            = ∑ f : V → Fin t, ∏ w ∈ N, (if f w = i then c else 1) :=
          Finset.sum_congr rfl fun f _ => hprod_c f
        _ = (t : ℝ) ^ (m_v - N.card) * ∏ _w ∈ N, (∑ a : Fin t, if a = i then c else 1) := hspf
        _ = (t : ℝ) ^ (m_v - N.card) * (c + (t : ℝ) - 1) ^ N.card := by
          simp [hsum_a]
    change (∑ f : V → Fin t, c ^ (N.filter (fun w => f w = i)).card) / (t : ℝ) ^ m_v =
      (1 - 1 / (t : ℝ) + c / (t : ℝ)) ^ N.card
    rw [hlhs_rw]
    have htm : (t : ℝ) ^ m_v = (t : ℝ) ^ (m_v - N.card) * (t : ℝ) ^ N.card := by
      rw [← pow_add, Nat.sub_add_cancel hN_le]
    rw [htm, mul_div_mul_left _ _ (pow_ne_zero _ (ne_of_gt ht_r)), ← div_pow]
    refine congrArg (· ^ N.card) ?_
    field_simp [ne_of_gt ht_r]
    ring
  let lowInd : V → Fin t → (V → Fin t) → ℝ := fun u i f =>
    if 2 * t * ((H.outNeighbors u).filter (fun w => f w = i)).card < H.outDegree u then 1 else 0
  have hlow_ub : ∀ (u : V) (i : Fin t),
      (∑ f : V → Fin t, lowInd u i f) / (t : ℝ) ^ m_v ≤ (1 / 2 : ℝ) ^ B := by
    intro u i
    let d := H.outDegree u
    have hd_ge : (15 * t) * B ≤ d := hdeg u
    let α_inv : ℝ := 1 + 1 / (3 * (t : ℝ))
    have hα_inv_gt1 : 1 < α_inv := by
      dsimp [α_inv]
      linarith [show (0 : ℝ) < 1 / (3 * (t : ℝ)) by positivity]
    have hα_inv_pos : 0 < α_inv := lt_trans zero_lt_one hα_inv_gt1
    let α : ℝ := α_inv⁻¹
    have hα_pos : 0 < α := inv_pos.mpr hα_inv_pos
    have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hα_inv_gt1)
    have hpw : ∀ f : V → Fin t,
        lowInd u i f ≤ α_inv ^ d * (α ^ (2 * t)) ^ ((H.outNeighbors u).filter (fun w => f w = i)).card := by
      intro f
      let X := ((H.outNeighbors u).filter (fun w => f w = i)).card
      dsimp [lowInd]
      split_ifs with hlt
      · have hle_d : 2 * t * X ≤ d := le_of_lt hlt
        have hpow_le : α ^ d ≤ α ^ (2 * t * X) :=
          pow_le_pow_of_le_one (le_of_lt hα_pos) hα_le1 hle_d
        have h1 : (1 : ℝ) = α_inv ^ d * α ^ d := by
          dsimp [α]; rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hα_inv_pos), one_pow]
        rw [h1, ← pow_mul]
        exact mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (le_of_lt hα_inv_pos) d)
      · positivity
    have hsum_le : (∑ f : V → Fin t, lowInd u i f) / (t : ℝ) ^ m_v ≤
        (α_inv * (1 - 1 / (t : ℝ) + α ^ (2 * t) / (t : ℝ))) ^ d := by
      have h1 : (∑ f : V → Fin t, lowInd u i f) ≤
          α_inv ^ d * ∑ f : V → Fin t,
            (α ^ (2 * t)) ^ ((H.outNeighbors u).filter (fun w => f w = i)).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun f _ => hpw f
      have hdiv := (div_le_div_iff_of_pos_right htv_pos).mpr h1
      rw [mul_div_assoc, hmgf_eq u i (α ^ (2 * t)), ← mul_pow] at hdiv
      exact hdiv
    have hα2t : α ^ (2 * t) ≤ 3 / 5 := by
      have hbern := one_add_mul_le_pow (x := 1 / (3 * (t : ℝ))) (by positivity) (2 * t)
      have heq53 : 1 + ((2 * t : ℕ) : ℝ) * (1 / (3 * (t : ℝ))) = 5 / 3 := by
        push_cast; field_simp [ne_of_gt ht_r]; ring
      rw [heq53] at hbern
      have hinv_pow : α ^ (2 * t) = (α_inv ^ (2 * t))⁻¹ := by dsimp [α]; rw [inv_pow]
      rw [hinv_pow]
      have hpos53 : (0 : ℝ) < 5 / 3 := by norm_num
      calc
        (α_inv ^ (2 * t))⁻¹ ≤ ((5 / 3 : ℝ))⁻¹ := inv_anti₀ hpos53 hbern
        _ = 3 / 5 := by norm_num
    have hbase_nn : 0 ≤ α_inv * (1 - 1 / (t : ℝ) + α ^ (2 * t) / (t : ℝ)) := by
      have : 0 ≤ 1 - 1 / (t : ℝ) := by
        have : 1 / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by linarith)
        linarith
      positivity
    have hbase_le : α_inv * (1 - 1 / (t : ℝ) + α ^ (2 * t) / (t : ℝ)) ≤
        1 - 1 / ((15 * t : ℕ) : ℝ) := by
      have hstep : α_inv * (1 - 1 / (t : ℝ) + α ^ (2 * t) / (t : ℝ)) ≤
          (1 + 1 / (3 * (t : ℝ))) * (1 - 2 / (5 * (t : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hα_inv_pos)
        have : α ^ (2 * t) / (t : ℝ) ≤ (3 / 5 : ℝ) / (t : ℝ) :=
          (div_le_div_iff_of_pos_right ht_r).mpr hα2t
        have hlin : 1 - 1 / (t : ℝ) + (3 / 5 : ℝ) / (t : ℝ) = 1 - 2 / (5 * (t : ℝ)) := by
          field_simp [ne_of_gt ht_r]; ring
        linarith
      refine hstep.trans ?_
      push_cast
      have hdiff : (1 - 1 / (15 * (t : ℝ))) -
          (1 + 1 / (3 * (t : ℝ))) * (1 - 2 / (5 * (t : ℝ))) =
          2 / (15 * (t : ℝ) ^ 2) := by
        field_simp [ne_of_gt ht_r]; ring
      have : (0 : ℝ) ≤ 2 / (15 * (t : ℝ) ^ 2) := by positivity
      linarith
    have h15_le1 : 1 - 1 / ((15 * t : ℕ) : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((15 * t : ℕ) : ℝ) := by positivity
      linarith
    have h15_nn : 0 ≤ 1 - 1 / ((15 * t : ℕ) : ℝ) := le_trans hbase_nn hbase_le
    calc
      (∑ f : V → Fin t, lowInd u i f) / (t : ℝ) ^ m_v
          ≤ (1 - 1 / ((15 * t : ℕ) : ℝ)) ^ d :=
        hsum_le.trans (pow_le_pow_left₀ hbase_nn hbase_le d)
      _ ≤ (1 - 1 / ((15 * t : ℕ) : ℝ)) ^ ((15 * t) * B) :=
        pow_le_pow_of_le_one h15_nn h15_le1 hd_ge
      _ = ((1 - 1 / ((15 * t : ℕ) : ℝ)) ^ (15 * t)) ^ B := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ B :=
        pow_le_pow_left₀ (pow_nonneg h15_nn _) (sub_one_div_pow_le_half (15 * t) (by omega)) B
  let highInd : V → Fin t → (V → Fin t) → ℝ := fun u i f =>
    if 2 * H.outDegree u < t * ((H.outNeighbors u).filter (fun w => f w = i)).card then 1 else 0
  have hhigh_ub : ∀ (u : V) (i : Fin t),
      (∑ f : V → Fin t, highInd u i f) / (t : ℝ) ^ m_v ≤ (1 / 2 : ℝ) ^ B := by
    intro u i
    let d := H.outDegree u
    have hd_ge : (15 * t) * B ≤ d := hdeg u
    let β : ℝ := 1 + 1 / (2 * (t : ℝ))
    have hβ_gt1 : 1 < β := by
      dsimp [β]
      linarith [show (0 : ℝ) < 1 / (2 * (t : ℝ)) by positivity]
    have hβ_pos : 0 < β := lt_trans zero_lt_one hβ_gt1
    have hpw : ∀ f : V → Fin t,
        highInd u i f ≤ ((β ^ 2)⁻¹) ^ d *
          (β ^ t) ^ ((H.outNeighbors u).filter (fun w => f w = i)).card := by
      intro f
      let X := ((H.outNeighbors u).filter (fun w => f w = i)).card
      dsimp [highInd]
      split_ifs with hgt
      · have hle_tX : 2 * d ≤ t * X := le_of_lt hgt
        have hpow_le : β ^ (2 * d) ≤ β ^ (t * X) :=
          pow_le_pow_right₀ (le_of_lt hβ_gt1) hle_tX
        have h1 : (1 : ℝ) = ((β ^ 2)⁻¹) ^ d * β ^ (2 * d) := by
          rw [pow_mul, ← mul_pow, inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hβ_pos)), one_pow]
        rw [h1, ← pow_mul]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      · positivity
    have hsum_le : (∑ f : V → Fin t, highInd u i f) / (t : ℝ) ^ m_v ≤
        ((β ^ 2)⁻¹ * (1 - 1 / (t : ℝ) + β ^ t / (t : ℝ))) ^ d := by
      have h1 : (∑ f : V → Fin t, highInd u i f) ≤
          ((β ^ 2)⁻¹) ^ d * ∑ f : V → Fin t,
            (β ^ t) ^ ((H.outNeighbors u).filter (fun w => f w = i)).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun f _ => hpw f
      have hdiv := (div_le_div_iff_of_pos_right htv_pos).mpr h1
      rw [mul_div_assoc, hmgf_eq u i (β ^ t), ← mul_pow] at hdiv
      exact hdiv
    have hβt : β ^ t ≤ 7 / 4 := by
      let ρ : ℝ := 1 / (2 * (t : ℝ))
      have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
      have hρ_lt1 : ρ < 1 := by
        dsimp [ρ]; rw [div_lt_one (by linarith)]; linarith
      have hβ_le_inv : β ≤ (1 - ρ)⁻¹ := by
        have h1mρ : 0 < 1 - ρ := by linarith
        rw [inv_eq_one_div, le_div_iff₀ h1mρ]
        change (1 + ρ) * (1 - ρ) ≤ 1
        nlinarith [sq_nonneg ρ]
      have h2qρ : ((2 * q : ℕ) : ℝ) * ρ = 1 / 10 := by
        dsimp [ρ, t]
        have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        push_cast; field_simp [ne_of_gt hq_r]
      have hβ2q : β ^ (2 * q) ≤ 10 / 9 := by
        have h1 : β ^ (2 * q) ≤ ((1 - ρ)⁻¹) ^ (2 * q) :=
          pow_le_pow_left₀ (le_of_lt hβ_pos) hβ_le_inv (2 * q)
        have h2 := inv_one_sub_pow_le (2 * q) (le_of_lt hρ_pos) (by rw [h2qρ]; norm_num)
        rw [h2qρ] at h2
        exact h1.trans (h2.trans (by norm_num))
      have ht_eq : t = (2 * q) * 5 := by dsimp [t]; ring
      rw [ht_eq, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (le_of_lt hβ_pos) _) hβ2q 5).trans (by norm_num)
    have hbase_nn : 0 ≤ (β ^ 2)⁻¹ * (1 - 1 / (t : ℝ) + β ^ t / (t : ℝ)) := by
      have : 0 ≤ 1 - 1 / (t : ℝ) := by
        have : 1 / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by linarith)
        linarith
      positivity
    have hbase_le : (β ^ 2)⁻¹ * (1 - 1 / (t : ℝ) + β ^ t / (t : ℝ)) ≤
        1 - 1 / ((15 * t : ℕ) : ℝ) := by
      have hβ2_ge : 1 + 1 / (t : ℝ) ≤ β ^ 2 := by
        dsimp [β]
        have : (1 + 1 / (2 * (t : ℝ))) ^ 2 = 1 + 1 / (t : ℝ) + 1 / (4 * (t : ℝ) ^ 2) := by
          field_simp [ne_of_gt ht_r]; ring
        rw [this]
        have : (0 : ℝ) ≤ 1 / (4 * (t : ℝ) ^ 2) := by positivity
        linarith
      have h1t_pos : 0 < 1 + 1 / (t : ℝ) := by positivity
      have hinv_le : (β ^ 2)⁻¹ ≤ (1 + 1 / (t : ℝ))⁻¹ := inv_anti₀ h1t_pos hβ2_ge
      have hnum_le : 1 - 1 / (t : ℝ) + β ^ t / (t : ℝ) ≤ 1 + 3 / (4 * (t : ℝ)) := by
        have : β ^ t / (t : ℝ) ≤ (7 / 4 : ℝ) / (t : ℝ) :=
          (div_le_div_iff_of_pos_right ht_r).mpr hβt
        have hlin : 1 - 1 / (t : ℝ) + (7 / 4 : ℝ) / (t : ℝ) = 1 + 3 / (4 * (t : ℝ)) := by
          field_simp [ne_of_gt ht_r]; ring
        linarith
      have hnum_nn : 0 ≤ 1 - 1 / (t : ℝ) + β ^ t / (t : ℝ) := by
        have : 1 / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by linarith)
        have : 0 ≤ β ^ t / (t : ℝ) := by positivity
        linarith
      have hstep : (β ^ 2)⁻¹ * (1 - 1 / (t : ℝ) + β ^ t / (t : ℝ)) ≤
          (1 + 1 / (t : ℝ))⁻¹ * (1 + 3 / (4 * (t : ℝ))) :=
        mul_le_mul hinv_le hnum_le hnum_nn (by positivity)
      refine hstep.trans ?_
      push_cast
      rw [inv_mul_le_iff₀ h1t_pos]
      have hdiff : (1 + 1 / (t : ℝ)) * (1 - 1 / (15 * (t : ℝ))) - (1 + 3 / (4 * (t : ℝ))) =
          (11 * (t : ℝ) - 4) / (60 * (t : ℝ) ^ 2) := by
        field_simp [ne_of_gt ht_r]; ring
      have : (0 : ℝ) ≤ (11 * (t : ℝ) - 4) / (60 * (t : ℝ) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have h15_le1 : 1 - 1 / ((15 * t : ℕ) : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((15 * t : ℕ) : ℝ) := by positivity
      linarith
    have h15_nn : 0 ≤ 1 - 1 / ((15 * t : ℕ) : ℝ) := le_trans hbase_nn hbase_le
    calc
      (∑ f : V → Fin t, highInd u i f) / (t : ℝ) ^ m_v
          ≤ (1 - 1 / ((15 * t : ℕ) : ℝ)) ^ d :=
        hsum_le.trans (pow_le_pow_left₀ hbase_nn hbase_le d)
      _ ≤ (1 - 1 / ((15 * t : ℕ) : ℝ)) ^ ((15 * t) * B) :=
        pow_le_pow_of_le_one h15_nn h15_le1 hd_ge
      _ = ((1 - 1 / ((15 * t : ℕ) : ℝ)) ^ (15 * t)) ^ B := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ B :=
        pow_le_pow_left₀ (pow_nonneg h15_nn _) (sub_one_div_pow_le_half (15 * t) (by omega)) B
  by_contra hno_col
  push Not at hno_col
  have h1_le : ∀ f : V → Fin t,
      (1 : ℝ) ≤ ∑ u : V, ∑ i : Fin t, (lowInd u i f + highInd u i f) := by
    intro f
    obtain ⟨u₀, i₀, hfail⟩ := hno_col f
    have hnn : ∀ u i, 0 ≤ lowInd u i f + highInd u i f := fun u i => by
      dsimp [lowInd, highInd]; split_ifs <;> norm_num
    have h1_u₀ : (1 : ℝ) ≤ lowInd u₀ i₀ f + highInd u₀ i₀ f := by
      by_cases h1 : H.outDegree u₀ ≤ 2 * t * ((H.outNeighbors u₀).filter (fun w => f w = i₀)).card
      · have h2 : 2 * H.outDegree u₀ <
            t * ((H.outNeighbors u₀).filter (fun w => f w = i₀)).card := hfail h1
        dsimp [lowInd, highInd]
        have : 0 ≤ (if 2 * t * ((H.outNeighbors u₀).filter (fun w => f w = i₀)).card < H.outDegree u₀
            then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        simp only [h2, ↓reduceIte]
        linarith
      · have h1' := not_le.mp h1
        dsimp [lowInd, highInd]
        have : 0 ≤ (if 2 * H.outDegree u₀ < t * ((H.outNeighbors u₀).filter (fun w => f w = i₀)).card
            then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        simp only [h1', ↓reduceIte]
        linarith
    refine h1_u₀.trans ?_
    refine le_trans (Finset.single_le_sum (f := fun i => lowInd u₀ i f + highInd u₀ i f)
      (fun i _ => hnn u₀ i) (Finset.mem_univ i₀)) ?_
    exact Finset.single_le_sum (f := fun u => ∑ i : Fin t, (lowInd u i f + highInd u i f))
      (fun u _ => Finset.sum_nonneg (fun i _ => hnn u i)) (Finset.mem_univ u₀)
  have hsum_all : (1 : ℝ) ≤
      ∑ u : V, ∑ i : Fin t,
        ((∑ f : V → Fin t, lowInd u i f) / (t : ℝ) ^ m_v +
         (∑ f : V → Fin t, highInd u i f) / (t : ℝ) ^ m_v) := by
    have htot : (t : ℝ) ^ m_v ≤
        ∑ f : V → Fin t, ∑ u : V, ∑ i : Fin t, (lowInd u i f + highInd u i f) := by
      have hc : (∑ _f : V → Fin t, (1 : ℝ)) = (t : ℝ) ^ m_v := by
        simp [Fintype.card_fin, m_v]
      rw [← hc]
      exact Finset.sum_le_sum fun f _ => h1_le f
    have hswap :
        (∑ f : V → Fin t, ∑ u : V, ∑ i : Fin t, (lowInd u i f + highInd u i f)) =
        ∑ u : V, ∑ i : Fin t,
          ((∑ f : V → Fin t, lowInd u i f) + (∑ f : V → Fin t, highInd u i f)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    rw [hswap] at htot
    have hdiv := (div_le_div_iff_of_pos_right htv_pos).mpr htot
    rw [div_self (ne_of_gt htv_pos)] at hdiv
    refine hdiv.trans (le_of_eq ?_)
    simp only [div_eq_mul_inv, Finset.sum_mul, add_mul]
  have hub_all :
      ∑ u : V, ∑ i : Fin t,
        ((∑ f : V → Fin t, lowInd u i f) / (t : ℝ) ^ m_v +
         (∑ f : V → Fin t, highInd u i f) / (t : ℝ) ^ m_v) ≤
      ((2 * m_v * t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ B := by
    calc
      ∑ u : V, ∑ i : Fin t,
          ((∑ f : V → Fin t, lowInd u i f) / (t : ℝ) ^ m_v +
           (∑ f : V → Fin t, highInd u i f) / (t : ℝ) ^ m_v)
          ≤ ∑ _u : V, ∑ _i : Fin t, ((1 / 2 : ℝ) ^ B + (1 / 2 : ℝ) ^ B) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun i _ =>
          add_le_add (hlow_ub u i) (hhigh_ub u i)
      _ = (m_v : ℝ) * ((t : ℝ) * (2 * (1 / 2 : ℝ) ^ B)) := by
        simp [Fintype.card_fin, m_v]; ring
      _ = ((2 * m_v * t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ B := by push_cast; ring
  have hstrict : ((2 * m_v * t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ B < 1 := by
    have hlt_pow : ((2 * m_v * t : ℕ) : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast hunion
    have hprod : (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ B = 1 := by
      rw [← mul_pow]; norm_num
    calc
      ((2 * m_v * t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ B
          < (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ B :=
        mul_lt_mul_of_pos_right hlt_pow (by positivity)
      _ = 1 := hprod
  linarith

private noncomputable def degIn {n : ℕ} (D : Digraph (Fin n)) (U : Finset (Fin n)) (v : Fin n) : ℕ :=
  ((D.outNeighbors v).filter (· ∈ U)).card

private theorem outDegree_induce_eq_degIn {n : ℕ} (D : Digraph (Fin n)) (U : Finset (Fin n))
    (u : {v : Fin n // v ∈ U}) :
    (D.induce (· ∈ U)).outDegree u = degIn D U u.1 := by
  have himg : ((D.induce (· ∈ U)).outNeighbors u).image Subtype.val =
      (D.outNeighbors u.1).filter (· ∈ U) := by
    ext w
    simp only [Finset.mem_image, Digraph.mem_outNeighbors, Digraph.induce, Finset.mem_filter]
    constructor
    · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩; exact ⟨hadj, hw'⟩
    · rintro ⟨hadj, hwU⟩; exact ⟨⟨w, hwU⟩, hadj, rfl⟩
  rw [degIn, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  rfl

private theorem degIn_sdiff_add {n : ℕ} (D : Digraph (Fin n)) {U C : Finset (Fin n)}
    (hCU : C ⊆ U) (v : Fin n) :
    degIn D (U \ C) v + degIn D C v = degIn D U v := by
  let A := (D.outNeighbors v).filter (· ∈ U \ C)
  let B := (D.outNeighbors v).filter (· ∈ C)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzA).2).2 (Finset.mem_filter.mp hzB).2
  have hunion : A ∪ B = (D.outNeighbors v).filter (· ∈ U) := by
    ext z
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    have hcz : z ∈ C → z ∈ U := fun h => hCU h
    tauto
  change A.card + B.card = ((D.outNeighbors v).filter (· ∈ U)).card
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem exists_potential_cycle_step {n : ℕ} (D : Digraph (Fin n))
    (U : Finset (Fin n)) (hU_ne : U.Nonempty)
    {q B s : ℕ} (hq : 1 ≤ q) (hB : 1 ≤ B) (hs8 : 8 ≤ s)
    (hs_lb : (15 * (10 * q)) * B ≤ s)
    (hunion : 2 * U.card * (10 * q) < 2 ^ B)
    (hdeg_pos : ∀ v ∈ U, 0 < degIn D U v)
    (hΦ_lt1 : ∑ v ∈ U, ((s : ℝ) / (degIn D U v : ℝ)) ^ q < 1) :
    ∃ c : List (Fin n),
      D.IsCycle c ∧
      (∀ x ∈ c, x ∈ U) ∧
      (U \ c.toFinset).Nonempty ∧
      (∀ v ∈ U \ c.toFinset, 0 < degIn D (U \ c.toFinset) v) ∧
      (∑ v ∈ U \ c.toFinset, (((s - 7 : ℕ) : ℝ) / (degIn D (U \ c.toFinset) v : ℝ)) ^ q) ≤
        ∑ v ∈ U, ((s : ℝ) / (degIn D U v : ℝ)) ^ q := by
  let t : ℕ := 10 * q
  have ht_pos : 0 < t := by dsimp [t]; omega
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hs_gt : ∀ v ∈ U, s < degIn D U v := by
    intro v hv
    by_contra hle
    push Not at hle
    have hd_pos : (0 : ℝ) < (degIn D U v : ℝ) := by exact_mod_cast hdeg_pos v hv
    have hge1 : (1 : ℝ) ≤ (s : ℝ) / (degIn D U v : ℝ) :=
      (one_le_div hd_pos).mpr (by exact_mod_cast hle)
    have hpow_ge1 : (1 : ℝ) ≤ ((s : ℝ) / (degIn D U v : ℝ)) ^ q := one_le_pow₀ hge1
    have hle_sum : ((s : ℝ) / (degIn D U v : ℝ)) ^ q ≤
        ∑ w ∈ U, ((s : ℝ) / (degIn D U w : ℝ)) ^ q :=
      Finset.single_le_sum (f := fun w => ((s : ℝ) / (degIn D U w : ℝ)) ^ q)
        (fun _ _ => by positivity) hv
    linarith
  let H := D.induce (· ∈ U)
  have hH_card : Fintype.card {v : Fin n // v ∈ U} = U.card := Fintype.card_coe U
  have hH_deg : ∀ u : {v : Fin n // v ∈ U}, (15 * t) * B ≤ H.outDegree u := by
    intro u
    rw [outDegree_induce_eq_degIn]
    exact le_trans hs_lb (le_of_lt (hs_gt u.1 u.2))
  have hH_union : 2 * Fintype.card {v : Fin n // v ∈ U} * t < 2 ^ B := by
    rwa [hH_card]
  obtain ⟨col, hcol⟩ := exists_good_uniform_coloring H hq hH_deg hH_union
  let colSet : Fin t → Finset (Fin n) := fun i =>
    (U.attach.filter (fun u => col u = i)).image Subtype.val
  have hmem_colSet : ∀ (v : Fin n) (i : Fin t),
      v ∈ colSet i ↔ ∃ hv : v ∈ U, col ⟨v, hv⟩ = i := by
    intro v i
    simp only [colSet, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨w, hw, hcol_w, rfl⟩; exact ⟨hw, hcol_w⟩
    · rintro ⟨hv, hcol_v⟩; exact ⟨v, hv, hcol_v, rfl⟩
  have hcolSet_sub : ∀ i : Fin t, colSet i ⊆ U := by
    intro i v hv
    obtain ⟨hvU, _⟩ := (hmem_colSet v i).mp hv
    exact hvU
  have hdeg_colSet : ∀ (u : {v : Fin n // v ∈ U}) (i : Fin t),
      ((H.outNeighbors u).filter (fun w => col w = i)).card = degIn D (colSet i) u.1 := by
    intro u i
    have himg : ((H.outNeighbors u).filter (fun w => col w = i)).image Subtype.val =
        (D.outNeighbors u.1).filter (· ∈ colSet i) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Digraph.mem_outNeighbors, H, Digraph.induce,
        hmem_colSet]
      constructor
      · rintro ⟨⟨w', hw'⟩, ⟨hadj, hcol_w⟩, rfl⟩; exact ⟨hadj, hw', hcol_w⟩
      · rintro ⟨hadj, hw', hcol_w⟩; exact ⟨⟨w, hw'⟩, ⟨hadj, hcol_w⟩, rfl⟩
    rw [degIn, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcol_bounds : ∀ v ∈ U, ∀ i : Fin t,
      degIn D U v ≤ 2 * t * degIn D (colSet i) v ∧
      t * degIn D (colSet i) v ≤ 2 * degIn D U v := by
    intro v hv i
    have hb := hcol ⟨v, hv⟩ i
    rwa [outDegree_induce_eq_degIn, hdeg_colSet] at hb
  let δ_part : ℕ := (s + 2 * t - 1) / (2 * t)
  have h2t_le_s : 2 * t ≤ s := by
    have hs_lb' : (15 * t) * B ≤ s := hs_lb
    have : 2 * t ≤ (15 * t) * 1 := by omega
    have : (15 * t) * 1 ≤ (15 * t) * B := Nat.mul_le_mul_left _ hB
    omega
  have hδ_pos : 1 ≤ δ_part := by
    have : 2 * t ≤ s + 2 * t - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr (by omega)
  have hs_le_δ : s ≤ δ_part * (2 * t) := ceil_div_mul_ge s (2 * t) (by omega)
  have hex_dist_i : ∀ i : Fin t,
      ∃ (cycles_i : Finset (Finset (Fin n))) (p_i : Finset (Fin n) → ℝ),
        (∀ C ∈ cycles_i, C ⊆ colSet i ∧ ∃ c : List (Fin n), D.IsCycle c ∧ c.toFinset = C) ∧
        (∀ C ∈ cycles_i, 0 ≤ p_i C) ∧
        (∑ C ∈ cycles_i, p_i C = 1) ∧
        (∀ w : Fin n,
          (∑ C ∈ cycles_i, if w ∈ C then p_i C else 0) ≤
            if w ∈ colSet i then 2 / (δ_part : ℝ) else 0) := by
    intro i
    obtain ⟨v₀, hv₀U⟩ := hU_ne
    have h_v0_deg : 0 < degIn D (colSet i) v₀ := by
      have h1 := (hcol_bounds v₀ hv₀U i).1
      have h2 := hs_gt v₀ hv₀U
      by_contra h0
      have : degIn D (colSet i) v₀ = 0 := by omega
      rw [this, mul_zero] at h1
      omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp h_v0_deg
    have hw₀_cs : w₀ ∈ colSet i := (Finset.mem_filter.mp hw₀).2
    have : Nonempty {v : Fin n // v ∈ colSet i} := ⟨⟨w₀, hw₀_cs⟩⟩
    let D_i := D.induce (· ∈ colSet i)
    have hDi_deg : ∀ z : {v : Fin n // v ∈ colSet i}, δ_part ≤ D_i.outDegree z := by
      intro z
      rw [outDegree_induce_eq_degIn]
      have hzU : z.1 ∈ U := hcolSet_sub i z.2
      have h1 : s < degIn D U z.1 := hs_gt z.1 hzU
      have h2 : degIn D U z.1 ≤ 2 * t * degIn D (colSet i) z.1 := (hcol_bounds z.1 hzU i).1
      have hlt_mul : s + 2 * t - 1 < (degIn D (colSet i) z.1 + 1) * (2 * t) := by
        have hX : (degIn D (colSet i) z.1 + 1) * (2 * t) =
            2 * t * degIn D (colSet i) z.1 + 2 * t := by ring
        rw [hX]; omega
      have hdiv_lt : δ_part < degIn D (colSet i) z.1 + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * t)).mpr hlt_mul
      omega
    obtain ⟨cyc_sub, p_sub, hcyc_sub, hp_nn, hp_sum, hp_inc⟩ :=
      exists_cycle_distribution_le_two_div D_i hδ_pos hDi_deg
    let liftSet : Finset {v : Fin n // v ∈ colSet i} → Finset (Fin n) :=
      fun C' => C'.image Subtype.val
    have hlift_inj : ∀ A B : Finset {v : Fin n // v ∈ colSet i},
        liftSet A = liftSet B → A = B := by
      intro A B hab
      ext x
      have hx := Finset.ext_iff.mp hab x.1
      simpa [liftSet, x.2] using hx
    let cycles_i : Finset (Finset (Fin n)) := cyc_sub.image liftSet
    let p_i : Finset (Fin n) → ℝ := fun C =>
      if h : ∃ C' ∈ cyc_sub, liftSet C' = C then p_sub (Classical.choose h) else 0
    have hp_i_lift : ∀ C' ∈ cyc_sub, p_i (liftSet C') = p_sub C' := by
      intro C' hC'
      have hex : ∃ C'' ∈ cyc_sub, liftSet C'' = liftSet C' := ⟨C', hC', rfl⟩
      simp only [p_i, hex, ↓reduceDIte]
      exact congrArg p_sub (hlift_inj _ _ (Classical.choose_spec hex).2)
    refine ⟨cycles_i, p_i, ?_, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
      refine ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
        exact u.2
      · obtain ⟨c', hc'_cyc, hc'_tf⟩ := hcyc_sub C' hC'
        refine ⟨c'.map Subtype.val,
          hc'_cyc.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h), ?_⟩
        rw [← hc'_tf]
        ext z; simp [liftSet]
    · intro C hC
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
      rw [hp_i_lift C' hC']
      exact hp_nn C' hC'
    · rw [Finset.sum_image (fun A _ B _ h => hlift_inj A B h)]
      rw [← hp_sum]
      exact Finset.sum_congr rfl fun C' hC' => hp_i_lift C' hC'
    · intro w
      by_cases hw_cs : w ∈ colSet i
      · simp only [hw_cs, ↓reduceIte]
        rw [Finset.sum_image (fun A _ B _ h => hlift_inj A B h)]
        have heq_w : (∑ C' ∈ cyc_sub, if w ∈ liftSet C' then p_i (liftSet C') else 0) =
            ∑ C' ∈ cyc_sub, if (⟨w, hw_cs⟩ : {v : Fin n // v ∈ colSet i}) ∈ C' then p_sub C' else 0 := by
          refine Finset.sum_congr rfl fun C' hC' => ?_
          rw [hp_i_lift C' hC']
          have hiff : w ∈ liftSet C' ↔ (⟨w, hw_cs⟩ : {v : Fin n // v ∈ colSet i}) ∈ C' := by
            simp [liftSet, hw_cs]
          simp [hiff]
        rw [heq_w]
        exact hp_inc ⟨w, hw_cs⟩
      · simp only [hw_cs, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun C hC => ?_)
        obtain ⟨C', _, rfl⟩ := Finset.mem_image.mp hC
        have hnot : w ∉ liftSet C' := by
          intro hw_in
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw_in
          exact hw_cs u.2
        simp [hnot]
  let cyclesOf : Fin t → Finset (Finset (Fin n)) := fun i => (hex_dist_i i).choose
  let pOf : Fin t → Finset (Fin n) → ℝ := fun i => (hex_dist_i i).choose_spec.choose
  have hdist_spec : ∀ i : Fin t,
      (∀ C ∈ cyclesOf i, C ⊆ colSet i ∧ ∃ c : List (Fin n), D.IsCycle c ∧ c.toFinset = C) ∧
      (∀ C ∈ cyclesOf i, 0 ≤ pOf i C) ∧
      (∑ C ∈ cyclesOf i, pOf i C = 1) ∧
      (∀ w : Fin n,
        (∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0) ≤
          if w ∈ colSet i then 2 / (δ_part : ℝ) else 0) :=
    fun i => (hex_dist_i i).choose_spec.choose_spec
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hδ_r_pos : (0 : ℝ) < (δ_part : ℝ) := by exact_mod_cast (by omega : 0 < δ_part)
  have hinc_mix : ∀ w ∈ U,
      (1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0) ≤
        4 / (s : ℝ) := by
    intro w hwU
    let i_w : Fin t := col ⟨w, hwU⟩
    have hsum_i :
        (∑ i : Fin t, ∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0) ≤
          2 / (δ_part : ℝ) := by
      calc
        (∑ i : Fin t, ∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0)
            ≤ ∑ i : Fin t, (if w ∈ colSet i then 2 / (δ_part : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => (hdist_spec i).2.2.2 w
        _ = ∑ i : Fin t, (if i = i_w then 2 / (δ_part : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : w ∈ colSet i ↔ i = i_w := by
            rw [hmem_colSet]
            constructor
            · rintro ⟨_, hc⟩; exact hc.symm
            · rintro rfl; exact ⟨hwU, rfl⟩
          simp [hiff]
        _ = 2 / (δ_part : ℝ) := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum_i (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
    refine hmul.trans ?_
    have hs_le_r : (s : ℝ) ≤ (δ_part : ℝ) * (2 * (t : ℝ)) := by exact_mod_cast hs_le_δ
    rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ (mul_pos hδ_r_pos ht_r) hs_r_pos]
    nlinarith
  have hcycle_step_props : ∀ (i : Fin t), ∀ C ∈ cyclesOf i,
      (U \ C).Nonempty ∧
      (∀ v ∈ U, 5 * q * degIn D C v ≤ degIn D U v ∧ 0 < degIn D (U \ C) v) := by
    intro i C hC
    have hC_cs : C ⊆ colSet i := ((hdist_spec i).1 C hC).1
    have hC_U : C ⊆ U := hC_cs.trans (hcolSet_sub i)
    have hv_props : ∀ v ∈ U, 5 * q * degIn D C v ≤ degIn D U v ∧ 0 < degIn D (U \ C) v := by
      intro v hvU
      have hle_cs : degIn D C v ≤ degIn D (colSet i) v :=
        Finset.card_le_card fun z hz => by
          have := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨this.1, hC_cs this.2⟩
      have h2 := (hcol_bounds v hvU i).2
      have h5q : 5 * q * degIn D C v ≤ degIn D U v := by
        dsimp [t] at h2
        nlinarith
      have hadd := degIn_sdiff_add D hC_U v
      have hd_pos := hdeg_pos v hvU
      have hlt_C : degIn D C v < degIn D U v := by nlinarith
      exact ⟨h5q, by omega⟩
    obtain ⟨v₀, hv₀U⟩ := hU_ne
    have hpos_v0 : 0 < degIn D (U \ C) v₀ := (hv_props v₀ hv₀U).2
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos_v0
    exact ⟨⟨z₀, (Finset.mem_filter.mp hz₀).2⟩, hv_props⟩
  let Φ : ℝ := ∑ v ∈ U, ((s : ℝ) / (degIn D U v : ℝ)) ^ q
  let Φ_next : Finset (Fin n) → ℝ := fun C =>
    ∑ v ∈ U \ C, (((s - 7 : ℕ) : ℝ) / (degIn D (U \ C) v : ℝ)) ^ q
  have havg_Φ :
      (1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * Φ_next C) ≤ Φ := by
    let x_of : Fin n → Finset (Fin n) → ℝ := fun v C =>
      (degIn D C v : ℝ) / (degIn D U v : ℝ)
    have hΦ_next_ub : ∀ (i : Fin t), ∀ C ∈ cyclesOf i,
        Φ_next C ≤
          ∑ v ∈ U,
            ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
              ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
                (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C)) := by
      intro i C hC
      have hC_U : C ⊆ U := ((hdist_spec i).1 C hC).1.trans (hcolSet_sub i)
      have hv_p := (hcycle_step_props i C hC).2
      calc
        Φ_next C
            ≤ ∑ v ∈ U, (((s - 7 : ℕ) : ℝ) / (degIn D (U \ C) v : ℝ)) ^ q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
          intro v hvU _
          have hd_pos : (0 : ℝ) < (degIn D (U \ C) v : ℝ) := by
            exact_mod_cast (hv_p v hvU).2
          positivity
        _ ≤ ∑ v ∈ U,
              ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
                ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
                  (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C)) := by
          refine Finset.sum_le_sum fun v hvU => ?_
          obtain ⟨h5q_nat, hrem_pos⟩ := hv_p v hvU
          have hdU_pos : (0 : ℝ) < (degIn D U v : ℝ) := by exact_mod_cast hdeg_pos v hvU
          have hdrem_pos : (0 : ℝ) < (degIn D (U \ C) v : ℝ) := by exact_mod_cast hrem_pos
          have hadd_r : (degIn D (U \ C) v : ℝ) + (degIn D C v : ℝ) = (degIn D U v : ℝ) := by
            exact_mod_cast degIn_sdiff_add D hC_U v
          have h1mx : (degIn D (U \ C) v : ℝ) = (degIn D U v : ℝ) * (1 - x_of v C) := by
            dsimp [x_of]; field_simp [ne_of_gt hdU_pos]; linarith
          have hx0 : 0 ≤ x_of v C := by dsimp [x_of]; positivity
          have hx_ub : (5 : ℝ) * (q : ℝ) * x_of v C ≤ 1 := by
            dsimp [x_of]
            rw [mul_div_assoc', div_le_one hdU_pos]
            exact_mod_cast h5q_nat
          have hlin := inv_one_sub_pow_le_linear hq hx0 hx_ub
          have hfac :
              (((s - 7 : ℕ) : ℝ) / (degIn D (U \ C) v : ℝ)) ^ q =
                ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
                  ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q * ((1 - x_of v C)⁻¹) ^ q) := by
            rw [h1mx, ← mul_pow, ← mul_pow]
            refine congrArg (· ^ q) ?_
            have h1mx_ne : 1 - x_of v C ≠ 0 := by
              intro hz; rw [hz, mul_zero] at h1mx; linarith
            field_simp [ne_of_gt hdU_pos, ne_of_gt hs_r_pos, h1mx_ne]
          rw [hfac]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hlin (by positivity)
    have hstep1 :
        (1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * Φ_next C) ≤
        ∑ v ∈ U,
          ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
            ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
              ((1 / (t : ℝ)) * ∑ i : Fin t, ∑ C ∈ cyclesOf i,
                pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C))) := by
      have h1 :
          (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * Φ_next C) ≤
          ∑ i : Fin t, ∑ C ∈ cyclesOf i,
            ∑ v ∈ U,
              ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
                ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
                  (pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun C hC => ?_
        have hp0 : 0 ≤ pOf i C := (hdist_spec i).2.1 C hC
        calc
          pOf i C * Φ_next C
              ≤ pOf i C * ∑ v ∈ U,
                  ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
                    ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
                      (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C)) :=
            mul_le_mul_of_nonneg_left (hΦ_next_ub i C hC) hp0
          _ = ∑ v ∈ U,
                ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
                  ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
                    (pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C))) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
      refine hmul.trans (le_of_eq ?_)
      have hswap_outer :
          (∑ i : Fin t, ∑ C ∈ cyclesOf i,
            ∑ v ∈ U,
              ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
                ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
                  (pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C)))) =
          ∑ v ∈ U, ∑ i : Fin t, ∑ C ∈ cyclesOf i,
            ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
              ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
                (pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C))) := by
        calc
          _ = ∑ i : Fin t, ∑ v ∈ U, ∑ C ∈ cyclesOf i,
                ((s : ℝ) / (degIn D U v : ℝ)) ^ q *
                  ((((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
                    (pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap_outer, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [← Finset.mul_sum]
      ring
    refine hstep1.trans ?_
    refine Finset.sum_le_sum fun v hvU => ?_
    have hdU_pos : (0 : ℝ) < (degIn D U v : ℝ) := by exact_mod_cast hdeg_pos v hvU
    have havg_x :
        (1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * x_of v C) ≤
          4 / (s : ℝ) := by
      let Nv := (D.outNeighbors v).filter (· ∈ U)
      have hNv_card : (Nv.card : ℝ) = (degIn D U v : ℝ) := rfl
      have hdegC_eq : ∀ (i : Fin t), ∀ C ∈ cyclesOf i,
          (degIn D C v : ℝ) = ∑ w ∈ Nv, (if w ∈ C then (1 : ℝ) else 0) := by
        intro i C hC
        have hC_U : C ⊆ U := ((hdist_spec i).1 C hC).1.trans (hcolSet_sub i)
        rw [← Finset.sum_filter]
        have hflt : Nv.filter (· ∈ C) = (D.outNeighbors v).filter (· ∈ C) := by
          ext w
          simp only [Nv, Finset.mem_filter]
          have : w ∈ C → w ∈ U := fun h => hC_U h
          tauto
        rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      have hsum_x :
          (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * x_of v C) =
          (∑ w ∈ Nv, ∑ i : Fin t, ∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0) /
            (degIn D U v : ℝ) := by
        have h1 :
            (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * (degIn D C v : ℝ)) =
            ∑ w ∈ Nv, ∑ i : Fin t, ∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0 := by
          calc
            (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * (degIn D C v : ℝ))
                = ∑ i : Fin t, ∑ C ∈ cyclesOf i,
                    ∑ w ∈ Nv, (if w ∈ C then pOf i C else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun C hC => ?_
              rw [hdegC_eq i C hC, Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
            _ = ∑ i : Fin t, ∑ w ∈ Nv, ∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ w ∈ Nv, ∑ i : Fin t, ∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0 :=
              Finset.sum_comm
        dsimp [x_of]
        simp only [div_eq_mul_inv, ← mul_assoc]
        rw [← h1]
        simp only [Finset.sum_mul]
      rw [hsum_x, mul_div_assoc', Finset.mul_sum]
      have hw_le :
          (∑ w ∈ Nv, (1 / (t : ℝ)) *
            ∑ i : Fin t, ∑ C ∈ cyclesOf i, if w ∈ C then pOf i C else 0) ≤
          (degIn D U v : ℝ) * (4 / (s : ℝ)) := by
        calc
          _ ≤ ∑ _w ∈ Nv, (4 / (s : ℝ)) :=
            Finset.sum_le_sum fun w hw => hinc_mix w (Finset.mem_filter.mp hw).2
          _ = (degIn D U v : ℝ) * (4 / (s : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hNv_card]
      exact (div_le_iff₀ hdU_pos).mpr (by linarith)
    have hsum_p1 : (1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C) = 1 := by
      have : (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C) = (t : ℝ) := by
        have hc : ∀ i ∈ (Finset.univ : Finset (Fin t)), (∑ C ∈ cyclesOf i, pOf i C) = 1 :=
          fun i _ => (hdist_spec i).2.2.1
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      rw [this, one_div, inv_mul_cancel₀ (ne_of_gt ht_r)]
    have hinner_le :
        (1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i,
          pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C)) ≤
        1 + (25 / 4 : ℝ) * (q : ℝ) / (s : ℝ) := by
      have hlin_split :
          (1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i,
            pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C)) =
          (1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C) +
          ((25 / 16 : ℝ) * (q : ℝ)) *
            ((1 / (t : ℝ)) * (∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * x_of v C)) := by
        have : ∀ i : Fin t,
            (∑ C ∈ cyclesOf i, pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C)) =
            (∑ C ∈ cyclesOf i, pOf i C) +
              ((25 / 16 : ℝ) * (q : ℝ)) * (∑ C ∈ cyclesOf i, pOf i C * x_of v C) := by
          intro i
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hlin_split, hsum_p1]
      have hmul := mul_le_mul_of_nonneg_left havg_x (by positivity : (0 : ℝ) ≤ (25 / 16 : ℝ) * (q : ℝ))
      linarith [show ((25 / 16 : ℝ) * (q : ℝ)) * (4 / (s : ℝ)) = (25 / 4 : ℝ) * (q : ℝ) / (s : ℝ) by ring]
    have hprod_le1 :
        (((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q * (1 + (25 / 4 : ℝ) * (q : ℝ) / (s : ℝ)) ≤ 1 := by
      have hs7_pos : (0 : ℝ) < ((s - 7 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 7)
      have hs7_eq : ((s - 7 : ℕ) : ℝ) = (s : ℝ) - 7 := Nat.cast_sub (by omega : 7 ≤ s)
      have hbern := one_add_mul_le_pow (x := 7 / ((s - 7 : ℕ) : ℝ)) (by positivity) q
      have h1add : 1 + 7 / ((s - 7 : ℕ) : ℝ) = (s : ℝ) / ((s - 7 : ℕ) : ℝ) := by
        apply (mul_right_inj' (ne_of_gt hs7_pos)).mp
        rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hs7_pos),
            mul_div_cancel₀ _ (ne_of_gt hs7_pos), hs7_eq]
        ring
      rw [h1add] at hbern
      have h25_le : 1 + (25 / 4 : ℝ) * (q : ℝ) / (s : ℝ) ≤
          1 + (q : ℝ) * (7 / ((s - 7 : ℕ) : ℝ)) := by
        have h1 : (25 / 4 : ℝ) * (q : ℝ) / (s : ℝ) ≤ 7 * (q : ℝ) / (s : ℝ) := by
          have : (25 / 4 : ℝ) * (q : ℝ) ≤ 7 * (q : ℝ) := by linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
          exact (div_le_div_iff_of_pos_right hs_r_pos).mpr this
        have h2 : 7 * (q : ℝ) / (s : ℝ) ≤ 7 * (q : ℝ) / ((s - 7 : ℕ) : ℝ) := by
          have hnum_nn : 0 ≤ 7 * (q : ℝ) := by positivity
          have hle_den : ((s - 7 : ℕ) : ℝ) ≤ (s : ℝ) := by rw [hs7_eq]; linarith
          exact div_le_div_of_nonneg_left hnum_nn hs7_pos hle_den
        linarith [show (q : ℝ) * (7 / ((s - 7 : ℕ) : ℝ)) = 7 * (q : ℝ) / ((s - 7 : ℕ) : ℝ) by ring]
      have hchain : 1 + (25 / 4 : ℝ) * (q : ℝ) / (s : ℝ) ≤
          ((s : ℝ) / ((s - 7 : ℕ) : ℝ)) ^ q := h25_le.trans hbern
      have hmul := mul_le_mul_of_nonneg_left hchain
        (by positivity : (0 : ℝ) ≤ (((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q)
      have hcancel : (((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q * ((s : ℝ) / ((s - 7 : ℕ) : ℝ)) ^ q = 1 := by
        rw [← mul_pow]
        have : (((s - 7 : ℕ) : ℝ) / (s : ℝ)) * ((s : ℝ) / ((s - 7 : ℕ) : ℝ)) = 1 := by
          field_simp [ne_of_gt hs_r_pos, ne_of_gt hs7_pos]
        rw [this, one_pow]
      rwa [hcancel] at hmul
    have hfactor_le1 :
        (((s - 7 : ℕ) : ℝ) / (s : ℝ)) ^ q *
          ((1 / (t : ℝ)) * ∑ i : Fin t, ∑ C ∈ cyclesOf i,
            pOf i C * (1 + (25 / 16 : ℝ) * (q : ℝ) * x_of v C)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hinner_le (by positivity)).trans hprod_le1
    exact mul_le_of_le_one_right (by positivity) hfactor_le1
  have hex_good_C : ∃ (i : Fin t), ∃ C ∈ cyclesOf i, Φ_next C ≤ Φ := by
    by_contra hall_gt
    push Not at hall_gt
    let i₀ : Fin t := ⟨0, ht_pos⟩
    have hex_pos_p : ∃ C₀ ∈ cyclesOf i₀, 0 < pOf i₀ C₀ := by
      by_contra hnop
      push Not at hnop
      have hle0 : (∑ C ∈ cyclesOf i₀, pOf i₀ C) ≤ 0 :=
        Finset.sum_nonpos fun C hC => hnop C hC
      linarith [(hdist_spec i₀).2.2.1]
    obtain ⟨C₀, hC₀_mem, hpC₀_pos⟩ := hex_pos_p
    have hsum_i₀_gt : Φ < ∑ C ∈ cyclesOf i₀, pOf i₀ C * Φ_next C := by
      have hlhs : Φ = ∑ C ∈ cyclesOf i₀, pOf i₀ C * Φ := by
        rw [← Finset.sum_mul, (hdist_spec i₀).2.2.1, one_mul]
      rw [hlhs, ← Finset.add_sum_erase _ _ hC₀_mem,
        ← Finset.add_sum_erase _ (fun C => pOf i₀ C * Φ_next C) hC₀_mem]
      have hstrict0 : pOf i₀ C₀ * Φ < pOf i₀ C₀ * Φ_next C₀ :=
        mul_lt_mul_of_pos_left (hall_gt i₀ C₀ hC₀_mem) hpC₀_pos
      have hrest_le :
          (∑ C ∈ (cyclesOf i₀).erase C₀, pOf i₀ C * Φ) ≤
          ∑ C ∈ (cyclesOf i₀).erase C₀, pOf i₀ C * Φ_next C :=
        Finset.sum_le_sum fun C hC =>
          mul_le_mul_of_nonneg_left (le_of_lt (hall_gt i₀ C (Finset.mem_of_mem_erase hC)))
            ((hdist_spec i₀).2.1 C (Finset.mem_of_mem_erase hC))
      linarith
    have hall_i_ge : ∀ i : Fin t, Φ ≤ ∑ C ∈ cyclesOf i, pOf i C * Φ_next C := by
      intro i
      have hlhs : Φ = ∑ C ∈ cyclesOf i, pOf i C * Φ := by
        rw [← Finset.sum_mul, (hdist_spec i).2.2.1, one_mul]
      rw [hlhs]
      exact Finset.sum_le_sum fun C hC =>
        mul_le_mul_of_nonneg_left (le_of_lt (hall_gt i C hC)) ((hdist_spec i).2.1 C hC)
    have htot_gt : (t : ℝ) * Φ < ∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * Φ_next C := by
      have hlhs : (t : ℝ) * Φ = ∑ _i : Fin t, Φ := by
        simp [Fintype.card_fin]
      rw [hlhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ (fun i => ∑ C ∈ cyclesOf i, pOf i C * Φ_next C) (Finset.mem_univ i₀)]
      have hrest := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t)).erase i₀)
        (fun i _ => hall_i_ge i)
      linarith
    have hdiv_gt : Φ < (1 / (t : ℝ)) * ∑ i : Fin t, ∑ C ∈ cyclesOf i, pOf i C * Φ_next C := by
      have := (lt_div_iff₀' ht_r).mpr htot_gt
      simpa [one_div, inv_mul_eq_div] using this
    linarith
  obtain ⟨i₀, C₀, hC₀_mem, hΦ_le⟩ := hex_good_C
  obtain ⟨hC₀_cs, c₀, hc₀_cyc, hc₀_tf⟩ := (hdist_spec i₀).1 C₀ hC₀_mem
  have hC₀_U : C₀ ⊆ U := hC₀_cs.trans (hcolSet_sub i₀)
  obtain ⟨hne_rem, hv_rem⟩ := hcycle_step_props i₀ C₀ hC₀_mem
  refine ⟨c₀, hc₀_cyc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hC₀_U (hc₀_tf ▸ List.mem_toFinset.mpr hx)
  · rwa [hc₀_tf]
  · intro v hv
    rw [hc₀_tf] at hv ⊢
    exact (hv_rem v (Finset.mem_sdiff.mp hv).1).2
  · rwa [hc₀_tf]

/-- Closed-form symbolic induction step for all `k ≥ 2^19 = 524288`: if
`ValidOutDegreeThreshold k' (13 * k')` holds for every `1 ≤ k' < k`, then
`ValidOutDegreeThreshold k (13 * k)` holds. -/
theorem validOutDegreeThreshold_thirteen_mul_of_ge_two_pow_nineteen {k : ℕ}
    (hk_large : 524288 ≤ k)
    (hih : ∀ k' : ℕ, 1 ≤ k' → k' < k → ValidOutDegreeThreshold k' (13 * k')) :
    ValidOutDegreeThreshold k (13 * k) := by
  by_contra hnot
  have hk2 : 2 ≤ k := by omega
  have hr_ge : 2 * k - 1 ≤ 13 * k := by omega
  obtain ⟨n, D, _hn_low, hn_high, hreg, hno⟩ :=
    exists_minCounterexample_bounds_unconditional hk2 hr_ge hnot
  obtain ⟨L, _hL1, hk_lo, hk_hi⟩ : ∃ L : ℕ, 1 ≤ L ∧ 2 ^ (L - 1) ≤ k ∧ k < 2 ^ L :=
    ⟨twoPowIdx k, twoPowIdx_spec k (by omega)⟩
  have hL20 : 20 ≤ L := by
    by_contra hlt20
    have hle19 : L ≤ 19 := by omega
    have hpow_le : 2 ^ L ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) hle19
    have h219 : 2 ^ 19 = 524288 := by decide
    omega
  obtain ⟨ht_lt_2L, h15_le_2L1⟩ := poly_le_two_pow_large L hL20
  let q : ℕ := 2 * (3 * L + 8)
  let t : ℕ := 10 * q
  let B : ℕ := 4 * L + 9
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have ht_eq : t = 60 * L + 160 := by dsimp [t, q]; omega
  have hn_lt_pow : n < 2 ^ (3 * L + 8) := by
    have h1a : (13 * k + 1) ^ 2 < 256 * k ^ 2 := by nlinarith
    have h1 : (k - 1) * (13 * k + 1) ^ 2 < 256 * k ^ 3 := by
      calc
        (k - 1) * (13 * k + 1) ^ 2 ≤ k * (13 * k + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.sub_le k 1)
        _ < k * (256 * k ^ 2) := Nat.mul_lt_mul_of_pos_left h1a (by omega)
        _ = 256 * k ^ 3 := by ring
    have h2 : k ^ 3 < (2 ^ L) ^ 3 := Nat.pow_lt_pow_left hk_hi (by decide : 3 ≠ 0)
    have h3 : 256 * (2 ^ L) ^ 3 = 2 ^ (3 * L + 8) := by
      calc
        256 * (2 ^ L) ^ 3 = 2 ^ 8 * 2 ^ (L * 3) := by rw [← pow_mul]; norm_num
        _ = 2 ^ (3 * L + 8) := by rw [← pow_add, show 8 + L * 3 = 3 * L + 8 by omega]
    calc
      n ≤ (k - 1) * (13 * k + 1) ^ 2 := hn_high
      _ < 256 * k ^ 3 := h1
      _ < 256 * (2 ^ L) ^ 3 := Nat.mul_lt_mul_of_pos_left h2 (by decide)
      _ = 2 ^ (3 * L + 8) := h3
  have hΦ₀_lt1 :
      ∑ v ∈ (Finset.univ : Finset (Fin n)),
        (((9 * k : ℕ) : ℝ) / (degIn D Finset.univ v : ℝ)) ^ q < 1 := by
    have hdeg_univ : ∀ v : Fin n, degIn D Finset.univ v = 13 * k := by
      intro v
      have : (D.outNeighbors v).filter (· ∈ (Finset.univ : Finset (Fin n))) = D.outNeighbors v := by
        ext u; simp
      rw [degIn, this]
      exact hreg v
    have hratio : ∀ v : Fin n,
        (((9 * k : ℕ) : ℝ) / (degIn D Finset.univ v : ℝ)) = (9 : ℝ) / 13 := by
      intro v
      rw [hdeg_univ v]
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      push_cast
      field_simp [hk_ne]
    simp only [hratio, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow_le : ((9 : ℝ) / 13) ^ q ≤ (1 / 2 : ℝ) ^ (3 * L + 8) := by
      dsimp [q]
      rw [pow_mul]
      have hsq : ((9 : ℝ) / 13) ^ 2 ≤ (1 / 2 : ℝ) := by norm_num
      exact pow_le_pow_left₀ (by positivity) hsq (3 * L + 8)
    have hn_lt_r : (n : ℝ) < (2 : ℝ) ^ (3 * L + 8) := by exact_mod_cast hn_lt_pow
    calc
      (n : ℝ) * ((9 : ℝ) / 13) ^ q
          ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (3 * L + 8) :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg n)
      _ < (2 : ℝ) ^ (3 * L + 8) * (1 / 2 : ℝ) ^ (3 * L + 8) :=
        mul_lt_mul_of_pos_right hn_lt_r (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  let m : ℕ := (2 * k + 2) / 3
  have hm_bounds : 2 * k ≤ 3 * m ∧ 3 * m ≤ 2 * k + 2 ∧ m < k := by omega
  have h4k_lt_sm : 4 * k < 9 * k - 7 * m := by omega
  have h2L1_le_4k : 2 ^ (L + 1) ≤ 4 * k := by
    have h4 : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
      have : L + 1 = (L - 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [h4]
    exact Nat.mul_le_mul_left 4 hk_lo
  have hseq : ∀ j : ℕ, j ≤ m →
      ∃ (U_j : Finset (Fin n)) (cs_j : List (List (Fin n))),
        cs_j.length = j ∧
        (∀ c ∈ cs_j, D.IsCycle c) ∧
        cs_j.Pairwise List.Disjoint ∧
        (∀ c ∈ cs_j, ∀ x ∈ c, x ∉ U_j) ∧
        U_j.Nonempty ∧
        (∀ v ∈ U_j, 0 < degIn D U_j v) ∧
        (∑ v ∈ U_j, (((9 * k - 7 * j : ℕ) : ℝ) / (degIn D U_j v : ℝ)) ^ q) < 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      have hn_pos : 0 < n := by
        have : 1 ≤ n := by omega
        omega
      refine ⟨Finset.univ, [], rfl,
        fun _ h => False.elim (List.not_mem_nil h),
        List.Pairwise.nil,
        fun _ h => False.elim (List.not_mem_nil h),
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩,
        fun v _ => ?_, ?_⟩
      · have : (D.outNeighbors v).filter (· ∈ (Finset.univ : Finset (Fin n))) = D.outNeighbors v := by
          ext u; simp
        rw [degIn, this]
        change 0 < D.outDegree v
        rw [hreg v]; omega
      · simpa using hΦ₀_lt1
    | succ j ih =>
      intro hj_succ
      obtain ⟨U_j, cs_j, hlen, hcyc, hpw, hdisj_U, hU_ne, hdeg_pos, hΦ_j⟩ :=
        ih (by omega)
      let s_j : ℕ := 9 * k - 7 * j
      have hs_j_gt_4k : 4 * k < s_j := by dsimp [s_j]; omega
      have hs_j_8 : 8 ≤ s_j := by omega
      have hs_j_lb : (15 * (10 * q)) * B ≤ s_j := by
        have h1 : (15 * (10 * q)) * B = 15 * (60 * L + 160) * (4 * L + 9) := by
          dsimp [q, B]; ring
        rw [h1]
        exact le_trans h15_le_2L1 (le_trans h2L1_le_4k (le_of_lt hs_j_gt_4k))
      have hunion_j : 2 * U_j.card * (10 * q) < 2 ^ B := by
        have hcard_le : U_j.card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ U_j
        have hcard_lt : 2 * U_j.card < 2 * 2 ^ (3 * L + 8) :=
          Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hcard_le hn_lt_pow) (by decide)
        have ht_lt : 10 * q < 2 ^ L := by
          rw [show 10 * q = 60 * L + 160 by dsimp [q]; omega]
          exact ht_lt_2L
        have hle1 : (2 * U_j.card) * (10 * q) ≤ (2 * 2 ^ (3 * L + 8)) * (10 * q) :=
          Nat.mul_le_mul_right _ (le_of_lt hcard_lt)
        have hlt2 : (2 * 2 ^ (3 * L + 8)) * (10 * q) < (2 * 2 ^ (3 * L + 8)) * 2 ^ L :=
          Nat.mul_lt_mul_of_pos_left ht_lt (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
        have heqB : (2 * 2 ^ (3 * L + 8)) * 2 ^ L = 2 ^ B := by
          dsimp [B]
          have h2a : 2 * 2 ^ (3 * L + 8) = 2 ^ (3 * L + 9) := by
            calc
              2 * 2 ^ (3 * L + 8) = 2 ^ (3 * L + 8) * 2 := mul_comm _ _
              _ = 2 ^ ((3 * L + 8) + 1) := (pow_succ 2 (3 * L + 8)).symm
              _ = 2 ^ (3 * L + 9) := rfl
          rw [h2a, ← pow_add, show (3 * L + 9) + L = 4 * L + 9 by omega]
        rw [← heqB]
        exact lt_of_le_of_lt hle1 hlt2
      obtain ⟨c_new, hc_new_cyc, hc_in_U, hU'_ne, hdeg'_pos, hΦ'_le⟩ :=
        exists_potential_cycle_step D U_j hU_ne hq1 hB1 hs_j_8 hs_j_lb hunion_j hdeg_pos hΦ_j
      have hs_next_eq : s_j - 7 = 9 * k - 7 * (j + 1) := by dsimp [s_j]; omega
      rw [hs_next_eq] at hΦ'_le
      refine ⟨U_j \ c_new.toFinset, c_new :: cs_j, by simp [hlen], ?_, ?_, ?_,
        hU'_ne, hdeg'_pos, lt_of_le_of_lt hΦ'_le hΦ_j⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hc_new_cyc
        · exact hcyc c hc'
      · rw [List.pairwise_cons]
        refine ⟨fun c hc x hx_new hxc => ?_, hpw⟩
        exact hdisj_U c hc x hxc (hc_in_U x hx_new)
      · intro c hc x hxc hxU'
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact (Finset.mem_sdiff.mp hxU').2 (List.mem_toFinset.mpr hxc)
        · exact hdisj_U c hc' x hxc (Finset.mem_sdiff.mp hxU').1
  obtain ⟨U_m, cs_m, hlen_m, hcyc_m, hpw_m, hdisj_m, hUm_ne, hdeg_m_pos, hΦ_m⟩ :=
    hseq m (le_refl m)
  let k_rem : ℕ := k - m
  have hk_rem_pos : 1 ≤ k_rem := by dsimp [k_rem]; omega
  have hk_rem_lt : k_rem < k := by dsimp [k_rem]; omega
  have h13_le_sm : 13 * k_rem ≤ 9 * k - 7 * m := by dsimp [k_rem]; omega
  obtain ⟨v_m0, hv_m0⟩ := hUm_ne
  have : Nonempty {v : Fin n // v ∈ U_m} := ⟨⟨v_m0, hv_m0⟩⟩
  have hdeg_Um_ge : ∀ u : {v : Fin n // v ∈ U_m},
      13 * k_rem ≤ (D.induce (· ∈ U_m)).outDegree u := by
    intro u
    rw [outDegree_induce_eq_degIn]
    have hgt : 9 * k - 7 * m < degIn D U_m u.1 := by
      by_contra hle
      push Not at hle
      have hd_pos : (0 : ℝ) < (degIn D U_m u.1 : ℝ) := by exact_mod_cast hdeg_m_pos u.1 u.2
      have hge1 : (1 : ℝ) ≤ ((9 * k - 7 * m : ℕ) : ℝ) / (degIn D U_m u.1 : ℝ) :=
        (one_le_div hd_pos).mpr (by exact_mod_cast hle)
      have hpow_ge1 : (1 : ℝ) ≤ (((9 * k - 7 * m : ℕ) : ℝ) / (degIn D U_m u.1 : ℝ)) ^ q :=
        one_le_pow₀ hge1
      have hle_sum := Finset.single_le_sum
        (f := fun w => (((9 * k - 7 * m : ℕ) : ℝ) / (degIn D U_m w : ℝ)) ^ q)
        (fun _ _ => by positivity) u.2
      linarith
    omega
  have hrem_cycles := HasDisjointCycles.of_validOutDegreeThreshold (D.induce (· ∈ U_m))
    (hih k_rem hk_rem_pos hk_rem_lt) hdeg_Um_ge
  obtain ⟨cs_rem, hlen_rem, hcyc_rem, hpw_rem⟩ := hrem_cycles
  let cs_rem_lifted : List (List (Fin n)) := cs_rem.map (List.map Subtype.val)
  have hfull : D.HasDisjointCycles k := by
    refine ⟨cs_m ++ cs_rem_lifted, ?_, ?_, ?_⟩
    · simp only [List.length_append, hlen_m, cs_rem_lifted, List.length_map, hlen_rem]
      dsimp [k_rem]; omega
    · intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hcyc_m c hc1
      · rw [List.mem_map] at hc2
        obtain ⟨c', hc', rfl⟩ := hc2
        exact (hcyc_rem c' hc').map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)
    · rw [List.pairwise_append]
      refine ⟨hpw_m, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine hpw_rem.imp fun hab x hxa hxb => ?_
        rw [List.mem_map] at hxa hxb
        obtain ⟨u, hu, rfl⟩ := hxa
        obtain ⟨v, hv, hfv⟩ := hxb
        cases Subtype.val_injective hfv
        exact hab hu hv
      · intro a ha b hb x hxa hxb
        rw [List.mem_map] at hb
        obtain ⟨b', _, rfl⟩ := hb
        rw [List.mem_map] at hxb
        obtain ⟨u, _, rfl⟩ := hxb
        exact hdisj_m a ha u.1 hxa u.2
  exact hno hfull

end TruthMines.Results.BermondThomassenDisjointCycles
