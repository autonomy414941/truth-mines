module

public import TruthMines.Results.SmallRankReset.Machine

/-!
# Backward Progression Invariant and Potential Lower Bound for `modular n r`

For `2 ≤ r < n` with `s = n % r > 0`, backward pullback across a macro-step `b^t a` maps any
subset of `J(c, d) = { (c + i s) mod r : 0 ≤ i < d }` on `{0, …, r - 1}` into a cyclic
`s`-progression of length at most `d + 1`. Tracking the potential

`Φ(c, d) = (d - 1) n + (d - 1) - e + W`,

where `c_s = (c + r - s) mod r`, `W = (c_s + d s) / r`, and `e = (c_s + d s) mod r`, proves
that every macro-step `b^t a` increases `Φ` by at most `t + 1`, yielding the sharp lower bound
`(r - 1) n + (n % r)` on every reset word of `modular n r`.
-/

@[expose] public section

namespace TruthMines.Results.SmallRankReset

open Finset TruthMines.Core.Automata

/-- Cyclic `s`-progression `{ (c + i * s) % r : 0 ≤ i < d }` in `{0, …, r - 1}`. -/
def progSet (r s c d : ℕ) : Finset ℕ :=
  (Finset.range d).image (fun i => (c + i * s) % r)

lemma card_progSet_le (r s c d : ℕ) : (progSet r s c d).card ≤ d := by
  unfold progSet
  exact le_trans Finset.card_image_le (by simp)

lemma mem_progSet_iff {r s c d y : ℕ} :
    y ∈ progSet r s c d ↔ ∃ i < d, (c + i * s) % r = y := by
  simp [progSet]

lemma self_mem_progSet_one {r s y : ℕ} (hy : y < r) : y ∈ progSet r s y 1 := by
  rw [mem_progSet_iff]
  exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hy]⟩

/-- Shifted start `(c - s) mod r`. -/
def csVal (r s c : ℕ) : ℕ := (c + r - s) % r

lemma csVal_lt {r s c : ℕ} (hr : 0 < r) : csVal r s c < r :=
  Nat.mod_lt _ hr

/-- Exact 1-Lipschitz backward potential on cyclic `s`-progressions of length `1 ≤ d < r`. -/
def phi (n r s c d : ℕ) : ℤ :=
  let cs := csVal r s c
  let W := (cs + d * s) / r
  let e := (cs + d * s) % r
  ((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (e : ℤ) + (W : ℤ)

lemma phi_one_le_one {n r s c : ℕ} (hr : 0 < r) (hs : s < r) :
    phi n r s c 1 ≤ 1 := by
  unfold phi
  dsimp only
  have hcs : csVal r s c < r := csVal_lt hr
  have hW : (csVal r s c + 1 * s) / r < 2 := by
    apply Nat.div_lt_of_lt_mul
    omega
  omega

lemma mod_cancel_add_right {a b k r : ℕ} (h : (a + k) % r = (b + k) % r) :
    a % r = b % r := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.mod_zero] at h ⊢
    omega
  · have hr : 0 < r := Nat.pos_of_ne_zero hr0
    have hkr : k % r < r := Nat.mod_lt k hr
    have step1 : ((a + k) % r + (r - k % r)) % r = ((b + k) % r + (r - k % r)) % r := by
      rw [h]
    have lhs_eq : ((a + k) % r + (r - k % r)) % r = a % r := by
      rw [Nat.mod_add_mod]
      have hdiv : k + (r - k % r) = r * (k / r + 1) := by
        have := Nat.div_add_mod k r
        rw [Nat.mul_succ]
        omega
      rw [show a + k + (r - k % r) = a + r * (k / r + 1) by omega, Nat.add_mul_mod_self_left]
    have rhs_eq : ((b + k) % r + (r - k % r)) % r = b % r := by
      rw [Nat.mod_add_mod]
      have hdiv : k + (r - k % r) = r * (k / r + 1) := by
        have := Nat.div_add_mod k r
        rw [Nat.mul_succ]
        omega
      rw [show b + k + (r - k % r) = b + r * (k / r + 1) by omega, Nat.add_mul_mod_self_left]
    rw [← lhs_eq, ← rhs_eq, step1]

lemma r_add_mod_le_of_lt {n r : ℕ} (hr : 0 < r) (hrn : r < n) (_hs0 : 0 < n % r) :
    r + n % r ≤ n := by
  have hdiv := Nat.div_add_mod n r
  have hq : 1 ≤ n / r := Nat.div_pos (Nat.le_of_lt hrn) hr
  have hmul : r * 1 ≤ r * (n / r) := Nat.mul_le_mul_left r hq
  omega

lemma div_mod_diff_eq {r A B : ℕ} :
    (r : ℤ) * ((B / r : ℕ) - (A / r : ℕ)) + ((B % r : ℕ) - (A % r : ℕ)) = (B : ℤ) - (A : ℤ) := by
  have hA : (r : ℤ) * (A / r : ℕ) + (A % r : ℕ) = (A : ℤ) := by
    exact_mod_cast Nat.div_add_mod A r
  have hB : (r : ℤ) * (B / r : ℕ) + (B % r : ℕ) = (B : ℤ) := by
    exact_mod_cast Nat.div_add_mod B r
  linarith

/-- Bound `(eA - eB) + (WB - WA)` when `B ≤ A + r`. -/
lemma potential_same_d_bound {r A B : ℕ} (hr : 2 ≤ r) (hBr : B ≤ A + r) :
    ((A % r : ℕ) - (B % r : ℕ) : ℤ) + ((B / r : ℕ) - (A / r : ℕ) : ℤ) ≤
      if B ≤ A then (A : ℤ) - (B : ℤ) else (r : ℤ) - ((B : ℤ) - (A : ℤ)) + 1 := by
  have heA : A % r < r := Nat.mod_lt A (by omega)
  have heB : B % r < r := Nat.mod_lt B (by omega)
  have hrel := div_mod_diff_eq (r := r) (A := A) (B := B)
  set q : ℤ := (B / r : ℕ) - (A / r : ℕ)
  split_ifs with hBA
  · have hq_le : q ≤ 0 := by
      by_contra hpos
      have hq1 : 1 ≤ q := by omega
      have hmul : (r : ℤ) * 1 ≤ (r : ℤ) * q := mul_le_mul_of_nonneg_left hq1 (by omega)
      omega
    by_cases hq0 : q = 0
    · rw [hq0] at hrel ⊢
      omega
    · have hqm1 : q ≤ -1 := by omega
      have hmul : (r : ℤ) * q ≤ (r : ℤ) * (-1) := mul_le_mul_of_nonneg_left hqm1 (by omega)
      omega
  · have hq_le : q ≤ 1 := by
      by_contra hgt
      have hq2 : 2 ≤ q := by omega
      have hmul : (r : ℤ) * 2 ≤ (r : ℤ) * q := mul_le_mul_of_nonneg_left hq2 (by omega)
      omega
    by_cases hq1 : q = 1
    · rw [hq1] at hrel ⊢
      omega
    · by_cases hq0 : q = 0
      · rw [hq0] at hrel ⊢
        omega
      · have hqm1 : q ≤ -1 := by omega
        have hmul : (r : ℤ) * q ≤ (r : ℤ) * (-1) := mul_le_mul_of_nonneg_left hqm1 (by omega)
        omega

/-- Case 1 (`t0 ≤ n - r`): pullback shifts `c` by `-(t0 mod r)` with fixed length `d`. -/
lemma step_case1 {n r s c d t0 : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs : s < r)
    (_hc : c < r) (ht0 : t0 ≤ n - r) :
    let c1 := (c + r - t0 % r) % r
    (∀ y < r, ((y + t0) % n) % r ∈ progSet r s c d → y ∈ progSet r s c1 d) ∧
    phi n r s c1 d - phi n r s c d ≤ (t0 : ℤ) + 1 := by
  intro c1
  have hr0 : 0 < r := by omega
  have htr : t0 % r < r := Nat.mod_lt t0 hr0
  constructor
  · intro y hy hmem
    have hyt : y + t0 < n := by omega
    rw [Nat.mod_eq_of_lt hyt] at hmem
    rcases mem_progSet_iff.mp hmem with ⟨i, hi, heq⟩
    rw [mem_progSet_iff]
    refine ⟨i, hi, ?_⟩
    have hsum : ((c1 + i * s) % r + t0 % r) % r = (y + t0 % r) % r := by
      rw [Nat.mod_add_mod]
      have hc1_eq : (c1 + i * s + t0 % r) % r = (c + i * s) % r := by
        dsimp [c1]
        rw [Nat.add_assoc, Nat.mod_add_mod]
        rw [show c + r - t0 % r + (i * s + t0 % r) = c + i * s + r by omega, Nat.add_mod_right]
      rw [hc1_eq, heq, Nat.add_mod y t0 r, Nat.mod_eq_of_lt hy]
    have hcancel := mod_cancel_add_right (a := (c1 + i * s) % r) (b := y) (k := t0 % r) hsum
    rwa [Nat.mod_mod, Nat.mod_eq_of_lt hy] at hcancel
  · let cs := csVal r s c
    let cs1 := csVal r s c1
    have hcs : cs < r := csVal_lt hr0
    have hcs1 : cs1 < r := csVal_lt hr0
    have hcs_rel : cs1 = (cs + r - t0 % r) % r := by
      dsimp [cs1, cs, csVal, c1]
      have h1 : ((c + r - t0 % r) % r + r - s) % r = ((c + r - t0 % r) + (r - s)) % r := by
        rw [show (c + r - t0 % r) % r + r - s = (c + r - t0 % r) % r + (r - s) by omega]
        rw [Nat.mod_add_mod]
      have h2 : ((c + r - s) % r + r - t0 % r) % r = ((c + r - s) + (r - t0 % r)) % r := by
        rw [show (c + r - s) % r + r - t0 % r = (c + r - s) % r + (r - t0 % r) by omega]
        rw [Nat.mod_add_mod]
      rw [h1, h2]
      congr 1
      omega
    have ht_le : t0 % r ≤ t0 := Nat.mod_le t0 r
    have hB_le : cs1 + d * s ≤ (cs + d * s) + r := by omega
    have hbound := potential_same_d_bound (r := r) (A := cs + d * s) (B := cs1 + d * s) hr hB_le
    unfold phi
    change (((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (((cs1 + d * s) % r : ℕ) : ℤ) +
        (((cs1 + d * s) / r : ℕ) : ℤ)) -
      ((((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (((cs + d * s) % r : ℕ) : ℤ) +
        (((cs + d * s) / r : ℕ) : ℤ))) ≤ (t0 : ℤ) + 1
    by_cases hle : t0 % r ≤ cs
    · have hcs1_eq : cs1 = cs - t0 % r := by
        rw [hcs_rel]
        have hdecomp : cs + r - t0 % r = (cs - t0 % r) + r := by omega
        rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : cs - t0 % r < r)]
      have hBA : cs1 + d * s ≤ cs + d * s := by omega
      simp only [hBA, ↓reduceIte] at hbound
      omega
    · have hcs1_eq : cs1 = cs + r - t0 % r := by
        rw [hcs_rel, Nat.mod_eq_of_lt (by omega : cs + r - t0 % r < r)]
      have hBA : ¬ (cs1 + d * s ≤ cs + d * s) := by omega
      simp only [hBA, ↓reduceIte] at hbound
      omega


lemma csVal_add_s_mod {r s c : ℕ} (hs : s < r) (hc : c < r) :
    (csVal r s c + s) % r = c := by
  unfold csVal
  rw [Nat.mod_add_mod, show c + r - s + s = c + r by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hc]

lemma cs_shift_succ_mod {r s c j i : ℕ} (hs : s < r) (hc : c < r) :
    ((csVal r s c + j) % r + (i + 1) * s) % r = ((c + j) % r + i * s) % r := by
  have h1 : ((csVal r s c + j) % r + (i + 1) * s) % r =
      ((csVal r s c + s) + (j + i * s)) % r := by
    rw [Nat.mod_add_mod]
    have hmul : (i + 1) * s = i * s + s := Nat.succ_mul i s
    congr 1
    omega
  have h2 : ((csVal r s c + s) + (j + i * s)) % r = (c + (j + i * s)) % r := by
    rw [Nat.add_mod, csVal_add_s_mod hs hc, Nat.add_mod_mod]
  have h3 : ((c + j) % r + i * s) % r = (c + (j + i * s)) % r := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [h1, h2, h3]

lemma pullback_lt_j {n r c t0 y i : ℕ} (hr : 2 ≤ r) (hrn : r < n)
    (hc : c < r) (ht_low : n - r < t0) (ht_high : t0 < n)
    (hy : y < n - t0) (heq : ((y + t0) % n) % r = (c + i * (n % r)) % r) :
    y = ((csVal r (n % r) c + (n - t0)) % r + i * (n % r)) % r := by
  let s := n % r
  let j := n - t0
  have hr0 : 0 < r := by omega
  have hs : s < r := Nat.mod_lt n hr0
  have hj_lt : j < r := by omega
  have hyt : y + t0 < n := by omega
  rw [Nat.mod_eq_of_lt hyt] at heq
  have hq : 1 ≤ n / r := Nat.div_pos (Nat.le_of_lt hrn) hr0
  have ht0_decomp : y + t0 = (y + (r - j + s)) + r * (n / r - 1) := by
    have hdiv := Nat.div_add_mod n r
    have hmul : r * (n / r) = r * (n / r - 1) + r := by
      cases hqr : n / r with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  have hlhs : (y + t0) % r = (y + (r - j + s)) % r := by
    rw [ht0_decomp, Nat.add_mul_mod_self_left]
  have hrhs : (c + i * s) % r = (((csVal r s c + j) % r + i * s) + (r - j + s)) % r := by
    have hstep1 : (((csVal r s c + j) % r + i * s) + (r - j + s)) % r =
        ((csVal r s c + s) + (i * s + r)) % r := by
      rw [Nat.add_assoc, Nat.mod_add_mod]
      congr 1
      omega
    rw [hstep1, ← Nat.add_assoc, Nat.add_mod_right, Nat.add_mod (csVal r s c + s),
      csVal_add_s_mod hs hc, Nat.add_mod_mod]
  have hcomb : (y + (r - j + s)) % r = (((csVal r s c + j) % r + i * s) + (r - j + s)) % r := by
    rw [← hlhs, heq, hrhs]
  have hcancel := mod_cancel_add_right hcomb
  rw [Nat.mod_eq_of_lt (by omega : y < r)] at hcancel
  exact hcancel

lemma pullback_ge_j {n r c t0 y i : ℕ} (hr : 2 ≤ r) (hrn : r < n)
    (hc : c < r) (ht_high : t0 < n)
    (hy_ge : n - t0 ≤ y) (hy_lt : y < r)
    (heq : ((y + t0) % n) % r = (c + i * (n % r)) % r) :
    y - (n - t0) = (c + i * (n % r)) % r ∧
    y = ((c + (n - t0)) % r + i * (n % r)) % r ∧
    y = ((csVal r (n % r) c + (n - t0)) % r + (i + 1) * (n % r)) % r := by
  set s := n % r
  set j := n - t0
  have hr0 : 0 < r := by omega
  have hs : s < r := Nat.mod_lt n hr0
  have hmod_n : (y + t0) % n = y - j := by
    have hdecomp : y + t0 = (y - j) + n := by omega
    rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : y - j < n)]
  rw [hmod_n, Nat.mod_eq_of_lt (by omega : y - j < r)] at heq
  refine ⟨heq, ?_, ?_⟩
  · have hy_eq : y = (c + i * s) % r + j := by omega
    have hmod_y : y = ((c + i * s) % r + j) % r := by
      rw [ ← hy_eq, Nat.mod_eq_of_lt hy_lt]
    rw [hmod_y, Nat.mod_add_mod]
    have h2 : ((c + j) % r + i * s) % r = (c + i * s + j) % r := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [h2]
  · rw [cs_shift_succ_mod hs hc]
    have hy_eq : y = (c + i * s) % r + j := by omega
    have hmod_y : y = ((c + i * s) % r + j) % r := by
      rw [← hy_eq, Nat.mod_eq_of_lt hy_lt]
    rw [hmod_y, Nat.mod_add_mod]
    have h2 : ((c + j) % r + i * s) % r = (c + i * s + j) % r := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [h2]

lemma step_case2a_pullback {n r c d t0 : ℕ} (hr : 2 ≤ r) (hrn : r < n)
    (hc : c < r) (ht_low : n - r < t0) (ht_high : t0 < n) :
    let s := n % r
    let j := n - t0
    let c1 := (csVal r s c + j) % r
    ∀ y < r, ((y + t0) % n) % r ∈ progSet r s c d → y ∈ progSet r s c1 (d + 1) := by
  intro s j c1 y hy hmem
  rcases mem_progSet_iff.mp hmem with ⟨i, hi, heq⟩
  rw [mem_progSet_iff]
  by_cases hyj : y < j
  · refine ⟨i, by omega, ?_⟩
    exact (pullback_lt_j hr hrn hc ht_low ht_high hyj heq.symm).symm
  · refine ⟨i + 1, by omega, ?_⟩
    exact (pullback_ge_j hr hrn hc ht_high (by omega) hy heq.symm).2.2.symm

lemma step_case2a_mid {n r c d t0 : ℕ} (hr : 2 ≤ r) (hrn : r < n)
    (hc : c < r) (_hd1 : 1 ≤ d) (_hdr : d < r - 1)
    (ht_low : n - r < t0) (ht_high : t0 < n)
    (hcs_ge : r - (n - t0) ≤ csVal r (n % r) c)
    (he_le : (csVal r (n % r) c + d * (n % r)) % r ≤ r - 1 - (n - t0)) :
    let s := n % r
    let c1 := (csVal r s c + (n - t0)) % r
    (∀ y < r, ((y + t0) % n) % r ∈ progSet r s c d → y ∈ progSet r s c1 (d + 1)) ∧
    phi n r s c1 (d + 1) - phi n r s c d ≤ (t0 : ℤ) + 1 := by
  intro s c1
  refine ⟨step_case2a_pullback hr hrn hc ht_low ht_high, ?_⟩
  let j := n - t0
  let cs := csVal r s c
  have hcs_ge' : r - j ≤ cs := hcs_ge
  have hr0 : 0 < r := by omega
  have hs : s < r := Nat.mod_lt n hr0
  have hcs : cs < r := csVal_lt hr0
  have hc1_eq : c1 = cs + j - r := by
    change (cs + j) % r = cs + j - r
    have hdecomp : cs + j = (cs + j - r) + r := by omega
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : cs + j - r < r)]
  let cs1 := csVal r s c1
  have hcs1_mod : cs1 = (cs + j - s) % r := by
    dsimp [cs1, csVal]
    rw [hc1_eq, show cs + j - r + r - s = cs + j - s by omega]
  let W := (cs + d * s) / r
  let e := (cs + d * s) % r
  have he_le' : e ≤ r - 1 - j := he_le
  have hdiv_A : r * W + e = cs + d * s := Nat.div_add_mod (cs + d * s) r
  have hmul_d1 : (d + 1) * s = d * s + s := Nat.succ_mul d s
  unfold phi
  change (((d + 1 : ℕ) : ℤ) - 1) * (n : ℤ) + (((d + 1 : ℕ) : ℤ) - 1) -
      (((cs1 + (d + 1) * s) % r : ℕ) : ℤ) + (((cs1 + (d + 1) * s) / r : ℕ) : ℤ) -
      ((((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (e : ℤ) + (W : ℤ))) ≤ (t0 : ℤ) + 1
  have hd_mul : (((d + 1 : ℕ) : ℤ) - 1) * (n : ℤ) = ((d : ℤ) - 1) * (n : ℤ) + (n : ℤ) := by
    push_cast
    linarith
  by_cases hlt : cs + j - s < r
  · have hcs1_val : cs1 = cs + j - s := by
      rw [hcs1_mod, Nat.mod_eq_of_lt hlt]
    have hsum : cs1 + (d + 1) * s = (e + j) + r * W := by omega
    have he1 : (cs1 + (d + 1) * s) % r = e + j := by
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : e + j < r)]
    have hW1 : (cs1 + (d + 1) * s) / r = W := by
      rw [hsum, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (by omega : e + j < r), zero_add]
    rw [he1, hW1, hd_mul]
    omega
  · have hcs1_val : cs1 = cs + j - s - r := by
      rw [hcs1_mod]
      have hdecomp : cs + j - s = (cs + j - s - r) + r := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : cs + j - s - r < r)]
    have hW_pos : 1 ≤ W := by
      cases hW : W with
      | zero =>
        have hdiv0 : r * 0 + e = cs + d * s := by rw [← hW]; exact hdiv_A
        omega
      | succ k => omega
    have hsum : cs1 + (d + 1) * s = (e + j) + r * (W - 1) := by
      have hmulW : r * W = r * (W - 1) + r := by
        cases hW : W with
        | zero => omega
        | succ k => simp [Nat.mul_succ]
      omega
    have he1 : (cs1 + (d + 1) * s) % r = e + j := by
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : e + j < r)]
    have hW1 : (cs1 + (d + 1) * s) / r = W - 1 := by
      rw [hsum, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (by omega : e + j < r), zero_add]
    rw [he1, hW1, hd_mul]
    omega

lemma step_case2a_last {n r c t0 : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs0 : 0 < n % r)
    (ht_low : n - r < t0) (ht_high : t0 < n)
    (hcs_ge : r - (n - t0) ≤ csVal r (n % r) c)
    (he_le : (csVal r (n % r) c + (r - 1) * (n % r)) % r ≤ r - 1 - (n - t0)) :
    let s := n % r
    (((r - 1 : ℕ) : ℤ) * (n : ℤ) + (s : ℤ)) - phi n r s c (r - 1) ≤ (t0 : ℤ) + 1 := by
  intro s
  let j := n - t0
  let cs := csVal r s c
  have hcs_ge' : r - j ≤ cs := hcs_ge
  have he_le' : (cs + (r - 1) * s) % r ≤ r - 1 - j := he_le
  have hr0 : 0 < r := by omega
  have hs : s < r := Nat.mod_lt n hr0
  have hcs : cs < r := csVal_lt hr0
  have hmul_r1 : (r - 1) * s + s = r * s := by
    cases hr_c : r with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  have hs_le_cs : s ≤ cs := by
    by_contra hlt
    have hdecomp : cs + (r - 1) * s = (r + cs - s) + r * (s - 1) := by
      have hmul_s : r * s = r * (s - 1) + r := by
        cases hs_c : s with
        | zero => omega
        | succ k => simp [Nat.mul_succ]
      omega
    have he_eq : (cs + (r - 1) * s) % r = r + cs - s := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r + cs - s < r)]
    omega
  have hdecomp : cs + (r - 1) * s = (cs - s) + r * s := by omega
  have he_eq : (cs + (r - 1) * s) % r = cs - s := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : cs - s < r)]
  have hW_eq : (cs + (r - 1) * s) / r = s := by
    rw [hdecomp, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (by omega : cs - s < r), zero_add]
  unfold phi
  change (((r - 1 : ℕ) : ℤ) * (n : ℤ) + (s : ℤ)) -
      ((((r - 1 : ℕ) : ℤ) - 1) * (n : ℤ) + (((r - 1 : ℕ) : ℤ) - 1) -
      (((cs + (r - 1) * s) % r : ℕ) : ℤ) + (((cs + (r - 1) * s) / r : ℕ) : ℤ)) ≤ (t0 : ℤ) + 1
  have hr_mul : ((((r - 1 : ℕ) : ℤ) - 1) * (n : ℤ)) = ((r - 1 : ℕ) : ℤ) * (n : ℤ) - (n : ℤ) := by
    linarith
  rw [he_eq, hW_eq, hr_mul]
  omega

lemma step_case2b {n r c d t0 : ℕ} (hr : 2 ≤ r) (hrn : r < n)
    (hc : c < r) (ht_low : n - r < t0) (ht_high : t0 < n)
    (hcs_lt : csVal r (n % r) c < r - (n - t0)) :
    let s := n % r
    let c1 := (c + (n - t0)) % r
    (∀ y < r, ((y + t0) % n) % r ∈ progSet r s c d → y ∈ progSet r s c1 d) ∧
    phi n r s c1 d - phi n r s c d ≤ (t0 : ℤ) + 1 := by
  intro s c1
  let j := n - t0
  let cs := csVal r s c
  have hcs_lt_j : cs < r - j := hcs_lt
  have hr0 : 0 < r := by omega
  have hs : s < r := Nat.mod_lt n hr0
  have hcs : cs < r := csVal_lt hr0
  constructor
  · intro y hy hmem
    rcases mem_progSet_iff.mp hmem with ⟨i, hi, heq⟩
    rw [mem_progSet_iff]
    by_cases hyj : y < j
    · have hy_eq := pullback_lt_j hr hrn hc ht_low ht_high hyj heq.symm
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.zero_mul, add_zero, Nat.mod_mod] at hy_eq
        rw [Nat.mod_eq_of_lt (by omega : cs + j < r)] at hy_eq
        omega
      · refine ⟨i - 1, by omega, ?_⟩
        have his : (i - 1) + 1 = i := by omega
        have hshift := cs_shift_succ_mod (j := j) (i := i - 1) hs hc
        rw [his] at hshift
        rw [← hshift, hy_eq]
    · refine ⟨i, hi, ?_⟩
      exact (pullback_ge_j hr hrn hc ht_high (by omega) hy heq.symm).2.1.symm
  · let cs1 := csVal r s c1
    have hcs1_eq : cs1 = cs + j := by
      have hcs_lt' : (c + r - s) % r < r - j := hcs_lt
      dsimp [cs1, cs, csVal, c1]
      have h1 : ((c + j) % r + r - s) % r = ((c + j) + (r - s)) % r := by
        rw [show (c + j) % r + r - s = (c + j) % r + (r - s) by omega, Nat.mod_add_mod]
      have h2 : ((c + j) + (r - s)) % r = ((c + r - s) % r + j) % r := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [h1, h2, Nat.mod_eq_of_lt (by omega : (c + r - s) % r + j < r)]
    have hB_le : cs1 + d * s ≤ (cs + d * s) + r := by omega
    have hbound := potential_same_d_bound (r := r) (A := cs + d * s) (B := cs1 + d * s) hr hB_le
    have hBA : ¬ (cs1 + d * s ≤ cs + d * s) := by omega
    simp only [hBA, ↓reduceIte] at hbound
    unfold phi
    change (((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (((cs1 + d * s) % r : ℕ) : ℤ) +
        (((cs1 + d * s) / r : ℕ) : ℤ)) -
      ((((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (((cs + d * s) % r : ℕ) : ℤ) +
        (((cs + d * s) / r : ℕ) : ℤ))) ≤ (t0 : ℤ) + 1
    omega

lemma step_case2c {n r c d t0 : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs0 : 0 < n % r)
    (hc : c < r) (hd1 : 1 ≤ d) (ht_low : n - r < t0) (ht_high : t0 < n)
    (hcs_ge : r - (n - t0) ≤ csVal r (n % r) c)
    (he_gt : r - 1 - (n - t0) < (csVal r (n % r) c + d * (n % r)) % r) :
    let s := n % r
    let c1 := (csVal r s c + (n - t0)) % r
    (∀ y < r, ((y + t0) % n) % r ∈ progSet r s c d → y ∈ progSet r s c1 d) ∧
    phi n r s c1 d - phi n r s c d ≤ (t0 : ℤ) + 1 := by
  intro s c1
  let j := n - t0
  let cs := csVal r s c
  have hr0 : 0 < r := by omega
  have hs : s < r := Nat.mod_lt n hr0
  have hcs : cs < r := csVal_lt hr0
  have hrs_le : r + s ≤ n := r_add_mod_le_of_lt hr0 hrn hs0
  constructor
  · intro y hy hmem
    rcases mem_progSet_iff.mp hmem with ⟨i, hi, heq⟩
    rw [mem_progSet_iff]
    by_cases hyj : y < j
    · exact ⟨i, hi, (pullback_lt_j hr hrn hc ht_low ht_high hyj heq.symm).symm⟩
    · have hp := pullback_ge_j hr hrn hc ht_high (by omega) hy heq.symm
      have hi_ne : i ≠ d - 1 := by
        intro hid
        subst hid
        have hcd_eq : (c + (d - 1) * s) % r = (cs + d * s) % r := by
          have hmul : d * s = s + (d - 1) * s := by
            cases hd_c : d with
            | zero => omega
            | succ k =>
              simp [Nat.succ_mul]
              omega
          rw [hmul, ← Nat.add_assoc, Nat.add_mod (cs + s), csVal_add_s_mod hs hc, Nat.add_mod_mod]
        have hyj_eq : y - j = (cs + d * s) % r := by rw [hp.1, hcd_eq]
        have he_gt' : r - 1 - j < (cs + d * s) % r := he_gt
        omega
      exact ⟨i + 1, by omega, hp.2.2.symm⟩
  · have hcs_ge' : r - j ≤ cs := hcs_ge
    have hc1_eq : c1 = cs + j - r := by
      change (cs + j) % r = cs + j - r
      have hdecomp : cs + j = (cs + j - r) + r := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : cs + j - r < r)]
    let cs1 := csVal r s c1
    have hcs1_mod : cs1 = (cs + j - s) % r := by
      dsimp [cs1, csVal]
      rw [hc1_eq, show cs + j - r + r - s = cs + j - s by omega]
    unfold phi
    change (((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (((cs1 + d * s) % r : ℕ) : ℤ) +
        (((cs1 + d * s) / r : ℕ) : ℤ)) -
      ((((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (((cs + d * s) % r : ℕ) : ℤ) +
        (((cs + d * s) / r : ℕ) : ℤ))) ≤ (t0 : ℤ) + 1
    by_cases hlt : cs + j - s < r
    · have hcs1_val : cs1 = cs + j - s := by
        rw [hcs1_mod, Nat.mod_eq_of_lt hlt]
      have hB_le : cs1 + d * s ≤ (cs + d * s) + r := by omega
      have hbound := potential_same_d_bound (r := r) (A := cs + d * s) (B := cs1 + d * s) hr hB_le
      by_cases hjs : j ≤ s
      · have hBA : cs1 + d * s ≤ cs + d * s := by omega
        simp only [hBA, ↓reduceIte] at hbound
        omega
      · have hBA : ¬ (cs1 + d * s ≤ cs + d * s) := by omega
        simp only [hBA, ↓reduceIte] at hbound
        omega
    · have hcs1_val : cs1 = cs + j - s - r := by
        rw [hcs1_mod]
        have hdecomp : cs + j - s = (cs + j - s - r) + r := by omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : cs + j - s - r < r)]
      have hB_le : cs1 + d * s ≤ (cs + d * s) + r := by omega
      have hbound := potential_same_d_bound (r := r) (A := cs + d * s) (B := cs1 + d * s) hr hB_le
      have hBA : cs1 + d * s ≤ cs + d * s := by omega
      simp only [hBA, ↓reduceIte] at hbound
      omega

/-- Non-empty alternating block representation `a b^{t_1} a … b^{t_k} a` (`false = a`, `true = b`). -/
inductive BlockWord where
  | base : BlockWord
  | step (t : ℕ) (rest : BlockWord) : BlockWord

/-- Underlying binary word of a `BlockWord`. -/
def BlockWord.toList : BlockWord → List Bool
  | .base => [false]
  | .step t rest => false :: (List.replicate t true ++ rest.toList)

@[simp]
lemma BlockWord.length_base : BlockWord.base.toList.length = 1 := rfl

@[simp]
lemma BlockWord.length_step (t : ℕ) (rest : BlockWord) :
    (BlockWord.step t rest).toList.length = t + 1 + rest.toList.length := by
  simp [BlockWord.toList]
  omega

lemma blockWord_eval_lt {n r : ℕ} (hr : 0 < r) (hrn : r < n) (bw : BlockWord) (q : Fin n) :
    ((modular n r hr hrn).eval q bw.toList).val < r := by
  induction bw generalizing q with
  | base =>
    simp [BlockWord.toList, Nat.mod_lt _ hr]
  | step t rest ih =>
    simp only [BlockWord.toList, Automaton.eval_cons, Automaton.eval_append]
    exact ih _

lemma blockWord_eval_eq_mod {n r : ℕ} (hr : 0 < r) (hrn : r < n) (bw : BlockWord) (q : Fin n) :
    (modular n r hr hrn).eval q bw.toList =
      (modular n r hr hrn).eval ⟨q.val % r, Nat.lt_trans (Nat.mod_lt _ hr) hrn⟩ bw.toList := by
  cases bw with
  | base =>
    apply Fin.ext
    simp [BlockWord.toList]
  | step t rest =>
    simp only [BlockWord.toList, Automaton.eval_cons]
    have hstep : (modular n r hr hrn).step q false =
        (modular n r hr hrn).step ⟨q.val % r, Nat.lt_trans (Nat.mod_lt _ hr) hrn⟩ false := by
      apply Fin.ext
      simp
    rw [hstep]

lemma blockWord_invariant {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs0 : 0 < n % r)
    (target₀ : Fin n) (htarget : target₀.val < r) (bw : BlockWord) :
    let hr0 : 0 < r := by omega
    let s := n % r
    (((r - 1 : ℕ) : ℤ) * (n : ℤ) + (s : ℤ) ≤ (bw.toList.length : ℤ)) ∨
    (∃ c < r, ∃ d, 1 ≤ d ∧ d ≤ r - 1 ∧
      (∀ y : ℕ, (hy : y < r) →
        (modular n r hr0 hrn).eval ⟨y, Nat.lt_trans hy hrn⟩ bw.toList = target₀ →
          y ∈ progSet r s c d) ∧
      phi n r s c d ≤ (bw.toList.length : ℤ)) := by
  intro hr0 s
  induction bw with
  | base =>
    right
    refine ⟨target₀.val, htarget, 1, le_rfl, by omega, ?_, ?_⟩
    · intro y hy heval
      have hval : y % r = target₀.val := by
        simpa [BlockWord.toList] using congrArg Fin.val heval
      rw [Nat.mod_eq_of_lt hy] at hval
      subst hval
      exact self_mem_progSet_one hy
    · have hs : s < r := Nat.mod_lt n hr0
      simpa [BlockWord.length_base] using phi_one_le_one (n := n) hr0 hs (c := target₀.val)
  | step t rest ih =>
    rcases ih with hdone | ⟨c, hc, d, hd1, hdr, hsub, hphi⟩
    · left
      rw [BlockWord.length_step]
      push_cast
      omega
    · set t0 := t % n
      have ht0_lt : t0 < n := Nat.mod_lt t (by omega)
      have ht0_le : t0 ≤ t := Nat.mod_le t n
      have hs : s < r := Nat.mod_lt n hr0
      have hpull : ∀ y : ℕ, (hy : y < r) →
          (modular n r hr0 hrn).eval ⟨y, Nat.lt_trans hy hrn⟩ (BlockWord.step t rest).toList =
            target₀ → ((y + t0) % n) % r ∈ progSet r s c d := by
        intro y hy heval
        simp only [BlockWord.toList, Automaton.eval_cons, Automaton.eval_append] at heval
        have hstep_y : (modular n r hr0 hrn).step ⟨y, Nat.lt_trans hy hrn⟩ false =
            ⟨y, Nat.lt_trans hy hrn⟩ := by
          apply Fin.ext
          simp [Nat.mod_eq_of_lt hy]
        rw [hstep_y] at heval
        set q1 := (modular n r hr0 hrn).eval ⟨y, Nat.lt_trans hy hrn⟩ (List.replicate t true)
        have hq1_val : q1.val = (y + t0) % n := by
          dsimp [q1, t0]
          rw [modular_eval_replicate_true, Nat.add_mod y (t % n) n, Nat.mod_mod, ← Nat.add_mod]
        rw [blockWord_eval_eq_mod hr0 hrn rest q1] at heval
        have hz_lt : ((y + t0) % n) % r < r := Nat.mod_lt _ hr0
        have heval' : (modular n r hr0 hrn).eval
            ⟨((y + t0) % n) % r, Nat.lt_trans hz_lt hrn⟩ rest.toList = target₀ := by
          convert heval using 2
          ext
          simp [hq1_val]
        exact hsub (((y + t0) % n) % r) hz_lt heval'
      by_cases ht_case : t0 ≤ n - r
      · right
        have h1 := step_case1 (n := n) (r := r) (s := s) (c := c) (d := d) (t0 := t0)
          hr hrn hs hc ht_case
        refine ⟨(c + r - t0 % r) % r, Nat.mod_lt _ hr0, d, hd1, hdr, ?_, ?_⟩
        · intro y hy heval
          exact h1.1 y hy (hpull y hy heval)
        · rw [BlockWord.length_step]
          push_cast
          have h1_phi : phi n r s ((c + r - t0 % r) % r) d - phi n r s c d ≤ (t0 : ℤ) + 1 := h1.2
          omega
      · have ht_low : n - r < t0 := by omega
        by_cases hcs_case : csVal r s c < r - (n - t0)
        · right
          have h2b := step_case2b (n := n) (r := r) (c := c) (d := d) (t0 := t0)
            hr hrn hc ht_low ht0_lt hcs_case
          refine ⟨(c + (n - t0)) % r, Nat.mod_lt _ hr0, d, hd1, hdr, ?_, ?_⟩
          · intro y hy heval
            exact h2b.1 y hy (hpull y hy heval)
          · rw [BlockWord.length_step]
            push_cast
            have h2b_phi : phi n r s ((c + (n - t0)) % r) d - phi n r s c d ≤ (t0 : ℤ) + 1 := h2b.2
            omega
        · have hcs_ge : r - (n - t0) ≤ csVal r s c := by omega
          by_cases he_case : (csVal r s c + d * s) % r ≤ r - 1 - (n - t0)
          · by_cases hd_lt : d < r - 1
            · right
              have h2a := step_case2a_mid (n := n) (r := r) (c := c) (d := d) (t0 := t0)
                hr hrn hc hd1 hd_lt ht_low ht0_lt hcs_ge he_case
              refine ⟨(csVal r s c + (n - t0)) % r, Nat.mod_lt _ hr0, d + 1, by omega, by omega,
                ?_, ?_⟩
              · intro y hy heval
                exact h2a.1 y hy (hpull y hy heval)
              · rw [BlockWord.length_step]
                push_cast
                have h2a_phi : phi n r s ((csVal r s c + (n - t0)) % r) (d + 1) - phi n r s c d ≤
                    (t0 : ℤ) + 1 := h2a.2
                omega
            · left
              have hd_eq : d = r - 1 := by omega
              subst hd_eq
              have h2al : (((r - 1 : ℕ) : ℤ) * (n : ℤ) + (s : ℤ)) - phi n r s c (r - 1) ≤
                  (t0 : ℤ) + 1 :=
                step_case2a_last (n := n) (r := r) (c := c) (t0 := t0)
                  hr hrn hs0 ht_low ht0_lt hcs_ge he_case
              rw [BlockWord.length_step]
              push_cast
              omega
          · right
            have he_gt : r - 1 - (n - t0) < (csVal r s c + d * s) % r := by omega
            have h2c := step_case2c (n := n) (r := r) (c := c) (d := d) (t0 := t0)
              hr hrn hs0 hc hd1 ht_low ht0_lt hcs_ge he_gt
            refine ⟨(csVal r s c + (n - t0)) % r, Nat.mod_lt _ hr0, d, hd1, hdr, ?_, ?_⟩
            · intro y hy heval
              exact h2c.1 y hy (hpull y hy heval)
            · rw [BlockWord.length_step]
              push_cast
              have h2c_phi : phi n r s ((csVal r s c + (n - t0)) % r) d - phi n r s c d ≤
                  (t0 : ℤ) + 1 := h2c.2
              omega

/-- Right-to-left parser splitting any binary word into `b^{t_lead} ++ bw.toList ++ b^{t_trail}`
or pure `b^k`. -/
def stepParse (b : Bool) : Option (ℕ × BlockWord) → Option (ℕ × BlockWord)
  | none => if b then none else some (0, .base)
  | some (t, bw) => if b then some (t + 1, bw) else some (0, .step t bw)

lemma foldr_stepParse_decomp (w : List Bool) :
    (∃ k : ℕ, w = List.replicate k true) ∨
    (∃ (t1 t2 : ℕ) (bw : BlockWord),
      w = List.replicate t1 true ++ bw.toList ++ List.replicate t2 true) := by
  suffices h :
      match w.foldr stepParse none with
      | none => ∃ k : ℕ, w = List.replicate k true
      | some (t1, bw) => ∃ t2 : ℕ,
          w = List.replicate t1 true ++ bw.toList ++ List.replicate t2 true by
    cases hf : w.foldr stepParse none with
    | none =>
      rw [hf] at h
      exact Or.inl h
    | some pair =>
      rcases pair with ⟨t1, bw⟩
      rw [hf] at h
      rcases h with ⟨t2, hw⟩
      exact Or.inr ⟨t1, t2, bw, hw⟩
  induction w with
  | nil =>
    exact ⟨0, rfl⟩
  | cons b rest ih =>
    simp only [List.foldr_cons]
    cases hf : rest.foldr stepParse none with
    | none =>
      rw [hf] at ih
      rcases ih with ⟨k, hrest⟩
      cases b
      · simp only [stepParse]
        exact ⟨k, by simp [BlockWord.toList, hrest]⟩
      · simp only [stepParse]
        exact ⟨k + 1, by simp [List.replicate_succ, hrest]⟩
    | some pair =>
      rcases pair with ⟨t1, bw⟩
      rw [hf] at ih
      rcases ih with ⟨t2, hrest⟩
      cases b
      · simp only [stepParse]
        exact ⟨t2, by simp [BlockWord.toList, hrest, List.append_assoc]⟩
      · simp only [stepParse]
        exact ⟨t2, by simp [List.replicate_succ, hrest, List.append_assoc]⟩

lemma replicate_succ_append (k : ℕ) (b : Bool) :
    List.replicate (k + 1) b = List.replicate k b ++ [b] := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    conv_lhs => rw [List.replicate_succ, ihm]
    conv_rhs => rw [List.replicate_succ, List.cons_append]

lemma eval_replicate_true_injective {n r : ℕ} (hr : 0 < r) (hrn : r < n) (k : ℕ) :
    Function.Injective (fun x : Fin n => (modular n r hr hrn).eval x (List.replicate k true)) := by
  induction k with
  | zero =>
    intro x y h
    exact h
  | succ m ihm =>
    intro x y h
    dsimp only at h
    rw [replicate_succ_append, Automaton.eval_append, Automaton.eval_append,
      Automaton.eval_singleton, Automaton.eval_singleton] at h
    exact ihm (modular_step_true_injective hr hrn h)

lemma not_resetWord_replicate_true {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n) (k : ℕ) :
    ¬ (modular n r (by omega) hrn).IsResetWord (List.replicate k true) := by
  rintro ⟨target, hTarget⟩
  have heq : (modular n r (by omega) hrn).eval ⟨0, by omega⟩ (List.replicate k true) =
      (modular n r (by omega) hrn).eval ⟨1, by omega⟩ (List.replicate k true) := by
    rw [hTarget ⟨0, by omega⟩, hTarget ⟨1, by omega⟩]
  have h01 := eval_replicate_true_injective (by omega) hrn k heq
  have hval := congrArg Fin.val h01
  simp at hval

lemma resetWord_drop_leading_true {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    ∀ (t : ℕ) {u : List Bool},
      (modular n r hr hrn).IsResetWord (List.replicate t true ++ u) →
      (modular n r hr hrn).IsResetWord u
  | 0, _, hw => by simpa using hw
  | t + 1, u, hw => by
    apply resetWord_drop_leading_true hr hrn t
    rcases hw with ⟨target, hTarget⟩
    refine ⟨target, fun x => ?_⟩
    rcases modular_step_true_surjective hr hrn x with ⟨x', rfl⟩
    have h1 := hTarget x'
    simpa [List.replicate_succ] using h1

lemma resetWord_drop_trailing_true {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    ∀ (t : ℕ) {u : List Bool},
      (modular n r hr hrn).IsResetWord (u ++ List.replicate t true) →
      (modular n r hr hrn).IsResetWord u
  | 0, _, hw => by simpa using hw
  | t + 1, u, hw => by
    have hprev : (modular n r hr hrn).IsResetWord (u ++ List.replicate t true) := by
      rcases hw with ⟨target, hTarget⟩
      have h0 : Fin n := ⟨0, Nat.lt_trans hr hrn⟩
      refine ⟨(modular n r hr hrn).eval h0 (u ++ List.replicate t true), fun x => ?_⟩
      apply modular_step_true_injective hr hrn
      dsimp only
      have hx := hTarget x
      have hy := hTarget h0
      rw [replicate_succ_append, ← List.append_assoc, Automaton.eval_append,
        Automaton.eval_singleton] at hx hy
      rw [hx, hy]
    exact resetWord_drop_trailing_true hr hrn t hprev

/-- Every reset word of `modular n r` (`2 ≤ r < n`, `0 < n % r`) has length at least
`(r - 1) * n + n % r`. -/
theorem modular_resetWord_length_ge {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs0 : 0 < n % r)
    {w : List Bool} (hw : (modular n r (by omega) hrn).IsResetWord w) :
    (r - 1) * n + n % r ≤ w.length := by
  have hr0 : 0 < r := by omega
  rcases foldr_stepParse_decomp w with ⟨k, rfl⟩ | ⟨t1, t2, bw, hw_eq⟩
  · exact False.elim (not_resetWord_replicate_true hr hrn k hw)
  · have hlen : bw.toList.length ≤ w.length := by
      rw [hw_eq]
      simp only [List.length_append]
      omega
    rw [hw_eq] at hw
    have hw1 : (modular n r hr0 hrn).IsResetWord (List.replicate t1 true ++ bw.toList) :=
      resetWord_drop_trailing_true hr0 hrn t2 hw
    have hbw : (modular n r hr0 hrn).IsResetWord bw.toList :=
      resetWord_drop_leading_true hr0 hrn t1 hw1
    rcases hbw with ⟨target₀, hTarget₀⟩
    have htarget_lt : target₀.val < r := by
      have h0 : Fin n := ⟨0, Nat.lt_trans hr0 hrn⟩
      rw [← hTarget₀ h0]
      exact blockWord_eval_lt hr0 hrn bw h0
    rcases blockWord_invariant hr hrn hs0 target₀ htarget_lt bw with hge |
        ⟨c, _, d, _, hdr, hsub, _⟩
    · have hge' : (((r - 1) * n + n % r : ℕ) : ℤ) ≤ (w.length : ℤ) := by
        push_cast
        omega
      exact_mod_cast hge'
    · exfalso
      have hrange_sub : Finset.range r ⊆ progSet r (n % r) c d := by
        intro y hy
        have hy_lt : y < r := Finset.mem_range.mp hy
        exact hsub y hy_lt (hTarget₀ ⟨y, Nat.lt_trans hy_lt hrn⟩)
      have hcard1 : r ≤ (progSet r (n % r) c d).card := by
        have := Finset.card_le_card hrange_sub
        simpa using this
      have hcard2 : (progSet r (n % r) c d).card ≤ d := card_progSet_le r (n % r) c d
      omega

end TruthMines.Results.SmallRankReset
