import TruthMines.WaringPositiveCubes.Basic

/-!
# Pure-Kernel Generating-Digit Engine and Sharp Six-, Seven-, and Eight-Cube Thresholds

To verify exact cube-representation thresholds and contiguous six-cube base windows inside Lean 4's
kernel without `native_decide` or external certificates, we evaluate the generating sum

`evalCubeBase B K = ∑_{i=0}^K B^(i^3)`

at base `B = (K + 1)^s + 1` using structural binary squaring (`fastPow`, pure `Nat.mul`) and
degree-truncated modular multiplication (`powMod`, modulo `B^Nmax`). Because the total number of
ordered `s`-tuples in `{0, …, K}^s` is `(K + 1)^s < B`, zero base-`B` carries occur when expanding
`(evalCubeBase B K)^s`, so for every `n < Nmax` the exact bounded `s`-cube representation count
equals `((powMod ((evalCubeBase B K) % B^Nmax) (B^Nmax) s / B^n) % B)`. Combined with a
precomputed-square divide-and-conquer digit-positivity stack (`PowStack` / `checkStack`), pure
kernel reduction (`rfl`) certifies:

* **Wieferich–Kempner–Dickson Nine-Cube Exceptions**: `¬ IsSumOfCubes 8 23` and
  `¬ IsSumOfCubes 8 239`.
* **Siksek's Sharp Seven-Cube Threshold (`454`)**: `¬ IsSumOfCubes 7 454`, with every
  `n ∈ [455, 8042]` a sum of at most seven positive cubes.
* **Jacobi's 1851 Sharp Six-Cube Threshold (`8042`) and Eightfold Base Window `[8043, 64336]`**:
  `¬ IsSumOfCubes 6 8042`, while **every** integer `n ∈ [8043, 64336]` (`64336 = 8 * 8042`) is a
  sum of at most six positive cubes (`IsSumOfCubes 6 n`).
-/

set_option autoImplicit false

namespace TruthMines.WaringPositiveCubes

/-! ## Structural Binary-Squaring Power and Modular Truncation -/

/-- Structural binary-squaring power computing `b ^ e` for `e < 2 ^ fuel` via `Nat.mul` alone. -/
def fastPowAux (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, e =>
      if e == 0 then 1
      else
        let h := fastPowAux b fuel (e / 2)
        if e % 2 == 0 then h * h else h * h * b

/-- Binary-squaring power valid for all exponents `e < 2 ^ 20 = 1048576`. -/
def fastPow (b e : ℕ) : ℕ :=
  fastPowAux b 20 e

lemma fastPowAux_eq_pow (b : ℕ) :
    ∀ (fuel e : ℕ), e < 2 ^ fuel → fastPowAux b fuel e = b ^ e
  | 0, e, he => by
      have he0 : e = 0 := by simpa using he
      subst he0; rfl
  | fuel + 1, e, he => by
      unfold fastPowAux
      by_cases h0 : e == 0
      · have he0 : e = 0 := beq_iff_eq.mp h0
        subst he0; simp
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have he_half : e / 2 < 2 ^ fuel := by
          have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := pow_succ' 2 fuel
          omega
        rw [fastPowAux_eq_pow b fuel (e / 2) he_half]
        by_cases hpar : e % 2 == 0
        · simp only [hpar, ↓reduceIte]
          have hmod0 : e % 2 = 0 := beq_iff_eq.mp hpar
          have he_eq : e = e / 2 + e / 2 := by omega
          conv_rhs => rw [he_eq, pow_add]
        · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
          have hne : e % 2 ≠ 0 := fun hc => hpar (beq_iff_eq.mpr hc)
          have he_eq : e = (e / 2 + e / 2) + 1 := by omega
          conv_rhs => rw [he_eq, pow_add, pow_add, pow_one]

lemma fastPow_eq_pow (b e : ℕ) (he : e < 1048576) : fastPow b e = b ^ e :=
  fastPowAux_eq_pow b 20 e (by simpa using he)

/-- Structural modular power `(x ^ s) % M` truncating intermediate bignums at modulus `M`. -/
def powMod (x M : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | s + 1 => (x * powMod x M s) % M

lemma powMod_eq (x M : ℕ) : ∀ s : ℕ, powMod x M s = (x ^ s) % M
  | 0 => by simp [powMod]
  | s + 1 => by
      dsimp [powMod]
      rw [powMod_eq x M s, pow_succ', Nat.mul_mod_mod]

lemma powMod_mod_eq (P M s : ℕ) : powMod (P % M) M s = (P ^ s) % M := by
  rw [powMod_eq, ← Nat.pow_mod]

private lemma mod_pow_div_pow_mod_pow {B a b c : ℕ} (hB : 0 < B) (habc : a + b ≤ c) (X : ℕ) :
    ((X % B ^ c) / B ^ a) % B ^ b = (X / B ^ a) % B ^ b := by
  have hsplit : c = a + (b + (c - a - b)) := by omega
  have hBc : B ^ c = B ^ a * (B ^ b * B ^ (c - a - b)) := by
    conv_lhs => rw [hsplit, pow_add, pow_add]
  have hBa_pos : 0 < B ^ a := Nat.pow_pos hB
  have hX : X = X % B ^ c + (B ^ b * (B ^ (c - a - b) * (X / B ^ c))) * B ^ a := by
    calc
      X = B ^ c * (X / B ^ c) + X % B ^ c := (Nat.div_add_mod X (B ^ c)).symm
      _ = X % B ^ c + (B ^ b * (B ^ (c - a - b) * (X / B ^ c))) * B ^ a := by
            rw [hBc]; ring
  calc
    ((X % B ^ c) / B ^ a) % B ^ b
        = ((X % B ^ c) / B ^ a + B ^ b * (B ^ (c - a - b) * (X / B ^ c))) % B ^ b :=
            (Nat.add_mul_mod_self_left _ _ _).symm
    _ = ((X % B ^ c + (B ^ b * (B ^ (c - a - b) * (X / B ^ c))) * B ^ a) / B ^ a) % B ^ b := by
          rw [Nat.add_mul_div_right _ _ hBa_pos]
    _ = (X / B ^ a) % B ^ b := by rw [← hX]

/-! ## Bounded Representation Counts and Carry-Free Base-`B` Generating Evaluation -/

/-- Exact number of ordered `s`-tuples `(x₀, …, x_{s-1}) ∈ {0, …, K}^s` with `∑ xⱼ^3 = n`. -/
def countBoundedCubes : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => if n = 0 then 1 else 0
  | s + 1, K, n =>
      ∑ i ∈ Finset.range (K + 1),
        if i ^ 3 ≤ n then countBoundedCubes s K (n - i ^ 3) else 0

/-- Pure structural `Nat.rec` evaluator for `∑_{i=0}^K B^(i^3)` (for `K ≤ 100`, `K^3 ≤ 10^6 < 2^20`). -/
def evalCubeBase (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => evalCubeBase B k + fastPow B ((k + 1) ^ 3)

lemma evalCubeBase_eq_sum (B K : ℕ) (hK : K ≤ 100) :
    evalCubeBase B K = ∑ i ∈ Finset.range (K + 1), B ^ (i ^ 3) := by
  induction K with
  | zero => simp [evalCubeBase]
  | succ k ih =>
      have hk : k ≤ 100 := by omega
      have hcube_lt : (k + 1) ^ 3 < 1048576 := by
        have h1 : k + 1 ≤ 100 := hK
        have h2 : (k + 1) ^ 3 ≤ 100 ^ 3 := Nat.pow_le_pow_left h1 3
        omega
      rw [Finset.sum_range_succ, ← ih hk]
      dsimp [evalCubeBase]
      rw [fastPow_eq_pow B ((k + 1) ^ 3) hcube_lt]

theorem pos_countBoundedCubes_iff (s K n : ℕ) :
    0 < countBoundedCubes s K n ↔
      ∃ x : Fin s → ℕ, (∀ j, x j ≤ K) ∧ (∑ j, (x j) ^ 3) = n := by
  induction s generalizing n with
  | zero =>
      dsimp [countBoundedCubes]
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte, Nat.zero_lt_one, true_iff]
        exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩
      · simp only [hn, ↓reduceIte, lt_self_iff_false, false_iff]
        rintro ⟨_x, _hb, hsum⟩
        simp at hsum
        exact hn hsum.symm
  | succ s ih =>
      dsimp [countBoundedCubes]
      constructor
      · intro hpos
        have hne : (∑ i ∈ Finset.range (K + 1),
            if i ^ 3 ≤ n then countBoundedCubes s K (n - i ^ 3) else 0) ≠ 0 :=
          Nat.pos_iff_ne_zero.mp hpos
        obtain ⟨i, hi_mem, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hi_le : i ≤ K := by
          rw [Finset.mem_range] at hi_mem; omega
        by_cases hcube : i ^ 3 ≤ n
        · simp only [hcube, ↓reduceIte] at hi_ne
          rcases (ih (n - i ^ 3)).mp (Nat.pos_of_ne_zero hi_ne) with ⟨x, hx_le, hx_sum⟩
          refine ⟨Fin.cons i x, ?_, ?_⟩
          · intro j
            refine Fin.cases ?_ ?_ j
            · exact hi_le
            · intro j'; exact hx_le j'
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [hx_sum]
            omega
        · simp [hcube] at hi_ne
      · rintro ⟨x, hx_le, hx_sum⟩
        rw [Fin.sum_univ_succ] at hx_sum
        let i := x 0
        have hi_le : i ≤ K := hx_le 0
        have hi_mem : i ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
        have hcube : i ^ 3 ≤ n := by dsimp [i]; omega
        have htail_pos : 0 < countBoundedCubes s K (n - i ^ 3) := by
          rw [ih]
          exact ⟨fun j => x j.succ, fun j => hx_le j.succ, by dsimp [i]; omega⟩
        have hterm_le :
            (if i ^ 3 ≤ n then countBoundedCubes s K (n - i ^ 3) else 0) ≤
              ∑ m ∈ Finset.range (K + 1),
                if m ^ 3 ≤ n then countBoundedCubes s K (n - m ^ 3) else 0 :=
          Finset.single_le_sum
            (f := fun m => if m ^ 3 ≤ n then countBoundedCubes s K (n - m ^ 3) else 0)
            (fun _ _ => Nat.zero_le _) hi_mem
        simp only [hcube, ↓reduceIte] at hterm_le
        exact lt_of_lt_of_le htail_pos hterm_le

lemma countBoundedCubes_eq_zero_of_gt (s K n : ℕ) (hgt : s * K ^ 3 < n) :
    countBoundedCubes s K n = 0 := by
  by_contra hne
  rcases (pos_countBoundedCubes_iff s K n).mp (Nat.pos_of_ne_zero hne) with ⟨x, hx_le, hx_sum⟩
  have hbound : (∑ j : Fin s, (x j) ^ 3) ≤ s * K ^ 3 := by
    calc
      (∑ j : Fin s, (x j) ^ 3) ≤ ∑ _j : Fin s, K ^ 3 := by
        refine Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hx_le j) 3
      _ = s * K ^ 3 := by simp
  omega

lemma sum_countBoundedCubes_mul_pow_raw (B s K : ℕ) :
    (∑ n ∈ Finset.range (s * K ^ 3 + 1), countBoundedCubes s K n * B ^ n) =
      (∑ i ∈ Finset.range (K + 1), B ^ (i ^ 3)) ^ s := by
  induction s with
  | zero =>
      simp [countBoundedCubes]
  | succ s ih =>
      rw [pow_succ' _ s, ← ih]
      calc
        (∑ n ∈ Finset.range ((s + 1) * K ^ 3 + 1), countBoundedCubes (s + 1) K n * B ^ n)
            = ∑ n ∈ Finset.range ((s + 1) * K ^ 3 + 1),
                ∑ i ∈ Finset.range (K + 1),
                  (if i ^ 3 ≤ n then countBoundedCubes s K (n - i ^ 3) else 0) * B ^ n := by
              refine Finset.sum_congr rfl fun n _ => ?_
              dsimp [countBoundedCubes]
              rw [Finset.sum_mul]
        _ = ∑ i ∈ Finset.range (K + 1),
              ∑ n ∈ Finset.range ((s + 1) * K ^ 3 + 1),
                (if i ^ 3 ≤ n then countBoundedCubes s K (n - i ^ 3) else 0) * B ^ n :=
              Finset.sum_comm
        _ = ∑ i ∈ Finset.range (K + 1),
              B ^ (i ^ 3) * (∑ m ∈ Finset.range (s * K ^ 3 + 1), countBoundedCubes s K m * B ^ m) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_le : i ≤ K := by rw [Finset.mem_range] at hi; omega
              have hi3_le : i ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hi_le 3
              have hsplit : (s + 1) * K ^ 3 + 1 = i ^ 3 + ((s + 1) * K ^ 3 + 1 - i ^ 3) := by
                have : K ^ 3 ≤ (s + 1) * K ^ 3 := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
                omega
              rw [hsplit, Finset.sum_range_add]
              have hlow : (∑ x ∈ Finset.range (i ^ 3),
                  (if i ^ 3 ≤ x then countBoundedCubes s K (x - i ^ 3) else 0) * B ^ x) = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                rw [Finset.mem_range] at hx
                have hnot : ¬ (i ^ 3 ≤ x) := by omega
                simp [hnot]
              rw [hlow, zero_add]
              have hrem_ge : s * K ^ 3 + 1 ≤ (s + 1) * K ^ 3 + 1 - i ^ 3 := by
                have : (s + 1) * K ^ 3 = s * K ^ 3 + K ^ 3 := by ring
                omega
              rcases Nat.exists_eq_add_of_le hrem_ge with ⟨extra, hextra⟩
              rw [hextra, Finset.sum_range_add]
              have hhigh : (∑ j ∈ Finset.range extra,
                  (if i ^ 3 ≤ i ^ 3 + (s * K ^ 3 + 1 + j) then
                    countBoundedCubes s K (i ^ 3 + (s * K ^ 3 + 1 + j) - i ^ 3)
                  else 0) * B ^ (i ^ 3 + (s * K ^ 3 + 1 + j))) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                have hle : i ^ 3 ≤ i ^ 3 + (s * K ^ 3 + 1 + j) := Nat.le_add_right _ _
                have hsub : i ^ 3 + (s * K ^ 3 + 1 + j) - i ^ 3 = s * K ^ 3 + 1 + j :=
                  Nat.add_sub_cancel_left _ _
                simp only [hle, ↓reduceIte, hsub]
                rw [countBoundedCubes_eq_zero_of_gt s K (s * K ^ 3 + 1 + j) (by omega), zero_mul]
              rw [hhigh, add_zero, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              have hle : i ^ 3 ≤ i ^ 3 + m := Nat.le_add_right _ _
              simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left]
              rw [pow_add]
              ring
        _ = (∑ i ∈ Finset.range (K + 1), B ^ (i ^ 3)) *
              (∑ m ∈ Finset.range (s * K ^ 3 + 1), countBoundedCubes s K m * B ^ m) := by
              rw [← Finset.sum_mul]

lemma countBoundedCubes_le_pow (s K n : ℕ) :
    countBoundedCubes s K n ≤ (K + 1) ^ s := by
  rcases le_or_gt n (s * K ^ 3) with hle | hgt
  · have hmem : n ∈ Finset.range (s * K ^ 3 + 1) := Finset.mem_range.mpr (by omega)
    have hsum1 := sum_countBoundedCubes_mul_pow_raw 1 s K
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum1
    rw [← hsum1]
    exact Finset.single_le_sum (f := countBoundedCubes s K) (fun _ _ => Nat.zero_le _) hmem
  · rw [countBoundedCubes_eq_zero_of_gt s K n hgt]
    exact Nat.zero_le _

/-! ## Base-`B` Digit Extraction and Precomputed-Square Positivity Stack -/

private lemma sum_lt_pow_base {B : ℕ} (f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ i < m, f i < B) → (∑ i ∈ Finset.range m, f i * B ^ i) < B ^ m
  | 0, _ => by simp
  | m + 1, hf => by
      have hB_pos : 1 ≤ B := by
        have := hf 0 (Nat.succ_pos m); omega
      rw [Finset.sum_range_succ, pow_succ']
      have ih := sum_lt_pow_base f m (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      have hfm : f m ≤ B - 1 := by
        have := hf m (Nat.lt_succ_self m); omega
      have hmul : f m * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right (B ^ m) hfm
      have htot : (B ^ m - 1) + (B - 1) * B ^ m + 1 = B * B ^ m := by
        have hp : 1 ≤ B ^ m := Nat.one_le_pow m B hB_pos
        zify [hB_pos, hp]
        ring
      omega

private lemma extract_digit_finset_sum {B D m : ℕ} (f : ℕ → ℕ)
    (hm : m ≤ D) (hf : ∀ i ≤ D, f i < B) :
    ((∑ i ∈ Finset.range (D + 1), f i * B ^ i) / B ^ m) % B = f m := by
  have hB_pos : 0 < B := by have := hf 0 (Nat.zero_le D); omega
  have hBm_pos : 0 < B ^ m := Nat.pow_pos hB_pos
  have hsplit1 : D + 1 = m + (1 + (D - m)) := by omega
  rw [hsplit1, Finset.sum_range_add]
  let low := ∑ i ∈ Finset.range m, f i * B ^ i
  have hlow_lt : low < B ^ m :=
    sum_lt_pow_base f m (fun i hi => hf i (by omega))
  rw [Finset.sum_range_add, Finset.sum_range_one]
  simp only [Nat.add_zero]
  let high := ∑ j ∈ Finset.range (D - m), f (m + 1 + j) * B ^ j
  have hhigh_eq :
      (∑ j ∈ Finset.range (D - m), f (m + (1 + j)) * B ^ (m + (1 + j))) =
        B ^ m * (B * high) := by
    dsimp [high]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : m + (1 + j) = m + 1 + j := by omega
    rw [hexp, pow_add, pow_add, pow_one]
    ring
  rw [hhigh_eq]
  have htot :
      low + (f m * B ^ m + B ^ m * (B * high)) =
        low + (f m + B * high) * B ^ m := by ring
  change ((low + (f m * B ^ m + B ^ m * (B * high))) / B ^ m) % B = f m
  rw [htot, Nat.add_mul_div_right _ _ hBm_pos, Nat.div_eq_zero_iff.mpr (Or.inr hlow_lt), zero_add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf m hm)]

/-- Exact base-`B` digit extraction for `countBoundedCubes s K n` whenever `(K + 1)^s < B` and
`K ≤ 100`. -/
theorem evalCubeBase_digit_eq_count {B s K n : ℕ} (hK : K ≤ 100) (hB : (K + 1) ^ s < B) :
    (((evalCubeBase B K) ^ s) / B ^ n) % B = countBoundedCubes s K n := by
  rw [evalCubeBase_eq_sum B K hK, ← sum_countBoundedCubes_mul_pow_raw B s K]
  rcases le_or_gt n (s * K ^ 3) with hle | hgt
  · exact extract_digit_finset_sum (countBoundedCubes s K) hle
      (fun i _ => lt_of_le_of_lt (countBoundedCubes_le_pow s K i) hB)
  · have hsum_lt :
        (∑ i ∈ Finset.range (s * K ^ 3 + 1), countBoundedCubes s K i * B ^ i) < B ^ n := by
      have h1 :
          (∑ i ∈ Finset.range (s * K ^ 3 + 1), countBoundedCubes s K i * B ^ i) <
            B ^ (s * K ^ 3 + 1) :=
        sum_lt_pow_base (countBoundedCubes s K) (s * K ^ 3 + 1)
          (fun i _ => lt_of_le_of_lt (countBoundedCubes_le_pow s K i) hB)
      have hB1 : 1 ≤ B := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hB1 (by omega))
    rw [Nat.div_eq_zero_iff.mpr (Or.inr hsum_lt), Nat.zero_mod,
      countBoundedCubes_eq_zero_of_gt s K n hgt]

/-- Sound and complete single-integer `IsSumOfCubes s n` test when `K ≤ 100`, `n < (K + 1)^3`, and
`(K + 1)^s < B`. -/
theorem isSumOfCubes_iff_digit_pos {B s K n : ℕ}
    (hK : K ≤ 100) (hB : (K + 1) ^ s < B) (hn : n < (K + 1) ^ 3) :
    IsSumOfCubes s n ↔ 0 < (((evalCubeBase B K) ^ s) / B ^ n) % B := by
  rw [evalCubeBase_digit_eq_count hK hB, pos_countBoundedCubes_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun j => ?_, hx⟩
    by_contra hgt
    have hK1 : K + 1 ≤ x j := by omega
    have hpow : (K + 1) ^ 3 ≤ (x j) ^ 3 := Nat.pow_le_pow_left hK1 3
    have hle_sum : (x j) ^ 3 ≤ ∑ i : Fin s, (x i) ^ 3 :=
      Finset.single_le_sum (f := fun i : Fin s => (x i) ^ 3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · rintro ⟨x, _hle, hx⟩
    exact ⟨x, hx⟩

/-- Truncated single-integer zero-digit test computing modulo `B^(n + 1)`. -/
def checkSingleDigitZero (B s K n : ℕ) : Bool :=
  let Bn := fastPow B n
  let M := Bn * B
  let Ps := powMod ((evalCubeBase B K) % M) M s
  ((Ps / Bn) % B) == 0

theorem not_isSumOfCubes_of_checkSingleDigitZero {B s K n : ℕ}
    (hK : K ≤ 100) (hB : (K + 1) ^ s < B) (hn : n < (K + 1) ^ 3)
    (hcert : checkSingleDigitZero B s K n = true) :
    ¬ IsSumOfCubes s n := by
  have hn_lt : n < 1048576 := by
    have h1 : K + 1 ≤ 101 := by omega
    have h2 : (K + 1) ^ 3 ≤ 101 ^ 3 := Nat.pow_le_pow_left h1 3
    omega
  have hB_pos : 0 < B := by omega
  dsimp [checkSingleDigitZero] at hcert
  rw [beq_iff_eq] at hcert
  rw [fastPow_eq_pow B n hn_lt, powMod_mod_eq, ← pow_succ] at hcert
  have htrunc := mod_pow_div_pow_mod_pow (B := B) (a := n) (b := 1) (c := n + 1)
    hB_pos le_rfl ((evalCubeBase B K) ^ s)
  simp only [pow_one] at htrunc
  rw [htrunc] at hcert
  rw [isSumOfCubes_iff_digit_pos hK hB hn]
  omega

/-- Precomputed tower `[B^(2^(d-1)), …, B^2, B^1]` built with `d` multiplications total. -/
inductive PowStack : Type
  | nil : PowStack
  | cons : ℕ → PowStack → PowStack

/-- Tail-recursively build `[B^(2^(d-1)), …, B^2, B^1]` in `d` squarings. -/
def pushSquares (cur : ℕ) : ℕ → PowStack → PowStack
  | 0, acc => acc
  | k + 1, acc => pushSquares (cur * cur) k (.cons cur acc)

/-- Structural divide-and-conquer positivity checker over `2^d` base-`B` digits. -/
def checkStack (B : ℕ) : PowStack → ℕ → Bool
  | .nil, v => Nat.ble 1 (v % B)
  | .cons Bhalf rest, v =>
      Bool.and (checkStack B rest (v % Bhalf)) (checkStack B rest (v / Bhalf))

inductive ValidPowStack (B : ℕ) : ℕ → PowStack → Prop
  | nil : ValidPowStack B 0 .nil
  | cons {d : ℕ} {rest : PowStack} :
      ValidPowStack B d rest → ValidPowStack B (d + 1) (.cons (B ^ (2 ^ d)) rest)

private lemma validPowStack_pushSquares (B : ℕ) :
    ∀ (k m : ℕ) (cur : ℕ) (acc : PowStack),
      cur = B ^ (2 ^ m) → ValidPowStack B m acc →
      ValidPowStack B (m + k) (pushSquares cur k acc)
  | 0, m, _cur, acc, _hcur, hacc => by simpa [pushSquares] using hacc
  | k + 1, m, cur, acc, hcur, hacc => by
      dsimp [pushSquares]
      have hnext_acc : ValidPowStack B (m + 1) (.cons cur acc) := by
        rw [hcur]; exact ValidPowStack.cons hacc
      have hnext_cur : cur * cur = B ^ (2 ^ (m + 1)) := by
        rw [hcur, ← pow_add, pow_succ', two_mul]
      have ih := validPowStack_pushSquares B k (m + 1) (cur * cur) (.cons cur acc)
        hnext_cur hnext_acc
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih

lemma validPowStack_init (B d : ℕ) : ValidPowStack B d (pushSquares B d .nil) := by
  have h := validPowStack_pushSquares B d 0 B .nil (by simp) ValidPowStack.nil
  simpa using h

theorem checkStack_sound {B : ℕ} (hB : 0 < B) {d : ℕ} {st : PowStack}
    (hst : ValidPowStack B d st) :
    ∀ (v : ℕ), checkStack B st v = true → ∀ j < 2 ^ d, 0 < (v / B ^ j) % B := by
  induction hst with
  | nil =>
      intro v h j hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      dsimp [checkStack] at h
      rw [Nat.ble_eq] at h
      simp only [pow_zero, Nat.div_one]
      omega
  | @cons d rest _hrest ih =>
      intro v h j hj
      dsimp [checkStack] at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨hL, hR⟩
      let m := 2 ^ d
      have hj2 : j < m + m := by
        have : 2 ^ (d + 1) = m + m := by dsimp [m]; rw [pow_succ', two_mul]
        omega
      rcases lt_or_ge j m with hj_lt | hj_ge
      · have hpos := ih (v % B ^ m) hL j hj_lt
        have htrunc := mod_pow_div_pow_mod_pow (B := B) (a := j) (b := 1) (c := m)
          hB (by omega) v
        simp only [pow_one] at htrunc
        rw [htrunc] at hpos
        exact hpos
      · have hpos := ih (v / B ^ m) hR (j - m) (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_add, show m + (j - m) = j by omega] at hpos
        exact hpos

/-- Shared two-block certificate evaluator over `[A₁, A₁ + 2^d)` and `[A₂, A₂ + 2^d)` (`A₁ ≤ A₂`),
truncating all polynomial powers modulo `B^(A₂ + 2^d)`. -/
def checkTwoCubeBlocks (B s K d A₁ A₂ : ℕ) : Bool :=
  let st := pushSquares B d .nil
  let BA₁ := fastPow B A₁
  let BA₂ := fastPow B A₂
  let BL := fastPow B (fastPow 2 d)
  let M := BA₂ * BL
  let Ps := powMod ((evalCubeBase B K) % M) M s
  Bool.and (checkStack B st ((Ps / BA₁) % BL)) (checkStack B st ((Ps / BA₂) % BL))

theorem all_isSumOfCubes_of_two_pow2_blocks {B s K d A₁ A₂ : ℕ}
    (hK : K ≤ 100) (hB : (K + 1) ^ s < B) (hd : d < 20)
    (hA₁₂ : A₁ ≤ A₂) (hA₂_lt : A₂ < 1048576) (h2d_lt : 2 ^ d < 1048576)
    (hgap : A₂ ≤ A₁ + 2 ^ d) (hhi : A₂ + 2 ^ d ≤ (K + 1) ^ 3)
    (hcert : checkTwoCubeBlocks B s K d A₁ A₂ = true) :
    ∀ n : ℕ, A₁ ≤ n → n < A₂ + 2 ^ d → IsSumOfCubes s n := by
  have hB_pos : 0 < B := by omega
  have hA₁_lt : A₁ < 1048576 := lt_of_le_of_lt hA₁₂ hA₂_lt
  have hd_lt : d < 1048576 := by omega
  dsimp [checkTwoCubeBlocks] at hcert
  rw [fastPow_eq_pow 2 d hd_lt, fastPow_eq_pow B A₁ hA₁_lt, fastPow_eq_pow B A₂ hA₂_lt,
    fastPow_eq_pow B (2 ^ d) h2d_lt, powMod_mod_eq, ← pow_add, Bool.and_eq_true] at hcert
  rcases hcert with ⟨hL, hR⟩
  have htruncL := mod_pow_div_pow_mod_pow (B := B) (a := A₁) (b := 2 ^ d) (c := A₂ + 2 ^ d)
    hB_pos (by omega) ((evalCubeBase B K) ^ s)
  have htruncR := mod_pow_div_pow_mod_pow (B := B) (a := A₂) (b := 2 ^ d) (c := A₂ + 2 ^ d)
    hB_pos le_rfl ((evalCubeBase B K) ^ s)
  rw [htruncL] at hL
  rw [htruncR] at hR
  intro n hlo hlt
  rw [isSumOfCubes_iff_digit_pos hK hB (lt_of_lt_of_le hlt hhi)]
  rcases lt_or_ge n (A₁ + 2 ^ d) with hn1 | hn2
  · have hpos := checkStack_sound hB_pos (validPowStack_init B d) _ hL (n - A₁) (by omega)
    have ht := mod_pow_div_pow_mod_pow (B := B) (a := n - A₁) (b := 1) (c := 2 ^ d)
      hB_pos (by omega) (((evalCubeBase B K) ^ s) / B ^ A₁)
    simp only [pow_one] at ht
    rw [ht, Nat.div_div_eq_div_mul, ← pow_add, show A₁ + (n - A₁) = n by omega] at hpos
    exact hpos
  · have hpos := checkStack_sound hB_pos (validPowStack_init B d) _ hR (n - A₂) (by omega)
    have ht := mod_pow_div_pow_mod_pow (B := B) (a := n - A₂) (b := 1) (c := 2 ^ d)
      hB_pos (by omega) (((evalCubeBase B K) ^ s) / B ^ A₂)
    simp only [pow_one] at ht
    rw [ht, Nat.div_div_eq_div_mul, ← pow_add, show A₂ + (n - A₂) = n by omega] at hpos
    exact hpos

/-! ## Pure-Kernel Certifications of Sharp Eight-, Seven-, and Six-Cube Thresholds -/

/-- **Wieferich–Kempner Nine-Cube Exceptions (`23` and `239`)**:
Neither `23` nor `239` is a sum of at most eight positive cubes. -/
theorem not_isSumOfCubes_eight_23_and_239 :
    ¬ IsSumOfCubes 8 23 ∧ ¬ IsSumOfCubes 8 239 :=
  ⟨not_isSumOfCubes_of_checkSingleDigitZero (B := 5764802) (s := 8) (K := 6) (n := 23)
    (by norm_num) (by norm_num) (by norm_num) rfl,
   not_isSumOfCubes_of_checkSingleDigitZero (B := 5764802) (s := 8) (K := 6) (n := 239)
    (by norm_num) (by norm_num) (by norm_num) rfl⟩

/-- **Siksek's Sharp Seven-Cube Threshold (`454`)**:
`454` is not a sum of at most seven positive cubes, whereas every integer `n ∈ [455, 8042]` is a
sum of at most seven positive cubes. -/
theorem siksek_seven_cubes_sharp_threshold_454 :
    ¬ IsSumOfCubes 7 454 ∧ ∀ n : ℕ, 455 ≤ n → n ≤ 8042 → IsSumOfCubes 7 n := by
  refine ⟨not_isSumOfCubes_of_checkSingleDigitZero (B := 2097153) (s := 7) (K := 7) (n := 454)
    (by norm_num) (by norm_num) (by norm_num) rfl, ?_⟩
  have hcov := all_isSumOfCubes_of_two_pow2_blocks (B := 1801088542) (s := 7) (K := 20)
    (d := 12) (A₁ := 455) (A₂ := 3947)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl
  intro n hlo hhi
  exact hcov n hlo (by norm_num at *; omega)

/-- **Jacobi's 1851 Sharp Six-Cube Threshold (`8042`)**:
`8042` is not a sum of at most six positive cubes. -/
theorem not_isSumOfCubes_six_8042 : ¬ IsSumOfCubes 6 8042 :=
  not_isSumOfCubes_of_checkSingleDigitZero (B := 85766122) (s := 6) (K := 20) (n := 8042)
    (by norm_num) (by norm_num) (by norm_num) rfl

/-- **Kernel-Certified Eightfold Six-Cube Base Window `[8043, 64336]`**:
Every integer `n ∈ [8043, 64336]` (`64336 = 8 * 8042`) is a sum of at most six positive cubes. -/
theorem isSumOfCubes_six_8043_to_64336 :
    ∀ n : ℕ, 8043 ≤ n → n ≤ 64336 → IsSumOfCubes 6 n := by
  have hcov := all_isSumOfCubes_of_two_pow2_blocks (B := 4750104242) (s := 6) (K := 40)
    (d := 15) (A₁ := 8043) (A₂ := 31569)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl
  intro n hlo hhi
  exact hcov n hlo (by norm_num at *; omega)

end TruthMines.WaringPositiveCubes
