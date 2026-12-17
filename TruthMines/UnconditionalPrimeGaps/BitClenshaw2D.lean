import TruthMines.UnconditionalPrimeGaps.BitClenshaw

/-!
# Bit-Packed 2D Clenshaw Affine Chebyshev Shift-Separation Verifier (`BitClenshaw2D`)

Certifies rank-`R` 1D-separated Chebyshev approximations
`|P(a + b) - ∑_{(u, v) ∈ uvs} U(a) * V(b)| ≤ eps * 2^(-S)` on `[0, A] × [0, B_len]`
for a global 1D Chebyshev polynomial `P` on `[0, L]` (`A + B_len ≤ L`), using bit-packed
2D Chebyshev rows (`List (ℕ × ℕ)`) and exact overflow-checked 2D Clenshaw evaluation.
-/

set_option autoImplicit false

open scoped BigOperators
open Set

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: 1D Bit-Lane Helpers -/

private lemma shiftRight_eq_div (V s : ℕ) : V >>> s = V / 2 ^ s :=
  Nat.shiftRight_eq_div_pow V s

private lemma shiftLeft_eq_mul (V s : ℕ) : V <<< s = V * 2 ^ s :=
  Nat.shiftLeft_eq V s

private lemma sub_shiftRight_shiftLeft (B V : ℕ) :
    V - ((V >>> B) <<< B) = V % 2 ^ B := by
  rw [shiftRight_eq_div, shiftLeft_eq_mul]
  have h := Nat.div_add_mod V (2 ^ B)
  have hmul : V / 2 ^ B * 2 ^ B = 2 ^ B * (V / 2 ^ B) := Nat.mul_comm _ _
  omega

private lemma bitLane_zero (B V : ℕ) : bitLane B 0 V = V % 2 ^ B := by
  simp [bitLane]

private lemma bitLane_succ (B k V : ℕ) :
    bitLane B (k + 1) V = bitLane B k (V >>> B) := by
  simp only [bitLane, shiftRight_eq_div]
  rw [Nat.div_div_eq_div_mul, ← pow_add, show B + k * B = (k + 1) * B by ring]

private lemma bitLane_ge_zero {B n m V : ℕ} (h : PackedWF B n m V) {k : ℕ} (hk : n ≤ k) :
    bitLane B k V = 0 := by
  unfold bitLane
  rw [shiftRight_eq_div]
  have hpow : 2 ^ (n * B) ≤ 2 ^ (k * B) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right B hk)
  have hlt : V < 2 ^ (k * B) := lt_of_lt_of_le h.1 hpow
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

private lemma bitLane_shiftLeft_one (B V k : ℕ) :
    bitLane B k (V <<< B) = if k = 0 then 0 else bitLane B (k - 1) V := by
  cases k with
  | zero =>
      simp [bitLane, shiftLeft_eq_mul]
  | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, bitLane,
        shiftLeft_eq_mul, shiftRight_eq_div]
      rw [show (k + 1) * B = B + k * B by ring, pow_add,
        ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]

private lemma bitLane_shiftRight_one (B V k : ℕ) :
    bitLane B k (V >>> B) = bitLane B (k + 1) V :=
  (bitLane_succ B k V).symm

private lemma packed_eq_sum_lanes (B : ℕ) :
    ∀ (n V : ℕ), V < 2 ^ (n * B) →
      V = ∑ k ∈ Finset.range n, bitLane B k V * 2 ^ (k * B)
  | 0, V, hV => by
      simp only [Nat.zero_mul, pow_zero] at hV
      simp [show V = 0 by omega]
  | n + 1, V, hV => by
      have hdiv_lt : V / 2 ^ B < 2 ^ (n * B) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        rwa [← pow_add, show n * B + B = (n + 1) * B by ring]
      have ih := packed_eq_sum_lanes B n (V / 2 ^ B) hdiv_lt
      have hdecomp : V = V % 2 ^ B + 2 ^ B * (V / 2 ^ B) := by
        have := Nat.div_add_mod V (2 ^ B); omega
      rw [Finset.sum_range_succ', bitLane_zero, Nat.zero_mul, pow_zero, Nat.mul_one]
      conv_lhs => rw [hdecomp, ih]
      rw [Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [bitLane_succ, shiftRight_eq_div]
      rw [show (k + 1) * B = B + k * B by ring, pow_add]
      ring

private lemma bitLane_sum_of_lt (B : ℕ) :
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ k < n, f k < 2 ^ B) →
      ∀ k : ℕ, bitLane B k (∑ j ∈ Finset.range n, f j * 2 ^ (j * B)) =
        if k < n then f k else 0
  | 0, f, _, k => by simp [bitLane]
  | n + 1, f, hf, k => by
      have hsum :
          (∑ j ∈ Finset.range (n + 1), f j * 2 ^ (j * B)) =
            f 0 + 2 ^ B * (∑ j ∈ Finset.range n, f (j + 1) * 2 ^ (j * B)) := by
        rw [Finset.sum_range_succ', Nat.zero_mul, pow_zero, Nat.mul_one, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (j + 1) * B = B + j * B by ring, pow_add]
        ring
      have hf0 : f 0 < 2 ^ B := hf 0 (Nat.zero_lt_succ n)
      cases k with
      | zero =>
          rw [hsum, bitLane_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
          simp
      | succ k =>
          rw [bitLane_succ, hsum, shiftRight_eq_div,
            Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hf0, Nat.zero_add]
          rw [bitLane_sum_of_lt B n (fun j => f (j + 1)) (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)) k]
          by_cases hk : k < n
          · simp [hk, Nat.succ_lt_succ hk]
          · simp [hk, show ¬ (k + 1 < n + 1) by omega]

private lemma sum_lanes_lt_pow (B : ℕ) :
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ k < n, f k < 2 ^ B) →
      (∑ j ∈ Finset.range n, f j * 2 ^ (j * B)) < 2 ^ (n * B)
  | 0, _, _ => by simp
  | n + 1, f, hf => by
      have hsum :
          (∑ j ∈ Finset.range (n + 1), f j * 2 ^ (j * B)) =
            f 0 + 2 ^ B * (∑ j ∈ Finset.range n, f (j + 1) * 2 ^ (j * B)) := by
        rw [Finset.sum_range_succ', Nat.zero_mul, pow_zero, Nat.mul_one, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (j + 1) * B = B + j * B by ring, pow_add]
        ring
      have ih := sum_lanes_lt_pow B n (fun j => f (j + 1)) (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
      have hf0 : f 0 < 2 ^ B := hf 0 (Nat.zero_lt_succ n)
      rw [hsum, show (n + 1) * B = B + n * B by ring, pow_add]
      nlinarith

private lemma packedWF_add {B n m1 m2 V W : ℕ}
    (hV : PackedWF B n m1 V) (hW : PackedWF B n m2 W) (hcap : m1 + m2 < 2 ^ B) :
    PackedWF B n (m1 + m2) (V + W) ∧
      ∀ k : ℕ, bitLane B k (V + W) = bitLane B k V + bitLane B k W := by
  have hsum : V + W = ∑ j ∈ Finset.range n, (bitLane B j V + bitLane B j W) * 2 ^ (j * B) := by
    conv_lhs => rw [packed_eq_sum_lanes B n V hV.1, packed_eq_sum_lanes B n W hW.1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hlt : ∀ j < n, bitLane B j V + bitLane B j W < 2 ^ B := fun j _ =>
    lt_of_le_of_lt (Nat.add_le_add (hV.2 j) (hW.2 j)) hcap
  have hlane : ∀ k : ℕ, bitLane B k (V + W) = bitLane B k V + bitLane B k W := by
    intro k
    rw [hsum, bitLane_sum_of_lt B n _ hlt k]
    by_cases hk : k < n
    · simp [hk]
    · simp [hk, bitLane_ge_zero hV (Nat.le_of_not_lt hk), bitLane_ge_zero hW (Nat.le_of_not_lt hk)]
  refine ⟨⟨?_, ?_⟩, hlane⟩
  · rw [hsum]; exact sum_lanes_lt_pow B n _ hlt
  · intro k; rw [hlane k]; exact Nat.add_le_add (hV.2 k) (hW.2 k)

private lemma packedWF_mul {B n m c V : ℕ}
    (hV : PackedWF B n m V) (hcap : c * m < 2 ^ B) :
    PackedWF B n (c * m) (c * V) ∧
      ∀ k : ℕ, bitLane B k (c * V) = c * bitLane B k V := by
  have hsum : c * V = ∑ j ∈ Finset.range n, (c * bitLane B j V) * 2 ^ (j * B) := by
    conv_lhs => rw [packed_eq_sum_lanes B n V hV.1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hlt : ∀ j < n, c * bitLane B j V < 2 ^ B := fun j _ =>
    lt_of_le_of_lt (Nat.mul_le_mul_left c (hV.2 j)) hcap
  have hlane : ∀ k : ℕ, bitLane B k (c * V) = c * bitLane B k V := by
    intro k
    rw [hsum, bitLane_sum_of_lt B n _ hlt k]
    by_cases hk : k < n
    · simp [hk]
    · simp [hk, bitLane_ge_zero hV (Nat.le_of_not_lt hk)]
  refine ⟨⟨?_, ?_⟩, hlane⟩
  · rw [hsum]; exact sum_lanes_lt_pow B n _ hlt
  · intro k; rw [hlane k]; exact Nat.mul_le_mul_left c (hV.2 k)

private lemma packedWF_const {B n m c : ℕ} (hn : 0 < n) (hc : c ≤ m) (hcap : m < 2 ^ B) :
    PackedWF B n m c ∧ ∀ k : ℕ, bitLane B k c = if k = 0 then c else 0 := by
  have hc_lt : c < 2 ^ B := lt_of_le_of_lt hc hcap
  have hpow : 2 ^ B ≤ 2 ^ (n * B) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hlane : ∀ k : ℕ, bitLane B k c = if k = 0 then c else 0 := by
    intro k
    cases k with
    | zero => simp [bitLane_zero, Nat.mod_eq_of_lt hc_lt]
    | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, bitLane, shiftRight_eq_div]
        have hpk : 2 ^ B ≤ 2 ^ ((k + 1) * B) :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le hc_lt hpk), Nat.zero_mod]
  refine ⟨⟨lt_of_lt_of_le hc_lt hpow, ?_⟩, hlane⟩
  intro k; rw [hlane k]; split_ifs <;> omega

private lemma packedWF_weaken_n {B n n' m V : ℕ} (hV : PackedWF B n m V) (hn : n ≤ n') :
    PackedWF B n' m V :=
  ⟨lt_of_lt_of_le hV.1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right B hn)), hV.2⟩

private lemma packedWF_weaken_m {B n m m' V : ℕ} (hV : PackedWF B n m V) (hm : m ≤ m') :
    PackedWF B n m' V :=
  ⟨hV.1, fun k => le_trans (hV.2 k) hm⟩

private lemma evalPacked_weaken_n {B n n' m V : ℕ} (hV : PackedWF B n m V) (hn : n ≤ n') (z : ℝ) :
    evalPacked B n' V z = evalPacked B n V z := by
  unfold evalPacked
  symm
  refine Finset.sum_subset (Finset.range_mono hn) ?_
  intro k _ hk
  simp only [Finset.mem_range, not_lt] at hk
  rw [bitLane_ge_zero hV hk, Nat.cast_zero, zero_mul]

private lemma evalPacked_add {B n m1 m2 V W : ℕ}
    (hV : PackedWF B n m1 V) (hW : PackedWF B n m2 W) (hcap : m1 + m2 < 2 ^ B) (z : ℝ) :
    evalPacked B n (V + W) z = evalPacked B n V z + evalPacked B n W z := by
  have h := (packedWF_add hV hW hcap).2
  unfold evalPacked
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h k]; push_cast; ring

private lemma evalPacked_mul {B n m c V : ℕ}
    (hV : PackedWF B n m V) (hcap : c * m < 2 ^ B) (z : ℝ) :
    evalPacked B n (c * V) z = (c : ℝ) * evalPacked B n V z := by
  have h := (packedWF_mul hV hcap).2
  unfold evalPacked
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h k]; push_cast; ring

private lemma evalPacked_const {B n m c : ℕ} (hn : 0 < n) (hc : c ≤ m) (hcap : m < 2 ^ B) (z : ℝ) :
    evalPacked B n c z = (c : ℝ) := by
  have h := (packedWF_const hn hc hcap).2
  unfold evalPacked
  rw [Finset.sum_eq_single 0]
  · rw [h 0]; simp [chebT]
  · intro k _ hk; rw [h k]; simp [hk]
  · intro h0; exact absurd (Finset.mem_range.mpr hn) h0

private lemma packedWF_mul2ZPacked {B n m V : ℕ}
    (hV : PackedWF B n m V) (hcap : 3 * m < 2 ^ B) :
    PackedWF B (n + 1) (3 * m) (mul2ZPacked B V) ∧
      ∀ z : ℝ, evalPacked B (n + 1) (mul2ZPacked B V) z = 2 * z * evalPacked B n V z := by
  have hm_lt : m < 2 ^ B := by omega
  have hShL : PackedWF B (n + 1) m (V <<< B) := by
    refine ⟨?_, ?_⟩
    · rw [shiftLeft_eq_mul, show (n + 1) * B = n * B + B by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hV.1 (by positivity)
    · intro k; rw [bitLane_shiftLeft_one]; split_ifs
      · exact Nat.zero_le _
      · exact hV.2 _
  have hShR : PackedWF B (n + 1) m (V >>> B) := by
    refine ⟨?_, ?_⟩
    · rw [shiftRight_eq_div]
      have hle : V / 2 ^ B ≤ V := Nat.div_le_self V _
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hV.1
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right B (Nat.le_succ n))))
    · intro k; rw [bitLane_shiftRight_one]; exact hV.2 _
  have hv0_eq : V - ((V >>> B) <<< B) = bitLane B 0 V := by
    rw [sub_shiftRight_shiftLeft, bitLane_zero]
  have hv0_le : bitLane B 0 V ≤ m := hV.2 0
  have hv0_wf : PackedWF B n m (bitLane B 0 V) → True := fun _ => trivial
  have hV0ShL : PackedWF B (n + 1) m ((V - ((V >>> B) <<< B)) <<< B) := by
    rw [hv0_eq]
    refine ⟨?_, ?_⟩
    · rw [shiftLeft_eq_mul, show (n + 1) * B = B + n * B by ring, pow_add]
      cases n with
      | zero =>
          rw [bitLane_ge_zero hV le_rfl, Nat.zero_mul]
          positivity
      | succ n' =>
          have hv0_lt : bitLane B 0 V < 2 ^ B := lt_of_le_of_lt hv0_le hm_lt
          have h1 : 2 ^ B ≤ 2 ^ ((n' + 1) * B) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)
          have h2 : bitLane B 0 V * 2 ^ B < 2 ^ B * 2 ^ B :=
            Nat.mul_lt_mul_of_pos_right hv0_lt (by positivity)
          have h3 : 2 ^ B * 2 ^ B ≤ 2 ^ B * 2 ^ ((n' + 1) * B) :=
            Nat.mul_le_mul_left (2 ^ B) h1
          exact lt_of_lt_of_le h2 h3
    · intro k
      rw [bitLane_shiftLeft_one]
      split_ifs with hk0
      · exact Nat.zero_le _
      · have h0 := (packedWF_const (n := 1) (m := m) (c := bitLane B 0 V) Nat.zero_lt_one hv0_le hm_lt).2
        rw [h0 (k - 1)]
        split_ifs <;> omega
  have h12 := packedWF_add hShL hShR (by omega : m + m < 2 ^ B)
  have h123 := packedWF_add h12.1 hV0ShL (by omega : m + m + m < 2 ^ B)
  have hwf : PackedWF B (n + 1) (3 * m) (mul2ZPacked B V) := by
    unfold mul2ZPacked
    exact packedWF_weaken_m h123.1 (by omega)
  refine ⟨hwf, fun z => ?_⟩
  unfold mul2ZPacked
  rw [evalPacked_add h12.1 hV0ShL (by omega), evalPacked_add hShL hShR (by omega)]
  -- Compute each of the 3 pieces directly from lanes:
  have h_shL : evalPacked B (n + 1) (V <<< B) z =
      ∑ k ∈ Finset.range n, (bitLane B k V : ℝ) * chebT (k + 1) z := by
    unfold evalPacked
    rw [Finset.sum_range_succ']
    simp only [bitLane_shiftLeft_one, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero,
      Nat.succ_ne_zero, Nat.add_sub_cancel]
  have h_shR : evalPacked B (n + 1) (V >>> B) z =
      ∑ k ∈ Finset.range n, (bitLane B (k + 1) V : ℝ) * chebT k z := by
    unfold evalPacked
    rw [Finset.sum_range_succ]
    have htop : bitLane B n (V >>> B) = 0 := by
      rw [bitLane_shiftRight_one]
      exact bitLane_ge_zero hV (Nat.le_succ n)
    rw [htop, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => by rw [bitLane_shiftRight_one]
  have h_v0 : evalPacked B (n + 1) ((V - ((V >>> B) <<< B)) <<< B) z =
      (bitLane B 0 V : ℝ) * chebT 1 z := by
    unfold evalPacked
    rw [hv0_eq]
    have h0 := (packedWF_const (n := 1) (m := m) (c := bitLane B 0 V) Nat.zero_lt_one hv0_le hm_lt).2
    rw [Finset.sum_range_succ']
    simp only [bitLane_shiftLeft_one, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero,
      Nat.succ_ne_zero, Nat.add_sub_cancel]
    cases n with
    | zero =>
        simp [bitLane_ge_zero hV le_rfl]
    | succ n' =>
        rw [Finset.sum_eq_single 0]
        · rw [h0 0]; simp
        · intro k _ hk; rw [h0 k]; simp [hk]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n')) hmem
  rw [h_shL, h_shR, h_v0]
  -- Compare with `2 * z * evalPacked B n V z`:
  cases n with
  | zero =>
      simp [evalPacked, bitLane_ge_zero hV le_rfl]
  | succ n' =>
      have h_shR_shift :
          (∑ k ∈ Finset.range (n' + 1), (bitLane B (k + 1) V : ℝ) * chebT k z) =
            ∑ k ∈ Finset.range n', (bitLane B (k + 1) V : ℝ) * chebT k z := by
        rw [Finset.sum_range_succ, bitLane_ge_zero hV le_rfl, Nat.cast_zero, zero_mul, add_zero]
      rw [h_shR_shift]
      unfold evalPacked
      rw [Finset.mul_sum]
      rw [Finset.sum_range_succ' (n := n'), Finset.sum_range_succ' (n := n')]
      have hT0 : 2 * z * ((bitLane B 0 V : ℝ) * chebT 0 z) =
          (bitLane B 0 V : ℝ) * chebT 1 z + (bitLane B 0 V : ℝ) * chebT 1 z := by
        simp [chebT]; ring
      have hTk : ∀ k : ℕ, 2 * z * ((bitLane B (k + 1) V : ℝ) * chebT (k + 1) z) =
          (bitLane B (k + 1) V : ℝ) * chebT (k + 2) z + (bitLane B (k + 1) V : ℝ) * chebT k z := by
        intro k
        have hrec := chebT_add_two k z
        nlinarith
      simp only [hTk, Finset.sum_add_distrib, hT0]
      ring


private lemma packedWF_zero (B n m : ℕ) : PackedWF B n m 0 :=
  ⟨by positivity, fun k => by simp [bitLane]⟩

private lemma evalPacked_zero (B n : ℕ) (z : ℝ) : evalPacked B n 0 z = 0 := by
  simp [evalPacked, bitLane]

/-! ## Section 2: 2D Bit-Packed Row Primitives -/

def rowsAdd : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], bs => bs
  | as, [] => as
  | (ap, an) :: as, (bp, bn) :: bs => (ap + bp, an + bn) :: rowsAdd as bs

def rowsScale (c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (vp, vn) :: rs => (c * vp, c * vn) :: rowsScale c rs

def rowsNeg : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (vp, vn) :: rs => (vn, vp) :: rowsNeg rs

def rowsMul2X : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (vp0, vn0) :: rs =>
      rowsAdd rs ((0, 0) :: (2 * vp0, 2 * vn0) :: rs)

def rowsMul2Y (B : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (vp, vn) :: rs => (mul2ZPacked B vp, mul2ZPacked B vn) :: rowsMul2Y B rs

def rowsMul2Aff (B : ℕ) (p0 px py : ℤ) (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let t0 := rowsScale (2 * p0.natAbs) (if p0 < 0 then rowsNeg rows else rows)
  let tx := rowsScale px.natAbs (rowsMul2X (if px < 0 then rowsNeg rows else rows))
  let ty := rowsScale py.natAbs (rowsMul2Y B (if py < 0 then rowsNeg rows else rows))
  rowsAdd t0 (rowsAdd tx ty)

def rowsAddConst (cTerm : ℕ) (neg : Bool) (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let pair := if neg then (0, cTerm) else (cTerm, 0)
  rowsAdd rows [pair]

/-- Overflow-checked 2D bit-packed Clenshaw loop over the reversed tail `[c_d, ..., c_1]`. -/
def clenshaw2DGo (B lim : ℕ) (p0 px py : ℤ) (q q2 linMult : ℕ) :
    List ℤ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool →
      Bool × List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ × ℕ
  | [], qPow, b1, b2, m1, m2, ok =>
      (ok, b1, b2, qPow, m1, m2)
  | c :: cs, qPow, b1, b2, m1, m2, ok =>
      let t1 := rowsMul2Aff B p0 px py b1
      let cTerm := qPow * c.natAbs
      let bk := rowsAddConst cTerm (decide (c < 0)) (rowsAdd t1 (rowsScale q2 (rowsNeg b2)))
      let mk := linMult * m1 + q2 * m2 + cTerm
      let ok' := ok && Nat.blt mk lim
      clenshaw2DGo B lim p0 px py q q2 linMult cs (qPow * q) bk b1 mk m1 ok'

/-- Pack a `List ℤ` into `(vp, vn, maxAbs)` with lane width `B`. -/
def packListZ (B : ℕ) : List ℤ → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | c :: cs =>
      let (vp, vn, m) := packListZ B cs
      let ca := c.natAbs
      if c < 0 then
        (vp <<< B, (vn <<< B) + ca, max m ca)
      else
        ((vp <<< B) + ca, vn <<< B, max m ca)

/-- Maximum `natAbs` in a `List ℤ`. -/
def maxAbsListZ : List ℤ → ℕ
  | [] => 0
  | c :: cs => max c.natAbs (maxAbsListZ cs)

/-- Build packed rows for a single outer product `u(x) * v(y)`. Returns `(rows, v.length, m, ok)`. -/
def outerRows (B lim : ℕ) (u v : List ℤ) : List (ℕ × ℕ) × ℕ × ℕ × Bool :=
  let (vp, vn, mv) := packListZ B v
  let mu := maxAbsListZ u
  let m := mu * mv
  let rows := u.map fun ui =>
    if ui < 0 then (ui.natAbs * vn, ui.natAbs * vp) else (ui.natAbs * vp, ui.natAbs * vn)
  (rows, v.length, m, Nat.blt mv lim && Nat.blt m lim)

/-- Accumulate a list of outer products `(u, v)` into packed rows. Returns `(rows, maxNy, mSum, ok)`. -/
def sumOuterRows (B lim : ℕ) : List (List ℤ × List ℤ) → List (ℕ × ℕ) × ℕ × ℕ × Bool
  | [] => ([], 0, 0, true)
  | (u, v) :: rest =>
      let (r1, ny1, m1, ok1) := outerRows B lim u v
      let (r2, ny2, m2, ok2) := sumOuterRows B lim rest
      let m := m1 + m2
      (rowsAdd r1 r2, max ny1 ny2, m, ok1 && ok2 && Nat.blt m lim)

/-- Unpack `n` lanes of width `B` from `(vp, vn)` and sum `|ap - an|`. -/
def l1Row (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, vp, vn =>
      let vpHi := vp >>> B
      let vnHi := vn >>> B
      let ap := vp - (vpHi <<< B)
      let an := vn - (vnHi <<< B)
      let d := if an ≤ ap then ap - an else an - ap
      d + l1Row B n vpHi vnHi

/-- Sum `l1Row` across all rows. -/
def l1Rows (B nCols : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (vp, vn) :: rs => l1Row B nCols vp vn + l1Rows B nCols rs

/-- Evaluate a rank-`R` list of 1D Chebyshev outer products `∑_{(u, v) ∈ uvs} evalChebZ u x * evalChebZ v y`. -/
noncomputable def evalSepChebZ (uvs : List (List ℤ × List ℤ)) (x y : ℝ) : ℝ :=
  (uvs.map fun (u, v) => evalChebZ u x * evalChebZ v y).sum

/-- Checked 2D Chebyshev shift-separation verifier: checks that
`|evalChebZ cs ((p0 + px * x + py * y) / q) - evalSepChebZ uvs x y| ≤ eps`
for all `x, y ∈ [-1, 1]`. -/
def bitCheb2DSepChecked (B : ℕ) (p0 px py : ℤ) (q : ℕ)
    (cs : List ℤ) (uvs : List (List ℤ × List ℤ)) (eps : ℕ) : Bool :=
  let lim := 1 <<< B
  let (uvRows, nyUV, mUV, okUV) := sumOuterRows B lim uvs
  match cs with
  | [] =>
      okUV && decide (l1Rows B nyUV uvRows ≤ eps)
  | c0 :: rest =>
      let q2 := q * q
      let linMult := 2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs
      let (ok1, b1, b2, qPow, m1, m2) :=
        clenshaw2DGo B lim p0 px py q q2 linMult rest.reverse 1 [] [] 0 0 true
      let t1 := rowsMul2Aff B p0 px py b1
      let c0Term := 2 * qPow * c0.natAbs
      let num := rowsAddConst c0Term (decide (c0 < 0))
        (rowsAdd t1 (rowsScale (2 * q2) (rowsNeg b2)))
      let mFinal := linMult * m1 + 2 * q2 * m2 + c0Term
      let q2Pow := 2 * qPow
      let mUVScaled := q2Pow * mUV
      let mTot := mFinal + mUVScaled
      let ok := okUV && ok1 && Nat.blt mFinal lim && Nat.blt mUVScaled lim && Nat.blt mTot lim
      let diffRows := rowsAdd num (rowsScale q2Pow (rowsNeg uvRows))
      let nCols := max (rest.length + 1) nyUV
      ok && decide (l1Rows B nCols diffRows ≤ q2Pow * eps)

/-! ## Section 3: Row Well-Formedness & Evaluation Specs -/

def RowsWF (B ny m : ℕ) (rows : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ rows, PackedWF B ny m p.1 ∧ PackedWF B ny m p.2

noncomputable def evalRowsAux (B ny : ℕ) : ℕ → List (ℕ × ℕ) → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | k, (vp, vn) :: rs, x, y =>
      (evalPacked B ny vp y - evalPacked B ny vn y) * chebT k x +
        evalRowsAux B ny (k + 1) rs x y

noncomputable def evalRows (B ny : ℕ) (rows : List (ℕ × ℕ)) (x y : ℝ) : ℝ :=
  evalRowsAux B ny 0 rows x y

private lemma rowsWF_nil (B ny m : ℕ) : RowsWF B ny m [] := by
  intro _ h; cases h

private lemma rowsWF_weaken_ny {B ny ny' m : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hny : ny ≤ ny') : RowsWF B ny' m rows := by
  intro p hp
  exact ⟨packedWF_weaken_n (h p hp).1 hny, packedWF_weaken_n (h p hp).2 hny⟩

private lemma rowsWF_weaken_m {B ny m m' : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hm : m ≤ m') : RowsWF B ny m' rows := by
  intro p hp
  exact ⟨packedWF_weaken_m (h p hp).1 hm, packedWF_weaken_m (h p hp).2 hm⟩

private lemma evalRowsAux_weaken_ny {B ny ny' m : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hny : ny ≤ ny') (k : ℕ) (x y : ℝ) :
    evalRowsAux B ny' k rows x y = evalRowsAux B ny k rows x y := by
  induction rows generalizing k with
  | nil => rfl
  | cons p rs ih =>
      rcases p with ⟨vp, vn⟩
      have hp := h (vp, vn) List.mem_cons_self
      have hrs : RowsWF B ny m rs := fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [evalRowsAux]
      rw [evalPacked_weaken_n hp.1 hny, evalPacked_weaken_n hp.2 hny, ih hrs]

private lemma evalRows_weaken_ny {B ny ny' m : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hny : ny ≤ ny') (x y : ℝ) :
    evalRows B ny' rows x y = evalRows B ny rows x y :=
  evalRowsAux_weaken_ny h hny 0 x y

private lemma rowsWF_add {B ny m1 m2 : ℕ} {as bs : List (ℕ × ℕ)}
    (ha : RowsWF B ny m1 as) (hb : RowsWF B ny m2 bs) (hcap : m1 + m2 < 2 ^ B) :
    RowsWF B ny (m1 + m2) (rowsAdd as bs) := by
  induction as generalizing bs with
  | nil =>
      simpa [rowsAdd] using rowsWF_weaken_m hb (Nat.le_add_left m2 m1)
  | cons a as ih =>
      cases bs with
      | nil =>
          simpa [rowsAdd] using rowsWF_weaken_m ha (Nat.le_add_right m1 m2)
      | cons b bs =>
          rcases a with ⟨ap, an⟩; rcases b with ⟨bp, bn⟩
          have ha0 := ha (ap, an) List.mem_cons_self
          have hb0 := hb (bp, bn) List.mem_cons_self
          have has : RowsWF B ny m1 as := fun q hq => ha q (List.mem_cons_of_mem _ hq)
          have hbs : RowsWF B ny m2 bs := fun q hq => hb q (List.mem_cons_of_mem _ hq)
          intro p hp
          simp only [rowsAdd, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨(packedWF_add ha0.1 hb0.1 hcap).1, (packedWF_add ha0.2 hb0.2 hcap).1⟩
          · exact ih has hbs p hp'

private lemma evalRowsAux_add {B ny m1 m2 : ℕ} {as bs : List (ℕ × ℕ)}
    (ha : RowsWF B ny m1 as) (hb : RowsWF B ny m2 bs) (hcap : m1 + m2 < 2 ^ B)
    (k : ℕ) (x y : ℝ) :
    evalRowsAux B ny k (rowsAdd as bs) x y =
      evalRowsAux B ny k as x y + evalRowsAux B ny k bs x y := by
  induction as generalizing bs k with
  | nil => simp [rowsAdd, evalRowsAux]
  | cons a as ih =>
      cases bs with
      | nil => simp [rowsAdd, evalRowsAux]
      | cons b bs =>
          rcases a with ⟨ap, an⟩; rcases b with ⟨bp, bn⟩
          have ha0 := ha (ap, an) List.mem_cons_self
          have hb0 := hb (bp, bn) List.mem_cons_self
          have has : RowsWF B ny m1 as := fun q hq => ha q (List.mem_cons_of_mem _ hq)
          have hbs : RowsWF B ny m2 bs := fun q hq => hb q (List.mem_cons_of_mem _ hq)
          simp only [rowsAdd, evalRowsAux]
          rw [evalPacked_add ha0.1 hb0.1 hcap, evalPacked_add ha0.2 hb0.2 hcap, ih has hbs]
          ring

private lemma evalRows_add {B ny m1 m2 : ℕ} {as bs : List (ℕ × ℕ)}
    (ha : RowsWF B ny m1 as) (hb : RowsWF B ny m2 bs) (hcap : m1 + m2 < 2 ^ B) (x y : ℝ) :
    evalRows B ny (rowsAdd as bs) x y = evalRows B ny as x y + evalRows B ny bs x y :=
  evalRowsAux_add ha hb hcap 0 x y

private lemma rowsWF_scale {B ny m c : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hcap : c * m < 2 ^ B) :
    RowsWF B ny (c * m) (rowsScale c rows) := by
  induction rows with
  | nil => intro _ hp; cases hp
  | cons p rs ih =>
      rcases p with ⟨vp, vn⟩
      have hp0 := h (vp, vn) List.mem_cons_self
      have hrs : RowsWF B ny m rs := fun q hq => h q (List.mem_cons_of_mem _ hq)
      intro q hq
      simp only [rowsScale, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨(packedWF_mul hp0.1 hcap).1, (packedWF_mul hp0.2 hcap).1⟩
      · exact ih hrs q hq'

private lemma evalRowsAux_scale {B ny m c : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hcap : c * m < 2 ^ B) (k : ℕ) (x y : ℝ) :
    evalRowsAux B ny k (rowsScale c rows) x y = (c : ℝ) * evalRowsAux B ny k rows x y := by
  induction rows generalizing k with
  | nil => simp [rowsScale, evalRowsAux]
  | cons p rs ih =>
      rcases p with ⟨vp, vn⟩
      have hp0 := h (vp, vn) List.mem_cons_self
      have hrs : RowsWF B ny m rs := fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [rowsScale, evalRowsAux]
      rw [evalPacked_mul hp0.1 hcap, evalPacked_mul hp0.2 hcap, ih hrs]
      ring

private lemma evalRows_scale {B ny m c : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hcap : c * m < 2 ^ B) (x y : ℝ) :
    evalRows B ny (rowsScale c rows) x y = (c : ℝ) * evalRows B ny rows x y :=
  evalRowsAux_scale h hcap 0 x y

private lemma rowsWF_neg {B ny m : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) : RowsWF B ny m (rowsNeg rows) := by
  induction rows with
  | nil => intro _ hp; cases hp
  | cons p rs ih =>
      rcases p with ⟨vp, vn⟩
      have hp0 := h (vp, vn) List.mem_cons_self
      have hrs : RowsWF B ny m rs := fun q hq => h q (List.mem_cons_of_mem _ hq)
      intro q hq
      simp only [rowsNeg, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨hp0.2, hp0.1⟩
      · exact ih hrs q hq'

private lemma evalRowsAux_neg {B ny : ℕ} (rows : List (ℕ × ℕ)) (k : ℕ) (x y : ℝ) :
    evalRowsAux B ny k (rowsNeg rows) x y = -evalRowsAux B ny k rows x y := by
  induction rows generalizing k with
  | nil => simp [rowsNeg, evalRowsAux]
  | cons p rs ih =>
      rcases p with ⟨vp, vn⟩
      simp only [rowsNeg, evalRowsAux, ih]
      ring

private lemma evalRows_neg {B ny : ℕ} (rows : List (ℕ × ℕ)) (x y : ℝ) :
    evalRows B ny (rowsNeg rows) x y = -evalRows B ny rows x y :=
  evalRowsAux_neg rows 0 x y

private lemma evalRowsAux_shift_add (B ny : ℕ) (rs : List (ℕ × ℕ)) (k : ℕ) (x y : ℝ) :
    evalRowsAux B ny k rs x y + evalRowsAux B ny (k + 2) rs x y =
      2 * x * evalRowsAux B ny (k + 1) rs x y := by
  induction rs generalizing k with
  | nil => simp [evalRowsAux]
  | cons p rs ih =>
      rcases p with ⟨vp, vn⟩
      simp only [evalRowsAux]
      have hrec := chebT_add_two k x
      have hih := ih (k + 1)
      have : k + 1 + 2 = k + 2 + 1 := by omega
      rw [this] at hih
      linarith [mul_add (evalPacked B ny vp y - evalPacked B ny vn y) (chebT k x) (chebT (k + 2) x),
        show (evalPacked B ny vp y - evalPacked B ny vn y) * (chebT k x + chebT (k + 2) x) =
          2 * x * ((evalPacked B ny vp y - evalPacked B ny vn y) * chebT (k + 1) x) by
          rw [show chebT k x + chebT (k + 2) x = 2 * x * chebT (k + 1) x by linarith]; ring]

private lemma rowsWF_mul2X {B ny m : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hcap : 3 * m < 2 ^ B) :
    RowsWF B ny (3 * m) (rowsMul2X rows) ∧
      ∀ x y : ℝ, evalRows B ny (rowsMul2X rows) x y = 2 * x * evalRows B ny rows x y := by
  cases rows with
  | nil =>
      refine ⟨rowsWF_nil _ _ _, fun x y => by simp [rowsMul2X, evalRows, evalRowsAux]⟩
  | cons r0 rs =>
      rcases r0 with ⟨vp0, vn0⟩
      have h0 := h (vp0, vn0) List.mem_cons_self
      have hrs : RowsWF B ny m rs := fun q hq => h q (List.mem_cons_of_mem _ hq)
      have h2r0p := (packedWF_mul (c := 2) h0.1 (by omega : 2 * m < 2 ^ B)).1
      have h2r0n := (packedWF_mul (c := 2) h0.2 (by omega : 2 * m < 2 ^ B)).1
      have hshift : RowsWF B ny (2 * m) ((0, 0) :: (2 * vp0, 2 * vn0) :: rs) := by
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | hq'
        · exact ⟨packedWF_zero B ny (2 * m), packedWF_zero B ny (2 * m)⟩
        · exact ⟨h2r0p, h2r0n⟩
        · exact ⟨packedWF_weaken_m (hrs q hq').1 (by omega),
            packedWF_weaken_m (hrs q hq').2 (by omega)⟩
      have hwf := rowsWF_add hrs hshift (by omega : m + 2 * m < 2 ^ B)
      refine ⟨rowsWF_weaken_m hwf (by omega), fun x y => ?_⟩
      dsimp only [rowsMul2X]
      rw [evalRows_add hrs hshift (by omega)]
      simp only [evalRows, evalRowsAux, evalPacked_zero, sub_self, zero_mul, zero_add]
      rw [evalPacked_mul h0.1 (by omega), evalPacked_mul h0.2 (by omega)]
      have hsh := evalRowsAux_shift_add B ny rs 0 x y
      have hT0 : chebT 0 x = 1 := rfl
      have hT1 : chebT 1 x = x := rfl
      rw [hT0, hT1]
      push_cast
      linarith

private lemma rowsWF_mul2Y {B ny m : ℕ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows) (hcap : 3 * m < 2 ^ B) :
    RowsWF B (ny + 1) (3 * m) (rowsMul2Y B rows) ∧
      ∀ x y : ℝ, evalRows B (ny + 1) (rowsMul2Y B rows) x y = 2 * y * evalRows B ny rows x y := by
  have haux : ∀ k : ℕ, RowsWF B (ny + 1) (3 * m) (rowsMul2Y B rows) ∧
      ∀ x y : ℝ, evalRowsAux B (ny + 1) k (rowsMul2Y B rows) x y =
        2 * y * evalRowsAux B ny k rows x y := by
    induction rows with
    | nil =>
        intro k
        exact ⟨rowsWF_nil _ _ _, fun x y => by simp [rowsMul2Y, evalRowsAux]⟩
    | cons p rs ih =>
        intro k
        rcases p with ⟨vp, vn⟩
        have hp0 := h (vp, vn) List.mem_cons_self
        have hrs : RowsWF B ny m rs := fun q hq => h q (List.mem_cons_of_mem _ hq)
        have hmp := packedWF_mul2ZPacked hp0.1 hcap
        have hmn := packedWF_mul2ZPacked hp0.2 hcap
        have hih := ih hrs (k + 1)
        refine ⟨?_, fun x y => ?_⟩
        · intro q hq
          simp only [rowsMul2Y, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact ⟨hmp.1, hmn.1⟩
          · exact hih.1 q hq'
        · simp only [rowsMul2Y, evalRowsAux]
          rw [hmp.2 y, hmn.2 y, hih.2 x y]
          ring
  exact haux 0

private lemma rowsWF_mul2Aff {B ny m : ℕ} {p0 px py : ℤ} {rows : List (ℕ × ℕ)}
    (h : RowsWF B ny m rows)
    (hcap : (2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs) * m < 2 ^ B) :
    RowsWF B (ny + 1) ((2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs) * m)
      (rowsMul2Aff B p0 px py rows) ∧
      ∀ x y : ℝ, evalRows B (ny + 1) (rowsMul2Aff B p0 px py rows) x y =
        2 * ((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) * evalRows B ny rows x y := by
  have hcap0 : 2 * p0.natAbs * m < 2 ^ B :=
    lt_of_le_of_lt (Nat.mul_le_mul_right m (by omega)) hcap
  have hcapx : px.natAbs * (3 * m) < 2 ^ B := by
    rw [show px.natAbs * (3 * m) = 3 * px.natAbs * m by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m (by omega)) hcap
  have hcapy : py.natAbs * (3 * m) < 2 ^ B := by
    rw [show py.natAbs * (3 * m) = 3 * py.natAbs * m by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m (by omega)) hcap
  have h3m_x : px.natAbs = 0 ∨ 3 * m < 2 ^ B := by
    by_cases hpx : px.natAbs = 0
    · exact Or.inl hpx
    · refine Or.inr (lt_of_le_of_lt ?_ hcapx)
      calc 3 * m = 1 * (3 * m) := (Nat.one_mul _).symm
        _ ≤ px.natAbs * (3 * m) := Nat.mul_le_mul_right _ (by omega)
  have h3m_y : py.natAbs = 0 ∨ 3 * m < 2 ^ B := by
    by_cases hpy : py.natAbs = 0
    · exact Or.inl hpy
    · refine Or.inr (lt_of_le_of_lt ?_ hcapy)
      calc 3 * m = 1 * (3 * m) := (Nat.one_mul _).symm
        _ ≤ py.natAbs * (3 * m) := Nat.mul_le_mul_right _ (by omega)
  have ht0_base : RowsWF B (ny + 1) m (if p0 < 0 then rowsNeg rows else rows) := by
    split_ifs
    · exact rowsWF_weaken_ny (rowsWF_neg h) (Nat.le_succ ny)
    · exact rowsWF_weaken_ny h (Nat.le_succ ny)
  have ht0_wf : RowsWF B (ny + 1) (2 * p0.natAbs * m)
      (rowsScale (2 * p0.natAbs) (if p0 < 0 then rowsNeg rows else rows)) :=
    rowsWF_scale ht0_base hcap0
  have ht0_ev : ∀ x y : ℝ,
      evalRows B (ny + 1) (rowsScale (2 * p0.natAbs) (if p0 < 0 then rowsNeg rows else rows)) x y =
        2 * (p0 : ℝ) * evalRows B ny rows x y := by
    intro x y
    rw [evalRows_scale ht0_base hcap0]
    split_ifs with hp0
    · rw [evalRows_weaken_ny (rowsWF_neg h) (Nat.le_succ ny), evalRows_neg]
      have : (p0 : ℝ) = -((p0.natAbs : ℕ) : ℝ) := by
        have : p0 = -(p0.natAbs : ℤ) := by omega
        exact_mod_cast this
      rw [this]; push_cast; ring
    · rw [evalRows_weaken_ny h (Nat.le_succ ny)]
      have : (p0 : ℝ) = ((p0.natAbs : ℕ) : ℝ) := by
        have : p0 = (p0.natAbs : ℤ) := by omega
        rw [this]; simp
      rw [this]; push_cast; ring
  have htx_wf_ev :
      RowsWF B (ny + 1) (3 * px.natAbs * m)
        (rowsScale px.natAbs (rowsMul2X (if px < 0 then rowsNeg rows else rows))) ∧
      ∀ x y : ℝ,
        evalRows B (ny + 1)
          (rowsScale px.natAbs (rowsMul2X (if px < 0 then rowsNeg rows else rows))) x y =
          2 * (px : ℝ) * x * evalRows B ny rows x y := by
    rcases h3m_x with hpx0 | h3m
    · have hpx_eq : px = 0 := Int.natAbs_eq_zero.mp hpx0
      rw [hpx0]
      have hwf0 : RowsWF B (ny + 1) 0 (rowsScale 0 (rowsMul2X (if px < 0 then rowsNeg rows else rows))) := by
        intro q hq
        have hmem : ∀ rs : List (ℕ × ℕ), ∀ p ∈ rowsScale 0 rs, p = (0, 0) := by
          intro rs
          induction rs with
          | nil => intro _ hp; cases hp
          | cons a rs ih =>
              intro p hp; simp only [rowsScale, Nat.zero_mul, List.mem_cons] at hp
              rcases hp with rfl | hp'; · rfl
              · exact ih p hp'
        rw [hmem _ q hq]
        exact ⟨packedWF_zero _ _ _, packedWF_zero _ _ _⟩
      have hev0 : ∀ rs : List (ℕ × ℕ), ∀ k x y, evalRowsAux B (ny + 1) k (rowsScale 0 rs) x y = 0 := by
        intro rs; induction rs with
        | nil => intros; simp [rowsScale, evalRowsAux]
        | cons a rs ih =>
            intro k x y; simp only [rowsScale, evalRowsAux, evalPacked_zero, sub_self,
              zero_mul, zero_add]; exact ih (k + 1) x y
      exact ⟨by simpa using hwf0, fun x y => by simp [evalRows, hev0, hpx_eq]⟩
    · have hbase : RowsWF B ny m (if px < 0 then rowsNeg rows else rows) := by
        split_ifs; exact rowsWF_neg h; exact h
      have hmx := rowsWF_mul2X hbase h3m
      have hmx' := rowsWF_weaken_ny hmx.1 (Nat.le_succ ny)
      have hsc := rowsWF_scale hmx' hcapx
      refine ⟨rowsWF_weaken_m hsc (by ring_nf; exact le_rfl), fun x y => ?_⟩
      rw [evalRows_scale hmx' hcapx, evalRows_weaken_ny hmx.1 (Nat.le_succ ny), hmx.2 x y]
      split_ifs with hpx
      · rw [evalRows_neg]
        have : (px : ℝ) = -((px.natAbs : ℕ) : ℝ) := by
          have : px = -(px.natAbs : ℤ) := by omega
          exact_mod_cast this
        rw [this]; ring
      · have : (px : ℝ) = ((px.natAbs : ℕ) : ℝ) := by
          have : px = (px.natAbs : ℤ) := by omega
          rw [this]; simp
        rw [this]; ring
  have hty_wf_ev :
      RowsWF B (ny + 1) (3 * py.natAbs * m)
        (rowsScale py.natAbs (rowsMul2Y B (if py < 0 then rowsNeg rows else rows))) ∧
      ∀ x y : ℝ,
        evalRows B (ny + 1)
          (rowsScale py.natAbs (rowsMul2Y B (if py < 0 then rowsNeg rows else rows))) x y =
          2 * (py : ℝ) * y * evalRows B ny rows x y := by
    rcases h3m_y with hpy0 | h3m
    · have hpy_eq : py = 0 := Int.natAbs_eq_zero.mp hpy0
      rw [hpy0]
      have hwf0 : RowsWF B (ny + 1) 0 (rowsScale 0 (rowsMul2Y B (if py < 0 then rowsNeg rows else rows))) := by
        intro q hq
        have hmem : ∀ rs : List (ℕ × ℕ), ∀ p ∈ rowsScale 0 rs, p = (0, 0) := by
          intro rs
          induction rs with
          | nil => intro _ hp; cases hp
          | cons a rs ih =>
              intro p hp; simp only [rowsScale, Nat.zero_mul, List.mem_cons] at hp
              rcases hp with rfl | hp'; · rfl
              · exact ih p hp'
        rw [hmem _ q hq]
        exact ⟨packedWF_zero _ _ _, packedWF_zero _ _ _⟩
      have hev0 : ∀ rs : List (ℕ × ℕ), ∀ k x y, evalRowsAux B (ny + 1) k (rowsScale 0 rs) x y = 0 := by
        intro rs; induction rs with
        | nil => intros; simp [rowsScale, evalRowsAux]
        | cons a rs ih =>
            intro k x y; simp only [rowsScale, evalRowsAux, evalPacked_zero, sub_self,
              zero_mul, zero_add]; exact ih (k + 1) x y
      exact ⟨by simpa using hwf0, fun x y => by simp [evalRows, hev0, hpy_eq]⟩
    · have hbase : RowsWF B ny m (if py < 0 then rowsNeg rows else rows) := by
        split_ifs; exact rowsWF_neg h; exact h
      have hmy := rowsWF_mul2Y hbase h3m
      have hsc := rowsWF_scale hmy.1 hcapy
      refine ⟨rowsWF_weaken_m hsc (by ring_nf; exact le_rfl), fun x y => ?_⟩
      rw [evalRows_scale hmy.1 hcapy, hmy.2 x y]
      split_ifs with hpy
      · rw [evalRows_neg]
        have : (py : ℝ) = -((py.natAbs : ℕ) : ℝ) := by
          have : py = -(py.natAbs : ℤ) := by omega
          exact_mod_cast this
        rw [this]; ring
      · have : (py : ℝ) = ((py.natAbs : ℕ) : ℝ) := by
          have : py = (py.natAbs : ℤ) := by omega
          rw [this]; simp
        rw [this]; ring
  have hxy_cap : 3 * px.natAbs * m + 3 * py.natAbs * m < 2 ^ B := by
    rw [show 3 * px.natAbs * m + 3 * py.natAbs * m = (3 * px.natAbs + 3 * py.natAbs) * m by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m (by omega)) hcap
  have hxy_wf := rowsWF_add htx_wf_ev.1 hty_wf_ev.1 hxy_cap
  have htot_cap : 2 * p0.natAbs * m + (3 * px.natAbs * m + 3 * py.natAbs * m) < 2 ^ B := by
    rwa [show 2 * p0.natAbs * m + (3 * px.natAbs * m + 3 * py.natAbs * m) =
      (2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs) * m by ring]
  have htot_wf := rowsWF_add ht0_wf hxy_wf htot_cap
  refine ⟨rowsWF_weaken_m htot_wf (by ring_nf; exact le_rfl), fun x y => ?_⟩
  dsimp only [rowsMul2Aff]
  rw [evalRows_add ht0_wf hxy_wf htot_cap, evalRows_add htx_wf_ev.1 hty_wf_ev.1 hxy_cap,
    ht0_ev x y, htx_wf_ev.2 x y, hty_wf_ev.2 x y]
  ring

private lemma rowsWF_addConst {B ny m cTerm : ℕ} (hny : 0 < ny) {neg : Bool}
    {rows : List (ℕ × ℕ)} (h : RowsWF B ny m rows) (hcap : m + cTerm < 2 ^ B) :
    RowsWF B ny (m + cTerm) (rowsAddConst cTerm neg rows) ∧
      ∀ x y : ℝ, evalRows B ny (rowsAddConst cTerm neg rows) x y =
        evalRows B ny rows x y + (if neg then -(cTerm : ℝ) else (cTerm : ℝ)) := by
  have hc_wf : RowsWF B ny cTerm [if neg then (0, cTerm) else (cTerm, 0)] := by
    intro q hq
    simp only [List.mem_singleton] at hq
    rw [hq]
    cases neg
    · exact ⟨(packedWF_const hny le_rfl (by omega)).1, packedWF_zero B ny cTerm⟩
    · exact ⟨packedWF_zero B ny cTerm, (packedWF_const hny le_rfl (by omega)).1⟩
  have hwf := rowsWF_add h hc_wf hcap
  refine ⟨hwf, fun x y => ?_⟩
  dsimp only [rowsAddConst]
  rw [evalRows_add h hc_wf hcap]
  cases neg
  · simp only [evalRows, evalRowsAux, Bool.false_eq_true, ↓reduceIte, evalPacked_zero,
      chebT, mul_one, add_zero, sub_zero]
    rw [evalPacked_const hny le_rfl (by omega)]
  · simp only [evalRows, evalRowsAux, ↓reduceIte, evalPacked_zero,
      chebT, mul_one, add_zero, zero_sub]
    rw [evalPacked_const hny le_rfl (by omega)]

/-! ## Section 4: 2D Clenshaw Recurrence, Outer Product Packing & `ℓ¹` Spec -/

private lemma evalChebAux_reverse_snoc (c : ℤ) (xs : List ℤ) (k : ℕ) (u : ℝ) :
    evalChebAux k (xs ++ [c]) u =
      evalChebAux k xs u + (c : ℝ) * chebT (k + xs.length) u := by
  induction xs generalizing k with
  | nil => simp [evalChebAux]
  | cons a xs ih =>
      simp only [List.cons_append, evalChebAux, List.length_cons]
      rw [ih (k + 1)]
      have : k + 1 + xs.length = k + (xs.length + 1) := by omega
      rw [this]; ring

private lemma clenshaw2DGo_spec (B : ℕ) (p0 px py : ℤ) {q : ℕ} (hq : 0 < q) (x y : ℝ) :
    let uZ : ℝ := ((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) / (q : ℝ)
    let linMult : ℕ := 2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs
    ∀ (rem : List ℤ) (s qPow : ℕ) (b1 b2 : List (ℕ × ℕ)) (m1 m2 : ℕ) (ok : Bool),
      (clenshaw2DGo B (1 <<< B) p0 px py q (q * q) linMult rem qPow b1 b2 m1 m2 ok).1 = true →
      qPow = q ^ s →
      RowsWF B s m1 b1 → RowsWF B s m2 b2 →
      let (okOut, b1', b2', qPow', m1', m2') :=
        clenshaw2DGo B (1 <<< B) p0 px py q (q * q) linMult rem qPow b1 b2 m1 m2 ok
      okOut = true ∧
      qPow' = q ^ (s + rem.length) ∧
      RowsWF B (s + rem.length) m1' b1' ∧
      RowsWF B (s + rem.length) m2' b2' ∧
      (q : ℝ) * uZ * evalRows B (s + rem.length) b1' x y -
          (q : ℝ) ^ 2 * evalRows B (s + rem.length) b2' x y =
        ((q : ℝ) ^ (s + rem.length)) * evalChebAux 1 rem.reverse uZ +
          ((q : ℝ) ^ rem.length) *
            ((q : ℝ) * evalRows B s b1 x y * chebT (rem.length + 1) uZ -
              (q : ℝ) ^ 2 * evalRows B s b2 x y * chebT rem.length uZ) := by
  intro uZ linMult rem
  induction rem with
  | nil =>
      intro s qPow b1 b2 m1 m2 ok hok hqPow hb1 hb2
      dsimp only [clenshaw2DGo] at hok ⊢
      refine ⟨hok, by simpa using hqPow, by simpa using hb1, by simpa using hb2, ?_⟩
      simp; ring
  | cons c cs ih =>
      intro s qPow b1 b2 m1 m2 ok hok hqPow hb1 hb2
      dsimp only [clenshaw2DGo] at hok ⊢
      set t1 := rowsMul2Aff B p0 px py b1
      set cTerm := qPow * c.natAbs
      set bk := rowsAddConst cTerm (decide (c < 0)) (rowsAdd t1 (rowsScale (q * q) (rowsNeg b2)))
      set mk := linMult * m1 + q * q * m2 + cTerm
      set ok' := ok && Nat.blt mk (1 <<< B)
      have hok_mono : ∀ (l : List ℤ) (a1 : ℕ) (a2 a3 : List (ℕ × ℕ)) (a4 a5 : ℕ),
          (clenshaw2DGo B (1 <<< B) p0 px py q (q * q) linMult l a1 a2 a3 a4 a5 false).1 = false := by
        intro l
        induction l with
        | nil => intros; rfl
        | cons _ _ ihl =>
            intro a1 a2 a3 a4 a5
            simpa [clenshaw2DGo] using ihl _ _ _ _ _
      have hok' : ok' = true := by
        cases h : ok'
        · rw [h] at hok
          have := hok_mono cs (qPow * q) bk b1 mk m1
          rw [this] at hok; cases hok
        · rfl
      have hmk_lt : mk < 2 ^ B := by
        have hblt : Nat.blt mk (1 <<< B) = true := (Bool.and_eq_true _ _).mp hok' |>.2
        have hlt := Nat.blt_eq.mp hblt
        rwa [shiftLeft_eq_mul, Nat.one_mul] at hlt
      have haff := rowsWF_mul2Aff (p0 := p0) (px := px) (py := py) hb1 (by have : linMult = 2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs := rfl; rw [← this]; omega)
      have hb2' := rowsWF_weaken_ny (rowsWF_neg hb2) (Nat.le_succ s)
      have hqb2 := rowsWF_scale hb2' (by omega : q * q * m2 < 2 ^ B)
      have hadd := rowsWF_add haff.1 hqb2 (by omega : linMult * m1 + q * q * m2 < 2 ^ B)
      have hbk := rowsWF_addConst (neg := decide (c < 0)) (Nat.zero_lt_succ s) hadd (by have : linMult = 2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs := rfl; rw [← this]; omega)
      have hb1' := rowsWF_weaken_ny hb1 (Nat.le_succ s)
      have hih := ih (s + 1) (qPow * q) bk b1 mk m1 ok' hok
        (by rw [hqPow, pow_succ]) hbk.1 hb1'
      have hlen : s + 1 + cs.length = s + (c :: cs).length := by simp; omega
      rcases hih with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, by rwa [hlen] at h2, by rwa [hlen] at h3, by rwa [hlen] at h4, ?_⟩
      have hbk_eval :
          evalRows B (s + 1) bk x y =
            2 * ((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) * evalRows B s b1 x y -
              (q : ℝ) ^ 2 * evalRows B s b2 x y +
              ((q : ℝ) ^ s) * (c : ℝ) := by
        dsimp only [bk]
        rw [hbk.2 x y, evalRows_add haff.1 hqb2 (by have : linMult = 2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs := rfl; rw [← this]; omega), haff.2 x y,
          evalRows_scale hb2' (by omega), evalRows_weaken_ny (rowsWF_neg hb2) (Nat.le_succ s),
          evalRows_neg]
        have hc_eq : (if decide (c < 0) = true then -(cTerm : ℝ) else (cTerm : ℝ)) =
            ((q : ℝ) ^ s) * (c : ℝ) := by
          by_cases hc : c < 0
          · simp only [hc, decide_true, ↓reduceIte]
            have hce : (c : ℝ) = -((c.natAbs : ℕ) : ℝ) := by
              have : c = -(c.natAbs : ℤ) := by omega
              exact_mod_cast this
            dsimp only [cTerm]; rw [hqPow, hce]; push_cast; ring
          · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hce : (c : ℝ) = ((c.natAbs : ℕ) : ℝ) := by
              have : c = (c.natAbs : ℤ) := by omega
              rw [this]; simp
            dsimp only [cTerm]; rw [hqPow, hce]; push_cast; ring
        have hq2cast : ((q * q : ℕ) : ℝ) = (q : ℝ) ^ 2 := by push_cast; ring
        rw [hc_eq, hq2cast]; ring
      rw [← hlen, h5, hbk_eval, evalRows_weaken_ny hb1 (Nat.le_succ s),
        List.reverse_cons, evalChebAux_reverse_snoc]
      have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      have huZ_eq : (p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y = (q : ℝ) * uZ := by
        dsimp only [uZ]; field_simp [hqR]
      rw [huZ_eq, List.length_reverse, List.length_cons]
      have hrec := chebT_add_two cs.length uZ
      have hlen1 : 1 + cs.length = cs.length + 1 := by omega
      have hlen2 : cs.length + 1 + 1 = cs.length + 2 := by omega
      rw [hlen1, hlen2, hlen, List.length_cons, pow_succ (q : ℝ) cs.length,
        pow_add (q : ℝ) s (cs.length + 1), pow_succ (q : ℝ) cs.length, hrec]
      ring

private lemma evalPacked_shiftLeft_add {B n m c V : ℕ}
    (hV : PackedWF B n m V) (hc : c < 2 ^ B) :
    PackedWF B (n + 1) (max m c) ((V <<< B) + c) ∧
      ∀ k : ℕ, bitLane B k ((V <<< B) + c) = if k = 0 then c else bitLane B (k - 1) V := by
  have hlane : ∀ k : ℕ, bitLane B k ((V <<< B) + c) = if k = 0 then c else bitLane B (k - 1) V := by
    intro k
    cases k with
    | zero =>
        simp only [bitLane_zero, ↓reduceIte, shiftLeft_eq_mul]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, bitLane_succ, shiftLeft_eq_mul]
        have hdiv : (V * 2 ^ B + c) / 2 ^ B = V := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc,
            Nat.zero_add]
        rw [shiftRight_eq_div, hdiv]
  refine ⟨⟨?_, ?_⟩, hlane⟩
  · rw [shiftLeft_eq_mul, show (n + 1) * B = n * B + B by ring, pow_add]
    have h1 : V + 1 ≤ 2 ^ (n * B) := hV.1
    calc V * 2 ^ B + c < V * 2 ^ B + 2 ^ B := Nat.add_lt_add_left hc _
      _ = (V + 1) * 2 ^ B := by ring
      _ ≤ 2 ^ (n * B) * 2 ^ B := Nat.mul_le_mul_right _ h1
  · intro k; rw [hlane k]; split_ifs
    · exact le_max_right _ _
    · exact le_trans (hV.2 _) (le_max_left _ _)

private lemma packListZ_spec_aux (B : ℕ) (v : List ℤ) :
    let (vp, vn, m) := packListZ B v
    m < 2 ^ B →
      PackedWF B v.length m vp ∧ PackedWF B v.length m vn ∧
      ∀ (k : ℕ) (y : ℝ),
        (∑ j ∈ Finset.range v.length,
          ((bitLane B j vp : ℝ) - (bitLane B j vn : ℝ)) * chebT (k + j) y) =
        evalChebAux k v y := by
  induction v with
  | nil =>
      intro _
      refine ⟨packedWF_zero B 0 0, packedWF_zero B 0 0, fun k y => ?_⟩
      simp [evalChebAux]
  | cons c cs ih =>
      dsimp only [packListZ]
      rcases hpack : packListZ B cs with ⟨vp, vn, m⟩
      rw [hpack] at ih
      by_cases hc : c < 0
      · simp only [hc, ↓reduceIte]
        intro hlt
        have hm_lt : m < 2 ^ B := lt_of_le_of_lt (le_max_left _ _) hlt
        have hca_lt : c.natAbs < 2 ^ B := lt_of_le_of_lt (le_max_right _ _) hlt
        rcases ih hm_lt with ⟨hvp, hvn, hev⟩
        have h1 := evalPacked_shiftLeft_add hvp (c := 0) (by positivity)
        have h2 := evalPacked_shiftLeft_add hvn hca_lt
        simp only [Nat.add_zero] at h1
        refine ⟨packedWF_weaken_m h1.1 (max_le_max_left m (Nat.zero_le _)), h2.1, fun k y => ?_⟩
        rw [List.length_cons, Finset.sum_range_succ']
        have hl1 := h1.2; have hl2 := h2.2
        simp only [hl1 0, hl2 0, ↓reduceIte, Nat.cast_zero, zero_sub, Nat.add_zero]
        have hsum : (∑ j ∈ Finset.range cs.length,
            ((bitLane B (j + 1) (vp <<< B) : ℝ) - (bitLane B (j + 1) ((vn <<< B) + c.natAbs) : ℝ)) *
              chebT (k + (j + 1)) y) = evalChebAux (k + 1) cs y := by
          rw [← hev (k + 1) y]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hl1 (j + 1), hl2 (j + 1)]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [show k + (j + 1) = k + 1 + j by omega]
        rw [hsum, evalChebAux]
        have hce : (c : ℝ) = -((c.natAbs : ℕ) : ℝ) := by
          have : c = -(c.natAbs : ℤ) := by omega
          exact_mod_cast this
        rw [hce]; ring
      · simp only [hc, ↓reduceIte]
        intro hlt
        have hm_lt : m < 2 ^ B := lt_of_le_of_lt (le_max_left _ _) hlt
        have hca_lt : c.natAbs < 2 ^ B := lt_of_le_of_lt (le_max_right _ _) hlt
        rcases ih hm_lt with ⟨hvp, hvn, hev⟩
        have h1 := evalPacked_shiftLeft_add hvp hca_lt
        have h2 := evalPacked_shiftLeft_add hvn (c := 0) (by positivity)
        simp only [Nat.add_zero] at h2
        refine ⟨h1.1, packedWF_weaken_m h2.1 (max_le_max_left m (Nat.zero_le _)), fun k y => ?_⟩
        rw [List.length_cons, Finset.sum_range_succ']
        have hl1 := h1.2; have hl2 := h2.2
        simp only [hl1 0, hl2 0, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.add_zero]
        have hsum : (∑ j ∈ Finset.range cs.length,
            ((bitLane B (j + 1) ((vp <<< B) + c.natAbs) : ℝ) - (bitLane B (j + 1) (vn <<< B) : ℝ)) *
              chebT (k + (j + 1)) y) = evalChebAux (k + 1) cs y := by
          rw [← hev (k + 1) y]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hl1 (j + 1), hl2 (j + 1)]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [show k + (j + 1) = k + 1 + j by omega]
        rw [hsum, evalChebAux]
        have hce : (c : ℝ) = ((c.natAbs : ℕ) : ℝ) := by
          have : c = (c.natAbs : ℤ) := by omega
          rw [this]; simp
        rw [hce]; ring

private lemma packListZ_spec (B : ℕ) (v : List ℤ) :
    let (vp, vn, m) := packListZ B v
    m < 2 ^ B →
      PackedWF B v.length m vp ∧ PackedWF B v.length m vn ∧
      ∀ y : ℝ, evalPacked B v.length vp y - evalPacked B v.length vn y = evalChebZ v y := by
  have h := packListZ_spec_aux B v
  dsimp only at h ⊢
  rcases hpack : packListZ B v with ⟨vp, vn, m⟩
  rw [hpack] at h
  intro hlt
  rcases h hlt with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun y => ?_⟩
  have h0 := h3 0 y
  simp only [Nat.zero_add, sub_mul, Finset.sum_sub_distrib] at h0
  exact h0

private lemma outerRows_spec (B : ℕ) (u v : List ℤ) :
    let (rows, ny, m, ok) := outerRows B (1 <<< B) u v
    ok = true →
      RowsWF B ny m rows ∧
      ∀ x y : ℝ, evalRows B ny rows x y = evalChebZ u x * evalChebZ v y := by
  dsimp only [outerRows]
  rcases hpack : packListZ B v with ⟨vp, vn, mv⟩
  intro hok
  have hmv_lt : mv < 2 ^ B := by
    have h1 := Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp hok).1
    rwa [shiftLeft_eq_mul, Nat.one_mul] at h1
  have hm_lt : maxAbsListZ u * mv < 2 ^ B := by
    have h2 := Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp hok).2
    rwa [shiftLeft_eq_mul, Nat.one_mul] at h2
  have hps := packListZ_spec B v
  rw [hpack] at hps
  rcases hps hmv_lt with ⟨hvp, hvn, hv_ev⟩
  -- Prove by induction on `u` (with a fixed bound `mu ≥ maxAbsListZ u`)
  have haux : ∀ (u' : List ℤ) (mu : ℕ), maxAbsListZ u' ≤ mu → mu * mv < 2 ^ B →
      RowsWF B v.length (mu * mv) (u'.map fun ui =>
        if ui < 0 then (ui.natAbs * vn, ui.natAbs * vp) else (ui.natAbs * vp, ui.natAbs * vn)) ∧
      ∀ (k : ℕ) (x y : ℝ),
        evalRowsAux B v.length k (u'.map fun ui =>
          if ui < 0 then (ui.natAbs * vn, ui.natAbs * vp) else (ui.natAbs * vp, ui.natAbs * vn)) x y =
        evalChebAux k u' x * evalChebZ v y := by
    intro u'
    induction u' with
    | nil =>
        intro mu _ _
        exact ⟨rowsWF_nil _ _ _, fun k x y => by simp [evalRowsAux, evalChebAux]⟩
    | cons ui us ih =>
        intro mu hmu hlt
        simp only [maxAbsListZ] at hmu
        have hui_le : ui.natAbs ≤ mu := le_trans (le_max_left _ _) hmu
        have hus_le : maxAbsListZ us ≤ mu := le_trans (le_max_right _ _) hmu
        have hui_lt : ui.natAbs * mv < 2 ^ B := lt_of_le_of_lt (Nat.mul_le_mul_right mv hui_le) hlt
        have hih := ih mu hus_le hlt
        have hmp := (packedWF_mul hvp hui_lt).1
        have hmn := (packedWF_mul hvn hui_lt).1
        have hmp' := packedWF_weaken_m hmp (Nat.mul_le_mul_right mv hui_le)
        have hmn' := packedWF_weaken_m hmn (Nat.mul_le_mul_right mv hui_le)
        refine ⟨?_, fun k x y => ?_⟩
        · intro q hq
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · split_ifs
            · exact ⟨hmn', hmp'⟩
            · exact ⟨hmp', hmn'⟩
          · exact hih.1 q hq'
        · simp only [List.map_cons, evalChebAux]
          split_ifs with hui
          · simp only [evalRowsAux, hih.2 (k + 1) x y]
            rw [evalPacked_mul hvn hui_lt, evalPacked_mul hvp hui_lt]
            have hce : (ui : ℝ) = -((ui.natAbs : ℕ) : ℝ) := by
              have : ui = -(ui.natAbs : ℤ) := by omega
              exact_mod_cast this
            rw [← hv_ev y, hce]; ring
          · simp only [evalRowsAux, hih.2 (k + 1) x y]
            rw [evalPacked_mul hvp hui_lt, evalPacked_mul hvn hui_lt]
            have hce : (ui : ℝ) = ((ui.natAbs : ℕ) : ℝ) := by
              have : ui = (ui.natAbs : ℤ) := by omega
              rw [this]; simp
            rw [← hv_ev y, hce]; ring
  have hres := haux u (maxAbsListZ u) le_rfl hm_lt
  exact ⟨hres.1, fun x y => hres.2 0 x y⟩

private lemma sumOuterRows_spec (B : ℕ) (uvs : List (List ℤ × List ℤ)) :
    let (rows, ny, m, ok) := sumOuterRows B (1 <<< B) uvs
    ok = true →
      RowsWF B ny m rows ∧ m < 2 ^ B ∧
      ∀ x y : ℝ, evalRows B ny rows x y = evalSepChebZ uvs x y := by
  induction uvs with
  | nil =>
      intro _
      exact ⟨rowsWF_nil _ _ _, by positivity, fun x y => by simp [evalRows, evalRowsAux, evalSepChebZ]⟩
  | cons uv rest ih =>
      rcases uv with ⟨u, v⟩
      dsimp only [sumOuterRows]
      rcases ho : outerRows B (1 <<< B) u v with ⟨r1, ny1, m1, ok1⟩
      rcases hs : sumOuterRows B (1 <<< B) rest with ⟨r2, ny2, m2, ok2⟩
      rw [hs] at ih
      intro hok
      have hok12 : (ok1 && ok2) = true := ((Bool.and_eq_true _ _).mp hok).1
      have hok1 : ok1 = true := ((Bool.and_eq_true _ _).mp hok12).1
      have hok2 : ok2 = true := ((Bool.and_eq_true _ _).mp hok12).2
      have hm_lt : m1 + m2 < 2 ^ B := by
        have h := Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp hok).2
        rwa [shiftLeft_eq_mul, Nat.one_mul] at h
      have h1 := outerRows_spec B u v
      rw [ho] at h1
      rcases h1 hok1 with ⟨hwf1, hev1⟩
      rcases ih hok2 with ⟨hwf2, _, hev2⟩
      have hwf1' := rowsWF_weaken_ny hwf1 (le_max_left ny1 ny2)
      have hwf2' := rowsWF_weaken_ny hwf2 (le_max_right ny1 ny2)
      refine ⟨rowsWF_add hwf1' hwf2' hm_lt, hm_lt, fun x y => ?_⟩
      rw [evalRows_add hwf1' hwf2' hm_lt,
        evalRows_weaken_ny hwf1 (le_max_left ny1 ny2),
        evalRows_weaken_ny hwf2 (le_max_right ny1 ny2),
        hev1 x y, hev2 x y]
      simp [evalSepChebZ]

private lemma l1Row_spec_aux (B : ℕ) :
    ∀ (n s vp vn : ℕ) (y : ℝ), -1 ≤ y → y ≤ 1 →
      |∑ j ∈ Finset.range n,
        ((bitLane B j vp : ℝ) - (bitLane B j vn : ℝ)) * chebT (s + j) y| ≤
      (l1Row B n vp vn : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro s vp vn y _ _
      simp [l1Row]
  | succ n ih =>
      intro s vp vn y hy1 hy2
      dsimp only [l1Row]
      rw [Finset.sum_range_succ']
      have h0p : bitLane B 0 vp = vp - ((vp >>> B) <<< B) := by
        rw [sub_shiftRight_shiftLeft, bitLane_zero]
      have h0n : bitLane B 0 vn = vn - ((vn >>> B) <<< B) := by
        rw [sub_shiftRight_shiftLeft, bitLane_zero]
      have hrest : (∑ j ∈ Finset.range n,
          ((bitLane B (j + 1) vp : ℝ) - (bitLane B (j + 1) vn : ℝ)) * chebT (s + (j + 1)) y) =
          ∑ j ∈ Finset.range n,
            ((bitLane B j (vp >>> B) : ℝ) - (bitLane B j (vn >>> B) : ℝ)) * chebT ((s + 1) + j) y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bitLane_shiftRight_one, bitLane_shiftRight_one, show s + (j + 1) = (s + 1) + j by omega]
      rw [hrest, h0p, h0n]
      set ap := vp - ((vp >>> B) <<< B)
      set an := vn - ((vn >>> B) <<< B)
      have hd : |(ap : ℝ) - (an : ℝ)| = ((if an ≤ ap then ap - an else an - ap : ℕ) : ℝ) := by
        split_ifs with hle
        · rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
        · have hle' : ap ≤ an := by omega
          rw [Nat.cast_sub hle', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle'))]
      have hterm0 : |((ap : ℝ) - (an : ℝ)) * chebT (s + 0) y| ≤
          ((if an ≤ ap then ap - an else an - ap : ℕ) : ℝ) := by
        rw [abs_mul, hd]
        calc ((if an ≤ ap then ap - an else an - ap : ℕ) : ℝ) * |chebT (s + 0) y|
            ≤ ((if an ≤ ap then ap - an else an - ap : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (abs_chebT_le_one hy1 hy2 _) (Nat.cast_nonneg _)
          _ = _ := mul_one _
      have htail := ih (s + 1) (vp >>> B) (vn >>> B) y hy1 hy2
      rw [Nat.cast_add]
      linarith [abs_add_le
        (∑ j ∈ Finset.range n, ((bitLane B j (vp >>> B) : ℝ) - (bitLane B j (vn >>> B) : ℝ)) * chebT (s + 1 + j) y)
        (((ap : ℝ) - (an : ℝ)) * chebT (s + 0) y)]

private lemma l1Row_spec (B n vp vn : ℕ) {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    |evalPacked B n vp y - evalPacked B n vn y| ≤ (l1Row B n vp vn : ℝ) := by
  have h := l1Row_spec_aux B n 0 vp vn y hy1 hy2
  simp only [Nat.zero_add, sub_mul, Finset.sum_sub_distrib] at h
  exact h

private lemma l1Rows_spec_aux (B nCols : ℕ) (rows : List (ℕ × ℕ)) (k : ℕ)
    {x y : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    |evalRowsAux B nCols k rows x y| ≤ (l1Rows B nCols rows : ℝ) := by
  induction rows generalizing k with
  | nil => simp [evalRowsAux, l1Rows]
  | cons p rs ih =>
      rcases p with ⟨vp, vn⟩
      simp only [evalRowsAux, l1Rows, Nat.cast_add]
      have h0 : |(evalPacked B nCols vp y - evalPacked B nCols vn y) * chebT k x| ≤
          (l1Row B nCols vp vn : ℝ) := by
        rw [abs_mul]
        calc |evalPacked B nCols vp y - evalPacked B nCols vn y| * |chebT k x|
            ≤ (l1Row B nCols vp vn : ℝ) * 1 :=
              mul_le_mul (l1Row_spec B nCols vp vn hy1 hy2) (abs_chebT_le_one hx1 hx2 k)
                (abs_nonneg _) (Nat.cast_nonneg _)
          _ = _ := mul_one _
      have htail := ih (k + 1)
      linarith [abs_add_le ((evalPacked B nCols vp y - evalPacked B nCols vn y) * chebT k x)
        (evalRowsAux B nCols (k + 1) rs x y)]

/-! ## Section 5: Main Certified 2D Shift-Separation Theorems -/

theorem abs_evalChebZ_aff_sub_sep_le (B : ℕ) (p0 px py : ℤ) {q : ℕ} (hq : 0 < q)
    (cs : List ℤ) (uvs : List (List ℤ × List ℤ)) (eps : ℕ)
    (hcert : bitCheb2DSepChecked B p0 px py q cs uvs eps = true)
    {x y : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    |evalChebZ cs (((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) / (q : ℝ)) -
      evalSepChebZ uvs x y| ≤ (eps : ℝ) := by
  unfold bitCheb2DSepChecked at hcert
  dsimp only at hcert
  rcases hsum : sumOuterRows B (1 <<< B) uvs with ⟨uvRows, nyUV, mUV, okUV⟩
  rw [hsum] at hcert
  cases cs with
  | nil =>
      simp only [evalChebZ, evalChebAux, zero_sub, abs_neg]
      have hokUV : okUV = true := ((Bool.and_eq_true _ _).mp hcert).1
      have hle : l1Rows B nyUV uvRows ≤ eps := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcert).2
      have hs := sumOuterRows_spec B uvs
      rw [hsum] at hs
      rcases hs hokUV with ⟨_, _, hev⟩
      rw [← hev x y]
      exact le_trans (l1Rows_spec_aux B nyUV uvRows 0 hx1 hx2 hy1 hy2) (Nat.cast_le.mpr hle)
  | cons c0 rest =>
      dsimp only at hcert
      set linMult := 2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs
      rcases hcl : clenshaw2DGo B (1 <<< B) p0 px py q (q * q) linMult rest.reverse 1 [] [] 0 0 true with
        ⟨ok1, b1, b2, qPow, m1, m2⟩
      rw [hcl] at hcert
      have hpart := (Bool.and_eq_true _ _).mp hcert
      have hok_all : (okUV && ok1 && Nat.blt (linMult * m1 + 2 * (q * q) * m2 + 2 * qPow * c0.natAbs) (1 <<< B) &&
          Nat.blt (2 * qPow * mUV) (1 <<< B) &&
          Nat.blt (linMult * m1 + 2 * (q * q) * m2 + 2 * qPow * c0.natAbs + 2 * qPow * mUV) (1 <<< B)) = true :=
        hpart.1
      have hl1_le : l1Rows B (max (rest.length + 1) nyUV)
          (rowsAdd (rowsAddConst (2 * qPow * c0.natAbs) (decide (c0 < 0))
            (rowsAdd (rowsMul2Aff B p0 px py b1) (rowsScale (2 * (q * q)) (rowsNeg b2))))
            (rowsScale (2 * qPow) (rowsNeg uvRows))) ≤ 2 * qPow * eps :=
        of_decide_eq_true hpart.2
      have hok_4 := ((Bool.and_eq_true _ _).mp hok_all).1
      have hmTot_lt : linMult * m1 + 2 * (q * q) * m2 + 2 * qPow * c0.natAbs + 2 * qPow * mUV < 2 ^ B := by
        have h := Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp hok_all).2
        rwa [shiftLeft_eq_mul, Nat.one_mul] at h
      have hok_3 := ((Bool.and_eq_true _ _).mp hok_4).1
      have hmUVS_lt : 2 * qPow * mUV < 2 ^ B := by
        have h := Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp hok_4).2
        rwa [shiftLeft_eq_mul, Nat.one_mul] at h
      have hok_2 := ((Bool.and_eq_true _ _).mp hok_3).1
      have hmFin_lt : linMult * m1 + 2 * (q * q) * m2 + 2 * qPow * c0.natAbs < 2 ^ B := by
        have h := Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp hok_3).2
        rwa [shiftLeft_eq_mul, Nat.one_mul] at h
      have hokUV : okUV = true := ((Bool.and_eq_true _ _).mp hok_2).1
      have hok1 : ok1 = true := ((Bool.and_eq_true _ _).mp hok_2).2
      -- Apply sumOuterRows_spec
      have hs := sumOuterRows_spec B uvs
      rw [hsum] at hs
      rcases hs hokUV with ⟨huv_wf, _, huv_ev⟩
      -- Apply clenshaw2DGo_spec
      have hcs := clenshaw2DGo_spec B p0 px py hq x y rest.reverse 0 1 [] [] 0 0 true
        (by rw [hcl]; exact hok1) rfl (rowsWF_nil _ _ _) (rowsWF_nil _ _ _)
      rw [hcl] at hcs
      rcases hcs with ⟨_, hqPow, hb1_wf, hb2_wf, hcl_eq⟩
      simp only [Nat.zero_add, List.length_reverse, List.reverse_reverse] at hqPow hb1_wf hb2_wf hcl_eq
      have hnil0 : evalRows B 0 [] x y = 0 := rfl
      rw [hnil0] at hcl_eq
      simp only [mul_zero, zero_mul, sub_zero, add_zero] at hcl_eq
      -- Build WF and eval for `num`
      have hlm : linMult = 2 * p0.natAbs + 3 * px.natAbs + 3 * py.natAbs := rfl
      have haff := rowsWF_mul2Aff (p0 := p0) (px := px) (py := py) hb1_wf (by rw [← hlm]; omega)
      have hb2' := rowsWF_weaken_ny (rowsWF_neg hb2_wf) (Nat.le_succ rest.length)
      have hqb2 := rowsWF_scale hb2' (by omega : 2 * (q * q) * m2 < 2 ^ B)
      have hadd := rowsWF_add haff.1 hqb2 (by rw [← hlm]; omega)
      have hnum := rowsWF_addConst (neg := decide (c0 < 0)) (Nat.zero_lt_succ rest.length) hadd (by rw [← hlm]; omega)
      have hnum_eval :
          evalRows B (rest.length + 1)
            (rowsAddConst (2 * qPow * c0.natAbs) (decide (c0 < 0))
              (rowsAdd (rowsMul2Aff B p0 px py b1) (rowsScale (2 * (q * q)) (rowsNeg b2)))) x y =
          2 * ((q : ℝ) ^ rest.length) *
            evalChebZ (c0 :: rest) (((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) / (q : ℝ)) := by
        rw [hnum.2 x y, evalRows_add haff.1 hqb2 (by rw [← hlm]; omega), haff.2 x y,
          evalRows_scale hb2' (by omega), evalRows_weaken_ny (rowsWF_neg hb2_wf) (Nat.le_succ rest.length),
          evalRows_neg]
        have hc0_eq : (if decide (c0 < 0) = true then -((2 * qPow * c0.natAbs : ℕ) : ℝ)
            else ((2 * qPow * c0.natAbs : ℕ) : ℝ)) = 2 * ((q : ℝ) ^ rest.length) * (c0 : ℝ) := by
          by_cases hc : c0 < 0
          · simp only [hc, decide_true, ↓reduceIte]
            have hce : (c0 : ℝ) = -((c0.natAbs : ℕ) : ℝ) := by
              have : c0 = -(c0.natAbs : ℤ) := by omega
              exact_mod_cast this
            rw [hqPow, hce]; push_cast; ring
          · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hce : (c0 : ℝ) = ((c0.natAbs : ℕ) : ℝ) := by
              have : c0 = (c0.natAbs : ℤ) := by omega
              rw [this]; simp
            rw [hqPow, hce]; push_cast; ring
        have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
        set uZ : ℝ := ((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) / (q : ℝ)
        have huZ_eq : (p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y = (q : ℝ) * uZ := by
          dsimp only [uZ]; field_simp [hqR]
        have h2q2 : ((2 * (q * q) : ℕ) : ℝ) = 2 * (q : ℝ) ^ 2 := by push_cast; ring
        rw [hc0_eq, huZ_eq, h2q2]
        have hcheb : evalChebZ (c0 :: rest) uZ = (c0 : ℝ) + evalChebAux 1 rest uZ := by
          simp [evalChebZ, evalChebAux, chebT]
        rw [hcheb]
        change 2 * ((q : ℝ) * uZ) * evalRows B rest.length b1 x y +
            2 * (q : ℝ) ^ 2 * -evalRows B rest.length b2 x y +
            2 * (q : ℝ) ^ rest.length * (c0 : ℝ) =
          2 * (q : ℝ) ^ rest.length * ((c0 : ℝ) + evalChebAux 1 rest uZ)
        linarith
      -- Combine `num` and `-2*qPow * uvRows`
      set nCols := max (rest.length + 1) nyUV
      set diffRows := rowsAdd (rowsAddConst (2 * qPow * c0.natAbs) (decide (c0 < 0))
        (rowsAdd (rowsMul2Aff B p0 px py b1) (rowsScale (2 * (q * q)) (rowsNeg b2))))
        (rowsScale (2 * qPow) (rowsNeg uvRows))
      have hnum_wf' := rowsWF_weaken_ny hnum.1 (le_max_left (rest.length + 1) nyUV)
      have huv_sc := rowsWF_scale (rowsWF_neg huv_wf) hmUVS_lt
      have huv_wf' := rowsWF_weaken_ny huv_sc (le_max_right (rest.length + 1) nyUV)
      have hdiff_eval :
          evalRows B nCols diffRows x y =
          2 * ((q : ℝ) ^ rest.length) *
            (evalChebZ (c0 :: rest) (((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) / (q : ℝ)) -
              evalSepChebZ uvs x y) := by
        dsimp only [diffRows]
        rw [evalRows_add hnum_wf' huv_wf' (by rw [← hlm]; omega),
          evalRows_weaken_ny hnum.1 (le_max_left _ _),
          evalRows_weaken_ny huv_sc (le_max_right _ _),
          hnum_eval, evalRows_scale (rowsWF_neg huv_wf) hmUVS_lt, evalRows_neg, huv_ev x y, hqPow]
        push_cast; ring
      have hl1 := l1Rows_spec_aux B nCols diffRows 0 hx1 hx2 hy1 hy2
      change |evalRows B nCols diffRows x y| ≤ _ at hl1
      rw [hdiff_eval] at hl1
      have hpos : (0 : ℝ) < 2 * (q : ℝ) ^ rest.length := by
        have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        positivity
      rw [abs_mul, abs_of_pos hpos] at hl1
      have hbound : 2 * (q : ℝ) ^ rest.length *
          |evalChebZ (c0 :: rest) (((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) / (q : ℝ)) -
            evalSepChebZ uvs x y| ≤ 2 * (q : ℝ) ^ rest.length * (eps : ℝ) := by
        calc _ ≤ (l1Rows B nCols diffRows : ℝ) := hl1
          _ ≤ ((2 * qPow * eps : ℕ) : ℝ) := Nat.cast_le.mpr hl1_le
          _ = 2 * (q : ℝ) ^ rest.length * (eps : ℝ) := by rw [hqPow]; push_cast; ring
      exact le_of_mul_le_mul_left hbound hpos

/-- Main scaled shift-separation theorem on `[0, A] × [0, B_len]` inside `[0, L]`:
if `S = SU + SV` and `2 * (a + b) / L - 1 = (p0 + px * (2a/A - 1) + py * (2b/B_len - 1)) / q`,
then `|evalChebScaled S L cs (a + b) - ∑_{(u,v) ∈ uvs} evalChebScaled SU A u a * evalChebScaled SV B_len v b| ≤ eps / 2^S`. -/
theorem abs_evalChebScaled_add_sub_sep_le (S SU SV B : ℕ) (hS : SU + SV = S)
    {A B_len L : ℝ} (hA : 0 < A) (hB : 0 < B_len) (hL : 0 < L)
    (p0 px py : ℤ) {q : ℕ} (hq : 0 < q)
    (hpx : A / L = (px : ℝ) / (q : ℝ))
    (hpy : B_len / L = (py : ℝ) / (q : ℝ))
    (hp0 : (A + B_len) / L - 1 = (p0 : ℝ) / (q : ℝ))
    (cs : List ℤ) (uvs : List (List ℤ × List ℤ)) (eps : ℕ)
    (hcert : bitCheb2DSepChecked B p0 px py q cs uvs eps = true)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ A) (hb0 : 0 ≤ b) (hb1 : b ≤ B_len) :
    |evalChebScaled S L cs (a + b) -
      (uvs.map fun (u, v) => evalChebScaled SU A u a * evalChebScaled SV B_len v b).sum| ≤
      (eps : ℝ) / (2 : ℝ) ^ S := by
  set x : ℝ := 2 * (a / A) - 1
  set y : ℝ := 2 * (b / B_len) - 1
  have hx1 : -1 ≤ x := by
    have : 0 ≤ a / A := div_nonneg ha0 hA.le
    linarith
  have hx2 : x ≤ 1 := by
    have : a / A ≤ 1 := (div_le_one hA).mpr ha1
    linarith
  have hy1 : -1 ≤ y := by
    have : 0 ≤ b / B_len := div_nonneg hb0 hB.le
    linarith
  have hy2 : y ≤ 1 := by
    have : b / B_len ≤ 1 := (div_le_one hB).mpr hb1
    linarith
  have harg : 2 * ((a + b) / L) - 1 = ((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) / (q : ℝ) := by
    have hA0 : A ≠ 0 := hA.ne'
    have hB0 : B_len ≠ 0 := hB.ne'
    have hL0 : L ≠ 0 := hL.ne'
    have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    have h1 : (px : ℝ) / (q : ℝ) * x = 2 * (a / L) - A / L := by
      rw [← hpx]; dsimp only [x]; field_simp [hA0, hL0]
    have h2 : (py : ℝ) / (q : ℝ) * y = 2 * (b / L) - B_len / L := by
      rw [← hpy]; dsimp only [y]; field_simp [hB0, hL0]
    calc 2 * ((a + b) / L) - 1
        = ((A + B_len) / L - 1) + (2 * (a / L) - A / L) + (2 * (b / L) - B_len / L) := by
          field_simp [hL0]; ring
      _ = (p0 : ℝ) / (q : ℝ) + (px : ℝ) / (q : ℝ) * x + (py : ℝ) / (q : ℝ) * y := by
          rw [hp0, h1, h2]
      _ = ((p0 : ℝ) + (px : ℝ) * x + (py : ℝ) * y) / (q : ℝ) := by
          field_simp [hq0]
  have hsum_eq : ∀ l : List (List ℤ × List ℤ),
      (l.map fun (u, v) => evalChebScaled SU A u a * evalChebScaled SV B_len v b).sum =
      evalSepChebZ l x y / (2 : ℝ) ^ S := by
    intro l
    unfold evalSepChebZ
    have hpow : (2 : ℝ) ^ S = (2 : ℝ) ^ SU * (2 : ℝ) ^ SV := by rw [← hS, pow_add]
    induction l with
    | nil => simp
    | cons uv rest ih =>
        rcases uv with ⟨u, v⟩
        simp only [List.map_cons, List.sum_cons]
        rw [ih, hpow]
        simp only [evalChebScaled, inv_pow, ← div_eq_inv_mul]
        change evalChebZ u x / (2 : ℝ) ^ SU * (evalChebZ v y / (2 : ℝ) ^ SV) +
            (List.map (fun x_1 => evalChebZ x_1.1 x * evalChebZ x_1.2 y) rest).sum /
              ((2 : ℝ) ^ SU * (2 : ℝ) ^ SV) =
          (evalChebZ u x * evalChebZ v y +
            (List.map (fun x_1 => evalChebZ x_1.1 x * evalChebZ x_1.2 y) rest).sum) /
            ((2 : ℝ) ^ SU * (2 : ℝ) ^ SV)
        ring
  have hcore := abs_evalChebZ_aff_sub_sep_le B p0 px py hq cs uvs eps hcert hx1 hx2 hy1 hy2
  rw [hsum_eq uvs]
  unfold evalChebScaled
  rw [harg, inv_pow, ← div_eq_inv_mul, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)]
  exact div_le_div_of_nonneg_right hcore (by positivity)

end TruthMines.UnconditionalPrimeGaps
