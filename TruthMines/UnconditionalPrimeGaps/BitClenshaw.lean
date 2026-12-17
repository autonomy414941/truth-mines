import TruthMines.UnconditionalPrimeGaps.ChebyshevTubeAlgebra

/-!
# Bit-Packed Clenshaw Affine Chebyshev Evaluator (`BitClenshaw`)

Provides a fast, exact, overflow-checked bit-packed Clenshaw evaluator `bitAffineTube` for
composing a scaled Chebyshev tube `InChebTube S γ₁ cs eps f` with an affine map
`L : [0, γ₂] → [0, γ₁]` whose Chebyshev coordinates satisfy
`2 * (L x / γ₁) - 1 = (pB + (2 * (x / γ₂) - 1)) / q`.

All polynomial coefficients are packed into two unsigned `Nat` words `(Vp, Vn)` (positive and
negative lanes of width `B` bits) so each Clenshaw step reduces to a handful of native GMP
`Nat` operations instead of `O(deg)` list traversals, while tracking a scalar lane upper bound
`m < 2^B` that guarantees zero inter-lane carries.
-/

set_option autoImplicit false

open scoped BigOperators
open Set

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Bit-Packed Lane Primitives -/

/-- Extract lane `k` of width `B` bits from `V`. -/
def bitLane (B k V : ℕ) : ℕ :=
  (V >>> (k * B)) % (2 ^ B)

/-- Multiply a packed Chebyshev polynomial `V` by `2 * z` (`T_0 ↦ 2 T_1`, `T_1 ↦ T_0 + T_2`,
`T_k ↦ T_{k-1} + T_{k+1}`). -/
def mul2ZPacked (B V : ℕ) : ℕ :=
  let hi := V >>> B
  let v0 := V - (hi <<< B)
  (V <<< B) + hi + (v0 <<< B)

/-- Multiply a sign-split packed Chebyshev polynomial `(Vp, Vn)` by `2 * (pB + z)`. -/
def mul2LinPacked (B : ℕ) (pB : ℤ) (Vp Vn : ℕ) : ℕ × ℕ :=
  let m2 := 2 * pB.natAbs
  let zp := mul2ZPacked B Vp
  let zn := mul2ZPacked B Vn
  if pB < 0 then
    (m2 * Vn + zp, m2 * Vp + zn)
  else
    (m2 * Vp + zp, m2 * Vn + zn)

/-- Overflow-checked bit-packed Clenshaw loop over the reversed tail `[c_d, ..., c_1]`.
Returns `(ok, b1p, b1n, b2p, b2n, qPow, m1, m2)`. -/
def clenshawPackedGo (B lim : ℕ) (pB : ℤ) (q q2 : ℕ) :
    List ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool →
      Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | [], qPow, b1p, b1n, b2p, b2n, m1, m2, ok =>
      (ok, b1p, b1n, b2p, b2n, qPow, m1, m2)
  | c :: cs, qPow, b1p, b1n, b2p, b2n, m1, m2, ok =>
      let (t1p, t1n) := mul2LinPacked B pB b1p b1n
      let cTerm := qPow * c.natAbs
      let bkp := t1p + q2 * b2n + (if c < 0 then 0 else cTerm)
      let bkn := t1n + q2 * b2p + (if c < 0 then cTerm else 0)
      let mk := (2 * pB.natAbs + 3) * m1 + q2 * m2 + cTerm
      let ok' := ok && Nat.blt mk lim
      clenshawPackedGo B lim pB q q2 cs (qPow * q) bkp bkn b1p b1n mk m1 ok'

/-- Unpack `n` signed lanes of width `B` from `(vp, vn)` and truncate-divide each by `denom`. -/
def unpackSignedDiv (B denom : ℕ) : ℕ → ℕ → ℕ → List ℤ
  | 0, _, _ => []
  | n + 1, vp, vn =>
      let vpHi := vp >>> B
      let vnHi := vn >>> B
      let ap := vp - (vpHi <<< B)
      let an := vn - (vnHi <<< B)
      let val : ℤ :=
        if an ≤ ap then Int.ofNat ((ap - an) / denom)
        else -Int.ofNat ((an - ap) / denom)
      val :: unpackSignedDiv B denom n vpHi vnHi

/-- Checked bit-packed Clenshaw affine shift of a Chebyshev tube `(cs, eps)` along
`u(z) = (pB + z) / q`. Returns `(ok, (outCs, outEps))`; when `ok = true`, no lane overflow
occurred and `outCs, outEps` is a certified `InChebTube` on the target domain. -/
def bitAffineTubeChecked (B : ℕ) (pB : ℤ) (q : ℕ) (cs : List ℤ) (eps : ℕ) :
    Bool × (List ℤ × ℕ) :=
  match cs with
  | [] => (true, ([], eps))
  | c0 :: rest =>
      let lim := 1 <<< B
      let q2 := q * q
      let (ok1, b1p, b1n, b2p, b2n, qPow, m1, m2) :=
        clenshawPackedGo B lim pB q q2 rest.reverse 1 0 0 0 0 0 0 true
      let (t1p, t1n) := mul2LinPacked B pB b1p b1n
      let c0Term := 2 * qPow * c0.natAbs
      let nump := t1p + 2 * q2 * b2n + (if c0 < 0 then 0 else c0Term)
      let numn := t1n + 2 * q2 * b2p + (if c0 < 0 then c0Term else 0)
      let mFinal := (2 * pB.natAbs + 3) * m1 + 2 * q2 * m2 + c0Term
      let ok := ok1 && Nat.blt mFinal lim
      let n := rest.length + 1
      let outCs := unpackSignedDiv B (2 * qPow) n nump numn
      (ok, (outCs, eps + n))

/-! ## Section 2: Lane Arithmetic & Packed Chebyshev Evaluation -/

/-- A packed `Nat` `V` is well-formed for `n` lanes of width `B` with per-lane cap `m` if
`V < 2^(n * B)` and every lane `k` satisfies `bitLane B k V ≤ m`. -/
def PackedWF (B n m V : ℕ) : Prop :=
  V < 2 ^ (n * B) ∧ ∀ k : ℕ, bitLane B k V ≤ m

/-- Evaluate the first `n` lanes of a packed `Nat` `V` as a Chebyshev polynomial at `z`. -/
noncomputable def evalPacked (B n V : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (bitLane B k V : ℝ) * chebT k z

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

private lemma packedWF_mul2LinPacked {B n m : ℕ} {pB : ℤ} {Vp Vn : ℕ}
    (hVp : PackedWF B n m Vp) (hVn : PackedWF B n m Vn)
    (hcap : (2 * pB.natAbs + 3) * m < 2 ^ B) :
    let res := mul2LinPacked B pB Vp Vn
    PackedWF B (n + 1) ((2 * pB.natAbs + 3) * m) res.1 ∧
    PackedWF B (n + 1) ((2 * pB.natAbs + 3) * m) res.2 ∧
    ∀ z : ℝ,
      evalPacked B (n + 1) res.1 z - evalPacked B (n + 1) res.2 z =
        2 * ((pB : ℝ) + z) * (evalPacked B n Vp z - evalPacked B n Vn z) := by
  have hm2 : 2 * pB.natAbs * m < 2 ^ B := by
    have : 2 * pB.natAbs * m ≤ (2 * pB.natAbs + 3) * m := Nat.mul_le_mul_right m (by omega)
    omega
  have hm3 : 3 * m < 2 ^ B := by
    have : 3 * m ≤ (2 * pB.natAbs + 3) * m := Nat.mul_le_mul_right m (by omega)
    omega
  have hzp := packedWF_mul2ZPacked hVp hm3
  have hzn := packedWF_mul2ZPacked hVn hm3
  have hVp' := packedWF_weaken_n hVp (Nat.le_succ n)
  have hVn' := packedWF_weaken_n hVn (Nat.le_succ n)
  have hmp := packedWF_mul hVp' hm2
  have hmn := packedWF_mul hVn' hm2
  dsimp only [mul2LinPacked]
  split_ifs with hpB
  · have h1 := packedWF_add hmn.1 hzp.1 (by nlinarith)
    have h2 := packedWF_add hmp.1 hzn.1 (by nlinarith)
    refine ⟨packedWF_weaken_m h1.1 (by nlinarith), packedWF_weaken_m h2.1 (by nlinarith), fun z => ?_⟩
    rw [evalPacked_add hmn.1 hzp.1 (by nlinarith), evalPacked_add hmp.1 hzn.1 (by nlinarith),
      evalPacked_mul hVn' hm2, evalPacked_mul hVp' hm2,
      evalPacked_weaken_n hVp (Nat.le_succ n), evalPacked_weaken_n hVn (Nat.le_succ n),
      hzp.2 z, hzn.2 z]
    have hpB_eq : (pB : ℝ) = -((pB.natAbs : ℕ) : ℝ) := by
      have : pB = -(pB.natAbs : ℤ) := by omega
      exact_mod_cast this
    rw [hpB_eq]; push_cast; ring
  · have h1 := packedWF_add hmp.1 hzp.1 (by nlinarith)
    have h2 := packedWF_add hmn.1 hzn.1 (by nlinarith)
    refine ⟨packedWF_weaken_m h1.1 (by nlinarith), packedWF_weaken_m h2.1 (by nlinarith), fun z => ?_⟩
    rw [evalPacked_add hmp.1 hzp.1 (by nlinarith), evalPacked_add hmn.1 hzn.1 (by nlinarith),
      evalPacked_mul hVp' hm2, evalPacked_mul hVn' hm2,
      evalPacked_weaken_n hVp (Nat.le_succ n), evalPacked_weaken_n hVn (Nat.le_succ n),
      hzp.2 z, hzn.2 z]
    have hpB_eq : (pB : ℝ) = ((pB.natAbs : ℕ) : ℝ) := by
      have : pB = (pB.natAbs : ℤ) := by omega
      rw [this]; simp
    rw [hpB_eq]; push_cast; ring

/-! ## Section 3: Clenshaw Recurrence Correctness & Tube Certificate -/

/-- Mathematical sum `∑_{j=0}^{cs.length - 1} cs[cs.length - 1 - j] * T_{j+1}(u)`. -/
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

private lemma clenshawPackedGo_spec (B : ℕ) (pB : ℤ) {q : ℕ} (hq : 0 < q) (z : ℝ) :
    let uZ : ℝ := ((pB : ℝ) + z) / (q : ℝ)
    ∀ (rem : List ℤ) (s qPow b1p b1n b2p b2n m1 m2 : ℕ) (ok : Bool),
      (clenshawPackedGo B (1 <<< B) pB q (q * q) rem qPow b1p b1n b2p b2n m1 m2 ok).1 = true →
      qPow = q ^ s →
      PackedWF B s m1 b1p → PackedWF B s m1 b1n →
      PackedWF B s m2 b2p → PackedWF B s m2 b2n →
      let (okOut, b1p', b1n', b2p', b2n', qPow', m1', m2') :=
        clenshawPackedGo B (1 <<< B) pB q (q * q) rem qPow b1p b1n b2p b2n m1 m2 ok
      okOut = true ∧
      qPow' = q ^ (s + rem.length) ∧
      PackedWF B (s + rem.length) m1' b1p' ∧
      PackedWF B (s + rem.length) m1' b1n' ∧
      PackedWF B (s + rem.length) m2' b2p' ∧
      PackedWF B (s + rem.length) m2' b2n' ∧
      (q : ℝ) * uZ * (evalPacked B (s + rem.length) b1p' z - evalPacked B (s + rem.length) b1n' z) -
          (q : ℝ) ^ 2 * (evalPacked B (s + rem.length) b2p' z - evalPacked B (s + rem.length) b2n' z) =
        ((q : ℝ) ^ (s + rem.length)) * evalChebAux 1 rem.reverse uZ +
          ((q : ℝ) ^ rem.length) *
            ((q : ℝ) * (evalPacked B s b1p z - evalPacked B s b1n z) * chebT (rem.length + 1) uZ -
              (q : ℝ) ^ 2 * (evalPacked B s b2p z - evalPacked B s b2n z) * chebT rem.length uZ) := by
  intro uZ rem
  induction rem with
  | nil =>
      intro s qPow b1p b1n b2p b2n m1 m2 ok hok hqPow hb1p hb1n hb2p hb2n
      dsimp only [clenshawPackedGo] at hok ⊢
      refine ⟨hok, by simpa using hqPow, by simpa using hb1p, by simpa using hb1n,
        by simpa using hb2p, by simpa using hb2n, ?_⟩
      simp; ring
  | cons c cs ih =>
      intro s qPow b1p b1n b2p b2n m1 m2 ok hok hqPow hb1p hb1n hb2p hb2n
      dsimp only [clenshawPackedGo] at hok ⊢
      set t1 := mul2LinPacked B pB b1p b1n
      set cTerm := qPow * c.natAbs
      set bkp := t1.1 + q * q * b2n + (if c < 0 then 0 else cTerm)
      set bkn := t1.2 + q * q * b2p + (if c < 0 then cTerm else 0)
      set mk := (2 * pB.natAbs + 3) * m1 + q * q * m2 + cTerm
      set ok' := ok && Nat.blt mk (1 <<< B)
      -- First prove ok' = true from hok (since clenshawPackedGo preserves false):
      have hok_mono : ∀ (l : List ℤ) (a1 a2 a3 a4 a5 a6 a7 : ℕ),
          (clenshawPackedGo B (1 <<< B) pB q (q * q) l a1 a2 a3 a4 a5 a6 a7 false).1 = false := by
        intro l
        induction l with
        | nil => intros; rfl
        | cons _ _ ihl =>
            intro a1 a2 a3 a4 a5 a6 a7
            simpa [clenshawPackedGo] using ihl _ _ _ _ _ _ _
      have hok' : ok' = true := by
        cases h : ok'
        · rw [h] at hok
          have := hok_mono cs (qPow * q) bkp bkn b1p b1n mk m1
          rw [this] at hok; cases hok
        · rfl
      have hmk_lt : mk < 2 ^ B := by
        have hblt : Nat.blt mk (1 <<< B) = true := (Bool.and_eq_true _ _).mp hok' |>.2
        have hlt := Nat.blt_eq.mp hblt
        rwa [shiftLeft_eq_mul, Nat.one_mul] at hlt
      have hlin := packedWF_mul2LinPacked hb1p hb1n (by omega : (2 * pB.natAbs + 3) * m1 < 2 ^ B)
      have hb2p' := packedWF_weaken_n hb2p (Nat.le_succ s)
      have hb2n' := packedWF_weaken_n hb2n (Nat.le_succ s)
      have hqb2n := packedWF_mul hb2n' (by omega : q * q * m2 < 2 ^ B)
      have hqb2p := packedWF_mul hb2p' (by omega : q * q * m2 < 2 ^ B)
      have haddp := packedWF_add hlin.1 hqb2n.1 (by omega : (2 * pB.natAbs + 3) * m1 + q * q * m2 < 2 ^ B)
      have haddn := packedWF_add hlin.2.1 hqb2p.1 (by omega : (2 * pB.natAbs + 3) * m1 + q * q * m2 < 2 ^ B)
      have hcp := packedWF_const (B := B) (n := s + 1) (m := cTerm) (c := if c < 0 then 0 else cTerm)
        (Nat.zero_lt_succ s) (by split_ifs <;> omega) (by omega : cTerm < 2 ^ B)
      have hcn := packedWF_const (B := B) (n := s + 1) (m := cTerm) (c := if c < 0 then cTerm else 0)
        (Nat.zero_lt_succ s) (by split_ifs <;> omega) (by omega : cTerm < 2 ^ B)
      have hbkp_wf := packedWF_add haddp.1 hcp.1 (by omega)
      have hbkn_wf := packedWF_add haddn.1 hcn.1 (by omega)
      have hb1p' := packedWF_weaken_n hb1p (Nat.le_succ s)
      have hb1n' := packedWF_weaken_n hb1n (Nat.le_succ s)
      have hih := ih (s + 1) (qPow * q) bkp bkn b1p b1n mk m1 ok' hok
        (by rw [hqPow, pow_succ]) hbkp_wf.1 hbkn_wf.1 hb1p' hb1n'
      have hlen : s + 1 + cs.length = s + (c :: cs).length := by simp; omega
      rcases hih with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨h1, by rwa [hlen] at h2, by rwa [hlen] at h3, by rwa [hlen] at h4,
        by rwa [hlen] at h5, by rwa [hlen] at h6, ?_⟩
      -- Evaluate `evalPacked B (s + 1) bkp z - evalPacked B (s + 1) bkn z`:
      have hbk_eval :
          evalPacked B (s + 1) bkp z - evalPacked B (s + 1) bkn z =
            2 * ((pB : ℝ) + z) * (evalPacked B s b1p z - evalPacked B s b1n z) -
              (q : ℝ) ^ 2 * (evalPacked B s b2p z - evalPacked B s b2n z) +
              ((q : ℝ) ^ s) * (c : ℝ) := by
        dsimp only [bkp, bkn]
        rw [evalPacked_add haddp.1 hcp.1 (by omega), evalPacked_add haddn.1 hcn.1 (by omega),
          evalPacked_add hlin.1 hqb2n.1 (by omega), evalPacked_add hlin.2.1 hqb2p.1 (by omega),
          evalPacked_mul hb2n' (by omega), evalPacked_mul hb2p' (by omega),
          evalPacked_weaken_n hb2n (Nat.le_succ s), evalPacked_weaken_n hb2p (Nat.le_succ s),
          evalPacked_const (B := B) (n := s + 1) (m := cTerm) (c := if c < 0 then 0 else cTerm)
            (Nat.zero_lt_succ s) (by split_ifs <;> omega) (by omega),
          evalPacked_const (B := B) (n := s + 1) (m := cTerm) (c := if c < 0 then cTerm else 0)
            (Nat.zero_lt_succ s) (by split_ifs <;> omega) (by omega)]
        have hlinE := hlin.2.2 z
        have hc_diff : ((if c < 0 then 0 else cTerm : ℕ) : ℝ) -
            ((if c < 0 then cTerm else 0 : ℕ) : ℝ) = ((q : ℝ) ^ s) * (c : ℝ) := by
          split_ifs with hc
          · have hc_eq : (c : ℝ) = -((c.natAbs : ℕ) : ℝ) := by
              have : c = -(c.natAbs : ℤ) := by omega
              exact_mod_cast this
            dsimp only [cTerm]; rw [hqPow, hc_eq]; push_cast; ring
          · have hc_eq : (c : ℝ) = ((c.natAbs : ℕ) : ℝ) := by
              have : c = (c.natAbs : ℤ) := by omega
              rw [this]; simp
            dsimp only [cTerm]; rw [hqPow, hc_eq]; push_cast; ring
        have hq2cast : ((q * q : ℕ) : ℝ) = (q : ℝ) ^ 2 := by push_cast; ring
        rw [hq2cast]
        linarith
      rw [← hlen]
      rw [h7, hbk_eval, evalPacked_weaken_n hb1p (Nat.le_succ s),
        evalPacked_weaken_n hb1n (Nat.le_succ s)]
      rw [List.reverse_cons, evalChebAux_reverse_snoc]
      have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      have huZ_eq : (pB : ℝ) + z = (q : ℝ) * uZ := by
        dsimp only [uZ]; field_simp [hqR]
      rw [huZ_eq, List.length_reverse, List.length_cons]
      have hrec := chebT_add_two cs.length uZ
      have hlen1 : 1 + cs.length = cs.length + 1 := by omega
      have hlen2 : cs.length + 1 + 1 = cs.length + 2 := by omega
      rw [hlen1, hlen2, hlen, List.length_cons, pow_succ (q : ℝ) cs.length,
        pow_add (q : ℝ) s (cs.length + 1), pow_succ (q : ℝ) cs.length, hrec]
      ring

private lemma unpackSignedDiv_eval_err (B denom : ℕ) (hd : 0 < denom) {z : ℝ}
    (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ∀ (n vp vn m : ℕ),
      PackedWF B n m vp → PackedWF B n m vn → m < 2 ^ B →
      |(denom : ℝ) * evalChebZ (unpackSignedDiv B denom n vp vn) z -
          (evalPacked B n vp z - evalPacked B n vn z)| ≤
        (n : ℝ) * (denom : ℝ) := by
  intro n vp vn m hvp hvn hm
  -- Stronger statement for `evalChebAux k` so we can induct cleanly on `n`:
  suffices hgen : ∀ (k n vp vn : ℕ),
      PackedWF B n m vp → PackedWF B n m vn →
      |(denom : ℝ) * evalChebAux k (unpackSignedDiv B denom n vp vn) z -
          (∑ j ∈ Finset.range n, ((bitLane B j vp : ℝ) - (bitLane B j vn : ℝ)) * chebT (k + j) z)| ≤
        (n : ℝ) * (denom : ℝ) by
    have h0 := hgen 0 n vp vn hvp hvn
    unfold evalChebZ evalPacked
    rw [← Finset.sum_sub_distrib]
    simpa [sub_mul] using h0
  intro k n
  induction n generalizing k with
  | zero =>
      intro vp vn _ _
      simp [unpackSignedDiv]
  | succ n ih =>
      intro vp vn hvp hvn
      dsimp only [unpackSignedDiv, evalChebAux]
      have hap : vp - ((vp >>> B) <<< B) = bitLane B 0 vp := by
        rw [sub_shiftRight_shiftLeft, bitLane_zero]
      have han : vn - ((vn >>> B) <<< B) = bitLane B 0 vn := by
        rw [sub_shiftRight_shiftLeft, bitLane_zero]
      have hvp' : PackedWF B n m (vp >>> B) := by
        refine ⟨?_, fun j => by rw [bitLane_shiftRight_one]; exact hvp.2 _⟩
        rw [shiftRight_eq_div, Nat.div_lt_iff_lt_mul (by positivity)]
        rw [← pow_add, show n * B + B = (n + 1) * B by ring]
        exact hvp.1
      have hvn' : PackedWF B n m (vn >>> B) := by
        refine ⟨?_, fun j => by rw [bitLane_shiftRight_one]; exact hvn.2 _⟩
        rw [shiftRight_eq_div, Nat.div_lt_iff_lt_mul (by positivity)]
        rw [← pow_add, show n * B + B = (n + 1) * B by ring]
        exact hvn.1
      have hih := ih (k + 1) (vp >>> B) (vn >>> B) hvp' hvn'
      have hsum_split :
          (∑ j ∈ Finset.range (n + 1),
              ((bitLane B j vp : ℝ) - (bitLane B j vn : ℝ)) * chebT (k + j) z) =
            ((bitLane B 0 vp : ℝ) - (bitLane B 0 vn : ℝ)) * chebT k z +
              ∑ j ∈ Finset.range n,
                ((bitLane B j (vp >>> B) : ℝ) - (bitLane B j (vn >>> B) : ℝ)) *
                  chebT (k + 1 + j) z := by
        rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bitLane_shiftRight_one, bitLane_shiftRight_one, show k + (j + 1) = k + 1 + j by omega]
      rw [hsum_split, hap, han]
      set ap := bitLane B 0 vp
      set an := bitLane B 0 vn
      set val : ℤ := if an ≤ ap then Int.ofNat ((ap - an) / denom) else -Int.ofNat ((an - ap) / denom)
      have h0err : |(denom : ℝ) * (val : ℝ) - ((ap : ℝ) - (an : ℝ))| ≤ (denom : ℝ) := by
        dsimp only [val]
        split_ifs with hle
        · have hdm := Nat.div_add_mod (ap - an) denom
          have hmod : (ap - an) % denom < denom := Nat.mod_lt _ hd
          have hdiff : ((ap : ℝ) - (an : ℝ)) = ((ap - an : ℕ) : ℝ) := by
            rw [Nat.cast_sub hle]
          rw [hdiff]
          have hcast : ((ap - an : ℕ) : ℝ) = (denom : ℝ) * (((ap - an) / denom : ℕ) : ℝ) +
              (((ap - an) % denom : ℕ) : ℝ) := by
            exact_mod_cast hdm.symm
          have hvalR : ((Int.ofNat ((ap - an) / denom) : ℤ) : ℝ) = (((ap - an) / denom : ℕ) : ℝ) := by
            rw [Int.ofNat_eq_natCast, Int.cast_natCast]
          rw [hvalR, hcast]
          have hmodR : (((ap - an) % denom : ℕ) : ℝ) ≤ (denom : ℝ) := by exact_mod_cast hmod.le
          have hmod0 : (0 : ℝ) ≤ (((ap - an) % denom : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [show (denom : ℝ) * (((ap - an) / denom : ℕ) : ℝ) -
              ((denom : ℝ) * (((ap - an) / denom : ℕ) : ℝ) + (((ap - an) % denom : ℕ) : ℝ)) =
              -(((ap - an) % denom : ℕ) : ℝ) by ring, abs_neg, abs_of_nonneg hmod0]
          exact hmodR
        · have hle' : ap ≤ an := by omega
          have hdm := Nat.div_add_mod (an - ap) denom
          have hmod : (an - ap) % denom < denom := Nat.mod_lt _ hd
          have hdiff : ((an : ℝ) - (ap : ℝ)) = ((an - ap : ℕ) : ℝ) := by
            rw [Nat.cast_sub hle']
          have hcast : ((an - ap : ℕ) : ℝ) = (denom : ℝ) * (((an - ap) / denom : ℕ) : ℝ) +
              (((an - ap) % denom : ℕ) : ℝ) := by
            exact_mod_cast hdm.symm
          have hvalR : ((-Int.ofNat ((an - ap) / denom) : ℤ) : ℝ) = -(((an - ap) / denom : ℕ) : ℝ) := by
            rw [Int.cast_neg, Int.ofNat_eq_natCast, Int.cast_natCast]
          rw [hvalR]
          have hmodR : (((an - ap) % denom : ℕ) : ℝ) ≤ (denom : ℝ) := by exact_mod_cast hmod.le
          have hmod0 : (0 : ℝ) ≤ (((an - ap) % denom : ℕ) : ℝ) := Nat.cast_nonneg _
          have hrew : (denom : ℝ) * (-(((an - ap) / denom : ℕ) : ℝ)) - ((ap : ℝ) - (an : ℝ)) =
              (((an - ap) % denom : ℕ) : ℝ) := by linarith
          rw [hrew, abs_of_nonneg hmod0]
          exact hmodR
      have hT : |chebT k z| ≤ 1 := abs_chebT_le_one hz1 hz2 k
      have hterm0 : |((denom : ℝ) * (val : ℝ) - ((ap : ℝ) - (an : ℝ))) * chebT k z| ≤ (denom : ℝ) := by
        rw [abs_mul]
        calc |(denom : ℝ) * (val : ℝ) - ((ap : ℝ) - (an : ℝ))| * |chebT k z|
            ≤ (denom : ℝ) * 1 := mul_le_mul h0err hT (abs_nonneg _) (Nat.cast_nonneg _)
          _ = (denom : ℝ) := mul_one _
      have hsplit_abs :
          (denom : ℝ) * ((val : ℝ) * chebT k z +
              evalChebAux (k + 1) (unpackSignedDiv B denom n (vp >>> B) (vn >>> B)) z) -
            (((ap : ℝ) - (an : ℝ)) * chebT k z +
              ∑ j ∈ Finset.range n,
                ((bitLane B j (vp >>> B) : ℝ) - (bitLane B j (vn >>> B) : ℝ)) *
                  chebT (k + 1 + j) z) =
            ((denom : ℝ) * (val : ℝ) - ((ap : ℝ) - (an : ℝ))) * chebT k z +
              ((denom : ℝ) * evalChebAux (k + 1) (unpackSignedDiv B denom n (vp >>> B) (vn >>> B)) z -
                ∑ j ∈ Finset.range n,
                  ((bitLane B j (vp >>> B) : ℝ) - (bitLane B j (vn >>> B) : ℝ)) *
                    chebT (k + 1 + j) z) := by ring
      rw [hsplit_abs]
      calc |((denom : ℝ) * (val : ℝ) - ((ap : ℝ) - (an : ℝ))) * chebT k z +
              ((denom : ℝ) * evalChebAux (k + 1) (unpackSignedDiv B denom n (vp >>> B) (vn >>> B)) z -
                ∑ j ∈ Finset.range n,
                  ((bitLane B j (vp >>> B) : ℝ) - (bitLane B j (vn >>> B) : ℝ)) *
                    chebT (k + 1 + j) z)|
          ≤ |((denom : ℝ) * (val : ℝ) - ((ap : ℝ) - (an : ℝ))) * chebT k z| +
              |(denom : ℝ) * evalChebAux (k + 1) (unpackSignedDiv B denom n (vp >>> B) (vn >>> B)) z -
                ∑ j ∈ Finset.range n,
                  ((bitLane B j (vp >>> B) : ℝ) - (bitLane B j (vn >>> B) : ℝ)) *
                    chebT (k + 1 + j) z| := abs_add_le _ _
        _ ≤ (denom : ℝ) + (n : ℝ) * (denom : ℝ) := add_le_add hterm0 hih
        _ = ((n + 1 : ℕ) : ℝ) * (denom : ℝ) := by push_cast; ring

/-- Core `InChebTube` composition via `bitAffineTubeChecked` using a pointwise hypothesis on `Icc 0 γ₂`. -/
private theorem inChebTube_bitAffineTube_core (S B : ℕ) {γ₁ γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (pB : ℤ) {q : ℕ} (hq : 0 < q)
    {cs : List ℤ} {eps : ℕ} {f : ℝ → ℝ}
    {L : ℝ → ℝ} (hfL_cont : Continuous (fun x => f (L x)))
    (hf_pt : ∀ x ∈ Icc 0 γ₂, |f (L x) - evalChebScaled S γ₁ cs (L x)| ≤ (eps : ℝ) * ((2 : ℝ)⁻¹ ^ S))
    (hL_z : ∀ x : ℝ, 2 * (L x / γ₁) - 1 = ((pB : ℝ) + (2 * (x / γ₂) - 1)) / (q : ℝ))
    (hok : (bitAffineTubeChecked B pB q cs eps).1 = true) :
    InChebTube S γ₂ (bitAffineTubeChecked B pB q cs eps).2.1
      (bitAffineTubeChecked B pB q cs eps).2.2 (fun x => f (L x)) := by
  cases cs with
  | nil =>
      refine ⟨hfL_cont, fun x hx => ?_⟩
      simpa [bitAffineTubeChecked, evalChebScaled, evalChebZ, evalChebAux] using hf_pt x hx
  | cons c0 rest =>
      refine ⟨hfL_cont, fun x hx => ?_⟩
      dsimp only [bitAffineTubeChecked] at hok ⊢
      set lim := 1 <<< B
      set q2 := q * q
      set res := clenshawPackedGo B lim pB q q2 rest.reverse 1 0 0 0 0 0 0 true
      set t1 := mul2LinPacked B pB res.2.1 res.2.2.1
      set c0Term := 2 * res.2.2.2.2.2.1 * c0.natAbs
      set nump := t1.1 + 2 * q2 * res.2.2.2.2.1 + (if c0 < 0 then 0 else c0Term)
      set numn := t1.2 + 2 * q2 * res.2.2.2.1 + (if c0 < 0 then c0Term else 0)
      set mFinal := (2 * pB.natAbs + 3) * res.2.2.2.2.2.2.1 + 2 * q2 * res.2.2.2.2.2.2.2 + c0Term
      have hok_split := (Bool.and_eq_true _ _).mp hok
      have hok1 : res.1 = true := hok_split.1
      have hmFinal_lt : mFinal < 2 ^ B := by
        have hlt := Nat.blt_eq.mp hok_split.2
        dsimp only [lim] at hlt
        rwa [shiftLeft_eq_mul, Nat.one_mul] at hlt
      set z := 2 * (x / γ₂) - 1
      have hz1 : -1 ≤ z := by
        have : 0 ≤ x / γ₂ := div_nonneg hx.1 hγ₂.le
        dsimp only [z]; linarith
      have hz2 : z ≤ 1 := by
        have : x / γ₂ ≤ 1 := (div_le_one hγ₂).mpr hx.2
        dsimp only [z]; linarith
      have hzero_wf : PackedWF B 0 0 0 := ⟨by simp, fun _ => by simp [bitLane]⟩
      have hspec := clenshawPackedGo_spec B pB hq z rest.reverse 0 1 0 0 0 0 0 0 true
        hok1 (by simp) hzero_wf hzero_wf hzero_wf hzero_wf
      rcases hspec with ⟨_, hqPow_eq, hb1p, hb1n, hb2p, hb2n, heval⟩
      simp only [Nat.zero_add, List.length_reverse] at hqPow_eq hb1p hb1n hb2p hb2n heval
      set d := rest.length
      have hlin := packedWF_mul2LinPacked (pB := pB) hb1p hb1n
        (by omega : (2 * pB.natAbs + 3) * res.2.2.2.2.2.2.1 < 2 ^ B)
      have hb2p' := packedWF_weaken_n hb2p (Nat.le_succ d)
      have hb2n' := packedWF_weaken_n hb2n (Nat.le_succ d)
      have hqb2n := packedWF_mul hb2n' (by omega : 2 * q2 * res.2.2.2.2.2.2.2 < 2 ^ B)
      have hqb2p := packedWF_mul hb2p' (by omega : 2 * q2 * res.2.2.2.2.2.2.2 < 2 ^ B)
      have haddp := packedWF_add hlin.1 hqb2n.1
        (by omega : (2 * pB.natAbs + 3) * res.2.2.2.2.2.2.1 + 2 * q2 * res.2.2.2.2.2.2.2 < 2 ^ B)
      have haddn := packedWF_add hlin.2.1 hqb2p.1
        (by omega : (2 * pB.natAbs + 3) * res.2.2.2.2.2.2.1 + 2 * q2 * res.2.2.2.2.2.2.2 < 2 ^ B)
      have hcp := packedWF_const (B := B) (n := d + 1) (m := c0Term)
        (c := if c0 < 0 then 0 else c0Term)
        (Nat.zero_lt_succ d) (by split_ifs <;> omega) (by omega : c0Term < 2 ^ B)
      have hcn := packedWF_const (B := B) (n := d + 1) (m := c0Term)
        (c := if c0 < 0 then c0Term else 0)
        (Nat.zero_lt_succ d) (by split_ifs <;> omega) (by omega : c0Term < 2 ^ B)
      have hnump_wf := packedWF_add haddp.1 hcp.1 (by omega)
      have hnumn_wf := packedWF_add haddn.1 hcn.1 (by omega)
      have hqPow_pos : 0 < res.2.2.2.2.2.1 := by rw [hqPow_eq]; exact pow_pos hq d
      have hdenom_pos : 0 < 2 * res.2.2.2.2.2.1 := by omega
      have herr_unp := unpackSignedDiv_eval_err B (2 * res.2.2.2.2.2.1) hdenom_pos hz1 hz2
        (d + 1) nump numn mFinal hnump_wf.1 hnumn_wf.1 hmFinal_lt
      -- Compute `evalPacked B (d + 1) nump z - evalPacked B (d + 1) numn z`:
      have hnum_eval :
          evalPacked B (d + 1) nump z - evalPacked B (d + 1) numn z =
            ((2 * res.2.2.2.2.2.1 : ℕ) : ℝ) * evalChebZ (c0 :: rest) (((pB : ℝ) + z) / (q : ℝ)) := by
        dsimp only [nump, numn]
        have hcap_add : (2 * pB.natAbs + 3) * res.2.2.2.2.2.2.1 + 2 * q2 * res.2.2.2.2.2.2.2 < 2 ^ B := by omega
        have hcap_q2 : 2 * q2 * res.2.2.2.2.2.2.2 < 2 ^ B := by omega
        have hcap_c0 : c0Term < 2 ^ B := by omega
        rw [evalPacked_add haddp.1 hcp.1 hmFinal_lt, evalPacked_add haddn.1 hcn.1 hmFinal_lt,
          evalPacked_add hlin.1 hqb2n.1 hcap_add, evalPacked_add hlin.2.1 hqb2p.1 hcap_add,
          evalPacked_mul hb2n' hcap_q2, evalPacked_mul hb2p' hcap_q2,
          evalPacked_weaken_n hb2n (Nat.le_succ d), evalPacked_weaken_n hb2p (Nat.le_succ d),
          evalPacked_const (B := B) (n := d + 1) (m := c0Term) (c := if c0 < 0 then 0 else c0Term)
            (Nat.zero_lt_succ d) (by split_ifs <;> omega) hcap_c0,
          evalPacked_const (B := B) (n := d + 1) (m := c0Term) (c := if c0 < 0 then c0Term else 0)
            (Nat.zero_lt_succ d) (by split_ifs <;> omega) hcap_c0]
        have hlinE := hlin.2.2 z
        have hc0_diff : ((if c0 < 0 then 0 else c0Term : ℕ) : ℝ) -
            ((if c0 < 0 then c0Term else 0 : ℕ) : ℝ) =
            ((2 * res.2.2.2.2.2.1 : ℕ) : ℝ) * (c0 : ℝ) := by
          split_ifs with hc
          · have hc_eq : (c0 : ℝ) = -((c0.natAbs : ℕ) : ℝ) := by
              have : c0 = -(c0.natAbs : ℤ) := by omega
              exact_mod_cast this
            dsimp only [c0Term]; rw [hc_eq]; push_cast; ring
          · have hc_eq : (c0 : ℝ) = ((c0.natAbs : ℕ) : ℝ) := by
              have : c0 = (c0.natAbs : ℤ) := by omega
              rw [this]; simp
            dsimp only [c0Term]; rw [hc_eq]; push_cast; ring
        have hzero_eval : evalPacked B 0 0 z = 0 := by simp [evalPacked]
        simp only [hzero_eval, sub_self, mul_zero, zero_mul, add_zero, List.reverse_reverse] at heval
        have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
        have huZ_eq : (pB : ℝ) + z = (q : ℝ) * (((pB : ℝ) + z) / (q : ℝ)) := by field_simp [hqR]
        rw [huZ_eq] at hlinE
        have hq2cast : ((2 * q2 : ℕ) : ℝ) = 2 * (q : ℝ) ^ 2 := by dsimp [q2]; push_cast; ring
        rw [hq2cast, hqPow_eq]
        unfold evalChebZ evalChebAux
        simp only [chebT, mul_one]
        push_cast at hc0_diff ⊢
        rw [hqPow_eq, Nat.cast_pow] at hc0_diff
        linarith
      rw [hnum_eval] at herr_unp
      have hdenomR_pos : (0 : ℝ) < ((2 * res.2.2.2.2.2.1 : ℕ) : ℝ) := Nat.cast_pos.mpr hdenom_pos
      have herr_z :
          |evalChebZ (unpackSignedDiv B (2 * res.2.2.2.2.2.1) (d + 1) nump numn) z -
              evalChebZ (c0 :: rest) (((pB : ℝ) + z) / (q : ℝ))| ≤ (d + 1 : ℕ) := by
        have hfac : ((2 * res.2.2.2.2.2.1 : ℕ) : ℝ) *
            |evalChebZ (unpackSignedDiv B (2 * res.2.2.2.2.2.1) (d + 1) nump numn) z -
              evalChebZ (c0 :: rest) (((pB : ℝ) + z) / (q : ℝ))| ≤
            ((2 * res.2.2.2.2.2.1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
          conv_lhs => rw [← abs_of_pos hdenomR_pos, ← abs_mul, mul_sub]
          linarith [herr_unp]
        exact le_of_mul_le_mul_left hfac hdenomR_pos
      have hfpt := hf_pt x hx
      have hscale_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S := by positivity
      have hpoly_diff :
          |evalChebScaled S γ₂ (unpackSignedDiv B (2 * res.2.2.2.2.2.1) (d + 1) nump numn) x -
              evalChebScaled S γ₁ (c0 :: rest) (L x)| ≤ ((d + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
        unfold evalChebScaled
        rw [hL_z x]
        change |((2 : ℝ)⁻¹ ^ S) * evalChebZ (unpackSignedDiv B (2 * res.2.2.2.2.2.1) (d + 1) nump numn) z -
            ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c0 :: rest) (((pB : ℝ) + z) / (q : ℝ))| ≤
            ((d + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S)
        rw [← mul_sub, abs_mul, abs_of_nonneg hscale_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right herr_z hscale_nn
      calc |f (L x) - evalChebScaled S γ₂ (unpackSignedDiv B (2 * res.2.2.2.2.2.1) (d + 1) nump numn) x|
          = |(f (L x) - evalChebScaled S γ₁ (c0 :: rest) (L x)) -
              (evalChebScaled S γ₂ (unpackSignedDiv B (2 * res.2.2.2.2.2.1) (d + 1) nump numn) x -
                evalChebScaled S γ₁ (c0 :: rest) (L x))| := by ring_nf
        _ ≤ |f (L x) - evalChebScaled S γ₁ (c0 :: rest) (L x)| +
              |evalChebScaled S γ₂ (unpackSignedDiv B (2 * res.2.2.2.2.2.1) (d + 1) nump numn) x -
                evalChebScaled S γ₁ (c0 :: rest) (L x)| := abs_sub _ _
        _ ≤ (eps : ℝ) * ((2 : ℝ)⁻¹ ^ S) + ((d + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S) :=
              add_le_add hfpt hpoly_diff
        _ = ((eps + (d + 1) : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by push_cast; ring

/-- Certified `InChebTube` composition via `bitAffineTubeChecked`. -/
theorem inChebTube_bitAffineTube (S B : ℕ) {γ₁ γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (pB : ℤ) {q : ℕ} (hq : 0 < q)
    {cs : List ℤ} {eps : ℕ} {f : ℝ → ℝ}
    (hf : InChebTube S γ₁ cs eps f)
    {L : ℝ → ℝ} (hL_cont : Continuous L)
    (hL_mem : ∀ x ∈ Icc 0 γ₂, L x ∈ Icc 0 γ₁)
    (hL_z : ∀ x : ℝ, 2 * (L x / γ₁) - 1 = ((pB : ℝ) + (2 * (x / γ₂) - 1)) / (q : ℝ))
    (hok : (bitAffineTubeChecked B pB q cs eps).1 = true) :
    InChebTube S γ₂ (bitAffineTubeChecked B pB q cs eps).2.1
      (bitAffineTubeChecked B pB q cs eps).2.2 (fun x => f (L x)) :=
  inChebTube_bitAffineTube_core S B hγ₂ pB hq (hf.1.comp hL_cont)
    (fun x hx => hf.2 (L x) (hL_mem x hx)) hL_z hok

/-- Certified `InChebTube` affine shift of an exact polynomial `evalChebScaled S γ₁ cs`. -/
theorem inChebTube_bitAffineTube_poly (S B : ℕ) (γ₁ : ℝ) {γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (pB : ℤ) {q : ℕ} (hq : 0 < q) (cs : List ℤ)
    {L : ℝ → ℝ} (hL_cont : Continuous L)
    (hL_z : ∀ x : ℝ, 2 * (L x / γ₁) - 1 = ((pB : ℝ) + (2 * (x / γ₂) - 1)) / (q : ℝ))
    (hok : (bitAffineTubeChecked B pB q cs 0).1 = true) :
    InChebTube S γ₂ (bitAffineTubeChecked B pB q cs 0).2.1
      (bitAffineTubeChecked B pB q cs 0).2.2 (fun x => evalChebScaled S γ₁ cs (L x)) :=
  inChebTube_bitAffineTube_core S B hγ₂ pB hq ((continuous_evalChebScaled S γ₁ cs).comp hL_cont)
    (fun _ _ => by simp) hL_z hok

end TruthMines.UnconditionalPrimeGaps
