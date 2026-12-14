module

public import TruthMines.Core.Optimization.StructuredRAMCompiler
public import TruthMines.StronglyPolynomialConvexOptimization.SpecificationsAndTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Ordered-Field RAM Compiler for Monotone Affine Variational Inequalities (`Corollary 6.2(1)`)

Compiles any uniform `OrderedFieldRAM.Program` solving Monotone Linear Complementarity
(`Theorem 6.1`) into an explicit uniform `OrderedFieldRAM.Program` solving Monotone Affine
Variational Inequalities `(G x + c)ᵀ (x' - x) ≥ 0` (`∀ x' ∈ P = {x | A x ≤ b}`, `G + Gᵀ ⪰ 0`):

1. **Reusable QP Frame & Block-LCP Assembly Blocks (`initQPFrameBlock`, `assembleAVIBlockLCP`,
   `unpackAVIKKTAndExport`, `exportEvenVector`)**:
   Saves `[m, d]` and `qpInput A b G c` into the caller's odd register bank (`2 * r + 1`), clears
   the even register bank (`2 * r`), materializes `(start [d + (d + m)] (lcpInput (aviBlockMatrix A G)
   (aviBlockVec c b))).memory` in the even bank using zero multiplications (`ratBits (-q) = ratBits q`),
   and unpacks either an LCP primal solution `z ↦ (x⁺ - x⁻, μ)` or an LCP dual certificate `u`.
2. **Isolated Even/Odd Subroutine Execution (`compileAVIFromMonotoneLCP`)**:
   Inlines the callee `pLCP` via `StructuredRAM.Call.subroutine` and `Call.simulate_execution`,
   proving polynomial step bounds `polyBound` over arbitrary ordered fields `K` and `ℝ` together
   with intermediate rational bit-length bounds `scalarBound` over `ℚ`
   (`stronglyPolynomialOrderedFieldAffineVI_of_monotoneLCP`,
   `stronglyPolynomialRealAffineVI_of_monotoneLCP`,
   `stronglyPolynomialRationalAffineVI_of_monotoneLCP`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Matrix TruthMines.Core.Optimization TruthMines.Core.Optimization.OrderedFieldRAM
open TruthMines.Core.Optimization.StructuredRAM

/-! ## Tape Lengths, Row-Major Matrix Indexing, and Rational Bit Envelopes -/

section TapeIndexing

theorem matrixEntries_length {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K) :
    (matrixEntries A).length = m * d := by
  induction m with
  | zero =>
    simp [matrixEntries]
  | succ m ih =>
    unfold matrixEntries
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn]
    have htail : (List.ofFn fun i : Fin m => List.ofFn (A i.succ)).flatten.length = m * d :=
      ih (Matrix.of fun i j => A i.succ j)
    rw [htail, Nat.succ_mul, Nat.add_comm]

theorem matrixEntries_getElem? {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    {i j : Nat} (hi : i < m) (hj : j < d) :
    (matrixEntries A)[i * d + j]? = some (A ⟨i, hi⟩ ⟨j, hj⟩) := by
  induction m generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ m ih =>
    unfold matrixEntries
    rw [List.ofFn_succ, List.flatten_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by simp [hj])]
      simp [hj]
    | succ i' =>
      have hi' : i' < m := Nat.lt_of_succ_lt_succ hi
      have hlen0 : (List.ofFn (A 0)).length = d := List.length_ofFn
      have hge : (List.ofFn (A 0)).length ≤ (i' + 1) * d + j := by
        rw [hlen0, Nat.succ_mul]; omega
      rw [List.getElem?_append_right hge]
      have hidx : (i' + 1) * d + j - (List.ofFn (A 0)).length = i' * d + j := by
        rw [hlen0, Nat.succ_mul]; omega
      rw [hidx]
      exact ih (Matrix.of fun r c => A r.succ c) hi'

theorem matrixEntries_mem {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (i : Fin m) (j : Fin d) : A i j ∈ matrixEntries A :=
  List.mem_of_getElem? (matrixEntries_getElem? A i.isLt j.isLt)

theorem lpInput_length {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (lpInput A b).length = m * d + m := by
  simp [lpInput, matrixEntries_length]

theorem qpInput_length {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) :
    (qpInput A b G c).length = m * d + m + d * d + d := by
  simp [qpInput, lpInput_length, matrixEntries_length, Nat.add_assoc]

theorem lcpInput_length {K : Type*} {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) :
    (lcpInput M q).length = N * N + N := by
  simp [lcpInput, matrixEntries_length]

theorem lpInput_getElem?_A {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) {k j : Nat} (hk : k < m) (hj : j < d) :
    (lpInput A b)[k * d + j]? = some (A ⟨k, hk⟩ ⟨j, hj⟩) := by
  have hlt : k * d + j < (matrixEntries A).length := by
    rw [matrixEntries_length]
    calc
      k * d + j < k * d + d := Nat.add_lt_add_left hj _
      _ = (k + 1) * d := (Nat.succ_mul k d).symm
      _ ≤ m * d := Nat.mul_le_mul_right d hk
  unfold lpInput
  rw [List.getElem?_append_left hlt]
  exact matrixEntries_getElem? A hk hj

theorem lpInput_getElem?_b {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) {k : Nat} (hk : k < m) :
    (lpInput A b)[m * d + k]? = some (b ⟨k, hk⟩) := by
  unfold lpInput
  have hlen : (matrixEntries A).length = m * d := matrixEntries_length A
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  simp [hk]

theorem qpInput_getElem?_A {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    {k j : Nat} (hk : k < m) (hj : j < d) :
    (qpInput A b G c)[k * d + j]? = some (A ⟨k, hk⟩ ⟨j, hj⟩) := by
  have hlt : k * d + j < m * d :=
    calc
      k * d + j < k * d + d := Nat.add_lt_add_left hj _
      _ = (k + 1) * d := (Nat.succ_mul k d).symm
      _ ≤ m * d := Nat.mul_le_mul_right d hk
  unfold qpInput
  rw [List.getElem?_append_left (by simp [lpInput_length, matrixEntries_length]; omega),
    List.getElem?_append_left (by rw [lpInput_length]; omega)]
  exact lpInput_getElem?_A A b hk hj

theorem qpInput_getElem?_b {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    {k : Nat} (hk : k < m) :
    (qpInput A b G c)[m * d + k]? = some (b ⟨k, hk⟩) := by
  unfold qpInput
  rw [List.getElem?_append_left (by simp [lpInput_length, matrixEntries_length]; omega),
    List.getElem?_append_left (by rw [lpInput_length]; omega)]
  exact lpInput_getElem?_b A b hk

theorem qpInput_getElem?_G {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    {i j : Nat} (hi : i < d) (hj : j < d) :
    (qpInput A b G c)[(m * d + m) + (i * d + j)]? = some (G ⟨i, hi⟩ ⟨j, hj⟩) := by
  have hlt : i * d + j < d * d :=
    calc
      i * d + j < i * d + d := Nat.add_lt_add_left hj _
      _ = (i + 1) * d := (Nat.succ_mul i d).symm
      _ ≤ d * d := Nat.mul_le_mul_right d hi
  unfold qpInput
  rw [List.getElem?_append_left (by simp [lpInput_length, matrixEntries_length]; omega),
    List.getElem?_append_right (by rw [lpInput_length]; omega)]
  have hidx : (m * d + m) + (i * d + j) - (lpInput A b).length = i * d + j := by
    rw [lpInput_length]; omega
  rw [hidx]
  exact matrixEntries_getElem? G hi hj

theorem qpInput_getElem?_c {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    {i : Nat} (hi : i < d) :
    (qpInput A b G c)[(m * d + m + d * d) + i]? = some (c ⟨i, hi⟩) := by
  unfold qpInput
  have hlen : (lpInput A b ++ matrixEntries G).length = m * d + m + d * d := by
    simp [lpInput_length, matrixEntries_length]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  simp [hi]

theorem lcpInput_getElem?_M {K : Type*} {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    (q : Fin N → K) {r col : Nat} (hr : r < N) (hc : col < N) :
    (lcpInput M q)[r * N + col]? = some (M ⟨r, hr⟩ ⟨col, hc⟩) := by
  have hlt : r * N + col < N * N :=
    calc
      r * N + col < r * N + N := Nat.add_lt_add_left hc _
      _ = (r + 1) * N := (Nat.succ_mul r N).symm
      _ ≤ N * N := Nat.mul_le_mul_right N hr
  unfold lcpInput
  rw [List.getElem?_append_left (by rw [matrixEntries_length]; exact hlt)]
  exact matrixEntries_getElem? M hr hc

theorem lcpInput_getElem?_q {K : Type*} {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    (q : Fin N → K) {r : Nat} (hr : r < N) :
    (lcpInput M q)[N * N + r]? = some (q ⟨r, hr⟩) := by
  unfold lcpInput
  have hlen : (matrixEntries M).length = N * N := matrixEntries_length M
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  simp [hr]

private theorem list_sum_le_length_mul {xs : List Nat} {B : Nat}
    (h : ∀ x ∈ xs, x ≤ B) : xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have ht : t.sum ≤ t.length * B := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem start_allData_ratBits {dims : List Nat} {tape : List ℚ} {B : Nat}
    (h3 : 3 ≤ B) (htape : totalBits tape ≤ B) :
    (start dims tape).memory.AllData (fun q => ratBits q ≤ B) := by
  intro j
  change ratBits (tape[j]?.getD 0) ≤ B
  cases h : tape[j]? with
  | none => simpa [ratBits_zero] using h3
  | some q =>
    exact (member_bits_le_totalBits (List.mem_of_getElem? h)).trans htape

/-- Every rational scalar in `lcpInput (aviBlockMatrix A G) (aviBlockVec c b)` has bit size at
most `totalBits (qpInput A b G c) + 3`, and the total bit size of the assembled block-LCP tape is
polynomially bounded by `polyBound 24 3 (totalBits (qpInput A b G c))`. -/
theorem totalBits_aviBlockLCP_le {m d : Nat} (hm : 0 < m) (_hd : 0 < d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (G : Matrix (Fin d) (Fin d) ℚ) (c : Fin d → ℚ) :
    totalBits (lcpInput (aviBlockMatrix A G) (aviBlockVec c b)) ≤
      polyBound 24 3 (totalBits (qpInput A b G c)) := by
  let T := totalBits (qpInput A b G c)
  let N := d + (d + m)
  have hmd_le_len : m + d ≤ (qpInput A b G c).length := by
    rw [qpInput_length]
    have : m ≤ m * d + m := Nat.le_add_left m (m * d)
    omega
  have hmd_le_T : m + d ≤ T :=
    hmd_le_len.trans (entry_count_le_totalBits (qpInput A b G c))
  have hA_bits (k : Fin m) (j : Fin d) : ratBits (A k j) ≤ T := by
    apply member_bits_le_totalBits
    exact List.mem_of_getElem? (qpInput_getElem?_A A b G c k.isLt j.isLt)
  have hb_bits (k : Fin m) : ratBits (b k) ≤ T := by
    apply member_bits_le_totalBits
    exact List.mem_of_getElem? (qpInput_getElem?_b A b G c k.isLt)
  have hG_bits (i j : Fin d) : ratBits (G i j) ≤ T := by
    apply member_bits_le_totalBits
    exact List.mem_of_getElem? (qpInput_getElem?_G A b G c i.isLt j.isLt)
  have hc_bits (i : Fin d) : ratBits (c i) ≤ T := by
    apply member_bits_le_totalBits
    exact List.mem_of_getElem? (qpInput_getElem?_c A b G c i.isLt)
  have hentry : ∀ q ∈ lcpInput (aviBlockMatrix A G) (aviBlockVec c b), ratBits q ≤ T + 3 := by
    intro q hq
    unfold lcpInput at hq
    rcases List.mem_append.mp hq with hM | hvec
    · unfold matrixEntries at hM
      rcases List.mem_flatten.mp hM with ⟨rowL, hrowL, hq_row⟩
      rcases List.mem_ofFn.mp hrowL with ⟨r, rfl⟩
      rcases List.mem_ofFn.mp hq_row with ⟨col, rfl⟩
      unfold aviBlockMatrix
      refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r <;>
        refine Fin.addCases (fun j => ?_) (fun c' => Fin.addCases (fun j => ?_) (fun l => ?_) c') col
      · simpa using (hG_bits i j).trans (Nat.le_add_right T 3)
      · simpa [ratBits_neg] using (hG_bits i j).trans (Nat.le_add_right T 3)
      · simpa using (hA_bits l i).trans (Nat.le_add_right T 3)
      · simpa [ratBits_neg] using (hG_bits i j).trans (Nat.le_add_right T 3)
      · simpa using (hG_bits i j).trans (Nat.le_add_right T 3)
      · simpa [ratBits_neg] using (hA_bits l i).trans (Nat.le_add_right T 3)
      · simpa [ratBits_neg] using (hA_bits k j).trans (Nat.le_add_right T 3)
      · simpa using (hA_bits k j).trans (Nat.le_add_right T 3)
      · simp [ratBits_zero]
    · rcases List.mem_ofFn.mp hvec with ⟨r, rfl⟩
      unfold aviBlockVec packAVI
      refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r
      · simpa using (hc_bits i).trans (Nat.le_add_right T 3)
      · simpa [ratBits_neg] using (hc_bits i).trans (Nat.le_add_right T 3)
      · simpa using (hb_bits k).trans (Nat.le_add_right T 3)
  have hsum : totalBits (lcpInput (aviBlockMatrix A G) (aviBlockVec c b)) ≤
      (N * N + N) * (T + 3) := by
    unfold totalBits
    have hmap : ∀ x ∈ (lcpInput (aviBlockMatrix A G) (aviBlockVec c b)).map ratBits, x ≤ T + 3 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact hentry q hq
    have := list_sum_le_length_mul hmap
    simpa [List.length_map, lcpInput_length, N] using this
  have hN_le : N ≤ 2 * (T + 1) := by dsimp [N]; omega
  have hT3 : T + 3 ≤ 4 * (T + 1) := by omega
  have hNN_le : N * N + N ≤ 6 * (T + 1) ^ 2 := by
    nlinarith [hm]
  calc
    totalBits (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))
      ≤ (N * N + N) * (T + 3) := hsum
    _ ≤ (6 * (T + 1) ^ 2) * (4 * (T + 1)) := Nat.mul_le_mul hNN_le hT3
    _ = polyBound 24 3 T := by unfold polyBound; ring

end TapeIndexing

/-! ## Reusable Odd-Bank QP Frame Setup and Even-Bank Cell Writers -/

section FrameSetup

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Invariant describing an initialized odd caller frame holding `(m, d)` and all scalars of
`qpInput A b G c` at strided odd addresses `(2 * L₀ + 11) + 2 * j`, with permanent zero registers
`data[3] = 0` and `index[3] = 0` and a completely zeroed even register bank. -/
structure QPFrameState {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) (P : K → Prop) (t : Memory K) : Prop where
  allData : t.AllData P
  dataZero3 : t.data 3 = 0
  indexZero3 : t.index 3 = 0
  idxM : t.index 11 = m
  idxD : t.index 13 = d
  idxMD : t.index 15 = m * d
  idxLP : t.index 17 = m * d + m
  idxDD : t.index 19 = d * d
  idxOffC : t.index 21 = m * d + m + d * d
  idxL0 : t.index 23 = m * d + m + d * d + d
  idxBaseOdd : t.index 25 = 2 * (m * d + m + d * d + d) + 11
  idxN : t.index 27 = d + (d + m)
  idxNN : t.index 29 = (d + (d + m)) * (d + (d + m))
  idxOutOdd : t.index 41 =
    (2 * (m * d + m + d * d + d) + 11) + 2 * (m * d + m + d * d + d) + 2 * (d + (d + m)) + 20
  idxX0Odd : t.index 43 =
    (2 * (m * d + m + d * d + d) + 11) + 2 * (m * d + m + d * d + d) + 10
  idx2D : t.index 45 = d + d
  idxDM : t.index 47 = d + m
  savedTape : ∀ j < m * d + m + d * d + d,
    t.data ((2 * (m * d + m + d * d + d) + 11) + 2 * j) =
      (start [m, d] (qpInput A b G c)).data j

def addConstBlock : Nat → Nat → Block
  | 0, _ => .skip
  | n + 1, dst => .seq (.op (.incr dst dst)) (addConstBlock n dst)

private theorem addConstBlock_correct {P : K → Prop} (n dst : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (addConstBlock n dst) s n t ∧
      t.data = s.data ∧ t.index dst = s.index dst + n ∧
      ∀ r, r ≠ dst → t.index r = s.index r := by
  induction n generalizing s with
  | zero => exact ⟨s, .skip hs, rfl, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    let s₁ := s.putIndex dst (s.index dst + 1)
    have h1 := Block.Eval.op_incr (safe := Memory.AllData P) s dst dst hs hs
    obtain ⟨t, hrest, hdat, hdst, hoth⟩ := ih s₁ hs
    refine ⟨t, by simpa [addConstBlock, Nat.add_comm 1 n] using h1.seq hrest,
      hdat, ?_, fun r hr => (hoth r hr).trans (by simp [s₁, hr])⟩
    rw [hdst]; simp [s₁]; omega

private theorem step_addrCopy {P : K → Prop} (dst src : Nat) (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrCopy dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src), Block.Eval.op_addrCopy s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_sub {P : K → Prop} (dst a b : Nat) (s : Memory K) (hs : s.AllData P)
    (hres : P (s.data a - s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.sub dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a - s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a - s.data b), Block.Eval.op_sub s dst a b hs (hs.putData dst hres),
    rfl, rfl⟩

private theorem odd_ne_two_mul {idx x : Nat} (hodd : idx % 2 = 1) : idx ≠ 2 * x := by
  omega

private theorem two_mul_ne_odd {x idx : Nat} (hodd : idx % 2 = 1) : 2 * x ≠ idx := by
  omega

private theorem ite_true {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  split_ifs; rfl

private theorem ite_false {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  split_ifs; rfl

private theorem dite_true {α : Sort*} {c : Prop} [Decidable c] (h : c)
    (t : c → α) (e : ¬ c → α) : (if hc : c then t hc else e hc) = t h := by
  split_ifs; rfl

private theorem dite_false {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c)
    (t : c → α) (e : ¬ c → α) : (if hc : c then t hc else e hc) = e h := by
  split_ifs; rfl

private theorem mul_two_inj {a b : Nat} (h : 2 * a = 2 * b) : a = b :=
  Nat.mul_left_cancel Nat.two_pos h

private theorem even_lt_base_ne {idx base off : Nat} (h : idx < base) :
    2 * idx ≠ 2 * base + off := by
  omega

private theorem even_gt_end_ne {idx base cnt j : Nat} (hj : j < cnt) (h : base + cnt ≤ idx) :
    2 * idx ≠ 2 * base + 2 * j := by
  omega

private theorem odd_base_ne_one {L extra : Nat} : (2 * L + 11) + extra ≠ 1 := by
  omega

private theorem bodd_even_ne_one {L a b : Nat} : (2 * L + 11) + 2 * a + 2 * b ≠ 1 := by
  omega

private theorem bodd_even_mod_two {L a b : Nat} : ((2 * L + 11) + 2 * a + 2 * b) % 2 = 1 := by
  omega

private theorem odd_ne_even_sum2 {idx a b : Nat} (hodd : idx % 2 = 1) :
    idx ≠ 2 * a + 2 * b := by
  omega

private theorem odd_ne_even_sum3 {idx a b c : Nat} (hodd : idx % 2 = 1) :
    idx ≠ 2 * a + 2 * b + 2 * c := by
  omega

private theorem mat_entry_eq {R : Type*} {m n : Nat} (M : Matrix (Fin m) (Fin n) R)
    {i₁ i₂ j₁ j₂ : Nat} {hi₁ : i₁ < m} {hi₂ : i₂ < m} {hj₁ : j₁ < n} {hj₂ : j₂ < n}
    (hi : i₁ = i₂) (hj : j₁ = j₂) :
    M ⟨i₁, hi₁⟩ ⟨j₁, hj₁⟩ = M ⟨i₂, hi₂⟩ ⟨j₂, hj₂⟩ := by
  subst hi hj; rfl

private theorem L0_le_2S2 (m d : Nat) :
    m * d + m + d * d + d ≤ 2 * (m + d + 1) ^ 2 := by
  have h1 : m * d ≤ (m + d + 1) * (m + d + 1) :=
    Nat.mul_le_mul (by omega : m ≤ m + d + 1) (by omega : d ≤ m + d + 1)
  have hd_le : d ≤ m + d + 1 := by omega
  have hmd_le : m + d ≤ m + d + 1 := by omega
  have h2 : d * d + (m + d) ≤ (m + d + 1) * (m + d + 1) := by
    calc d * d + (m + d)
      ≤ d * (m + d + 1) + (m + d + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left d hd_le) hmd_le
      _ = (d + 1) * (m + d + 1) := by ring
      _ ≤ (m + d + 1) * (m + d + 1) := Nat.mul_le_mul_right _ (by omega : d + 1 ≤ m + d + 1)
  have hsq : (m + d + 1) * (m + d + 1) = (m + d + 1) ^ 2 := (sq _).symm
  omega

private theorem addrMul_bound_S3 {k a b c₁ c₂ S : Nat}
    (hk : k ≤ a * (b * 4 + 5) + 3) (ha : a ≤ c₁ * S) (hb : b ≤ c₂ * S) (hS : 1 ≤ S) :
    k ≤ (c₁ * (4 * c₂ + 5) + 3) * S ^ 3 := by
  have hS2 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS (by decide)
  have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS
  have hb' : b * 4 + 5 ≤ (4 * c₂ + 5) * S := by
    calc b * 4 + 5 ≤ (c₂ * S) * 4 + 5 * S :=
          Nat.add_le_add (Nat.mul_le_mul_right 4 hb) (by omega)
      _ = (4 * c₂ + 5) * S := by ring
  have hprod : a * (b * 4 + 5) ≤ (c₁ * (4 * c₂ + 5)) * S ^ 2 := by
    calc a * (b * 4 + 5) ≤ (c₁ * S) * ((4 * c₂ + 5) * S) := Nat.mul_le_mul ha hb'
      _ = (c₁ * (4 * c₂ + 5)) * S ^ 2 := by ring
  have hprod3 : (c₁ * (4 * c₂ + 5)) * S ^ 2 ≤ (c₁ * (4 * c₂ + 5)) * S ^ 3 :=
    Nat.mul_le_mul_left _ hS2
  calc k ≤ a * (b * 4 + 5) + 3 := hk
    _ ≤ (c₁ * (4 * c₂ + 5)) * S ^ 3 + 3 * S ^ 3 := Nat.add_le_add (hprod.trans hprod3) (by omega)
    _ = (c₁ * (4 * c₂ + 5) + 3) * S ^ 3 := by ring

private theorem writeEvenCell_bound_S2 {k r str col S : Nat}
    (hk : k ≤ (r + 1) * (str + 1) * 16 + (col + 1) * 14 + 12)
    (hr : r + 1 ≤ 2 * S) (hstr : str + 1 ≤ 2 * S) (hcol : col + 1 ≤ 2 * S) (hS : 1 ≤ S) :
    k ≤ 104 * S ^ 2 := by
  have hS1_2 : S ≤ S ^ 2 := by simpa using Nat.pow_le_pow_right hS (by decide : 1 ≤ 2)
  have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS
  have h1 : (r + 1) * (str + 1) * 16 ≤ 64 * S ^ 2 := by
    calc (r + 1) * (str + 1) * 16 ≤ ((2 * S) * (2 * S)) * 16 :=
          Nat.mul_le_mul_right 16 (Nat.mul_le_mul hr hstr)
      _ = 64 * S ^ 2 := by ring
  omega

private theorem writeEvenCell_bound_raw {k r str col m d : Nat}
    (hk : k ≤ (r + 1) * (str + 1) * 16 + (col + 1) * 14 + 12)
    (hr : r < d + (d + m)) (hstr : str = d + (d + m)) (hcol : col < d + (d + m)) :
    k ≤ 104 * (m + d + 1) ^ 2 :=
  writeEvenCell_bound_S2 hk (by omega) (by omega) (by omega) (by omega)

private theorem quadBody_total_bound {m d r col off k1 k4 k6 kw1 kw2 kw3 kw4 : Nat}
    (hr : r < m + d) (hc : col < d) (hoff : off ≤ m * d + m + d * d + d)
    (hk1 : k1 ≤ (r + 1) * (d + 1) * 16 +
      (col + off + (2 * (m * d + m + d * d + d) + 11) + 1) * 14 + 20)
    (hk4 : k4 ≤ (m + d) * 4 + 2)
    (hk6 : k6 ≤ d * 4 + 2)
    (hkw1 : kw1 ≤ 104 * (m + d + 1) ^ 2)
    (hkw2 : kw2 ≤ 104 * (m + d + 1) ^ 2)
    (hkw3 : kw3 ≤ 104 * (m + d + 1) ^ 2)
    (hkw4 : kw4 ≤ 104 * (m + d + 1) ^ 2) :
    k1 + (1 + (1 + (k4 + (1 + (k6 + (kw1 + (kw2 + (kw3 + kw4)))))))) ≤
      polyBound 800 2 (m + d) := by
  let S := m + d + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS1_2 : S ≤ S ^ 2 := by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2)
  have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
  have hrd_S2 : (r + 1) * (d + 1) ≤ S ^ 2 := by
    simpa [sq] using Nat.mul_le_mul (by dsimp [S]; omega : r + 1 ≤ S)
      (by dsimp [S]; omega : d + 1 ≤ S)
  have hL0 : m * d + m + d * d + d ≤ 2 * S ^ 2 := L0_le_2S2 m d
  have hcS : col ≤ S := by dsimp [S]; omega
  have hdS : d ≤ S := by dsimp [S]; omega
  have hmdS : m + d ≤ S := by dsimp [S]; omega
  change _ ≤ 800 * S ^ 2
  dsimp only [S] at *
  linarith only [hk1, hk4, hk6, hkw1, hkw2, hkw3, hkw4, hrd_S2, hoff, hL0, hcS, hdS, hmdS, hS1_2, hS2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem QPFrameState.preserve_scratch {m d : Nat} {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K} {P Q : K → Prop} {s t : Memory K}
    (hs : QPFrameState A b G c P s) (htQ : t.AllData Q)
    (hd : ∀ i, i % 2 = 1 → i ≠ 1 → i ≠ 5 → t.data i = s.data i)
    (hi : ∀ r, r % 2 = 1 → r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 31 → r ≠ 33 → r ≠ 35 →
      r ≠ 37 → r ≠ 39 → r ≠ 49 → t.index r = s.index r) :
    QPFrameState A b G c Q t where
  allData := htQ
  dataZero3 := (hd 3 (by decide) (by decide) (by decide)).trans hs.dataZero3
  indexZero3 := (hi 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.indexZero3
  idxM := (hi 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxM
  idxD := (hi 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxD
  idxMD := (hi 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxMD
  idxLP := (hi 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxLP
  idxDD := (hi 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxDD
  idxOffC := (hi 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxOffC
  idxL0 := (hi 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxL0
  idxBaseOdd := (hi 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxBaseOdd
  idxN := (hi 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxN
  idxNN := (hi 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxNN
  idxOutOdd := (hi 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxOutOdd
  idxX0Odd := (hi 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxX0Odd
  idx2D := (hi 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idx2D
  idxDM := (hi 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hs.idxDM
  savedTape j hj :=
    (hd ((2 * (m * d + m + d * d + d) + 11) + 2 * j) (by omega) (by omega) (by omega)).trans
      (hs.savedTape j hj)

def initQPDimsPart1 : Block :=
  .seq (.op (.addrCopy 13 1))
  (.seq (.op (.addrCopy 11 0))
  (.seq (Frame.addrMul 15 11 13 5 7)
  (.seq (.op (.addrCopy 17 15))
  (.seq (Frame.addrAdd 17 11 5)
  (.seq (Frame.addrMul 19 13 13 5 7)
  (.seq (.op (.addrCopy 21 17))
  (.seq (Frame.addrAdd 21 19 5)
  (.seq (.op (.addrCopy 23 21))
  (.seq (Frame.addrAdd 23 13 5)
  (.seq (Frame.addrDouble 25 23 5)
    (addConstBlock 11 25)))))))))))

private theorem initQPDimsPart1_correct {P : K → Prop} {m d : Nat}
    (s₀ : Memory K) (hm0 : s₀.index 0 = m) (hd0 : s₀.index 1 = d) (hs₀ : s₀.AllData P) :
    ∃ s12 k, k ≤ polyBound 80 3 (m + d) ∧
      Block.Eval (Memory.AllData P) initQPDimsPart1 s₀ k s12 ∧
      s12.data = s₀.data ∧
      s12.index 11 = m ∧ s12.index 13 = d ∧ s12.index 15 = m * d ∧
      s12.index 17 = m * d + m ∧ s12.index 19 = d * d ∧
      s12.index 21 = m * d + m + d * d ∧
      s12.index 23 = m * d + m + d * d + d ∧
      s12.index 25 = 2 * (m * d + m + d * d + d) + 11 ∧
      (∀ i, 0 < i → s12.index (2 * i) = s₀.index (2 * i)) := by
  obtain ⟨s1, e1, hd1, hi13_1, hoth1⟩ := step_addrCopy 13 1 s₀ hs₀
  rw [hd0] at hi13_1
  obtain ⟨s2, e2, hd2, hi11_2, hoth2⟩ := step_addrCopy 11 0 s1 e1.safe_end
  rw [hoth1 0 (by decide), hm0] at hi11_2
  have hs2_13 : s2.index 13 = d := (hoth2 13 (by decide)).trans hi13_1
  obtain ⟨s3, k3, hk3, e3, hd3, hi15_3, hoth3⟩ :=
    Frame.addrMul_correct (dst := 15) (a := 11) (b := 13) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s2 e2.safe_end
  rw [hi11_2, hs2_13] at hk3 hi15_3
  obtain ⟨s4, e4, hd4, hi17_4, hoth4⟩ := step_addrCopy 17 15 s3 e3.safe_end
  rw [hi15_3] at hi17_4
  have hs4_11 : s4.index 11 = m :=
    (hoth4 11 (by decide)).trans ((hoth3 11 (by decide) (by decide) (by decide)).trans hi11_2)
  obtain ⟨s5, k5, hk5, e5, hd5, hi17_5, hoth5⟩ :=
    Frame.addrAdd_correct (dst := 17) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) s4 e4.safe_end
  rw [hs4_11] at hk5
  rw [hi17_4, hs4_11] at hi17_5
  have hs5_13 : s5.index 13 = d :=
    (hoth5 13 (by decide) (by decide)).trans
      ((hoth4 13 (by decide)).trans
        ((hoth3 13 (by decide) (by decide) (by decide)).trans hs2_13))
  obtain ⟨s6, k6, hk6, e6, hd6, hi19_6, hoth6⟩ :=
    Frame.addrMul_correct (dst := 19) (a := 13) (b := 13) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s5 e5.safe_end
  rw [hs5_13] at hk6 hi19_6
  obtain ⟨s7, e7, hd7, hi21_7, hoth7⟩ := step_addrCopy 21 17 s6 e6.safe_end
  rw [hoth6 17 (by decide) (by decide) (by decide), hi17_5] at hi21_7
  have hs7_19 : s7.index 19 = d * d := (hoth7 19 (by decide)).trans hi19_6
  obtain ⟨s8, k8, hk8, e8, hd8, hi21_8, hoth8⟩ :=
    Frame.addrAdd_correct (dst := 21) (addend := 19) (tmp := 5)
      (by decide) (by decide) (by decide) s7 e7.safe_end
  rw [hs7_19] at hk8
  rw [hi21_7, hs7_19] at hi21_8
  obtain ⟨s9, e9, hd9, hi23_9, hoth9⟩ := step_addrCopy 23 21 s8 e8.safe_end
  rw [hi21_8] at hi23_9
  have hs9_13 : s9.index 13 = d :=
    (hoth9 13 (by decide)).trans
      ((hoth8 13 (by decide) (by decide)).trans
        ((hoth7 13 (by decide)).trans
          ((hoth6 13 (by decide) (by decide) (by decide)).trans hs5_13)))
  obtain ⟨s10, k10, hk10, e10, hd10, hi23_10, hoth10⟩ :=
    Frame.addrAdd_correct (dst := 23) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) s9 e9.safe_end
  rw [hs9_13] at hk10
  rw [hi23_9, hs9_13] at hi23_10
  obtain ⟨s11, k11, hk11, e11, hd11, hi25_11, hoth11⟩ :=
    Frame.addrDouble_correct (dst := 25) (src := 23) (tmp := 5)
      (by decide) (by decide) (by decide) s10 e10.safe_end
  rw [hi23_10] at hk11 hi25_11
  obtain ⟨s12, e12, hd12, hi25_12, hoth12⟩ := addConstBlock_correct 11 25 s11 e11.safe_end
  rw [hi25_11] at hi25_12
  have hdata : s12.data = s₀.data := by
    rw [hd12, hd11, hd10, hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1]
  refine ⟨s12, _, ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
      (e11.seq e12)))))))))),
    hdata, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi25_12, ?_⟩
  · let S := m + d + 1
    have hS1 : 1 ≤ S := by dsimp [S]; omega
    have hS1_3 : S ≤ S ^ 3 := by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 3)
    have hS2_3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
    have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
    have hk3' : k3 ≤ 12 * S ^ 3 :=
      addrMul_bound_S3 hk3 (c₁ := 1) (c₂ := 1) (by dsimp [S]; omega) (by dsimp [S]; omega) hS1
    have hk6' : k6 ≤ 12 * S ^ 3 :=
      addrMul_bound_S3 hk6 (c₁ := 1) (c₂ := 1) (by dsimp [S]; omega) (by dsimp [S]; omega) hS1
    have hdd : d * d ≤ S ^ 2 := by
      simpa [sq] using Nat.mul_le_mul (by dsimp [S]; omega : d ≤ S) (by dsimp [S]; omega : d ≤ S)
    have hL0 : m * d + m + d * d + d ≤ 2 * S ^ 2 := L0_le_2S2 m d
    have hmS : m ≤ S := by dsimp [S]; omega
    have hdS : d ≤ S := by dsimp [S]; omega
    change 1 + (1 + (k3 + (1 + (k5 + (k6 + (1 + (k8 + (1 + (k10 + (k11 + 11)))))))))) ≤ 80 * S ^ 3
    omega
  · rw [hoth12 11 (by decide), hoth11 11 (by decide) (by decide),
      hoth10 11 (by decide) (by decide), hoth9 11 (by decide),
      hoth8 11 (by decide) (by decide), hoth7 11 (by decide),
      hoth6 11 (by decide) (by decide) (by decide), hoth5 11 (by decide) (by decide), hs4_11]
  · rw [hoth12 13 (by decide), hoth11 13 (by decide) (by decide),
      hoth10 13 (by decide) (by decide), hs9_13]
  · rw [hoth12 15 (by decide), hoth11 15 (by decide) (by decide),
      hoth10 15 (by decide) (by decide), hoth9 15 (by decide),
      hoth8 15 (by decide) (by decide), hoth7 15 (by decide),
      hoth6 15 (by decide) (by decide) (by decide), hoth5 15 (by decide) (by decide),
      hoth4 15 (by decide), hi15_3]
  · rw [hoth12 17 (by decide), hoth11 17 (by decide) (by decide),
      hoth10 17 (by decide) (by decide), hoth9 17 (by decide),
      hoth8 17 (by decide) (by decide), hoth7 17 (by decide),
      hoth6 17 (by decide) (by decide) (by decide), hi17_5]
  · rw [hoth12 19 (by decide), hoth11 19 (by decide) (by decide),
      hoth10 19 (by decide) (by decide), hoth9 19 (by decide),
      hoth8 19 (by decide) (by decide), hs7_19]
  · rw [hoth12 21 (by decide), hoth11 21 (by decide) (by decide),
      hoth10 21 (by decide) (by decide), hoth9 21 (by decide), hi21_8]
  · rw [hoth12 23 (by decide), hoth11 23 (by decide) (by decide), hi23_10]
  · intro i _
    rw [hoth12 (2 * i) (by omega), hoth11 (2 * i) (by omega) (by omega),
      hoth10 (2 * i) (by omega) (by omega), hoth9 (2 * i) (by omega),
      hoth8 (2 * i) (by omega) (by omega), hoth7 (2 * i) (by omega),
      hoth6 (2 * i) (by omega) (by omega) (by omega),
      hoth5 (2 * i) (by omega) (by omega), hoth4 (2 * i) (by omega),
      hoth3 (2 * i) (by omega) (by omega) (by omega),
      hoth2 (2 * i) (by omega), hoth1 (2 * i) (by omega)]

def initQPDimsPart2 : Block :=
  .seq (.op (.addrCopy 45 13))
  (.seq (Frame.addrAdd 45 13 5)
  (.seq (.op (.addrCopy 47 13))
  (.seq (Frame.addrAdd 47 11 5)
  (.seq (.op (.addrCopy 27 13))
  (.seq (Frame.addrAdd 27 47 5)
  (.seq (Frame.addrMul 29 27 27 5 7)
  (.seq (Frame.addrDouble 39 23 5)
  (.seq (.op (.addrCopy 43 25))
  (.seq (Frame.addrAdd 43 39 5)
  (.seq (addConstBlock 10 43)
  (.seq (Frame.addrDouble 39 27 5)
  (.seq (.op (.addrCopy 41 43))
  (.seq (Frame.addrAdd 41 39 5)
    (addConstBlock 10 41))))))))))))))

private theorem initQPDimsPart2_correct {P : K → Prop} {m d : Nat} (s12 : Memory K)
    (hs12 : s12.AllData P)
    (hi11 : s12.index 11 = m) (hi13 : s12.index 13 = d)
    (hi23 : s12.index 23 = m * d + m + d * d + d)
    (hi25 : s12.index 25 = 2 * (m * d + m + d * d + d) + 11) :
    ∃ s27 k, k ≤ polyBound 150 3 (m + d) ∧
      Block.Eval (Memory.AllData P) initQPDimsPart2 s12 k s27 ∧
      s27.data = s12.data ∧
      s27.index 27 = d + (d + m) ∧
      s27.index 29 = (d + (d + m)) * (d + (d + m)) ∧
      s27.index 45 = d + d ∧
      s27.index 47 = d + m ∧
      s27.index 43 = (2 * (m * d + m + d * d + d) + 11) + 2 * (m * d + m + d * d + d) + 10 ∧
      s27.index 41 =
        (2 * (m * d + m + d * d + d) + 11) + 2 * (m * d + m + d * d + d) +
          2 * (d + (d + m)) + 20 ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 27 → r ≠ 29 → r ≠ 39 → r ≠ 41 → r ≠ 43 → r ≠ 45 → r ≠ 47 →
        s27.index r = s12.index r) := by
  let L₀ := m * d + m + d * d + d
  let N := d + (d + m)
  obtain ⟨s13, e13, hd13, hi45_13, hoth13⟩ := step_addrCopy 45 13 s12 hs12
  rw [hi13] at hi45_13
  have hs13_13 : s13.index 13 = d := (hoth13 13 (by decide)).trans hi13
  obtain ⟨s14, k14, hk14, e14, hd14, hi45_14, hoth14⟩ :=
    Frame.addrAdd_correct (dst := 45) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) s13 e13.safe_end
  rw [hs13_13] at hk14
  rw [hi45_13, hs13_13] at hi45_14
  have hs14_13 : s14.index 13 = d := (hoth14 13 (by decide) (by decide)).trans hs13_13
  obtain ⟨s15, e15, hd15, hi47_15, hoth15⟩ := step_addrCopy 47 13 s14 e14.safe_end
  rw [hs14_13] at hi47_15
  have hs15_11 : s15.index 11 = m :=
    (hoth15 11 (by decide)).trans
      ((hoth14 11 (by decide) (by decide)).trans ((hoth13 11 (by decide)).trans hi11))
  obtain ⟨s16, k16, hk16, e16, hd16, hi47_16, hoth16⟩ :=
    Frame.addrAdd_correct (dst := 47) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) s15 e15.safe_end
  rw [hs15_11] at hk16
  rw [hi47_15, hs15_11] at hi47_16
  have hs16_13 : s16.index 13 = d :=
    (hoth16 13 (by decide) (by decide)).trans ((hoth15 13 (by decide)).trans hs14_13)
  obtain ⟨s17, e17, hd17, hi27_17, hoth17⟩ := step_addrCopy 27 13 s16 e16.safe_end
  rw [hs16_13] at hi27_17
  have hs17_47 : s17.index 47 = d + m := (hoth17 47 (by decide)).trans hi47_16
  obtain ⟨s18, k18, hk18, e18, hd18, hi27_18, hoth18⟩ :=
    Frame.addrAdd_correct (dst := 27) (addend := 47) (tmp := 5)
      (by decide) (by decide) (by decide) s17 e17.safe_end
  rw [hs17_47] at hk18
  rw [hi27_17, hs17_47] at hi27_18
  obtain ⟨s19, k19, hk19, e19, hd19, hi29_19, hoth19⟩ :=
    Frame.addrMul_correct (dst := 29) (a := 27) (b := 27) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s18 e18.safe_end
  rw [hi27_18] at hk19 hi29_19
  have hs19_23 : s19.index 23 = L₀ := by
    rw [hoth19 23 (by decide) (by decide) (by decide), hoth18 23 (by decide) (by decide),
      hoth17 23 (by decide), hoth16 23 (by decide) (by decide), hoth15 23 (by decide),
      hoth14 23 (by decide) (by decide), hoth13 23 (by decide), hi23]
  have hs19_25 : s19.index 25 = 2 * L₀ + 11 := by
    rw [hoth19 25 (by decide) (by decide) (by decide), hoth18 25 (by decide) (by decide),
      hoth17 25 (by decide), hoth16 25 (by decide) (by decide), hoth15 25 (by decide),
      hoth14 25 (by decide) (by decide), hoth13 25 (by decide), hi25]
  have hs19_27 : s19.index 27 = N :=
    (hoth19 27 (by decide) (by decide) (by decide)).trans hi27_18
  obtain ⟨s20, k20, hk20, e20, hd20, hi39_20, hoth20⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 23) (tmp := 5)
      (by decide) (by decide) (by decide) s19 e19.safe_end
  rw [hs19_23] at hk20 hi39_20
  obtain ⟨s21, e21, hd21, hi43_21, hoth21⟩ := step_addrCopy 43 25 s20 e20.safe_end
  rw [hoth20 25 (by decide) (by decide), hs19_25] at hi43_21
  have hs21_39 : s21.index 39 = 2 * L₀ := (hoth21 39 (by decide)).trans hi39_20
  obtain ⟨s22, k22, hk22, e22, hd22, hi43_22, hoth22⟩ :=
    Frame.addrAdd_correct (dst := 43) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) s21 e21.safe_end
  rw [hs21_39] at hk22
  rw [hi43_21, hs21_39] at hi43_22
  obtain ⟨s23, e23, hd23, hi43_23, hoth23⟩ := addConstBlock_correct 10 43 s22 e22.safe_end
  rw [hi43_22] at hi43_23
  have hs23_27 : s23.index 27 = N := by
    rw [hoth23 27 (by decide), hoth22 27 (by decide) (by decide), hoth21 27 (by decide),
      hoth20 27 (by decide) (by decide), hs19_27]
  obtain ⟨s24, k24, hk24, e24, hd24, hi39_24, hoth24⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 27) (tmp := 5)
      (by decide) (by decide) (by decide) s23 e23.safe_end
  rw [hs23_27] at hk24 hi39_24
  obtain ⟨s25, e25, hd25, hi41_25, hoth25⟩ := step_addrCopy 41 43 s24 e24.safe_end
  rw [hoth24 43 (by decide) (by decide), hi43_23] at hi41_25
  have hs25_39 : s25.index 39 = 2 * N := (hoth25 39 (by decide)).trans hi39_24
  obtain ⟨s26, k26, hk26, e26, hd26, hi41_26, hoth26⟩ :=
    Frame.addrAdd_correct (dst := 41) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) s25 e25.safe_end
  rw [hs25_39] at hk26
  rw [hi41_25, hs25_39] at hi41_26
  obtain ⟨s27, e27, hd27, hi41_27, hoth27⟩ := addConstBlock_correct 10 41 s26 e26.safe_end
  rw [hi41_26] at hi41_27
  have hdata : s27.data = s12.data := by
    rw [hd27, hd26, hd25, hd24, hd23, hd22, hd21, hd20, hd19, hd18, hd17, hd16, hd15, hd14, hd13]
  refine ⟨s27, _, ?_,
    e13.seq (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq (e19.seq (e20.seq (e21.seq (e22.seq
      (e23.seq (e24.seq (e25.seq (e26.seq e27))))))))))))),
    hdata, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let S := m + d + 1
    have hS1 : 1 ≤ S := by dsimp [S]; omega
    have hS1_3 : S ≤ S ^ 3 := by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 3)
    have hS2_3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
    have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
    have hk19' : k19 ≤ 29 * S ^ 3 :=
      addrMul_bound_S3 hk19 (c₁ := 2) (c₂ := 2) (by dsimp [N, S]; omega) (by dsimp [N, S]; omega) hS1
    have hL0 : L₀ ≤ 2 * S ^ 2 := L0_le_2S2 m d
    have hN_le : N ≤ 2 * S := by dsimp [N, S]; omega
    have hmS : m ≤ S := by dsimp [S]; omega
    have hdS : d ≤ S := by dsimp [S]; omega
    have hdmS : d + m ≤ S := by dsimp [S]; omega
    change 1 + (k14 + (1 + (k16 + (1 + (k18 + (k19 + (k20 + (1 + (k22 + (10 + (k24 + (1 + (k26 + 10)))))))))))))
      ≤ 150 * S ^ 3
    linarith only [hk14, hk16, hk18, hk19', hk20, hk22, hk24, hk26,
      hL0, hN_le, hmS, hdS, hdmS, hS1_3, hS2_3, hS3]
  · rw [hoth27 27 (by decide), hoth26 27 (by decide) (by decide), hoth25 27 (by decide),
      hoth24 27 (by decide) (by decide), hs23_27]
  · rw [hoth27 29 (by decide), hoth26 29 (by decide) (by decide), hoth25 29 (by decide),
      hoth24 29 (by decide) (by decide), hoth23 29 (by decide),
      hoth22 29 (by decide) (by decide), hoth21 29 (by decide),
      hoth20 29 (by decide) (by decide), hi29_19]
  · rw [hoth27 45 (by decide), hoth26 45 (by decide) (by decide), hoth25 45 (by decide),
      hoth24 45 (by decide) (by decide), hoth23 45 (by decide),
      hoth22 45 (by decide) (by decide), hoth21 45 (by decide),
      hoth20 45 (by decide) (by decide), hoth19 45 (by decide) (by decide) (by decide),
      hoth18 45 (by decide) (by decide), hoth17 45 (by decide),
      hoth16 45 (by decide) (by decide), hoth15 45 (by decide), hi45_14]
  · rw [hoth27 47 (by decide), hoth26 47 (by decide) (by decide), hoth25 47 (by decide),
      hoth24 47 (by decide) (by decide), hoth23 47 (by decide),
      hoth22 47 (by decide) (by decide), hoth21 47 (by decide),
      hoth20 47 (by decide) (by decide), hoth19 47 (by decide) (by decide) (by decide),
      hoth18 47 (by decide) (by decide), hs17_47]
  · rw [hoth27 43 (by decide), hoth26 43 (by decide) (by decide), hoth25 43 (by decide),
      hoth24 43 (by decide) (by decide), hi43_23]
  · dsimp [L₀, N] at hi41_27; omega
  · intro r hr5 hr7 hr27 hr29 hr39 hr41 hr43 hr45 hr47
    rw [hoth27 r hr41, hoth26 r hr41 hr5, hoth25 r hr41, hoth24 r hr39 hr5,
      hoth23 r hr43, hoth22 r hr43 hr5, hoth21 r hr43, hoth20 r hr39 hr5,
      hoth19 r hr29 hr5 hr7, hoth18 r hr27 hr5, hoth17 r hr27,
      hoth16 r hr47 hr5, hoth15 r hr47, hoth14 r hr45 hr5, hoth13 r hr45]

/-- Initialize the odd frame registers `11 .. 29, 41 .. 47`, save `qpInput A b G c` into strided odd
registers `(2 * L₀ + 11) + 2 * j`, and zero the entire even scalar and address banks. -/
def initQPFrameBlock : Block :=
  .seq initQPDimsPart1
    (.seq initQPDimsPart2
      (.seq (Frame.saveTapeToOddBank 23 25)
        (.seq (.op (.addrCopy 39 43))
          (Frame.clearEvenBank 39))))

theorem initQPFrameBlock_correct {P : K → Prop} {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    (hP0 : P 0) (hs₀ : (start [m, d] (qpInput A b G c)).memory.AllData P) :
    ∃ t k, k ≤ polyBound 500 3 (m + d) ∧
      Block.Eval (Memory.AllData P) initQPFrameBlock
        (start [m, d] (qpInput A b G c)).memory k t ∧
      QPFrameState A b G c P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) := by
  let s₀ := (start [m, d] (qpInput A b G c)).memory
  let L₀ := m * d + m + d * d + d
  obtain ⟨s12, kA, hkA, eA, hd12, hi11, hi13, hi15, hi17, hi19, hi21, hi23, hi25, heven12⟩ :=
    initQPDimsPart1_correct (m := m) (d := d) s₀ rfl rfl hs₀
  obtain ⟨s27, kB, hkB, eB, hd27, hi27, hi29, hi45, hi47, hi43, hi41, hothB⟩ :=
    initQPDimsPart2_correct s12 eA.safe_end hi11 hi13 hi23 hi25
  have hs27_data : s27.data = s₀.data := hd27.trans hd12
  have hs27_23 : s27.index 23 = L₀ :=
    (hothB 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hi23
  have hs27_25 : s27.index 25 = 2 * L₀ + 11 :=
    (hothB 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hi25
  obtain ⟨s28, k28, hk28, e28, _, hsaved28, hfar28, hoth28⟩ :=
    Frame.saveTapeToOddBank_correct (lenReg := 23) (baseReg := 25)
      (by decide) (by decide) (by decide) (by decide)
      s27 (by rw [hs27_23, hs27_25]; omega) hP0 eB.safe_end
  rw [hs27_23] at hk28
  rw [hs27_23, hs27_25] at hsaved28 hfar28
  have hs28_43 : s28.index 43 = (2 * L₀ + 11) + 2 * L₀ + 10 :=
    (hoth28 43 (by decide) (by decide)).trans hi43
  obtain ⟨s30, e30, hd30, hi39_30, hoth30⟩ := step_addrCopy 39 43 s28 e28.safe_end
  rw [hs28_43] at hi39_30
  obtain ⟨t, k31, hk31, e31, hd3_t, hi3_t, heven_lt, heven_ge, hoddD_t, hoddI_t⟩ :=
    Frame.clearEvenBank_correct (countReg := 39)
      (by decide) (by decide) (by decide) (by decide) s30 hP0 e30.safe_end
  rw [hi39_30] at hk31 heven_lt heven_ge
  have hkeepI (r : Nat) (hodd : r % 2 = 1) (h3 : r ≠ 3) (h5 : r ≠ 5) (h7 : r ≠ 7)
      (h39 : r ≠ 39) : t.index r = s27.index r := by
    rw [hoddI_t r hodd h3 h5 h7, hoth30 r h39, hoth28 r h5 h7]
  have hkeepA (r : Nat) (hodd : r % 2 = 1) (h3 : r ≠ 3) (h5 : r ≠ 5) (h7 : r ≠ 7)
      (h27 : r ≠ 27) (h29 : r ≠ 29) (h39 : r ≠ 39) (h41 : r ≠ 41) (h43 : r ≠ 43)
      (h45 : r ≠ 45) (h47 : r ≠ 47) : t.index r = s12.index r :=
    (hkeepI r hodd h3 h5 h7 h39).trans (hothB r h5 h7 h27 h29 h39 h41 h43 h45 h47)
  have ht_frame : QPFrameState A b G c P t :=
    { allData := e31.safe_end
      dataZero3 := hd3_t
      indexZero3 := hi3_t
      idxM := (hkeepA 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi11
      idxD := (hkeepA 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi13
      idxMD := (hkeepA 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi15
      idxLP := (hkeepA 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi17
      idxDD := (hkeepA 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi19
      idxOffC := (hkeepA 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi21
      idxL0 := (hkeepI 23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs27_23
      idxBaseOdd := (hkeepI 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs27_25
      idxN := (hkeepI 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi27
      idxNN := (hkeepI 29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi29
      idxOutOdd := (hkeepI 41 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi41
      idxX0Odd := (hkeepI 43 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi43
      idx2D := (hkeepI 45 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi45
      idxDM := (hkeepI 47 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi47
      savedTape := fun j hj => by
        have hidx : (2 * L₀ + 11) + 2 * j = 2 * (L₀ + 5 + j) + 1 := by omega
        rw [hidx, hoddD_t (L₀ + 5 + j) (by omega), hd30, ← hidx, hsaved28 j hj, hs27_data]
        rfl }
  have heven_all : ∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0 := by
    intro i
    by_cases hi : i < (2 * L₀ + 11) + 2 * L₀ + 10
    · exact heven_lt i hi
    · obtain ⟨hd_eq, hi_eq⟩ := heven_ge i (Nat.le_of_not_lt hi)
      refine ⟨?_, ?_⟩
      · rw [hd_eq, hd30, hfar28 (2 * i) (by omega), hs27_data]
        change ((qpInput A b G c)[2 * i]?).getD 0 = 0
        rw [List.getElem?_eq_none (by rw [qpInput_length]; omega)]
        rfl
      · rw [hi_eq, hoth30 (2 * i) (by omega),
          hoth28 (2 * i) (by omega) (by omega),
          hothB (2 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega),
          heven12 i (by omega)]
        change (([m, d] : List Nat)[2 * i]?).getD 0 = 0
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
  refine ⟨t, kA + (kB + (k28 + (1 + k31))), ?_,
    eA.seq (eB.seq (e28.seq (e30.seq e31))), ht_frame, heven_all⟩
  let S := m + d + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS2_3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hL0 : L₀ ≤ 2 * S ^ 2 := L0_le_2S2 m d
  change kA ≤ 80 * S ^ 3 at hkA
  change kB ≤ 150 * S ^ 3 at hkB
  change kA + (kB + (k28 + (1 + k31))) ≤ 500 * S ^ 3
  linarith only [hkA, hkB, hk28, hk31, hL0, hS2_3, hS3]

private theorem flatten_inj {N r₁ c₁ r₂ c₂ : Nat} (hc₁ : c₁ < N) (hc₂ : c₂ < N)
    (h : r₁ * N + c₁ = r₂ * N + c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hm : (r₁ + 1) * N ≤ r₂ * N := Nat.mul_le_mul_right N hlt
    rw [Nat.succ_mul] at hm; omega
  · exact ⟨rfl, by omega⟩
  · have hm : (r₂ + 1) * N ≤ r₁ * N := Nat.mul_le_mul_right N hgt
    rw [Nat.succ_mul] at hm; omega

/-- Write `data[valScalarReg]` into even cell `data[2 * (index[rowReg] * index[strideReg] + index[colReg])]`
using scratch index registers `5, 7, 35, 37`. -/
def writeEvenCell (rowReg colReg strideReg valScalarReg : Nat) : Block :=
  .seq (Frame.addrMul 37 rowReg strideReg 5 7)
    (.seq (Frame.addrAdd 37 colReg 5)
      (.seq (Frame.addrDouble 35 37 5)
        (.op (.store 35 valScalarReg))))

theorem writeEvenCell_correct {P : K → Prop} {rowReg colReg strideReg valScalarReg : Nat}
    (hrow : rowReg ≠ 5 ∧ rowReg ≠ 7 ∧ rowReg ≠ 35 ∧ rowReg ≠ 37)
    (hcol : colReg ≠ 5 ∧ colReg ≠ 7 ∧ colReg ≠ 35 ∧ colReg ≠ 37)
    (hstr : strideReg ≠ 5 ∧ strideReg ≠ 7 ∧ strideReg ≠ 35 ∧ strideReg ≠ 37)
    (s : Memory K) (hs : s.AllData P) :
    ∃ t k,
      k ≤ (s.index rowReg + 1) * (s.index strideReg + 1) * 16 + (s.index colReg + 1) * 14 + 12 ∧
      Block.Eval (Memory.AllData P) (writeEvenCell rowReg colReg strideReg valScalarReg) s k t ∧
      t.data = Function.update s.data
        (2 * (s.index rowReg * s.index strideReg + s.index colReg)) (s.data valScalarReg) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 35 → r ≠ 37 → t.index r = s.index r) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi37_1, hoth1⟩ :=
    Frame.addrMul_correct (dst := 37) (a := rowReg) (b := strideReg) (tmp1 := 5) (tmp2 := 7)
      hrow.2.2.2.symm hstr.2.2.2.symm (by decide) (by decide)
      hrow.1.symm hstr.1.symm (by decide) hrow.2.1.symm hstr.2.1.symm s hs
  have hcol1 : m1.index colReg = s.index colReg := hoth1 colReg hcol.2.2.2 hcol.1 hcol.2.1
  obtain ⟨m2, k2, hk2, e2, hd2, hi37_2, hoth2⟩ :=
    Frame.addrAdd_correct (dst := 37) (addend := colReg) (tmp := 5)
      (by decide) hcol.1 hcol.2.2.2.symm m1 e1.safe_end
  rw [hcol1] at hk2
  rw [hi37_1, hcol1] at hi37_2
  obtain ⟨m3, k3, hk3, e3, hd3, hi35_3, hoth3⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 37) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hi37_2] at hk3 hi35_3
  have hm3_data : m3.data = s.data := hd3.trans (hd2.trans hd1)
  let addr := 2 * (s.index rowReg * s.index strideReg + s.index colReg)
  let t := m3.putData addr (s.data valScalarReg)
  have htP : t.AllData P := by
    rw [show t = { m3 with data := Function.update s.data addr (s.data valScalarReg) } by
      dsimp [t, Memory.putData]; rw [hm3_data]]
    exact hs.putData addr (hs valScalarReg)
  have e4 : Block.Eval (Memory.AllData P) (.op (.store 35 valScalarReg)) m3 1 t := by
    have hval : m3.data valScalarReg = s.data valScalarReg := by rw [hm3_data]
    simpa [t, addr, hi35_3, hval] using
      Block.Eval.op_store m3 35 valScalarReg e3.safe_end (by simpa [hi35_3, hval] using htP)
  refine ⟨t, k1 + (k2 + (k3 + 1)), ?_, e1.seq (e2.seq (e3.seq e4)), ?_, ?_⟩
  · nlinarith [hk1, hk2, hk3]
  · dsimp [t, Memory.putData]; rw [hm3_data]
  · intro r hr5 hr7 hr35 hr37
    dsimp [t]
    rw [hoth3 r hr35 hr5, hoth2 r hr37 hr5, hoth1 r hr37 hr5 hr7]

/-- Load `data[index[baseOddReg] + 2 * (index[offBaseReg] + (index[rowReg] * index[colsReg] + index[colReg]))]`
into `data[dstScalarReg]` using scratch index registers `5, 7, 35, 37`. -/
def loadSavedEntry (offBaseReg rowReg colReg colsReg baseOddReg dstScalarReg : Nat) : Block :=
  .seq (Frame.addrMul 37 rowReg colsReg 5 7)
    (.seq (Frame.addrAdd 37 colReg 5)
      (.seq (Frame.addrAdd 37 offBaseReg 5)
        (.seq (Frame.addrDouble 35 37 5)
          (.seq (Frame.addrAdd 35 baseOddReg 5)
            (.op (.load dstScalarReg 35))))))

theorem loadSavedEntry_correct {P : K → Prop}
    {offBaseReg rowReg colReg colsReg baseOddReg dstScalarReg : Nat}
    (hoff : offBaseReg ≠ 5 ∧ offBaseReg ≠ 7 ∧ offBaseReg ≠ 35 ∧ offBaseReg ≠ 37)
    (hrow : rowReg ≠ 5 ∧ rowReg ≠ 7 ∧ rowReg ≠ 35 ∧ rowReg ≠ 37)
    (hcol : colReg ≠ 5 ∧ colReg ≠ 7 ∧ colReg ≠ 35 ∧ colReg ≠ 37)
    (hcols : colsReg ≠ 5 ∧ colsReg ≠ 7 ∧ colsReg ≠ 35 ∧ colsReg ≠ 37)
    (hbase : baseOddReg ≠ 5 ∧ baseOddReg ≠ 7 ∧ baseOddReg ≠ 35 ∧ baseOddReg ≠ 37)
    (s : Memory K) (hs : s.AllData P) :
    ∃ t k,
      k ≤ (s.index rowReg + 1) * (s.index colsReg + 1) * 16 +
        (s.index colReg + s.index offBaseReg + s.index baseOddReg + 1) * 14 + 20 ∧
      Block.Eval (Memory.AllData P)
        (loadSavedEntry offBaseReg rowReg colReg colsReg baseOddReg dstScalarReg) s k t ∧
      t.data = Function.update s.data dstScalarReg
        (s.data (s.index baseOddReg +
          2 * (s.index offBaseReg + (s.index rowReg * s.index colsReg + s.index colReg)))) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 35 → r ≠ 37 → t.index r = s.index r) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi37_1, hoth1⟩ :=
    Frame.addrMul_correct (dst := 37) (a := rowReg) (b := colsReg) (tmp1 := 5) (tmp2 := 7)
      hrow.2.2.2.symm hcols.2.2.2.symm (by decide) (by decide)
      hrow.1.symm hcols.1.symm (by decide) hrow.2.1.symm hcols.2.1.symm s hs
  have hcol1 : m1.index colReg = s.index colReg := hoth1 colReg hcol.2.2.2 hcol.1 hcol.2.1
  obtain ⟨m2, k2, hk2, e2, hd2, hi37_2, hoth2⟩ :=
    Frame.addrAdd_correct (dst := 37) (addend := colReg) (tmp := 5)
      (by decide) hcol.1 hcol.2.2.2.symm m1 e1.safe_end
  rw [hcol1] at hk2
  rw [hi37_1, hcol1] at hi37_2
  have hoff2 : m2.index offBaseReg = s.index offBaseReg :=
    (hoth2 offBaseReg hoff.2.2.2 hoff.1).trans (hoth1 offBaseReg hoff.2.2.2 hoff.1 hoff.2.1)
  obtain ⟨m3, k3, hk3, e3, hd3, hi37_3, hoth3⟩ :=
    Frame.addrAdd_correct (dst := 37) (addend := offBaseReg) (tmp := 5)
      (by decide) hoff.1 hoff.2.2.2.symm m2 e2.safe_end
  rw [hoff2] at hk3
  rw [hi37_2, hoff2] at hi37_3
  obtain ⟨m4, k4, hk4, e4, hd4, hi35_4, hoth4⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 37) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hi37_3] at hk4 hi35_4
  have hbase4 : m4.index baseOddReg = s.index baseOddReg :=
    (hoth4 baseOddReg hbase.2.2.1 hbase.1).trans
      ((hoth3 baseOddReg hbase.2.2.2 hbase.1).trans
        ((hoth2 baseOddReg hbase.2.2.2 hbase.1).trans
          (hoth1 baseOddReg hbase.2.2.2 hbase.1 hbase.2.1)))
  obtain ⟨m5, k5, hk5, e5, hd5, hi35_5, hoth5⟩ :=
    Frame.addrAdd_correct (dst := 35) (addend := baseOddReg) (tmp := 5)
      (by decide) hbase.1 hbase.2.2.1.symm m4 e4.safe_end
  rw [hbase4] at hk5
  rw [hi35_4, hbase4] at hi35_5
  have hm5_data : m5.data = s.data := hd5.trans (hd4.trans (hd3.trans (hd2.trans hd1)))
  let addr := s.index baseOddReg +
    2 * (s.index offBaseReg + (s.index rowReg * s.index colsReg + s.index colReg))
  have haddr_eq : m5.index 35 = addr := by dsimp [addr]; omega
  let t := m5.putData dstScalarReg (s.data addr)
  have htP : t.AllData P := by
    rw [show t = { m5 with data := Function.update s.data dstScalarReg (s.data addr) } by
      dsimp [t, Memory.putData]; rw [hm5_data]]
    exact hs.putData dstScalarReg (hs addr)
  have e6 : Block.Eval (Memory.AllData P) (.op (.load dstScalarReg 35)) m5 1 t := by
    have hval : m5.data addr = s.data addr := by rw [hm5_data]
    simpa [t, haddr_eq, hval] using
      Block.Eval.op_load m5 dstScalarReg 35 e5.safe_end (by simpa [haddr_eq, hval] using htP)
  refine ⟨t, k1 + (k2 + (k3 + (k4 + (k5 + 1)))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))), ?_, ?_⟩
  · nlinarith [hk1, hk2, hk3, hk4, hk5]
  · dsimp [t, Memory.putData]; rw [hm5_data]
  · intro r hr5 hr7 hr35 hr37
    dsimp [t]
    rw [hoth5 r hr35 hr5, hoth4 r hr35 hr5, hoth3 r hr37 hr5, hoth2 r hr37 hr5,
      hoth1 r hr37 hr5 hr7]


private theorem fin_addCases_lt {a b : Nat} {α : Sort*} (f : Fin a → α) (g : Fin b → α)
    {n : Nat} (hn : n < a + b) (h : n < a) :
    Fin.addCases f g ⟨n, hn⟩ = f ⟨n, h⟩ := by
  have : (⟨n, hn⟩ : Fin (a + b)) = Fin.castAdd b ⟨n, h⟩ := Fin.ext rfl
  rw [this, Fin.addCases_left]

private theorem fin_addCases_ge {a b : Nat} {α : Sort*} (f : Fin a → α) (g : Fin b → α)
    {n : Nat} (hn : n < a + b) (h : a ≤ n) :
    Fin.addCases f g ⟨n, hn⟩ = g ⟨n - a, by omega⟩ := by
  have : (⟨n, hn⟩ : Fin (a + b)) = Fin.natAdd a ⟨n - a, by omega⟩ := Fin.ext (by simp; omega)
  rw [this, Fin.addCases_right]

/-! ### Assembling `(aviBlockMatrix A G, aviBlockVec c b)` in the Even Bank -/

def gQuadBody : Block :=
  .seq (loadSavedEntry 17 31 33 13 25 1)
  (.seq (.op (.sub 5 3 1))
  (.seq (.op (.addrCopy 39 31))
  (.seq (Frame.addrAdd 39 13 5)
  (.seq (.op (.addrCopy 49 33))
  (.seq (Frame.addrAdd 49 13 5)
  (.seq (writeEvenCell 31 33 27 1)
  (.seq (writeEvenCell 31 49 27 5)
  (.seq (writeEvenCell 39 33 27 5)
    (writeEvenCell 39 49 27 1)))))))))

private theorem gQuadBody_correct {P : K → Prop} {m d i j : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (hi : i < d) (hj : j < d) (hPneg : ∀ x, P x → P (-x))
    (s : Memory K) (hframe : QPFrameState A b G c P s)
    (hrow : s.index 31 = i) (hcol : s.index 33 = j) :
    ∃ t k, k ≤ polyBound 800 2 (m + d) ∧
      Block.Eval (Memory.AllData P) gQuadBody s k t ∧
      QPFrameState A b G c P t ∧
      t.index 31 = i ∧ t.index 33 = j ∧
      (∀ idx, t.index (2 * idx) = s.index (2 * idx)) ∧
      (∀ r < d + (d + m), ∀ col < d + (d + m),
        t.data (2 * (r * (d + (d + m)) + col)) =
          if r = i ∧ col = j then G ⟨i, hi⟩ ⟨j, hj⟩
          else if r = i ∧ col = d + j then -G ⟨i, hi⟩ ⟨j, hj⟩
          else if r = d + i ∧ col = j then -G ⟨i, hi⟩ ⟨j, hj⟩
          else if r = d + i ∧ col = d + j then G ⟨i, hi⟩ ⟨j, hj⟩
          else s.data (2 * (r * (d + (d + m)) + col))) ∧
      (∀ idx, (d + (d + m)) * (d + (d + m)) ≤ idx → t.data (2 * idx) = s.data (2 * idx)) := by
  let N := d + (d + m)
  let L₀ := m * d + m + d * d + d
  let gval := G ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨m1, k1, hk1, e1, hd1, hoth1⟩ :=
    loadSavedEntry_correct (offBaseReg := 17) (rowReg := 31) (colReg := 33) (colsReg := 13)
      (baseOddReg := 25) (dstScalarReg := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) s hframe.allData
  rw [hrow, hcol, hframe.idxD, hframe.idxLP, hframe.idxBaseOdd] at hk1 hd1
  have hij_lt : (m * d + m) + (i * d + j) < L₀ := by
    have : i * d + j < d * d :=
      calc i * d + j < i * d + d := Nat.add_lt_add_left hj _
      _ = (i + 1) * d := (Nat.succ_mul i d).symm
      _ ≤ d * d := Nat.mul_le_mul_right d hi
    dsimp [L₀]; omega
  have hsaved_g : s.data ((2 * L₀ + 11) + 2 * ((m * d + m) + (i * d + j))) = gval := by
    rw [hframe.savedTape _ hij_lt]
    change ((qpInput A b G c)[(m * d + m) + (i * d + j)]?).getD 0 = gval
    rw [qpInput_getElem?_G A b G c hi hj]
    rfl
  have hm1_d1 : m1.data 1 = gval := by rw [hd1, Function.update_self]; exact hsaved_g
  have hm1_d3 : m1.data 3 = 0 := by rw [hd1, Function.update_of_ne (by decide), hframe.dataZero3]
  obtain ⟨m2, e2, hd2, hi_m2⟩ := step_sub 5 3 1 m1 e1.safe_end
    (by rw [hm1_d3, hm1_d1, zero_sub]; exact hPneg gval (hm1_d1 ▸ e1.safe_end 1))
  rw [hm1_d3, hm1_d1, zero_sub] at hd2
  obtain ⟨m3, e3, hd3, hi39_3, hoth3⟩ := step_addrCopy 39 31 m2 e2.safe_end
  rw [hi_m2, hoth1 31 (by decide) (by decide) (by decide) (by decide), hrow] at hi39_3
  have hm3_13 : m3.index 13 = d := by
    rw [hoth3 13 (by decide), hi_m2, hoth1 13 (by decide) (by decide) (by decide) (by decide),
      hframe.idxD]
  obtain ⟨m4, k4, hk4, e4, hd4, hi39_4, hoth4⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hm3_13] at hk4
  rw [hi39_3, hm3_13, Nat.add_comm i d] at hi39_4
  obtain ⟨m5, e5, hd5, hi49_5, hoth5⟩ := step_addrCopy 49 33 m4 e4.safe_end
  rw [hoth4 33 (by decide) (by decide), hoth3 33 (by decide), hi_m2,
    hoth1 33 (by decide) (by decide) (by decide) (by decide), hcol] at hi49_5
  have hm5_13 : m5.index 13 = d :=
    (hoth5 13 (by decide)).trans ((hoth4 13 (by decide) (by decide)).trans hm3_13)
  obtain ⟨m6, k6, hk6, e6, hd6, hi49_6, hoth6⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hm5_13] at hk6
  rw [hi49_5, hm5_13, Nat.add_comm j d] at hi49_6
  have hm6_idx : m6.index 31 = i ∧ m6.index 33 = j ∧ m6.index 39 = d + i ∧
      m6.index 49 = d + j ∧ m6.index 27 = N := by
    refine ⟨?_, ?_, ?_, hi49_6, ?_⟩
    · rw [hoth6 31 (by decide) (by decide), hoth5 31 (by decide),
        hoth4 31 (by decide) (by decide), hoth3 31 (by decide), hi_m2,
        hoth1 31 (by decide) (by decide) (by decide) (by decide), hrow]
    · rw [hoth6 33 (by decide) (by decide), hoth5 33 (by decide),
        hoth4 33 (by decide) (by decide), hoth3 33 (by decide), hi_m2,
        hoth1 33 (by decide) (by decide) (by decide) (by decide), hcol]
    · rw [hoth6 39 (by decide) (by decide), hoth5 39 (by decide), hi39_4]
    · rw [hoth6 27 (by decide) (by decide), hoth5 27 (by decide),
        hoth4 27 (by decide) (by decide), hoth3 27 (by decide), hi_m2,
        hoth1 27 (by decide) (by decide) (by decide) (by decide), hframe.idxN]
  have hm6_data : m6.data = m2.data := by rw [hd6, hd5, hd4, hd3]
  obtain ⟨w1, kw1, hkw1, ew1, hdw1, hothw1⟩ :=
    writeEvenCell_correct (rowReg := 31) (colReg := 33) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) m6 e6.safe_end
  rw [hm6_idx.1, hm6_idx.2.1, hm6_idx.2.2.2.2] at hkw1 hdw1
  have hw1_idx : w1.index 31 = i ∧ w1.index 33 = j ∧ w1.index 39 = d + i ∧
      w1.index 49 = d + j ∧ w1.index 27 = N := by simp [hothw1, hm6_idx]
  obtain ⟨w2, kw2, hkw2, ew2, hdw2, hothw2⟩ :=
    writeEvenCell_correct (rowReg := 31) (colReg := 49) (strideReg := 27) (valScalarReg := 5)
      (by decide) (by decide) (by decide) w1 ew1.safe_end
  rw [hw1_idx.1, hw1_idx.2.2.2.1, hw1_idx.2.2.2.2] at hkw2 hdw2
  have hw2_idx : w2.index 31 = i ∧ w2.index 33 = j ∧ w2.index 39 = d + i ∧
      w2.index 49 = d + j ∧ w2.index 27 = N := by simp [hothw2, hw1_idx]
  obtain ⟨w3, kw3, hkw3, ew3, hdw3, hothw3⟩ :=
    writeEvenCell_correct (rowReg := 39) (colReg := 33) (strideReg := 27) (valScalarReg := 5)
      (by decide) (by decide) (by decide) w2 ew2.safe_end
  rw [hw2_idx.2.2.1, hw2_idx.2.1, hw2_idx.2.2.2.2] at hkw3 hdw3
  have hw3_idx : w3.index 31 = i ∧ w3.index 33 = j ∧ w3.index 39 = d + i ∧
      w3.index 49 = d + j ∧ w3.index 27 = N := by simp [hothw3, hw2_idx]
  obtain ⟨t, kw4, hkw4, ew4, hdw4, hothw4⟩ :=
    writeEvenCell_correct (rowReg := 39) (colReg := 49) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) w3 ew3.safe_end
  rw [hw3_idx.2.2.1, hw3_idx.2.2.2.1, hw3_idx.2.2.2.2] at hkw4 hdw4
  have hkeepI (r : Nat) (hr5 : r ≠ 5) (hr7 : r ≠ 7) (hr35 : r ≠ 35) (hr37 : r ≠ 37)
      (hr39 : r ≠ 39) (hr49 : r ≠ 49) : t.index r = s.index r := by
    rw [hothw4 r hr5 hr7 hr35 hr37, hothw3 r hr5 hr7 hr35 hr37,
      hothw2 r hr5 hr7 hr35 hr37, hothw1 r hr5 hr7 hr35 hr37, hoth6 r hr49 hr5,
      hoth5 r hr49, hoth4 r hr39 hr5, hoth3 r hr39, hi_m2, hoth1 r hr5 hr7 hr35 hr37]
  have hm6_d1 : m6.data 1 = gval := by rw [hm6_data, hd2, Function.update_of_ne (by decide), hm1_d1]
  have hm6_d5 : m6.data 5 = -gval := by rw [hm6_data, hd2, Function.update_self]
  have hw1_d5 : w1.data 5 = -gval := by
    rw [hdw1, Function.update_of_ne (odd_ne_two_mul (by decide)), hm6_d5]
  have hw2_d5 : w2.data 5 = -gval := by
    rw [hdw2, Function.update_of_ne (odd_ne_two_mul (by decide)), hw1_d5]
  have hw3_d1 : w3.data 1 = gval := by
    rw [hdw3, Function.update_of_ne (odd_ne_two_mul (by decide)),
      hdw2, Function.update_of_ne (odd_ne_two_mul (by decide)),
      hdw1, Function.update_of_ne (odd_ne_two_mul (by decide)), hm6_d1]
  have ht_oddD (idx : Nat) (hodd : idx % 2 = 1) (h1 : idx ≠ 1) (h5 : idx ≠ 5) :
      t.data idx = s.data idx := by
    rw [hdw4, Function.update_of_ne (odd_ne_two_mul hodd),
      hdw3, Function.update_of_ne (odd_ne_two_mul hodd),
      hdw2, Function.update_of_ne (odd_ne_two_mul hodd),
      hdw1, Function.update_of_ne (odd_ne_two_mul hodd),
      hm6_data, hd2, Function.update_of_ne h5, hd1, Function.update_of_ne h1]
  refine ⟨t, _, ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (ew1.seq (ew2.seq (ew3.seq ew4)))))))),
    QPFrameState.preserve_scratch hframe ew4.safe_end ht_oddD
      (fun r _ hr5 hr7 _ _ _ hr35 hr37 hr39 hr49 => hkeepI r hr5 hr7 hr35 hr37 hr39 hr49),
    (hkeepI 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrow,
    (hkeepI 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcol,
    fun idx => hkeepI (2 * idx) (two_mul_ne_odd (by decide)) (two_mul_ne_odd (by decide))
      (two_mul_ne_odd (by decide)) (two_mul_ne_odd (by decide)) (two_mul_ne_odd (by decide))
      (two_mul_ne_odd (by decide)),
    ?_, ?_⟩
  · have hiN : i < N := Nat.lt_add_right (d + m) hi
    have hjN : j < N := Nat.lt_add_right (d + m) hj
    have hdiN : d + i < N := Nat.add_lt_add_left (Nat.lt_add_right m hi) d
    have hdjN : d + j < N := Nat.add_lt_add_left (Nat.lt_add_right m hj) d
    exact quadBody_total_bound (Nat.lt_add_left m hi) hj
      (by omega : m * d + m ≤ m * d + m + d * d + d) hk1
      (hk4.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (Nat.le_add_left d m)) 2)) hk6
      (writeEvenCell_bound_raw hkw1 hiN rfl hjN)
      (writeEvenCell_bound_raw hkw2 hiN rfl hdjN)
      (writeEvenCell_bound_raw hkw3 hdiN rfl hjN)
      (writeEvenCell_bound_raw hkw4 hdiN rfl hdjN)
  · intro r hr col hc
    change t.data (2 * (r * N + col)) = _
    have hjN : j < N := Nat.lt_add_right (d + m) hj
    have hdjN : d + j < N := Nat.add_lt_add_left (Nat.lt_add_right m hj) d
    have heq4 : (2 * (r * N + col) = 2 * ((d + i) * N + (d + j))) ↔ (r = d + i ∧ col = d + j) :=
      ⟨fun h => flatten_inj hc hdjN (mul_two_inj h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have heq3 : (2 * (r * N + col) = 2 * ((d + i) * N + j)) ↔ (r = d + i ∧ col = j) :=
      ⟨fun h => flatten_inj hc hjN (mul_two_inj h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have heq2 : (2 * (r * N + col) = 2 * (i * N + (d + j))) ↔ (r = i ∧ col = d + j) :=
      ⟨fun h => flatten_inj hc hdjN (mul_two_inj h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have heq1 : (2 * (r * N + col) = 2 * (i * N + j)) ↔ (r = i ∧ col = j) :=
      ⟨fun h => flatten_inj hc hjN (mul_two_inj h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    rw [hdw4, hw3_d1]
    have hne_i : i ≠ d + i := by linarith only [hi]
    have hne_j : j ≠ d + j := by linarith only [hj]
    by_cases h1 : r = i ∧ col = j
    · rw [ite_true h1, Function.update_of_ne (fun h => hne_i (h1.1.symm.trans (heq4.mp h).1)),
        hdw3, Function.update_of_ne (fun h => hne_i (h1.1.symm.trans (heq3.mp h).1)),
        hdw2, Function.update_of_ne (fun h => hne_j (h1.2.symm.trans (heq2.mp h).2)),
        hdw1, h1.1, h1.2, Function.update_self, hm6_d1]
    · rw [ite_false h1]
      by_cases h2 : r = i ∧ col = d + j
      · rw [ite_true h2, Function.update_of_ne (fun h => hne_i (h2.1.symm.trans (heq4.mp h).1)),
          hdw3, Function.update_of_ne (fun h => hne_i (h2.1.symm.trans (heq3.mp h).1)),
          hdw2, h2.1, h2.2, Function.update_self, hw1_d5]
      · rw [ite_false h2]
        by_cases h3 : r = d + i ∧ col = j
        · rw [ite_true h3, Function.update_of_ne (fun h => hne_j (h3.2.symm.trans (heq4.mp h).2)),
            hdw3, h3.1, h3.2, Function.update_self, hw2_d5]
        · rw [ite_false h3]
          by_cases h4 : r = d + i ∧ col = d + j
          · rw [ite_true h4, h4.1, h4.2, Function.update_self]
          · rw [ite_false h4, Function.update_of_ne (mt heq4.mp h4),
              hdw3, Function.update_of_ne (mt heq3.mp h3),
              hdw2, Function.update_of_ne (mt heq2.mp h2),
              hdw1, Function.update_of_ne (mt heq1.mp h1),
              hm6_data, hd2, Function.update_of_ne (two_mul_ne_odd (by decide)), hd1, Function.update_of_ne (two_mul_ne_odd (by decide))]
  · intro idx hidx
    have hlt_cell (r' c' : Nat) (hr' : r' < N) (hc' : c' < N) : r' * N + c' < N * N :=
      calc r' * N + c' < r' * N + N := Nat.add_lt_add_left hc' _
      _ = (r' + 1) * N := (Nat.succ_mul r' N).symm
      _ ≤ N * N := Nat.mul_le_mul_right N hr'
    have hne_of_lt {x : Nat} (hx : x < N * N) : 2 * idx ≠ 2 * x := by
      change N * N ≤ idx at hidx; linarith only [hx, hidx]
    have hiN : i < N := Nat.lt_add_right (d + m) hi
    have hjN : j < N := Nat.lt_add_right (d + m) hj
    have hdiN : d + i < N := Nat.add_lt_add_left (Nat.lt_add_right m hi) d
    have hdjN : d + j < N := Nat.add_lt_add_left (Nat.lt_add_right m hj) d
    have h1 := hne_of_lt (hlt_cell (d + i) (d + j) hdiN hdjN)
    have h2 := hne_of_lt (hlt_cell (d + i) j hdiN hjN)
    have h3 := hne_of_lt (hlt_cell i (d + j) hiN hdjN)
    have h4 := hne_of_lt (hlt_cell i j hiN hjN)
    rw [hdw4, Function.update_of_ne h1, hdw3, Function.update_of_ne h2,
      hdw2, Function.update_of_ne h3, hdw1, Function.update_of_ne h4,
      hm6_data, hd2, Function.update_of_ne (two_mul_ne_odd (by decide)), hd1, Function.update_of_ne (two_mul_ne_odd (by decide))]

private def gPartial {d : Nat} (G : Matrix (Fin d) (Fin d) K) (i₀ j₀ r col : Nat) : K :=
  if hr1 : r < d then
    if hc1 : col < d then
      if r < i₀ ∨ (r = i₀ ∧ col < j₀) then G ⟨r, hr1⟩ ⟨col, hc1⟩ else 0
    else if hc2 : col < d + d then
      if r < i₀ ∨ (r = i₀ ∧ col - d < j₀) then -G ⟨r, hr1⟩ ⟨col - d, by omega⟩ else 0
    else 0
  else if hr2 : r < d + d then
    if hc1 : col < d then
      if r - d < i₀ ∨ (r - d = i₀ ∧ col < j₀) then -G ⟨r - d, by omega⟩ ⟨col, hc1⟩ else 0
    else if hc2 : col < d + d then
      if r - d < i₀ ∨ (r - d = i₀ ∧ col - d < j₀) then G ⟨r - d, by omega⟩ ⟨col - d, by omega⟩
      else 0
    else 0
  else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gPartial_step_cell {d : Nat}
    (G : Matrix (Fin d) (Fin d) K) {i j : Nat} (hi : i < d) (hj : j < d) (r col : Nat) :
    (if r = i ∧ col = j then G ⟨i, hi⟩ ⟨j, hj⟩
      else if r = i ∧ col = d + j then -G ⟨i, hi⟩ ⟨j, hj⟩
      else if r = d + i ∧ col = j then -G ⟨i, hi⟩ ⟨j, hj⟩
      else if r = d + i ∧ col = d + j then G ⟨i, hi⟩ ⟨j, hj⟩
      else gPartial G i j r col) = gPartial G i (j + 1) r col := by
  unfold gPartial
  split_ifs <;>
    first
    | rfl
    | omega
    | exact (mat_entry_eq G (by omega) (by omega)).symm
    | exact congrArg Neg.neg (mat_entry_eq G (by omega) (by omega)).symm

def assembleGQuads : Block :=
  Block.forRowsCols 31 13 33 13 gQuadBody

private theorem assembleGQuads_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (hPneg : ∀ x, P x → P (-x)) (s : Memory K)
    (hframe : QPFrameState A b G c P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 820 4 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleGQuads s k t ∧
      QPFrameState A b G c P t ∧
      (∀ idx, t.index (2 * idx) = 0) ∧
      (∀ r < d + (d + m), ∀ col < d + (d + m),
        t.data (2 * (r * (d + (d + m)) + col)) = gPartial G d 0 r col) ∧
      (∀ idx, (d + (d + m)) * (d + (d + m)) ≤ idx → t.data (2 * idx) = 0) := by
  let N := d + (d + m)
  let B := polyBound 800 2 (m + d)
  let R : Nat → Memory K → Prop := fun i₀ m' =>
    QPFrameState A b G c P m' ∧ m'.index 31 = i₀ ∧
      (∀ idx, m'.index (2 * idx) = 0) ∧
      (∀ r < N, ∀ col < N, m'.data (2 * (r * N + col)) = gPartial G i₀ 0 r col) ∧
      (∀ idx, N * N ≤ idx → m'.data (2 * idx) = 0)
  let C : Nat → Nat → Memory K → Prop := fun i₀ j₀ m' =>
    QPFrameState A b G c P m' ∧ m'.index 31 = i₀ ∧ m'.index 33 = j₀ ∧
      (∀ idx, m'.index (2 * idx) = 0) ∧
      (∀ r < N, ∀ col < N, m'.data (2 * (r * N + col)) = gPartial G i₀ j₀ r col) ∧
      (∀ idx, N * N ≤ idx → m'.data (2 * idx) = 0)
  have hR0 : R 0 (s.putIndex 31 0) := by
    refine ⟨QPFrameState.preserve_scratch hframe hframe.allData (fun _ _ _ _ => rfl)
      (fun r _ _ _ _ hr31 _ _ _ _ _ => Memory.putIndex_ne s hr31 0),
      by simp,
      fun idx => by rw [Memory.putIndex_ne _ (by omega : 2 * idx ≠ 31), (heven idx).2],
      fun r _ col _ => ?_,
      fun idx _ => (heven idx).1⟩
    change s.data (2 * (r * N + col)) = gPartial G 0 0 r col
    rw [(heven (r * N + col)).1]
    unfold gPartial
    split_ifs <;> first | rfl | omega
  obtain ⟨t, k, hk, hrun, ht⟩ :=
    Block.Eval.forRowsCols_invariant 31 13 33 13 d d B R C s hframe.allData hR0
      (fun r m' hm' => ⟨hm'.1.allData, hm'.2.1, hm'.1.idxD⟩)
      (fun r _ m' hm' =>
        ⟨QPFrameState.preserve_scratch hm'.1 hm'.1.allData (fun _ _ _ _ => rfl)
          (fun reg _ _ _ _ _ hr33 _ _ _ _ => Memory.putIndex_ne m' hr33 0),
          by rw [Memory.putIndex_ne _ (by decide), hm'.2.1],
          by simp,
          fun idx => by rw [Memory.putIndex_ne _ (by omega : 2 * idx ≠ 33), hm'.2.2.1 idx],
          hm'.2.2.2.1, hm'.2.2.2.2⟩)
      (fun _ _ m' hm' => ⟨hm'.1.allData, hm'.2.2.1, hm'.1.idxD⟩)
      (fun i hi j hj m' hm' => by
        rcases hm' with ⟨hfr, hi31, hj33, hevI, hmat, htail⟩
        obtain ⟨t₁, k₁, hk₁, e₁, hfr₁, hi31₁, hj33₁, hevI₁, hmat₁, htail₁⟩ :=
          gQuadBody_correct hi hj hPneg m' hfr hi31 hj33
        refine ⟨t₁, k₁, hk₁, e₁,
          QPFrameState.preserve_scratch hfr₁ hfr₁.allData (fun _ _ _ _ => rfl)
            (fun reg _ _ _ _ _ hr33 _ _ _ _ => Memory.putIndex_ne t₁ hr33 _),
          by rw [Memory.putIndex_ne _ (by decide), hi31₁],
          by simp [hj33₁],
          fun idx => by rw [Memory.putIndex_ne _ (by omega : 2 * idx ≠ 33), hevI₁ idx, hevI idx],
          ?_,
          fun idx hidx => (htail₁ idx hidx).trans (htail idx hidx)⟩
        intro r hr col hc
        change t₁.data (2 * (r * N + col)) = gPartial G i (j + 1) r col
        rw [hmat₁ r hr col hc, hmat r hr col hc]
        exact gPartial_step_cell G hi hj r col)
      (fun i _ t₁ ht₁ => by
        rcases ht₁ with ⟨hfr₁, hi31₁, _, hevI₁, hmat₁, htail₁⟩
        refine ⟨QPFrameState.preserve_scratch hfr₁ hfr₁.allData (fun _ _ _ _ => rfl)
            (fun reg _ _ _ _ hr31 _ _ _ _ _ => Memory.putIndex_ne t₁ hr31 _),
          by simp [hi31₁],
          fun idx => by rw [Memory.putIndex_ne _ (by omega : 2 * idx ≠ 31), hevI₁ idx],
          ?_, htail₁⟩
        intro r hr col hc
        change t₁.data (2 * (r * N + col)) = gPartial G (i + 1) 0 r col
        rw [hmat₁ r hr col hc]
        unfold gPartial
        split_ifs <;> first | rfl | omega)
  refine ⟨t, k, ?_, hrun, ht.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
  let S := m + d + 1
  have hd_le : d ≤ S := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
  have hS4 : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
  have hB : B = 800 * S ^ 2 := rfl
  rw [hB] at hk
  have hinner : d * (800 * S ^ 2 + 3) + 5 ≤ 808 * S ^ 3 := by
    calc d * (800 * S ^ 2 + 3) + 5
      ≤ S * (803 * S ^ 2) + 5 * S ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul hd_le (by omega)) (by have := Nat.one_le_pow 3 S hS1; omega)
      _ = 808 * S ^ 3 := by ring
  unfold polyBound
  change k ≤ 820 * S ^ 4
  calc k ≤ d * (d * (800 * S ^ 2 + 3) + 5) + 2 := hk
    _ ≤ S * (808 * S ^ 3) + 2 * S ^ 4 :=
      Nat.add_le_add (Nat.mul_le_mul hd_le hinner) (by omega)
    _ ≤ 820 * S ^ 4 := by ring_nf; omega

def aQuadBody : Block :=
  .seq (loadSavedEntry 3 31 33 13 25 1)
  (.seq (.op (.sub 5 3 1))
  (.seq (.op (.addrCopy 39 45))
  (.seq (Frame.addrAdd 39 31 5)
  (.seq (.op (.addrCopy 49 13))
  (.seq (Frame.addrAdd 49 33 5)
  (.seq (writeEvenCell 33 39 27 1)
  (.seq (writeEvenCell 49 39 27 5)
  (.seq (writeEvenCell 39 33 27 5)
    (writeEvenCell 39 49 27 1)))))))))

private theorem aQuadBody_correct {P : K → Prop} {m d k j : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (hk : k < m) (hj : j < d) (hPneg : ∀ x, P x → P (-x))
    (s : Memory K) (hframe : QPFrameState A b G c P s)
    (hrow : s.index 31 = k) (hcol : s.index 33 = j) :
    ∃ t steps, steps ≤ polyBound 800 2 (m + d) ∧
      Block.Eval (Memory.AllData P) aQuadBody s steps t ∧
      QPFrameState A b G c P t ∧
      t.index 31 = k ∧ t.index 33 = j ∧
      (∀ idx, t.index (2 * idx) = s.index (2 * idx)) ∧
      (∀ r < d + (d + m), ∀ col < d + (d + m),
        t.data (2 * (r * (d + (d + m)) + col)) =
          if r = j ∧ col = (d + d) + k then A ⟨k, hk⟩ ⟨j, hj⟩
          else if r = d + j ∧ col = (d + d) + k then -A ⟨k, hk⟩ ⟨j, hj⟩
          else if r = (d + d) + k ∧ col = j then -A ⟨k, hk⟩ ⟨j, hj⟩
          else if r = (d + d) + k ∧ col = d + j then A ⟨k, hk⟩ ⟨j, hj⟩
          else s.data (2 * (r * (d + (d + m)) + col))) ∧
      (∀ idx, (d + (d + m)) * (d + (d + m)) ≤ idx → t.data (2 * idx) = s.data (2 * idx)) := by
  let N := d + (d + m)
  let L₀ := m * d + m + d * d + d
  let aval := A ⟨k, hk⟩ ⟨j, hj⟩
  obtain ⟨m1, k1, hk1, e1, hd1, hoth1⟩ :=
    loadSavedEntry_correct (offBaseReg := 3) (rowReg := 31) (colReg := 33) (colsReg := 13)
      (baseOddReg := 25) (dstScalarReg := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) s hframe.allData
  rw [hrow, hcol, hframe.idxD, hframe.indexZero3, hframe.idxBaseOdd] at hk1 hd1
  rw [Nat.zero_add] at hd1
  have hkj_lt : k * d + j < L₀ := by
    have : k * d + j < m * d :=
      calc k * d + j < k * d + d := Nat.add_lt_add_left hj _
      _ = (k + 1) * d := (Nat.succ_mul k d).symm
      _ ≤ m * d := Nat.mul_le_mul_right d hk
    dsimp [L₀]; omega
  have hsaved_a : s.data ((2 * L₀ + 11) + 2 * (k * d + j)) = aval := by
    rw [hframe.savedTape _ hkj_lt]
    change ((qpInput A b G c)[k * d + j]?).getD 0 = aval
    rw [qpInput_getElem?_A A b G c hk hj]
    rfl
  have hm1_d1 : m1.data 1 = aval := by rw [hd1, Function.update_self]; exact hsaved_a
  have hm1_d3 : m1.data 3 = 0 := by rw [hd1, Function.update_of_ne (by decide), hframe.dataZero3]
  obtain ⟨m2, e2, hd2, hi_m2⟩ := step_sub 5 3 1 m1 e1.safe_end
    (by rw [hm1_d3, hm1_d1, zero_sub]; exact hPneg aval (hm1_d1 ▸ e1.safe_end 1))
  rw [hm1_d3, hm1_d1, zero_sub] at hd2
  obtain ⟨m3, e3, hd3, hi39_3, hoth3⟩ := step_addrCopy 39 45 m2 e2.safe_end
  rw [hi_m2, hoth1 45 (by decide) (by decide) (by decide) (by decide), hframe.idx2D] at hi39_3
  have hm3_31 : m3.index 31 = k := by
    rw [hoth3 31 (by decide), hi_m2, hoth1 31 (by decide) (by decide) (by decide) (by decide),
      hrow]
  obtain ⟨m4, k4, hk4, e4, hd4, hi39_4, hoth4⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 31) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hm3_31] at hk4
  rw [hi39_3, hm3_31] at hi39_4
  obtain ⟨m5, e5, hd5, hi49_5, hoth5⟩ := step_addrCopy 49 13 m4 e4.safe_end
  rw [hoth4 13 (by decide) (by decide), hoth3 13 (by decide), hi_m2,
    hoth1 13 (by decide) (by decide) (by decide) (by decide), hframe.idxD] at hi49_5
  have hm5_33 : m5.index 33 = j := by
    rw [hoth5 33 (by decide), hoth4 33 (by decide) (by decide), hoth3 33 (by decide), hi_m2,
      hoth1 33 (by decide) (by decide) (by decide) (by decide), hcol]
  obtain ⟨m6, k6, hk6, e6, hd6, hi49_6, hoth6⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hm5_33] at hk6
  rw [hi49_5, hm5_33] at hi49_6
  have hm6_idx : m6.index 31 = k ∧ m6.index 33 = j ∧ m6.index 39 = (d + d) + k ∧
      m6.index 49 = d + j ∧ m6.index 27 = N := by
    refine ⟨?_, ?_, ?_, hi49_6, ?_⟩
    · rw [hoth6 31 (by decide) (by decide), hoth5 31 (by decide),
        hoth4 31 (by decide) (by decide), hm3_31]
    · rw [hoth6 33 (by decide) (by decide), hm5_33]
    · rw [hoth6 39 (by decide) (by decide), hoth5 39 (by decide), hi39_4]
    · rw [hoth6 27 (by decide) (by decide), hoth5 27 (by decide),
        hoth4 27 (by decide) (by decide), hoth3 27 (by decide), hi_m2,
        hoth1 27 (by decide) (by decide) (by decide) (by decide), hframe.idxN]
  have hm6_data : m6.data = m2.data := by rw [hd6, hd5, hd4, hd3]
  obtain ⟨w1, kw1, hkw1, ew1, hdw1, hothw1⟩ :=
    writeEvenCell_correct (rowReg := 33) (colReg := 39) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) m6 e6.safe_end
  rw [hm6_idx.2.1, hm6_idx.2.2.1, hm6_idx.2.2.2.2] at hkw1 hdw1
  have hw1_idx : w1.index 31 = k ∧ w1.index 33 = j ∧ w1.index 39 = (d + d) + k ∧
      w1.index 49 = d + j ∧ w1.index 27 = N := by simp [hothw1, hm6_idx]
  obtain ⟨w2, kw2, hkw2, ew2, hdw2, hothw2⟩ :=
    writeEvenCell_correct (rowReg := 49) (colReg := 39) (strideReg := 27) (valScalarReg := 5)
      (by decide) (by decide) (by decide) w1 ew1.safe_end
  rw [hw1_idx.2.2.2.1, hw1_idx.2.2.1, hw1_idx.2.2.2.2] at hkw2 hdw2
  have hw2_idx : w2.index 31 = k ∧ w2.index 33 = j ∧ w2.index 39 = (d + d) + k ∧
      w2.index 49 = d + j ∧ w2.index 27 = N := by simp [hothw2, hw1_idx]
  obtain ⟨w3, kw3, hkw3, ew3, hdw3, hothw3⟩ :=
    writeEvenCell_correct (rowReg := 39) (colReg := 33) (strideReg := 27) (valScalarReg := 5)
      (by decide) (by decide) (by decide) w2 ew2.safe_end
  rw [hw2_idx.2.2.1, hw2_idx.2.1, hw2_idx.2.2.2.2] at hkw3 hdw3
  have hw3_idx : w3.index 31 = k ∧ w3.index 33 = j ∧ w3.index 39 = (d + d) + k ∧
      w3.index 49 = d + j ∧ w3.index 27 = N := by simp [hothw3, hw2_idx]
  obtain ⟨t, kw4, hkw4, ew4, hdw4, hothw4⟩ :=
    writeEvenCell_correct (rowReg := 39) (colReg := 49) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) w3 ew3.safe_end
  rw [hw3_idx.2.2.1, hw3_idx.2.2.2.1, hw3_idx.2.2.2.2] at hkw4 hdw4
  have hkeepI (r : Nat) (hr5 : r ≠ 5) (hr7 : r ≠ 7) (hr35 : r ≠ 35) (hr37 : r ≠ 37)
      (hr39 : r ≠ 39) (hr49 : r ≠ 49) : t.index r = s.index r := by
    rw [hothw4 r hr5 hr7 hr35 hr37, hothw3 r hr5 hr7 hr35 hr37,
      hothw2 r hr5 hr7 hr35 hr37, hothw1 r hr5 hr7 hr35 hr37, hoth6 r hr49 hr5,
      hoth5 r hr49, hoth4 r hr39 hr5, hoth3 r hr39, hi_m2, hoth1 r hr5 hr7 hr35 hr37]
  have hm6_d1 : m6.data 1 = aval := by rw [hm6_data, hd2, Function.update_of_ne (by decide), hm1_d1]
  have hm6_d5 : m6.data 5 = -aval := by rw [hm6_data, hd2, Function.update_self]
  have hw1_d5 : w1.data 5 = -aval := by
    rw [hdw1, Function.update_of_ne (odd_ne_two_mul (by decide)), hm6_d5]
  have hw2_d5 : w2.data 5 = -aval := by
    rw [hdw2, Function.update_of_ne (odd_ne_two_mul (by decide)), hw1_d5]
  have hw3_d1 : w3.data 1 = aval := by
    rw [hdw3, Function.update_of_ne (odd_ne_two_mul (by decide)),
      hdw2, Function.update_of_ne (odd_ne_two_mul (by decide)),
      hdw1, Function.update_of_ne (odd_ne_two_mul (by decide)), hm6_d1]
  have ht_oddD (idx : Nat) (hodd : idx % 2 = 1) (h1 : idx ≠ 1) (h5 : idx ≠ 5) :
      t.data idx = s.data idx := by
    rw [hdw4, Function.update_of_ne (odd_ne_two_mul hodd),
      hdw3, Function.update_of_ne (odd_ne_two_mul hodd),
      hdw2, Function.update_of_ne (odd_ne_two_mul hodd),
      hdw1, Function.update_of_ne (odd_ne_two_mul hodd),
      hm6_data, hd2, Function.update_of_ne h5, hd1, Function.update_of_ne h1]
  refine ⟨t, _, ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (ew1.seq (ew2.seq (ew3.seq ew4)))))))),
    QPFrameState.preserve_scratch hframe ew4.safe_end ht_oddD
      (fun r _ hr5 hr7 _ _ _ hr35 hr37 hr39 hr49 => hkeepI r hr5 hr7 hr35 hr37 hr39 hr49),
    (hkeepI 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrow,
    (hkeepI 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcol,
    fun idx => hkeepI (2 * idx) (two_mul_ne_odd (by decide)) (two_mul_ne_odd (by decide))
      (two_mul_ne_odd (by decide)) (two_mul_ne_odd (by decide)) (two_mul_ne_odd (by decide))
      (two_mul_ne_odd (by decide)),
    ?_, ?_⟩
  · have hjN : j < N := Nat.lt_add_right (d + m) hj
    have hdjN : d + j < N := Nat.add_lt_add_left (Nat.lt_add_right m hj) d
    have h2dkN : (d + d) + k < N := by dsimp [N]; omega
    exact quadBody_total_bound (Nat.lt_add_right d hk) hj (Nat.zero_le _) hk1
      (hk4.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (Nat.le_of_lt (Nat.lt_add_right d hk))) 2))
      (hk6.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (Nat.le_of_lt hj)) 2))
      (writeEvenCell_bound_raw hkw1 hjN rfl h2dkN)
      (writeEvenCell_bound_raw hkw2 hdjN rfl h2dkN)
      (writeEvenCell_bound_raw hkw3 h2dkN rfl hjN)
      (writeEvenCell_bound_raw hkw4 h2dkN rfl hdjN)
  · intro r hr col hc
    change t.data (2 * (r * N + col)) = _
    have hjN : j < N := Nat.lt_add_right (d + m) hj
    have hdjN : d + j < N := Nat.add_lt_add_left (Nat.lt_add_right m hj) d
    have h2dkN : (d + d) + k < N := by dsimp [N]; omega
    have heq4 : (2 * (r * N + col) = 2 * (((d + d) + k) * N + (d + j))) ↔
        (r = (d + d) + k ∧ col = d + j) :=
      ⟨fun h => flatten_inj hc hdjN (mul_two_inj h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have heq3 : (2 * (r * N + col) = 2 * (((d + d) + k) * N + j)) ↔
        (r = (d + d) + k ∧ col = j) :=
      ⟨fun h => flatten_inj hc hjN (mul_two_inj h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have heq2 : (2 * (r * N + col) = 2 * ((d + j) * N + ((d + d) + k))) ↔
        (r = d + j ∧ col = (d + d) + k) :=
      ⟨fun h => flatten_inj hc h2dkN (mul_two_inj h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have heq1 : (2 * (r * N + col) = 2 * (j * N + ((d + d) + k))) ↔
        (r = j ∧ col = (d + d) + k) :=
      ⟨fun h => flatten_inj hc h2dkN (mul_two_inj h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have hne_jd : j ≠ d + j := by linarith only [hj]
    have hne_j2d : j ≠ (d + d) + k := by linarith only [hj]
    have hne_dj2d : d + j ≠ (d + d) + k := by linarith only [hj]
    rw [hdw4, hw3_d1]
    by_cases h1 : r = j ∧ col = (d + d) + k
    · rw [ite_true h1, Function.update_of_ne (fun h => hne_j2d (h1.1.symm.trans (heq4.mp h).1)),
        hdw3, Function.update_of_ne (fun h => hne_j2d (h1.1.symm.trans (heq3.mp h).1)),
        hdw2, Function.update_of_ne (fun h => hne_jd (h1.1.symm.trans (heq2.mp h).1)),
        hdw1, h1.1, h1.2, Function.update_self, hm6_d1]
    · rw [ite_false h1]
      by_cases h2 : r = d + j ∧ col = (d + d) + k
      · rw [ite_true h2, Function.update_of_ne (fun h => hne_dj2d (h2.1.symm.trans (heq4.mp h).1)),
          hdw3, Function.update_of_ne (fun h => hne_dj2d (h2.1.symm.trans (heq3.mp h).1)),
          hdw2, h2.1, h2.2, Function.update_self, hw1_d5]
      · rw [ite_false h2]
        by_cases h3 : r = (d + d) + k ∧ col = j
        · rw [ite_true h3, Function.update_of_ne (fun h => hne_jd (h3.2.symm.trans (heq4.mp h).2)),
            hdw3, h3.1, h3.2, Function.update_self, hw2_d5]
        · rw [ite_false h3]
          by_cases h4 : r = (d + d) + k ∧ col = d + j
          · rw [ite_true h4, h4.1, h4.2, Function.update_self]
          · rw [ite_false h4, Function.update_of_ne (mt heq4.mp h4),
              hdw3, Function.update_of_ne (mt heq3.mp h3),
              hdw2, Function.update_of_ne (mt heq2.mp h2),
              hdw1, Function.update_of_ne (mt heq1.mp h1),
              hm6_data, hd2, Function.update_of_ne (two_mul_ne_odd (by decide)), hd1, Function.update_of_ne (two_mul_ne_odd (by decide))]
  · intro idx hidx
    have hlt_cell (r' c' : Nat) (hr' : r' < N) (hc' : c' < N) : r' * N + c' < N * N :=
      calc r' * N + c' < r' * N + N := Nat.add_lt_add_left hc' _
      _ = (r' + 1) * N := (Nat.succ_mul r' N).symm
      _ ≤ N * N := Nat.mul_le_mul_right N hr'
    have hne_of_lt {x : Nat} (hx : x < N * N) : 2 * idx ≠ 2 * x := by
      change N * N ≤ idx at hidx; linarith only [hx, hidx]
    have hjN : j < N := Nat.lt_add_right (d + m) hj
    have hdjN : d + j < N := Nat.add_lt_add_left (Nat.lt_add_right m hj) d
    have h2dkN : (d + d) + k < N := by dsimp [N]; omega
    have h1 := hne_of_lt (hlt_cell ((d + d) + k) (d + j) h2dkN hdjN)
    have h2 := hne_of_lt (hlt_cell ((d + d) + k) j h2dkN hjN)
    have h3 := hne_of_lt (hlt_cell (d + j) ((d + d) + k) hdjN h2dkN)
    have h4 := hne_of_lt (hlt_cell j ((d + d) + k) hjN h2dkN)
    rw [hdw4, Function.update_of_ne h1, hdw3, Function.update_of_ne h2,
      hdw2, Function.update_of_ne h3, hdw1, Function.update_of_ne h4,
      hm6_data, hd2, Function.update_of_ne (two_mul_ne_odd (by decide)), hd1, Function.update_of_ne (two_mul_ne_odd (by decide))]

private def gaPartial {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (G : Matrix (Fin d) (Fin d) K) (k₀ j₀ r col : Nat) : K :=
  if r < d + d ∧ col < d + d then gPartial G d 0 r col
  else if hr : r < d then
    if hc : d + d ≤ col ∧ col < d + (d + m) then
      if col - (d + d) < k₀ ∨ (col - (d + d) = k₀ ∧ r < j₀) then
        A ⟨col - (d + d), by omega⟩ ⟨r, hr⟩
      else 0
    else 0
  else if hr2 : r < d + d then
    if hc : d + d ≤ col ∧ col < d + (d + m) then
      if col - (d + d) < k₀ ∨ (col - (d + d) = k₀ ∧ r - d < j₀) then
        -A ⟨col - (d + d), by omega⟩ ⟨r - d, by omega⟩
      else 0
    else 0
  else if hr3 : r < d + (d + m) then
    if hc1 : col < d then
      if r - (d + d) < k₀ ∨ (r - (d + d) = k₀ ∧ col < j₀) then
        -A ⟨r - (d + d), by omega⟩ ⟨col, hc1⟩
      else 0
    else if hc2 : col < d + d then
      if r - (d + d) < k₀ ∨ (r - (d + d) = k₀ ∧ col - d < j₀) then
        A ⟨r - (d + d), by omega⟩ ⟨col - d, by omega⟩
      else 0
    else 0
  else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gaPartial_full_eq {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (G : Matrix (Fin d) (Fin d) K) {r col : Nat} (hr : r < d + (d + m)) (hc : col < d + (d + m)) :
    gaPartial A G m 0 r col = aviBlockMatrix A G ⟨r, hr⟩ ⟨col, hc⟩ := by
  unfold gaPartial gPartial aviBlockMatrix
  simp only [Matrix.of_apply]
  by_cases hr1 : r < d
  · rw [fin_addCases_lt _ _ hr hr1]
    by_cases hc1 : col < d
    · rw [fin_addCases_lt _ _ hc hc1]
      have hc2 : col < d + d := by omega
      have hr2 : r < d + d := by omega
      simp [hr2, hc2, hr1, hc1]
    · rw [fin_addCases_ge _ _ hc (Nat.le_of_not_lt hc1)]
      by_cases hc2 : col < d + d
      · rw [fin_addCases_lt _ _ (by omega) (by omega)]
        have hr2 : r < d + d := by omega
        simp [hr2, hc2, hr1, hc1]
      · rw [fin_addCases_ge _ _ (by omega) (by omega)]
        have hr2 : r < d + d := by omega
        have hcond : ¬ (r < d + d ∧ col < d + d) := by omega
        have hcc : d + d ≤ col ∧ col < d + (d + m) := by omega
        have hklt : col - (d + d) < m := by omega
        have hsub : col - d - d = col - (d + d) := by omega
        simp [hcond, hr1, hcc, hklt, hsub]
  · rw [fin_addCases_ge _ _ hr (Nat.le_of_not_lt hr1)]
    by_cases hr2 : r < d + d
    · rw [fin_addCases_lt _ _ (by omega) (by omega)]
      have hrd : r - d < d := by omega
      by_cases hc1 : col < d
      · rw [fin_addCases_lt _ _ hc hc1]
        have hc2 : col < d + d := by omega
        simp [hr2, hc2, hr1, hc1, hrd]
      · rw [fin_addCases_ge _ _ hc (Nat.le_of_not_lt hc1)]
        by_cases hc2 : col < d + d
        · rw [fin_addCases_lt _ _ (by omega) (by omega)]
          simp [hr2, hc2, hr1, hc1, hrd]
        · rw [fin_addCases_ge _ _ (by omega) (by omega)]
          have hcond : ¬ (r < d + d ∧ col < d + d) := by omega
          have hcc : d + d ≤ col ∧ col < d + (d + m) := by omega
          have hklt : col - (d + d) < m := by omega
          have hsub : col - d - d = col - (d + d) := by omega
          simp [hr1, hr2, hcc, hklt, hsub]
    · rw [fin_addCases_ge _ _ (by omega) (by omega)]
      have hsub_r : r - d - d = r - (d + d) := by omega
      have hcond : ¬ (r < d + d ∧ col < d + d) := by omega
      have hklt : r - (d + d) < m := by omega
      by_cases hc1 : col < d
      · rw [fin_addCases_lt _ _ hc hc1]
        simp [hr1, hr2, hr, hc1, hklt, hsub_r]
      · rw [fin_addCases_ge _ _ hc (Nat.le_of_not_lt hc1)]
        by_cases hc2 : col < d + d
        · rw [fin_addCases_lt _ _ (by omega) (by omega)]
          simp [hr1, hr2, hr, hc1, hc2, hklt, hsub_r]
        · rw [fin_addCases_ge _ _ (by omega) (by omega)]
          simp [hr1, hr2, hr, hc1, hc2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gaPartial_step_cell {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K)
    {k₀ j : Nat} (hk₀ : k₀ < m) (hj : j < d) (r col : Nat) :
    (if r = j ∧ col = (d + d) + k₀ then A ⟨k₀, hk₀⟩ ⟨j, hj⟩
      else if r = d + j ∧ col = (d + d) + k₀ then -A ⟨k₀, hk₀⟩ ⟨j, hj⟩
      else if r = (d + d) + k₀ ∧ col = j then -A ⟨k₀, hk₀⟩ ⟨j, hj⟩
      else if r = (d + d) + k₀ ∧ col = d + j then A ⟨k₀, hk₀⟩ ⟨j, hj⟩
      else gaPartial A G k₀ j r col) = gaPartial A G k₀ (j + 1) r col := by
  by_cases h1 : r = j ∧ col = (d + d) + k₀
  · rcases h1 with ⟨rfl, rfl⟩
    rw [ite_true ⟨rfl, rfl⟩]
    unfold gaPartial
    have hnot_gg : ¬ (r < d + d ∧ (d + d) + k₀ < d + d) := by omega
    have hcc : d + d ≤ (d + d) + k₀ ∧ (d + d) + k₀ < d + (d + m) := by omega
    have hcond : ((d + d) + k₀ - (d + d) < k₀ ∨
      ((d + d) + k₀ - (d + d) = k₀ ∧ r < r + 1)) := by omega
    rw [ite_false hnot_gg, dite_true hj, dite_true hcc, ite_true hcond]
    exact (mat_entry_eq A (by omega) rfl).symm
  · rw [ite_false h1]
    by_cases h2 : r = d + j ∧ col = (d + d) + k₀
    · rcases h2 with ⟨rfl, rfl⟩
      rw [ite_true ⟨rfl, rfl⟩]
      unfold gaPartial
      have hnot_gg : ¬ (d + j < d + d ∧ (d + d) + k₀ < d + d) := by omega
      have hnot_r1 : ¬ (d + j < d) := by omega
      have hr2 : d + j < d + d := by omega
      have hcc : d + d ≤ (d + d) + k₀ ∧ (d + d) + k₀ < d + (d + m) := by omega
      have hcond : ((d + d) + k₀ - (d + d) < k₀ ∨
        ((d + d) + k₀ - (d + d) = k₀ ∧ d + j - d < j + 1)) := by omega
      rw [ite_false hnot_gg, dite_false hnot_r1, dite_true hr2, dite_true hcc, ite_true hcond]
      exact congrArg Neg.neg (mat_entry_eq A (by omega) (by omega)).symm
    · rw [ite_false h2]
      by_cases h3 : r = (d + d) + k₀ ∧ col = j
      · rcases h3 with ⟨rfl, rfl⟩
        rw [ite_true ⟨rfl, rfl⟩]
        unfold gaPartial
        have hnot_gg : ¬ ((d + d) + k₀ < d + d ∧ col < d + d) := by omega
        have hnot_r1 : ¬ ((d + d) + k₀ < d) := by omega
        have hnot_r2 : ¬ ((d + d) + k₀ < d + d) := by omega
        have hr3 : (d + d) + k₀ < d + (d + m) := by omega
        have hcond : ((d + d) + k₀ - (d + d) < k₀ ∨
          ((d + d) + k₀ - (d + d) = k₀ ∧ col < col + 1)) := by omega
        rw [ite_false hnot_gg, dite_false hnot_r1, dite_false hnot_r2, dite_true hr3,
          dite_true hj, ite_true hcond]
        exact congrArg Neg.neg (mat_entry_eq A (by omega) rfl).symm
      · rw [ite_false h3]
        by_cases h4 : r = (d + d) + k₀ ∧ col = d + j
        · rcases h4 with ⟨rfl, rfl⟩
          rw [ite_true ⟨rfl, rfl⟩]
          unfold gaPartial
          have hnot_gg : ¬ ((d + d) + k₀ < d + d ∧ d + j < d + d) := by omega
          have hnot_r1 : ¬ ((d + d) + k₀ < d) := by omega
          have hnot_r2 : ¬ ((d + d) + k₀ < d + d) := by omega
          have hr3 : (d + d) + k₀ < d + (d + m) := by omega
          have hnot_c1 : ¬ (d + j < d) := by omega
          have hc2 : d + j < d + d := by omega
          have hcond : ((d + d) + k₀ - (d + d) < k₀ ∨
            ((d + d) + k₀ - (d + d) = k₀ ∧ d + j - d < j + 1)) := by omega
          rw [ite_false hnot_gg, dite_false hnot_r1, dite_false hnot_r2, dite_true hr3,
            dite_false hnot_c1, dite_true hc2, ite_true hcond]
          exact (mat_entry_eq A (by omega) (by omega)).symm
        · rw [ite_false h4]
          unfold gaPartial
          by_cases hgg : r < d + d ∧ col < d + d
          · simp [hgg]
          · rw [ite_false hgg, ite_false hgg]
            by_cases hr1 : r < d
            · rw [dite_true hr1, dite_true hr1]
              by_cases hc : d + d ≤ col ∧ col < d + (d + m)
              · rw [dite_true hc, dite_true hc]
                have heq : (col - (d + d) < k₀ ∨ col - (d + d) = k₀ ∧ r < j) ↔
                    (col - (d + d) < k₀ ∨ col - (d + d) = k₀ ∧ r < j + 1) := by omega
                simp [heq]
              · simp [hc]
            · rw [dite_false hr1, dite_false hr1]
              by_cases hr2 : r < d + d
              · rw [dite_true hr2, dite_true hr2]
                by_cases hc : d + d ≤ col ∧ col < d + (d + m)
                · rw [dite_true hc, dite_true hc]
                  have heq : (col - (d + d) < k₀ ∨ col - (d + d) = k₀ ∧ r - d < j) ↔
                      (col - (d + d) < k₀ ∨ col - (d + d) = k₀ ∧ r - d < j + 1) := by omega
                  simp [heq]
                · simp [hc]
              · rw [dite_false hr2, dite_false hr2]
                by_cases hr3 : r < d + (d + m)
                · rw [dite_true hr3, dite_true hr3]
                  by_cases hc1 : col < d
                  · rw [dite_true hc1, dite_true hc1]
                    have heq : (r - (d + d) < k₀ ∨ r - (d + d) = k₀ ∧ col < j) ↔
                        (r - (d + d) < k₀ ∨ r - (d + d) = k₀ ∧ col < j + 1) := by omega
                    simp [heq]
                  · rw [dite_false hc1, dite_false hc1]
                    by_cases hc2 : col < d + d
                    · rw [dite_true hc2, dite_true hc2]
                      have heq : (r - (d + d) < k₀ ∨ r - (d + d) = k₀ ∧ col - d < j) ↔
                          (r - (d + d) < k₀ ∨ r - (d + d) = k₀ ∧ col - d < j + 1) := by omega
                      simp [heq]
                    · simp [hc2]
                · simp [hr3]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gaPartial_next_row {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K)
    (k₀ r col : Nat) :
    gaPartial A G k₀ d r col = gaPartial A G (k₀ + 1) 0 r col := by
  unfold gaPartial
  split_ifs <;> first | rfl | omega

def assembleAQuads : Block :=
  Block.forRowsCols 31 11 33 13 aQuadBody

private theorem assembleAQuads_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (hPneg : ∀ x, P x → P (-x)) (s : Memory K)
    (hframe : QPFrameState A b G c P s)
    (hevenI : ∀ idx, s.index (2 * idx) = 0)
    (hmatG : ∀ r < d + (d + m), ∀ col < d + (d + m),
      s.data (2 * (r * (d + (d + m)) + col)) = gPartial G d 0 r col)
    (htail0 : ∀ idx, (d + (d + m)) * (d + (d + m)) ≤ idx → s.data (2 * idx) = 0) :
    ∃ t k, k ≤ polyBound 820 4 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleAQuads s k t ∧
      QPFrameState A b G c P t ∧
      (∀ idx, t.index (2 * idx) = 0) ∧
      (∀ r (hr : r < d + (d + m)) col (hc : col < d + (d + m)),
        t.data (2 * (r * (d + (d + m)) + col)) = aviBlockMatrix A G ⟨r, hr⟩ ⟨col, hc⟩) ∧
      (∀ idx, (d + (d + m)) * (d + (d + m)) ≤ idx → t.data (2 * idx) = 0) := by
  let N := d + (d + m)
  let B := polyBound 800 2 (m + d)
  let R : Nat → Memory K → Prop := fun k₀ m' =>
    QPFrameState A b G c P m' ∧ m'.index 31 = k₀ ∧
      (∀ idx, m'.index (2 * idx) = 0) ∧
      (∀ r < N, ∀ col < N, m'.data (2 * (r * N + col)) = gaPartial A G k₀ 0 r col) ∧
      (∀ idx, N * N ≤ idx → m'.data (2 * idx) = 0)
  let C : Nat → Nat → Memory K → Prop := fun k₀ j₀ m' =>
    QPFrameState A b G c P m' ∧ m'.index 31 = k₀ ∧ m'.index 33 = j₀ ∧
      (∀ idx, m'.index (2 * idx) = 0) ∧
      (∀ r < N, ∀ col < N, m'.data (2 * (r * N + col)) = gaPartial A G k₀ j₀ r col) ∧
      (∀ idx, N * N ≤ idx → m'.data (2 * idx) = 0)
  have hR0 : R 0 (s.putIndex 31 0) := by
    refine ⟨QPFrameState.preserve_scratch hframe hframe.allData (fun _ _ _ _ => rfl)
      (fun r _ _ _ _ hr31 _ _ _ _ _ => Memory.putIndex_ne s hr31 0),
      by simp,
      fun idx => by rw [Memory.putIndex_ne _ (by omega : 2 * idx ≠ 31), hevenI idx],
      fun r hr col hc => ?_,
      fun idx hidx => htail0 idx hidx⟩
    change s.data (2 * (r * N + col)) = gaPartial A G 0 0 r col
    rw [hmatG r hr col hc]
    unfold gaPartial
    by_cases hgg : r < d + d ∧ col < d + d
    · rw [ite_true hgg]
    · rw [ite_false hgg]
      unfold gPartial
      split_ifs <;> first | rfl | omega
  obtain ⟨t, k, hk, hrun, ht⟩ :=
    Block.Eval.forRowsCols_invariant 31 11 33 13 m d B R C s hframe.allData hR0
      (fun r m' hm' => ⟨hm'.1.allData, hm'.2.1, hm'.1.idxM⟩)
      (fun r _ m' hm' =>
        ⟨QPFrameState.preserve_scratch hm'.1 hm'.1.allData (fun _ _ _ _ => rfl)
          (fun reg _ _ _ _ _ hr33 _ _ _ _ => Memory.putIndex_ne m' hr33 0),
          by rw [Memory.putIndex_ne _ (by decide), hm'.2.1],
          by simp,
          fun idx => by rw [Memory.putIndex_ne _ (by omega : 2 * idx ≠ 33), hm'.2.2.1 idx],
          hm'.2.2.2.1, hm'.2.2.2.2⟩)
      (fun _ _ m' hm' => ⟨hm'.1.allData, hm'.2.2.1, hm'.1.idxD⟩)
      (fun k₀ hk₀ j hj m' hm' => by
        rcases hm' with ⟨hfr, hk31, hj33, hevI, hmat, htail⟩
        obtain ⟨t₁, k₁, hk₁, e₁, hfr₁, hk31₁, hj33₁, hevI₁, hmat₁, htail₁⟩ :=
          aQuadBody_correct hk₀ hj hPneg m' hfr hk31 hj33
        refine ⟨t₁, k₁, hk₁, e₁,
          QPFrameState.preserve_scratch hfr₁ hfr₁.allData (fun _ _ _ _ => rfl)
            (fun reg _ _ _ _ _ hr33 _ _ _ _ => Memory.putIndex_ne t₁ hr33 _),
          by rw [Memory.putIndex_ne _ (by decide), hk31₁],
          by simp [hj33₁],
          fun idx => by rw [Memory.putIndex_ne _ (by omega : 2 * idx ≠ 33), hevI₁ idx, hevI idx],
          ?_,
          fun idx hidx => (htail₁ idx hidx).trans (htail idx hidx)⟩
        intro r hr col hc
        change t₁.data (2 * (r * N + col)) = gaPartial A G k₀ (j + 1) r col
        rw [hmat₁ r hr col hc, hmat r hr col hc]
        exact gaPartial_step_cell A G hk₀ hj r col)
      (fun k₀ _ t₁ ht₁ => by
        rcases ht₁ with ⟨hfr₁, hk31₁, _, hevI₁, hmat₁, htail₁⟩
        refine ⟨QPFrameState.preserve_scratch hfr₁ hfr₁.allData (fun _ _ _ _ => rfl)
            (fun reg _ _ _ _ hr31 _ _ _ _ _ => Memory.putIndex_ne t₁ hr31 _),
          by simp [hk31₁],
          fun idx => by rw [Memory.putIndex_ne _ (two_mul_ne_odd (by decide)), hevI₁ idx],
          fun r hr col hc => (hmat₁ r hr col hc).trans (gaPartial_next_row A G k₀ r col),
          htail₁⟩)
  refine ⟨t, k, ?_, hrun, ht.1, ht.2.2.1,
    fun r hr col hc => (ht.2.2.2.1 r hr col hc).trans (gaPartial_full_eq A G hr hc),
    ht.2.2.2.2⟩
  let S := m + d + 1
  have hm_le : m ≤ S := by dsimp [S]; omega
  have hd_le : d ≤ S := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
  have hS4 : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
  have hB : B = 800 * S ^ 2 := rfl
  rw [hB] at hk
  have hinner : d * (800 * S ^ 2 + 3) + 5 ≤ 808 * S ^ 3 := by
    calc d * (800 * S ^ 2 + 3) + 5
      ≤ S * (803 * S ^ 2) + 5 * S ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul hd_le (by omega)) (by have := Nat.one_le_pow 3 S hS1; omega)
      _ = 808 * S ^ 3 := by ring
  unfold polyBound
  change k ≤ 820 * S ^ 4
  calc k ≤ m * (d * (800 * S ^ 2 + 3) + 5) + 2 := hk
    _ ≤ S * (808 * S ^ 3) + 2 * S ^ 4 :=
      Nat.add_le_add (Nat.mul_le_mul hm_le hinner) (by omega)
    _ ≤ 820 * S ^ 4 := by ring_nf; omega

def assembleAVIVec : Block :=
  .seq (Frame.addrDouble 39 21 5)
  (.seq (Frame.addrAdd 39 25 5)
  (.seq (Frame.addrDouble 49 29 5)
  (.seq (Frame.copyStrided2 39 49 13 false)
  (.seq (Frame.addrDouble 35 13 5)
  (.seq (Frame.addrAdd 49 35 5)
  (.seq (Frame.copyStrided2 39 49 13 true)
  (.seq (Frame.addrAdd 49 35 5)
  (.seq (Frame.addrDouble 39 15 5)
  (.seq (Frame.addrAdd 39 25 5)
  (.seq (Frame.copyStrided2 39 49 11 false)
    (Frame.addrDouble 0 27 5)))))))))))

private theorem assembleAVIVec_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (hPneg : ∀ x, P x → P (-x)) (s : Memory K)
    (hframe : QPFrameState A b G c P s)
    (hevenI : ∀ idx, s.index (2 * idx) = 0)
    (htail0 : ∀ idx, (d + (d + m)) * (d + (d + m)) ≤ idx → s.data (2 * idx) = 0) :
    ∃ t k, k ≤ polyBound 260 2 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleAVIVec s k t ∧
      QPFrameState A b G c P t ∧
      t.index 0 = 2 * (d + (d + m)) ∧
      (∀ idx, 0 < idx → t.index (2 * idx) = 0) ∧
      (∀ idx < (d + (d + m)) * (d + (d + m)), t.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ r (hr : r < d + (d + m)),
        t.data (2 * ((d + (d + m)) * (d + (d + m)) + r)) = aviBlockVec c b ⟨r, hr⟩) ∧
      (∀ idx, (d + (d + m)) * (d + (d + m)) + (d + (d + m)) ≤ idx → t.data (2 * idx) = 0) := by
  let N := d + (d + m)
  let L₀ := m * d + m + d * d + d
  let Bodd := 2 * L₀ + 11
  obtain ⟨m1, k1, hk1, e1, hd1, hi39_1, hoth1⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 21) (tmp := 5)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idxOffC] at hk1 hi39_1
  have hm1_25 : m1.index 25 = Bodd :=
    (hoth1 25 (by decide) (by decide)).trans hframe.idxBaseOdd
  obtain ⟨m2, k2, hk2, e2, hd2, hi39_2, hoth2⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 25) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_25] at hk2
  rw [hi39_1, hm1_25, Nat.add_comm _ Bodd] at hi39_2
  have hm2_29 : m2.index 29 = N * N :=
    (hoth2 29 (by decide) (by decide)).trans ((hoth1 29 (by decide) (by decide)).trans hframe.idxNN)
  obtain ⟨m3, k3, hk3, e3, hd3, hi49_3, hoth3⟩ :=
    Frame.addrDouble_correct (dst := 49) (src := 29) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_29] at hk3 hi49_3
  have hm3_39 : m3.index 39 = Bodd + 2 * (m * d + m + d * d) :=
    (hoth3 39 (by decide) (by decide)).trans hi39_2
  have hm3_13 : m3.index 13 = d :=
    (hoth3 13 (by decide) (by decide)).trans
      ((hoth2 13 (by decide) (by decide)).trans
        ((hoth1 13 (by decide) (by decide)).trans hframe.idxD))
  have hm3_data : m3.data = s.data := hd3.trans (hd2.trans hd1)
  obtain ⟨m4, k4, hk4, e4, hcp4, hrest4, hoth4⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 49) (countReg := 13) (negate := false)
      (by decide) (by decide) (by decide) m3
      (by rw [hm3_39, hi49_3]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hm3_39]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hi49_3]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e3.safe_end
  rw [hm3_13] at hk4
  rw [hm3_39] at hcp4
  rw [hi49_3, hm3_13] at hcp4 hrest4
  have hm4_13 : m4.index 13 = d := (hoth4 13 (by decide) (by decide) (by decide)).trans hm3_13
  obtain ⟨m5, k5, hk5, e5, hd5, hi35_5, hoth5⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m4 e4.safe_end
  rw [hm4_13] at hk5 hi35_5
  have hm5_49 : m5.index 49 = 2 * (N * N) :=
    (hoth5 49 (by decide) (by decide)).trans
      ((hoth4 49 (by decide) (by decide) (by decide)).trans hi49_3)
  obtain ⟨m6, k6, hk6, e6, hd6, hi49_6, hoth6⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 35) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hi35_5] at hk6
  rw [hm5_49, hi35_5] at hi49_6
  have hm6_39 : m6.index 39 = Bodd + 2 * (m * d + m + d * d) := by
    rw [hoth6 39 (by decide) (by decide), hoth5 39 (by decide) (by decide),
      hoth4 39 (by decide) (by decide) (by decide), hm3_39]
  have hm6_13 : m6.index 13 = d := by
    rw [hoth6 13 (by decide) (by decide), hoth5 13 (by decide) (by decide), hm4_13]
  have hm6_data : m6.data = m4.data := hd6.trans hd5
  have hm6_d3 : m6.data 3 = 0 := by
    rw [hm6_data, hrest4 3 (by decide) (fun j _ => by omega), hm3_data, hframe.dataZero3]
  obtain ⟨m7, k7, hk7, e7, hcp7, hrest7, hoth7⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 49) (countReg := 13) (negate := true)
      (by decide) (by decide) (by decide) m6
      (by rw [hm6_39, hi49_6]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hm6_39]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hi49_6]; omega)
      (fun _ => hm6_d3) (fun _ => hPneg) e6.safe_end
  rw [hm6_13] at hk7
  rw [hm6_39] at hcp7
  rw [hi49_6, hm6_13] at hcp7 hrest7
  have hm7_35 : m7.index 35 = 2 * d := by
    rw [hoth7 35 (by decide) (by decide) (by decide), hoth6 35 (by decide) (by decide), hi35_5]
  have hm7_49 : m7.index 49 = 2 * (N * N) + 2 * d :=
    (hoth7 49 (by decide) (by decide) (by decide)).trans hi49_6
  obtain ⟨m8, k8, hk8, e8, hd8, hi49_8, hoth8⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 35) (tmp := 5)
      (by decide) (by decide) (by decide) m7 e7.safe_end
  rw [hm7_35] at hk8
  rw [hm7_49, hm7_35] at hi49_8
  have hm8_15 : m8.index 15 = m * d := by
    rw [hoth8 15 (by decide) (by decide), hoth7 15 (by decide) (by decide) (by decide),
      hoth6 15 (by decide) (by decide), hoth5 15 (by decide) (by decide),
      hoth4 15 (by decide) (by decide) (by decide), hoth3 15 (by decide) (by decide),
      hoth2 15 (by decide) (by decide), hoth1 15 (by decide) (by decide), hframe.idxMD]
  obtain ⟨m9, k9, hk9, e9, hd9, hi39_9, hoth9⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 15) (tmp := 5)
      (by decide) (by decide) (by decide) m8 e8.safe_end
  rw [hm8_15] at hk9 hi39_9
  have hm9_25 : m9.index 25 = Bodd := by
    rw [hoth9 25 (by decide) (by decide), hoth8 25 (by decide) (by decide),
      hoth7 25 (by decide) (by decide) (by decide), hoth6 25 (by decide) (by decide),
      hoth5 25 (by decide) (by decide), hoth4 25 (by decide) (by decide) (by decide),
      hoth3 25 (by decide) (by decide), hoth2 25 (by decide) (by decide), hm1_25]
  obtain ⟨m10, k10, hk10, e10, hd10, hi39_10, hoth10⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 25) (tmp := 5)
      (by decide) (by decide) (by decide) m9 e9.safe_end
  rw [hm9_25] at hk10
  rw [hi39_9, hm9_25, Nat.add_comm _ Bodd] at hi39_10
  have hm10_49 : m10.index 49 = 2 * (N * N) + 2 * d + 2 * d := by
    rw [hoth10 49 (by decide) (by decide), hoth9 49 (by decide) (by decide), hi49_8]
  have hm10_11 : m10.index 11 = m := by
    rw [hoth10 11 (by decide) (by decide), hoth9 11 (by decide) (by decide),
      hoth8 11 (by decide) (by decide), hoth7 11 (by decide) (by decide) (by decide),
      hoth6 11 (by decide) (by decide), hoth5 11 (by decide) (by decide),
      hoth4 11 (by decide) (by decide) (by decide), hoth3 11 (by decide) (by decide),
      hoth2 11 (by decide) (by decide), hoth1 11 (by decide) (by decide), hframe.idxM]
  have hm10_data : m10.data = m7.data := hd10.trans (hd9.trans hd8)
  obtain ⟨m11, k11, hk11, e11, hcp11, hrest11, hoth11⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 49) (countReg := 11) (negate := false)
      (by decide) (by decide) (by decide) m10
      (by rw [hi39_10, hm10_49]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hi39_10]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hm10_49]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e10.safe_end
  rw [hm10_11] at hk11
  rw [hi39_10] at hcp11
  rw [hm10_49, hm10_11] at hcp11 hrest11
  have hm11_27 : m11.index 27 = N := by
    rw [hoth11 27 (by decide) (by decide) (by decide), hoth10 27 (by decide) (by decide),
      hoth9 27 (by decide) (by decide), hoth8 27 (by decide) (by decide),
      hoth7 27 (by decide) (by decide) (by decide), hoth6 27 (by decide) (by decide),
      hoth5 27 (by decide) (by decide), hoth4 27 (by decide) (by decide) (by decide),
      hoth3 27 (by decide) (by decide), hoth2 27 (by decide) (by decide),
      hoth1 27 (by decide) (by decide), hframe.idxN]
  obtain ⟨t, k12, hk12, e12, hd12, hi0_12, hoth12⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := 27) (tmp := 5)
      (by decide) (by decide) (by decide) m11 e11.safe_end
  rw [hm11_27] at hk12 hi0_12
  have hkeepI (r : Nat) (hr0 : r ≠ 0) (hr5 : r ≠ 5) (hr7 : r ≠ 7) (hr9 : r ≠ 9)
      (hr35 : r ≠ 35) (hr39 : r ≠ 39) (hr49 : r ≠ 49) : t.index r = s.index r := by
    rw [hoth12 r hr0 hr5, hoth11 r hr5 hr7 hr9, hoth10 r hr39 hr5, hoth9 r hr39 hr5,
      hoth8 r hr49 hr5, hoth7 r hr5 hr7 hr9, hoth6 r hr49 hr5, hoth5 r hr35 hr5,
      hoth4 r hr5 hr7 hr9, hoth3 r hr49 hr5, hoth2 r hr39 hr5, hoth1 r hr39 hr5]
  have ht_oddD (idx : Nat) (hodd : idx % 2 = 1) (h1 : idx ≠ 1) (_h5 : idx ≠ 5) :
      t.data idx = s.data idx := by
    rw [hd12, hrest11 idx h1 (fun j _ => by omega), hm10_data,
      hrest7 idx h1 (fun j _ => by omega), hm6_data,
      hrest4 idx h1 (fun j _ => by omega), hm3_data]
  have hsaved_c (j : Nat) (hj : j < d) :
      s.data (Bodd + 2 * (m * d + m + d * d) + 2 * j) = c ⟨j, hj⟩ := by
    have heq : Bodd + 2 * (m * d + m + d * d) + 2 * j =
        Bodd + 2 * ((m * d + m + d * d) + j) := by omega
    rw [heq, hframe.savedTape _ (by omega)]
    change ((qpInput A b G c)[(m * d + m + d * d) + j]?).getD 0 = c ⟨j, hj⟩
    rw [qpInput_getElem?_c A b G c hj]
    rfl
  have hsaved_b (k : Nat) (hk : k < m) :
      s.data (Bodd + 2 * (m * d) + 2 * k) = b ⟨k, hk⟩ := by
    have heq : Bodd + 2 * (m * d) + 2 * k = Bodd + 2 * (m * d + k) := by omega
    rw [heq, hframe.savedTape _ (by omega)]
    change ((qpInput A b G c)[m * d + k]?).getD 0 = b ⟨k, hk⟩
    rw [qpInput_getElem?_b A b G c hk]
    rfl
  refine ⟨t, _, ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
      (e11.seq e12)))))))))),
    QPFrameState.preserve_scratch hframe e12.safe_end ht_oddD
      (fun r hodd hr5 hr7 hr9 _ _ hr35 _ hr39 hr49 =>
        hkeepI r (by omega) hr5 hr7 hr9 hr35 hr39 hr49),
    hi0_12,
    fun idx hpos =>
      (hkeepI (2 * idx) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (hevenI idx),
    ?_, ?_, ?_⟩
  · let S := m + d + 1
    have hS1 : 1 ≤ S := by dsimp [S]; omega
    have hS1_2 : S ≤ S ^ 2 := by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2)
    have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
    have hL0 : L₀ ≤ 2 * S ^ 2 := L0_le_2S2 m d
    have hoff_L0 : m * d + m + d * d ≤ L₀ := by dsimp [L₀]; omega
    have hmd_L0 : m * d ≤ L₀ := by dsimp [L₀]; omega
    have hBodd_eq : Bodd = 2 * L₀ + 11 := rfl
    have hN_le : N ≤ 2 * S := by dsimp [N, S]; omega
    have hNN : N * N ≤ 4 * S ^ 2 := by
      calc N * N ≤ (2 * S) * (2 * S) := Nat.mul_le_mul hN_le hN_le
        _ = 4 * S ^ 2 := by ring
    have hmS : m ≤ S := by dsimp [S]; omega
    have hdS : d ≤ S := by dsimp [S]; omega
    change k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + (k8 + (k9 + (k10 + (k11 + k12)))))))))) ≤ 260 * S ^ 2
    linarith only [hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12,
      hL0, hoff_L0, hmd_L0, hBodd_eq, hN_le, hNN, hmS, hdS, hS1_2, hS2]
  · intro idx hidx
    change idx < N * N at hidx
    rw [hd12,
      hrest11 (2 * idx) (two_mul_ne_odd (by decide))
        (fun j _ => by simpa only [Nat.add_assoc] using even_lt_base_ne hidx),
      hm10_data,
      hrest7 (2 * idx) (two_mul_ne_odd (by decide))
        (fun j _ => by simpa only [Nat.add_assoc] using even_lt_base_ne hidx),
      hm6_data,
      hrest4 (2 * idx) (two_mul_ne_odd (by decide)) (fun j _ => even_lt_base_ne hidx),
      hm3_data]
  · intro r hr
    change t.data (2 * (N * N + r)) = aviBlockVec c b ⟨r, hr⟩
    unfold aviBlockVec packAVI
    by_cases hr1 : r < d
    · rw [fin_addCases_lt _ _ hr hr1]
      have hlt_dd : N * N + r < N * N + d := Nat.add_lt_add_left hr1 (N * N)
      rw [hd12,
        hrest11 _ (two_mul_ne_odd (by decide))
          (fun j _ => by
            have := even_lt_base_ne (off := 2 * d + 2 * j) hlt_dd
            simpa only [Nat.mul_add, Nat.add_assoc] using this),
        hm10_data,
        hrest7 _ (two_mul_ne_odd (by decide))
          (fun j _ => by
            have := even_lt_base_ne (off := 2 * j) hlt_dd
            simpa only [Nat.mul_add, Nat.add_assoc] using this),
        hm6_data]
      have heq : 2 * (N * N + r) = 2 * (N * N) + 2 * r := Nat.mul_add 2 (N * N) r
      rw [heq, hcp4 r hr1]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hm3_data, hsaved_c r hr1]
    · have hrd_ge : d ≤ r := Nat.le_of_not_lt hr1
      rw [fin_addCases_ge _ _ hr hrd_ge]
      by_cases hr2 : r < d + d
      · rw [fin_addCases_lt _ _ (by omega) (by omega)]
        have hlt_2d : N * N + r < N * N + d + d := by
          rw [Nat.add_assoc]; exact Nat.add_lt_add_left hr2 (N * N)
        rw [hd12,
          hrest11 _ (two_mul_ne_odd (by decide))
            (fun j _ => by
              have := even_lt_base_ne (off := 2 * j) hlt_2d
              simpa only [Nat.mul_add, Nat.add_assoc] using this),
          hm10_data]
        have heq : 2 * (N * N + r) = (2 * (N * N) + 2 * d) + 2 * (r - d) := by omega
        rw [heq, hcp7 (r - d) (by omega)]; simp only [↓reduceIte]
        rw [hm6_data,
          hrest4 _ bodd_even_ne_one (fun _ _ => odd_ne_even_sum2 bodd_even_mod_two),
          hm3_data, hsaved_c (r - d) (by omega)]
        rfl
      · have hr2_ge : d + d ≤ r := Nat.le_of_not_lt hr2
        rw [fin_addCases_ge _ _ (by omega) (by omega)]
        rw [hd12]
        have heq : 2 * (N * N + r) = (2 * (N * N) + 2 * d + 2 * d) + 2 * (r - d - d) := by omega
        have hrm : r - d - d < m := by omega
        rw [heq, hcp11 (r - d - d) hrm]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hm10_data,
          hrest7 _ bodd_even_ne_one (fun _ _ => odd_ne_even_sum3 bodd_even_mod_two),
          hm6_data,
          hrest4 _ bodd_even_ne_one (fun _ _ => odd_ne_even_sum2 bodd_even_mod_two),
          hm3_data, hsaved_b (r - d - d) hrm]
  · intro idx hidx
    have hge_NN : (d + (d + m)) * (d + (d + m)) ≤ idx := by omega
    have hge_11 : (N * N + d + d) + m ≤ idx := by dsimp [N]; omega
    have hge_7 : (N * N + d) + d ≤ idx := by dsimp [N]; omega
    have hge_4 : N * N + d ≤ idx := by dsimp [N]; omega
    rw [hd12,
      hrest11 (2 * idx) (two_mul_ne_odd (by decide))
        (fun j hj => by
          have := even_gt_end_ne (idx := idx) (base := N * N + d + d) (cnt := m) hj hge_11
          simpa only [Nat.mul_add, Nat.add_assoc] using this),
      hm10_data,
      hrest7 (2 * idx) (two_mul_ne_odd (by decide))
        (fun j hj => by
          have := even_gt_end_ne (idx := idx) (base := N * N + d) (cnt := d) hj hge_7
          simpa only [Nat.mul_add, Nat.add_assoc] using this),
      hm6_data,
      hrest4 (2 * idx) (two_mul_ne_odd (by decide))
        (fun j hj => even_gt_end_ne (idx := idx) (base := N * N) (cnt := d) hj hge_4),
      hm3_data, htail0 idx hge_NN]
/-- Assemble `(start [d + (d + m)] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))).memory`
directly inside the even register bank (`2 * r`) from an initialized `QPFrameState` with cleared
even bank, preserving `QPFrameState` in the odd bank. -/
def assembleAVIBlockLCP : Block :=
  .seq assembleGQuads (.seq assembleAQuads assembleAVIVec)

theorem assembleAVIBlockLCP_correct {P : K → Prop} {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    (hPneg : ∀ x, P x → P (-x)) (s : Memory K)
    (hframe : QPFrameState A b G c P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 1950 4 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleAVIBlockLCP s k t ∧
      QPFrameState A b G c P t ∧
      Call.pack
        (start [d + (d + m)] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))).memory
        (Call.oddFrame t) = t := by
  let N := d + (d + m)
  obtain ⟨t1, k1, hk1, e1, hfr1, hevI1, hmatG1, htail1⟩ :=
    assembleGQuads_correct hPneg s hframe heven
  obtain ⟨t2, k2, hk2, e2, hfr2, hevI2, hmatA2, htail2⟩ :=
    assembleAQuads_correct hPneg t1 hfr1 hevI1 hmatG1 htail1
  obtain ⟨t, k3, hk3, e3, hfr3, hi0, hevI3, hkeepM, hvec, htail3⟩ :=
    assembleAVIVec_correct hPneg t2 hfr2 hevI2 htail2
  have hpack :
      Call.pack (start [N] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))).memory
        (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      by_cases hM : idx < N * N
      · have hNpos : 0 < N := by
          rcases Nat.eq_zero_or_pos N with h0 | hp
          · simp [h0] at hM
          · exact hp
        let r := idx / N
        let col := idx % N
        have hr : r < N := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hM)
        have hc : col < N := Nat.mod_lt idx hNpos
        have hdecomp : r * N + col = idx := by
          dsimp [r, col]; rw [Nat.mul_comm, Nat.div_add_mod]
        rw [hkeepM idx (by dsimp [N] at hM; exact hM), ← hdecomp, hmatA2 r hr col hc]
        change _ = ((lcpInput (aviBlockMatrix A G) (aviBlockVec c b))[r * N + col]?).getD 0
        rw [lcpInput_getElem?_M (aviBlockMatrix A G) (aviBlockVec c b) hr hc]
        rfl
      · by_cases hq : idx < N * N + N
        · have hr : idx - N * N < N := by omega
          have hdecomp : N * N + (idx - N * N) = idx := by omega
          rw [← hdecomp]
          change t.data (2 * ((d + (d + m)) * (d + (d + m)) + (idx - N * N))) = _
          rw [hvec (idx - N * N) hr]
          change _ =
            ((lcpInput (aviBlockMatrix A G) (aviBlockVec c b))[N * N + (idx - N * N)]?).getD 0
          rw [lcpInput_getElem?_q (aviBlockMatrix A G) (aviBlockVec c b) hr]
          rfl
        · have hge : (d + (d + m)) * (d + (d + m)) + (d + (d + m)) ≤ idx :=
            Nat.le_of_not_lt hq
          rw [htail3 idx hge]
          change 0 = ((lcpInput (aviBlockMatrix A G) (aviBlockVec c b))[idx]?).getD 0
          rw [List.getElem?_eq_none (by rw [lcpInput_length]; omega)]
          rfl
    · intro j
      cases j with
      | zero => simpa [start, State.memory, N] using hi0
      | succ j' => simpa [start, State.memory] using hevI3 (j' + 1) (Nat.succ_pos j')
  refine ⟨t, k1 + (k2 + k3), ?_, e1.seq (e2.seq e3), hfr3, hpack⟩
  let S := m + d + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS2_4 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  change k1 ≤ 820 * S ^ 4 at hk1
  change k2 ≤ 820 * S ^ 4 at hk2
  change k3 ≤ 260 * S ^ 2 at hk3
  change k1 + (k2 + k3) ≤ 1950 * S ^ 4
  omega

/-! ### Reusable Even-Bank Vector Exporters and AVI / KKT Unpacking -/

private theorem eval_straight_one_local {safe : Memory K → Prop} {i : Instr} {m n : Memory K}
    (h1 : Block.Eval safe (.op i) m 1 n) :
    Block.Eval safe (Block.straight [i]) m 1 n :=
  h1.seq (.skip h1.safe_end)

private theorem eval_straight_cons_local {safe : Memory K → Prop} {i : Instr} {is : List Instr}
    {m n z : Memory K} {k : Nat}
    (h1 : Block.Eval safe (.op i) m 1 n) (h2 : Block.Eval safe (Block.straight is) n k z) :
    Block.Eval safe (Block.straight (i :: is)) m (1 + k) z :=
  h1.seq h2

/-- Export `n = index[countReg]` scalars from the even bank `data[2 * j]` (`0 ≤ j < n`) into
contiguous final registers `data[0 .. n - 1]` via odd staging buffer `outOdd = index[outOddReg]`. -/
def exportEvenVector (countReg outOddReg : Nat) : Block :=
  .seq (.op (.addrConst 39 0))
    (.seq (Frame.copyStrided2 39 outOddReg countReg false)
      (Frame.exportOddToDirect outOddReg countReg))

theorem exportEvenVector_correct {P : K → Prop} {countReg outOddReg : Nat}
    (hcntR : countReg ≠ 5 ∧ countReg ≠ 7 ∧ countReg ≠ 9 ∧ countReg ≠ 39)
    (houtR : outOddReg ≠ 5 ∧ outOddReg ≠ 7 ∧ outOddReg ≠ 9 ∧ outOddReg ≠ 39)
    (s : Memory K) (hodd : s.index outOddReg % 2 = 1)
    (hgap : s.index countReg + 4 ≤ s.index outOddReg) (hs : s.AllData P) :
    ∃ t k, k ≤ s.index countReg * 18 + 18 ∧
      Block.Eval (Memory.AllData P) (exportEvenVector countReg outOddReg) s k t ∧
      (∀ j < s.index countReg, t.data j = s.data (2 * j)) := by
  let s₁ := s.putIndex 39 0
  have e1 := Block.Eval.op_addrConst (safe := Memory.AllData P) s 39 0 hs hs
  have hs₁_39 : s₁.index 39 = 0 := by simp [s₁]
  have hs₁_out : s₁.index outOddReg = s.index outOddReg := by simp [s₁, houtR.2.2.2]
  have hs₁_cnt : s₁.index countReg = s.index countReg := by simp [s₁, hcntR.2.2.2]
  obtain ⟨s₂, k2, hk2, e2, hcp2, _, hoth2⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := outOddReg) (countReg := countReg)
      (negate := false)
      (by decide) ⟨houtR.1, houtR.2.1, houtR.2.2.1⟩ ⟨hcntR.1, hcntR.2.1, hcntR.2.2.1⟩ s₁
      (by rw [hs₁_39, hs₁_out]; omega)
      (fun a _ => by rw [hs₁_39]; omega)
      (fun a _ => by rw [hs₁_out]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hs
  rw [hs₁_cnt] at hk2
  rw [hs₁_39, hs₁_out, hs₁_cnt] at hcp2
  have hs₂_out : s₂.index outOddReg = s.index outOddReg :=
    (hoth2 outOddReg houtR.1 houtR.2.1 houtR.2.2.1).trans hs₁_out
  have hs₂_cnt : s₂.index countReg = s.index countReg :=
    (hoth2 countReg hcntR.1 hcntR.2.1 hcntR.2.2.1).trans hs₁_cnt
  obtain ⟨t, k3, hk3, e3, hexp⟩ :=
    Frame.exportOddToDirect_correct ⟨houtR.1, houtR.2.1, houtR.2.2.1⟩
      ⟨hcntR.1, hcntR.2.1, hcntR.2.2.1⟩ s₂ (by rw [hs₂_cnt, hs₂_out]; exact hgap) e2.safe_end
  rw [hs₂_cnt] at hk3
  rw [hs₂_out, hs₂_cnt] at hexp
  refine ⟨t, 1 + (k2 + k3), by omega, e1.seq (e2.seq e3), fun j hj => ?_⟩
  rw [hexp j hj, hcp2 j hj]
  simp [s₁]

def unpackAVIDiffLoop : Block :=
  .seq (.op (.addrConst 7 0))
  (.seq (Frame.addrDouble 9 13 5)
  (.seq (.op (.addrCopy 35 41))
    (Block.forRange 5 13
      (Block.straight
        [.load 1 7, .load 5 9, .sub 1 1 5, .store 35 1,
          .incr 7 7, .incr 7 7, .incr 9 9, .incr 9 9, .incr 35 35, .incr 35 35]))))

private theorem unpackAVIDiffLoop_correct {P₁ P₂ : K → Prop} {d : Nat}
    (hweaken : ∀ x, P₁ x → P₂ x)
    (hsub : ∀ x y, P₁ x → P₁ y → P₂ (x - y))
    (s : Memory K) (hs₁ : s.AllData P₁)
    (hi13 : s.index 13 = d) (hi41_odd : s.index 41 % 2 = 1) (hi41_ge : 11 ≤ s.index 41) :
    ∃ t k, k ≤ d * 18 + 10 ∧
      Block.Eval (Memory.AllData P₂) unpackAVIDiffLoop s k t ∧
      (∀ i < d, t.data (s.index 41 + 2 * i) = s.data (2 * i) - s.data (2 * (d + i))) ∧
      (∀ j, t.data (2 * j) = s.data (2 * j)) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → t.index r = s.index r) := by
  let outOdd := s.index 41
  have hs₂ : s.AllData P₂ := fun j => hweaken _ (hs₁ j)
  let p1 := s.putIndex 7 0
  have ep1 := Block.Eval.op_addrConst (safe := Memory.AllData P₂) s 7 0 hs₂ hs₂
  have hp1_13 : p1.index 13 = d := by simp [p1, hi13]
  obtain ⟨p2, kp2, hkp2, ep2, hdp2, hi9_p2, hoth_p2⟩ :=
    Frame.addrDouble_correct (dst := 9) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) p1 hs₂
  rw [hp1_13] at hkp2 hi9_p2
  let p3 := p2.putIndex 35 (p2.index 41)
  have ep3 := Block.Eval.op_addrCopy (safe := Memory.AllData P₂) p2 35 41 ep2.safe_end ep2.safe_end
  have hp3_35 : p3.index 35 = outOdd := by
    simp [p3, hoth_p2 41 (by decide) (by decide), p1, outOdd]
  have hp3_7 : p3.index 7 = 0 := by simp [p3, hoth_p2 7 (by decide) (by decide), p1]
  have hp3_9 : p3.index 9 = 2 * d := by simp [p3, hi9_p2]
  have hp3_data : p3.data = s.data := hdp2
  let I : Nat → Memory K → Prop := fun j m' =>
    m'.AllData P₂ ∧ m'.index 5 = j ∧ m'.index 7 = 2 * j ∧ m'.index 9 = 2 * d + 2 * j ∧
      m'.index 35 = outOdd + 2 * j ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → m'.index r = s.index r) ∧
      (∀ a < j, m'.data (outOdd + 2 * a) = s.data (2 * a) - s.data (2 * (d + a))) ∧
      (∀ idx, m'.data (2 * idx) = s.data (2 * idx))
  obtain ⟨t, kl, hkl, hloop, ht⟩ :=
    Block.Eval.forRange_invariant 5 13 d 10 I p3 ep2.safe_end
      ⟨ep2.safe_end, by simp, by simp [hp3_7], by simp [hp3_9], by simp [hp3_35],
        fun r hr5 hr7 hr9 hr35 => by
          simp [p3, hr5, hr7, hr35, hoth_p2 r hr9 hr5, p1],
        fun _ ha => False.elim (Nat.not_lt_zero _ ha),
        fun idx => by rw [Memory.putIndex_data, hp3_data]⟩
      (fun j m' hm' => ⟨hm'.1, hm'.2.1,
        (hm'.2.2.2.2.2.1 13 (by decide) (by decide) (by decide) (by decide)).trans hi13⟩)
      (fun j _ m' hm' => by
        rcases hm' with ⟨hmP, hi5, hi7, hi9, hi35, hothI, hdiff, hevenD⟩
        have hv1 : m'.data (2 * j) = s.data (2 * j) := hevenD j
        have hv2 : m'.data (2 * d + 2 * j) = s.data (2 * (d + j)) := by
          have : 2 * d + 2 * j = 2 * (d + j) := by omega
          rw [this, hevenD (d + j)]
        let q1 := m'.putData 1 (s.data (2 * j))
        have hq1P : q1.AllData P₂ := hmP.putData 1 (hs₂ (2 * j))
        have b1 : Block.Eval (Memory.AllData P₂) (.op (.load 1 7)) m' 1 q1 := by
          simpa [q1, hi7, hv1] using Block.Eval.op_load m' 1 7 hmP (by simpa [hi7, hv1] using hq1P)
        have hq1_v2 : q1.data (2 * d + 2 * j) = s.data (2 * (d + j)) := by
          dsimp [q1]; rw [Memory.putData_ne _ (by omega), hv2]
        let q2 := q1.putData 5 (s.data (2 * (d + j)))
        have hq2P : q2.AllData P₂ := hq1P.putData 5 (hs₂ (2 * (d + j)))
        have b2 : Block.Eval (Memory.AllData P₂) (.op (.load 5 9)) q1 1 q2 := by
          have : q1.index 9 = 2 * d + 2 * j := hi9
          simpa [q2, this, hq1_v2] using
            Block.Eval.op_load q1 5 9 hq1P (by simpa [this, hq1_v2] using hq2P)
        let diffVal := s.data (2 * j) - s.data (2 * (d + j))
        let q3 := q2.putData 1 diffVal
        have hdiffP : P₂ diffVal := hsub _ _ (hs₁ (2 * j)) (hs₁ (2 * (d + j)))
        have hq3P : q3.AllData P₂ := hq2P.putData 1 hdiffP
        have b3 : Block.Eval (Memory.AllData P₂) (.op (.sub 1 1 5)) q2 1 q3 := by
          have hd1 : q2.data 1 = s.data (2 * j) := by
            dsimp [q2, q1]; rw [Memory.putData_ne _ (by decide), Memory.putData_same]
          have hd5 : q2.data 5 = s.data (2 * (d + j)) := by simp [q2]
          simpa [q3, diffVal, hd1, hd5] using
            Block.Eval.op_sub q2 1 1 5 hq2P (by simpa [hd1, hd5] using hq3P)
        let q4 := q3.putData (outOdd + 2 * j) diffVal
        have hq4P : q4.AllData P₂ := hq3P.putData _ hdiffP
        have b4 : Block.Eval (Memory.AllData P₂) (.op (.store 35 1)) q3 1 q4 := by
          have h35 : q3.index 35 = outOdd + 2 * j := hi35
          have hd1 : q3.data 1 = diffVal := by simp [q3]
          simpa [q4, h35, hd1] using
            Block.Eval.op_store q3 35 1 hq3P (by simpa [h35, hd1] using hq4P)
        let q5 := q4.putIndex 7 (2 * j + 1)
        let q6 := q5.putIndex 7 (2 * j + 2)
        let q7 := q6.putIndex 9 (2 * d + 2 * j + 1)
        let q8 := q7.putIndex 9 (2 * d + 2 * j + 2)
        let q9 := q8.putIndex 35 (outOdd + 2 * j + 1)
        let q10 := q9.putIndex 35 (outOdd + 2 * j + 2)
        have b5 : Block.Eval (Memory.AllData P₂) (.op (.incr 7 7)) q4 1 q5 := by
          have : q4.index 7 = 2 * j := hi7
          simpa [q5, this] using Block.Eval.op_incr q4 7 7 hq4P hq4P
        have b6 : Block.Eval (Memory.AllData P₂) (.op (.incr 7 7)) q5 1 q6 := by
          have : q5.index 7 = 2 * j + 1 := by simp [q5]
          simpa [q6, this] using Block.Eval.op_incr q5 7 7 hq4P hq4P
        have b7 : Block.Eval (Memory.AllData P₂) (.op (.incr 9 9)) q6 1 q7 := by
          have : q6.index 9 = 2 * d + 2 * j := by simp [q6, q5, q4, q3, q2, q1, hi9]
          simpa [q7, this] using Block.Eval.op_incr q6 9 9 hq4P hq4P
        have b8 : Block.Eval (Memory.AllData P₂) (.op (.incr 9 9)) q7 1 q8 := by
          have : q7.index 9 = 2 * d + 2 * j + 1 := by simp [q7]
          simpa [q8, this] using Block.Eval.op_incr q7 9 9 hq4P hq4P
        have b9 : Block.Eval (Memory.AllData P₂) (.op (.incr 35 35)) q8 1 q9 := by
          have : q8.index 35 = outOdd + 2 * j := by simp [q8, q7, q6, q5, q4, q3, q2, q1, hi35]
          simpa [q9, this] using Block.Eval.op_incr q8 35 35 hq4P hq4P
        have b10 : Block.Eval (Memory.AllData P₂) (.op (.incr 35 35)) q9 1 q10 := by
          have : q9.index 35 = outOdd + 2 * j + 1 := by simp [q9]
          simpa [q10, this] using Block.Eval.op_incr q9 35 35 hq4P hq4P
        have hbody : Block.Eval (Memory.AllData P₂)
            (Block.straight [.load 1 7, .load 5 9, .sub 1 1 5, .store 35 1,
              .incr 7 7, .incr 7 7, .incr 9 9, .incr 9 9, .incr 35 35, .incr 35 35]) m' 10 q10 :=
          eval_straight_cons_local b1 (eval_straight_cons_local b2 (eval_straight_cons_local b3
            (eval_straight_cons_local b4 (eval_straight_cons_local b5 (eval_straight_cons_local b6
              (eval_straight_cons_local b7 (eval_straight_cons_local b8
                (eval_straight_cons_local b9 (eval_straight_one_local b10)))))))))
        refine ⟨q10, 10, le_rfl, hbody, hq4P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, hi5]
        · rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide),
            Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide),
            Memory.putIndex_ne _ (by decide)]
          simp [q6]; omega
        · rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide),
            Memory.putIndex_ne _ (by decide)]
          simp [q8]; omega
        · rw [Memory.putIndex_ne _ (by decide)]; simp [q10]; omega
        · intro r hr5 hr7 hr9 hr35
          simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, hr5, hr7, hr9, hr35,
            hothI r hr5 hr7 hr9 hr35]
        · intro a ha
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt_a | rfl
          · dsimp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, Memory.putIndex]
            rw [Memory.putData_ne _ (by omega : outOdd + 2 * a ≠ outOdd + 2 * j),
              Memory.putData_ne _ (by dsimp [outOdd] at *; omega),
              Memory.putData_ne _ (by dsimp [outOdd] at *; omega),
              Memory.putData_ne _ (by dsimp [outOdd] at *; omega), hdiff a hlt_a]
          · dsimp [q10, q9, q8, q7, q6, q5, q4, diffVal, Memory.putIndex]
            simp only [Memory.putData_same]
        · intro idx
          dsimp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, Memory.putIndex]
          rw [Memory.putData_ne _ (by dsimp [outOdd] at *; omega),
            Memory.putData_ne _ (by omega), Memory.putData_ne _ (by omega),
            Memory.putData_ne _ (by omega), hevenD idx])
  exact ⟨t, 1 + (kp2 + (1 + kl)), by omega, ep1.seq (ep2.seq (ep3.seq hloop)),
    ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2, ht.2.2.2.2.2.1⟩

/-- Unpack an LCP primal solution `z = (u⁺, u⁻, μ)` from the even bank `data[2 * r]` (`0 ≤ r < N`)
into final primal-KKT output registers `data[0 .. d - 1] = u⁺ - u⁻` and `data[d .. d + m - 1] = μ`. -/
def unpackAVIKKTAndExport : Block :=
  .seq unpackAVIDiffLoop
  (.seq (Frame.addrDouble 39 45 5)
  (.seq (Frame.addrDouble 37 13 5)
  (.seq (.op (.addrCopy 35 41))
  (.seq (Frame.addrAdd 35 37 5)
  (.seq (Frame.copyStrided2 39 35 11 false)
    (Frame.exportOddToDirect 41 47))))))

theorem unpackAVIKKTAndExport_correct {P₁ P₂ : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (hweaken : ∀ x, P₁ x → P₂ x)
    (hsub : ∀ x y, P₁ x → P₁ y → P₂ (x - y))
    (s : Memory K) (hframe : QPFrameState A b G c P₁ s) :
    ∃ t k, k ≤ polyBound 60 1 (m + d) ∧
      Block.Eval (Memory.AllData P₂) unpackAVIKKTAndExport s k t ∧
      (∀ i < d, t.data i = s.data (2 * i) - s.data (2 * (d + i))) ∧
      (∀ k < m, t.data (d + k) = s.data (2 * (d + (d + k)))) := by
  let outOdd := (2 * (m * d + m + d * d + d) + 11) + 2 * (m * d + m + d * d + d) +
    2 * (d + (d + m)) + 20
  have hout_eq : s.index 41 = outOdd := hframe.idxOutOdd
  obtain ⟨m1, k1, hk1, e1, hdiff1, heven1, hoth1⟩ :=
    unpackAVIDiffLoop_correct (d := d) hweaken hsub s hframe.allData hframe.idxD
      (by rw [hout_eq]; dsimp [outOdd]; omega) (by rw [hout_eq]; dsimp [outOdd]; omega)
  rw [hout_eq] at hdiff1
  have hm1_45 : m1.index 45 = d + d :=
    (hoth1 45 (by decide) (by decide) (by decide) (by decide)).trans hframe.idx2D
  obtain ⟨m2, k2, hk2, e2, hd2, hi39_2, hoth2⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 45) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_45] at hk2 hi39_2
  have hm2_13 : m2.index 13 = d :=
    (hoth2 13 (by decide) (by decide)).trans
      ((hoth1 13 (by decide) (by decide) (by decide) (by decide)).trans hframe.idxD)
  obtain ⟨m3, k3, hk3, e3, hd3, hi37_3, hoth3⟩ :=
    Frame.addrDouble_correct (dst := 37) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_13] at hk3 hi37_3
  have hm3_41 : m3.index 41 = outOdd :=
    (hoth3 41 (by decide) (by decide)).trans
      ((hoth2 41 (by decide) (by decide)).trans
        ((hoth1 41 (by decide) (by decide) (by decide) (by decide)).trans hout_eq))
  obtain ⟨m3', e3', hd3', hi35_3', hoth3'⟩ := step_addrCopy 35 41 m3 e3.safe_end
  rw [hm3_41] at hi35_3'
  have hm3'_37 : m3'.index 37 = 2 * d := (hoth3' 37 (by decide)).trans hi37_3
  obtain ⟨m4, k4, hk4, e4, hd4, hi35_4, hoth4⟩ :=
    Frame.addrAdd_correct (dst := 35) (addend := 37) (tmp := 5)
      (by decide) (by decide) (by decide) m3' e3'.safe_end
  rw [hm3'_37] at hk4
  rw [hi35_3', hm3'_37] at hi35_4
  have hm4_39 : m4.index 39 = 2 * (d + d) := by
    rw [hoth4 39 (by decide) (by decide), hoth3' 39 (by decide), hoth3 39 (by decide) (by decide),
      hi39_2]
  have hm4_11 : m4.index 11 = m := by
    rw [hoth4 11 (by decide) (by decide), hoth3' 11 (by decide),
      hoth3 11 (by decide) (by decide), hoth2 11 (by decide) (by decide),
      hoth1 11 (by decide) (by decide) (by decide) (by decide), hframe.idxM]
  have hm4_data : m4.data = m1.data := by rw [hd4, hd3', hd3, hd2]
  obtain ⟨m5, k5, hk5, e5, hcp5, hrest5, hoth5⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 35) (countReg := 11) (negate := false)
      (by decide) (by decide) (by decide) m4
      (by rw [hm4_39, hi35_4]; dsimp [outOdd]; omega)
      (fun a _ => by rw [hm4_39]; omega)
      (fun a _ => by rw [hi35_4]; dsimp [outOdd]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e4.safe_end
  rw [hm4_11] at hk5
  rw [hm4_39] at hcp5
  rw [hi35_4, hm4_11] at hcp5 hrest5
  have hm5_41 : m5.index 41 = outOdd := by
    rw [hoth5 41 (by decide) (by decide) (by decide), hoth4 41 (by decide) (by decide),
      hoth3' 41 (by decide), hm3_41]
  have hm5_47 : m5.index 47 = d + m := by
    rw [hoth5 47 (by decide) (by decide) (by decide), hoth4 47 (by decide) (by decide),
      hoth3' 47 (by decide), hoth3 47 (by decide) (by decide), hoth2 47 (by decide) (by decide),
      hoth1 47 (by decide) (by decide) (by decide) (by decide), hframe.idxDM]
  obtain ⟨t, k6, hk6, e6, hexp⟩ :=
    Frame.exportOddToDirect_correct (srcOddReg := 41) (countReg := 47)
      (by decide) (by decide) m5 (by rw [hm5_47, hm5_41]; dsimp [outOdd]; omega) e5.safe_end
  rw [hm5_47] at hk6
  rw [hm5_41, hm5_47] at hexp
  refine ⟨t, k1 + (k2 + (k3 + (1 + (k4 + (k5 + k6))))), ?_,
    e1.seq (e2.seq (e3.seq (e3'.seq (e4.seq (e5.seq e6))))), ?_, ?_⟩
  · simp only [polyBound, pow_one]
    omega
  · intro i hi
    rw [hexp i (by omega), hrest5 (outOdd + 2 * i) (by dsimp [outOdd]; omega)
      (fun k _ => by omega), hm4_data, hdiff1 i hi]
  · intro k hk
    rw [hexp (d + k) (by omega)]
    have heq : outOdd + 2 * (d + k) = (outOdd + 2 * d) + 2 * k := by omega
    rw [heq, hcp5 k hk]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hm4_data]
    have hev : 2 * (d + d) + 2 * k = 2 * (d + (d + k)) := by omega
    rw [hev, heven1]

end FrameSetup

/-! ## Uniform Monotone AVI RAM Compiler (`compileAVIFromMonotoneLCP`) -/

section AVICompiler

def retAVI (pcTag0 pcTag1 : Nat) : Nat → Nat
  | 0 => pcTag0
  | _ + 1 => pcTag1

/-- Compile any uniform `OrderedFieldRAM.Program` solving Monotone LCP into a uniform
`OrderedFieldRAM.Program` solving Monotone Affine Variational Inequalities (`Corollary 6.2(1)`). -/
def compileAVIFromMonotoneLCP (pLCP : Program) : Program :=
  let preBlock := Block.seq initQPFrameBlock assembleAVIBlockLCP
  let pcCall := preBlock.size
  let subLen := (pLCP.map Call.width).sum
  let pcTag0 := pcCall + subLen
  let epi0Len := unpackAVIKKTAndExport.size + 1
  let pcTag1 := pcTag0 + epi0Len
  preBlock.compile 0 ++
    (Call.subroutine pLCP pcCall (retAVI pcTag0 pcTag1) ++
      (unpackAVIKKTAndExport.compile pcTag0 ++
        ([.halt 0] ++
          ((exportEvenVector 27 41).compile pcTag1 ++ [.halt 1]))))

theorem compileAVIFromMonotoneLCP_trace {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {P₁ P_call P₂ : K → Prop} {m d : Nat}
    (pLCP : Program)
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    (hP₁0 : P₁ 0) (hP₁neg : ∀ x, P₁ x → P₁ (-x))
    (hs₀ : (start [m, d] (qpInput A b G c)).memory.AllData P₁)
    (h1_call : ∀ x, P₁ x → P_call x)
    (hcall_2 : ∀ x, P_call x → P₂ x)
    (hsub_2 : ∀ x y, P_call x → P_call y → P₂ (x - y))
    {k_lcp : Nat} {trace_lcp : Fin (k_lcp + 1) → State K}
    (htrace : Trace pLCP
      (start [d + (d + m)] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))) k_lcp trace_lcp)
    (hbound_lcp : ∀ i, (trace_lcp i).memory.AllData P_call)
    (hout_lcp : MonotoneLCPOutput (aviBlockMatrix A G) (aviBlockVec c b)
      (trace_lcp (Fin.last k_lcp))) :
    ∃ (k_tot : Nat) (trace_tot : Fin (k_tot + 1) → State K),
      Trace (compileAVIFromMonotoneLCP pLCP) (start [m, d] (qpInput A b G c)) k_tot trace_tot ∧
      k_tot ≤ 2 * k_lcp + polyBound 2600 4 (m + d) ∧
      (∀ i, (trace_tot i).memory.AllData P₂) ∧
      AffineVIOutput A b G c (trace_tot (Fin.last k_tot)) := by
  let prog := compileAVIFromMonotoneLCP pLCP
  let preBlock := Block.seq initQPFrameBlock assembleAVIBlockLCP
  let pcCall := preBlock.size
  let subLen := (pLCP.map Call.width).sum
  let pcTag0 := pcCall + subLen
  let pcHalt0 := pcTag0 + unpackAVIKKTAndExport.size
  let pcTag1 := pcTag0 + (unpackAVIKKTAndExport.size + 1)
  let pcHalt1 := pcTag1 + (exportEvenVector 27 41).size
  let ret := retAVI pcTag0 pcTag1
  let N := d + (d + m)
  have hwhole : CodeAt prog 0
      (preBlock.compile 0 ++
        (Call.subroutine pLCP pcCall ret ++
          (unpackAVIKKTAndExport.compile pcTag0 ++
            ([.halt 0] ++
              ((exportEvenVector 27 41).compile pcTag1 ++ [.halt 1]))))) :=
    CodeAt.whole prog
  have hcode_pre : CodeAt prog 0 (preBlock.compile 0) := hwhole.left
  have hrem1 : CodeAt prog pcCall
      (Call.subroutine pLCP pcCall ret ++
        (unpackAVIKKTAndExport.compile pcTag0 ++
          ([.halt 0] ++
            ((exportEvenVector 27 41).compile pcTag1 ++ [.halt 1])))) := by
    simpa [pcCall] using hwhole.right
  have hcode_sub : CodeAt prog pcCall (Call.subroutine pLCP pcCall ret) := hrem1.left
  have hrem2 : CodeAt prog pcTag0
      (unpackAVIKKTAndExport.compile pcTag0 ++
        ([.halt 0] ++
          ((exportEvenVector 27 41).compile pcTag1 ++ [.halt 1]))) := by
    simpa [pcTag0, subLen] using hrem1.right
  have hcode_epi0 : CodeAt prog pcTag0 (unpackAVIKKTAndExport.compile pcTag0) := hrem2.left
  have hrem3 : CodeAt prog pcHalt0
      ([.halt 0] ++ ((exportEvenVector 27 41).compile pcTag1 ++ [.halt 1])) := by
    simpa [pcHalt0] using hrem2.right
  have hhalt0_at : prog[pcHalt0]? = some (.halt 0) := hrem3.left.head
  have hrem4 : CodeAt prog pcTag1 ((exportEvenVector 27 41).compile pcTag1 ++ [.halt 1]) := by
    simpa [pcTag1, pcHalt0, Nat.add_assoc] using hrem3.right
  have hcode_epi1 : CodeAt prog pcTag1 ((exportEvenVector 27 41).compile pcTag1) := hrem4.left
  have hhalt1_at : prog[pcHalt1]? = some (.halt 1) := by
    have hrem5 : CodeAt prog pcHalt1 [.halt 1] := by simpa [pcHalt1] using hrem4.right
    exact hrem5.head
  obtain ⟨t_init, k_init, hk_init, e_init, hfr_init, hev_init⟩ :=
    initQPFrameBlock_correct A b G c hP₁0 hs₀
  obtain ⟨t_pre, k_asm, hk_asm, e_asm, hfr_pre, hpack_pre⟩ :=
    assembleAVIBlockLCP_correct A b G c hP₁neg t_init hfr_init hev_init
  have hexec_pre : Execution prog (fun st => st.memory.AllData P₂)
      (start [m, d] (qpInput A b G c)) (k_init + k_asm) (t_pre.atPC pcCall) := by
    have h0 : (start [m, d] (qpInput A b G c)).memory.atPC 0 = start [m, d] (qpInput A b G c) := rfl
    have hc := (e_init.seq e_asm).compile_correct hcode_pre
    rw [h0, Nat.zero_add] at hc
    exact hc.weaken (fun _ h => fun j => hcall_2 _ (h1_call _ (h j)))
  let f := Call.oddFrame t_pre
  have hf_call : f.AllData P_call := fun j => h1_call _ (hfr_pre.allData (2 * j + 1))
  have hexec_virt : Execution pLCP
      (fun st => (fun d => ∀ j, P_call (d j)) (Call.pack st.memory f).data)
      (start [N] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))) k_lcp
      (trace_lcp (Fin.last k_lcp)) :=
    Execution.of_trace htrace (fun i => Call.pack_allData _ f (hbound_lcp i) hf_call)
  obtain ⟨l_sub, hl_sub, hexec_sub_raw⟩ :=
    Call.simulate_execution (good := fun d => ∀ j, P_call (d j)) hcode_sub hexec_virt
  have himg_start :
      Call.image f ret (Layout.addr pLCP Call.width pcCall)
        (start [N] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))) = t_pre.atPC pcCall := by
    change (Call.pack (start [N] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))).memory f).atPC
      (Layout.addr pLCP Call.width pcCall 0) = t_pre.atPC pcCall
    rw [Layout.addr_zero, hpack_pre]
  rw [himg_start] at hexec_sub_raw
  have hexec_sub : Execution prog (fun st => st.memory.AllData P₂)
      (t_pre.atPC pcCall) l_sub
      (Call.image f ret (Layout.addr pLCP Call.width pcCall) (trace_lcp (Fin.last k_lcp))) :=
    hexec_sub_raw.weaken (fun _ h => fun j => hcall_2 _ (h j))
  let s_end := trace_lcp (Fin.last k_lcp)
  let m_ret := Call.pack s_end.memory f
  have hm_ret_call : m_ret.AllData P_call :=
    Call.pack_allData s_end.memory f (hbound_lcp (Fin.last k_lcp)) hf_call
  have hfr_ret : QPFrameState A b G c P_call m_ret :=
    QPFrameState.preserve_scratch hfr_pre hm_ret_call
      (fun i hodd _ _ => by
        have : 2 * (i / 2) + 1 = i := by omega
        rw [← this]; simp [m_ret, f, Call.oddFrame])
      (fun r hodd _ _ _ _ _ _ _ _ _ => by
        have : 2 * (r / 2) + 1 = r := by omega
        rw [← this]; simp [m_ret, f, Call.oddFrame])
  let S := m + d + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS1_4 : S ^ 1 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have hS3_4 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  rcases hout_lcp with ⟨hout0, hsol⟩ | ⟨hout1, hcert⟩
  · have himg_end :
        Call.image f ret (Layout.addr pLCP Call.width pcCall) s_end = m_ret.atPC pcTag0 := by
      simp [Call.image, Call.position, s_end, hout0, ret, retAVI, m_ret]
    rw [himg_end] at hexec_sub
    obtain ⟨t_epi, k_epi, hk_epi, e_epi, hdiff_x, hcopy_mu⟩ :=
      unpackAVIKKTAndExport_correct hcall_2 hsub_2 m_ret hfr_ret
    have hexec_epi0 := e_epi.compile_correct hcode_epi0
    let st_final : State K := ⟨pcHalt0, t_epi.data, t_epi.index, some 0⟩
    have hexec_halt0 : Execution prog (fun st => st.memory.AllData P₂)
        (t_epi.atPC pcHalt0) 1 st_final :=
      Execution.halt_at hhalt0_at e_epi.safe_end e_epi.safe_end
    have hexec_all := ((hexec_pre.append hexec_sub).append hexec_epi0).append hexec_halt0
    obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
    refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
    · have hS4_pos : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
      change k_init ≤ 500 * S ^ 3 at hk_init
      change k_asm ≤ 1950 * S ^ 4 at hk_asm
      change k_epi ≤ 60 * S ^ 1 at hk_epi
      change (k_init + k_asm) + l_sub + k_epi + 1 ≤ 2 * k_lcp + 2600 * S ^ 4
      omega
    · rw [hend_tot]
      refine Or.inl ⟨rfl, ?_⟩
      have hkkt := avi_kkt_of_blockMonotoneLCP hsol
      have hx_eq : readVector st_final 0 d =
          unpackPos (readVector s_end 0 N) - unpackNeg (readVector s_end 0 N) := by
        funext i
        change t_epi.data (0 + i.val) = _
        rw [Nat.zero_add, hdiff_x i.val i.isLt]
        simp [m_ret, State.memory, readVector, unpackPos, unpackNeg]
      have hmu_eq : readVector st_final d m = unpackMul (readVector s_end 0 N) := by
        funext k
        change t_epi.data (d + k.val) = _
        rw [hcopy_mu k.val k.isLt]
        simp [m_ret, State.memory, readVector, unpackMul]
      rw [hx_eq, hmu_eq]
      exact hkkt
  · have himg_end :
        Call.image f ret (Layout.addr pLCP Call.width pcCall) s_end = m_ret.atPC pcTag1 := by
      simp [Call.image, Call.position, s_end, hout1, ret, retAVI, m_ret]
    rw [himg_end] at hexec_sub
    have hm_ret_2 : m_ret.AllData P₂ := fun j => hcall_2 _ (hm_ret_call j)
    obtain ⟨t_epi, k_epi, hk_epi, e_epi, hexp_u⟩ :=
      exportEvenVector_correct (countReg := 27) (outOddReg := 41)
        (by decide) (by decide) m_ret
        (by rw [hfr_ret.idxOutOdd]; omega)
        (by rw [hfr_ret.idxN, hfr_ret.idxOutOdd]; omega) hm_ret_2
    rw [hfr_ret.idxN] at hk_epi hexp_u
    have hexec_epi1 := e_epi.compile_correct hcode_epi1
    let st_final : State K := ⟨pcHalt1, t_epi.data, t_epi.index, some 1⟩
    have hexec_halt1 : Execution prog (fun st => st.memory.AllData P₂)
        (t_epi.atPC pcHalt1) 1 st_final :=
      Execution.halt_at hhalt1_at e_epi.safe_end e_epi.safe_end
    have hexec_all := ((hexec_pre.append hexec_sub).append hexec_epi1).append hexec_halt1
    obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
    refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
    · have hS4_pos : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
      have hk_epi' : k_epi ≤ 54 * S ^ 1 := by
        rw [pow_one]; dsimp [S]; omega
      change k_init ≤ 500 * S ^ 3 at hk_init
      change k_asm ≤ 1950 * S ^ 4 at hk_asm
      change (k_init + k_asm) + l_sub + k_epi + 1 ≤ 2 * k_lcp + 2600 * S ^ 4
      omega
    · rw [hend_tot]
      refine Or.inr ⟨rfl, ?_⟩
      have hu_eq : readVector st_final 0 N = readVector s_end 0 N := by
        funext r
        change t_epi.data (0 + r.val) = _
        rw [Nat.zero_add, hexp_u r.val r.isLt]
        simp [m_ret, State.memory, readVector]
      rwa [hu_eq]

/-- Uniform ordered-field specification for a concrete Monotone LCP `Program` `p` with step-bound
parameters `(c, e)`. -/
def OrderedFieldMonotoneLCPSolver (p : Program) (c e : Nat) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∀ (N : Nat), 0 < N → ∀ (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K),
      IsMonotoneMatrix M →
      ∃ (k : Nat) (t : Fin (k + 1) → State K),
        Trace p (start [N] (lcpInput M q)) k t ∧
        k ≤ polyBound c e N ∧
        MonotoneLCPOutput M q (t (Fin.last k))

/-- Uniform ordered-field specification for a concrete Monotone AVI `Program` `p` with step-bound
parameters `(c, e)`. -/
def OrderedFieldAffineVISolver (p : Program) (c e : Nat) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
        (G : Matrix (Fin d) (Fin d) K) (cVec : Fin d → K),
        IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State K),
          Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          AffineVIOutput A b G cVec (t (Fin.last k))

/-- **Uniform Ordered-Field RAM Compiler: Monotone LCP ⇒ Monotone AVI (`Corollary 6.2(1)`)**:
Any strongly polynomial uniform ordered-field RAM program solving Monotone LCP compiles to an
explicit strongly polynomial uniform ordered-field RAM program solving Monotone Affine Variational
Inequalities over every ordered field `K`. -/
theorem compileAVIFromMonotoneLCP_orderedField (pLCP : Program) (c e : Nat)
    (hp : OrderedFieldMonotoneLCPSolver pLCP c e) :
    OrderedFieldAffineVISolver (compileAVIFromMonotoneLCP pLCP)
      (2 * (c * 3 ^ e) + 2600) (max e 4) := by
  intro K _ _ _ m d hm hd A b G cVec hG
  have hN : 0 < d + (d + m) := by omega
  obtain ⟨k_lcp, trace_lcp, htr, hk_lcp, hout⟩ :=
    hp K (d + (d + m)) hN (aviBlockMatrix A G) (aviBlockVec cVec b) (aviBlockMatrix_isMonotone A hG)
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, _, hout_tot⟩ :=
    compileAVIFromMonotoneLCP_trace (P₁ := fun _ => True) (P_call := fun _ => True)
      (P₂ := fun _ => True) pLCP A b G cVec trivial (fun _ _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
      htr (fun _ _ => trivial) hout
  refine ⟨k_tot, trace_tot, htr_tot, ?_, hout_tot⟩
  have hN_poly : d + (d + m) ≤ polyBound 2 1 (m + d) := by
    simp only [polyBound, pow_one]; omega
  have hk1 : k_lcp ≤ polyBound (c * 3 ^ e) e (m + d) := by
    have hcomp := (polyBound_mono (c := c) (e := e) hN_poly).trans (polyBound_comp_le c e 2 1 (m + d))
    rw [Nat.mul_one] at hcomp
    exact hk_lcp.trans hcomp
  have hk2 : 2 * k_lcp ≤ polyBound (2 * (c * 3 ^ e)) e (m + d) := by
    simpa only [polyBound, Nat.mul_assoc] using Nat.mul_le_mul_left 2 hk1
  exact hk_tot.trans ((Nat.add_le_add_right hk2 _).trans
    (polyBound_add_le (2 * (c * 3 ^ e)) e 2600 4 (m + d)))

theorem stronglyPolynomialOrderedFieldAffineVI_of_monotoneLCP
    (h : StronglyPolynomialOrderedFieldMonotoneLCP) :
    StronglyPolynomialOrderedFieldAffineVI := by
  obtain ⟨pLCP, c, e, hp⟩ := h
  exact ⟨compileAVIFromMonotoneLCP pLCP, 2 * (c * 3 ^ e) + 2600, max e 4,
    compileAVIFromMonotoneLCP_orderedField pLCP c e hp⟩

/-- **Uniform Real RAM Compiler: Real Monotone LCP ⇒ Real Monotone AVI (`Corollary 6.2(1)`)**. -/
theorem stronglyPolynomialRealAffineVI_of_monotoneLCP
    (h : StronglyPolynomialRealMonotoneLCP) :
    StronglyPolynomialRealAffineVI := by
  obtain ⟨pLCP, c, e, hp⟩ := h
  refine ⟨compileAVIFromMonotoneLCP pLCP, 2 * (c * 3 ^ e) + 2600, max e 4, ?_⟩
  intro m d hm hd A b G cVec hG
  have hN : 0 < d + (d + m) := by omega
  obtain ⟨k_lcp, trace_lcp, htr, hk_lcp, hout⟩ :=
    hp (d + (d + m)) hN (aviBlockMatrix A G) (aviBlockVec cVec b) (aviBlockMatrix_isMonotone A hG)
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, _, hout_tot⟩ :=
    compileAVIFromMonotoneLCP_trace (P₁ := fun _ => True) (P_call := fun _ => True)
      (P₂ := fun _ => True) pLCP A b G cVec trivial (fun _ _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
      htr (fun _ _ => trivial) hout
  refine ⟨k_tot, trace_tot, htr_tot, ?_, hout_tot⟩
  have hN_poly : d + (d + m) ≤ polyBound 2 1 (m + d) := by
    simp only [polyBound, pow_one]; omega
  have hk1 : k_lcp ≤ polyBound (c * 3 ^ e) e (m + d) := by
    have hcomp := (polyBound_mono (c := c) (e := e) hN_poly).trans (polyBound_comp_le c e 2 1 (m + d))
    rw [Nat.mul_one] at hcomp
    exact hk_lcp.trans hcomp
  have hk2 : 2 * k_lcp ≤ polyBound (2 * (c * 3 ^ e)) e (m + d) := by
    simpa only [polyBound, Nat.mul_assoc] using Nat.mul_le_mul_left 2 hk1
  exact hk_tot.trans ((Nat.add_le_add_right hk2 _).trans
    (polyBound_add_le (2 * (c * 3 ^ e)) e 2600 4 (m + d)))

/-- **Uniform Rational RAM Compiler with Polynomial Intermediate Bit-Size Bounds:
Rational Monotone LCP ⇒ Rational Monotone AVI (`Corollary 6.2(1)` over `ℚ`)**. -/
theorem compileAVIFromMonotoneLCP_rational (pLCP : Program) (c e bC bE : Nat)
    (hp : ∀ (N : Nat), 0 < N → ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
      IsMonotoneMatrix M →
      ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
        Trace pLCP (start [N] (lcpInput M q)) k t ∧
        k ≤ polyBound c e N ∧
        (∀ i, scalarBound (polyBound bC bE (totalBits (lcpInput M q))) (t i)) ∧
        MonotoneLCPOutput M q (t (Fin.last k))) :
    ∃ (outBC outBE : Nat),
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
          (G : Matrix (Fin d) (Fin d) ℚ) (cVec : Fin d → ℚ),
          IsMonotoneMatrix G →
          ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
            Trace (compileAVIFromMonotoneLCP pLCP) (start [m, d] (qpInput A b G cVec)) k t ∧
            k ≤ polyBound (2 * (c * 3 ^ e) + 2600) (max e 4) (m + d) ∧
            (∀ i, scalarBound (polyBound outBC outBE (totalBits (qpInput A b G cVec))) (t i)) ∧
            AffineVIOutput A b G cVec (t (Fin.last k)) := by
  let callBC := bC * 25 ^ bE + 4
  let callBE := max (bE * 3) 1
  let outBC := 7 * (callBC + 1)
  let outBE := callBE
  refine ⟨outBC, outBE, ?_⟩
  intro m d hm hd A b G cVec hG
  let T := totalBits (qpInput A b G cVec)
  let B_call := polyBound callBC callBE T
  let B_out := polyBound outBC outBE T
  have hN : 0 < d + (d + m) := by omega
  obtain ⟨k_lcp, trace_lcp, htr, hk_lcp, hbits_lcp, hout⟩ :=
    hp (d + (d + m)) hN (aviBlockMatrix A G) (aviBlockVec cVec b) (aviBlockMatrix_isMonotone A hG)
  have hT_lcp :
      polyBound bC bE (totalBits (lcpInput (aviBlockMatrix A G) (aviBlockVec cVec b))) ≤ B_call := by
    have h1 := (polyBound_mono (c := bC) (e := bE) (totalBits_aviBlockLCP_le hm hd A b G cVec)).trans
      (polyBound_comp_le bC bE 24 3 T)
    have h2 := polyBound_add_le (bC * 25 ^ bE) (bE * 3) 4 1 T
    exact h1.trans ((Nat.le_add_right _ _).trans h2)
  have hT3_le : T + 3 ≤ B_call := by
    have h4 : T + 3 ≤ polyBound 4 1 T := by simp only [polyBound, pow_one]; omega
    have h2 := polyBound_add_le (bC * 25 ^ bE) (bE * 3) 4 1 T
    exact h4.trans ((Nat.le_add_left _ _).trans h2)
  have hBcall_out : 4 * B_call + 3 ≤ B_out := by
    have h7 : 4 * B_call + 3 ≤ polyBound 7 1 B_call := by simp only [polyBound, pow_one]; omega
    have hc := polyBound_comp_le 7 1 callBC callBE T
    simp only [pow_one, Nat.one_mul] at hc
    exact h7.trans hc
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, hbits_tot, hout_tot⟩ :=
    compileAVIFromMonotoneLCP_trace
      (P₁ := fun q => ratBits q ≤ T + 3)
      (P_call := fun q => ratBits q ≤ B_call)
      (P₂ := fun q => ratBits q ≤ B_out)
      pLCP A b G cVec
      (by simp [ratBits_zero])
      (fun x hx => by simpa [ratBits_neg] using hx)
      (start_allData_ratBits (by omega : 3 ≤ T + 3) (Nat.le_add_right T 3))
      (fun _ hx => hx.trans hT3_le)
      (fun _ hx => hx.trans (by omega : B_call ≤ B_out))
      (fun x y hx hy => (ratBits_sub_le x y).trans (by omega))
      htr
      (fun i j => (hbits_lcp i j).trans hT_lcp)
      hout
  refine ⟨k_tot, trace_tot, htr_tot, ?_, hbits_tot, hout_tot⟩
  have hN_poly : d + (d + m) ≤ polyBound 2 1 (m + d) := by
    simp only [polyBound, pow_one]; omega
  have hk1 : k_lcp ≤ polyBound (c * 3 ^ e) e (m + d) := by
    have hcomp := (polyBound_mono (c := c) (e := e) hN_poly).trans (polyBound_comp_le c e 2 1 (m + d))
    rw [Nat.mul_one] at hcomp
    exact hk_lcp.trans hcomp
  have hk2 : 2 * k_lcp ≤ polyBound (2 * (c * 3 ^ e)) e (m + d) := by
    simpa only [polyBound, Nat.mul_assoc] using Nat.mul_le_mul_left 2 hk1
  exact hk_tot.trans ((Nat.add_le_add_right hk2 _).trans
    (polyBound_add_le (2 * (c * 3 ^ e)) e 2600 4 (m + d)))

theorem stronglyPolynomialRationalAffineVI_of_monotoneLCP
    (h : StronglyPolynomialRationalMonotoneLCP) :
    StronglyPolynomialRationalAffineVI := by
  obtain ⟨pLCP, c, e, bC, bE, hp⟩ := h
  obtain ⟨outBC, outBE, hout⟩ := compileAVIFromMonotoneLCP_rational pLCP c e bC bE hp
  exact ⟨compileAVIFromMonotoneLCP pLCP, 2 * (c * 3 ^ e) + 2600, max e 4, outBC, outBE, hout⟩

end AVICompiler

end TruthMines.StronglyPolynomialConvexOptimization
