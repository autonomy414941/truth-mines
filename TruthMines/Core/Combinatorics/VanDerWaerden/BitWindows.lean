module

public import Init
public meta import Lean.Elab.Term

/-!
# Packed Bit-Word Stride Gathering and Cyclic Window Verification

Pure-kernel (`Init`-only) bitmask primitives and compile-time residue-table builders shared across
multicolour van der Waerden lower-bound constructions:

* `low`, `bit_low`, `gatherStride`, `bit_gatherStride`: dyadic mask generation and logarithmic-pass
  bit gathering at arithmetic stride `a + 1`.
* `allBelow`, `allBelow_spec`, `allBelow_succ`: kernel-reducible bounded universal Boolean checks.
* `stepHits`, `stepHits_spec`, `unique_of_disjoint`, `check`, `Windows`, `check_sound`: parallel
  cyclic-window coverage, residue disjointness, and generator-dilation verification on packed words.
* `stretch`, `bit_stretch`, `seen`, `bit_seen`: repeated period doubling and two-end dyadic window
  coverage masks for multi-prime product checks.
* `residueRow`, `table`, `rows`, `binaryRows`: compile-time coset bitmask builders and binary
  complement row constructors.
-/

namespace TruthMines.Core.Combinatorics.VanDerWaerden

/-- Pack the coset `u^(c + j * h) mod p` into a natural-number bitmask in 512-bit chunks. -/
public meta def residueRow (p h c : Nat) (u : Nat := 2) : Nat := Id.run do
  let mut chunks := Array.replicate ((p + 511) / 512) (0 : Nat)
  let mut x := u ^ c % p
  let step := u ^ h
  for _ in [:(p - 1) / h] do
    let j := x / 512
    let v := chunks[j]!
    chunks := chunks.set! j (v ||| (1 <<< (x % 512)))
    x := x * step % p
  let mut w := 0
  for v in chunks.reverse do
    w := (w <<< 512) ||| v
  return w

/-- Elaborate all `h` coset bitmasks `[residueRow p h 0 u, ..., residueRow p h (h - 1) u]`. -/
public meta def table (p h u : Nat) : Lean.Expr :=
  Lean.toExpr ((List.range h).map fun c => residueRow p h c u)

@[expose] public section

/-- Bitmask `2^n - 1` with bits `0, ..., n - 1` set. -/
def low (n : Nat) : Nat := (1 <<< n) - 1

theorem bit_low (n i : Nat) : (low n).testBit i = decide (i < n) := by
  rw [low, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

/-- Repeatedly doubled dyadic stripe mask used by `gatherStride`. -/
def stripes (s : Nat) : Nat → Nat
  | 0 => low (2 ^ s) <<< (2 ^ s)
  | r + 1 =>
    let w := stripes s r
    w ||| (w <<< (2 ^ (s + 1 + r)))

private theorem bit_stripes (s r i : Nat) :
    (stripes s r).testBit i = (decide (i < 2 ^ (s + 1 + r)) && i.testBit s) := by
  induction r generalizing i with
  | zero =>
    rw [stripes, Nat.testBit_shiftLeft, bit_low, Nat.add_zero, Nat.pow_succ]
    by_cases h : i < 2 ^ s
    · simp [Nat.testBit_lt_two_pow h, Nat.not_le_of_lt h]
    by_cases hi : i < 2 ^ s * 2
    · have hbit := Nat.testBit_two_pow_add_eq (i - 2 ^ s) s
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt h),
        Nat.testBit_lt_two_pow (by omega : i - 2 ^ s < 2 ^ s)] at hbit
      simp [hi, hbit, Nat.le_of_not_gt h, show i - 2 ^ s < 2 ^ s by omega]
    · simp [hi, show ¬ i - 2 ^ s < 2 ^ s by omega]
  | succ r ih =>
    rw [stripes, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, ← Nat.add_assoc,
      Nat.pow_succ _ (s + 1 + r)]
    by_cases h : i < 2 ^ (s + 1 + r)
    · simp [h, Nat.not_le_of_lt h, show i < 2 ^ (s + 1 + r) * 2 by omega]
    · have hbit := Nat.testBit_two_pow_add_gt (by omega : s < s + 1 + r) (i - 2 ^ (s + 1 + r))
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at hbit
      simp [h, Nat.le_of_not_gt h, ← hbit,
        show i - 2 ^ (s + 1 + r) < 2 ^ (s + 1 + r) ↔ i < 2 ^ (s + 1 + r) * 2 by omega]

/-- Collect bits at stride `a + 1`, using masks extending to `2^(n + r)`. -/
def gatherStride (w a : Nat) : Nat → Nat → Nat
  | 0, _ => w
  | n + 1, r =>
    let v := gatherStride w a n (r + 1)
    v ^^^ ((v ^^^ (v >>> (a * 2 ^ n))) &&& stripes n r)

private theorem bit_gather_aux (w a n r i : Nat) (hi : i + a * 2 ^ n < 2 ^ (n + r)) :
    (gatherStride w a n r).testBit i = w.testBit (i + a * (i % 2 ^ n)) := by
  induction n generalizing r i with
  | zero => simp [gatherStride, Nat.mod_one]
  | succ n ih =>
    rw [gatherStride, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_shiftRight, bit_stripes, decide_eq_true (by omega : i < 2 ^ (n + 1 + r))]
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_add]
    rw [Nat.pow_succ _ n, ← Nat.mul_assoc, show n + 1 + r = n + (r + 1) by omega] at hi
    rw [ih (r + 1) i (by omega), ih (r + 1) (a * 2 ^ n + i) (by omega),
      Nat.mul_add_mod_self_right]
    rw [Nat.testBit_eq_decide_div_mod_eq (x := i) (i := n)]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ n) with h | h
    · simp [h]
    · simp only [h, Nat.mul_one]
      rw [show a * 2 ^ n + i + a * (i % 2 ^ n) = i + (a * (i % 2 ^ n) + a * 2 ^ n) by omega]
      simp

theorem bit_gatherStride (w a n r i : Nat) (hi : i < 2 ^ n) (hr : a < 2 ^ r) :
    (gatherStride w a n r).testBit i = w.testBit ((a + 1) * i) := by
  have bound := Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul, Nat.mul_comm (2 ^ r), ← Nat.pow_add] at bound
  rw [bit_gather_aux w a n r i (by omega), Nat.mod_eq_of_lt hi, Nat.succ_mul, Nat.add_comm]

/-- Kernel-reducible conjunction of `f 0, ..., f (n - 1)`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

theorem allBelow_spec {f : Nat → Bool} {n i : Nat}
    (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.2
    · exact ih h.1 lt

/-- Stepwise unrolling lemma for proving `allBelow f count = true` chunk by chunk so the kernel
can release intermediate bit strings. -/
theorem allBelow_succ {f : Nat → Bool} {n : Nat}
    (h : f n = true) (prev : allBelow f n = true) :
    allBelow f (n + 1) = true := by
  rw [allBelow, h, prev, Bool.and_true]

/-- Repeat the low `p` bits of `v` in `n` adjacent blocks. -/
def copies (p v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (v &&& low p) ||| (copies p v n <<< p)

theorem bit_copies {p i n : Nat} (v : Nat) (hi : i < n * p) :
    (copies p v n).testBit i = v.testBit (i % p) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [copies, Nat.testBit_or, Nat.testBit_and, bit_low, Nat.testBit_shiftLeft]
    by_cases h : i < p
    · simp [h, Nat.not_le_of_lt h, Nat.mod_eq_of_lt h]
    · rw [Nat.succ_mul] at hi
      simp only [decide_eq_false h, Bool.and_false, Bool.false_or,
        decide_eq_true (Nat.le_of_not_gt h), Bool.true_and]
      rw [ih (by omega), ← Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)]

/-- Two adjacent copies of the low `p` bits of `v`. -/
def twice (p v : Nat) := copies p v 2

theorem bit_twice {p i : Nat} (v : Nat) (hi : i < 2 * p) :
    (twice p v).testBit i = v.testBit (i % p) :=
  bit_copies v hi

/-- Pull a packed residue set modulo `p` back along multiplication by `g`. -/
def pullback (p g n v : Nat) :=
  gatherStride (copies p v g) (g - 1) n ((g - 1).log2 + 1)

theorem bit_pullback {p g n i : Nat} (v : Nat) (hg : 0 < g) (hi : i < p) (hn : p ≤ 2 ^ n) :
    (pullback p g n v).testBit i = v.testBit ((g * i) % p) := by
  rw [pullback, bit_gatherStride _ _ _ _ _ (by omega) Nat.lt_log2_self,
    Nat.sub_add_cancel hg, bit_copies _ (Nat.mul_lt_mul_of_pos_left hi hg)]

/-- Bitmask of starting points `x < p` that hit row `f i` at some offset `(x + i * d) % p`
for `i < k`. -/
def stepHits (p d : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => stepHits p d f k ||| (twice p (f k) >>> ((k * d) % p))

theorem stepHits_spec {p d k x : Nat} {f : Nat → Nat} (hx : x < p)
    (h : (stepHits p d f k).testBit x = true) :
    ∃ i < k, (f i).testBit ((x + i * d) % p) = true := by
  induction k with
  | zero => simp [stepHits] at h
  | succ k ih =>
    have lt := Nat.mod_lt (k * d) (by omega : 0 < p)
    rw [stepHits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight,
      bit_twice _ (by omega : (k * d) % p + x < 2 * p), Nat.add_comm _ x, Nat.add_mod_mod] at h
    rcases h with h | h
    · obtain ⟨i, hi, hit⟩ := ih h
      exact ⟨i, by omega, hit⟩
    · exact ⟨k, Nat.lt_succ_self k, h⟩

/-- Unit-stride window hit mask (`stepHits p 1 f`). -/
def hits (p : Nat) (f : Nat → Nat) := stepHits p 1 f

/-- Pairwise bitmask disjointness `w c &&& w j == 0` for `j < c < h` implies label uniqueness at
every bit position. -/
theorem unique_of_disjoint {w : Nat → Nat} {h : Nat}
    (rows : ∀ c < h, allBelow (fun j => (w c &&& w j) == 0) c = true) :
    ∀ c < h, ∀ j < h, ∀ x, (w c).testBit x → (w j).testBit x → c = j := by
  have disjoint (c j x : Nat) (hc : c < h) (hj : j < c)
      (u : (w c).testBit x) (v : (w j).testBit x) : False := by
    have e := allBelow_spec (rows c hc) hj
    rw [beq_iff_eq] at e
    have e' := congrArg (fun a : Nat => a.testBit x) e
    simp [u, v] at e'
  intro c hc j hj x u v
  rcases Nat.lt_trichotomy c j with lt | eq | gt
  · exact (disjoint j c x hj lt v u).elim
  · exact eq
  · exact (disjoint c j x hc gt u v).elim

/-- Kernel-reducible verification of unused residue zero, pairwise row disjointness, dilation by
generator `g`, and parallel cyclic-window coverage across `b` slopes. -/
def check (p h b n : Nat) (w : Nat → Nat) (k : Nat := 17) (g : Nat := 2) : Bool :=
  decide (0 < g) && allBelow (fun c =>
    (!(w c).testBit 0 &&
      allBelow (fun j => (w c &&& w j) == 0) c) &&
    ((pullback p g n (w ((c + 1) % h)) &&& low p) == w c) &&
    allBelow (fun t =>
      (hits p (fun i => w ((c + i * t) % h)) k &&& low p) == low p) b) h

/-- Packed cyclic-window certificate properties on `h` residue rows modulo `p`. -/
structure Windows (p h b : Nat) (w : Nat → Nat) (k : Nat := 17) (g : Nat := 2) : Prop where
  unused : ∀ c < h, (w c).testBit 0 = false
  unique : ∀ c < h, ∀ j < h, ∀ x, (w c).testBit x → (w j).testBit x → c = j
  dilate : ∀ c < h, ∀ x < p, (w c).testBit x → (w ((c + 1) % h)).testBit ((g * x) % p)
  cover : ∀ c < h, ∀ t < b, ∀ x < p, ∃ i < k, (w ((c + i * t) % h)).testBit ((x + i) % p)

theorem check_sound {p h b n k g : Nat} {w : Nat → Nat} (hn : p ≤ 2 ^ n)
    (ok : check p h b n w k g = true) : Windows p h b w k g := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hg, ok⟩ := ok
  have row := fun c (hc : c < h) => allBelow_spec ok hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at row
  refine ⟨fun c hc => (row c hc).1.1.1,
    unique_of_disjoint (fun c hc => (row c hc).1.1.2), ?_, ?_⟩
  · intro c hc x hx u
    have e := congrArg (fun a : Nat => a.testBit x) (row c hc).1.2
    simpa only [Nat.testBit_and, bit_pullback _ hg hx hn, bit_low, decide_eq_true hx,
      Bool.and_true, u] using e
  · intro c hc t ht x hx
    suffices e : (hits p (fun i => w ((c + i * t) % h)) k).testBit x = true by
      simpa only [Nat.mul_one] using stepHits_spec hx e
    have hit := allBelow_spec (row c hc).2 ht
    rw [beq_iff_eq] at hit
    have e := congrArg (fun a : Nat => a.testBit x) hit
    simpa only [Nat.testBit_and, bit_low, decide_eq_true hx, Bool.and_true] using e

/-- Double a bit string repeatedly `n` times starting from its low `p` bits. -/
def stretch (p w : Nat) : Nat → Nat
  | 0 => w &&& low p
  | n + 1 =>
    let v := stretch p w n
    v ||| (v <<< (p * 2 ^ n))

theorem bit_stretch {p w n i : Nat} (h : (stretch p w n).testBit i) :
    w.testBit (i % p) := by
  induction n generalizing i with
  | zero =>
    simp only [stretch, Nat.testBit_and, bit_low, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Nat.mod_eq_of_lt h.2]
    exact h.1
  | succ n ih =>
    rw [stretch, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with hit | ⟨le, hit⟩
    · exact ih hit
    · have e := Nat.add_mul_mod_self_left (i - p * 2 ^ n) p (2 ^ n)
      rw [Nat.sub_add_cancel le] at e
      rw [e]
      exact ih hit

/-- Mask of starting positions that see a set bit within `2^n` consecutive terms. -/
def spread (w : Nat) : Nat → Nat
  | 0 => w
  | n + 1 =>
    let v := spread w n
    v ||| (v >>> (2 ^ n))

private theorem bit_spread {w n x : Nat} (h : (spread w n).testBit x) :
    ∃ i < 2 ^ n, w.testBit (x + i) := by
  induction n generalizing x with
  | zero => exact ⟨0, by decide, h⟩
  | succ n ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rw [Nat.pow_succ]
    rcases h with h | h
    · obtain ⟨i, hi, bit⟩ := ih h
      exact ⟨i, by omega, bit⟩
    · obtain ⟨i, hi, bit⟩ := ih h
      exact ⟨2 ^ n + i, by omega, by rwa [show x + (2 ^ n + i) = 2 ^ n + x + i by omega]⟩

/-- Cover a window of length `k` by overlapping dyadic windows of length `2^(log₂ k)` at each
end. -/
def seen (k w : Nat) : Nat :=
  let v := spread w k.log2
  v ||| (v >>> (k - 2 ^ k.log2))

theorem bit_seen {k w x : Nat} (hk : 0 < k) (h : (seen k w).testBit x) :
    ∃ i < k, w.testBit (x + i) := by
  have le := Nat.log2_self_le (by omega : k ≠ 0)
  simp only [seen, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
  rcases h with h | h
  · obtain ⟨i, hi, bit⟩ := bit_spread h
    exact ⟨i, by omega, bit⟩
  · obtain ⟨i, hi, bit⟩ := bit_spread h
    exact ⟨k - 2 ^ k.log2 + i, by omega,
      by rwa [show x + (k - 2 ^ k.log2 + i) = k - 2 ^ k.log2 + x + i by omega]⟩

/-- Index into a list of packed row masks with `0` default out of range. -/
def rows (l : List Nat) (c : Nat) : Nat := l[c]?.getD 0

/-- Two-row quadratic-residue bitmask family recovering the nonsquare row by complementing away
from residue zero (`low p - 1`). -/
def binaryRows (p squares c : Nat) : Nat :=
  if c = 0 then squares else squares ^^^ (low p - 1)

end

end TruthMines.Core.Combinatorics.VanDerWaerden
