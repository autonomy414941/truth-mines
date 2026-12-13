module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Ring

/-!
# Balanced Binary Lookup Trees and Bitmask Graph Primitives

Provides pure-kernel `O(depth)` lookup trees `PTree α` (using native `Nat.div` / `Nat.mod`
primitives for `decide +kernel`) together with finite simple graph bitmask encodings on `Fin r`
(`r ≤ 8`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EdgeInducibility55

/-- Balanced LSB-indexed binary tree for `O(depth)` pure-kernel lookup and `O(2^depth)`
full-table verification without linear list indexing. -/
inductive PTree (α : Type) where
  | leaf (val : α)
  | node (left right : PTree α)
  deriving DecidableEq, Repr

/-- `O(depth)` LSB-radix lookup in a `PTree`. -/
def PTree.lookup {α : Type} (default : α) : PTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx =>
    if idx % 2 == 0 then l.lookup default (idx / 2)
    else r.lookup default (idx / 2)

/-- Linear-pass verifier checking `p (offset + k * stride) (t.lookup default k) = true`
for all `0 ≤ k < 2 ^ d`. -/
def PTree.checkBounded {α : Type} (p : Nat → α → Bool) :
    Nat → PTree α → Nat → Nat → Bool
  | 0, .leaf v, offset, _ => p offset v
  | d + 1, .node l r, offset, stride =>
    PTree.checkBounded p d l offset (stride * 2) &&
    PTree.checkBounded p d r (offset + stride) (stride * 2)
  | _, _, _, _ => false

theorem PTree.checkBounded_sound {α : Type} (default : α) (p : Nat → α → Bool) :
    ∀ (d : Nat) (t : PTree α) (offset stride k : Nat),
      k < 2 ^ d →
      PTree.checkBounded p d t offset stride = true →
      p (offset + k * stride) (t.lookup default k) = true
  | 0, .leaf v, offset, _, k, hk, hchk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [PTree.lookup, PTree.checkBounded] using hchk
  | 0, .node _ _, _, _, _, _, hchk => by
    simp [PTree.checkBounded] at hchk
  | _ + 1, .leaf _, _, _, _, _, hchk => by
    simp [PTree.checkBounded] at hchk
  | d + 1, .node l r, offset, stride, k, hk, hchk => by
    simp only [PTree.checkBounded, Bool.and_eq_true] at hchk
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hk2 : k / 2 < 2 ^ d := by omega
    unfold PTree.lookup
    set q := k / 2
    by_cases hmod : k % 2 = 0
    · have hbeq : (k % 2 == 0) = true := beq_iff_eq.mpr hmod
      rw [hbeq]; dsimp
      have hk_eq : k = 2 * q := by omega
      have heq : offset + k * stride = offset + q * (stride * 2) := by
        rw [hk_eq]; ring
      rw [heq]
      exact PTree.checkBounded_sound default p d l offset (stride * 2) q hk2 hchk.1
    · have hbeq : (k % 2 == 0) = false := beq_false_of_ne hmod
      rw [hbeq]; dsimp
      have hk_eq : k = 2 * q + 1 := by omega
      have heq : offset + k * stride = (offset + stride) + q * (stride * 2) := by
        rw [hk_eq]; ring
      rw [heq]
      exact PTree.checkBounded_sound default p d r (offset + stride) (stride * 2) q hk2 hchk.2

/-- Corollary at root `(offset = 0, stride = 1)`: if `k < n ≤ 2 ^ d` and `checkBounded` holds
for `(fun idx val => !(idx < n) || q idx val)`, then `q k (t.lookup default k) = true`. -/
theorem PTree.checkRange_sound {α : Type} (default : α) (q : Nat → α → Bool)
    (d n : Nat) (t : PTree α)
    (hchk : PTree.checkBounded (fun idx val => !(decide (idx < n)) || q idx val) d t 0 1 = true)
    {k : Nat} (hkn : k < n) (hnd : n ≤ 2 ^ d) :
    q k (t.lookup default k) = true := by
  have hkd : k < 2 ^ d := Nat.lt_of_lt_of_le hkn hnd
  have h := PTree.checkBounded_sound default
    (fun idx val => !(decide (idx < n)) || q idx val) d t 0 1 k hkd hchk
  simp only [Nat.zero_add, Nat.mul_one, hkn, decide_true, Bool.not_true, Bool.false_or] at h
  exact h

/-- Upper-triangle bit index `j * (j - 1) / 2 + i` for `0 ≤ i < j`. -/
def pairBitIdx (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  b * (b - 1) / 2 + a

theorem pairBitIdx_symm (i j : Nat) : pairBitIdx i j = pairBitIdx j i := by
  unfold pairBitIdx
  rw [Nat.min_comm, Nat.max_comm]

theorem pairBitIdx_of_lt {i j : Nat} (hij : i < j) :
    pairBitIdx i j = j * (j - 1) / 2 + i := by
  unfold pairBitIdx
  rw [Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij)]

theorem pairBitIdx_lt {r i j : Nat} (hi : i < r) (hj : j < r) (hne : i ≠ j) :
    pairBitIdx i j < r * (r - 1) / 2 := by
  wlog hlt : i < j generalizing i j
  · have hji : j < i := by omega
    rw [pairBitIdx_symm]
    exact this hj hi (Ne.symm hne) hji
  rw [pairBitIdx_of_lt hlt]
  have hle : j ≤ r - 1 := by omega
  have h1 : j + 1 ≤ r := by omega
  have h3 : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
    cases j with
    | zero => omega
    | succ j' =>
      simp only [Nat.succ_sub_one]
      have hid : (j' + 1) * j' + (j' + 1) * 2 = (j' + 1 + 1) * (j' + 1) := by ring
      have hpos : 0 < 2 := by decide
      rw [← Nat.add_mul_div_right _ _ hpos, hid]
  have hmono : j * (j - 1) / 2 + j ≤ r * (r - 1) / 2 := by
    rw [h3]
    exact Nat.div_le_div_right (Nat.mul_le_mul h1 hle)
  omega

/-- Test bit `idx` of a natural number mask using native `Nat.div` and `Nat.mod`. -/
def maskHasBit (m idx : Nat) : Bool :=
  (m / 2 ^ idx) % 2 == 1

/-- Adjacency predicate of a bitmask `m` on vertices `i, j : Nat`. -/
def maskAdj (m i j : Nat) : Bool :=
  !(i == j) && maskHasBit m (pairBitIdx i j)

theorem maskAdj_symm (m i j : Nat) : maskAdj m i j = maskAdj m j i := by
  unfold maskAdj
  rw [pairBitIdx_symm i j]
  by_cases h : i = j
  · subst h; rfl
  · have hij : (i == j) = false := beq_false_of_ne h
    have hji : (j == i) = false := beq_false_of_ne (Ne.symm h)
    rw [hij, hji]

theorem maskAdj_irrefl (m i : Nat) : maskAdj m i i = false := by
  unfold maskAdj
  simp

/-- Simple graph on `Fin r` decoded from an `r * (r - 1) / 2`-bit natural number mask `m`. -/
def maskGraph (r m : Nat) : SimpleGraph (Fin r) where
  Adj u v := maskAdj m u.val v.val = true
  symm := ⟨fun u v h => by rw [maskAdj_symm m v.val u.val]; exact h⟩
  loopless := ⟨fun u h => by rw [maskAdj_irrefl] at h; exact Bool.false_ne_true h⟩

/-- Complement of an `r`-vertex mask `m < 2 ^ B` (`B = r * (r - 1) / 2`): `(2 ^ B - 1) - m`. -/
def complementMask (r m : Nat) : Nat :=
  (2 ^ (r * (r - 1) / 2) - 1) - m

theorem maskHasBit_sub_ones :
    ∀ (B : Nat) {m idx : Nat}, m < 2 ^ B → idx < B →
      maskHasBit ((2 ^ B - 1) - m) idx = !(maskHasBit m idx)
  | 0, _, _, _, hidx => by omega
  | B + 1, m, 0, hm, _ => by
    unfold maskHasBit
    have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
    have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    simp only [Nat.pow_zero, Nat.div_one]
    have hmod : (2 ^ (B + 1) - 1 - m) % 2 = 1 - m % 2 := by omega
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
    · rw [hmod, h0]; rfl
    · rw [hmod, h1]; rfl
  | B + 1, m, idx + 1, hm, hidx => by
    have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
    have hm2 : m / 2 < 2 ^ B := by omega
    have hidx' : idx < B := by omega
    have hdiv : ((2 ^ (B + 1) - 1) - m) / 2 = (2 ^ B - 1) - (m / 2) := by omega
    have hstep1 : maskHasBit ((2 ^ (B + 1) - 1) - m) (idx + 1) =
        maskHasBit ((2 ^ B - 1) - (m / 2)) idx := by
      unfold maskHasBit
      have hp : 2 ^ (idx + 1) = 2 * 2 ^ idx := by ring
      rw [hp, ← Nat.div_div_eq_div_mul, hdiv]
    have hstep2 : maskHasBit m (idx + 1) = maskHasBit (m / 2) idx := by
      unfold maskHasBit
      have hp : 2 ^ (idx + 1) = 2 * 2 ^ idx := by ring
      rw [hp, ← Nat.div_div_eq_div_mul]
    rw [hstep1, hstep2]
    exact maskHasBit_sub_ones B hm2 hidx'

/-- For `m < 2 ^ (r * (r - 1) / 2)`, `maskGraph r (complementMask r m)` is equal to
the graph complement `(maskGraph r m)ᶜ`. -/
theorem maskGraph_complementMask {r m : Nat} (hm : m < 2 ^ (r * (r - 1) / 2)) :
    maskGraph r (complementMask r m) = (maskGraph r m)ᶜ := by
  ext u v
  change maskAdj (complementMask r m) u.val v.val = true ↔ (maskGraph r m)ᶜ.Adj u v
  rw [SimpleGraph.compl_adj]
  change maskAdj (complementMask r m) u.val v.val = true ↔
    (u ≠ v ∧ ¬ (maskAdj m u.val v.val = true))
  by_cases huv : u = v
  · subst huv; simp [maskAdj_irrefl]
  · have hval : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hbeq : (u.val == v.val) = false := beq_false_of_ne hval
    have hlt : pairBitIdx u.val v.val < r * (r - 1) / 2 :=
      pairBitIdx_lt u.isLt v.isLt hval
    unfold maskAdj complementMask
    rw [hbeq, Bool.not_false, Bool.true_and, Bool.true_and]
    rw [maskHasBit_sub_ones (r * (r - 1) / 2) hm hlt]
    cases maskHasBit m (pairBitIdx u.val v.val) <;> simp [huv]

end TruthMines.EdgeInducibility55
