module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Bit-Packed Difference-Packing Certificates and Soundness

Reusable pure-kernel definitions, bit-packed mirror-shift certificate verifiers (`0 native_decide`),
and coding/design-theoretic bridges for multi-ruler Difference Triangle Sets (DTSs), Golomb rulers,
Optical Orthogonal Codes (OOCs), and cyclic Perfect Difference Families (PDFs).

For a normalized ruler `0 = m₀ < m₁ < ⋯ < mₖ`, maintaining the mirror bitmask `revMask` whose `d`-th
bit records whether `curPos - d` is an already-placed mark allows all `j` newly created positive
distances `mⱼ - m₀, …, mⱼ - mⱼ₋₁` at step `g = mⱼ - curPos` to be generated in a single shift
`stepDiffs := revMask <<< g` and tested for collision against all previously used distances via
`(usedMask &&& stepDiffs) == 0`. This reduces full `(n, k)`-DTS kernel verification from
`O(n² k⁴)` pairwise comparisons to `O(n k)` bignum bit operations.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Core.Combinatorics.DifferencePacking

/-- A normalized `(k + 1)`-mark integer ruler `0 = m₀ < m₁ < ⋯ < mₖ`. -/
structure NormalizedRuler (k : Nat) where
  marks : Fin (k + 1) → Nat
  zero_mark : marks ⟨0, Nat.zero_lt_succ k⟩ = 0
  strictMono : ∀ ⦃i j : Fin (k + 1)⦄, i.1 < j.1 → marks i < marks j

namespace NormalizedRuler

/-- The length (top mark) `mₖ` of a normalized ruler. -/
def scope {k : Nat} (r : NormalizedRuler k) : Nat :=
  r.marks ⟨k, Nat.lt_succ_self k⟩

theorem mono {k : Nat} (r : NormalizedRuler k) {i j : Fin (k + 1)} (hij : i.1 ≤ j.1) :
    r.marks i ≤ r.marks j := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · have hfin : i = j := Fin.ext h
    rw [hfin]
  · exact Nat.le_of_lt (r.strictMono h)

theorem marks_injective {k : Nat} (r : NormalizedRuler k) : Function.Injective r.marks := by
  intro i j hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact absurd hij (Nat.ne_of_lt (r.strictMono hlt))
  · exact Fin.ext heq
  · exact absurd hij.symm (Nat.ne_of_lt (r.strictMono hgt))

theorem marks_le_scope {k : Nat} (r : NormalizedRuler k) (i : Fin (k + 1)) :
    r.marks i ≤ r.scope :=
  r.mono (Nat.le_of_lt_succ i.2)

theorem pos_diff_of_lt {k : Nat} (r : NormalizedRuler k) {i j : Fin (k + 1)} (hij : i.1 < j.1) :
    1 ≤ r.marks j - r.marks i := by
  have hlt : r.marks i < r.marks j := r.strictMono hij
  omega

theorem diff_le_scope {k : Nat} (r : NormalizedRuler k) (i j : Fin (k + 1)) :
    r.marks j - r.marks i ≤ r.scope := by
  have hle : r.marks j ≤ r.scope := r.marks_le_scope j
  omega

end NormalizedRuler

/-- An `(n, k)`-Difference Triangle Set (DTS): `n` normalized `(k + 1)`-mark rulers whose
`n k (k + 1) / 2` positive intra-ruler differences `a_{r, j} - a_{r, i}` (`i < j`) are pairwise
distinct across all rulers and mark pairs. -/
def IsDifferenceTriangleSet {n k : Nat} (A : Fin n → NormalizedRuler k) : Prop :=
  ∀ (r₁ r₂ : Fin n) (i₁ j₁ i₂ j₂ : Fin (k + 1)),
    i₁.1 < j₁.1 → i₂.1 < j₂.1 →
    (A r₁).marks j₁ - (A r₁).marks i₁ = (A r₂).marks j₂ - (A r₂).marks i₂ →
    r₁ = r₂ ∧ i₁ = i₂ ∧ j₁ = j₂

/-- The sum of ruler lengths `∑_{r=0}^{n-1} a_{r, k}` of an `(n, k)`-ruler family. -/
def dtsSumOfLengths {n k : Nat} (A : Fin n → NormalizedRuler k) : Nat :=
  ∑ r : Fin n, (A r).scope

/-- An `(n, k)`-DTS whose rulers all have top mark at most `maxScope`. -/
def IsBoundedScopeDTS {n k : Nat} (maxScope : Nat) (A : Fin n → NormalizedRuler k) : Prop :=
  IsDifferenceTriangleSet A ∧ ∀ r : Fin n, (A r).scope ≤ maxScope

/-- Number of positive intra-ruler differences `n * (k * (k + 1) / 2)` of an `(n, k)`-DTS. -/
def dtsDifferenceCount (n k : Nat) : Nat :=
  n * (k * (k + 1) / 2)

/-- A perfect `(n, k)`-DTS: an `(n, k)`-DTS of scope at most `n * (k * (k + 1) / 2)`, so its
positive differences partition `{1, …, n * (k * (k + 1) / 2)}` without gaps. -/
def IsPerfectDTS {n k : Nat} (A : Fin n → NormalizedRuler k) : Prop :=
  IsBoundedScopeDTS (dtsDifferenceCount n k) A

/-! ## Ordered-pair index cardinality and the counting lower bound -/

/-- The index type `{ p : Fin (k + 1) × Fin (k + 1) // p.1.1 < p.2.1 }` of positive differences
on a single `(k + 1)`-mark ruler. -/
abbrev OrderedMarkPair (k : Nat) : Type :=
  { p : Fin (k + 1) × Fin (k + 1) // p.1.1 < p.2.1 }

theorem card_orderedMarkPair (k : Nat) :
    Fintype.card (OrderedMarkPair k) = k * (k + 1) / 2 := by
  induction k with
  | zero =>
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨⟨a, b⟩, h⟩ => ?_⟩
      omega
  | succ m ih =>
      -- Partition pairs in `Fin (m + 2)` into those with `p.2.1 < m + 1` and those with `p.2.1 = m + 1`
      let e : OrderedMarkPair (m + 1) ≃ OrderedMarkPair m ⊕ Fin (m + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if hj : j.1 < m + 1 then
              Sum.inl ⟨⟨⟨i.1, Nat.lt_trans hij hj⟩, ⟨j.1, hj⟩⟩, hij⟩
            else
              Sum.inr ⟨i.1, Nat.lt_of_lt_of_le hij (by have := j.2; omega)⟩
          invFun := fun s =>
            match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ =>
                ⟨⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩⟩, hij⟩
            | Sum.inr i =>
                ⟨⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨m + 1, Nat.lt_succ_self (m + 1)⟩⟩, i.2⟩
          left_inv := by
            rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
            dsimp
            split_ifs with hlt
            · rfl
            · have hjeq : j = m + 1 := by omega
              subst hjeq
              rfl
          right_inv := by
            rintro (⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩ | ⟨i, hi⟩)
            · simp [hj]
            · simp }
      rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
      have hmul : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      have heven : 2 ∣ m * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (t + t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      rcases heven with ⟨q, hq⟩
      rw [hmul, hq]
      omega

/-- The total Difference Triangle Set index type `Fin n × OrderedMarkPair k`, of cardinality
`n * (k * (k + 1) / 2)`. -/
abbrev DTSDiffIndex (n k : Nat) : Type :=
  Fin n × OrderedMarkPair k

theorem card_dtsDiffIndex (n k : Nat) :
    Fintype.card (DTSDiffIndex n k) = dtsDifferenceCount n k := by
  rw [Fintype.card_prod, Fintype.card_fin, card_orderedMarkPair, dtsDifferenceCount]

/-- Evaluation of the positive difference at index `(r, (i, j))` (`i < j`). -/
def dtsDiffAt {n k : Nat} (A : Fin n → NormalizedRuler k) (idx : DTSDiffIndex n k) : Nat :=
  (A idx.1).marks idx.2.1.2 - (A idx.1).marks idx.2.1.1

theorem dtsDiffAt_pos {n k : Nat} (A : Fin n → NormalizedRuler k) (idx : DTSDiffIndex n k) :
    1 ≤ dtsDiffAt A idx :=
  (A idx.1).pos_diff_of_lt idx.2.2

theorem dtsDiffAt_le_of_bounded {n k maxScope : Nat} {A : Fin n → NormalizedRuler k}
    (hbound : ∀ r : Fin n, (A r).scope ≤ maxScope) (idx : DTSDiffIndex n k) :
    dtsDiffAt A idx ≤ maxScope :=
  Nat.le_trans ((A idx.1).diff_le_scope idx.2.1.1 idx.2.1.2) (hbound idx.1)

theorem dtsDiffAt_injective_iff {n k : Nat} (A : Fin n → NormalizedRuler k) :
    Function.Injective (dtsDiffAt A) ↔ IsDifferenceTriangleSet A := by
  constructor
  · intro hinj r₁ r₂ i₁ j₁ i₂ j₂ h₁ h₂ heq
    have hidx :
        (⟨r₁, ⟨(i₁, j₁), h₁⟩⟩ : DTSDiffIndex n k) = ⟨r₂, ⟨(i₂, j₂), h₂⟩⟩ :=
      hinj heq
    cases hidx
    exact ⟨rfl, rfl, rfl⟩
  · intro hdts ⟨r₁, ⟨(i₁, j₁), h₁⟩⟩ ⟨r₂, ⟨(i₂, j₂), h₂⟩⟩ heq
    rcases hdts r₁ r₂ i₁ j₁ i₂ j₂ h₁ h₂ heq with ⟨hr, hi, hj⟩
    subst hr; subst hi; subst hj
    rfl

/-- **Counting Lower Bound on DTS Scope**: every `(n, k)`-DTS bounded by `maxScope` satisfies
`n * (k * (k + 1) / 2) ≤ maxScope`. -/
theorem dtsDifferenceCount_le_maxScope {n k maxScope : Nat} {A : Fin n → NormalizedRuler k}
    (h : IsBoundedScopeDTS maxScope A) :
    dtsDifferenceCount n k ≤ maxScope := by
  have hinj : Function.Injective (dtsDiffAt A) := (dtsDiffAt_injective_iff A).2 h.1
  let toFin : DTSDiffIndex n k → Fin maxScope := fun idx =>
    ⟨dtsDiffAt A idx - 1, by
      have hpos := dtsDiffAt_pos A idx
      have hle := dtsDiffAt_le_of_bounded h.2 idx
      omega⟩
  have htoFin_inj : Function.Injective toFin := by
    intro a b hab
    have hval : dtsDiffAt A a - 1 = dtsDiffAt A b - 1 := congrArg Fin.val hab
    have ha := dtsDiffAt_pos A a
    have hb := dtsDiffAt_pos A b
    apply hinj
    omega
  have hcard := Fintype.card_le_of_injective toFin htoFin_inj
  rw [card_dtsDiffIndex, Fintype.card_fin] at hcard
  exact hcard

/-- **Exact Characterization of Perfect DTSs**: an `(n, k)`-DTS is perfect if and only if every
integer `d ∈ {1, …, n * (k * (k + 1) / 2)}` occurs as a positive intra-ruler difference (and
uniquely so, by DTS injectivity). -/
theorem isPerfectDTS_iff_covers_interval {n k : Nat} (A : Fin n → NormalizedRuler k) :
    IsPerfectDTS A ↔
      IsDifferenceTriangleSet A ∧
        ∀ d : Nat,
          (1 ≤ d ∧ d ≤ dtsDifferenceCount n k) ↔
            ∃ idx : DTSDiffIndex n k, dtsDiffAt A idx = d := by
  constructor
  · intro hperf
    refine ⟨hperf.1, ?_⟩
    let M := dtsDifferenceCount n k
    have hinj : Function.Injective (dtsDiffAt A) := (dtsDiffAt_injective_iff A).2 hperf.1
    let toFin : DTSDiffIndex n k → Fin M := fun idx =>
      ⟨dtsDiffAt A idx - 1, by
        have hpos := dtsDiffAt_pos A idx
        have hle := dtsDiffAt_le_of_bounded hperf.2 idx
        omega⟩
    have htoFin_inj : Function.Injective toFin := by
      intro a b hab
      have hval : dtsDiffAt A a - 1 = dtsDiffAt A b - 1 := congrArg Fin.val hab
      have ha := dtsDiffAt_pos A a
      have hb := dtsDiffAt_pos A b
      apply hinj
      omega
    have hbij : Function.Bijective toFin :=
      (Fintype.bijective_iff_injective_and_card toFin).2
        ⟨htoFin_inj, by rw [card_dtsDiffIndex, Fintype.card_fin]⟩
    intro d
    constructor
    · rintro ⟨hd1, hd2⟩
      rcases hbij.2 ⟨d - 1, by omega⟩ with ⟨idx, hidx⟩
      refine ⟨idx, ?_⟩
      have hval : dtsDiffAt A idx - 1 = d - 1 := congrArg Fin.val hidx
      have hpos := dtsDiffAt_pos A idx
      omega
    · rintro ⟨idx, rfl⟩
      exact ⟨dtsDiffAt_pos A idx, dtsDiffAt_le_of_bounded hperf.2 idx⟩
  · rintro ⟨hdts, hcov⟩
    refine ⟨hdts, ?_⟩
    intro r
    by_cases hk : k = 0
    · subst hk
      have h0 : (A r).scope = 0 := by
        unfold NormalizedRuler.scope
        exact (A r).zero_mark
      omega
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let idx : DTSDiffIndex n k :=
        (r, ⟨(⟨0, Nat.zero_lt_succ k⟩, ⟨k, Nat.lt_succ_self k⟩), hkpos⟩)
      have hmem : 1 ≤ dtsDiffAt A idx ∧ dtsDiffAt A idx ≤ dtsDifferenceCount n k :=
        (hcov (dtsDiffAt A idx)).2 ⟨idx, rfl⟩
      have heq : dtsDiffAt A idx = (A r).scope := by
        dsimp [dtsDiffAt, idx, NormalizedRuler.scope]
        have hz : (A r).marks 0 = 0 := (A r).zero_mark
        rw [hz, Nat.sub_zero]
      omega

/-! ## Bit-Packed Mirror-Shift Certificate Verifier (`O(n k)` kernel reduction, `0 native_decide`) -/

/-- Auxiliary mirror-shift step across the remaining nonzero marks of a single ruler.
Returns `some (topMark, updatedUsedMask)` on collision-free strictly increasing marks `≤ maxScope`. -/
def verifyRulerMarksAux (maxScope : Nat) :
    List Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | [], curPos, _revMask, usedMask =>
      if curPos ≤ maxScope then some (curPos, usedMask) else none
  | m :: rest, curPos, revMask, usedMask =>
      if curPos < m then
        let g := m - curPos
        let stepDiffs := revMask <<< g
        if (usedMask &&& stepDiffs) == 0 then
          verifyRulerMarksAux maxScope rest m (stepDiffs ||| 1) (usedMask ||| stepDiffs)
        else
          none
      else
        none

/-- Verifies a single ruler certificate `[0, m₁, …, mₖ]` of order `k` and scope `≤ maxScope`
against an existing bitmask `usedMask` of positive differences. -/
def verifySingleRuler (k maxScope : Nat) (marks : List Nat) (usedMask : Nat) :
    Option (Nat × Nat) :=
  match marks with
  | 0 :: rest =>
      if rest.length == k then
        verifyRulerMarksAux maxScope rest 0 1 usedMask
      else
        none
  | _ => none

/-- Threads `usedMask` and accumulates sum of ruler lengths across a list of ruler certificates. -/
def verifyRulersAux (k maxScope : Nat) :
    List (List Nat) → Nat → Nat → Option (Nat × Nat)
  | [], sumLen, usedMask => some (sumLen, usedMask)
  | r :: rs, sumLen, usedMask =>
      match verifySingleRuler k maxScope r usedMask with
      | some (topMark, usedMask') =>
          verifyRulersAux k maxScope rs (sumLen + topMark) usedMask'
      | none => none

/-- Pure-kernel Boolean certificate check for an `(n, k)`-DTS of scope `≤ maxScope`. -/
def checkNormalizedDTS (n k maxScope : Nat) (rulers : List (List Nat)) : Bool :=
  (rulers.length == n) && (verifyRulersAux k maxScope rulers 0 0).isSome

/-- Pure-kernel Boolean certificate check for an `(n, k)`-DTS of scope `≤ maxScope` and exact
sum-of-lengths `targetSum`. -/
def checkNormalizedDTSWithSum (n k maxScope targetSum : Nat) (rulers : List (List Nat)) : Bool :=
  (rulers.length == n) &&
    match verifyRulersAux k maxScope rulers 0 0 with
    | some (sumLen, _) => sumLen == targetSum
    | none => false

/-- Pure-kernel Boolean certificate check for a perfect `(n, k)`-DTS. -/
def checkPerfectDTS (n k : Nat) (rulers : List (List Nat)) : Bool :=
  checkNormalizedDTS n k (dtsDifferenceCount n k) rulers

/-- Pure-kernel Boolean certificate check for a perfect `(n, k)`-DTS with exact sum-of-lengths
`targetSum`. -/
def checkPerfectDTSWithSum (n k targetSum : Nat) (rulers : List (List Nat)) : Bool :=
  checkNormalizedDTSWithSum n k (dtsDifferenceCount n k) targetSum rulers

/-! ### Bitwise helper lemmas and mirror-shift invariant -/

private theorem land_eq_zero_testBit {a b : Nat} (h : (a &&& b) = 0) (d : Nat) :
    a.testBit d = true → b.testBit d = true → False := by
  intro ha hb
  have hbit : (a &&& b).testBit d = false := by
    rw [h]
    exact Nat.zero_testBit d
  rw [Nat.testBit_and, ha, hb] at hbit
  cases hbit

private theorem one_testBit_eq_true_iff (d : Nat) :
    (1 : Nat).testBit d = true ↔ d = 0 := by
  cases d with
  | zero => decide
  | succ n =>
      rw [Nat.testBit_succ]
      simp

private structure PrefixInv (step : Nat) (f : Nat → Nat) (curPos revMask initMask usedMask : Nat) :
    Prop where
  zero_eq : f 0 = 0
  last_eq : f step = curPos
  strict_mono : ∀ i j, i < j → j ≤ step → f i < f j
  rev_bits : ∀ d, revMask.testBit d = true ↔ ∃ i ≤ step, d = curPos - f i
  used_bits : ∀ d, usedMask.testBit d = true ↔
    (initMask.testBit d = true ∨ ∃ i j, i < j ∧ j ≤ step ∧ d = f j - f i)
  disjoint_init : ∀ i j, i < j → j ≤ step → initMask.testBit (f j - f i) = false
  intra_distinct : ∀ i₁ j₁ i₂ j₂,
    i₁ < j₁ → j₁ ≤ step → i₂ < j₂ → j₂ ≤ step →
    f j₁ - f i₁ = f j₂ - f i₂ → i₁ = i₂ ∧ j₁ = j₂

private theorem PrefixInv.le_curPos {step : Nat} {f : Nat → Nat}
    {curPos revMask initMask usedMask : Nat}
    (h : PrefixInv step f curPos revMask initMask usedMask) {i : Nat} (hi : i ≤ step) :
    f i ≤ curPos := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · exact Nat.le_of_eq h.last_eq
  · rw [← h.last_eq]
    exact Nat.le_of_lt (h.strict_mono i step hlt (Nat.le_refl step))

private theorem stepDiffs_testBit_iff {step : Nat} {f : Nat → Nat}
    {curPos revMask initMask usedMask m : Nat}
    (h : PrefixInv step f curPos revMask initMask usedMask) (hlt : curPos < m) (d : Nat) :
    (revMask <<< (m - curPos)).testBit d = true ↔ ∃ i ≤ step, d = m - f i := by
  rw [Nat.testBit_shiftLeft]
  constructor
  · intro hbit
    have hge : d ≥ m - curPos := by
      by_contra hnot
      have hf : decide (d ≥ m - curPos) = false := decide_eq_false hnot
      rw [hf, Bool.false_and] at hbit
      cases hbit
    have ht : decide (d ≥ m - curPos) = true := decide_eq_true hge
    rw [ht, Bool.true_and] at hbit
    rcases (h.rev_bits (d - (m - curPos))).1 hbit with ⟨i, hi, hdi⟩
    have hfi : f i ≤ curPos := h.le_curPos hi
    refine ⟨i, hi, ?_⟩
    omega
  · rintro ⟨i, hi, rfl⟩
    have hfi : f i ≤ curPos := h.le_curPos hi
    have hge : m - f i ≥ m - curPos := by omega
    rw [decide_eq_true hge, Bool.true_and]
    apply (h.rev_bits ((m - f i) - (m - curPos))).2
    refine ⟨i, hi, ?_⟩
    omega

private theorem prefixInv_step {step : Nat} {f : Nat → Nat}
    {curPos revMask initMask usedMask m : Nat}
    (h : PrefixInv step f curPos revMask initMask usedMask)
    (hlt : curPos < m)
    (hdisj : (usedMask &&& (revMask <<< (m - curPos))) = 0) :
    PrefixInv (step + 1) (fun idx => if idx = step + 1 then m else f idx)
      m ((revMask <<< (m - curPos)) ||| 1) initMask
      (usedMask ||| (revMask <<< (m - curPos))) := by
  have hf'_old : ∀ i ≤ step, (if i = step + 1 then m else f i) = f i := by
    intro i hi
    have hne : ¬ (i = step + 1) := by omega
    simp [hne]
  have hf'_new : (if step + 1 = step + 1 then m else f (step + 1)) = m := by simp
  have hstep_unused : ∀ i ≤ step, usedMask.testBit (m - f i) = false := by
    intro i hi
    have hs : (revMask <<< (m - curPos)).testBit (m - f i) = true :=
      (stepDiffs_testBit_iff h hlt (m - f i)).2 ⟨i, hi, rfl⟩
    cases hu : usedMask.testBit (m - f i) with
    | false => rfl
    | true => exact False.elim (land_eq_zero_testBit hdisj (m - f i) hu hs)
  refine
    { zero_eq := by rw [hf'_old 0 (Nat.zero_le step), h.zero_eq]
      last_eq := hf'_new
      strict_mono := ?_
      rev_bits := ?_
      used_bits := ?_
      disjoint_init := ?_
      intra_distinct := ?_ }
  · intro i j hij hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
    · rw [hf'_new, hf'_old i (by omega)]
      exact Nat.lt_of_le_of_lt (h.le_curPos (by omega)) hlt
    · rw [hf'_old i (by omega), hf'_old j (by omega)]
      exact h.strict_mono i j hij (by omega)
  · intro d
    rw [Nat.testBit_or, Bool.or_eq_true, stepDiffs_testBit_iff h hlt d, one_testBit_eq_true_iff]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, by rw [hf'_old i hi]⟩
      · exact ⟨step + 1, Nat.le_refl _, by rw [hf'_new, Nat.sub_self]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hilt
      · right; rw [hf'_new, Nat.sub_self]
      · left; exact ⟨i, by omega, by rw [hf'_old i (by omega)]⟩
  · intro d
    rw [Nat.testBit_or, Bool.or_eq_true, h.used_bits d, stepDiffs_testBit_iff h hlt d]
    constructor
    · rintro ((hinit | ⟨i, j, hij, hj, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact Or.inl hinit
      · refine Or.inr ⟨i, j, hij, by omega, ?_⟩
        rw [hf'_old i (by omega), hf'_old j hj]
      · refine Or.inr ⟨i, step + 1, by omega, Nat.le_refl _, ?_⟩
        rw [hf'_new, hf'_old i hi]
    · rintro (hinit | ⟨i, j, hij, hj, rfl⟩)
      · exact Or.inl (Or.inl hinit)
      · rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
        · right
          refine ⟨i, by omega, ?_⟩
          rw [hf'_new, hf'_old i (by omega)]
        · left; right
          refine ⟨i, j, hij, by omega, ?_⟩
          rw [hf'_old i (by omega), hf'_old j (by omega)]
  · intro i j hij hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
    · rw [hf'_new, hf'_old i (by omega)]
      have hu := hstep_unused i (by omega)
      cases hi0 : initMask.testBit (m - f i) with
      | false => rfl
      | true =>
          have hut : usedMask.testBit (m - f i) = true := (h.used_bits (m - f i)).2 (Or.inl hi0)
          rw [hu] at hut
          cases hut
    · rw [hf'_old i (by omega), hf'_old j (by omega)]
      exact h.disjoint_init i j hij (by omega)
  · intro i₁ j₁ i₂ j₂ h1 hj1 h2 hj2 heq
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj1lt
    · rcases Nat.eq_or_lt_of_le hj2 with rfl | hj2lt
      · refine ⟨?_, rfl⟩
        rw [hf'_new, hf'_old i₁ (by omega), hf'_old i₂ (by omega)] at heq
        have hfi1 : f i₁ ≤ curPos := h.le_curPos (by omega)
        have hfi2 : f i₂ ≤ curPos := h.le_curPos (by omega)
        have hfeq : f i₁ = f i₂ := by omega
        rcases lt_trichotomy i₁ i₂ with hlt' | heq' | hgt'
        · exact absurd hfeq (Nat.ne_of_lt (h.strict_mono i₁ i₂ hlt' (by omega)))
        · exact heq'
        · exact absurd hfeq.symm (Nat.ne_of_lt (h.strict_mono i₂ i₁ hgt' (by omega)))
      · exfalso
        rw [hf'_new, hf'_old i₁ (by omega), hf'_old j₂ (by omega), hf'_old i₂ (by omega)] at heq
        have hut : usedMask.testBit (f j₂ - f i₂) = true :=
          (h.used_bits _).2 (Or.inr ⟨i₂, j₂, h2, by omega, rfl⟩)
        rw [← heq, hstep_unused i₁ (by omega)] at hut
        cases hut
    · rcases Nat.eq_or_lt_of_le hj2 with rfl | hj2lt
      · exfalso
        rw [hf'_new, hf'_old i₂ (by omega), hf'_old j₁ (by omega), hf'_old i₁ (by omega)] at heq
        have hut : usedMask.testBit (f j₁ - f i₁) = true :=
          (h.used_bits _).2 (Or.inr ⟨i₁, j₁, h1, by omega, rfl⟩)
        rw [heq, hstep_unused i₂ (by omega)] at hut
        cases hut
      · rw [hf'_old j₁ (by omega), hf'_old i₁ (by omega),
            hf'_old j₂ (by omega), hf'_old i₂ (by omega)] at heq
        exact h.intra_distinct i₁ j₁ i₂ j₂ h1 (by omega) h2 (by omega) heq

private theorem verifyRulerMarksAux_sound (maxScope : Nat) :
    ∀ (rem : List Nat) (step : Nat) (f : Nat → Nat)
      (curPos revMask initMask usedMask topMark outMask : Nat),
      PrefixInv step f curPos revMask initMask usedMask →
      verifyRulerMarksAux maxScope rem curPos revMask usedMask = some (topMark, outMask) →
      ∃ fOut : Nat → Nat,
        fOut 0 = 0 ∧
        fOut (step + rem.length) = topMark ∧
        topMark ≤ maxScope ∧
        (∀ i j, i < j → j ≤ step + rem.length → fOut i < fOut j) ∧
        (∀ d, outMask.testBit d = true ↔
          (initMask.testBit d = true ∨
            ∃ i j, i < j ∧ j ≤ step + rem.length ∧ d = fOut j - fOut i)) ∧
        (∀ i j, i < j → j ≤ step + rem.length → initMask.testBit (fOut j - fOut i) = false) ∧
        (∀ i₁ j₁ i₂ j₂,
          i₁ < j₁ → j₁ ≤ step + rem.length → i₂ < j₂ → j₂ ≤ step + rem.length →
          fOut j₁ - fOut i₁ = fOut j₂ - fOut i₂ → i₁ = i₂ ∧ j₁ = j₂) := by
  intro rem
  induction rem with
  | nil =>
      intro step f curPos revMask initMask usedMask topMark outMask hinv hres
      simp only [verifyRulerMarksAux] at hres
      split_ifs at hres with hle
      cases hres
      refine ⟨f, hinv.zero_eq, by simpa using hinv.last_eq, hle, ?_, ?_, ?_, ?_⟩
      · simpa using hinv.strict_mono
      · simpa using hinv.used_bits
      · simpa using hinv.disjoint_init
      · simpa using hinv.intra_distinct
  | cons m rest ih =>
      intro step f curPos revMask initMask usedMask topMark outMask hinv hres
      simp only [verifyRulerMarksAux] at hres
      split_ifs at hres with hlt hdisj
      have hdisj_eq : (usedMask &&& (revMask <<< (m - curPos))) = 0 := beq_iff_eq.1 hdisj
      have hinv' := prefixInv_step hinv hlt hdisj_eq
      rcases ih (step + 1) _ m _ initMask _ topMark outMask hinv' hres with ⟨fOut, hgood⟩
      refine ⟨fOut, ?_⟩
      have hlen : step + 1 + rest.length = step + (m :: rest).length := by
        simp [List.length_cons]
        omega
      simpa [hlen] using hgood

private theorem verifySingleRuler_sound {k maxScope : Nat} {marks : List Nat}
    {usedMask topMark outMask : Nat}
    (hres : verifySingleRuler k maxScope marks usedMask = some (topMark, outMask)) :
    ∃ r : NormalizedRuler k,
      r.scope = topMark ∧
      topMark ≤ maxScope ∧
      (∀ d, outMask.testBit d = true ↔
        (usedMask.testBit d = true ∨
          ∃ (i j : Fin (k + 1)), i.1 < j.1 ∧ d = r.marks j - r.marks i)) ∧
      (∀ (i j : Fin (k + 1)), i.1 < j.1 → usedMask.testBit (r.marks j - r.marks i) = false) ∧
      (∀ (i₁ j₁ i₂ j₂ : Fin (k + 1)),
        i₁.1 < j₁.1 → i₂.1 < j₂.1 →
        r.marks j₁ - r.marks i₁ = r.marks j₂ - r.marks i₂ → i₁ = i₂ ∧ j₁ = j₂) := by
  cases marks with
  | nil => simp [verifySingleRuler] at hres
  | cons head rest =>
      cases head with
      | succ _ => simp [verifySingleRuler] at hres
      | zero =>
          simp only [verifySingleRuler] at hres
          split_ifs at hres with hlen
          have hlen_eq : rest.length = k := beq_iff_eq.1 hlen
          have hinit : PrefixInv 0 (fun _ => 0) 0 1 usedMask usedMask :=
            { zero_eq := rfl
              last_eq := rfl
              strict_mono := fun _ _ hij hj => absurd (Nat.lt_of_lt_of_le hij hj) (Nat.not_lt_zero _)
              rev_bits := fun d => by
                rw [one_testBit_eq_true_iff]
                constructor
                · rintro rfl; exact ⟨0, Nat.le_refl 0, rfl⟩
                · rintro ⟨_, _, rfl⟩; simp
              used_bits := fun d => by
                constructor
                · intro hu; exact Or.inl hu
                · rintro (hu | ⟨i, j, hij, hj, _⟩)
                  · exact hu
                  · exact absurd (Nat.lt_of_lt_of_le hij hj) (Nat.not_lt_zero _)
              disjoint_init := fun _ _ hij hj =>
                absurd (Nat.lt_of_lt_of_le hij hj) (Nat.not_lt_zero _)
              intra_distinct := fun _ _ _ _ h1 hj1 =>
                absurd (Nat.lt_of_lt_of_le h1 hj1) (Nat.not_lt_zero _) }
          rcases verifyRulerMarksAux_sound maxScope rest 0 (fun _ => 0) 0 1 usedMask usedMask
              topMark outMask hinit hres with
            ⟨fOut, hf0, hflast, htop, hmono, hbits, hdisj, hintra⟩
          rw [Nat.zero_add, hlen_eq] at hflast hmono hbits hdisj hintra
          let r : NormalizedRuler k :=
            { marks := fun idx => fOut idx.1
              zero_mark := hf0
              strictMono := fun ⦃i j⦄ hij => hmono i.1 j.1 hij (Nat.le_of_lt_succ j.2) }
          refine ⟨r, hflast, htop, ?_, ?_, ?_⟩
          · intro d
            rw [hbits d]
            constructor
            · rintro (hu | ⟨i, j, hij, hj, rfl⟩)
              · exact Or.inl hu
              · exact Or.inr ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, rfl⟩
            · rintro (hu | ⟨i, j, hij, rfl⟩)
              · exact Or.inl hu
              · exact Or.inr ⟨i.1, j.1, hij, Nat.le_of_lt_succ j.2, rfl⟩
          · intro i j hij
            exact hdisj i.1 j.1 hij (Nat.le_of_lt_succ j.2)
          · intro i₁ j₁ i₂ j₂ h1 h2 heq
            rcases hintra i₁.1 j₁.1 i₂.1 j₂.1 h1 (Nat.le_of_lt_succ j₁.2)
                h2 (Nat.le_of_lt_succ j₂.2) heq with ⟨hi, hj⟩
            exact ⟨Fin.ext hi, Fin.ext hj⟩

private theorem verifyRulersAux_sound (k maxScope : Nat) :
    ∀ (rulers : List (List Nat)) (accSum initMask finalSum finalMask : Nat),
      verifyRulersAux k maxScope rulers accSum initMask = some (finalSum, finalMask) →
      ∃ A : Fin rulers.length → NormalizedRuler k,
        IsDifferenceTriangleSet A ∧
        (∀ r : Fin rulers.length, (A r).scope ≤ maxScope) ∧
        accSum + dtsSumOfLengths A = finalSum ∧
        (∀ (r : Fin rulers.length) (i j : Fin (k + 1)),
          i.1 < j.1 → initMask.testBit ((A r).marks j - (A r).marks i) = false) ∧
        (∀ d, finalMask.testBit d = true ↔
          (initMask.testBit d = true ∨
            ∃ (r : Fin rulers.length) (i j : Fin (k + 1)),
              i.1 < j.1 ∧ d = (A r).marks j - (A r).marks i)) := by
  intro rulers
  induction rulers with
  | nil =>
      intro accSum initMask finalSum finalMask hres
      simp only [verifyRulersAux] at hres
      cases hres
      refine ⟨fun x => Fin.elim0 x, ?_, fun x => Fin.elim0 x, ?_, fun x => Fin.elim0 x, ?_⟩
      · intro r₁; exact Fin.elim0 r₁
      · simp [dtsSumOfLengths]
      · intro d
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨r, _⟩)
          · exact h
          · exact Fin.elim0 r
  | cons rHead rs ih =>
      intro accSum initMask finalSum finalMask hres
      simp only [verifyRulersAux] at hres
      cases hsingle : verifySingleRuler k maxScope rHead initMask with
      | none => rw [hsingle] at hres; cases hres
      | some pair =>
          rcases pair with ⟨topMark, midMask⟩
          rw [hsingle] at hres
          rcases verifySingleRuler_sound hsingle with
            ⟨r0, hr0_scope, hr0_le, hmid_bits, hr0_disj, hr0_intra⟩
          rcases ih (accSum + topMark) midMask finalSum finalMask hres with
            ⟨Atail, hAtail_dts, hAtail_le, hAtail_sum, hAtail_disj_mid, hfinal_bits⟩
          let A : Fin (rs.length + 1) → NormalizedRuler k := Fin.cases r0 Atail
          refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
          · -- IsDifferenceTriangleSet A
            intro r₁ r₂ i₁ j₁ i₂ j₂ h1 h2
            refine Fin.cases ?_ ?_ r₁
            · refine Fin.cases ?_ ?_ r₂
              · intro heq
                simp only [A, Fin.cases_zero] at heq
                rcases hr0_intra i₁ j₁ i₂ j₂ h1 h2 heq with ⟨hi, hj⟩
                exact ⟨rfl, hi, hj⟩
              · intro r₂' heq
                exfalso
                simp only [A, Fin.cases_zero, Fin.cases_succ] at heq
                have hbit_true : midMask.testBit (r0.marks j₁ - r0.marks i₁) = true :=
                  (hmid_bits _).2 (Or.inr ⟨i₁, j₁, h1, rfl⟩)
                have hbit_false : midMask.testBit ((Atail r₂').marks j₂ - (Atail r₂').marks i₂) = false :=
                  hAtail_disj_mid r₂' i₂ j₂ h2
                rw [heq, hbit_false] at hbit_true
                cases hbit_true
            · intro r₁'
              refine Fin.cases ?_ ?_ r₂
              · intro heq
                exfalso
                simp only [A, Fin.cases_zero, Fin.cases_succ] at heq
                have hbit_true : midMask.testBit (r0.marks j₂ - r0.marks i₂) = true :=
                  (hmid_bits _).2 (Or.inr ⟨i₂, j₂, h2, rfl⟩)
                have hbit_false : midMask.testBit ((Atail r₁').marks j₁ - (Atail r₁').marks i₁) = false :=
                  hAtail_disj_mid r₁' i₁ j₁ h1
                rw [← heq, hbit_false] at hbit_true
                cases hbit_true
              · intro r₂' heq
                simp only [A, Fin.cases_succ] at heq
                rcases hAtail_dts r₁' r₂' i₁ j₁ i₂ j₂ h1 h2 heq with ⟨hr, hi, hj⟩
                exact ⟨congrArg Fin.succ hr, hi, hj⟩
          · -- Scope bound
            intro r
            refine Fin.cases ?_ ?_ r
            · simp only [A, Fin.cases_zero]
              omega
            · intro r'
              simp only [A, Fin.cases_succ]
              exact hAtail_le r'
          · -- Sum of lengths
            unfold dtsSumOfLengths at hAtail_sum ⊢
            change accSum + (∑ r : Fin (rs.length + 1), (A r).scope) = finalSum
            rw [Fin.sum_univ_succ]
            simp only [A, Fin.cases_zero, Fin.cases_succ]
            rw [hr0_scope, ← Nat.add_assoc]
            exact hAtail_sum
          · -- Disjointness from initMask
            intro r i j hij
            refine Fin.cases ?_ ?_ r
            · simp only [A, Fin.cases_zero]
              exact hr0_disj i j hij
            · intro r'
              simp only [A, Fin.cases_succ]
              have hmid_f := hAtail_disj_mid r' i j hij
              cases hinit_b : initMask.testBit ((Atail r').marks j - (Atail r').marks i) with
              | false => rfl
              | true =>
                  have hmid_t : midMask.testBit ((Atail r').marks j - (Atail r').marks i) = true :=
                    (hmid_bits _).2 (Or.inl hinit_b)
                  rw [hmid_f] at hmid_t
                  cases hmid_t
          · -- finalMask bits
            intro d
            rw [hfinal_bits d, hmid_bits d]
            constructor
            · rintro ((hinit | ⟨i, j, hij, rfl⟩) | ⟨r', i, j, hij, rfl⟩)
              · exact Or.inl hinit
              · refine Or.inr ⟨0, i, j, hij, ?_⟩
                simp [A]
              · refine Or.inr ⟨r'.succ, i, j, hij, ?_⟩
                simp [A]
            · rintro (hinit | ⟨r, i, j, hij, rfl⟩)
              · exact Or.inl (Or.inl hinit)
              · refine Fin.cases ?_ ?_ r
                · simp only [A, Fin.cases_zero]
                  exact Or.inl (Or.inr ⟨i, j, hij, rfl⟩)
                · intro r'
                  simp only [A, Fin.cases_succ]
                  exact Or.inr ⟨r', i, j, hij, rfl⟩

/-- **Soundness of `checkNormalizedDTSWithSum`**: if `checkNormalizedDTSWithSum n k maxScope targetSum`
reduces to `true`, then there exists a genuine `(n, k)`-Difference Triangle Set of scope at most
`maxScope` and sum-of-lengths equal to `targetSum`. -/
theorem exists_dts_with_sum_of_checkNormalizedDTSWithSum
    {n k maxScope targetSum : Nat} {rulers : List (List Nat)}
    (h : checkNormalizedDTSWithSum n k maxScope targetSum rulers = true) :
    ∃ A : Fin n → NormalizedRuler k,
      IsBoundedScopeDTS maxScope A ∧ dtsSumOfLengths A = targetSum := by
  unfold checkNormalizedDTSWithSum at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hlen, hmatch⟩
  have hlen_eq : rulers.length = n := beq_iff_eq.1 hlen
  subst hlen_eq
  cases hv : verifyRulersAux k maxScope rulers 0 0 with
  | none => rw [hv] at hmatch; cases hmatch
  | some pair =>
      rcases pair with ⟨sumLen, finalMask⟩
      rw [hv] at hmatch
      have hsum_eq : sumLen = targetSum := beq_iff_eq.1 hmatch
      rcases verifyRulersAux_sound k maxScope rulers 0 0 sumLen finalMask hv with
        ⟨A, hdts, hle, hsum, _, _⟩
      rw [Nat.zero_add, hsum_eq] at hsum
      exact ⟨A, ⟨hdts, hle⟩, hsum⟩

/-- **Soundness of `checkNormalizedDTS`**: if `checkNormalizedDTS n k maxScope` reduces to `true`,
then there exists a genuine `(n, k)`-Difference Triangle Set of scope at most `maxScope`. -/
theorem exists_dts_of_checkNormalizedDTS
    {n k maxScope : Nat} {rulers : List (List Nat)}
    (h : checkNormalizedDTS n k maxScope rulers = true) :
    ∃ A : Fin n → NormalizedRuler k, IsBoundedScopeDTS maxScope A := by
  unfold checkNormalizedDTS at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hlen, hisSome⟩
  have hlen_eq : rulers.length = n := beq_iff_eq.1 hlen
  subst hlen_eq
  cases hv : verifyRulersAux k maxScope rulers 0 0 with
  | none => rw [hv] at hisSome; cases hisSome
  | some pair =>
      rcases pair with ⟨sumLen, finalMask⟩
      rcases verifyRulersAux_sound k maxScope rulers 0 0 sumLen finalMask hv with
        ⟨A, hdts, hle, _, _, _⟩
      exact ⟨A, hdts, hle⟩

/-- **Soundness of `checkPerfectDTS`**: if `checkPerfectDTS n k` reduces to `true`, then there
exists a perfect `(n, k)`-Difference Triangle Set. -/
theorem exists_perfectDTS_of_checkPerfectDTS
    {n k : Nat} {rulers : List (List Nat)}
    (h : checkPerfectDTS n k rulers = true) :
    ∃ A : Fin n → NormalizedRuler k, IsPerfectDTS A :=
  exists_dts_of_checkNormalizedDTS h

/-- **Soundness of `checkPerfectDTSWithSum`**: if `checkPerfectDTSWithSum n k targetSum` reduces to
`true`, then there exists a perfect `(n, k)`-Difference Triangle Set with sum-of-lengths
`targetSum`. -/
theorem exists_perfectDTS_with_sum_of_checkPerfectDTSWithSum
    {n k targetSum : Nat} {rulers : List (List Nat)}
    (h : checkPerfectDTSWithSum n k targetSum rulers = true) :
    ∃ A : Fin n → NormalizedRuler k, IsPerfectDTS A ∧ dtsSumOfLengths A = targetSum :=
  exists_dts_with_sum_of_checkNormalizedDTSWithSum h

/-! ## Equivalence Bridges: Optical Orthogonal Codes and Cyclic Perfect Difference Families -/

/-- Support set in `ZMod N` of the `(k + 1)`-weight codeword induced by a normalized ruler `r`. -/
def rulerCodeword (N : Nat) {k : Nat} (r : NormalizedRuler k) : Finset (ZMod N) :=
  Finset.univ.image (fun i : Fin (k + 1) => ((r.marks i : Nat) : ZMod N))

/-- An `(N, w, 1)`-Optical Orthogonal Code (OOC) represented as `n` weight-`w` subsets of `ZMod N`:
every codeword has cardinality `w`, every cyclic nontrivial self-shift overlaps in at most `1`
position (`λ_a ≤ 1`), and every cyclic shift of distinct codewords overlaps in at most `1`
position (`λ_c ≤ 1`). -/
def IsOpticalOrthogonalCode {n : Nat} (N w : Nat) (C : Fin n → Finset (ZMod N)) : Prop :=
  (∀ r : Fin n, (C r).card = w) ∧
  (∀ (r : Fin n) (τ : ZMod N), τ ≠ 0 →
    ((C r).filter (fun x => x + τ ∈ C r)).card ≤ 1) ∧
  (∀ (r₁ r₂ : Fin n) (τ : ZMod N), r₁ ≠ r₂ →
    ((C r₁).filter (fun x => x + τ ∈ C r₂)).card ≤ 1)

private theorem nat_eq_of_zmod_cast_eq {N a b : Nat} (ha : a < N) (hb : b < N)
    (heq : ((a : Nat) : ZMod N) = ((b : Nat) : ZMod N)) : a = b := by
  have : NeZero N := ⟨by omega⟩
  have hva : ((a : Nat) : ZMod N).val = a := ZMod.val_natCast_of_lt ha
  have hvb : ((b : Nat) : ZMod N).val = b := ZMod.val_natCast_of_lt hb
  rw [heq] at hva
  omega

/-- **DTS-to-OOC Construction**: every `(n, k)`-DTS of scope `≤ maxScope` induces an
`(N, k + 1, 1)`-Optical Orthogonal Code of size `n` for every length `N ≥ 2 * maxScope + 1`
(in particular at the minimum strict-OOC length `N = 2 * maxScope + 1`). -/
theorem ooc_of_boundedScopeDTS {n k maxScope N : Nat} {A : Fin n → NormalizedRuler k}
    (hdts : IsBoundedScopeDTS maxScope A) (hN : 2 * maxScope + 1 ≤ N) :
    IsOpticalOrthogonalCode N (k + 1) (fun r => rulerCodeword N (A r)) := by
  have hmark_inj : ∀ r : Fin n, Function.Injective (fun i : Fin (k + 1) => (((A r).marks i : Nat) : ZMod N)) := by
    intro r i j hij
    have hi : (A r).marks i < N := by
      have h1 := (A r).marks_le_scope i
      have h2 := hdts.2 r
      omega
    have hj : (A r).marks j < N := by
      have h1 := (A r).marks_le_scope j
      have h2 := hdts.2 r
      omega
    exact (A r).marks_injective (nat_eq_of_zmod_cast_eq hi hj hij)
  refine ⟨?_, ?_, ?_⟩
  · intro r
    unfold rulerCodeword
    rw [Finset.card_image_of_injective _ (hmark_inj r), Finset.card_univ, Fintype.card_fin]
  · intro r τ hτ
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    rw [Finset.mem_filter] at hx hy
    rcases hx with ⟨hxC, hxShift⟩
    rcases hy with ⟨hyC, hyShift⟩
    unfold rulerCodeword at hxC hyC hxShift hyShift
    rw [Finset.mem_image] at hxC hyC hxShift hyShift
    rcases hxC with ⟨i₁, _, rfl⟩
    rcases hyC with ⟨j₁, _, rfl⟩
    rcases hxShift with ⟨i₂, _, hi₂⟩
    rcases hyShift with ⟨j₂, _, hj₂⟩
    by_contra hxy
    have hij₁ : i₁ ≠ j₁ := by
      rintro rfl
      exact hxy rfl
    -- Cross-add in ZMod N to eliminate τ without subtraction:
    -- ((A r).marks j₁ + (A r).marks i₂ : ZMod N) = ((A r).marks j₂ + (A r).marks i₁ : ZMod N)
    have hcross_zmod :
        ((((A r).marks j₁ + (A r).marks i₂ : Nat) : ZMod N)) =
          ((((A r).marks j₂ + (A r).marks i₁ : Nat) : ZMod N)) := by
      push_cast
      have h1 : (((A r).marks i₂ : Nat) : ZMod N) = (((A r).marks i₁ : Nat) : ZMod N) + τ := hi₂
      have h2 : (((A r).marks j₂ : Nat) : ZMod N) = (((A r).marks j₁ : Nat) : ZMod N) + τ := hj₂
      rw [h1, h2]
      ring
    have hsum1 : (A r).marks j₁ + (A r).marks i₂ < N := by
      have a1 := (A r).marks_le_scope j₁; have a2 := (A r).marks_le_scope i₂
      have b1 := hdts.2 r; omega
    have hsum2 : (A r).marks j₂ + (A r).marks i₁ < N := by
      have a1 := (A r).marks_le_scope j₂; have a2 := (A r).marks_le_scope i₁
      have b1 := hdts.2 r; omega
    have hcross_nat : (A r).marks j₁ + (A r).marks i₂ = (A r).marks j₂ + (A r).marks i₁ :=
      nat_eq_of_zmod_cast_eq hsum1 hsum2 hcross_zmod
    rcases lt_trichotomy i₁.1 j₁.1 with hlt | heq | hgt
    · have hm1 : (A r).marks i₁ < (A r).marks j₁ := (A r).strictMono hlt
      have hm2 : (A r).marks i₂ < (A r).marks j₂ := by omega
      have hlt2 : i₂.1 < j₂.1 := by
        by_contra hnot
        have hle : (A r).marks j₂ ≤ (A r).marks i₂ := (A r).mono (by omega)
        omega
      have hdiff : (A r).marks j₁ - (A r).marks i₁ = (A r).marks j₂ - (A r).marks i₂ := by omega
      rcases hdts.1 r r i₁ j₁ i₂ j₂ hlt hlt2 hdiff with ⟨_, hi_eq, _⟩
      subst hi_eq
      apply hτ
      have hzero : (((A r).marks i₁ : Nat) : ZMod N) + τ = (((A r).marks i₁ : Nat) : ZMod N) + 0 := by
        simpa using hi₂.symm
      exact add_left_cancel hzero
    · exact hij₁ (Fin.ext heq)
    · have hm1 : (A r).marks j₁ < (A r).marks i₁ := (A r).strictMono hgt
      have hm2 : (A r).marks j₂ < (A r).marks i₂ := by omega
      have hgt2 : j₂.1 < i₂.1 := by
        by_contra hnot
        have hle : (A r).marks i₂ ≤ (A r).marks j₂ := (A r).mono (by omega)
        omega
      have hdiff : (A r).marks i₁ - (A r).marks j₁ = (A r).marks i₂ - (A r).marks j₂ := by omega
      rcases hdts.1 r r j₁ i₁ j₂ i₂ hgt hgt2 hdiff with ⟨_, hj_eq, _⟩
      subst hj_eq
      apply hτ
      have hzero : (((A r).marks j₁ : Nat) : ZMod N) + τ = (((A r).marks j₁ : Nat) : ZMod N) + 0 := by
        simpa using hj₂.symm
      exact add_left_cancel hzero
  · intro r₁ r₂ τ hrne
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    rw [Finset.mem_filter] at hx hy
    rcases hx with ⟨hxC, hxShift⟩
    rcases hy with ⟨hyC, hyShift⟩
    unfold rulerCodeword at hxC hyC hxShift hyShift
    rw [Finset.mem_image] at hxC hyC hxShift hyShift
    rcases hxC with ⟨i₁, _, rfl⟩
    rcases hyC with ⟨j₁, _, rfl⟩
    rcases hxShift with ⟨i₂, _, hi₂⟩
    rcases hyShift with ⟨j₂, _, hj₂⟩
    by_contra hxy
    have hij₁ : i₁ ≠ j₁ := by
      rintro rfl
      exact hxy rfl
    have hcross_zmod :
        ((((A r₁).marks j₁ + (A r₂).marks i₂ : Nat) : ZMod N)) =
          ((((A r₂).marks j₂ + (A r₁).marks i₁ : Nat) : ZMod N)) := by
      push_cast
      rw [hi₂, hj₂]
      ring
    have hsum1 : (A r₁).marks j₁ + (A r₂).marks i₂ < N := by
      have a1 := (A r₁).marks_le_scope j₁; have a2 := (A r₂).marks_le_scope i₂
      have b1 := hdts.2 r₁; have b2 := hdts.2 r₂; omega
    have hsum2 : (A r₂).marks j₂ + (A r₁).marks i₁ < N := by
      have a1 := (A r₂).marks_le_scope j₂; have a2 := (A r₁).marks_le_scope i₁
      have b1 := hdts.2 r₂; have b2 := hdts.2 r₁; omega
    have hcross_nat : (A r₁).marks j₁ + (A r₂).marks i₂ = (A r₂).marks j₂ + (A r₁).marks i₁ :=
      nat_eq_of_zmod_cast_eq hsum1 hsum2 hcross_zmod
    rcases lt_trichotomy i₁.1 j₁.1 with hlt | heq | hgt
    · have hm1 : (A r₁).marks i₁ < (A r₁).marks j₁ := (A r₁).strictMono hlt
      have hm2 : (A r₂).marks i₂ < (A r₂).marks j₂ := by omega
      have hlt2 : i₂.1 < j₂.1 := by
        by_contra hnot
        have hle : (A r₂).marks j₂ ≤ (A r₂).marks i₂ := (A r₂).mono (by omega)
        omega
      have hdiff : (A r₁).marks j₁ - (A r₁).marks i₁ = (A r₂).marks j₂ - (A r₂).marks i₂ := by omega
      rcases hdts.1 r₁ r₂ i₁ j₁ i₂ j₂ hlt hlt2 hdiff with ⟨hr_eq, _, _⟩
      exact hrne hr_eq
    · exact hij₁ (Fin.ext heq)
    · have hm1 : (A r₁).marks j₁ < (A r₁).marks i₁ := (A r₁).strictMono hgt
      have hm2 : (A r₂).marks j₂ < (A r₂).marks i₂ := by omega
      have hgt2 : j₂.1 < i₂.1 := by
        by_contra hnot
        have hle : (A r₂).marks i₂ ≤ (A r₂).marks j₂ := (A r₂).mono (by omega)
        omega
      have hdiff : (A r₁).marks i₁ - (A r₁).marks j₁ = (A r₂).marks i₂ - (A r₂).marks j₂ := by omega
      rcases hdts.1 r₁ r₂ j₁ i₁ j₂ i₂ hgt hgt2 hdiff with ⟨hr_eq, _, _⟩
      exact hrne hr_eq

/-- Index of ordered distinct mark pairs `(a, b)` (`a ≠ b`) inside one base block of size `bSize`. -/
abbrev DistinctBlockPair (bSize : Nat) : Type :=
  { p : Fin bSize × Fin bSize // p.1 ≠ p.2 }

/-- A cyclic `(v, bSize, 1)`-Difference Family over `ZMod v`: every nonzero residue
`δ ∈ (ZMod v) \ {0}` has a unique modular representation `B r a - B r b` across all base blocks
`r : Fin n` and distinct positions `a ≠ b`. (When the base blocks arise from a perfect `(n, k)`-DTS
via `cyclicDifferenceFamily_of_perfectDTS`, their unreduced integer positive differences already
partition `{1, …, (v - 1) / 2}` by `isPerfectDTS_iff_covers_interval`, so they form both a
`(v, k + 1, 1)`-Perfect Difference Family in `ℕ` and a cyclic `(v, k + 1, 1)`-Difference Family in
`ZMod v`.) -/
def IsCyclicDifferenceFamily {n bSize : Nat} (v : Nat)
    (B : Fin n → Fin bSize → ZMod v) : Prop :=
  ∀ δ : ZMod v, δ ≠ 0 →
    ∃! idx : Fin n × DistinctBlockPair bSize,
      B idx.1 idx.2.1.1 - B idx.1 idx.2.1.2 = δ

/-- **Perfect-DTS-to-Cyclic-DF Theorem**: every perfect `(n, k)`-DTS `A` (`M = n k (k + 1) / 2`)
induces a cyclic `(2 M + 1, k + 1, 1)`-Difference Family in `ZMod (2 M + 1)` with base blocks
`B r i = (A r).marks i`. -/
theorem cyclicDifferenceFamily_of_perfectDTS {n k : Nat} {A : Fin n → NormalizedRuler k}
    (hperf : IsPerfectDTS A) :
    let v := 2 * dtsDifferenceCount n k + 1
    IsCyclicDifferenceFamily v (fun r i => (((A r).marks i : Nat) : ZMod v)) := by
  intro v δ hδ
  have hv_eq : v = 2 * dtsDifferenceCount n k + 1 := rfl
  let M := dtsDifferenceCount n k
  have : NeZero v := ⟨by omega⟩
  rcases (isPerfectDTS_iff_covers_interval A).1 hperf with ⟨hdts, hcov⟩
  -- Uniqueness helper first
  have huniq :
      ∀ (p₁ p₂ : Fin n × DistinctBlockPair (k + 1)),
        (((A p₁.1).marks p₁.2.1.1 : Nat) : ZMod v) - (((A p₁.1).marks p₁.2.1.2 : Nat) : ZMod v) =
          (((A p₂.1).marks p₂.2.1.1 : Nat) : ZMod v) - (((A p₂.1).marks p₂.2.1.2 : Nat) : ZMod v) →
        p₁ = p₂ := by
    rintro ⟨r₁, ⟨⟨a₁, b₁⟩, hne₁⟩⟩ ⟨r₂, ⟨⟨a₂, b₂⟩, hne₂⟩⟩ heq
    have hcross_zmod :
        ((((A r₁).marks a₁ + (A r₂).marks b₂ : Nat) : ZMod v)) =
          ((((A r₂).marks a₂ + (A r₁).marks b₁ : Nat) : ZMod v)) := by
      push_cast
      have hsub := heq
      -- Move terms across equality in the commutative ring ZMod v
      calc ((((A r₁).marks a₁ : Nat) : ZMod v) + (((A r₂).marks b₂ : Nat) : ZMod v))
          = ((((A r₁).marks a₁ : Nat) : ZMod v) - (((A r₁).marks b₁ : Nat) : ZMod v)) +
              ((((A r₁).marks b₁ : Nat) : ZMod v) + (((A r₂).marks b₂ : Nat) : ZMod v)) := by ring
        _ = ((((A r₂).marks a₂ : Nat) : ZMod v) - (((A r₂).marks b₂ : Nat) : ZMod v)) +
              ((((A r₁).marks b₁ : Nat) : ZMod v) + (((A r₂).marks b₂ : Nat) : ZMod v)) := by rw [hsub]
        _ = (((A r₂).marks a₂ : Nat) : ZMod v) + (((A r₁).marks b₁ : Nat) : ZMod v) := by ring
    have hs1 : (A r₁).marks a₁ + (A r₂).marks b₂ < v := by
      have m1 := (A r₁).marks_le_scope a₁; have m2 := (A r₂).marks_le_scope b₂
      have s1 := hperf.2 r₁; have s2 := hperf.2 r₂; omega
    have hs2 : (A r₂).marks a₂ + (A r₁).marks b₁ < v := by
      have m1 := (A r₂).marks_le_scope a₂; have m2 := (A r₁).marks_le_scope b₁
      have s1 := hperf.2 r₂; have s2 := hperf.2 r₁; omega
    have hcross_nat := nat_eq_of_zmod_cast_eq hs1 hs2 hcross_zmod
    rcases lt_trichotomy b₁.1 a₁.1 with hlt1 | heq1 | hgt1
    · have hm1 : (A r₁).marks b₁ < (A r₁).marks a₁ := (A r₁).strictMono hlt1
      have hm2 : (A r₂).marks b₂ < (A r₂).marks a₂ := by omega
      have hlt2 : b₂.1 < a₂.1 := by
        by_contra hnot
        have hle : (A r₂).marks a₂ ≤ (A r₂).marks b₂ := (A r₂).mono (by omega)
        omega
      have hdiff : (A r₁).marks a₁ - (A r₁).marks b₁ = (A r₂).marks a₂ - (A r₂).marks b₂ := by omega
      rcases hdts r₁ r₂ b₁ a₁ b₂ a₂ hlt1 hlt2 hdiff with ⟨hr, hb, ha⟩
      subst hr; subst hb; subst ha; rfl
    · exact absurd (Fin.ext heq1).symm hne₁
    · have hm1 : (A r₁).marks a₁ < (A r₁).marks b₁ := (A r₁).strictMono hgt1
      have hm2 : (A r₂).marks a₂ < (A r₂).marks b₂ := by omega
      have hgt2 : a₂.1 < b₂.1 := by
        by_contra hnot
        have hle : (A r₂).marks b₂ ≤ (A r₂).marks a₂ := (A r₂).mono (by omega)
        omega
      have hdiff : (A r₁).marks b₁ - (A r₁).marks a₁ = (A r₂).marks b₂ - (A r₂).marks a₂ := by omega
      rcases hdts r₁ r₂ a₁ b₁ a₂ b₂ hgt1 hgt2 hdiff with ⟨hr, ha, hb⟩
      subst hr; subst ha; subst hb; rfl
  -- Existence by splitting `1 ≤ δ.val ≤ M` vs `M + 1 ≤ δ.val ≤ 2 * M`
  let u := δ.val
  have hu_lt : u < v := ZMod.val_lt δ
  have hu_pos : 1 ≤ u := by
    have hne0 : u ≠ 0 := by
      intro h0
      exact hδ ((ZMod.val_eq_zero δ).1 h0)
    omega
  by_cases huM : u ≤ M
  · rcases (hcov u).1 ⟨hu_pos, huM⟩ with ⟨⟨r, ⟨⟨i, j⟩, hij⟩⟩, hdiff⟩
    have hne : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hij
    refine ⟨(r, ⟨(j, i), hne⟩), ?_, ?_⟩
    · dsimp [dtsDiffAt] at hdiff ⊢
      have hle_ij : (A r).marks i ≤ (A r).marks j := (A r).mono (Nat.le_of_lt hij)
      have hadd : (A r).marks i + u = (A r).marks j := by omega
      have hz : (((A r).marks j : Nat) : ZMod v) = (((A r).marks i : Nat) : ZMod v) + ((u : Nat) : ZMod v) := by
        rw [← hadd]; push_cast; rfl
      rw [hz, add_sub_cancel_left, ZMod.natCast_zmod_val]
    · intro y hy
      apply huniq
      dsimp at hy ⊢
      rw [hy]
      -- Re-prove equality of our witness to δ
      dsimp [dtsDiffAt] at hdiff
      have hle_ij : (A r).marks i ≤ (A r).marks j := (A r).mono (Nat.le_of_lt hij)
      have hadd : (A r).marks i + u = (A r).marks j := by omega
      have hz : (((A r).marks j : Nat) : ZMod v) = (((A r).marks i : Nat) : ZMod v) + ((u : Nat) : ZMod v) := by
        rw [← hadd]; push_cast; rfl
      rw [hz, add_sub_cancel_left, ZMod.natCast_zmod_val]
  · let d := v - u
    have hd_bounds : 1 ≤ d ∧ d ≤ M := by omega
    rcases (hcov d).1 hd_bounds with ⟨⟨r, ⟨⟨i, j⟩, hij⟩⟩, hdiff⟩
    have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
    have hwit : (((A r).marks i : Nat) : ZMod v) - (((A r).marks j : Nat) : ZMod v) = δ := by
      dsimp [dtsDiffAt] at hdiff
      have hle_ij : (A r).marks i ≤ (A r).marks j := (A r).mono (Nat.le_of_lt hij)
      have hadd : (A r).marks i + d = (A r).marks j := by omega
      have hud : u + d = v := by omega
      have hzero_v : (((u + d : Nat) : ZMod v)) = 0 := by
        rw [hud, ZMod.natCast_self]
      have hz : (((A r).marks j : Nat) : ZMod v) = (((A r).marks i : Nat) : ZMod v) + ((d : Nat) : ZMod v) := by
        rw [← hadd]; push_cast; rfl
      have hcast_u : ((u : Nat) : ZMod v) = δ := ZMod.natCast_zmod_val δ
      push_cast at hzero_v
      calc (((A r).marks i : Nat) : ZMod v) - (((A r).marks j : Nat) : ZMod v)
          = -(((d : Nat) : ZMod v)) + 0 := by rw [hz]; ring
        _ = -(((d : Nat) : ZMod v)) + (((u : Nat) : ZMod v) + ((d : Nat) : ZMod v)) := by
            rw [hzero_v]
        _ = δ := by rw [hcast_u]; ring
    exact ⟨(r, ⟨(i, j), hne⟩), hwit, fun y hy => huniq y _ (hy.trans hwit.symm)⟩

end TruthMines.Core.Combinatorics.DifferencePacking
