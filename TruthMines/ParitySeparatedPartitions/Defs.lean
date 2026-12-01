import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fintype.Card

/-!
# Parity-Separated Integer Partitions: Core Definitions

Core data structures, predicates, finite sets, and counting functions for parity-separated
integer partitions following Andrews (2018), Bringmann–Jennings-Shaffer, and
Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`).

## Main definitions

* `Convention`: `.bw` (Ballantine–Welch, allowing single-parity partitions of either block) vs.
  `.andrews` (Convention (A), stated by Bringmann–Jennings-Shaffer and used by Andrews and
  Mahanta–Saikia–Sarma, requiring a nonempty lower part block except when the subscript is `eu`).
* `Parity`, `Multiplicity`: type-safe specifications making same-parity separation
  unrepresentable via `Parity.flip`.
* `separatedPred`, `separatedFinset`, `separatedCount`: unified parameterized definitions.
* Named finsets and counts `Q_od_eu`/`q_od_eu`, `Q_ed_ou`/`q_ed_ou`, `Q_eu_od`/`q_eu_od`,
  `P_ou_ed`/`p_ou_ed`, `P_ed_ou`/`p_ed_ou`, plus classical counts `partCount`,
  `oddPartCount`, `oddPartGeThreeCount`, `noOnePartCount`.
* `evenPartsEquiv`: exact doubling/halving equivalence between `Nat.Partition m` and
  all-even partitions of `2 * m`.
-/

set_option autoImplicit false

namespace TruthMines.ParitySeparatedPartitions

/-- Convention for whether the lower-parity block may be empty. -/
inductive Convention
  | bw
  | andrews
  deriving DecidableEq, Repr

/-- Parity class of a partition part. -/
inductive Parity
  | even
  | odd
  deriving DecidableEq, Repr

/-- Opposite parity class, ensuring upper and lower blocks always have opposite parity. -/
def Parity.flip : Parity → Parity
  | .even => .odd
  | .odd => .even

@[simp]
theorem Parity.flip_even : Parity.even.flip = .odd := rfl

@[simp]
theorem Parity.flip_odd : Parity.odd.flip = .even := rfl

@[simp]
theorem Parity.flip_flip (p : Parity) : p.flip.flip = p := by
  cases p <;> rfl

/-- Predicate expressing that `k` has parity `p`. -/
def Parity.matches : Parity → ℕ → Prop
  | .even, k => Even k
  | .odd, k => Odd k

@[simp]
theorem Parity.matches_even (k : ℕ) : Parity.even.matches k ↔ Even k := Iff.rfl

@[simp]
theorem Parity.matches_odd (k : ℕ) : Parity.odd.matches k ↔ Odd k := Iff.rfl

instance (p : Parity) (k : ℕ) : Decidable (p.matches k) :=
  match p with
  | .even => inferInstanceAs (Decidable (Even k))
  | .odd => decidable_of_iff (¬ Even k) Nat.not_even_iff_odd

@[simp]
theorem Parity.matches_flip (p : Parity) (k : ℕ) : p.flip.matches k ↔ ¬ p.matches k := by
  cases p
  · simp [Nat.not_even_iff_odd]
  · simp [Nat.not_odd_iff_even]

/-- Multiplicity constraint for a parity block. -/
inductive Multiplicity
  | unrestricted
  | distinct
  deriving DecidableEq, Repr

/-- The multiset of parts of `p` having parity `par`. -/
def partsOfParity (par : Parity) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  p.parts.filter (fun k => par.matches k)

@[simp]
theorem mem_partsOfParity {par : Parity} {n : ℕ} {p : Nat.Partition n} {k : ℕ} :
    k ∈ partsOfParity par p ↔ k ∈ p.parts ∧ par.matches k := by
  simp [partsOfParity]

theorem partsOfParity_add_flip (par : Parity) {n : ℕ} (p : Nat.Partition n) :
    partsOfParity par p + partsOfParity par.flip p = p.parts := by
  have hflip :
      partsOfParity par.flip p = p.parts.filter (fun k => ¬ par.matches k) := by
    unfold partsOfParity
    refine Multiset.filter_congr fun k _ => ?_
    exact par.matches_flip k
  rw [hflip]
  exact Multiset.filter_add_not (fun k => par.matches k) p.parts

theorem partsOfParity_sum_add_flip (par : Parity) {n : ℕ} (p : Nat.Partition n) :
    (partsOfParity par p).sum + (partsOfParity par.flip p).sum = n := by
  rw [← Multiset.sum_add, partsOfParity_add_flip, p.parts_sum]

/-- Whether a multiset satisfies the multiplicity constraint `m`. -/
def satisfiesMult (m : Multiplicity) (s : Multiset ℕ) : Prop :=
  match m with
  | .unrestricted => True
  | .distinct => s.Nodup

instance (m : Multiplicity) (s : Multiset ℕ) : Decidable (satisfiesMult m s) :=
  match m with
  | .unrestricted => isTrue trivial
  | .distinct => inferInstanceAs (Decidable s.Nodup)

@[simp]
theorem satisfiesMult_unrestricted (s : Multiset ℕ) :
    satisfiesMult .unrestricted s ↔ True := Iff.rfl

@[simp]
theorem satisfiesMult_distinct (s : Multiset ℕ) :
    satisfiesMult .distinct s ↔ s.Nodup := Iff.rfl

/-- Unified predicate for parity-separated partitions.
Upper parts have parity `lowerParity.flip` and multiplicity `upperMult`;
lower parts have parity `lowerParity` and multiplicity `lowerMult`;
every lower part is strictly smaller than every upper part. -/
def separatedPred (lowerParity : Parity) (upperMult lowerMult : Multiplicity)
    (conv : Convention) (nonUnitary : Bool) {n : ℕ} (p : Nat.Partition n) : Prop :=
  let U := partsOfParity lowerParity.flip p
  let L := partsOfParity lowerParity p
  satisfiesMult upperMult U ∧
  satisfiesMult lowerMult L ∧
  (∀ u ∈ U, ∀ l ∈ L, l < u) ∧
  (nonUnitary = true → 1 ∉ p.parts) ∧
  (conv = .andrews → ¬ (lowerParity = .even ∧ lowerMult = .unrestricted) → L ≠ 0)

instance (lowerParity : Parity) (upperMult lowerMult : Multiplicity)
    (conv : Convention) (nonUnitary : Bool) (n : ℕ) :
    DecidablePred (separatedPred lowerParity upperMult lowerMult conv nonUnitary (n := n)) := by
  intro p
  unfold separatedPred
  infer_instance

/-- Finset of parity-separated partitions of `n` matching the given specification. -/
def separatedFinset (lowerParity : Parity) (upperMult lowerMult : Multiplicity)
    (conv : Convention) (nonUnitary : Bool) (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (separatedPred lowerParity upperMult lowerMult conv nonUnitary)

/-- Count of parity-separated partitions of `n` matching the given specification. -/
def separatedCount (lowerParity : Parity) (upperMult lowerMult : Multiplicity)
    (conv : Convention) (nonUnitary : Bool) (n : ℕ) : ℕ :=
  (separatedFinset lowerParity upperMult lowerMult conv nonUnitary n).card

/-! ### Named Parity-Separated Partition Finsets and Counts -/

/-- Partitions of `n` without `1`s: unrestricted even parts above distinct odd parts. -/
def Q_od_eu (conv : Convention) (n : ℕ) : Finset (Nat.Partition n) :=
  separatedFinset .odd .unrestricted .distinct conv true n

/-- Partitions of `n` without `1`s: unrestricted odd parts above distinct even parts. -/
def Q_ed_ou (conv : Convention) (n : ℕ) : Finset (Nat.Partition n) :=
  separatedFinset .even .unrestricted .distinct conv true n

/-- Partitions of `n` without `1`s: distinct odd parts above unrestricted even parts. -/
def Q_eu_od (conv : Convention) (n : ℕ) : Finset (Nat.Partition n) :=
  separatedFinset .even .distinct .unrestricted conv true n

/-- Partitions of `n` (allowing `1`s): distinct even parts above unrestricted odd parts. -/
def P_ou_ed (conv : Convention) (n : ℕ) : Finset (Nat.Partition n) :=
  separatedFinset .odd .distinct .unrestricted conv false n

/-- Partitions of `n` (allowing `1`s): unrestricted odd parts above distinct even parts. -/
def P_ed_ou (conv : Convention) (n : ℕ) : Finset (Nat.Partition n) :=
  separatedFinset .even .unrestricted .distinct conv false n

/-- Count corresponding to `Q_od_eu`. -/
def q_od_eu (conv : Convention) (n : ℕ) : ℕ := (Q_od_eu conv n).card

/-- Count corresponding to `Q_ed_ou`. -/
def q_ed_ou (conv : Convention) (n : ℕ) : ℕ := (Q_ed_ou conv n).card

/-- Count corresponding to `Q_eu_od`. -/
def q_eu_od (conv : Convention) (n : ℕ) : ℕ := (Q_eu_od conv n).card

/-- Count corresponding to `P_ou_ed`. -/
def p_ou_ed (conv : Convention) (n : ℕ) : ℕ := (P_ou_ed conv n).card

/-- Count corresponding to `P_ed_ou`. -/
def p_ed_ou (conv : Convention) (n : ℕ) : ℕ := (P_ed_ou conv n).card

/-! ### Classical Partition Counts -/

/-- Total number of integer partitions of `n`. -/
def partCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Number of partitions of `n` into odd parts. -/
def oddPartCount (n : ℕ) : ℕ := (Nat.Partition.odds n).card

/-- Finset of partitions of `n` into odd parts `≥ 3` (equivalently, odd parts without `1`). -/
def oddPartGeThree (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter (fun p => 1 ∉ p.parts)

/-- Number of partitions of `n` into odd parts `≥ 3`. -/
def oddPartGeThreeCount (n : ℕ) : ℕ := (oddPartGeThree n).card

/-- Finset of partitions of `n` containing no part equal to `1`. -/
def noOneParts (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p => 1 ∉ p.parts)

/-- Number of partitions of `n` containing no part equal to `1`. -/
def noOnePartCount (n : ℕ) : ℕ := (noOneParts n).card

/-! ### Doubling/Halving Equivalence for All-Even Partitions -/

/-- Exact equivalence between partitions of `m` and partitions of `2 * m` into all even parts,
given by doubling and halving each part. -/
def evenPartsEquiv (m : ℕ) :
    Nat.Partition m ≃ {p : Nat.Partition (2 * m) // ∀ i ∈ p.parts, Even i} where
  toFun p :=
    ⟨{ parts := p.parts.map (2 * ·)
       parts_pos := by
         intro i hi
         rcases Multiset.mem_map.mp hi with ⟨k, hk, rfl⟩
         have hkpos : 0 < k := p.parts_pos hk
         omega
       parts_sum := by
         rw [Multiset.sum_map_mul_left]
         simp [p.parts_sum] },
     by
       intro i hi
       rcases Multiset.mem_map.mp hi with ⟨k, _, rfl⟩
       exact even_two_mul k⟩
  invFun q :=
    { parts := q.1.parts.map (· / 2)
      parts_pos := by
        intro k hk
        rcases Multiset.mem_map.mp hk with ⟨i, hi, rfl⟩
        have hipos : 0 < i := q.1.parts_pos hi
        rcases q.2 i hi with ⟨r, hr⟩
        omega
      parts_sum := by
        have hdouble : 2 * (q.1.parts.map (· / 2)).sum = 2 * m := by
          rw [← Multiset.sum_map_mul_left]
          have hmap : q.1.parts.map (fun i => 2 * (i / 2)) = q.1.parts := by
            conv_rhs => rw [← Multiset.map_id q.1.parts]
            refine Multiset.map_congr rfl fun i hi => ?_
            rcases q.2 i hi with ⟨r, hr⟩
            dsimp
            omega
          rw [hmap, q.1.parts_sum]
        omega }
  left_inv p := by
    apply Nat.Partition.ext
    simp [Multiset.map_map]
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    simp only [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id q.1.parts]
    refine Multiset.map_congr rfl fun i hi => ?_
    rcases q.2 i hi with ⟨r, hr⟩
    dsimp
    omega

/-! ### Convention and Structural Identities -/

/-- Under Andrews' convention, `P_ed_ou` already forces `1 ∉ p.parts`, because the required
lower even part is at least `2` and every upper odd part is strictly larger. -/
theorem p_ed_ou_andrews_eq_q_ed_ou_andrews (n : ℕ) :
    p_ed_ou .andrews n = q_ed_ou .andrews n := by
  unfold p_ed_ou q_ed_ou P_ed_ou Q_ed_ou separatedFinset
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, separatedPred, Parity.flip_even,
    satisfiesMult_unrestricted, satisfiesMult_distinct, true_and, Bool.false_eq_true,
    false_implies, forall_const, reduceCtorEq, and_false, not_false_eq_true, ne_eq]
  constructor
  · rintro ⟨hLnodup, hsep, hLne⟩
    refine ⟨hLnodup, hsep, ?_, hLne⟩
    intro h1
    obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero hLne
    have hl_mem : l ∈ p.parts ∧ Even l := by
      simpa [mem_partsOfParity] using hl
    have hl_pos : 0 < l := p.parts_pos hl_mem.1
    rcases hl_mem.2 with ⟨r, hr⟩
    have h1U : 1 ∈ partsOfParity .odd p := by
      rw [mem_partsOfParity]
      exact ⟨h1, by simp⟩
    have hlt : l < 1 := hsep 1 h1U l hl
    omega
  · rintro ⟨hLnodup, hsep, _, hLne⟩
    exact ⟨hLnodup, hsep, hLne⟩

/-- For `Q_eu_od`, the BW and Andrews conventions agree identically. -/
theorem q_eu_od_bw_eq_andrews (n : ℕ) :
    q_eu_od .bw n = q_eu_od .andrews n := by
  unfold q_eu_od Q_eu_od separatedFinset
  congr 1
  ext p
  simp [separatedPred]

/-- Helper: a partition of `n` has no odd parts iff all its parts are even. -/
private theorem partsOfParity_odd_eq_zero_iff {n : ℕ} (p : Nat.Partition n) :
    partsOfParity .odd p = 0 ↔ ∀ i ∈ p.parts, Even i := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h i hi
    by_contra hne
    exact h i (mem_partsOfParity.mpr ⟨hi, Nat.not_even_iff_odd.mp hne⟩)
  · intro h i hi
    rcases mem_partsOfParity.mp hi with ⟨hip, hodd⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (h i hip)

/-- Helper: a partition of `n` has no even parts iff all its parts are odd (i.e. `p ∈ odds n`). -/
private theorem partsOfParity_even_eq_zero_iff {n : ℕ} (p : Nat.Partition n) :
    partsOfParity .even p = 0 ↔ p ∈ Nat.Partition.odds n := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_partsOfParity, Parity.matches_even, not_and]

/-- For `2 * m` (`m ≥ 1`), `Q_od_eu .bw` splits into `Q_od_eu .andrews` plus all-even partitions
(counted by `partCount m`). -/
theorem q_od_eu_bw_eq_andrews_add_even {m : ℕ} (_hm : 1 ≤ m) :
    q_od_eu .bw (2 * m) = q_od_eu .andrews (2 * m) + partCount m := by
  unfold q_od_eu
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Q_od_eu .bw (2 * m)) (p := fun p => partsOfParity .odd p ≠ 0)
  rw [← hsplit]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Q_od_eu, separatedFinset, Finset.mem_univ, true_and,
      separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
      forall_const, reduceCtorEq, false_implies, and_true, false_and, not_false_eq_true, ne_eq]
    tauto
  · have hfilter :
        (Q_od_eu .bw (2 * m)).filter (fun p => ¬ partsOfParity .odd p ≠ 0) =
          Finset.univ.filter (fun p : Nat.Partition (2 * m) => ∀ i ∈ p.parts, Even i) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Q_od_eu, separatedFinset,
        separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
        forall_const, reduceCtorEq, false_implies, and_true]
      constructor
      · intro h
        exact (partsOfParity_odd_eq_zero_iff p).mp h.2
      · intro heven
        have hL0 : partsOfParity .odd p = 0 := (partsOfParity_odd_eq_zero_iff p).mpr heven
        refine ⟨⟨?_, ?_, ?_⟩, hL0⟩
        · simp [hL0]
        · intro u _ l hl
          simp [hL0] at hl
        · intro h1
          have h1e : Even 1 := heven 1 h1
          exact Nat.not_even_one h1e
    rw [hfilter, partCount]
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (evenPartsEquiv m)).symm

/-- For `m ≥ 4`, `Q_od_eu .andrews (2 * m)` is nonempty (witnessed by `{3, 2 * m - 3}`),
so `partCount m + 1 ≤ q_od_eu .bw (2 * m)`. -/
theorem q_od_eu_bw_ge_partCount_succ {m : ℕ} (hm : 4 ≤ m) :
    partCount m + 1 ≤ q_od_eu .bw (2 * m) := by
  rw [q_od_eu_bw_eq_andrews_add_even (by omega)]
  suffices h : 1 ≤ q_od_eu .andrews (2 * m) by omega
  unfold q_od_eu
  refine Finset.one_le_card.mpr ?_
  let p : Nat.Partition (2 * m) :=
    { parts := 3 ::ₘ {2 * m - 3}
      parts_pos := by
        intro i hi
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hi
        omega
      parts_sum := by
        simp only [Multiset.sum_cons, Multiset.sum_singleton]
        omega }
  refine ⟨p, ?_⟩
  have hodd3 : Odd 3 := ⟨1, by omega⟩
  have hodd2 : Odd (2 * m - 3) := ⟨m - 2, by omega⟩
  have hL : partsOfParity .odd p = 3 ::ₘ {2 * m - 3} := by
    unfold partsOfParity
    refine Multiset.filter_eq_self.mpr fun k hk => ?_
    simp only [p, Multiset.mem_cons, Multiset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hodd3
    · exact hodd2
  have hU : partsOfParity .even p = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro k hk
    rcases mem_partsOfParity.mp hk with ⟨hkp, hke⟩
    simp only [p, Multiset.mem_cons, Multiset.mem_singleton] at hkp
    rcases hkp with rfl | rfl
    · exact (Nat.not_even_iff_odd.mpr hodd3) hke
    · exact (Nat.not_even_iff_odd.mpr hodd2) hke
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq, hU, hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Multiset.nodup_cons]
    refine ⟨?_, Multiset.nodup_singleton _⟩
    simp only [Multiset.mem_singleton]
    omega
  · intro u hu
    simp at hu
  · simp only [p, Multiset.mem_cons, Multiset.mem_singleton]
    omega
  · simp

/-- For `n ≥ 1`, `Q_ed_ou .bw n` splits into `Q_ed_ou .andrews n` plus partitions into odd parts
at least `3`. -/
theorem q_ed_ou_bw_eq_andrews_add_oddGeThree {n : ℕ} (_hn : 1 ≤ n) :
    q_ed_ou .bw n = q_ed_ou .andrews n + oddPartGeThreeCount n := by
  unfold q_ed_ou oddPartGeThreeCount
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Q_ed_ou .bw n) (p := fun p => partsOfParity .even p ≠ 0)
  rw [← hsplit]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Q_ed_ou, separatedFinset, Finset.mem_univ, true_and,
      separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
      forall_const, reduceCtorEq, false_implies, and_true, and_false, not_false_eq_true, ne_eq]
    tauto
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Q_ed_ou, separatedFinset,
      separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
      forall_const, reduceCtorEq, false_implies, and_true, oddPartGeThree]
    constructor
    · rintro ⟨⟨_, _, hno1⟩, hL0⟩
      exact ⟨(partsOfParity_even_eq_zero_iff p).mp hL0, hno1⟩
    · rintro ⟨hodd, hno1⟩
      have hL0 : partsOfParity .even p = 0 := (partsOfParity_even_eq_zero_iff p).mpr hodd
      refine ⟨⟨?_, ?_, hno1⟩, hL0⟩
      · simp [hL0]
      · intro u _ l hl
        simp [hL0] at hl

/-- For `n ≥ 1`, `P_ed_ou .bw n` splits into `P_ed_ou .andrews n` plus partitions into odd parts. -/
theorem p_ed_ou_bw_eq_andrews_add_odd {n : ℕ} (_hn : 1 ≤ n) :
    p_ed_ou .bw n = p_ed_ou .andrews n + oddPartCount n := by
  unfold p_ed_ou oddPartCount
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := P_ed_ou .bw n) (p := fun p => partsOfParity .even p ≠ 0)
  rw [← hsplit]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, P_ed_ou, separatedFinset, Finset.mem_univ, true_and,
      separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
      Bool.false_eq_true, false_implies, forall_const, reduceCtorEq, and_true, and_false,
      not_false_eq_true, ne_eq]
    tauto
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, P_ed_ou, separatedFinset,
      separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
      Bool.false_eq_true, false_implies, reduceCtorEq, and_true]
    constructor
    · rintro ⟨_, hL0⟩
      exact (partsOfParity_even_eq_zero_iff p).mp hL0
    · intro hodd
      have hL0 : partsOfParity .even p = 0 := (partsOfParity_even_eq_zero_iff p).mpr hodd
      refine ⟨⟨?_, ?_⟩, hL0⟩
      · simp [hL0]
      · intro u _ l hl
        simp [hL0] at hl

/-- For `n ≥ 1`, odd partitions split into those without `1` and those containing `1`
(which biject with odd partitions of `n - 1`). -/
theorem oddPartGeThreeCount_add_oddPartCount_pred {n : ℕ} (hn : 1 ≤ n) :
    oddPartGeThreeCount n + oddPartCount (n - 1) = oddPartCount n := by
  unfold oddPartGeThreeCount oddPartCount oddPartGeThree
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Nat.Partition.odds n) (p := fun p => 1 ∉ p.parts)
  rw [← hsplit]
  congr 1
  symm
  refine Finset.card_bij
    (fun p hp =>
      Nat.Partition.partitionWithPartEquiv (a := 1) le_rfl hn
        ⟨p, of_not_not (Finset.mem_filter.mp hp).2⟩)
    ?hi ?inj ?surj
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hodd, _⟩
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.Partition.partitionWithPartEquiv_apply_parts] at hodd ⊢
    intro i hi
    exact hodd i (Multiset.erase_subset 1 p.parts hi)
  · intro p₁ hp₁ p₂ hp₂ h
    have heq := (Nat.Partition.partitionWithPartEquiv (a := 1) le_rfl hn).injective h
    exact congrArg Subtype.val heq
  · intro q hq
    let r := (Nat.Partition.partitionWithPartEquiv (a := 1) le_rfl hn).symm q
    refine ⟨r.1, ?_, by simp [r]⟩
    rw [Finset.mem_filter]
    refine ⟨?_, not_not.mpr r.2⟩
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and, r, Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hq ⊢
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hiq
    · exact Nat.not_even_one
    · exact hq i hiq

/-- For odd integers `2 * m + 1`, every partition must contain at least one odd part,
so `Q_od_eu .bw (2 * m + 1) = Q_od_eu .andrews (2 * m + 1)`. -/
theorem q_od_eu_bw_eq_andrews_odd (m : ℕ) :
    q_od_eu .bw (2 * m + 1) = q_od_eu .andrews (2 * m + 1) := by
  unfold q_od_eu Q_od_eu separatedFinset
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, separatedPred, Parity.flip_odd,
    satisfiesMult_unrestricted, satisfiesMult_distinct, forall_const, reduceCtorEq, false_implies,
    and_true, false_and, not_false_eq_true, ne_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, ?_⟩
    intro hL0
    have heven : ∀ i ∈ p.parts, Even i := (partsOfParity_odd_eq_zero_iff p).mp hL0
    have hsum : Even p.parts.sum := by
      have : ∀ s : Multiset ℕ, (∀ i ∈ s, Even i) → Even s.sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; exact Even.zero
        | cons a s ih =>
          intro hs
          rw [Multiset.sum_cons]
          exact (hs a (Multiset.mem_cons_self a s)).add
            (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      exact this p.parts heven
    rw [p.parts_sum] at hsum
    rcases hsum with ⟨k, hk⟩
    omega
  · rintro ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩

end TruthMines.ParitySeparatedPartitions
