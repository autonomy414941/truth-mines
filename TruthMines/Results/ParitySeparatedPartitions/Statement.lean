module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Statements for Parity-Separated Integer Partitions

Defines `Convention`, `Parity`, `Multiplicity`, `partsOfParity`, `satisfiesMult`, `separatedPred`,
`separatedFinset`, `separatedCount`, the five named parity-separated partition finsets and counts
(`Q_od_eu`/`q_od_eu`, `Q_ed_ou`/`q_ed_ou`, `Q_eu_od`/`q_eu_od`, `P_ou_ed`/`p_ou_ed`,
`P_ed_ou`/`p_ed_ou`), and `partCount`, together with the ten settled headline claims resolving
Conjectures 10.1 and 10.3 and Remarks 10.2, 10.4, and 10.6 of Alanazi–Kalita–Mahanta–Saikia
(`arXiv:2611.38934v1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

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

/-- Predicate expressing that `k` has parity `p`. -/
def Parity.matches : Parity → ℕ → Prop
  | .even, k => Even k
  | .odd, k => Odd k

instance (p : Parity) (k : ℕ) : Decidable (p.matches k) :=
  match p with
  | .even => inferInstanceAs (Decidable (Even k))
  | .odd => decidable_of_iff (¬ Even k) Nat.not_even_iff_odd

/-- Multiplicity constraint for a parity block. -/
inductive Multiplicity
  | unrestricted
  | distinct
  deriving DecidableEq, Repr

/-- The multiset of parts of `p` having parity `par`. -/
def partsOfParity (par : Parity) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  p.parts.filter (fun k => par.matches k)

/-- Whether a multiset satisfies the multiplicity constraint `m`. -/
def satisfiesMult (m : Multiplicity) (s : Multiset ℕ) : Prop :=
  match m with
  | .unrestricted => True
  | .distinct => s.Nodup

instance (m : Multiplicity) (s : Multiset ℕ) : Decidable (satisfiesMult m s) :=
  match m with
  | .unrestricted => isTrue trivial
  | .distinct => inferInstanceAs (Decidable s.Nodup)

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

/-- Total number of integer partitions of `n`. -/
def partCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- **Conjecture 10.1 (first part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in the Ballantine–Welch convention, `q_ed_ou .bw n < q_od_eu .bw n` for every even `n > 6`. -/
def Claim.paritySeparatedEvenBiasBW : Prop :=
  ∀ n : ℕ, Even n → 6 < n → q_ed_ou .bw n < q_od_eu .bw n

/-- **Conjecture 10.1 (second part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in Convention (A), `q_od_eu .andrews n < q_ed_ou .andrews n` for every odd `n > 15`. -/
def Claim.paritySeparatedOddBiasAndrews : Prop :=
  ∀ n : ℕ, Odd n → 15 < n → q_od_eu .andrews n < q_ed_ou .andrews n

/-- **Conjecture 10.3 (first part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in Convention (A), `5 * q_od_eu .andrews n < q_eu_od .andrews n` for every even `n ≥ 2`. -/
def Claim.paritySeparatedRatioFiveEvenAndrews : Prop :=
  ∀ n : ℕ, Even n → 2 ≤ n → 5 * q_od_eu .andrews n < q_eu_od .andrews n

/-- **Conjecture 10.3 (second part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in the Ballantine–Welch convention, `2 * p_ed_ou .bw n < p_ou_ed .bw n` for `n = 23`
and every `n ≥ 25`. -/
def Claim.paritySeparatedRatioTwoBW : Prop :=
  ∀ n : ℕ, n = 23 ∨ 25 ≤ n → 2 * p_ed_ou .bw n < p_ou_ed .bw n

/-- **Unified Half-Weight Upper Bound for `q_ed_ou .bw`**:
`q_ed_ou .bw n ≤ partCount (n / 2)` for every `n ≥ 1`. -/
def Claim.paritySeparatedUpperHalfBoundBW : Prop :=
  ∀ n : ℕ, 1 ≤ n → q_ed_ou .bw n ≤ partCount (n / 2)

/-- **Odd-`n` Ratio-5 Threshold in Convention (A)** (Remark 10.6 of `arXiv:2611.38934v1`):
`5 * q_od_eu .andrews n < q_eu_od .andrews n` for every odd `n ≥ 61`. -/
def Claim.paritySeparatedRatioFiveOddAndrews : Prop :=
  ∀ n : ℕ, Odd n → 61 ≤ n → 5 * q_od_eu .andrews n < q_eu_od .andrews n

/-- **Even-`n` Comparison in Convention (A)** (Remark 10.2 of `arXiv:2611.38934v1`):
`q_od_eu .andrews n < q_ed_ou .andrews n` for every even `n ≥ 2`. -/
def Claim.paritySeparatedEvenBiasAndrews : Prop :=
  ∀ n : ℕ, Even n → 2 ≤ n → q_od_eu .andrews n < q_ed_ou .andrews n

/-- **Unified Ratio-5 Inequality in Convention (A)** for all `n ≥ 61` of either parity. -/
def Claim.paritySeparatedRatioFiveAllGe61Andrews : Prop :=
  ∀ n : ℕ, 61 ≤ n → 5 * q_od_eu .andrews n < q_eu_od .andrews n

/-- **Stronger Intermediate Bound** (Remark 10.4 of `arXiv:2611.38934v1`):
`4 * q_od_eu .andrews n < partCount (n / 2)` for every even `n ≥ 2`. -/
def Claim.paritySeparatedFourMulQOdEuLtPartCountHalf : Prop :=
  ∀ n : ℕ, Even n → 2 ≤ n → 4 * q_od_eu .andrews n < partCount (n / 2)

/-- **Sharp Boundary Witnesses** at `n = 6`, `n = 15`, and `n = 24`. -/
def Claim.paritySeparatedSharpBoundaryWitnesses : Prop :=
  q_od_eu .bw 6 = q_ed_ou .bw 6 ∧
  q_ed_ou .andrews 15 < q_od_eu .andrews 15 ∧
  p_ou_ed .bw 24 ≤ 2 * p_ed_ou .bw 24

end TruthMines.Results.ParitySeparatedPartitions
