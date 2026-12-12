import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec
import Mathlib.Computability.RE
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exact Computability Reduction and Cyclotomic Torsion Bound for `SkolemProblem`

Formalizes `SkolemProblem.lean` from Levent Alpöge's December 7, 2026 release verbatim (`tower`,
`recStep`, `recSeq`, `SkolemBound`, `recSeqList`, `SkolemDecidable`, `SkolemZeroSet`,
`IsLinearRecurrence`, `recurrenceCharPoly`, `IsSimpleRecurrence`, `torsionBound`,
`ZerosPeriodicFrom`, `skolemPeriod`, `SkolemZerosPeriodic`, `skolemExplicit`,
`skolemBound_explicit`, `computable_skolemExplicit`, `skolemZerosPeriodic_explicit`,
`PositivityThresholdWith`, `PositivityFiniteWith`, `recurrenceStep`, `listRecurrence`,
`IsSimpleList`, `positivityDecision`, `signsExplicit`, `positivity_explicit`, and the 7-conjunct
`SkolemStatement`) and proves three unconditional theorems with zero weakening of quantifiers or
explicit bounds:

1. **Unconditional Settlement of `computable_skolemExplicit` (`primrec₂_skolemExplicit`,
   `computable_skolemExplicit_holds`)**:
   Proves `Primrec Nat.factorial`, `Primrec (skolemTower h)`, `Primrec skolemPeriod`,
   `Primrec₂ skolemExplicit`, and `Primrec₂ signsExplicit`, settling the 4th top-level conjunct
   `computable_skolemExplicit` of `SkolemProblem.Statement` outright.
2. **Exact Equivalence Eliminating All Four Computability/Decidability Conjuncts
   (`skolemZerosPeriodic_implies_skolemZeroSet`, `skolemZeroSet_implies_skolemDecidable`,
   `skolemBound_implies_skolemDecidable`, `positivity_explicit_implies_positivityDecision`,
   `skolemStatement_iff_arithmetic_bounds`)**:
   Proves full `Primrec` closure for `ℤ` arithmetic, `recSeqList`, and `listRecurrence`, showing:
   - `skolemZerosPeriodic_explicit → SkolemZeroSet`,
   - `SkolemZeroSet → SkolemDecidable` (and independently `skolemBound_explicit → SkolemDecidable`),
   - `positivity_explicit → positivityDecision`,
   and therefore the exact logical equivalence
   `SkolemStatement ↔ skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit`.
3. **Sharp Euler Totient Root-of-Unity Bound Explaining `torsionBound` and `skolemPeriod`
   (`le_two_mul_totient_sq`, `totient_le_implies_le_torsionBound`,
   `totient_le_factorial_implies_dvd_skolemPeriod`)**:
   Proves `m ≤ 2 * (Nat.totient m) ^ 2` for every `m ≥ 1` (tight at `m = 2`) by prime-power
   coprime induction (`Nat.recOnPosPrimePosCoprime`), hence `Nat.totient m ≤ d → m ≤ torsionBound d`
   (`(2 * d) ^ (d + 1)`) and `Nat.totient m ≤ N ! → m ∣ skolemPeriod N` for every `m ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.MaurerCartanRidoutSkolemReductions

/-! ## Section 1: Verbatim Definitions From `SkolemProblem.lean` -/

/-- Verbatim `AbcStatement.tower` from `SkolemProblem.lean`. -/
def skolemTower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ skolemTower h x

/-- Verbatim `Arithmetic.Roth.Subspace.recStep` from `SkolemProblem.lean`. -/
def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

/-- Verbatim `Arithmetic.Roth.Subspace.recSeq` from `SkolemProblem.lean`. -/
def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

/-- Verbatim `Arithmetic.Roth.Subspace.SkolemBound` from `SkolemProblem.lean`. -/
def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

/-- Verbatim `Arithmetic.Roth.Subspace.recSeqList` from `SkolemProblem.lean`. -/
def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k

/-- Verbatim `Arithmetic.Roth.Subspace.SkolemDecidable` from `SkolemProblem.lean`. -/
def SkolemDecidable : Prop :=
  ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0

/-- Verbatim `Arithmetic.Roth.Subspace.SkolemZeroSet` from `SkolemProblem.lean`. -/
def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧
    ∀ (p : List ℤ × List ℤ) (k : ℕ),
      recSeqList p.1 p.2 k = 0 ↔
        k ∈ (Z p).1 ∨
          ∃ progression ∈ (Z p).2,
            progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2

/-- Verbatim `Arithmetic.Roth.Subspace.IsLinearRecurrence` from `SkolemProblem.lean`. -/
def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

/-- Verbatim `Arithmetic.Roth.Subspace.recurrenceCharPoly` from `SkolemProblem.lean`. -/
noncomputable def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

/-- Verbatim `Arithmetic.Roth.Subspace.IsSimpleRecurrence` from `SkolemProblem.lean`. -/
def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧
    (recurrenceCharPoly a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

/-- Verbatim `Arithmetic.Roth.Subspace.torsionBound` from `SkolemProblem.lean`. -/
def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

/-- Verbatim `Arithmetic.Roth.Subspace.ZerosPeriodicFrom` from `SkolemProblem.lean`. -/
def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

/-- Verbatim `Arithmetic.Roth.Subspace.skolemPeriod` from `SkolemProblem.lean`. -/
def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

/-- Verbatim `Arithmetic.Roth.Subspace.SkolemZerosPeriodic` from `SkolemProblem.lean`. -/
def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

/-- Verbatim `Arithmetic.Roth.Subspace.skolemExplicit` from `SkolemProblem.lean`. -/
def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ skolemTower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

def skolemBound_explicit : Prop := SkolemBound skolemExplicit

def computable_skolemExplicit : Prop := Computable₂ skolemExplicit

def skolemZerosPeriodic_explicit : Prop := SkolemZerosPeriodic skolemPeriod skolemExplicit

/-- Verbatim `Arithmetic.Roth.Subspace.PositivityThresholdWith` from `SkolemProblem.lean`. -/
def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

/-- Verbatim `Arithmetic.Roth.Subspace.PositivityFiniteWith` from `SkolemProblem.lean`. -/
def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

/-- Verbatim `Arithmetic.Roth.Subspace.recurrenceStep` from `SkolemProblem.lean`. -/
def recurrenceStep (a w : List ℤ) : List ℤ :=
  w.tail ++ [(List.zipWith (· * ·) a w).sum]

/-- Verbatim `Arithmetic.Roth.Subspace.listRecurrence` from `SkolemProblem.lean`. -/
def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ :=
  ((recurrenceStep a)^[m] init).headD 0

/-- Verbatim `Arithmetic.Roth.Subspace.IsSimpleList` from `SkolemProblem.lean`. -/
def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

/-- Verbatim `Arithmetic.Roth.Subspace.positivityDecision` from `SkolemProblem.lean`. -/
def positivityDecision : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
    (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

/-- Verbatim `Arithmetic.Roth.Subspace.signsExplicit` from `SkolemProblem.lean`. -/
def signsExplicit (k H : ℕ) : ℕ :=
  (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

/-- Verbatim `Arithmetic.Roth.Subspace.positivity_explicit` from `SkolemProblem.lean`. -/
def positivity_explicit : Prop :=
  PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit

/-- Verbatim 7-conjunct `SkolemProblem.Statement`. -/
def SkolemStatement : Prop :=
  SkolemDecidable ∧
  SkolemZeroSet ∧
  skolemBound_explicit ∧
  computable_skolemExplicit ∧
  positivityDecision ∧
  skolemZerosPeriodic_explicit ∧
  positivity_explicit

/-! ## Section 2: Unconditional Settlement of `computable_skolemExplicit` -/

private lemma primrec_pow₂ : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

lemma primrec_nat_factorial : Primrec Nat.factorial := by
  have hrec : Primrec (Nat.rec (1 : ℕ) fun n ih => (n + 1) * ih) :=
    Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n + 1) * Nat.rec 1 (fun k acc => (k + 1) * acc) n = (n + 1).factorial
    rw [ih, Nat.factorial_succ]

lemma primrec_skolemTower : ∀ h : ℕ, Primrec (skolemTower h)
  | 0 => Primrec.id
  | h + 1 => primrec_pow₂.comp (Primrec.const 2) (primrec_skolemTower h)

lemma primrec_torsionBound : Primrec torsionBound :=
  primrec_pow₂.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 1))

lemma primrec_skolemPeriod : Primrec skolemPeriod :=
  primrec_nat_factorial.comp (primrec_torsionBound.comp primrec_nat_factorial)

lemma primrec₂_skolemExplicit : Primrec₂ skolemExplicit := by
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hM : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hF : Primrec (fun p : ℕ × ℕ => p.1.factorial) := primrec_nat_factorial.comp hN
  have hP : Primrec (fun p : ℕ × ℕ => ((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial) :=
    primrec_nat_factorial.comp
      (primrec_pow₂.comp
        (Primrec.nat_mul.comp (Primrec.const 2) hF)
        (Primrec.nat_add.comp hF (Primrec.const 1)))
  have hM1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) := Primrec.nat_add.comp hM (Primrec.const 1)
  have hM2 : Primrec (fun p : ℕ × ℕ => p.2 + 2) := Primrec.nat_add.comp hM (Primrec.const 2)
  have hN1 : Primrec (fun p : ℕ × ℕ => p.1 + 1) := Primrec.nat_add.comp hN (Primrec.const 1)
  have hF1 : Primrec (fun p : ℕ × ℕ => p.1.factorial + 1) :=
    Primrec.nat_add.comp hF (Primrec.const 1)
  have hR : Primrec (fun p : ℕ × ℕ =>
      p.1 ^ 2 * (p.2 + 1) ^ (((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial) *
        (2 * ((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial) ^ p.1 *
        (p.1.factorial * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (primrec_pow₂.comp hN (Primrec.const 2)) (primrec_pow₂.comp hM1 hP))
        (primrec_pow₂.comp (Primrec.nat_mul.comp (Primrec.const 2) hP) hN))
      (Primrec.nat_mul.comp hF
        (primrec_pow₂.comp
          (Primrec.nat_mul.comp (primrec_pow₂.comp hN hN) (primrec_pow₂.comp hM1 hN)) hN))
  have htow : Primrec (fun p : ℕ × ℕ =>
      2 ^ 2 ^ skolemTower 4 (p.1 + p.1 + p.1.factorial + 440)) :=
    primrec_pow₂.comp (Primrec.const 2)
      (primrec_pow₂.comp (Primrec.const 2)
        ((primrec_skolemTower 4).comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_add.comp hN hN) hF)
            (Primrec.const 440))))
  have hT : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) * ((p.1.factorial + 1) * 2 ^ 2 ^ skolemTower 4 (p.1 + p.1 + p.1.factorial + 440)) *
        (1 + ((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial * (p.2 + 1) +
          p.1 *
            (p.1 ^ 2 * (p.2 + 1) ^ (((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial) *
              (2 * ((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial) ^ p.1 *
              (p.1.factorial * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)) +
          (p.1 + 1) * ((p.1.factorial + 1) * (2 * p.1.factorial ^ 3)) * (p.2 + 2)) +
        (p.1 ^ 2 * (p.2 + 1) ^ (((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial) *
          (2 * ((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial) ^ p.1 *
          (p.1.factorial * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)) +
        1) := by
    have hfac1 : Primrec _ := Primrec.nat_mul.comp hN1 (Primrec.nat_mul.comp hF1 htow)
    have hsub4 : Primrec _ :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp hN1
          (Primrec.nat_mul.comp hF1
            (Primrec.nat_mul.comp (Primrec.const 2) (primrec_pow₂.comp hF (Primrec.const 3)))))
        hM2
    have hfac2 : Primrec _ :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hP hM1))
          (Primrec.nat_mul.comp hN hR))
        hsub4
    exact Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hfac1 hfac2) hR)
      (Primrec.const 1)
  have hall : Primrec (fun p : ℕ × ℕ => skolemExplicit p.1 p.2) :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp hN1
          (Primrec.nat_mul.comp hP (Primrec.nat_add.comp hT (Primrec.const 1))))
        hN)
      hP).of_eq fun ⟨_, _⟩ => rfl
  exact Primrec₂.uncurry.mp (hall.of_eq fun ⟨_, _⟩ => rfl)

/-- **Unconditional Settlement of `SkolemProblem.computable_skolemExplicit`**:
`skolemExplicit` is primitive recursive, and in particular `Computable₂ skolemExplicit`. -/
theorem computable_skolemExplicit_holds : computable_skolemExplicit :=
  primrec₂_skolemExplicit.to_comp

lemma primrec₂_signsExplicit : Primrec₂ signsExplicit := by
  have hstep : Primrec (fun x : ℕ => 2 ^ x) := primrec_pow₂.comp (Primrec.const 2) Primrec.id
  have hiter7 : Primrec ((fun x : ℕ => 2 ^ x)^[7]) :=
    Primrec.nat_iterate (Primrec.const 7) Primrec.id (hstep.comp Primrec.snd).to₂
  have hall : Primrec (fun p : ℕ × ℕ => signsExplicit p.1 p.2) :=
    hiter7.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (primrec_nat_factorial.comp Primrec.fst) Primrec.snd)
        (Primrec.const 490))
  exact Primrec₂.uncurry.mp (hall.of_eq fun ⟨_, _⟩ => rfl)

/-! ## Section 3: Primitive Recursive `ℤ` & List-Recurrence Infrastructure -/

private lemma primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp
    ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun _ => rfl)

private lemma primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp
    ((Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)).of_eq fun _ => rfl)

private def intElim {σ : Type} (f g : ℕ → σ) : ℤ → σ
  | Int.ofNat a => f a
  | Int.negSucc a => g a

private lemma primrec_intElim {σ : Type} [Primcodable σ] {f g : ℕ → σ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (intElim f g) := by
  have hmod : Primrec (fun z : ℤ => Encodable.encode z % 2) :=
    Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)
  have hdiv : Primrec (fun z : ℤ => Encodable.encode z / 2) :=
    Primrec.nat_div.comp Primrec.encode (Primrec.const 2)
  refine (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0))
    (hf.comp hdiv) (hg.comp hdiv)).of_eq fun z => ?_
  cases z with
  | ofNat a =>
    change (if (2 * a) % 2 = 0 then f ((2 * a) / 2) else g ((2 * a) / 2)) = f a
    have hm : (2 * a) % 2 = 0 := by omega
    have hd : (2 * a) / 2 = a := by omega
    simp [hm, hd]
  | negSucc a =>
    change (if (2 * a + 1) % 2 = 0 then f ((2 * a + 1) / 2) else g ((2 * a + 1) / 2)) = g a
    have hm : (2 * a + 1) % 2 = 1 := by omega
    have hd : (2 * a + 1) / 2 = a := by omega
    simp [hm, hd]

private lemma primrec_int_natAbs : Primrec Int.natAbs :=
  (primrec_intElim Primrec.id Primrec.succ).of_eq fun z => by cases z <;> rfl

private lemma primrecPred_int_nonneg : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have hp : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)
  refine hp.of_eq fun z => ?_
  cases z with
  | ofNat a =>
    change (2 * a) % 2 = 0 ↔ 0 ≤ Int.ofNat a
    have hm : (2 * a) % 2 = 0 := by omega
    simp [hm]
  | negSucc a =>
    change (2 * a + 1) % 2 = 0 ↔ 0 ≤ Int.negSucc a
    have hm : (2 * a + 1) % 2 = 1 := by omega
    simp [hm]

private lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have hof : Primrec (fun a : ℕ => if a = 0 then Int.ofNat 0 else Int.negSucc (a - 1)) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const (Int.ofNat 0))
      (primrec_int_negSucc.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
  refine (primrec_intElim hof (primrec_int_ofNat.comp Primrec.succ)).of_eq fun z => ?_
  cases z with
  | ofNat a =>
    cases a <;> rfl
  | negSucc a =>
    rfl

private lemma primrec₂_int_subNatNat : Primrec₂ Int.subNatNat := by
  have hall : Primrec (fun p : ℕ × ℕ =>
      if p.2 ≤ p.1 then Int.ofNat (p.1 - p.2) else Int.negSucc (p.2 - p.1 - 1)) :=
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (primrec_int_negSucc.comp
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine Primrec₂.uncurry.mp (hall.of_eq fun ⟨m, n⟩ => ?_)
  unfold Int.subNatNat
  by_cases h : n ≤ m
  · have hsub : n - m = 0 := Nat.sub_eq_zero_of_le h
    simp [h, hsub]
  · obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp [h, hk]

private lemma primrec₂_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hall : Primrec (fun p : ℤ × ℤ =>
      if 0 ≤ p.1 then
        if 0 ≤ p.2 then Int.ofNat (p.1.natAbs + p.2.natAbs)
        else Int.subNatNat p.1.natAbs p.2.natAbs
      else
        if 0 ≤ p.2 then Int.subNatNat p.2.natAbs p.1.natAbs
        else Int.negSucc (p.1.natAbs + p.2.natAbs - 1)) :=
    Primrec.ite (primrecPred_int_nonneg.comp Primrec.fst)
      (Primrec.ite (primrecPred_int_nonneg.comp Primrec.snd)
        (primrec_int_ofNat.comp
          (Primrec.nat_add.comp (primrec_int_natAbs.comp Primrec.fst)
            (primrec_int_natAbs.comp Primrec.snd)))
        (primrec₂_int_subNatNat.comp (primrec_int_natAbs.comp Primrec.fst)
          (primrec_int_natAbs.comp Primrec.snd)))
      (Primrec.ite (primrecPred_int_nonneg.comp Primrec.snd)
        (primrec₂_int_subNatNat.comp (primrec_int_natAbs.comp Primrec.snd)
          (primrec_int_natAbs.comp Primrec.fst))
        (primrec_int_negSucc.comp
          (Primrec.nat_sub.comp
            (Primrec.nat_add.comp (primrec_int_natAbs.comp Primrec.fst)
              (primrec_int_natAbs.comp Primrec.snd))
            (Primrec.const 1))))
  refine Primrec₂.uncurry.mp (hall.of_eq fun ⟨x, y⟩ => ?_)
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => simp
    | negSucc b => simp; rfl
  | negSucc a =>
    cases y with
    | ofNat b => simp; rfl
    | negSucc b =>
      have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
      simp [hsub]
      rfl

private lemma primrec₂_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hprod : Primrec (fun p : ℤ × ℤ => Int.ofNat (p.1.natAbs * p.2.natAbs)) :=
    primrec_int_ofNat.comp
      (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
        (primrec_int_natAbs.comp Primrec.snd))
  have hsame : PrimrecPred (fun p : ℤ × ℤ => decide (0 ≤ p.1) = decide (0 ≤ p.2)) :=
    Primrec.eq.comp (primrecPred_int_nonneg.decide.comp Primrec.fst)
      (primrecPred_int_nonneg.decide.comp Primrec.snd)
  have hall : Primrec (fun p : ℤ × ℤ =>
      if decide (0 ≤ p.1) = decide (0 ≤ p.2) then Int.ofNat (p.1.natAbs * p.2.natAbs)
      else -(Int.ofNat (p.1.natAbs * p.2.natAbs))) :=
    Primrec.ite hsame hprod (primrec_int_neg.comp hprod)
  refine Primrec₂.uncurry.mp (hall.of_eq fun ⟨x, y⟩ => ?_)
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => simp
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, decide_true, Int.negSucc_not_nonneg,
        decide_false, Bool.true_eq_false, ↓reduceIte, Int.natAbs_natCast, Int.natAbs_negSucc]
      cases a <;> rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.negSucc_not_nonneg, decide_false, Int.ofNat_eq_natCast, Int.natCast_nonneg,
        decide_true, Bool.false_eq_true, ↓reduceIte, Int.natAbs_negSucc, Int.natAbs_natCast]
      cases b <;> rfl
    | negSucc b =>
      simp
      rfl

private lemma primrec_list_nat_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have hfold : Primrec (fun L : List ℕ => L.foldl (· + ·) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq fun L => ?_
  have haux : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.sum_cons, ih]
      omega
  simpa using haux L 0

private lemma primrec_list_int_sum : Primrec (List.sum : List ℤ → ℤ) := by
  have hfold : Primrec (fun L : List ℤ => L.foldl (· + ·) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const (0 : ℤ))
      (primrec₂_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq fun L => ?_
  have haux : ∀ (xs : List ℤ) (acc : ℤ), xs.foldl (· + ·) acc = acc + xs.sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]
  simpa using haux L 0

/-- Height upper bound `M_of (c, u0) = ∑ |c_i| + ∑ |u0_j|` for pairs of integer lists. -/
private def listPairHeight (p : List ℤ × List ℤ) : ℕ :=
  (p.1.map Int.natAbs).sum + (p.2.map Int.natAbs).sum

private lemma primrec_listPairHeight : Primrec listPairHeight := by
  have h1 : Primrec (fun L : List ℤ => (L.map Int.natAbs).sum) :=
    primrec_list_nat_sum.comp
      (Primrec.list_map Primrec.id (primrec_int_natAbs.comp Primrec.snd).to₂)
  exact Primrec.nat_add.comp (h1.comp Primrec.fst) (h1.comp Primrec.snd)

private lemma natAbs_mem_le_sum_map_natAbs :
    ∀ {L : List ℤ} {x : ℤ}, x ∈ L → x.natAbs ≤ (L.map Int.natAbs).sum
  | [], _, hx => nomatch hx
  | y :: ys, x, hx => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have ih := natAbs_mem_le_sum_map_natAbs hmem
      omega

private lemma abs_get_le_listPairHeight (p : List ℤ × List ℤ) (i : Fin p.1.length) :
    |p.1.get i| ≤ (listPairHeight p : ℤ) := by
  have hmem : p.1.get i ∈ p.1 := List.get_mem p.1 i
  have hle : (p.1.get i).natAbs ≤ listPairHeight p := by
    unfold listPairHeight
    have h1 := natAbs_mem_le_sum_map_natAbs hmem
    omega
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr hle

private lemma abs_getD_le_listPairHeight (p : List ℤ × List ℤ) (j : ℕ) :
    |p.2.getD j 0| ≤ (listPairHeight p : ℤ) := by
  rcases lt_or_ge j p.2.length with hj | hj
  · have hget : p.2.getD j 0 = p.2.get ⟨j, hj⟩ := by
      simp [List.getD, hj]
    rw [hget, ← Int.natCast_natAbs]
    have h1 := natAbs_mem_le_sum_map_natAbs (List.get_mem p.2 ⟨j, hj⟩)
    unfold listPairHeight
    exact Int.ofNat_le.mpr (by omega)
  · have hzero : p.2.getD j 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none hj]
    rw [hzero, abs_zero]
    exact Int.natCast_nonneg _

/-! ### List Realization and `Primrec` Proof for `recSeqList` and `listRecurrence` -/

private def recStepList (c s : List ℤ) : List ℤ :=
  (List.range c.length).map fun j =>
    if j + 1 < c.length then s.getD (j + 1) 0
    else ((List.range c.length).map fun i => c.getD i 0 * s.getD (c.length - 1 - i) 0).sum

private def u0NormList (c u0 : List ℤ) : List ℤ :=
  (List.range c.length).map fun j => u0.getD j 0

private lemma recStepList_eq_ofFn (c : List ℤ) (s : Fin c.length → ℤ) :
    recStepList c (List.ofFn s) =
      List.ofFn (recStep c.length (fun i => c.get i) s) := by
  apply List.ext_getElem
  · simp [recStepList]
  · intro j hj1 hj2
    have hj : j < c.length := by simpa [recStepList] using hj1
    simp only [recStepList, List.getElem_map, List.getElem_range, List.getElem_ofFn, recStep]
    split_ifs with hlt
    · simp [List.getD, hlt]
    · have hsum_eq :
          ((List.range c.length).map fun i =>
              c.getD i 0 * (List.ofFn s).getD (c.length - 1 - i) 0).sum =
            ∑ i : Fin c.length, c.get i * s (Fin.rev i) := by
        have hmap :
            ((List.range c.length).map fun i =>
                c.getD i 0 * (List.ofFn s).getD (c.length - 1 - i) 0) =
              List.ofFn (fun i : Fin c.length => c.get i * s (Fin.rev i)) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            have hi : i < c.length := by simpa using hi1
            have hrev : c.length - 1 - i < c.length := by omega
            have hfin_rev : (⟨c.length - 1 - i, hrev⟩ : Fin c.length) = Fin.rev ⟨i, hi⟩ := by
              ext
              simp [Fin.rev]
              omega
            simp [List.getD, hi, hrev, hfin_rev]
        rw [hmap, Fin.sum_univ_def, List.ofFn_eq_map]
      exact hsum_eq

private lemma recSeqList_eq_iterate_recStepList (c u0 : List ℤ) (k : ℕ) :
    recSeqList c u0 k = ((recStepList c)^[k] (u0NormList c u0)).getD 0 0 := by
  have hu0 : u0NormList c u0 = List.ofFn (fun i : Fin c.length => u0.getD i 0) := by
    apply List.ext_getElem
    · simp [u0NormList]
    · intro j hj1 _
      simp [u0NormList]
  have hiter : ∀ m : ℕ,
      (recStepList c)^[m] (u0NormList c u0) =
        List.ofFn ((recStep c.length (fun i => c.get i))^[m]
          (fun i : Fin c.length => u0.getD i 0)) := by
    intro m
    induction m with
    | zero => exact hu0
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, recStepList_eq_ofFn]
  rw [hiter k]
  unfold recSeqList recSeq
  split_ifs with hpos
  · simp [List.getD, hpos]
  · have hlen0 : c.length = 0 := by omega
    simp [List.getD, hlen0]

private lemma primrec₂_recStepList : Primrec₂ recStepList := by
  have hlen : Primrec (fun p : List ℤ × List ℤ => p.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have hinner_sum : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      ((List.range q.1.1.length).map fun i =>
        q.1.1.getD i 0 * q.1.2.getD (q.1.1.length - 1 - i) 0).sum) := by
    have hprod_term : Primrec (fun r : ((List ℤ × List ℤ) × ℕ) × ℕ =>
        r.1.1.1.getD r.2 0 * r.1.1.2.getD (r.1.1.1.length - 1 - r.2) 0) :=
      primrec₂_int_mul.comp
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd)
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_sub.comp
            (Primrec.nat_sub.comp
              (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.const 1))
            Primrec.snd))
    exact primrec_list_int_sum.comp
      (Primrec.list_map
        (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
        hprod_term.to₂)
  have hentry : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      if q.2 + 1 < q.1.1.length then q.1.2.getD (q.2 + 1) 0
      else ((List.range q.1.1.length).map fun i =>
        q.1.1.getD i 0 * q.1.2.getD (q.1.1.length - 1 - i) 0).sum) :=
    Primrec.ite
      (Primrec.nat_lt.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
        (hlen.comp Primrec.fst))
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      hinner_sum
  have hall : Primrec (fun p : List ℤ × List ℤ => recStepList p.1 p.2) :=
    Primrec.list_map (Primrec.list_range.comp hlen) hentry.to₂
  exact Primrec₂.uncurry.mp hall

private lemma primrec_recSeqList_uncurried :
    Primrec (fun q : (List ℤ × List ℤ) × ℕ => recSeqList q.1.1 q.1.2 q.2) := by
  have hu0 : Primrec (fun q : (List ℤ × List ℤ) × ℕ => u0NormList q.1.1 q.1.2) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂
  have hiter : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (recStepList q.1.1)^[q.2] (u0NormList q.1.1 q.1.2)) :=
    Primrec.nat_iterate Primrec.snd hu0
      (primrec₂_recStepList.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂
  exact ((Primrec.list_getD (0 : ℤ)).comp hiter (Primrec.const 0)).of_eq fun q =>
    (recSeqList_eq_iterate_recStepList q.1.1 q.1.2 q.2).symm

private lemma zipWith_mul_eq_map_range (a w : List ℤ) :
    List.zipWith (· * ·) a w =
      (List.range (min a.length w.length)).map fun i => a.getD i 0 * w.getD i 0 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hia : i < a.length := by
      simp only [List.length_zipWith] at hi1
      omega
    have hiw : i < w.length := by
      simp only [List.length_zipWith] at hi1
      omega
    simp [List.getD, hia, hiw]

private lemma primrec₂_recurrenceStep : Primrec₂ recurrenceStep := by
  have hmin : Primrec (fun p : List ℤ × List ℤ => min p.1.length p.2.length) :=
    Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  have hzip : Primrec (fun p : List ℤ × List ℤ => List.zipWith (· * ·) p.1 p.2) :=
    (Primrec.list_map (Primrec.list_range.comp hmin)
      (primrec₂_int_mul.comp
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      fun ⟨a, w⟩ => (zipWith_mul_eq_map_range a w).symm
  have hall : Primrec (fun p : List ℤ × List ℤ => recurrenceStep p.1 p.2) :=
    Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd)
      (primrec_list_int_sum.comp hzip)
  exact Primrec₂.uncurry.mp hall

private lemma primrec_listRecurrence_uncurried :
    Primrec (fun q : (List ℤ × List ℤ) × ℕ => listRecurrence q.1.1 q.1.2 q.2) := by
  have hiter : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (recurrenceStep q.1.1)^[q.2] q.1.2) :=
    Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
      (primrec₂_recurrenceStep.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂
  refine ((Primrec.list_getD (0 : ℤ)).comp hiter (Primrec.const 0)).of_eq fun q => ?_
  unfold listRecurrence
  cases (recurrenceStep q.1.1)^[q.2] q.1.2 <;> rfl

/-! ## Section 4: Exact Equivalence Eliminating All Four Computability/Decidability Conjuncts -/

/-- **Reduction 1 (`skolemZerosPeriodic_explicit → SkolemZeroSet`)**:
Given `skolemZerosPeriodic_explicit`, the finite-prefix + arithmetic-progression zero-set map `Z`
for `recSeqList` is primitive recursive (hence `Computable`) and exact for every `(c, u0)` and `k`. -/
theorem skolemZerosPeriodic_implies_skolemZeroSet
    (hper : skolemZerosPeriodic_explicit) : SkolemZeroSet := by
  let Bfn : List ℤ × List ℤ → ℕ := fun p => skolemExplicit p.1.length (listPairHeight p)
  let Lfn : List ℤ × List ℤ → ℕ := fun p => skolemPeriod p.1.length
  let Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ) := fun p =>
    ((List.range (Bfn p + 1)).filter (fun k => decide (recSeqList p.1 p.2 k = 0)),
     (((List.range (Lfn p)).map (fun j => Bfn p + 1 + j)).filter
        (fun r => decide (recSeqList p.1 p.2 r = 0))).map (fun r => (r, Lfn p)))
  have hB : Primrec Bfn :=
    primrec₂_skolemExplicit.comp (Primrec.list_length.comp Primrec.fst) primrec_listPairHeight
  have hL : Primrec Lfn :=
    primrec_skolemPeriod.comp (Primrec.list_length.comp Primrec.fst)
  have hR : PrimrecRel (fun (k : ℕ) (p : List ℤ × List ℤ) => recSeqList p.1 p.2 k = 0) :=
    Primrec.eq.comp
      (primrec_recSeqList_uncurried.comp (Primrec.pair Primrec.snd Primrec.fst))
      (Primrec.const (0 : ℤ))
  have hZ1 : Primrec (fun p : List ℤ × List ℤ => (Z p).1) :=
    (PrimrecRel.listFilter hR).comp
      (Primrec.list_range.comp (Primrec.nat_add.comp hB (Primrec.const 1)))
      Primrec.id
  have hshifted : Primrec (fun p : List ℤ × List ℤ =>
      (List.range (Lfn p)).map (fun j => Bfn p + 1 + j)) :=
    Primrec.list_map (Primrec.list_range.comp hL)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (hB.comp Primrec.fst) (Primrec.const 1))
        Primrec.snd).to₂
  have hZ2 : Primrec (fun p : List ℤ × List ℤ => (Z p).2) :=
    Primrec.list_map ((PrimrecRel.listFilter hR).comp hshifted Primrec.id)
      (Primrec.pair Primrec.snd (hL.comp Primrec.fst)).to₂
  refine ⟨Z, (Primrec.pair hZ1 hZ2).to_comp, fun p k => ?_⟩
  obtain ⟨hLpos, hperiodic⟩ := hper p.1.length (listPairHeight p)
    (fun i => p.1.get i) (fun i => p.2.getD i 0)
    (abs_get_le_listPairHeight p) (fun i => abs_getD_le_listPairHeight p i)
  constructor
  · intro hk0
    rcases le_or_gt k (Bfn p) with hle | hgt
    · left
      change k ∈ (List.range (Bfn p + 1)).filter (fun m => decide (recSeqList p.1 p.2 m = 0))
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, decide_eq_true hk0⟩
    · right
      let j := (k - (Bfn p + 1)) % Lfn p
      let r := Bfn p + 1 + j
      have hj_lt : j < Lfn p := Nat.mod_lt _ hLpos
      have hj_le : j ≤ k - (Bfn p + 1) := Nat.mod_le _ _
      have hr_le : r ≤ k := by omega
      have hmod_eq : k % Lfn p = r % Lfn p := by
        have hdiv := (Nat.div_add_mod (k - (Bfn p + 1)) (Lfn p)).symm
        have hk_eq : k = r + Lfn p * ((k - (Bfn p + 1)) / Lfn p) := by
          dsimp only [r, j]
          omega
        rw [hk_eq, Nat.add_mul_mod_self_left]
      have hr_gt : skolemExplicit p.1.length (listPairHeight p) < r := by
        dsimp only [r, Bfn]
        omega
      have hk_gt : skolemExplicit p.1.length (listPairHeight p) < k := hgt
      have hr0 : recSeqList p.1 p.2 r = 0 :=
        (hperiodic k r hk_gt hr_gt hmod_eq).mp hk0
      refine ⟨(r, Lfn p), ?_, hr_le, hmod_eq⟩
      change (r, Lfn p) ∈
        (((List.range (Lfn p)).map (fun m => Bfn p + 1 + m)).filter
          (fun m => decide (recSeqList p.1 p.2 m = 0))).map (fun m => (m, Lfn p))
      rw [List.mem_map]
      refine ⟨r, ?_, rfl⟩
      rw [List.mem_filter, List.mem_map]
      exact ⟨⟨j, List.mem_range.mpr hj_lt, rfl⟩, decide_eq_true hr0⟩
  · rintro (hmem1 | ⟨prog, hmem2, hprog_le, hprog_mod⟩)
    · change k ∈ (List.range (Bfn p + 1)).filter (fun m => decide (recSeqList p.1 p.2 m = 0))
        at hmem1
      rw [List.mem_filter] at hmem1
      exact of_decide_eq_true hmem1.2
    · change prog ∈
        (((List.range (Lfn p)).map (fun m => Bfn p + 1 + m)).filter
          (fun m => decide (recSeqList p.1 p.2 m = 0))).map (fun m => (m, Lfn p)) at hmem2
      rw [List.mem_map] at hmem2
      rcases hmem2 with ⟨r, hr_mem, rfl⟩
      rw [List.mem_filter, List.mem_map] at hr_mem
      rcases hr_mem with ⟨⟨j, _, rfl⟩, hr0_dec⟩
      have hr0 : recSeqList p.1 p.2 (Bfn p + 1 + j) = 0 := of_decide_eq_true hr0_dec
      have hr_gt : skolemExplicit p.1.length (listPairHeight p) < Bfn p + 1 + j := by
        dsimp only [Bfn]
        omega
      have hk_gt : skolemExplicit p.1.length (listPairHeight p) < k := by
        dsimp only [Bfn] at hprog_le
        omega
      exact (hperiodic k (Bfn p + 1 + j) hk_gt hr_gt hprog_mod).mpr hr0

/-- **Reduction 2A (`SkolemZeroSet → SkolemDecidable`)**:
Any computable semi-linear zero-set oracle `Z` immediately decides whether `recSeqList p.1 p.2`
has at least one zero (`(Z p).1 ≠ [] ∨ (Z p).2 ≠ []`). -/
theorem skolemZeroSet_implies_skolemDecidable (hz : SkolemZeroSet) : SkolemDecidable := by
  rcases hz with ⟨Z, hZ_comp, hZ_spec⟩
  have hcheck : PrimrecPred (fun q : List ℕ × List (ℕ × ℕ) => 0 < q.1.length ∨ 0 < q.2.length) :=
    PrimrecPred.or
      (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.fst))
      (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.snd))
  have hcomp_pred :
      ComputablePred (fun p : List ℤ × List ℤ => 0 < (Z p).1.length ∨ 0 < (Z p).2.length) :=
    ⟨inferInstance, hcheck.decide.to_comp.comp hZ_comp⟩
  refine hcomp_pred.of_eq fun p => ?_
  constructor
  · rintro (h1 | h2)
    · obtain ⟨k, hk⟩ : ∃ k, k ∈ (Z p).1 :=
        List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h1)
      exact ⟨k, (hZ_spec p k).mpr (Or.inl hk)⟩
    · obtain ⟨prog, hprog⟩ : ∃ prog, prog ∈ (Z p).2 :=
        List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h2)
      exact ⟨prog.1, (hZ_spec p prog.1).mpr (Or.inr ⟨prog, hprog, le_rfl, rfl⟩)⟩
  · rintro ⟨k, hk0⟩
    rcases (hZ_spec p k).mp hk0 with h1 | ⟨prog, h2, _, _⟩
    · exact Or.inl (List.length_pos_of_mem h1)
    · exact Or.inr (List.length_pos_of_mem h2)

/-- **Reduction 2B (`skolemBound_explicit → SkolemDecidable`)**:
Independently of periodicity, `skolemBound_explicit` alone already implies `SkolemDecidable` by
bounded primitive-recursive search up to `skolemExplicit p.1.length (listPairHeight p)`. -/
theorem skolemBound_implies_skolemDecidable (hb : skolemBound_explicit) : SkolemDecidable := by
  have hB : Primrec (fun p : List ℤ × List ℤ =>
      List.range (skolemExplicit p.1.length (listPairHeight p) + 1)) :=
    Primrec.list_range.comp
      (Primrec.nat_add.comp
        (primrec₂_skolemExplicit.comp (Primrec.list_length.comp Primrec.fst) primrec_listPairHeight)
        (Primrec.const 1))
  have hR : PrimrecRel (fun (k : ℕ) (p : List ℤ × List ℤ) => recSeqList p.1 p.2 k = 0) :=
    Primrec.eq.comp
      (primrec_recSeqList_uncurried.comp (Primrec.pair Primrec.snd Primrec.fst))
      (Primrec.const (0 : ℤ))
  have hpred : PrimrecPred (fun p : List ℤ × List ℤ =>
      ∃ k ∈ List.range (skolemExplicit p.1.length (listPairHeight p) + 1),
        recSeqList p.1 p.2 k = 0) :=
    (PrimrecRel.exists_mem_list hR).comp hB Primrec.id
  refine hpred.computablePred.of_eq fun p => ?_
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · intro hex
    obtain ⟨k, hk_le, hk0⟩ := hb p.1.length (listPairHeight p)
      (fun i => p.1.get i) (fun i => p.2.getD i 0)
      (abs_get_le_listPairHeight p) (fun i => abs_getD_le_listPairHeight p i) hex
    exact ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk_le), hk0⟩

/-! ### Reduction 3 (`positivity_explicit → positivityDecision`) -/

private lemma recurrenceStep_length {a w : List ℤ} (ha : 0 < a.length) (hw : w.length = a.length) :
    (recurrenceStep a w).length = a.length := by
  unfold recurrenceStep
  rw [List.length_append, List.length_tail, List.length_singleton, hw]
  omega

private lemma iterate_recurrenceStep_length {a init : List ℤ}
    (ha : 0 < a.length) (hinit : init.length = a.length) :
    ∀ m : ℕ, ((recurrenceStep a)^[m] init).length = a.length
  | 0 => hinit
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact recurrenceStep_length ha (iterate_recurrenceStep_length ha hinit m)

private lemma iterate_recurrenceStep_getD_eq {a init : List ℤ}
    (ha : 0 < a.length) (hinit : init.length = a.length) :
    ∀ {j m : ℕ}, j < a.length →
      ((recurrenceStep a)^[m] init).getD j 0 = listRecurrence a init (m + j)
  | 0, m, _ => by
    unfold listRecurrence
    rw [Nat.add_zero]
    cases (recurrenceStep a)^[m] init <;> rfl
  | j + 1, m, hj => by
    have hj_prev : j < a.length := by omega
    have ih := @iterate_recurrenceStep_getD_eq a init ha hinit j (m + 1) hj_prev
    rw [show m + (j + 1) = (m + 1) + j by omega, ← ih, Function.iterate_succ_apply']
    set w := (recurrenceStep a)^[m] init
    have hw : w.length = a.length := iterate_recurrenceStep_length ha hinit m
    unfold recurrenceStep
    have hw_j1 : j + 1 < w.length := by rw [hw]; exact hj
    have htail_len : j < w.tail.length := by
      rw [List.length_tail, hw]
      omega
    have h1 : (w.tail ++ [(List.zipWith (· * ·) a w).sum]).getD j 0 = w.tail[j]'htail_len := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left htail_len,
        List.getElem?_eq_getElem htail_len]
      rfl
    have h2 : w.getD (j + 1) 0 = w[j + 1]'hw_j1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_j1]
      rfl
    rw [h1, h2, List.getElem_tail]

private lemma listRecurrence_isSimpleRecurrence {a init : List ℤ} (hsimple : IsSimpleList a init) :
    IsSimpleRecurrence a.length (listPairHeight (a, init)) (fun i => a.get i)
      (listRecurrence a init) := by
  rcases hsimple with ⟨hlen, hsep, hcoeff⟩
  refine ⟨?_, hsep, hcoeff, abs_get_le_listPairHeight (a, init), ?_⟩
  · intro m
    rcases eq_zero_or_pos a.length with ha0 | hapos
    · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero ha0
      have hi_nil : init = [] := List.eq_nil_of_length_eq_zero (hlen.trans ha0)
      have hconst : ∀ t : ℕ, (recurrenceStep [])^[t + 1] [] = [0] := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih]
          rfl
      have hzero : ∀ n : ℕ, listRecurrence [] [] n = 0 := by
        intro n
        cases n with
        | zero => rfl
        | succ n =>
          unfold listRecurrence
          rw [hconst n]
          rfl
      subst ha_nil hi_nil
      simp [hzero]
    · set w := (recurrenceStep a)^[m] init
      have hw : w.length = a.length := iterate_recurrenceStep_length hapos hlen m
      have hlast_idx : a.length - 1 < a.length := by omega
      have hstep_last :=
        @iterate_recurrenceStep_getD_eq a init hapos hlen (a.length - 1) (m + 1) hlast_idx
      rw [show (m + 1) + (a.length - 1) = m + a.length by omega] at hstep_last
      rw [← hstep_last, Function.iterate_succ_apply']
      change (w.tail ++ [(List.zipWith (· * ·) a w).sum]).getD (a.length - 1) 0 = _
      have htail_eq : w.tail.length = a.length - 1 := by
        rw [List.length_tail, hw]
      have happ :
          (w.tail ++ [(List.zipWith (· * ·) a w).sum]).getD (a.length - 1) 0 =
            (List.zipWith (· * ·) a w).sum := by
        rw [← htail_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_refl w.tail.length), Nat.sub_self]
        rfl
      rw [happ, zipWith_mul_eq_map_range, hw, min_self]
      have hmap :
          ((List.range a.length).map fun i => a.getD i 0 * w.getD i 0) =
            List.ofFn (fun i : Fin a.length => a.get i * listRecurrence a init (m + i)) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          have hi : i < a.length := by simpa using hi1
          have hw_i : w.getD i 0 = listRecurrence a init (m + i) :=
            iterate_recurrenceStep_getD_eq hapos hlen hi
          have ha_i : a.getD i 0 = a.get ⟨i, hi⟩ := by
            simp [List.getD, hi]
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hw_i, ha_i]
      rw [hmap, Fin.sum_univ_def, List.ofFn_eq_map]
  · intro i hi
    have hapos : 0 < a.length := by omega
    have h0 := @iterate_recurrenceStep_getD_eq a init hapos hlen i 0 hi
    rw [Nat.zero_add] at h0
    change |listRecurrence a init i| ≤ _
    rw [← h0]
    exact abs_getD_le_listPairHeight (a, init) i

/-- **Reduction 3 (`positivity_explicit → positivityDecision`)**:
Given `positivity_explicit`, checking `0 ≤ listRecurrence a init m` up to
`signsExplicit a.length (listPairHeight (a, init))` yields a primitive-recursive (hence
`Computable`) decision procedure for `IsSimpleList` nonnegativity. -/
theorem positivity_explicit_implies_positivityDecision
    (hpos : positivity_explicit) : positivityDecision := by
  let bound : List ℤ × List ℤ → ℕ := fun p =>
    signsExplicit p.1.length (listPairHeight p) + 1
  have hbound : Primrec bound :=
    Primrec.nat_add.comp
      (primrec₂_signsExplicit.comp (Primrec.list_length.comp Primrec.fst) primrec_listPairHeight)
      (Primrec.const 1)
  have hbad : PrimrecRel (fun (m : ℕ) (p : List ℤ × List ℤ) => ¬ 0 ≤ listRecurrence p.1 p.2 m) :=
    PrimrecPred.not
      (primrecPred_int_nonneg.comp
        (primrec_listRecurrence_uncurried.comp (Primrec.pair Primrec.snd Primrec.fst)))
  have hbad_list : Primrec (fun p : List ℤ × List ℤ =>
      (List.range (bound p)).filter (fun m => decide (¬ 0 ≤ listRecurrence p.1 p.2 m))) :=
    (PrimrecRel.listFilter hbad).comp (Primrec.list_range.comp hbound) Primrec.id
  have hf_prim : Primrec (fun p : List ℤ × List ℤ =>
      decide (((List.range (bound p)).filter
        (fun m => decide (¬ 0 ≤ listRecurrence p.1 p.2 m))).length = 0)) :=
    (Primrec.eq.comp (Primrec.list_length.comp hbad_list) (Primrec.const 0)).decide
  refine ⟨fun p =>
      decide (((List.range (bound p)).filter
        (fun m => decide (¬ 0 ≤ listRecurrence p.1 p.2 m))).length = 0),
    hf_prim.to_comp, fun a init hsimple => ?_⟩
  rw [decide_eq_true_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro hno_neg
    refine hpos.2 a.length (listPairHeight (a, init)) (fun i => a.get i) (listRecurrence a init)
      (listRecurrence_isSimpleRecurrence hsimple) ?_
    intro m hm
    have hmem : m ∈ List.range (bound (a, init)) :=
      List.mem_range.mpr (Nat.lt_succ_of_le hm)
    by_contra hneg
    exact hno_neg m hmem (decide_eq_true hneg)
  · intro hall m _ hdec
    exact (of_decide_eq_true hdec) (hall m)

/-- **Main Exact Reduction Theorem for `SkolemProblem.Statement`**:
The 7-conjunct `SkolemProblem.Statement` is logically equivalent — with zero weakening of any
quantifier or explicit constant — to the 3 purely arithmetic/Diophantine bound conjuncts
`skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit`. -/
theorem skolemStatement_iff_arithmetic_bounds :
    SkolemStatement ↔
      skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit := by
  constructor
  · rintro ⟨_, _, hbound, _, _, hper, hpos⟩
    exact ⟨hbound, hper, hpos⟩
  · rintro ⟨hbound, hper, hpos⟩
    have hzero : SkolemZeroSet := skolemZerosPeriodic_implies_skolemZeroSet hper
    exact ⟨skolemZeroSet_implies_skolemDecidable hzero,
      hzero,
      hbound,
      computable_skolemExplicit_holds,
      positivity_explicit_implies_positivityDecision hpos,
      hper,
      hpos⟩

/-! ## Section 5: Sharp Cyclotomic / Totient Torsion Bound (`m ≤ 2 * φ(m)²` & `torsionBound`) -/

private def twoDivFactor (m : ℕ) : ℕ :=
  if 2 ∣ m then 2 else 1

private lemma prime_pow_le_twoDivFactor_mul_totient_sq
    {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ^ n ≤ twoDivFactor (p ^ n) * (Nat.totient (p ^ n)) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.totient_prime_pow_succ hp k]
  rcases eq_or_lt_of_le hp.two_le with rfl | hp3
  · have hdvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    unfold twoDivFactor
    rw [ite_eq_left hdvd]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc
      2 ^ (k + 1) = 2 * (2 ^ k * 1) := by rw [Nat.pow_succ]; ring
      _ ≤ 2 * (2 ^ k * 2 ^ k) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ k) h1)
      _ = 2 * (2 ^ k * (2 - 1)) ^ 2 := by ring
  · have hp_odd : ¬ 2 ∣ p ^ (k + 1) := by
      intro hdvd2
      have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hdvd2
      rcases hp.eq_one_or_self_of_dvd 2 h2p with h1 | h2
      · omega
      · omega
    unfold twoDivFactor
    rw [ite_eq_right hp_odd, one_mul]
    have hpsq : p ≤ (p - 1) ^ 2 := by
      have hp3' : 3 ≤ p := hp3
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
      have hsub : r + 3 - 1 = r + 2 := by omega
      rw [hsub]
      nlinarith
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    calc
      p ^ (k + 1) = p ^ k * (1 * p) := by rw [Nat.pow_succ]; ring
      _ ≤ p ^ k * (p ^ k * (p - 1) ^ 2) :=
        Nat.mul_le_mul_left (p ^ k) (Nat.mul_le_mul hpk1 hpsq)
      _ = (p ^ k * (p - 1)) ^ 2 := by ring

private lemma le_twoDivFactor_mul_totient_sq :
    ∀ m : ℕ, 0 < m → m ≤ twoDivFactor m * (Nat.totient m) ^ 2 := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro h
    omega
  | one =>
    intro _
    unfold twoDivFactor
    norm_num
  | prime_pow p n hp hn =>
    intro _
    exact prime_pow_le_twoDivFactor_mul_totient_sq hp hn
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have hnot_both : ¬ (2 ∣ a ∧ 2 ∣ b) := by
      rintro ⟨hda, hdb⟩
      have hdg : 2 ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
      rw [hab] at hdg
      omega
    have hfac : twoDivFactor a * twoDivFactor b = twoDivFactor (a * b) := by
      unfold twoDivFactor
      have hab2 : 2 ∣ a * b ↔ 2 ∣ a ∨ 2 ∣ b := Nat.prime_two.dvd_mul
      by_cases h2a : 2 ∣ a
      · have h2b : ¬ 2 ∣ b := fun h => hnot_both ⟨h2a, h⟩
        have h2ab : 2 ∣ a * b := hab2.mpr (Or.inl h2a)
        simp [h2a, h2b, h2ab]
      · by_cases h2b : 2 ∣ b
        · have h2ab : 2 ∣ a * b := hab2.mpr (Or.inr h2b)
          simp [h2a, h2b, h2ab]
        · have h2ab : ¬ 2 ∣ a * b := by
            rw [hab2]
            tauto
          simp [h2a, h2b, h2ab]
    calc
      a * b ≤ (twoDivFactor a * (Nat.totient a) ^ 2) *
          (twoDivFactor b * (Nat.totient b) ^ 2) := Nat.mul_le_mul (iha ha_pos) (ihb hb_pos)
      _ = (twoDivFactor a * twoDivFactor b) * (Nat.totient a * Nat.totient b) ^ 2 := by ring
      _ = twoDivFactor (a * b) * (Nat.totient (a * b)) ^ 2 := by
        rw [hfac, Nat.totient_mul hab]

/-- **Sharp Elementary Inverse-Totient Inequality (`m ≤ 2 * φ(m)²`, Tight at `m = 2`)**:
Every positive integer `m` satisfies `m ≤ 2 * (Nat.totient m) ^ 2`. -/
theorem le_two_mul_totient_sq {m : ℕ} (hm : 0 < m) :
    m ≤ 2 * (Nat.totient m) ^ 2 := by
  have h1 := le_twoDivFactor_mul_totient_sq m hm
  have h2 : twoDivFactor m ≤ 2 := by
    unfold twoDivFactor
    split_ifs <;> omega
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-- **Cyclotomic Root-of-Unity Torsion Bound Explaining `torsionBound d = (2 * d) ^ (d + 1)`**:
Every `m ≥ 1` with `Nat.totient m ≤ d` satisfies `m ≤ torsionBound d`. -/
theorem totient_le_implies_le_torsionBound {m d : ℕ} (hm : 0 < m) (hphi : Nat.totient m ≤ d) :
    m ≤ torsionBound d := by
  have hphi_pos : 0 < Nat.totient m := Nat.totient_pos.mpr hm
  have hd_pos : 1 ≤ d := by omega
  unfold torsionBound
  calc
    m ≤ 2 * (Nat.totient m) ^ 2 := le_two_mul_totient_sq hm
    _ ≤ 2 * d ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hphi 2)
    _ ≤ (2 * d) ^ 2 := by nlinarith
    _ ≤ (2 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Splitting-Field Torsion Divisibility Into `skolemPeriod N`**:
Every cyclotomic order `m ≥ 1` whose degree `φ(m)` over `ℚ` fits inside a degree-`≤ N!`
splitting field (`Nat.totient m ≤ N.factorial`) divides `skolemPeriod N`. -/
theorem totient_le_factorial_implies_dvd_skolemPeriod
    {m N : ℕ} (hm : 0 < m) (hphi : Nat.totient m ≤ N.factorial) :
    m ∣ skolemPeriod N :=
  Nat.dvd_factorial hm (totient_le_implies_le_torsionBound hm hphi)

end TruthMines.MaurerCartanRidoutSkolemReductions
