import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-!
# `SkolemPositivity`: Exact Structural Equivalence, Dichotomy-Supplied Bounded-Window Decision Elimination, and the Order-6 Critical Unit-Circle Chord Window

Formalizes `SkolemPositivity.lean` from Levent Alpöge's December 7, 2026 release verbatim
(all 33 definitions and the 10-conjunct `SkolemPositivityStatement`) and proves three pure-kernel
Lean 4 results:

1. **Bounded-Window Decision Elimination for Dichotomy-Supplied Predicates
   (`classDichotomyEffective_implies_decisions`)**:
   Establishes `Primrec` closure for `recurrenceStep`, `listRecurrence`, `skolemPeriod`, and bounded
   residue-class positivity / ultimate-positivity window checkers, proving that given
   `ClassFormExists`, for **every** class predicate `P` supplied with `ClassDichotomyEffective P`,
   both `PositivityDecisionOn P` and `UltimatePositivityDecisionOn P` follow via explicit
   `Computable` decision procedures `f, g : List ℤ × List ℤ → Bool`.

2. **Exact Non-Weakening Structural Equivalence of `SkolemPositivity.Statement`
   (`positivityTame_implies_positivityOrderFive`,
   `simpleListDominant_and_simpleDominant_imply_simple_decisions`,
   `skolemPositivityStatement_iff_five_core_clauses`)**:
   Proves with zero weakening of quantifiers or constants that the 10-conjunct
   `SkolemPositivityStatement` is logically equivalent (`↔`) to 6 retained clauses (grouped as 5
   top-level blocks):
   `ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧ (PositivitySimpleDominant ∧ simpleListDominant)`.
   Specifically, `ClassDichotomyEffective IsTameClass` (together with `ClassFormExists` and
   `ClassFormCount`) eliminates the decision obligations for `IsTameClass` (`PositivityTame`),
   all three conjuncts of `PositivityStableOrOscillating`, and `PositivityOrderFive`, while the
   reduced statement still retains `PositivitySimpleDominant` (the positivity and
   ultimate-positivity decision procedures for `dominantDegree β Q = 0` classes, which together with
   `simpleListDominant` yield `positivitySimple` and `ultimatePositivitySimple`).

3. **Exact Unit-Circle Diophantine Window for the Order-6 Critical Obstruction
   (`criticalClass_negative_iff_unitCircle_chord`,
   `criticalClass_negative_forces_inverse_linear_circle_approx`)**:
   For any exponential-polynomial class witnessing `IsCriticalClass c β Q` with parameters
   `(l, z, A, B, C)` (`‖l‖ = 1`, `‖z‖ = 1`, `0 < A`, `0 < |B|`, `|B| < c * A`) and
   `0 < dominantModulus β`, proves via the exact algebraic chord identity
   `‖l ^ m - z‖ ^ 2 = 2 * (1 - (l ^ m / z).re)` that at every `x : ℝ` with `0 < A * x + C`,
   `dominantPart β Q x m < 0 ↔ B * (l ^ m / z).im < 0 ∧ ‖l ^ m - z‖ ^ 2 < 4 * B ^ 2 / ((A * x + C) ^ 2 + B ^ 2)`,
   forcing the `O(1 / m)` inhomogeneous unit-circle approximation
   `‖l ^ m - z‖ < 2 * |B| / (A * m + C)` whenever `dominantPart β Q m m < 0` (`0 < A * m + C`).
-/

set_option autoImplicit false

namespace TruthMines.RothThueAndSkolemPositivity

open scoped Polynomial

/-! ## Section 1: Verbatim `SkolemPositivity` Definitions -/

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

noncomputable def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

noncomputable def expPolySum {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def IsRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def IsClassForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum β Q m

def IsRecList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

noncomputable def dominantModulus {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

noncomputable def dominantIndices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  letI := Classical.decPred fun i : Fin s => ‖β i‖ = dominantModulus β
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus β

noncomputable def dominantPart {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m).re

noncomputable def dominantDegree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices β).sup fun i => (Q i).natDegree

noncomputable def dominantLead {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).coeff (dominantDegree β Q) * β i ^ m).re

noncomputable def dominantCount {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices β, ((Q i).natDegree + 1)

def IsStableClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m

def IsOscillatingClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead β Q m < 0

def IsCriticalClass (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m =
      dominantModulus β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def IsTameClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass β Q ∨ IsOscillatingClass β Q ∨ dominantCount β Q ≤ 5 ∨ dominantCount β Q = 7 ∨
    (dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q)

def ClassesSatisfy (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm u (skolemPeriod k) r β Q → 0 < s → P s β Q

def ClassFormExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q

def ClassFormCount : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

def SignThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m

def SignThresholdEffective : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWith N

def ClassDichotomyWith (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod k * m + r) < 0)

def ClassDichotomyEffective (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWith P N N'

def PositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (listRecurrence a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

def UltimatePositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (listRecurrence a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

def PositivityStableOrOscillating : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q)

def PositivitySimpleDominant : Prop :=
  PositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0) ∧
    UltimatePositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0)

def PositivityTame : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsTameClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsTameClass β Q)

def PositivityOrderFive : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecList a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

def simpleListDominant : Prop :=
  ∀ a init : List ℤ, IsSimpleList a init → IsRecList a init ∧
    ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) a.length (listRecurrence a init)

def positivitySimple : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
    (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

def ultimatePositivitySimple : Prop :=
  ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleList a init →
    (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

/-- Verbatim `SkolemPositivity.Statement`. -/
def SkolemPositivityStatement : Prop :=
  ClassFormExists ∧
  ClassFormCount ∧
  SignThresholdEffective ∧
  PositivityStableOrOscillating ∧
  PositivityTame ∧
  PositivitySimpleDominant ∧
  PositivityOrderFive ∧
  simpleListDominant ∧
  positivitySimple ∧
  ultimatePositivitySimple

/-! ## Section 2: `Primrec` Infrastructure & `IsRecList → IsRecurrence` Bridge -/

lemma skolemPeriod_pos (k : ℕ) : 0 < skolemPeriod k :=
  Nat.factorial_pos _

private lemma primrec₂_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have hiter : Primrec (fun p : ℕ × ℕ => ((fun acc => p.1 * acc)^[p.2]) 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine Primrec₂.uncurry.mp (hiter.of_eq fun ⟨a, b⟩ => ?_)
  change (fun acc => a * acc)^[b] 1 = a ^ b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]

private lemma primrec_nat_factorial : Primrec Nat.factorial := by
  have hstep : Primrec₂ (fun (n : ℕ) (acc : ℕ) => (n + 1) * acc) :=
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd).to₂
  have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) 1 (fun n acc => (n + 1) * acc)) :=
    Primrec.nat_rec₁ 1 hstep
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n + 1) * Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc) n = (n + 1).factorial
    rw [ih, Nat.factorial_succ]

lemma primrec_skolemPeriod : Primrec skolemPeriod := by
  have htor : Primrec torsionBound :=
    primrec₂_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
  exact primrec_nat_factorial.comp (htor.comp primrec_nat_factorial)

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
  | ofNat a => cases a <;> rfl
  | negSucc a => rfl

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

/-- Height upper bound `H = ∑ |a_i| + ∑ |init_j|` for pairs of integer lists. -/
def listPairHeight (p : List ℤ × List ℤ) : ℕ :=
  (p.1.map Int.natAbs).sum + (p.2.map Int.natAbs).sum

lemma primrec_listPairHeight : Primrec listPairHeight := by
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

lemma primrec_listRecurrence_uncurried :
    Primrec (fun q : (List ℤ × List ℤ) × ℕ => listRecurrence q.1.1 q.1.2 q.2) := by
  have hiter : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (recurrenceStep q.1.1)^[q.2] q.1.2) :=
    Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
      (primrec₂_recurrenceStep.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂
  refine ((Primrec.list_getD (0 : ℤ)).comp hiter (Primrec.const 0)).of_eq fun q => ?_
  unfold listRecurrence
  cases (recurrenceStep q.1.1)^[q.2] q.1.2 <;> rfl

/-- Exact bridge `IsRecList a init → IsRecurrence a.length (listPairHeight (a, init)) ...`:
every valid list recurrence pair `(a, init)` satisfies all hypotheses of `IsRecurrence`. -/
lemma isRecurrence_of_isRecList {a init : List ℤ} (hrec : IsRecList a init) :
    IsRecurrence a.length (listPairHeight (a, init))
      (fun i : Fin a.length => a.get i) (listRecurrence a init) := by
  obtain ⟨hlen_eq, hcoeff0⟩ := hrec
  rcases Nat.eq_zero_or_pos a.length with hlen0 | hk_pos
  · -- Empty list case a = [], init = []
    have ha_nil : a = [] := List.eq_nil_of_length_eq_zero hlen0
    have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero (hlen_eq.trans hlen0)
    have hstep_nil : ∀ m : ℕ, listRecurrence [] [] m = 0 := by
      have hiter_nil : ∀ m : ℕ, (recurrenceStep [])^[m + 1] [] = [0] := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih]
          rfl
      intro m
      cases m with
      | zero => rfl
      | succ m =>
        unfold listRecurrence
        rw [hiter_nil m]
        rfl
    refine ⟨?_, hcoeff0, ?_, ?_⟩
    · intro m
      have hfin0 : IsEmpty (Fin a.length) := by rw [hlen0]; infer_instance
      rw [Fintype.sum_empty]
      subst ha_nil hinit_nil
      exact hstep_nil _
    · intro i
      exact False.elim (Nat.not_lt_zero i.1 (hlen0 ▸ i.2))
    · intro i hi
      exact False.elim (Nat.not_lt_zero i (hlen0 ▸ hi))
  · -- Nonempty list case k = a.length > 0
    have hiter_len : ∀ m : ℕ, ((recurrenceStep a)^[m] init).length = a.length := by
      intro m
      induction m with
      | zero => exact hlen_eq
      | succ m ih =>
        rw [Function.iterate_succ_apply', recurrenceStep]
        simp only [List.length_append, List.length_tail, List.length_singleton]
        omega
    have hiter_get? : ∀ (j : ℕ) (hj : j < a.length) (m : ℕ),
        ((recurrenceStep a)^[m] init)[j]? = some (listRecurrence a init (m + j)) := by
      intro j
      induction j with
      | zero =>
        intro hj m
        unfold listRecurrence
        rw [Nat.add_zero]
        generalize hw : (recurrenceStep a)^[m] init = w
        have hw_len : w.length = a.length := hw ▸ hiter_len m
        cases w with
        | nil => simp at hw_len; omega
        | cons x xs => rfl
      | succ j ih =>
        intro hj m
        have hj' : j < a.length := by omega
        have h1 := ih hj' (m + 1)
        rw [Function.iterate_succ_apply'] at h1
        have htail :
            (recurrenceStep a ((recurrenceStep a)^[m] init))[j]? =
              ((recurrenceStep a)^[m] init)[j + 1]? := by
          generalize hw : (recurrenceStep a)^[m] init = w
          have hw_len : w.length = a.length := hw ▸ hiter_len m
          unfold recurrenceStep
          rw [List.getElem?_append_left (by simp [hw_len]; omega)]
          cases w with
          | nil => simp at hw_len; omega
          | cons x xs => rfl
        rw [← htail, h1, show m + 1 + j = m + (j + 1) by omega]
    have hiter_get : ∀ (j : ℕ) (hj : j < a.length) (m : ℕ)
        (hb : j < ((recurrenceStep a)^[m] init).length),
        ((recurrenceStep a)^[m] init)[j]'hb = listRecurrence a init (m + j) := by
      intro j hj m hb
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, hiter_get? j hj m]
    refine ⟨?_, hcoeff0, ?_, ?_⟩
    · intro m
      have hlast_idx : a.length - 1 < a.length := by omega
      have h1 := hiter_get? (a.length - 1) hlast_idx (m + 1)
      rw [show m + 1 + (a.length - 1) = m + a.length by omega,
        Function.iterate_succ_apply'] at h1
      set w := (recurrenceStep a)^[m] init
      have hw_len : w.length = a.length := hiter_len m
      have hlast_val :
          (recurrenceStep a w)[a.length - 1]? =
            some (List.zipWith (· * ·) a w).sum := by
        unfold recurrenceStep
        have htail_len : w.tail.length = a.length - 1 := by simp [hw_len]
        rw [List.getElem?_append_right (by omega)]
        simp [htail_len]
      have hsum_eq : listRecurrence a init (m + a.length) = (List.zipWith (· * ·) a w).sum :=
        Option.some.inj (h1.symm.trans hlast_val)
      rw [hsum_eq]
      have hzip_ofFn :
          List.zipWith (· * ·) a w =
            List.ofFn (fun i : Fin a.length => a.get i * listRecurrence a init (m + i.1)) := by
        apply List.ext_getElem
        · simp [hw_len]
        · intro i hi1 hi2
          have hi : i < a.length := by simpa [hw_len] using hi1
          have hiw : i < w.length := by simpa [hw_len] using hi
          simp only [List.getElem_zipWith, List.getElem_ofFn]
          congr 1
          exact hiter_get i hi m hiw
      rw [hzip_ofFn, Fin.sum_univ_def, List.ofFn_eq_map]
    · intro i
      have hmem : a.get i ∈ a := List.get_mem a i
      have hle : (a.get i).natAbs ≤ listPairHeight (a, init) := by
        dsimp only [listPairHeight]
        have h1 := natAbs_mem_le_sum_map_natAbs hmem
        omega
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hle
    · intro i hi
      have h0 := (hiter_get i hi 0 (hlen_eq.symm ▸ hi)).symm
      rw [Nat.zero_add] at h0
      rw [h0]
      have hmem : init[i]'(hlen_eq.symm ▸ hi) ∈ init := List.getElem_mem _
      have hle : (init[i]'(hlen_eq.symm ▸ hi)).natAbs ≤ listPairHeight (a, init) := by
        dsimp only [listPairHeight]
        have h1 := natAbs_mem_le_sum_map_natAbs hmem
        omega
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hle

/-! ## Section 3: Bounded-Window Computability Elimination & Exact 10-to-5 Collapse -/

/-- Bounded prefix window checker for Positivity: checks `0 ≤ u(n)` for all
`n < skolemPeriod k * (max b₁ b₂ + 1)`. -/
def checkPosWindow (q : (List ℤ × List ℤ) × (ℕ × ℕ)) : Bool :=
  let L := skolemPeriod q.1.1.length
  let M := max q.2.1 q.2.2
  (((List.range (L * (M + 1))).filter
    (fun n => decide (listRecurrence q.1.1 q.1.2 n < 0))).isEmpty)

/-- Bounded shell checker for Ultimate Positivity: checks `0 ≤ u(L * (b₁ + j) + r)` for all
`r < L` and `j < max b₁ b₂ + 1 - b₁` (i.e. all `b₁ ≤ m ≤ max b₁ b₂`). -/
def checkUltPosWindow (q : (List ℤ × List ℤ) × (ℕ × ℕ)) : Bool :=
  let L := skolemPeriod q.1.1.length
  let b₁ := q.2.1
  let span := max q.2.1 q.2.2 + 1 - b₁
  (((List.range (L * span)).filter
    (fun t =>
      let r := t % L
      let j := t / L
      decide (listRecurrence q.1.1 q.1.2 (L * (b₁ + j) + r) < 0))).isEmpty)

private lemma primrec_list_isEmpty_nat : Primrec (List.isEmpty : List ℕ → Bool) := by
  have h : Primrec (fun l : List ℕ => decide (l.length = 0)) :=
    (Primrec.eq.comp Primrec.list_length (Primrec.const 0)).decide
  refine h.of_eq fun l => ?_
  cases l <;> rfl

lemma primrec_checkPosWindow : Primrec checkPosWindow := by
  have hL : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => skolemPeriod q.1.1.length) :=
    primrec_skolemPeriod.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
  have hM : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => max q.2.1 q.2.2) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hbound : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) =>
      skolemPeriod q.1.1.length * (max q.2.1 q.2.2 + 1)) :=
    Primrec.nat_mul.comp hL (Primrec.nat_add.comp hM (Primrec.const 1))
  have hneg : PrimrecPred (fun z : ℤ => z < 0) :=
    (PrimrecPred.not primrecPred_int_nonneg).of_eq fun z => not_le
  have hrel : PrimrecRel (fun (n : ℕ) (q : (List ℤ × List ℤ) × (ℕ × ℕ)) =>
      listRecurrence q.1.1 q.1.2 n < 0) :=
    hneg.comp (primrec_listRecurrence_uncurried.comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd) Primrec.fst))
  have hfilt : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) =>
      (List.range (skolemPeriod q.1.1.length * (max q.2.1 q.2.2 + 1))).filter
        (fun n => decide (listRecurrence q.1.1 q.1.2 n < 0))) :=
    ((PrimrecRel.listFilter hrel).comp (Primrec.list_range.comp hbound) Primrec.id).of_eq
      fun _ => rfl
  exact (primrec_list_isEmpty_nat.comp hfilt).of_eq fun _ => rfl

lemma primrec_checkUltPosWindow : Primrec checkUltPosWindow := by
  have hL : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => skolemPeriod q.1.1.length) :=
    primrec_skolemPeriod.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
  have hb1 : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hM : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => max q.2.1 q.2.2) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hspan : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) => max q.2.1 q.2.2 + 1 - q.2.1) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hM (Primrec.const 1)) hb1
  have hbound : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) =>
      skolemPeriod q.1.1.length * (max q.2.1 q.2.2 + 1 - q.2.1)) :=
    Primrec.nat_mul.comp hL hspan
  have hneg : PrimrecPred (fun z : ℤ => z < 0) :=
    (PrimrecPred.not primrecPred_int_nonneg).of_eq fun z => not_le
  have hidx : Primrec (fun p : ℕ × ((List ℤ × List ℤ) × (ℕ × ℕ)) =>
      let L := skolemPeriod p.2.1.1.length
      L * (p.2.2.1 + p.1 / L) + p.1 % L) := by
    have pL : Primrec (fun p : ℕ × ((List ℤ × List ℤ) × (ℕ × ℕ)) => skolemPeriod p.2.1.1.length) :=
      hL.comp Primrec.snd
    have pb1 : Primrec (fun p : ℕ × ((List ℤ × List ℤ) × (ℕ × ℕ)) => p.2.2.1) :=
      hb1.comp Primrec.snd
    have pj : Primrec (fun p : ℕ × ((List ℤ × List ℤ) × (ℕ × ℕ)) => p.1 / skolemPeriod p.2.1.1.length) :=
      Primrec.nat_div.comp Primrec.fst pL
    have pr : Primrec (fun p : ℕ × ((List ℤ × List ℤ) × (ℕ × ℕ)) => p.1 % skolemPeriod p.2.1.1.length) :=
      Primrec.nat_mod.comp Primrec.fst pL
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp pL (Primrec.nat_add.comp pb1 pj)) pr
  have hrel : PrimrecRel (fun (t : ℕ) (q : (List ℤ × List ℤ) × (ℕ × ℕ)) =>
      let L := skolemPeriod q.1.1.length
      listRecurrence q.1.1 q.1.2 (L * (q.2.1 + t / L) + t % L) < 0) :=
    hneg.comp (primrec_listRecurrence_uncurried.comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd) hidx))
  have hfilt : Primrec (fun q : (List ℤ × List ℤ) × (ℕ × ℕ) =>
      (List.range (skolemPeriod q.1.1.length * (max q.2.1 q.2.2 + 1 - q.2.1))).filter
        (fun t =>
          let L := skolemPeriod q.1.1.length
          decide (listRecurrence q.1.1 q.1.2 (L * (q.2.1 + t / L) + t % L) < 0))) :=
    ((PrimrecRel.listFilter hrel).comp (Primrec.list_range.comp hbound) Primrec.id).of_eq
      fun _ => rfl
  exact (primrec_list_isEmpty_nat.comp hfilt).of_eq fun _ => rfl

private lemma zero_of_isClassForm_zero {u : ℕ → ℤ} {L r : ℕ}
    {β : Fin 0 → ℂ} {Q : Fin 0 → ℂ[X]}
    (hcf : IsClassForm u L r β Q) (m : ℕ) : u (L * m + r) = 0 := by
  have hC : (u (L * m + r) : ℂ) = 0 := by
    rw [hcf.2.2.2 m]
    unfold expPolySum
    simp
  exact_mod_cast hC

/-- **Unconditional Bounded-Window Computability Elimination**:
Assuming `ClassFormExists`, for every class predicate `P`, `ClassDichotomyEffective P`
unconditionally implies both `PositivityDecisionOn P` and `UltimatePositivityDecisionOn P`. -/
theorem classDichotomyEffective_implies_decisions
    (hexists : ClassFormExists)
    {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hdich : ClassDichotomyEffective P) :
    PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P := by
  rcases hdich with ⟨N, N', hcompN, hcompN', hdichW⟩
  have hlen_c : Computable (fun p : List ℤ × List ℤ => p.1.length) :=
    (Primrec.list_length.comp Primrec.fst).to_comp
  have hH_c : Computable listPairHeight := primrec_listPairHeight.to_comp
  have hb1_c : Computable (fun p : List ℤ × List ℤ => N p.1.length (listPairHeight p)) :=
    hcompN.comp hlen_c hH_c
  have hb2_c : Computable (fun p : List ℤ × List ℤ => N' p.1.length (listPairHeight p)) :=
    hcompN'.comp hlen_c hH_c
  have hbounds_c : Computable (fun p : List ℤ × List ℤ =>
      (N p.1.length (listPairHeight p), N' p.1.length (listPairHeight p))) :=
    Computable.pair hb1_c hb2_c
  let f : List ℤ × List ℤ → Bool := fun p =>
    checkPosWindow (p, (N p.1.length (listPairHeight p), N' p.1.length (listPairHeight p)))
  let g : List ℤ × List ℤ → Bool := fun p =>
    checkUltPosWindow (p, (N p.1.length (listPairHeight p), N' p.1.length (listPairHeight p)))
  have hf_c : Computable f :=
    primrec_checkPosWindow.to_comp.comp (Computable.pair Computable.id hbounds_c)
  have hg_c : Computable g :=
    primrec_checkUltPosWindow.to_comp.comp (Computable.pair Computable.id hbounds_c)
  refine ⟨⟨f, hf_c, ?_⟩, ⟨g, hg_c, ?_⟩⟩
  · -- Proof of PositivityDecisionOn P
    intro a init hrecL hsat
    set k := a.length
    set H := listPairHeight (a, init)
    set L := skolemPeriod k
    set b₁ := N k H
    set b₂ := N' k H
    set M := max b₁ b₂
    have hL_pos : 0 < L := skolemPeriod_pos k
    have hrec : IsRecurrence k H (fun i => a.get i) (listRecurrence a init) :=
      isRecurrence_of_isRecList hrecL
    have hf_iff :
        f (a, init) = true ↔ ∀ n < L * (M + 1), 0 ≤ listRecurrence a init n := by
      dsimp only [f, checkPosWindow]
      rw [List.isEmpty_iff, List.filter_eq_nil_iff]
      constructor
      · intro h n hn
        have hnot := h n (List.mem_range.mpr hn)
        by_contra hlt
        exact hnot (decide_eq_true (not_le.mp hlt))
      · intro h n hn
        have hle := h n (List.mem_range.mp hn)
        intro hdec
        exact (not_lt.mpr hle) (of_decide_eq_true hdec)
    rw [hf_iff]
    constructor
    · intro hwin n
      rcases lt_or_ge n (L * (M + 1)) with hlt | hge
      · exact hwin n hlt
      · let r := n % L
        let m := n / L
        have hr_lt : r < L := Nat.mod_lt n hL_pos
        have hn_eq : L * m + r = n := Nat.div_add_mod n L
        have hm_gt : M < m := by
          by_contra hnot
          have hm_le : m ≤ M := not_lt.mp hnot
          have : L * m + r < L * (M + 1) := by
            calc
              L * m + r < L * m + L := Nat.add_lt_add_left hr_lt _
              _ = L * (m + 1) := (Nat.mul_succ L m).symm
              _ ≤ L * (M + 1) := Nat.mul_le_mul_left L (Nat.succ_le_succ hm_le)
          omega
        obtain ⟨s, β, Q, hcf⟩ := hexists k H (fun i => a.get i) (listRecurrence a init) hrec r hr_lt
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · rw [← hn_eq, zero_of_isClassForm_zero hcf m]
        · have hP : P s β Q := hsat r hr_lt s β Q hcf hs_pos
          rcases hdichW k H (fun i => a.get i) (listRecurrence a init) hrec r hr_lt s β Q hcf hs_pos hP
            with hall_ge | ⟨⟨m₀, _, hm₀_le, hm₀_neg⟩, _⟩
          · rw [← hn_eq]
            exact hall_ge m ((le_max_left b₁ b₂).trans hm_gt.le)
          · exfalso
            have hm₀_M : m₀ ≤ M := hm₀_le.trans (le_max_right b₁ b₂)
            have hn₀_lt : L * m₀ + r < L * (M + 1) := by
              calc
                L * m₀ + r < L * m₀ + L := Nat.add_lt_add_left hr_lt _
                _ = L * (m₀ + 1) := (Nat.mul_succ L m₀).symm
                _ ≤ L * (M + 1) := Nat.mul_le_mul_left L (Nat.succ_le_succ hm₀_M)
            exact (not_lt.mpr (hwin (L * m₀ + r) hn₀_lt)) hm₀_neg
    · intro hall n _
      exact hall n
  · -- Proof of UltimatePositivityDecisionOn P
    intro a init hrecL hsat
    set k := a.length
    set H := listPairHeight (a, init)
    set L := skolemPeriod k
    set b₁ := N k H
    set b₂ := N' k H
    set M := max b₁ b₂
    set span := M + 1 - b₁
    have hL_pos : 0 < L := skolemPeriod_pos k
    have hrec : IsRecurrence k H (fun i => a.get i) (listRecurrence a init) :=
      isRecurrence_of_isRecList hrecL
    have hg_iff :
        g (a, init) = true ↔
          ∀ r < L, ∀ m, b₁ ≤ m → m ≤ M → 0 ≤ listRecurrence a init (L * m + r) := by
      dsimp only [g, checkUltPosWindow]
      rw [List.isEmpty_iff, List.filter_eq_nil_iff]
      constructor
      · intro h r hr m hmb1 hmM
        let j := m - b₁
        have hj_lt : j < span := by dsimp only [j, span]; omega
        let t := L * j + r
        have ht_lt : t < L * span := by
          calc
            L * j + r < L * j + L := Nat.add_lt_add_left hr _
            _ = L * (j + 1) := (Nat.mul_succ L j).symm
            _ ≤ L * span := Nat.mul_le_mul_left L hj_lt
        have ht_mod : t % L = r := by
          dsimp only [t]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        have ht_div : t / L = j := by
          dsimp only [t]
          rw [Nat.mul_add_div hL_pos, Nat.div_eq_zero_iff.mpr (Or.inr hr), Nat.add_zero]
        have hnot := h t (List.mem_range.mpr ht_lt)
        rw [ht_mod, ht_div, show b₁ + j = m by omega] at hnot
        by_contra hlt
        exact hnot (decide_eq_true (not_le.mp hlt))
      · intro h t ht
        have ht_lt : t < L * span := List.mem_range.mp ht
        have hr_lt : t % L < L := Nat.mod_lt t hL_pos
        have hj_lt : t / L < span := (Nat.div_lt_iff_lt_mul hL_pos).mpr (by rw [Nat.mul_comm]; exact ht_lt)
        have hm_b1 : b₁ ≤ b₁ + t / L := Nat.le_add_right _ _
        have hm_M : b₁ + t / L ≤ M := by
          have hb1M : b₁ ≤ M := le_max_left _ _
          dsimp only [span] at hj_lt
          omega
        have hle := h (t % L) hr_lt (b₁ + t / L) hm_b1 hm_M
        intro hdec
        exact (not_lt.mpr hle) (of_decide_eq_true hdec)
    rw [hg_iff, Filter.eventually_atTop]
    constructor
    · intro hshell
      refine ⟨L * b₁, fun n hn => ?_⟩
      let r := n % L
      let m := n / L
      have hr_lt : r < L := Nat.mod_lt n hL_pos
      have hn_eq : L * m + r = n := Nat.div_add_mod n L
      have hm_ge : b₁ ≤ m := by
        by_contra hlt
        have hm1 : m + 1 ≤ b₁ := not_le.mp hlt
        have : L * m + r < L * b₁ := by
          calc
            L * m + r < L * m + L := Nat.add_lt_add_left hr_lt _
            _ = L * (m + 1) := (Nat.mul_succ L m).symm
            _ ≤ L * b₁ := Nat.mul_le_mul_left L hm1
        omega
      obtain ⟨s, β, Q, hcf⟩ := hexists k H (fun i => a.get i) (listRecurrence a init) hrec r hr_lt
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · rw [← hn_eq, zero_of_isClassForm_zero hcf m]
      · have hP : P s β Q := hsat r hr_lt s β Q hcf hs_pos
        rcases hdichW k H (fun i => a.get i) (listRecurrence a init) hrec r hr_lt s β Q hcf hs_pos hP
          with hall_ge | ⟨⟨m₀, hm₀_ge, hm₀_le, hm₀_neg⟩, _⟩
        · rw [← hn_eq]
          exact hall_ge m hm_ge
        · exfalso
          have hm₀_M : m₀ ≤ M := hm₀_le.trans (le_max_right b₁ b₂)
          exact (not_lt.mpr (hshell r hr_lt m₀ hm₀_ge hm₀_M)) hm₀_neg
    · rintro ⟨N₀, hN₀⟩ r hr m hmb1 hmM
      by_contra hlt
      replace hlt : listRecurrence a init (L * m + r) < 0 := not_le.mp hlt
      obtain ⟨s, β, Q, hcf⟩ := hexists k H (fun i => a.get i) (listRecurrence a init) hrec r hr
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · rw [zero_of_isClassForm_zero hcf m] at hlt
        omega
      · have hP : P s β Q := hsat r hr s β Q hcf hs_pos
        rcases hdichW k H (fun i => a.get i) (listRecurrence a init) hrec r hr s β Q hcf hs_pos hP
          with hall_ge | ⟨_, hinf_neg⟩
        · exact (not_lt.mpr (hall_ge m hmb1)) hlt
        · obtain ⟨m', hm'_ge, hm'_neg⟩ := hinf_neg (N₀ + 1)
          have hn'_ge : N₀ ≤ L * m' + r := by
            have hLm' : 1 * m' ≤ L * m' := Nat.mul_le_mul_right m' hL_pos
            omega
          exact (not_lt.mpr (hN₀ (L * m' + r) hn'_ge)) hm'_neg

/-- Contravariance of `ClassDichotomyEffective`: if `P₁` implies `P₂`, then
`ClassDichotomyEffective P₂ → ClassDichotomyEffective P₁`. -/
lemma classDichotomyEffective_mono
    {P₁ P₂ : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (himp : ∀ s β Q, P₁ s β Q → P₂ s β Q)
    (hdich : ClassDichotomyEffective P₂) : ClassDichotomyEffective P₁ := by
  rcases hdich with ⟨N, N', hN, hN', hw⟩
  exact ⟨N, N', hN, hN', fun k H a u hrec r hr s β Q hcf hs hp1 =>
    hw k H a u hrec r hr s β Q hcf hs (himp s β Q hp1)⟩

/-- **Unconditional Order-5 Positivity Deduction From `ClassFormCount` & `PositivityTame`**:
Whenever `a.length ≤ 5`, `ClassFormCount` forces `dominantCount β Q ≤ ∑ i, (deg Q_i + 1) ≤ a.length ≤ 5`,
so every residue class automatically satisfies `IsTameClass β Q`; thus `PositivityTame`
unconditionally implies `PositivityOrderFive`. -/
theorem positivityTame_implies_positivityOrderFive
    (hcount : ClassFormCount) (htame : PositivityTame) : PositivityOrderFive := by
  rcases htame with ⟨_, ⟨f, hf_c, hf_spec⟩, ⟨g, hg_c, hg_spec⟩⟩
  refine ⟨f, g, hf_c, hg_c, fun a init hrecL hlen5 => ?_⟩
  have hrec : IsRecurrence a.length (listPairHeight (a, init))
      (fun i => a.get i) (listRecurrence a init) := isRecurrence_of_isRecList hrecL
  have hsat : ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init) := by
    intro r hr s β Q hcf _
    have htot := hcount a.length (listPairHeight (a, init)) (fun i => a.get i)
      (listRecurrence a init) hrec r hr s β Q hcf
    have hdom_le : dominantCount β Q ≤ ∑ i : Fin s, ((Q i).natDegree + 1) := by
      unfold dominantCount
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact Or.inr (Or.inr (Or.inl ((hdom_le.trans htot).trans hlen5)))
  exact ⟨hf_spec a init hrecL hsat, hg_spec a init hrecL hsat⟩

/-- `simpleListDominant` and `PositivitySimpleDominant` unconditionally imply both
`positivitySimple` and `ultimatePositivitySimple`. -/
theorem simpleListDominant_and_simpleDominant_imply_simple_decisions
    (hdom : simpleListDominant) (hdec : PositivitySimpleDominant) :
    positivitySimple ∧ ultimatePositivitySimple := by
  rcases hdec with ⟨⟨f, hf_c, hf_spec⟩, ⟨g, hg_c, hg_spec⟩⟩
  refine ⟨⟨f, hf_c, fun a init hsimp => ?_⟩, ⟨g, hg_c, fun a init hsimp => ?_⟩⟩
  · obtain ⟨hrecL, hsat⟩ := hdom a init hsimp
    exact hf_spec a init hrecL hsat
  · obtain ⟨hrecL, hsat⟩ := hdom a init hsimp
    exact hg_spec a init hrecL hsat

/-- **Exact Non-Weakening Structural Equivalence for `SkolemPositivity.Statement`**:
The 10-conjunct `SkolemPositivityStatement` is logically equivalent (`↔`) without weakening to
6 retained clauses (`ClassFormExists`, `ClassFormCount`, `SignThresholdEffective`,
`ClassDichotomyEffective IsTameClass`, `PositivitySimpleDominant`, and `simpleListDominant`),
eliminating the decision obligations for predicates supplied with an effective class dichotomy
(`PositivityTame`, `PositivityStableOrOscillating`, and hence `PositivityOrderFive`) as well as
`positivitySimple` and `ultimatePositivitySimple`, while retaining the dominant-degree-zero
decisions in `PositivitySimpleDominant`. -/
theorem skolemPositivityStatement_iff_five_core_clauses :
    SkolemPositivityStatement ↔
      ClassFormExists ∧
      ClassFormCount ∧
      SignThresholdEffective ∧
      ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
      (PositivitySimpleDominant ∧ simpleListDominant) := by
  constructor
  · rintro ⟨hex, hcnt, hsign, _, ⟨htame_dich, _, _⟩, hsimp_dec, _, hsimp_dom, _, _⟩
    exact ⟨hex, hcnt, hsign, htame_dich, ⟨hsimp_dec, hsimp_dom⟩⟩
  · rintro ⟨hex, hcnt, hsign, htame_dich, ⟨hsimp_dec, hsimp_dom⟩⟩
    have htame_decs := classDichotomyEffective_implies_decisions hex htame_dich
    have htame : PositivityTame := ⟨htame_dich, htame_decs.1, htame_decs.2⟩
    have hso_dich :
        ClassDichotomyEffective (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) :=
      classDichotomyEffective_mono
        (fun _ _ _ h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) htame_dich
    have hso_decs := classDichotomyEffective_implies_decisions hex hso_dich
    have hso : PositivityStableOrOscillating := ⟨hso_dich, hso_decs.1, hso_decs.2⟩
    have hord5 : PositivityOrderFive := positivityTame_implies_positivityOrderFive hcnt htame
    obtain ⟨hpos_s, hult_s⟩ :=
      simpleListDominant_and_simpleDominant_imply_simple_decisions hsimp_dom hsimp_dec
    exact ⟨hex, hcnt, hsign, hso, htame, hsimp_dec, hord5, hsimp_dom, hpos_s, hult_s⟩

/-! ## Section 4: Order-6 Critical Class Unit-Circle Chord Equivalence -/

private lemma unit_circle_div_re_im_sq {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) (m : ℕ) :
    ((l ^ m / z).re) ^ 2 + ((l ^ m / z).im) ^ 2 = 1 ∧
      ‖l ^ m - z‖ ^ 2 = 2 * (1 - (l ^ m / z).re) := by
  set w : ℂ := l ^ m / z
  have hnw : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_div, norm_pow, hl, hz, one_pow, div_one]
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
  have hre_im : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq w
    rw [hnw, one_pow, Complex.normSq_apply] at hns
    nlinarith
  refine ⟨hre_im, ?_⟩
  have hsub : l ^ m - z = (w - 1) * z := by
    dsimp only [w]
    field_simp [hz_ne]
  rw [hsub, norm_mul, hz, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linarith

/-- **Exact Unit-Circle Chord Characterization of Negativity in `IsCriticalClass`**:
Suppose `‖l‖ = 1`, `‖z‖ = 1`, `0 < ρ`, and `dominantPart_val = ρ ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)`.
Then for every `x : ℝ` with `0 < A * x + C` and every `m : ℕ`:
`dominantPart_val < 0 ↔ B * (l ^ m / z).im < 0 ∧ ‖l ^ m - z‖ ^ 2 < 4 * B ^ 2 / ((A * x + C) ^ 2 + B ^ 2)`. -/
theorem criticalClass_negative_iff_unitCircle_chord
    {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1)
    {ρ A B C x : ℝ} (hρ : 0 < ρ) (hP : 0 < A * x + C) (m : ℕ) :
    ρ ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im) < 0 ↔
      B * (l ^ m / z).im < 0 ∧
        ‖l ^ m - z‖ ^ 2 < 4 * B ^ 2 / ((A * x + C) ^ 2 + B ^ 2) := by
  obtain ⟨hcircle, hchord⟩ := unit_circle_div_re_im_sq hl hz m
  set P : ℝ := A * x + C
  set u : ℝ := (l ^ m / z).re
  set v : ℝ := (l ^ m / z).im
  have hρm : 0 < ρ ^ m := pow_pos hρ m
  have hmul_iff :
      ρ ^ m * (P * (1 - u) + B * v) < 0 ↔ P * (1 - u) + B * v < 0 :=
    ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hρm h⟩
  rw [hmul_iff, hchord]
  have hu_le1 : u ≤ 1 := by
    have : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    nlinarith [sq_nonneg (u - 1)]
  have h1u_nn : 0 ≤ 1 - u := by linarith
  have hden_pos : 0 < P ^ 2 + B ^ 2 := by positivity
  constructor
  · intro hneg
    have hBv_neg : B * v < 0 := by nlinarith
    have h1u_pos : 0 < 1 - u := by
      refine lt_of_le_of_ne h1u_nn fun h0 => ?_
      have hu1 : u = 1 := by linarith
      have hv0 : v = 0 := by
        have : v ^ 2 = 0 := by rw [hu1] at hcircle; linarith
        exact sq_eq_zero_iff.mp this
      rw [hv0, mul_zero] at hBv_neg
      linarith
    refine ⟨hBv_neg, ?_⟩
    rw [lt_div_iff₀ hden_pos]
    have hlt_neg : P * (1 - u) < -(B * v) := by linarith
    have hsq_lt : (P * (1 - u)) ^ 2 < (-(B * v)) ^ 2 := by
      have hnn : 0 ≤ P * (1 - u) := mul_nonneg hP.le h1u_nn
      nlinarith
    have hv2 : v ^ 2 = (1 - u) * (1 + u) := by linarith
    have hdiv1 : P ^ 2 * (1 - u) < B ^ 2 * (1 + u) := by
      have : (1 - u) * (P ^ 2 * (1 - u)) < (1 - u) * (B ^ 2 * (1 + u)) := by
        calc
          (1 - u) * (P ^ 2 * (1 - u)) = (P * (1 - u)) ^ 2 := by ring
          _ < (-(B * v)) ^ 2 := hsq_lt
          _ = B ^ 2 * v ^ 2 := by ring
          _ = (1 - u) * (B ^ 2 * (1 + u)) := by rw [hv2]; ring
      exact lt_of_mul_lt_mul_left this h1u_nn
    linarith
  · rintro ⟨hBv_neg, hchord_lt⟩
    rw [lt_div_iff₀ hden_pos] at hchord_lt
    have hv_ne : v ≠ 0 := fun hv0 => by rw [hv0, mul_zero] at hBv_neg; linarith
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
    have h1u_pos : 0 < 1 - u := by
      have hu2_lt1 : u ^ 2 < 1 := by linarith
      nlinarith
    have hv2 : v ^ 2 = (1 - u) * (1 + u) := by linarith
    have hP2_lt : P ^ 2 * (1 - u) < B ^ 2 * (1 + u) := by linarith
    have hsq_lt : (P * (1 - u)) ^ 2 < (-(B * v)) ^ 2 := by
      calc
        (P * (1 - u)) ^ 2 = (1 - u) * (P ^ 2 * (1 - u)) := by ring
        _ < (1 - u) * (B ^ 2 * (1 + u)) := mul_lt_mul_of_pos_left hP2_lt h1u_pos
        _ = B ^ 2 * v ^ 2 := by rw [hv2]; ring
        _ = (-(B * v)) ^ 2 := by ring
    have hsum_pos : 0 < P * (1 - u) + -(B * v) := by linarith [mul_pos hP h1u_pos]
    nlinarith

/-- **Inverse-Linear Unit-Circle Diophantine Approximation Requirement on `IsCriticalClass`**:
Whenever `(β, Q)` satisfies the `IsCriticalClass` formula with `0 < dominantModulus β`, `‖l‖ = 1`,
`‖z‖ = 1`, and `0 < A`, every index `m : ℕ` with `0 < A * (m : ℝ) + C` and
`dominantPart β Q (m : ℝ) m < 0` forces `‖l ^ m - z‖ < 2 * |B| / (A * (m : ℝ) + C)`. -/
theorem criticalClass_negative_forces_inverse_linear_circle_approx
    {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hρ : 0 < dominantModulus β)
    {l z : ℂ} {A B C : ℝ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1)
    (hform : ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m =
      dominantModulus β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im))
    {m : ℕ} (hP : 0 < A * (m : ℝ) + C) (hneg : dominantPart β Q (m : ℝ) m < 0) :
    ‖l ^ m - z‖ < 2 * |B| / (A * (m : ℝ) + C) := by
  rw [hform (m : ℝ) m] at hneg
  obtain ⟨_, hchord_lt⟩ := (criticalClass_negative_iff_unitCircle_chord hl hz hρ hP m).mp hneg
  have hden_le : (A * (m : ℝ) + C) ^ 2 ≤ (A * (m : ℝ) + C) ^ 2 + B ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg B)
  have hfrac_le :
      4 * B ^ 2 / ((A * (m : ℝ) + C) ^ 2 + B ^ 2) ≤ (2 * |B| / (A * (m : ℝ) + C)) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]
    have h4 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
    rw [h4]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hP) hden_le
  have hsq_lt : ‖l ^ m - z‖ ^ 2 < (2 * |B| / (A * (m : ℝ) + C)) ^ 2 :=
    lt_of_lt_of_le hchord_lt hfrac_le
  have hrhs_nn : 0 ≤ 2 * |B| / (A * (m : ℝ) + C) := by positivity
  have hnorm_nn : 0 ≤ ‖l ^ m - z‖ := norm_nonneg _
  nlinarith

end TruthMines.RothThueAndSkolemPositivity
