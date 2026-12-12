/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Polynomial Shift Calculus, Canonical `IsClassForm` Uniqueness, and Unconditional Proofs of `ClassFormExists`, `ClassFormCount`, and `simpleListDominant`

This module formalizes the shift-operator algebra and exponential-polynomial structure theory for
`SkolemPositivity.lean` in Levent Alpöge's December 2026 41-statement release:

1. **Linear independence of exponential polynomials & canonical uniqueness of `IsClassForm`
   (`expPolySum_eq_zero_imp_all_zero`, `isClassForm_unique_up_to_equiv`)**:
   Over any characteristic-zero field `F`, twisted forward-difference operators
   `Δ_{β₀}(f)(m) = f(m + 1) - β₀ f(m)` prove that if `β : Fin s → F` is injective with `β i ≠ 0`
   and `∑_i Q_i(m) β_i^m = 0` for all `m : ℕ`, then `Q_i = 0` for all `i`. Consequently, for any
   sequence `u : ℕ → ℤ`, modulus `L`, and residue `r`, any two class representations
   `IsClassForm u L r β₁ Q₁` and `IsClassForm u L r β₂ Q₂` agree up to a bijection
   `σ : Fin s₁ ≃ Fin s₂` (`β₂ ∘ σ = β₁` and `Q₂ ∘ σ = Q₁`).
2. **Shift-operator Bézout splitting, falling-factorial discrete antiderivatives, and generalized
   eigenfunction decomposition (`exists_expPolySum_of_monic_shift_ker`)**:
   Every complex sequence `v : ℕ → ℂ` annihilated by `χ(S)` for a monic polynomial `χ ∈ ℂ[X]` with
   `χ(0) ≠ 0` admits an exponential-polynomial decomposition over distinct nonzero roots of `χ`
   with `∑_j (deg P_j + 1) ≤ deg χ` (and `deg P_j = 0` whenever `χ` is separable).
3. **Unconditional proofs of three conjuncts of `SkolemPositivity.Statement`
   (`classFormExists_holds`, `classFormCount_holds`, `simpleListDominant_holds`)**:
   Combining progression restriction `n = L m + r`, fiberwise root grouping `(α_j)^L`, and
   `isClassForm_unique_up_to_equiv` unconditionally settles `ClassFormExists`, `ClassFormCount`,
   and `simpleListDominant`.
-/

set_option autoImplicit false

namespace TruthMines.SkolemPositivityClassFormCollapse

open scoped BigOperators Polynomial
open Polynomial

/-! ## 1. Verbatim `SkolemPositivity` definitions (`SkolemPositivity.lean` lines 16–190) -/

/-- Order-`k` integer linear recurrence (`SkolemPositivity.lean` line 16). -/
def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

/-- Characteristic polynomial `X^k - ∑_{i < k} a_i X^i ∈ ℚ[X]` (`SkolemPositivity.lean` line 19). -/
noncomputable def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

/-- Cyclotomic torsion bound `(2 * d)^(d + 1)` (`SkolemPositivity.lean` line 22). -/
def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

/-- Exponential-polynomial sum `∑_i P_i(k) α_i^k` (`SkolemPositivity.lean` line 34). -/
noncomputable def expPolySum {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

/-- Skolem–Mahler–Lech period `(torsionBound N!)!` (`SkolemPositivity.lean` line 37). -/
def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

/-- One step of list-encoded state evolution (`SkolemPositivity.lean` line 49). -/
def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

/-- `m`-th term of a list-encoded linear recurrence (`SkolemPositivity.lean` line 51). -/
def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

/-- Simple (separable, non-degenerate) list-encoded recurrence (`SkolemPositivity.lean` line 53). -/
def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

/-- Height-bounded non-degenerate order-`k` recurrence (`SkolemPositivity.lean` line 66). -/
def IsRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

/-- Exponential-polynomial representation on the residue class `L * m + r`
(`SkolemPositivity.lean` line 70). -/
def IsClassForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum β Q m

/-- Well-formed non-degenerate list-encoded recurrence (`SkolemPositivity.lean` line 74). -/
def IsRecList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

/-- Maximum modulus `max_i ‖β_i‖` (`SkolemPositivity.lean` line 77). -/
noncomputable def dominantModulus {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

/-- Indices achieving `dominantModulus β` (`SkolemPositivity.lean` line 80). -/
noncomputable def dominantIndices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus β

/-- Real part of the dominant exponential-polynomial contribution (`SkolemPositivity.lean` line 83). -/
noncomputable def dominantPart {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m).re

/-- Maximum polynomial degree among dominant roots (`SkolemPositivity.lean` line 86). -/
noncomputable def dominantDegree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices β).sup fun i => (Q i).natDegree

/-- Leading dominant oscillatory coefficient (`SkolemPositivity.lean` line 89). -/
noncomputable def dominantLead {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).coeff (dominantDegree β Q) * β i ^ m).re

/-- Total multiplicity `∑_{i ∈ dominantIndices} (deg Q_i + 1)` (`SkolemPositivity.lean` line 92). -/
noncomputable def dominantCount {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices β, ((Q i).natDegree + 1)

/-- Stable dominant class (`SkolemPositivity.lean` line 95). -/
def IsStableClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m

/-- Oscillating dominant class (`SkolemPositivity.lean` line 98). -/
def IsOscillatingClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead β Q m < 0

/-- Critical order-6 dominant class with parameter `c` (`SkolemPositivity.lean` line 101). -/
def IsCriticalClass (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m =
      dominantModulus β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

/-- Tame dominant class (`SkolemPositivity.lean` line 106). -/
def IsTameClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass β Q ∨ IsOscillatingClass β Q ∨ dominantCount β Q ≤ 5 ∨ dominantCount β Q = 7 ∨
    (dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q)

/-- Universal satisfaction of `P` across nonzero Skolem residue classes (`SkolemPositivity.lean` line 110). -/
def ClassesSatisfy (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm u (skolemPeriod k) r β Q → 0 < s → P s β Q

/-- Existence of `IsClassForm` on every Skolem residue class (`SkolemPositivity.lean` line 115). -/
def ClassFormExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q

/-- Multiplicity bound `∑ (deg Q_i + 1) ≤ k` (`SkolemPositivity.lean` line 119). -/
def ClassFormCount : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

/-- Effective sign alignment threshold `N k H` (`SkolemPositivity.lean` line 124). -/
def SignThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m

/-- Effective sign alignment (`SkolemPositivity.lean` line 130). -/
def SignThresholdEffective : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWith N

/-- Effective ultimate-nonnegativity vs infinitely-often-negativity dichotomy (`SkolemPositivity.lean` line 132). -/
def ClassDichotomyWith (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod k * m + r) < 0)

/-- Computable `ClassDichotomyWith` thresholds (`SkolemPositivity.lean` line 141). -/
def ClassDichotomyEffective (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWith P N N'

/-- Decidability of Positivity on `ClassesSatisfy P` (`SkolemPositivity.lean` line 144). -/
def PositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (listRecurrence a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

/-- Decidability of Ultimate Positivity on `ClassesSatisfy P` (`SkolemPositivity.lean` line 149). -/
def UltimatePositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (listRecurrence a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

/-- Positivity package for stable or oscillating classes (`SkolemPositivity.lean` line 154). -/
def PositivityStableOrOscillating : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q)

/-- Positivity decisions for `dominantDegree β Q = 0` (`SkolemPositivity.lean` line 159). -/
def PositivitySimpleDominant : Prop :=
  PositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0) ∧
    UltimatePositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0)

/-- Positivity package for `IsTameClass` (`SkolemPositivity.lean` line 163). -/
def PositivityTame : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsTameClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsTameClass β Q)

/-- Order-5 Positivity and Ultimate Positivity decidability (`SkolemPositivity.lean` line 168). -/
def PositivityOrderFive : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecList a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

/-- Simple list recurrences have `dominantDegree = 0` (`SkolemPositivity.lean` line 182). -/
def simpleListDominant : Prop :=
  ∀ a init : List ℤ, IsSimpleList a init → IsRecList a init ∧
    ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) a.length (listRecurrence a init)

/-- Decidability of Positivity for simple list recurrences (`SkolemPositivity.lean` line 186). -/
def positivitySimple : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
    (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

/-- Decidability of Ultimate Positivity for simple list recurrences (`SkolemPositivity.lean` line 190). -/
def ultimatePositivitySimple : Prop :=
  ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleList a init →
    (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

/-- Full 10-conjunct `SkolemPositivity.Statement` (`SkolemPositivity.lean` line 197). -/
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

/-! ## 2. Twisted forward differences, exponential-polynomial linear independence, and canonical `IsClassForm` uniqueness -/

private theorem natDegree_X_add_one_eq {F : Type*} [Field F] :
    (Polynomial.X + 1 : F[X]).natDegree = 1 := by
  change (Polynomial.X + Polynomial.C (1 : F)).natDegree = 1
  exact Polynomial.natDegree_X_add_C (1 : F)

private theorem leadingCoeff_X_add_one_eq {F : Type*} [Field F] :
    (Polynomial.X + 1 : F[X]).leadingCoeff = 1 := by
  have hm : (Polynomial.X + Polynomial.C (1 : F)).Monic := Polynomial.monic_X_add_C (1 : F)
  exact hm.leadingCoeff

private theorem comp_X_add_one_coeff_gt {F : Type*} [Field F] (P : F[X]) {e : ℕ}
    (he : P.natDegree < e) :
    (P.comp (Polynomial.X + 1)).coeff e = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  calc
    (P.comp (Polynomial.X + 1)).natDegree
        ≤ P.natDegree * (Polynomial.X + 1 : F[X]).natDegree := Polynomial.natDegree_comp_le
    _ = P.natDegree := by rw [natDegree_X_add_one_eq, mul_one]
    _ < e := he

private theorem comp_X_add_one_coeff_natDegree {F : Type*} [Field F] (P : F[X]) :
    (P.comp (Polynomial.X + 1)).coeff P.natDegree = P.coeff P.natDegree := by
  by_cases hP : P = 0
  · simp [hP]
  · have hdeg : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_comp, natDegree_X_add_one_eq, mul_one]
    have hlead : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [natDegree_X_add_one_eq]; decide),
        leadingCoeff_X_add_one_eq, one_pow, mul_one]
    rw [← Polynomial.leadingCoeff, ← hdeg, ← Polynomial.leadingCoeff, hlead]

/-- Twisted forward-difference polynomial `β · Q(X + 1) - γ · Q(X)`. -/
noncomputable def twistDiffPoly {F : Type*} [CommRing F] (β γ : F) (Q : F[X]) : F[X] :=
  Polynomial.C β * Q.comp (Polynomial.X + 1) - Polynomial.C γ * Q

private theorem twistDiffPoly_coeff {F : Type*} [CommRing F] (β γ : F) (Q : F[X]) (e : ℕ) :
    (twistDiffPoly β γ Q).coeff e = β * (Q.comp (Polynomial.X + 1)).coeff e - γ * Q.coeff e := by
  unfold twistDiffPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

private theorem twistDiffPoly_eval_mul_pow {F : Type*} [Field F]
    (β γ : F) (Q : F[X]) (m : ℕ) :
    (twistDiffPoly β γ Q).eval (m : F) * β ^ m =
      Q.eval ((m + 1 : ℕ) : F) * β ^ (m + 1) - γ * (Q.eval (m : F) * β ^ m) := by
  unfold twistDiffPoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one,
    pow_succ]
  ring

private theorem expPolySum_twistDiffPoly {F : Type*} [Field F] {s : ℕ}
    (β : Fin s → F) (Q : Fin s → F[X]) (γ : F) (m : ℕ) :
    expPolySum β (fun i => twistDiffPoly (β i) γ (Q i)) m =
      expPolySum β Q (m + 1) - γ * expPolySum β Q m := by
  unfold expPolySum
  simp_rw [twistDiffPoly_eval_mul_pow]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem twistDiffPoly_ne_and_natDegree_eq {F : Type*} [Field F]
    {β γ : F} (hne : β ≠ γ) {Q : F[X]} (hQ : Q ≠ 0) :
    twistDiffPoly β γ Q ≠ 0 ∧ (twistDiffPoly β γ Q).natDegree = Q.natDegree := by
  have hle : (twistDiffPoly β γ Q).natDegree ≤ Q.natDegree := by
    unfold twistDiffPoly
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      calc
        (Q.comp (Polynomial.X + 1)).natDegree
            ≤ Q.natDegree * (Polynomial.X + 1 : F[X]).natDegree := Polynomial.natDegree_comp_le
        _ = Q.natDegree := by rw [natDegree_X_add_one_eq, mul_one]
    · exact Polynomial.natDegree_C_mul_le _ _
  have hcoeff : (twistDiffPoly β γ Q).coeff Q.natDegree ≠ 0 := by
    rw [twistDiffPoly_coeff, comp_X_add_one_coeff_natDegree, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  have hnz : twistDiffPoly β γ Q ≠ 0 := fun h0 => hcoeff (by simp [h0])
  exact ⟨hnz, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff⟩

private theorem twistDiffPoly_self_natDegree_lt {F : Type*} [Field F]
    (β : F) {Q : F[X]} (hQ' : twistDiffPoly β β Q ≠ 0) :
    (twistDiffPoly β β Q).natDegree < Q.natDegree := by
  by_contra hge
  push Not at hge
  set e : ℕ := (twistDiffPoly β β Q).natDegree
  have hcoeff0 : (twistDiffPoly β β Q).coeff e = 0 := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq, twistDiffPoly_coeff, comp_X_add_one_coeff_natDegree, sub_self]
    · rw [twistDiffPoly_coeff, comp_X_add_one_coeff_gt Q hlt,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_self]
  exact Polynomial.leadingCoeff_ne_zero.mpr hQ' hcoeff0

private noncomputable def expPolyWeight {F : Type*} [Field F] {s : ℕ} (Q : Fin s → F[X]) : ℕ :=
  by
    classical
    exact ∑ i : Fin s, if Q i = 0 then 0 else ((Q i).natDegree + 1)

private theorem poly_eq_zero_of_eval_nat_zero {F : Type*} [Field F] [CharZero F]
    (P : F[X]) (h : ∀ m : ℕ, P.eval (m : F) = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := F)))
  rintro x ⟨m, rfl⟩
  exact h m

/-- **Fundamental Linear Independence of Exponential Polynomials over Any Characteristic-Zero Field**:
if `β : Fin s → F` is injective with `∀ i, β i ≠ 0` and `∀ m : ℕ, expPolySum β Q m = 0`, then
`∀ i : Fin s, Q i = 0`. -/
theorem expPolySum_eq_zero_imp_all_zero {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {β : Fin s → F} (hβ_inj : Function.Injective β) (hβ_ne : ∀ i : Fin s, β i ≠ 0)
    {Q : Fin s → F[X]} (hzero : ∀ m : ℕ, expPolySum β Q m = 0) :
    ∀ i : Fin s, Q i = 0 := by
  classical
  suffices hmain : ∀ W : ℕ, ∀ (Q' : Fin s → F[X]),
      expPolyWeight Q' ≤ W → (∀ m : ℕ, expPolySum β Q' m = 0) → ∀ i : Fin s, Q' i = 0 from
    hmain (expPolyWeight Q) Q le_rfl hzero
  intro W
  induction W with
  | zero =>
    intro Q' hW _ i
    have hsum0 : (∑ j : Fin s, if Q' j = 0 then 0 else ((Q' j).natDegree + 1)) = 0 :=
      Nat.eq_zero_of_le_zero hW
    have hi0 := (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
    by_contra hne
    simp [hne] at hi0
  | succ W ih =>
    intro Q' hW hz'
    by_cases hall : ∀ i : Fin s, Q' i = 0
    · exact hall
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      let Q'' : Fin s → F[X] := fun i => twistDiffPoly (β i) (β i₀) (Q' i)
      have hz'' : ∀ m : ℕ, expPolySum β Q'' m = 0 := by
        intro m
        rw [expPolySum_twistDiffPoly, hz' (m + 1), hz' m, mul_zero, sub_self]
      have hW_lt : expPolyWeight Q'' < expPolyWeight Q' := by
        unfold expPolyWeight
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · by_cases hQi : Q' i = 0
          · have hQ''i : Q'' i = 0 := by simp [Q'', twistDiffPoly, hQi]
            simp [hQi, hQ''i]
          · by_cases hii₀ : i = i₀
            · subst hii₀
              by_cases hQ''0 : Q'' i = 0
              · simp [hQi, hQ''0]
              · have hlt : (Q'' i).natDegree < (Q' i).natDegree :=
                  twistDiffPoly_self_natDegree_lt (β i) hQ''0
                simp only [hQi, hQ''0, ↓reduceIte]
                omega
            · have ⟨hnz, hdeg⟩ :=
                twistDiffPoly_ne_and_natDegree_eq (fun h => hii₀ (hβ_inj h)) hQi
              simp [Q'', hQi, hnz, hdeg]
        · by_cases hQ''0 : Q'' i₀ = 0
          · simp [hi₀, hQ''0]
          · have hlt : (Q'' i₀).natDegree < (Q' i₀).natDegree :=
              twistDiffPoly_self_natDegree_lt (β i₀) hQ''0
            simp only [hi₀, hQ''0, ↓reduceIte]
            omega
      have hall'' : ∀ i : Fin s, Q'' i = 0 := ih Q'' (by omega) hz''
      have hothers0 : ∀ i : Fin s, i ≠ i₀ → Q' i = 0 := by
        intro i hii₀
        by_contra hQi
        have ⟨hnz, _⟩ := twistDiffPoly_ne_and_natDegree_eq (fun h => hii₀ (hβ_inj h)) hQi
        exact hnz (hall'' i)
      have heval0 : ∀ m : ℕ, (Q' i₀).eval (m : F) = 0 := by
        intro m
        have hm := hz' m
        unfold expPolySum at hm
        rw [Finset.sum_eq_single i₀
          (fun i _ hii₀ => by rw [hothers0 i hii₀, Polynomial.eval_zero, zero_mul])
          (fun hmem => False.elim (hmem (Finset.mem_univ i₀)))] at hm
        exact (mul_eq_zero.mp hm).resolve_right (pow_ne_zero m (hβ_ne i₀))
      exact False.elim (hi₀ (poly_eq_zero_of_eval_nat_zero (Q' i₀) heval0))

/-- **Canonical Uniqueness of `IsClassForm` Up to Permutation**:
for any integer sequence `u : ℕ → ℤ`, step `L`, offset `r`, and any two representations
`IsClassForm u L r β₁ Q₁` (`Fin s₁`) and `IsClassForm u L r β₂ Q₂` (`Fin s₂`), there exists a
bijection `σ : Fin s₁ ≃ Fin s₂` such that `β₂ ∘ σ = β₁` and `Q₂ ∘ σ = Q₁`. -/
theorem isClassForm_unique_up_to_equiv {u : ℕ → ℤ} {L r s₁ s₂ : ℕ}
    {β₁ : Fin s₁ → ℂ} {Q₁ : Fin s₁ → ℂ[X]}
    {β₂ : Fin s₂ → ℂ} {Q₂ : Fin s₂ → ℂ[X]}
    (h1 : IsClassForm u L r β₁ Q₁) (h2 : IsClassForm u L r β₂ Q₂) :
    ∃ σ : Fin s₁ ≃ Fin s₂, (∀ i : Fin s₁, β₂ (σ i) = β₁ i) ∧ (∀ i : Fin s₁, Q₂ (σ i) = Q₁ i) := by
  classical
  rcases h1 with ⟨hβ₁_inj, hβ₁_ne, hQ₁_ne, hu₁⟩
  rcases h2 with ⟨hβ₂_inj, hβ₂_ne, hQ₂_ne, hu₂⟩
  let S : Finset ℂ := Finset.univ.image β₁ ∪ Finset.univ.image β₂
  have hS_ne0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      exact hβ₁_ne i
    · rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
      exact hβ₂_ne j
  let eS : Fin S.card ≃ {x : ℂ // x ∈ S} := S.equivFin.symm
  let γ : Fin S.card → ℂ := fun k => (eS k).1
  have hγ_inj : Function.Injective γ := fun k₁ k₂ h => eS.injective (Subtype.ext h)
  have hγ_ne : ∀ k : Fin S.card, γ k ≠ 0 := fun k => hS_ne0 (eS k).1 (eS k).2
  let P₁ : Fin S.card → ℂ[X] := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin s₁ => β₁ i = γ k), Q₁ i
  let P₂ : Fin S.card → ℂ[X] := fun k =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin s₂ => β₂ j = γ k), Q₂ j
  have hsum₁ : ∀ m : ℕ, expPolySum γ P₁ m = expPolySum β₁ Q₁ m := by
    intro m
    unfold expPolySum
    simp only [P₁]
    have hterm : ∀ k : Fin S.card,
        (∑ i ∈ Finset.univ.filter (fun i : Fin s₁ => β₁ i = γ k), Q₁ i).eval (m : ℂ) * γ k ^ m =
          ∑ i ∈ Finset.univ.filter (fun i : Fin s₁ => β₁ i = γ k),
            (Q₁ i).eval (m : ℂ) * β₁ i ^ m := by
      intro k
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    simp_rw [hterm]
    let idx₁ : Fin s₁ → Fin S.card := fun i =>
      eS.symm ⟨β₁ i, Finset.mem_union_left _ (Finset.mem_image_of_mem β₁ (Finset.mem_univ i))⟩
    have hfilter_eq : ∀ k : Fin S.card,
        Finset.univ.filter (fun i : Fin s₁ => β₁ i = γ k) =
          Finset.univ.filter (fun i : Fin s₁ => idx₁ i = k) := by
      intro k
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx₁, γ]
      constructor
      · intro h
        apply eS.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext h
      · intro h
        have h' := congrArg (fun t => (eS t).1) h
        simpa using h'
    simp_rw [hfilter_eq]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hsum₂ : ∀ m : ℕ, expPolySum γ P₂ m = expPolySum β₂ Q₂ m := by
    intro m
    unfold expPolySum
    simp only [P₂]
    have hterm : ∀ k : Fin S.card,
        (∑ j ∈ Finset.univ.filter (fun j : Fin s₂ => β₂ j = γ k), Q₂ j).eval (m : ℂ) * γ k ^ m =
          ∑ j ∈ Finset.univ.filter (fun j : Fin s₂ => β₂ j = γ k),
            (Q₂ j).eval (m : ℂ) * β₂ j ^ m := by
      intro k
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    simp_rw [hterm]
    let idx₂ : Fin s₂ → Fin S.card := fun j =>
      eS.symm ⟨β₂ j, Finset.mem_union_right _ (Finset.mem_image_of_mem β₂ (Finset.mem_univ j))⟩
    have hfilter_eq : ∀ k : Fin S.card,
        Finset.univ.filter (fun j : Fin s₂ => β₂ j = γ k) =
          Finset.univ.filter (fun j : Fin s₂ => idx₂ j = k) := by
      intro k
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx₂, γ]
      constructor
      · intro h
        apply eS.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext h
      · intro h
        have h' := congrArg (fun t => (eS t).1) h
        simpa using h'
    simp_rw [hfilter_eq]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hdiff_zero : ∀ m : ℕ, expPolySum γ (fun k => P₁ k - P₂ k) m = 0 := by
    intro m
    unfold expPolySum
    simp_rw [Polynomial.eval_sub, sub_mul]
    rw [Finset.sum_sub_distrib]
    change expPolySum γ P₁ m - expPolySum γ P₂ m = 0
    rw [hsum₁ m, hsum₂ m, ← hu₁ m, ← hu₂ m, sub_self]
  have hP_eq : ∀ k : Fin S.card, P₁ k = P₂ k := by
    intro k
    exact sub_eq_zero.mp (expPolySum_eq_zero_imp_all_zero hγ_inj hγ_ne hdiff_zero k)
  have hP₁_at : ∀ (i : Fin s₁) (k : Fin S.card), γ k = β₁ i → P₁ k = Q₁ i := by
    intro i k hk
    have hsing : Finset.univ.filter (fun i' : Fin s₁ => β₁ i' = γ k) = {i} := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hβ₁_inj (h.trans hk), fun h => h ▸ hk.symm⟩
    simp [P₁, hsing]
  have hP₂_at : ∀ (j : Fin s₂) (k : Fin S.card), γ k = β₂ j → P₂ k = Q₂ j := by
    intro j k hk
    have hsing : Finset.univ.filter (fun j' : Fin s₂ => β₂ j' = γ k) = {j} := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hβ₂_inj (h.trans hk), fun h => h ▸ hk.symm⟩
    simp [P₂, hsing]
  have hex₂ : ∀ i : Fin s₁, ∃ j : Fin s₂, β₂ j = β₁ i ∧ Q₂ j = Q₁ i := by
    intro i
    let k : Fin S.card :=
      eS.symm ⟨β₁ i, Finset.mem_union_left _ (Finset.mem_image_of_mem β₁ (Finset.mem_univ i))⟩
    have hk : γ k = β₁ i := by simp [γ, k]
    have hP₂_ne : P₂ k ≠ 0 := by
      rw [← hP_eq k, hP₁_at i k hk]
      exact hQ₁_ne i
    have hnonempty : (Finset.univ.filter (fun j : Fin s₂ => β₂ j = γ k)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hP₂_ne (by simp [P₂, hemp])
    rcases hnonempty with ⟨j, hj⟩
    have hβj : β₂ j = β₁ i := (Finset.mem_filter.mp hj).2.trans hk
    have hQj : Q₂ j = Q₁ i := by
      rw [← hP₂_at j k (hk.trans hβj.symm), ← hP_eq k, hP₁_at i k hk]
    exact ⟨j, hβj, hQj⟩
  have hex₁ : ∀ j : Fin s₂, ∃ i : Fin s₁, β₁ i = β₂ j := by
    intro j
    let k : Fin S.card :=
      eS.symm ⟨β₂ j, Finset.mem_union_right _ (Finset.mem_image_of_mem β₂ (Finset.mem_univ j))⟩
    have hk : γ k = β₂ j := by simp [γ, k]
    have hP₁_ne : P₁ k ≠ 0 := by
      rw [hP_eq k, hP₂_at j k hk]
      exact hQ₂_ne j
    have hnonempty : (Finset.univ.filter (fun i : Fin s₁ => β₁ i = γ k)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hP₁_ne (by simp [P₁, hemp])
    rcases hnonempty with ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2.trans hk⟩
  refine ⟨{
    toFun := fun i => Classical.choose (hex₂ i)
    invFun := fun j => Classical.choose (hex₁ j)
    left_inv := fun i => hβ₁_inj ((Classical.choose_spec (hex₁ _)).trans
      (Classical.choose_spec (hex₂ i)).1)
    right_inv := fun j => hβ₂_inj ((Classical.choose_spec (hex₂ _)).1.trans
      (Classical.choose_spec (hex₁ j)))
  }, fun i => (Classical.choose_spec (hex₂ i)).1, fun i => (Classical.choose_spec (hex₂ i)).2⟩

/-! ## 3. Shift-operator Bézout splitting, falling-factorial discrete antiderivatives, and generalized eigenfunctions -/

/-- Forward shift endomorphism `(S v)(n) = v(n + 1)` on `ℕ → ℂ`. -/
def shiftEnd : Module.End ℂ (ℕ → ℂ) where
  toFun v n := v (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shiftEnd_pow_apply (j : ℕ) (v : ℕ → ℂ) (n : ℕ) :
    ((shiftEnd ^ j) v) n = v (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, shiftEnd]
    change ((shiftEnd ^ j) v) (n + 1) = v (n + (j + 1))
    rw [ih (n + 1)]
    congr 1
    omega

/-- Polynomial shift operator `p(S) ∈ End_ℂ(ℕ → ℂ)`. -/
noncomputable def shiftOp (p : ℂ[X]) : Module.End ℂ (ℕ → ℂ) :=
  Polynomial.aeval shiftEnd p

private theorem shiftOp_X_sub_C_apply (α : ℂ) (v : ℕ → ℂ) (n : ℕ) :
    (shiftOp (Polynomial.X - Polynomial.C α) v) n = v (n + 1) - α * v n := by
  unfold shiftOp
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
  rfl

/-- Untwisted forward difference `(Δ g)(n) = g(n + 1) - g(n)`. -/
def fwdDiff (g : ℕ → ℂ) : ℕ → ℂ := fun n => g (n + 1) - g n

private theorem fwdDiff_apply (g : ℕ → ℂ) (n : ℕ) : fwdDiff g n = g (n + 1) - g n := rfl

private theorem shiftOp_X_sub_C_pow_twist (α : ℂ) (e : ℕ) (g : ℕ → ℂ) (n : ℕ) :
    (shiftOp ((Polynomial.X - Polynomial.C α) ^ e) (fun m => α ^ m * g m)) n =
      α ^ (n + e) * ((fwdDiff^[e] g) n) := by
  induction e generalizing n with
  | zero =>
    unfold shiftOp
    simp
  | succ e ih =>
    rw [pow_succ', show shiftOp ((Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C α) ^ e) =
        shiftOp (Polynomial.X - Polynomial.C α) *
          shiftOp ((Polynomial.X - Polynomial.C α) ^ e) from map_mul _ _ _,
      Module.End.mul_apply, shiftOp_X_sub_C_apply, ih (n + 1), ih n,
      Function.iterate_succ_apply', fwdDiff_apply]
    have h1 : n + 1 + e = n + (e + 1) := by omega
    have h2 : α * (α ^ (n + e) * (fwdDiff^[e] g) n) = α ^ (n + (e + 1)) * (fwdDiff^[e] g) n := by
      rw [← mul_assoc, ← pow_succ', show n + e + 1 = n + (e + 1) by omega]
    rw [h1, h2]
    ring

/-- Monic falling-factorial polynomial `X(X - 1)⋯(X - (k - 1)) ∈ ℂ[X]`. -/
noncomputable def rawFalling : ℕ → ℂ[X]
  | 0 => 1
  | k + 1 => rawFalling k * (Polynomial.X - Polynomial.C (k : ℂ))

private theorem rawFalling_monic_and_natDegree (k : ℕ) :
    (rawFalling k).Monic ∧ (rawFalling k).natDegree = k := by
  induction k with
  | zero =>
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  | succ k ih =>
    rcases ih with ⟨hm, hd⟩
    have hlin : (Polynomial.X - Polynomial.C (k : ℂ)).Monic := Polynomial.monic_X_sub_C _
    refine ⟨hm.mul hlin, ?_⟩
    unfold rawFalling
    rw [hm.natDegree_mul hlin, hd, Polynomial.natDegree_X_sub_C]

private theorem rawFalling_succ_comp_X_add_one (k : ℕ) :
    (rawFalling (k + 1)).comp (Polynomial.X + 1) = (Polynomial.X + 1) * rawFalling k := by
  induction k with
  | zero =>
    simp [rawFalling]
  | succ k ih =>
    have hstep : rawFalling (k + 2) = rawFalling (k + 1) * (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℂ)) := rfl
    rw [hstep, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ih]
    have hsub : (Polynomial.X + 1 : ℂ[X]) - Polynomial.C ((k + 1 : ℕ) : ℂ) =
        Polynomial.X - Polynomial.C (k : ℂ) := by
      push_cast
      rw [map_add, map_one]
      ring
    rw [hsub, mul_assoc]
    rfl

private theorem rawFalling_antideriv (k : ℕ) :
    ∃ Q : ℂ[X], Q.comp (Polynomial.X + 1) - Q = rawFalling k ∧ Q.natDegree ≤ k + 1 := by
  let c : ℂ := (((k + 1 : ℕ) : ℂ))⁻¹
  have hc_mul : c * ((k + 1 : ℕ) : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  refine ⟨Polynomial.C c * rawFalling (k + 1), ?_, ?_⟩
  · have hdiff : (rawFalling (k + 1)).comp (Polynomial.X + 1) - rawFalling (k + 1) =
        Polynomial.C ((k + 1 : ℕ) : ℂ) * rawFalling k := by
      rw [rawFalling_succ_comp_X_add_one k]
      change (Polynomial.X + 1) * rawFalling k -
          rawFalling k * (Polynomial.X - Polynomial.C (k : ℂ)) = _
      push_cast
      rw [map_add, map_one]
      ring
    calc
      (Polynomial.C c * rawFalling (k + 1)).comp (Polynomial.X + 1) -
            Polynomial.C c * rawFalling (k + 1)
          = Polynomial.C c * ((rawFalling (k + 1)).comp (Polynomial.X + 1) - rawFalling (k + 1)) := by
            rw [Polynomial.mul_comp, Polynomial.C_comp, mul_sub]
      _ = Polynomial.C c * (Polynomial.C ((k + 1 : ℕ) : ℂ) * rawFalling k) := by rw [hdiff]
      _ = Polynomial.C (c * ((k + 1 : ℕ) : ℂ)) * rawFalling k := by rw [← mul_assoc, ← map_mul]
      _ = rawFalling k := by rw [hc_mul, map_one, one_mul]
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [(rawFalling_monic_and_natDegree (k + 1)).2]

private theorem exists_discrete_antideriv_le :
    ∀ (d : ℕ) (q : ℂ[X]), q.natDegree ≤ d →
      ∃ Q : ℂ[X], Q.comp (Polynomial.X + 1) - Q = q ∧ Q.natDegree ≤ d + 1 := by
  intro d
  induction d with
  | zero =>
    intro q hq
    rw [Polynomial.eq_C_of_natDegree_le_zero hq]
    refine ⟨Polynomial.C (q.coeff 0) * Polynomial.X, ?_, ?_⟩
    · simp [mul_add]
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      simp
  | succ d ih =>
    intro q hq
    let c : ℂ := q.coeff (d + 1)
    let r : ℂ[X] := q - Polynomial.C c * rawFalling (d + 1)
    have hr_deg : r.natDegree ≤ d := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · by_contra hgt
        push Not at hgt
        have hr_le : r.natDegree ≤ d + 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hq ?_)
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [(rawFalling_monic_and_natDegree (d + 1)).2]
        have hr_eq : r.natDegree = d + 1 := by omega
        have hcoeff0 : r.coeff (d + 1) = 0 := by
          dsimp [r, c]
          have hmon := (rawFalling_monic_and_natDegree (d + 1)).1
          have hd := (rawFalling_monic_and_natDegree (d + 1)).2
          have hlead : (rawFalling (d + 1)).coeff (d + 1) = 1 := by
            have h1 := hmon.leadingCoeff
            rwa [Polynomial.leadingCoeff, hd] at h1
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hlead, mul_one, sub_self]
        rw [← hr_eq] at hcoeff0
        exact Polynomial.leadingCoeff_ne_zero.mpr hr0 hcoeff0
    obtain ⟨Qr, hQr, hQr_deg⟩ := ih r hr_deg
    obtain ⟨Qf, hQf, hQf_deg⟩ := rawFalling_antideriv (d + 1)
    refine ⟨Qr + Polynomial.C c * Qf, ?_, ?_⟩
    · calc
        (Qr + Polynomial.C c * Qf).comp (Polynomial.X + 1) - (Qr + Polynomial.C c * Qf)
            = (Qr.comp (Polynomial.X + 1) - Qr) +
                Polynomial.C c * (Qf.comp (Polynomial.X + 1) - Qf) := by
              rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]
              ring
        _ = r + Polynomial.C c * rawFalling (d + 1) := by rw [hQr, hQf]
        _ = q := sub_add_cancel _ _
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) hQf_deg

private theorem exists_poly_of_fwdDiff_iterate_zero :
    ∀ (e : ℕ) (g : ℕ → ℂ), fwdDiff^[e] g = 0 →
      ∃ P : ℂ[X], (P = 0 ∨ P.natDegree + 1 ≤ e) ∧ ∀ n : ℕ, g n = P.eval (n : ℂ) := by
  intro e
  induction e with
  | zero =>
    intro g hg
    refine ⟨0, Or.inl rfl, fun n => ?_⟩
    have hn : g n = 0 := congrFun hg n
    simp [hn]
  | succ d ih =>
    intro g hg
    rw [Function.iterate_succ_apply] at hg
    obtain ⟨q, hq_deg, hq_eval⟩ := ih (fwdDiff g) hg
    rcases hq_deg with rfl | hq_le
    · refine ⟨Polynomial.C (g 0), ?_, ?_⟩
      · by_cases h0 : g 0 = 0
        · left; simp [h0]
        · right; simp
      · intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hstep := hq_eval n
          unfold fwdDiff at hstep
          simp only [Polynomial.eval_zero] at hstep
          simp only [Polynomial.eval_C] at ihn ⊢
          rw [sub_eq_zero.mp hstep, ihn]
    · have hd_pos : 1 ≤ d := by omega
      obtain ⟨Q₀, hQ₀_diff, hQ₀_deg⟩ :=
        exists_discrete_antideriv_le (d - 1) q (by omega)
      let P : ℂ[X] := Q₀ + Polynomial.C (g 0 - Q₀.eval 0)
      have hP_deg : P.natDegree ≤ d := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · omega
        · simp
      refine ⟨P, ?_, ?_⟩
      · by_cases hP0 : P = 0
        · exact Or.inl hP0
        · exact Or.inr (by omega)
      · intro n
        induction n with
        | zero =>
          simp [P]
        | succ n ihn =>
          have hstep : P.eval ((n + 1 : ℕ) : ℂ) - P.eval (n : ℂ) = q.eval (n : ℂ) := by
            have hcomp : P.comp (Polynomial.X + 1) - P = q := by
              dsimp [P]
              rw [Polynomial.add_comp, Polynomial.C_comp]
              simpa [add_sub_add_right_eq_sub] using hQ₀_diff
            have hev := congrArg (fun f : ℂ[X] => f.eval (n : ℂ)) hcomp
            simpa [Nat.cast_add, Nat.cast_one] using hev
          have hfd := hq_eval n
          unfold fwdDiff at hfd
          calc
            g (n + 1) = (g (n + 1) - g n) + g n := by ring
            _ = q.eval (n : ℂ) + P.eval (n : ℂ) := by rw [hfd, ihn]
            _ = P.eval ((n + 1 : ℕ) : ℂ) := by rw [← hstep]; ring

private theorem shiftOp_X_sub_C_pow_ker {α : ℂ} (hα : α ≠ 0) (e : ℕ)
    {v : ℕ → ℂ} (hv : shiftOp ((Polynomial.X - Polynomial.C α) ^ e) v = 0) :
    ∃ P : ℂ[X], (P = 0 ∨ P.natDegree + 1 ≤ e) ∧ ∀ n : ℕ, v n = P.eval (n : ℂ) * α ^ n := by
  let g : ℕ → ℂ := fun n => (α⁻¹) ^ n * v n
  have hv_eq : v = fun n => α ^ n * g n := by
    ext n
    dsimp [g]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, one_mul]
  have hfd0 : fwdDiff^[e] g = 0 := by
    ext n
    have hn : (shiftOp ((Polynomial.X - Polynomial.C α) ^ e) v) n = 0 := congrFun hv n
    rw [hv_eq, shiftOp_X_sub_C_pow_twist] at hn
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero (n + e) hα)
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_of_fwdDiff_iterate_zero e g hfd0
  refine ⟨P, hP_deg, fun n => ?_⟩
  have hvn : v n = α ^ n * g n := congrFun hv_eq n
  rw [hvn, hP_eval n, mul_comm]

private theorem monic_factor_max_linear_pow :
    ∀ (d : ℕ) (χ : ℂ[X]), χ.natDegree = d → χ.Monic → ∀ α : ℂ, χ.IsRoot α →
      ∃ (e : ℕ) (q : ℂ[X]), 1 ≤ e ∧ q.Monic ∧ ¬ q.IsRoot α ∧
        χ = (Polynomial.X - Polynomial.C α) ^ e * q := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro χ hd hmon α hroot
    obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hlin : (Polynomial.X - Polynomial.C α).Monic := Polynomial.monic_X_sub_C α
    have hq₀_mon : q₀.Monic := by
      have hm := hmon
      rw [hq₀] at hm
      exact hlin.of_mul_monic_left hm
    have hdeg_eq : d = 1 + q₀.natDegree := by
      rw [← hd, hq₀, hlin.natDegree_mul hq₀_mon, Polynomial.natDegree_X_sub_C]
    by_cases hq₀_root : q₀.IsRoot α
    · obtain ⟨e', q, he', hq_mon, hq_not_root, hq₀_eq⟩ :=
        ih q₀.natDegree (by omega) q₀ rfl hq₀_mon α hq₀_root
      refine ⟨e' + 1, q, by omega, hq_mon, hq_not_root, ?_⟩
      rw [hq₀, hq₀_eq, pow_succ', mul_assoc]
    · exact ⟨1, q₀, le_rfl, hq₀_mon, hq₀_root, by simpa using hq₀⟩

private theorem isCoprime_X_sub_C_pow_of_not_isRoot (α : ℂ) (e : ℕ)
    {q : ℂ[X]} (hq : ¬ q.IsRoot α) :
    IsCoprime ((Polynomial.X - Polynomial.C α) ^ e) q := by
  have hlin : IsCoprime (Polynomial.X - Polynomial.C α) q := by
    have hroot_sub : (q - Polynomial.C (q.eval α)).IsRoot α := by
      simp [Polynomial.IsRoot]
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_sub
    have hev_ne : q.eval α ≠ 0 := hq
    refine ⟨-Polynomial.C (q.eval α)⁻¹ * r, Polynomial.C (q.eval α)⁻¹, ?_⟩
    calc
      (-Polynomial.C (q.eval α)⁻¹ * r) * (Polynomial.X - Polynomial.C α) +
            Polynomial.C (q.eval α)⁻¹ * q
          = Polynomial.C (q.eval α)⁻¹ *
              (q - (Polynomial.X - Polynomial.C α) * r) := by ring
      _ = Polynomial.C (q.eval α)⁻¹ * Polynomial.C (q.eval α) := by
          rw [← hr, sub_sub_cancel]
      _ = Polynomial.C ((q.eval α)⁻¹ * q.eval α) := (map_mul _ _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hev_ne, map_one]
  exact hlin.pow_left

/-- **Generalized Eigenfunction Theorem for Monic Non-Degenerate Shift Operators on `ℕ → ℂ`**:
for every monic `χ : ℂ[X]` with `χ.coeff 0 ≠ 0` and every `v : ℕ → ℂ` satisfying `shiftOp χ v = 0`,
there exist `(t : ℕ)`, `(α : Fin t → ℂ)`, `(P : Fin t → ℂ[X])` such that `α` is injective,
`∀ j, α j ≠ 0`, `∀ j, χ.IsRoot (α j)`, `∀ j, P j ≠ 0`, `∑ j, ((P j).natDegree + 1) ≤ χ.natDegree`,
`(χ.Separable → ∀ j, (P j).natDegree = 0)`, and `∀ n : ℕ, v n = expPolySum α P n`. -/
theorem exists_expPolySum_of_monic_shift_ker :
    ∀ (d : ℕ) (χ : ℂ[X]), χ.natDegree = d → χ.Monic → χ.coeff 0 ≠ 0 →
      ∀ (v : ℕ → ℂ), shiftOp χ v = 0 →
        ∃ (t : ℕ) (α : Fin t → ℂ) (P : Fin t → ℂ[X]),
          Function.Injective α ∧
          (∀ j : Fin t, α j ≠ 0) ∧
          (∀ j : Fin t, χ.IsRoot (α j)) ∧
          (∀ j : Fin t, P j ≠ 0) ∧
          (∑ j : Fin t, ((P j).natDegree + 1)) ≤ d ∧
          (χ.Separable → ∀ j : Fin t, (P j).natDegree = 0) ∧
          ∀ n : ℕ, v n = expPolySum α P n := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro χ hd hmon hcoeff0 v hv
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hχ1 : χ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd
      rw [hχ1] at hv
      have hv0 : ∀ n : ℕ, v n = 0 := fun n => by
        have hn : (shiftOp 1 v) n = 0 := congrFun hv n
        unfold shiftOp at hn
        simpa using hn
      refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, by simp, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
      · intro n; simp [expPolySum, hv0 n]
    · have hdeg_ne0 : χ.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hd]
        exact Nat.cast_ne_zero.mpr (by omega)
      obtain ⟨α₀, hroot₀⟩ := IsAlgClosed.exists_root χ hdeg_ne0
      obtain ⟨e, q, he_pos, hq_mon, hq_not_root, hχ_fac⟩ :=
        monic_factor_max_linear_pow d χ hd hmon α₀ hroot₀
      have hpe_mon : ((Polynomial.X - Polynomial.C α₀) ^ e).Monic :=
        (Polynomial.monic_X_sub_C α₀).pow e
      have hd_split : d = e + q.natDegree := by
        rw [← hd, hχ_fac, hpe_mon.natDegree_mul hq_mon,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hα₀_ne : α₀ ≠ 0 := by
        intro h0
        apply hcoeff0
        rw [Polynomial.coeff_zero_eq_eval_zero χ]
        have hr : χ.eval α₀ = 0 := hroot₀
        rwa [h0] at hr
      have hq_coeff0 : q.coeff 0 ≠ 0 := by
        intro hq0
        apply hcoeff0
        rw [hχ_fac, Polynomial.mul_coeff_zero, hq0, mul_zero]
      obtain ⟨aB, bB, hbez⟩ := isCoprime_X_sub_C_pow_of_not_isRoot α₀ e hq_not_root
      let v₁ : ℕ → ℂ := shiftOp (bB * q) v
      let v₂ : ℕ → ℂ := shiftOp (aB * (Polynomial.X - Polynomial.C α₀) ^ e) v
      have hv_sum : ∀ n : ℕ, v n = v₁ n + v₂ n := by
        intro n
        have h1 : shiftOp (aB * (Polynomial.X - Polynomial.C α₀) ^ e + bB * q) v = v := by
          rw [hbez]
          unfold shiftOp
          simp
        have hn : (shiftOp (aB * (Polynomial.X - Polynomial.C α₀) ^ e + bB * q) v) n = v n :=
          congrFun h1 n
        rw [← hn]
        unfold shiftOp
        rw [map_add, LinearMap.add_apply]
        dsimp [v₁, v₂, shiftOp]
        exact add_comm _ _
      have hv₁_ker : shiftOp ((Polynomial.X - Polynomial.C α₀) ^ e) v₁ = 0 := by
        dsimp [v₁]
        rw [← Module.End.mul_apply, ← show shiftOp ((Polynomial.X - Polynomial.C α₀) ^ e * (bB * q)) =
          shiftOp ((Polynomial.X - Polynomial.C α₀) ^ e) * shiftOp (bB * q) from map_mul _ _ _]
        have hcomm : (Polynomial.X - Polynomial.C α₀) ^ e * (bB * q) = bB * χ := by
          rw [hχ_fac]; ring
        rw [hcomm, show shiftOp (bB * χ) = shiftOp bB * shiftOp χ from map_mul _ _ _,
          Module.End.mul_apply, hv, map_zero]
      have hv₂_ker : shiftOp q v₂ = 0 := by
        dsimp [v₂]
        rw [← Module.End.mul_apply, ← show shiftOp (q * (aB * (Polynomial.X - Polynomial.C α₀) ^ e)) =
          shiftOp q * shiftOp (aB * (Polynomial.X - Polynomial.C α₀) ^ e) from map_mul _ _ _]
        have hcomm : q * (aB * (Polynomial.X - Polynomial.C α₀) ^ e) = aB * χ := by
          rw [hχ_fac]; ring
        rw [hcomm, show shiftOp (aB * χ) = shiftOp aB * shiftOp χ from map_mul _ _ _,
          Module.End.mul_apply, hv, map_zero]
      obtain ⟨P₀, hP₀_deg, hP₀_eval⟩ := shiftOp_X_sub_C_pow_ker hα₀_ne e hv₁_ker
      obtain ⟨t₂, α₂, P₂, hα₂_inj, hα₂_ne, hα₂_root, hP₂_ne, hP₂_sum, hP₂_sep, hv₂_eval⟩ :=
        ih q.natDegree (by omega) q rfl hq_mon hq_coeff0 v₂ hv₂_ker
      have he_sep : χ.Separable → e = 1 ∧ q.Separable := by
        intro hsep
        have hq_sep : q.Separable := by
          rw [hχ_fac] at hsep
          exact hsep.of_mul_right
        have he1 : e = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ e := by omega
          have hdvd2 : (Polynomial.X - Polynomial.C α₀) ^ 2 ∣ χ := by
            rw [hχ_fac]
            exact dvd_mul_of_dvd_left (pow_dvd_pow _ hge2) q
          have hunit : IsUnit (Polynomial.X - Polynomial.C α₀) :=
            hsep.squarefree _ (by simpa [sq] using hdvd2)
          have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
          rw [Polynomial.natDegree_X_sub_C] at hdeg0
          omega
        exact ⟨he1, hq_sep⟩
      by_cases hP₀_zero : P₀ = 0
      · refine ⟨t₂, α₂, P₂, hα₂_inj, hα₂_ne, ?_, hP₂_ne, by omega, ?_, ?_⟩
        · intro j
          rw [hχ_fac, Polynomial.IsRoot, Polynomial.eval_mul,
            show q.eval (α₂ j) = 0 from hα₂_root j, mul_zero]
        · intro hsep
          exact hP₂_sep (he_sep hsep).2
        · intro n
          rw [hv_sum n, hP₀_eval n, hP₀_zero, Polynomial.eval_zero, zero_mul, zero_add,
            hv₂_eval n]
      · have hP₀_le : P₀.natDegree + 1 ≤ e := hP₀_deg.resolve_left hP₀_zero
        let α : Fin (t₂ + 1) → ℂ := Fin.snoc α₂ α₀
        let P : Fin (t₂ + 1) → ℂ[X] := Fin.snoc P₂ P₀
        have hα₀_ne_α₂ : ∀ j : Fin t₂, α₂ j ≠ α₀ := fun j h =>
          hq_not_root (h ▸ hα₂_root j)
        have hα_inj : Function.Injective α := by
          intro i₁ i₂ h
          cases i₁ using Fin.lastCases with
          | last =>
            cases i₂ using Fin.lastCases with
            | last => rfl
            | cast j₂ =>
              simp only [α, Fin.snoc_last, Fin.snoc_castSucc] at h
              exact False.elim (hα₀_ne_α₂ j₂ h.symm)
          | cast j₁ =>
            cases i₂ using Fin.lastCases with
            | last =>
              simp only [α, Fin.snoc_last, Fin.snoc_castSucc] at h
              exact False.elim (hα₀_ne_α₂ j₁ h)
            | cast j₂ =>
              simp only [α, Fin.snoc_castSucc] at h
              exact congrArg Fin.castSucc (hα₂_inj h)
        refine ⟨t₂ + 1, α, P, hα_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          cases i using Fin.lastCases with
          | last => simpa [α] using hα₀_ne
          | cast j => simpa [α] using hα₂_ne j
        · intro i
          cases i using Fin.lastCases with
          | last => simpa [α] using hroot₀
          | cast j =>
            simp only [α, Fin.snoc_castSucc, hχ_fac, Polynomial.IsRoot, Polynomial.eval_mul,
              show q.eval (α₂ j) = 0 from hα₂_root j, mul_zero]
        · intro i
          cases i using Fin.lastCases with
          | last => simpa [P] using hP₀_zero
          | cast j => simpa [P] using hP₂_ne j
        · rw [Fin.sum_univ_castSucc]
          simp only [P, Fin.snoc_castSucc, Fin.snoc_last]
          omega
        · intro hsep i
          obtain ⟨he1, hq_sep⟩ := he_sep hsep
          cases i using Fin.lastCases with
          | last =>
            simp only [P, Fin.snoc_last]
            omega
          | cast j =>
            simpa [P] using hP₂_sep hq_sep j
        · intro n
          rw [hv_sum n, hv₂_eval n, hP₀_eval n]
          unfold expPolySum
          rw [Fin.sum_univ_castSucc]
          simp only [α, P, Fin.snoc_castSucc, Fin.snoc_last]
          ring

/-! ## 4. Progression restriction & unconditional proofs of `ClassFormExists`, `ClassFormCount`, and `simpleListDominant` -/

private theorem recurrenceCharPoly_map_complex_monic {k : ℕ} (a : Fin k → ℤ) :
    ((recurrenceCharPoly a).map (algebraMap ℚ ℂ)).Monic ∧
      ((recurrenceCharPoly a).map (algebraMap ℚ ℂ)).natDegree = k := by
  have hdeg_sub :
      (∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)).degree <
        (Polynomial.X ^ k : ℚ[X]).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : m ≠ (i : ℕ) := by omega
    simp [hne]
  have hmon_rat : (recurrenceCharPoly a).Monic :=
    Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow k) hdeg_sub
  have hdeg_rat : (recurrenceCharPoly a).natDegree = k := by
    have hd : (recurrenceCharPoly a).degree = (k : WithBot ℕ) := by
      unfold recurrenceCharPoly
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_sub, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  exact ⟨hmon_rat.map (algebraMap ℚ ℂ),
    (hmon_rat.natDegree_map (algebraMap ℚ ℂ)).trans hdeg_rat⟩

private theorem isLinearRecurrence_imp_shiftOp_zero {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : IsLinearRecurrence a u) :
    shiftOp ((recurrenceCharPoly a).map (algebraMap ℚ ℂ)) (fun n => (u n : ℂ)) = 0 := by
  ext m
  change ((shiftOp ((recurrenceCharPoly a).map (algebraMap ℚ ℂ))) (fun n => (u n : ℂ))) m = 0
  unfold shiftOp recurrenceCharPoly
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, LinearMap.sub_apply,
    Pi.sub_apply, shiftEnd_pow_apply, LinearMap.sum_apply, Finset.sum_apply]
  have hsum :
      (∑ x : Fin k,
          (((Polynomial.aeval shiftEnd)
              (Polynomial.C ((algebraMap ℚ ℂ) (a x : ℚ)) * Polynomial.X ^ (x : ℕ)))
            (fun n => (u n : ℂ))) m) =
        ∑ x : Fin k, (a x : ℂ) * (u (m + (x : ℕ)) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Pi.smul_apply, shiftEnd_pow_apply]
    simp
  rw [hsum]
  have hm := congrArg (fun z : ℤ => (z : ℂ)) (hrec m)
  push_cast at hm
  exact sub_eq_zero.mpr hm

private theorem natDegree_progression_poly_le (P : ℂ[X]) (L r : ℕ) (c : ℂ) :
    (Polynomial.C c *
      P.comp (Polynomial.C (L : ℂ) * Polynomial.X + Polynomial.C (r : ℂ))).natDegree ≤
      P.natDegree := by
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  calc
    (P.comp (Polynomial.C (L : ℂ) * Polynomial.X + Polynomial.C (r : ℂ))).natDegree
        ≤ P.natDegree *
            (Polynomial.C (L : ℂ) * Polynomial.X + Polynomial.C (r : ℂ)).natDegree :=
          Polynomial.natDegree_comp_le
    _ ≤ P.natDegree * 1 := by
        refine Nat.mul_le_mul_left _ ?_
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    _ = P.natDegree := mul_one _

/-- **Canonical Existence, Root Provenance, and Multiplicity Bound for `IsClassForm`**:
for every non-degenerate order-`k` integer linear recurrence `u` (`IsLinearRecurrence a u` and
`(recurrenceCharPoly a).coeff 0 ≠ 0`) and every arithmetic progression `L * m + r`, there exists a
class form `IsClassForm u L r β₀ Q₀` (`Fin s₀`) such that:
1. every base `β₀ i` has the form `α ^ L` for a complex root `α ≠ 0` of `recurrenceCharPoly a`,
2. `∑ i : Fin s₀, ((Q₀ i).natDegree + 1) ≤ k`, and
3. if `recurrenceCharPoly a` is separable, `(Q₀ i).natDegree = 0` for every `i : Fin s₀`. -/
theorem exists_isClassForm_with_roots_and_count {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : IsLinearRecurrence a u) (hc0 : (recurrenceCharPoly a).coeff 0 ≠ 0)
    (L r : ℕ) :
    ∃ (s₀ : ℕ) (β₀ : Fin s₀ → ℂ) (Q₀ : Fin s₀ → ℂ[X]),
      IsClassForm u L r β₀ Q₀ ∧
      (∀ i : Fin s₀, ∃ α : ℂ, α ≠ 0 ∧
        Polynomial.aeval α (recurrenceCharPoly a) = 0 ∧ β₀ i = α ^ L) ∧
      (∑ i : Fin s₀, ((Q₀ i).natDegree + 1)) ≤ k ∧
      ((recurrenceCharPoly a).Separable → ∀ i : Fin s₀, (Q₀ i).natDegree = 0) := by
  classical
  let χ : ℂ[X] := (recurrenceCharPoly a).map (algebraMap ℚ ℂ)
  obtain ⟨hχ_mon, hχ_deg⟩ := recurrenceCharPoly_map_complex_monic a
  have hχ_c0 : χ.coeff 0 ≠ 0 := by
    dsimp [χ]
    rw [Polynomial.coeff_map]
    exact (map_ne_zero_iff (algebraMap ℚ ℂ) (RingHom.injective _)).mpr hc0
  obtain ⟨t, α, P, _, hα_ne, hα_root, _, hP_sum, hP_sep, hu_eval⟩ :=
    exists_expPolySum_of_monic_shift_ker k χ hχ_deg hχ_mon hχ_c0
      (fun n => (u n : ℂ)) (isLinearRecurrence_imp_shiftOp_zero hrec)
  let R : Fin t → ℂ[X] := fun j =>
    Polynomial.C (α j ^ r) *
      (P j).comp (Polynomial.C (L : ℂ) * Polynomial.X + Polynomial.C (r : ℂ))
  have hR_deg : ∀ j : Fin t, (R j).natDegree ≤ (P j).natDegree :=
    fun j => natDegree_progression_poly_le (P j) L r (α j ^ r)
  let img : Finset ℂ := Finset.univ.image (fun j : Fin t => α j ^ L)
  let fiberSum : ℂ → ℂ[X] := fun γ =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin t => α j ^ L = γ), R j
  let S_pos : Finset ℂ := img.filter (fun γ => fiberSum γ ≠ 0)
  let eS : Fin S_pos.card ≃ {γ : ℂ // γ ∈ S_pos} := S_pos.equivFin.symm
  let β₀ : Fin S_pos.card → ℂ := fun i => (eS i).1
  let Q₀ : Fin S_pos.card → ℂ[X] := fun i => fiberSum (β₀ i)
  have hβ₀_inj : Function.Injective β₀ := fun i₁ i₂ h => eS.injective (Subtype.ext h)
  have hroot_aeval : ∀ j : Fin t, Polynomial.aeval (α j) (recurrenceCharPoly a) = 0 := by
    intro j
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hα_root j
  have hprov : ∀ i : Fin S_pos.card,
      ∃ z : ℂ, z ≠ 0 ∧ Polynomial.aeval z (recurrenceCharPoly a) = 0 ∧ β₀ i = z ^ L := by
    intro i
    have hmem : β₀ i ∈ img := (Finset.mem_filter.mp (eS i).2).1
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨α j, hα_ne j, hroot_aeval j, hj.symm⟩
  have hβ₀_ne : ∀ i : Fin S_pos.card, β₀ i ≠ 0 := by
    intro i
    rcases hprov i with ⟨z, hz, _, hβ⟩
    rw [hβ]
    exact pow_ne_zero L hz
  have hQ₀_ne : ∀ i : Fin S_pos.card, Q₀ i ≠ 0 := fun i =>
    (Finset.mem_filter.mp (eS i).2).2
  have hu_prog : ∀ m : ℕ, (u (L * m + r) : ℂ) = expPolySum β₀ Q₀ m := by
    intro m
    rw [hu_eval (L * m + r)]
    unfold expPolySum
    have hterm_R : ∀ j : Fin t,
        (P j).eval ((L * m + r : ℕ) : ℂ) * α j ^ (L * m + r) =
          (R j).eval (m : ℂ) * (α j ^ L) ^ m := by
      intro j
      dsimp [R]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Nat.cast_add, Nat.cast_mul,
        pow_add, pow_mul]
      ring
    simp_rw [hterm_R]
    have hpart :=
      (Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ)
        (g := fun j : Fin t => α j ^ L)
        (t := img)
        (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (fun j => (R j).eval (m : ℂ) * (α j ^ L) ^ m)).symm
    rw [hpart]
    have hfib_eval : ∀ γ ∈ img,
        (∑ j ∈ Finset.univ.filter (fun j : Fin t => α j ^ L = γ),
            (R j).eval (m : ℂ) * (α j ^ L) ^ m) =
          (fiberSum γ).eval (m : ℂ) * γ ^ m := by
      intro γ _
      dsimp [fiberSum]
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hfib_eval]
    have hdrop0 :
        (∑ γ ∈ img, (fiberSum γ).eval (m : ℂ) * γ ^ m) =
          ∑ γ ∈ S_pos, (fiberSum γ).eval (m : ℂ) * γ ^ m := by
      rw [← Finset.sum_filter_add_sum_filter_not img (fun γ => fiberSum γ ≠ 0)]
      have hzero_part :
          (∑ γ ∈ img.filter (fun γ => ¬ fiberSum γ ≠ 0),
              (fiberSum γ).eval (m : ℂ) * γ ^ m) = 0 := by
        refine Finset.sum_eq_zero fun γ hγ => ?_
        have hf0 : fiberSum γ = 0 := not_not.mp (Finset.mem_filter.mp hγ).2
        simp [hf0]
      rw [hzero_part, add_zero]
    rw [hdrop0, ← Finset.sum_attach S_pos]
    exact (Equiv.sum_comp eS (fun x : {γ : ℂ // γ ∈ S_pos} =>
      (fiberSum x.1).eval (m : ℂ) * x.1 ^ m)).symm
  have hfib_deg_le : ∀ (F : Finset (Fin t)) (g : Fin t → ℂ[X]),
      (∑ j ∈ F, g j).natDegree ≤ F.sup (fun j => (g j).natDegree) := by
    intro F g
    refine Finset.induction_on F (by simp) ?_
    intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le_max le_rfl ih)
  have hcount_le : (∑ i : Fin S_pos.card, ((Q₀ i).natDegree + 1)) ≤ k := by
    have hper_i : ∀ i : Fin S_pos.card,
        (Q₀ i).natDegree + 1 ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin t => α j ^ L = β₀ i),
            ((P j).natDegree + 1) := by
      intro i
      let Fi : Finset (Fin t) := Finset.univ.filter (fun j : Fin t => α j ^ L = β₀ i)
      have hFi_ne : Fi.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hQ₀_ne i (by simp [Q₀, fiberSum, Fi, hemp])
      obtain ⟨j_star, hj_star, hsup_eq⟩ := Finset.exists_mem_eq_sup Fi hFi_ne (fun j => (R j).natDegree)
      have h1 : (Q₀ i).natDegree ≤ (R j_star).natDegree := by
        calc
          (Q₀ i).natDegree ≤ Fi.sup (fun j => (R j).natDegree) := hfib_deg_le Fi R
          _ = (R j_star).natDegree := hsup_eq
      have h2 : (R j_star).natDegree + 1 ≤ (P j_star).natDegree + 1 := by
        have := hR_deg j_star; omega
      have h3 : (P j_star).natDegree + 1 ≤ ∑ j ∈ Fi, ((P j).natDegree + 1) :=
        Finset.single_le_sum (f := fun j : Fin t => (P j).natDegree + 1)
          (fun _ _ => Nat.zero_le _) hj_star
      dsimp [Fi] at h3
      omega
    calc
      (∑ i : Fin S_pos.card, ((Q₀ i).natDegree + 1))
          ≤ ∑ i : Fin S_pos.card,
              ∑ j ∈ Finset.univ.filter (fun j : Fin t => α j ^ L = β₀ i),
                ((P j).natDegree + 1) := Finset.sum_le_sum fun i _ => hper_i i
      _ = ∑ γ ∈ S_pos,
            ∑ j ∈ Finset.univ.filter (fun j : Fin t => α j ^ L = γ),
              ((P j).natDegree + 1) := by
          rw [← Finset.sum_attach S_pos]
          exact Equiv.sum_comp eS (fun x : {γ : ℂ // γ ∈ S_pos} =>
            ∑ j ∈ Finset.univ.filter (fun j : Fin t => α j ^ L = x.1),
              ((P j).natDegree + 1))
      _ ≤ ∑ γ ∈ img,
            ∑ j ∈ Finset.univ.filter (fun j : Fin t => α j ^ L = γ),
              ((P j).natDegree + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ img)
      _ = ∑ j : Fin t, ((P j).natDegree + 1) :=
          Finset.sum_fiberwise_of_maps_to
            (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j)) _
      _ ≤ k := hP_sum
  have hsep_deg0 : (recurrenceCharPoly a).Separable → ∀ i : Fin S_pos.card, (Q₀ i).natDegree = 0 := by
    intro hsep i
    have hχ_sep : χ.Separable := hsep.map
    have hP0 := hP_sep hχ_sep
    have hle0 : (Q₀ i).natDegree ≤
        (Finset.univ.filter (fun j : Fin t => α j ^ L = β₀ i)).sup (fun j => (R j).natDegree) :=
      hfib_deg_le _ R
    have hsup0 :
        (Finset.univ.filter (fun j : Fin t => α j ^ L = β₀ i)).sup (fun j => (R j).natDegree) = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine Finset.sup_le fun j _ => ?_
      have hrj := hR_deg j
      rw [hP0 j] at hrj
      exact hrj
    omega
  exact ⟨S_pos.card, β₀, Q₀, ⟨hβ₀_inj, hβ₀_ne, hQ₀_ne, hu_prog⟩, hprov, hcount_le, hsep_deg0⟩

/-- **Unconditional Proof of `SkolemPositivity.ClassFormExists` (`SkolemPositivity.lean` line 115)**. -/
theorem classFormExists_holds : ClassFormExists := by
  intro k _H a u hrec r _hr
  obtain ⟨s₀, β₀, Q₀, hcf, _, _, _⟩ :=
    exists_isClassForm_with_roots_and_count hrec.1 hrec.2.1 (skolemPeriod k) r
  exact ⟨s₀, β₀, Q₀, hcf⟩

/-- **Unconditional Proof of `SkolemPositivity.ClassFormCount` (`SkolemPositivity.lean` line 119)**. -/
theorem classFormCount_holds : ClassFormCount := by
  intro k _H a u hrec r _hr s β Q hcf
  obtain ⟨s₀, β₀, Q₀, hcf₀, _, hcount₀, _⟩ :=
    exists_isClassForm_with_roots_and_count hrec.1 hrec.2.1 (skolemPeriod k) r
  obtain ⟨σ, _, hQ_eq⟩ := isClassForm_unique_up_to_equiv hcf hcf₀
  have hsum_eq :
      (∑ i : Fin s, ((Q i).natDegree + 1)) = ∑ j : Fin s₀, ((Q₀ j).natDegree + 1) := by
    have hcongr : (∑ i : Fin s, ((Q i).natDegree + 1)) =
        ∑ i : Fin s, ((Q₀ (σ i)).natDegree + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [hQ_eq i]
    rw [hcongr]
    exact Equiv.sum_comp σ (fun j : Fin s₀ => (Q₀ j).natDegree + 1)
  exact hsum_eq ▸ hcount₀

/-! ## 5. Equivalence of `listRecurrence` with `IsLinearRecurrence` and unconditional proof of `simpleListDominant` -/

private theorem recurrenceStep_length {a w : List ℤ} (hw : w.length = a.length) (ha : 1 ≤ a.length) :
    (recurrenceStep a w).length = a.length := by
  unfold recurrenceStep
  rw [List.length_append, List.length_tail, List.length_singleton, hw]
  omega

private theorem recurrenceStep_iterate_length {a w : List ℤ} (hw : w.length = a.length)
    (ha : 1 ≤ a.length) (m : ℕ) :
    ((recurrenceStep a)^[m] w).length = a.length := by
  induction m generalizing w with
  | zero => exact hw
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (recurrenceStep_length hw ha)

private theorem recurrenceStep_iterate_headD {a : List ℤ} (ha : 1 ≤ a.length) :
    ∀ (j : ℕ) (hj : j < a.length) (w : List ℤ) (hw : w.length = a.length),
      ((recurrenceStep a)^[j] w).headD 0 = w[j]'(by omega) := by
  intro j
  induction j with
  | zero =>
    intro hj w hw
    cases w with
    | nil => simp at hw; omega
    | cons x xs => rfl
  | succ j ih =>
    intro hj w hw
    rw [Function.iterate_succ_apply, ih (by omega) (recurrenceStep a w) (recurrenceStep_length hw ha)]
    cases w with
    | nil => simp at hw; omega
    | cons x xs =>
      have hxs : j < xs.length := by simp at hw; omega
      unfold recurrenceStep
      simp [List.getElem_append_left hxs]

private theorem zipWith_mul_sum_eq_fin_sum :
    ∀ (a w : List ℤ) (hw : w.length = a.length),
      (List.zipWith (· * ·) a w).sum =
        ∑ i : Fin a.length, a.get i * (w[i.1]'(by omega)) := by
  intro a
  induction a with
  | nil =>
    intro w _
    simp
  | cons x xs ih =>
    intro w hw
    cases w with
    | nil => simp at hw
    | cons y ys =>
      have hys : ys.length = xs.length := by simpa using hw
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [ih ys hys]
      exact (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) =>
        (x :: xs).get i * ((y :: ys)[i.1]'(by simp [hys]; omega)))).symm

/-- Every well-sized list state `(a, init)` (`init.length = a.length`) generates a sequence
`listRecurrence a init` satisfying `IsLinearRecurrence (fun i => a.get i)`. -/
theorem listRecurrence_isLinearRecurrence {a init : List ℤ} (hlen : init.length = a.length) :
    IsLinearRecurrence (fun i : Fin a.length => a.get i) (listRecurrence a init) := by
  intro m
  rcases Nat.eq_zero_or_pos a.length with hk0 | hk_pos
  · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero hk0
    have hi_nil : init = [] := List.eq_nil_of_length_eq_zero (hlen.trans hk0)
    subst ha_nil hi_nil
    have hzero_nil : ∀ n : ℕ, listRecurrence [] [] n = 0 := by
      intro n
      cases n with
      | zero => rfl
      | succ k =>
        have hconst : (recurrenceStep [])^[k + 1] [] = [0] := by
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk]
            rfl
        simp [listRecurrence, hconst]
    simp [hzero_nil]
  · let wm : List ℤ := (recurrenceStep a)^[m] init
    have hwm_len : wm.length = a.length := recurrenceStep_iterate_length hlen hk_pos m
    have hget_wm : ∀ i : Fin a.length, wm[i.1]'(by omega) = listRecurrence a init (m + i.1) := by
      intro i
      rw [← recurrenceStep_iterate_headD hk_pos i.1 i.2 wm hwm_len]
      dsimp [wm, listRecurrence]
      rw [← Function.iterate_add_apply, add_comm]
    have hmk : listRecurrence a init (m + a.length) =
        (List.zipWith (· * ·) a wm).sum := by
      unfold listRecurrence
      have hsplit : m + a.length = (a.length - 1) + (m + 1) := by omega
      rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply']
      change ((recurrenceStep a)^[a.length - 1] (recurrenceStep a wm)).headD 0 = _
      rw [recurrenceStep_iterate_headD hk_pos (a.length - 1) (by omega)
        (recurrenceStep a wm) (recurrenceStep_length hwm_len hk_pos)]
      unfold recurrenceStep
      have htail_len : wm.tail.length = a.length - 1 := by
        rw [List.length_tail, hwm_len]
      rw [List.getElem_append_right (by omega)]
      simp [htail_len]
    rw [hmk, zipWith_mul_sum_eq_fin_sum a wm hwm_len]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hget_wm i]

/-- **Unconditional Proof of `SkolemPositivity.simpleListDominant` (`SkolemPositivity.lean` line 182)**:
every separable non-degenerate list recurrence `IsSimpleList a init` satisfies `IsRecList a init`,
and on every Skolem residue class, **every** polynomial `Q i` (hence `dominantDegree β Q`) in any
`IsClassForm` has degree `0`. -/
theorem simpleListDominant_holds : simpleListDominant := by
  intro a init ⟨hlen, hsep, hc0⟩
  refine ⟨⟨hlen, hc0⟩, ?_⟩
  intro r _hr s β Q hcf _hs
  have hrec := listRecurrence_isLinearRecurrence hlen
  obtain ⟨s₀, β₀, Q₀, hcf₀, _, _, hsep_deg0⟩ :=
    exists_isClassForm_with_roots_and_count hrec hc0 (skolemPeriod a.length) r
  obtain ⟨σ, _, hQ_eq⟩ := isClassForm_unique_up_to_equiv hcf hcf₀
  have hall_deg0 : ∀ i : Fin s, (Q i).natDegree = 0 := by
    intro i
    rw [← hQ_eq i]
    exact hsep_deg0 hsep (σ i)
  unfold dominantDegree
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun i _ => ?_
  rw [hall_deg0 i]

end TruthMines.SkolemPositivityClassFormCollapse
