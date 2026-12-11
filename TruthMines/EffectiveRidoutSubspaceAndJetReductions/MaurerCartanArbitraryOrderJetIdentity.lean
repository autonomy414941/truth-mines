import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Characteristic-Free Arbitrary-Order Maurer–Cartan Jet Commutation for `LogForms`

In `EffectiveFaltingsCosets.lean` (`Corollaries.LogCotangent.LogForms`, released December 7, 2026),
Levent Alpöge axiomatizes closed spanning logarithmic `1`-form systems `ω : LogForms ρ` over an
arbitrary field `k` purely via `k`-derivations `D : Derivation k L L` on field extensions `L / k`.

While order-`2` commutation `D₁ (D₂ (aeval x P)) = D₂ (D₁ (aeval x P))` on evaluated polynomials
`P ∈ k[X₀, ..., Xᵣ]` follows directly from the chain rule `D (aeval x P) = ∑ l, aeval x (pderiv l P) * D (x l)`
once `⁅D₁, D₂⁆ (x l) = 0`, extending commutation to **arbitrary jet orders `N ≥ 3`** requires showing
that higher iterates `D₃ (aeval x P)`—which depend on the tangent values `D₃ (x l) ∈ L` rather than
solely on `k[x₀, ..., xᵣ]`—remain inside a common subalgebra on which `⁅D₁, D₂⁆` vanishes.

This module resolves that obstacle unconditionally and **characteristic-freely** (over every base
field `k` and every field extension `L / k`):

1. **Vertical-Derivation Invariant Intermediate Field (`verticalInvariantField`)**:
   For any coordinate tuple `x : ι_c → L`, the locus
   `{z : L | ∀ τ : Derivation k L L, (∀ l, τ (x l) = 0) → τ z = 0}`
   forms an `IntermediateField k L` containing `IntermediateField.adjoin k (Set.range x)` (and hence
   every polynomial evaluation `MvPolynomial.aeval x P` as well as every rational function in `x`).
2. **Lie-Bracket Stability & Pairwise Commutation (`verticalInvariantField_stable_of_baseFieldPairing`,
   `commute_on_verticalInvariantField_of_baseFieldPairing`)**:
   Whenever `ω.Closed`, `ω.Spanning`, and `ω.InChart o x` hold, every `k`-derivation `D` whose
   `1`-form pairings `ω.value a o x D` lie in `Set.range (algebraMap k L)` maps
   `verticalInvariantField k x` into itself (`z ∈ R_x → D z ∈ R_x`), and every pair `D₁, D₂` of
   such `k`-derivations commutes identically on `verticalInvariantField k x`.
3. **Arbitrary-Order Multi-Index Jet Permutation Invariance & Generic-Point Global Commutation
   (`iteratedJet_perm_eq_on_verticalInvariantField`, `iteratedJet_perm_eq_aeval`,
   `multiIndexJet_add_eq`, `iteratedJet_perm_eq_globally_of_isGenericPoint`)**:
   For any two lists `π₁, π₂ : List (Derivation k L L)` of **arbitrary length** satisfying
   `List.Perm π₁ π₂` whose elements have base-field pairings at `(o, x)`, `iteratedJet π₁ z = iteratedJet π₂ z`
   holds for every `z ∈ verticalInvariantField k x` (and across the **entire** function field `K`
   whenever `ω.IsGenericPoint o ξ` holds).
4. **Sharp Order-`2` Failure Without `Closed` (`chartSpanning_without_closed_noncommuting_aeval`)**:
   Even over `k = ℚ` on `R = MvPolynomial (Fin 2) ℚ`, omitting the Maurer–Cartan `Closed` identity
   while retaining full tangent `Spanning` and `ℚ`-valued `1`-form pairings allows two `ℚ`-derivations
   `D₁, D₂` to satisfy `D₁ (D₂ (aeval x P)) ≠ D₂ (D₁ (aeval x P))` already at order `2` on `P = X 2`.
-/

set_option autoImplicit false

namespace TruthMines.EffectiveRidoutSubspaceAndJetReductions

open scoped BigOperators Classical

/-! ## Section 1: Verbatim `Corollaries.LogCotangent.LogForms` from `EffectiveFaltingsCosets.lean` -/

section VerbatimLogForms

/-- Verbatim `Arithmetic.AmpleCotangent.Tangent` from `EffectiveFaltingsCosets.lean`. -/
def Tangent {F : Type} [Field F] {r : ℕ} {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L]
    (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, MvPolynomial.aeval x (ρ i) = 0 ∧
    ∑ l : Fin (r + 1), y l * MvPolynomial.aeval x (MvPolynomial.pderiv l (ρ i)) = 0

/-- Verbatim `Corollaries.LogCotangent.Interior` from `EffectiveFaltingsCosets.lean`. -/
def Interior {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

/-- Verbatim `Corollaries.LogCotangent.logValue` from `EffectiveFaltingsCosets.lean`. -/
noncomputable def logValue {k : Type} [Field k] {r : ℕ}
    (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l : Fin (r + 1),
      MvPolynomial.aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) /
    x b ^ (M + 1)

/-- Verbatim `Corollaries.LogCotangent.LogForms` from `EffectiveFaltingsCosets.lean`. -/
structure LogForms {k : Type} [Field k] {r : ℕ} {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
    (∀ i, MvPolynomial.aeval x (ρ i) = 0) → Interior Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  radial : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
    (∀ i, MvPolynomial.aeval x (ρ i) = 0) → Interior Λ x →
    ∀ a b, x b ≠ 0 → logValue M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L),
    Tangent ρ x y → Interior Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 →
      logValue M (c a b) (Λ b) b x y = logValue M (c a b') (Λ b') b' x y

namespace LogForms

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

/-- Verbatim `LogForms.InChart` from `EffectiveFaltingsCosets.lean`. -/
def InChart (ω : LogForms ρ) (o : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, MvPolynomial.aeval x (ρ i) = 0

/-- Verbatim `LogForms.value` from `EffectiveFaltingsCosets.lean`. -/
noncomputable def value (ω : LogForms ρ) (a : Fin ω.g) (o : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l : Fin (r + 1), MvPolynomial.aeval x (ω.c a o l) * D (x l)

/-- Verbatim `LogForms.Spanning` from `EffectiveFaltingsCosets.lean`. -/
def Spanning (ω : LogForms ρ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L),
    ω.InChart o x →
    ∀ D : Derivation k L L, (∀ a, ω.value a o x D = 0) → ∀ l, D (x l) = 0

/-- Verbatim `LogForms.Closed` from `EffectiveFaltingsCosets.lean`. -/
def Closed (ω : LogForms ρ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L),
    ω.InChart o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value a o x D') - D' (ω.value a o x D) =
        ω.value a o x (⁅D, D'⁆ : Derivation k L L)

/-- Verbatim `LogForms.Point` from `EffectiveFaltingsCosets.lean`. -/
def Point (ω : LogForms ρ) (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) //
    (∀ i, MvPolynomial.aeval P.rep (ρ i) = 0) ∧ Interior ω.Λ P.rep}

/-- Verbatim `LogForms.IsGenericPoint` from `EffectiveFaltingsCosets.lean`. -/
def IsGenericPoint (ω : LogForms ρ) {K : Type} [Field K] [Algebra k K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.InChart o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L)
      (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → MvPolynomial.aeval ξ q = 0 → MvPolynomial.aeval P.1.rep q = 0

end LogForms

end VerbatimLogForms

/-! ## Section 2: Vertical-Derivation Invariant Intermediate Field -/

/-- For any field extension `L / k` and coordinate tuple `x : ι_c → L`, the elements of `L`
annihilated by every `k`-derivation vanishing on all coordinates `x l` form an
`IntermediateField k L`. -/
def verticalInvariantField (k : Type) [Field k] {L : Type} [Field L] [Algebra k L]
    {ι_c : Type} (x : ι_c → L) : IntermediateField k L where
  carrier := {z : L | ∀ τ : Derivation k L L, (∀ l : ι_c, τ (x l) = 0) → τ z = 0}
  algebraMap_mem' c := fun τ _ => Derivation.map_algebraMap τ c
  add_mem' {a b} ha hb := fun τ hτ => by
    rw [map_add, ha τ hτ, hb τ hτ, add_zero]
  mul_mem' {a b} ha hb := fun τ hτ => by
    rw [τ.leibniz a b, ha τ hτ, hb τ hτ, smul_zero, smul_zero, add_zero]
  inv_mem' {a} ha := fun τ hτ => by
    by_cases ha0 : a = 0
    · subst ha0; rw [inv_zero, map_zero]
    · have h1 : τ (a * a⁻¹) = 0 := by
        rw [mul_inv_cancel₀ ha0, Derivation.map_one_eq_zero]
      rw [τ.leibniz a a⁻¹, ha τ hτ, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha0

theorem mem_verticalInvariantField_iff {k L : Type} [Field k] [Field L] [Algebra k L]
    {ι_c : Type} {x : ι_c → L} {z : L} :
    z ∈ verticalInvariantField k x ↔
      ∀ τ : Derivation k L L, (∀ l : ι_c, τ (x l) = 0) → τ z = 0 :=
  Iff.rfl

theorem coord_mem_verticalInvariantField (k : Type) [Field k] {L : Type} [Field L] [Algebra k L]
    {ι_c : Type} (x : ι_c → L) (l : ι_c) :
    x l ∈ verticalInvariantField k x :=
  fun _ hτ => hτ l

/-- `verticalInvariantField k x` contains the rational coordinate subfield
`IntermediateField.adjoin k (Set.range x)`. -/
theorem adjoin_range_le_verticalInvariantField (k : Type) [Field k]
    {L : Type} [Field L] [Algebra k L] {ι_c : Type} (x : ι_c → L) :
    IntermediateField.adjoin k (Set.range x) ≤ verticalInvariantField k x := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  exact coord_mem_verticalInvariantField k x l

/-- Every polynomial evaluation `MvPolynomial.aeval x P` (`P : MvPolynomial ι_c k`) belongs to
`verticalInvariantField k x`. -/
theorem aeval_mem_verticalInvariantField {k L : Type} [Field k] [Field L] [Algebra k L]
    {ι_c : Type} (x : ι_c → L) (P : MvPolynomial ι_c k) :
    MvPolynomial.aeval x P ∈ verticalInvariantField k x := by
  refine MvPolynomial.induction_on (motive := fun Q => MvPolynomial.aeval x Q ∈ verticalInvariantField k x) P
    (fun c => by
      rw [MvPolynomial.aeval_C]
      exact (verticalInvariantField k x).algebraMap_mem c)
    (fun p q hp hq => by
      rw [map_add]
      exact (verticalInvariantField k x).add_mem hp hq)
    (fun p l hp => by
      rw [map_mul, MvPolynomial.aeval_X]
      exact (verticalInvariantField k x).mul_mem hp (coord_mem_verticalInvariantField k x l))

/-! ## Section 3: Base-Field-Paired Derivations, Stability, and Arbitrary-Order Jet Invariance -/

/-- A `k`-derivation `D : Derivation k L L` has base-field pairings with `ω : LogForms ρ` at `(o, x)`
if every `1`-form pairing `ω.value a o x D` belongs to `Set.range (algebraMap k L)`. -/
def HasBaseFieldPairing {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : LogForms ρ) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L]
    (x : Fin (r + 1) → L) (D : Derivation k L L) : Prop :=
  ∀ a : Fin ω.g, ω.value a o x D ∈ Set.range (algebraMap k L)

/-- Under `ω.Closed` and `ω.Spanning`, the Lie bracket `⁅D₁, D₂⁆` of any two base-field-paired
`k`-derivations annihilates every coordinate `x l`. -/
theorem lie_coord_eq_zero_of_baseFieldPairing
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hChart : ω.InChart o x)
    {D₁ D₂ : Derivation k L L}
    (hD₁ : HasBaseFieldPairing ω o x D₁) (hD₂ : HasBaseFieldPairing ω o x D₂) :
    ∀ l : Fin (r + 1), (⁅D₁, D₂⁆ : Derivation k L L) (x l) = 0 := by
  refine hSpan L o x hChart (⁅D₁, D₂⁆ : Derivation k L L) fun a => ?_
  rw [← hClosed L o x hChart a D₁ D₂]
  rcases hD₁ a with ⟨c₁, hc₁⟩
  rcases hD₂ a with ⟨c₂, hc₂⟩
  rw [← hc₁, ← hc₂, Derivation.map_algebraMap, Derivation.map_algebraMap, sub_self]

/-- **Key Stability Lemma (`D(R_x) ⊆ R_x`)**:
Under `ω.Closed`, `ω.Spanning`, and `ω.InChart o x`, every `k`-derivation `D` satisfying
`HasBaseFieldPairing ω o x D` preserves `verticalInvariantField k x`. -/
theorem verticalInvariantField_stable_of_baseFieldPairing
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hChart : ω.InChart o x)
    {D : Derivation k L L} (hD : HasBaseFieldPairing ω o x D)
    {z : L} (hz : z ∈ verticalInvariantField k x) :
    D z ∈ verticalInvariantField k x := by
  intro τ hτ
  have hValTauZero : ∀ a : Fin ω.g, ω.value a o x τ = 0 := fun a => by
    unfold LogForms.value
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hτ l, mul_zero]
  have hLieCoordZero : ∀ l : Fin (r + 1), (⁅τ, D⁆ : Derivation k L L) (x l) = 0 := by
    refine hSpan L o x hChart (⁅τ, D⁆ : Derivation k L L) fun a => ?_
    rw [← hClosed L o x hChart a τ D, hValTauZero a, map_zero, sub_zero]
    rcases hD a with ⟨c, hc⟩
    rw [← hc]
    exact Derivation.map_algebraMap τ c
  have hLieZ : (⁅τ, D⁆ : Derivation k L L) z = 0 := hz (⁅τ, D⁆ : Derivation k L L) hLieCoordZero
  change τ (D z) - D (τ z) = 0 at hLieZ
  rw [hz τ hτ, map_zero, sub_zero] at hLieZ
  exact hLieZ

/-- **Pairwise Commutation on `verticalInvariantField k x`**:
Under `ω.Closed`, `ω.Spanning`, and `ω.InChart o x`, any two base-field-paired `k`-derivations
`D₁, D₂` commute on every element `z ∈ verticalInvariantField k x`. -/
theorem commute_on_verticalInvariantField_of_baseFieldPairing
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hChart : ω.InChart o x)
    {D₁ D₂ : Derivation k L L}
    (hD₁ : HasBaseFieldPairing ω o x D₁) (hD₂ : HasBaseFieldPairing ω o x D₂)
    {z : L} (hz : z ∈ verticalInvariantField k x) :
    D₁ (D₂ z) = D₂ (D₁ z) := by
  have hLieZ : (⁅D₁, D₂⁆ : Derivation k L L) z = 0 :=
    hz (⁅D₁, D₂⁆ : Derivation k L L)
      (lie_coord_eq_zero_of_baseFieldPairing hClosed hSpan hChart hD₁ hD₂)
  change D₁ (D₂ z) - D₂ (D₁ z) = 0 at hLieZ
  exact sub_eq_zero.mp hLieZ

/-- Ordered jet operator `(D₁ ∘ D₂ ∘ ⋯ ∘ D_N) z` associated to a list of `k`-derivations. -/
def iteratedJet {k L : Type} [Field k] [Field L] [Algebra k L]
    (π : List (Derivation k L L)) (z : L) : L :=
  π.foldr (fun D acc => D acc) z

@[simp]
lemma iteratedJet_nil {k L : Type} [Field k] [Field L] [Algebra k L] (z : L) :
    iteratedJet ([] : List (Derivation k L L)) z = z := rfl

@[simp]
lemma iteratedJet_cons {k L : Type} [Field k] [Field L] [Algebra k L]
    (D : Derivation k L L) (π : List (Derivation k L L)) (z : L) :
    iteratedJet (D :: π) z = D (iteratedJet π z) := rfl

lemma iteratedJet_append {k L : Type} [Field k] [Field L] [Algebra k L]
    (π₁ π₂ : List (Derivation k L L)) (z : L) :
    iteratedJet (π₁ ++ π₂) z = iteratedJet π₁ (iteratedJet π₂ z) := by
  induction π₁ with
  | nil => rfl
  | cons D π₁ ih => simp [ih]

theorem iteratedJet_mem_verticalInvariantField
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hChart : ω.InChart o x)
    (π : List (Derivation k L L))
    (hπ : ∀ D ∈ π, HasBaseFieldPairing ω o x D)
    {z : L} (hz : z ∈ verticalInvariantField k x) :
    iteratedJet π z ∈ verticalInvariantField k x := by
  induction π with
  | nil => exact hz
  | cons D π ih =>
    simp only [iteratedJet_cons]
    exact verticalInvariantField_stable_of_baseFieldPairing hClosed hSpan hChart
      (hπ D List.mem_cons_self)
      (ih fun D' hD' => hπ D' (List.mem_cons_of_mem D hD'))

/-- **Arbitrary-Order Maurer–Cartan Jet Permutation Invariance on `verticalInvariantField`**:
Over any field `k` (characteristic-free) and any extension `L / k`, if `ω.Closed`, `ω.Spanning`, and
`ω.InChart o x` hold, then for **every** pair of derivation lists `π₁, π₂ : List (Derivation k L L)`
of arbitrary length satisfying `List.Perm π₁ π₂` and `∀ D ∈ π₁, HasBaseFieldPairing ω o x D`, and
**every** `z ∈ verticalInvariantField k x`,
`iteratedJet π₁ z = iteratedJet π₂ z`. -/
theorem iteratedJet_perm_eq_on_verticalInvariantField
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hChart : ω.InChart o x)
    {π₁ π₂ : List (Derivation k L L)} (hPerm : List.Perm π₁ π₂)
    (hBase : ∀ D ∈ π₁, HasBaseFieldPairing ω o x D)
    {z : L} (hz : z ∈ verticalInvariantField k x) :
    iteratedJet π₁ z = iteratedJet π₂ z := by
  induction hPerm with
  | nil => rfl
  | @cons D l₁ l₂ _ ih =>
    simp only [iteratedJet_cons]
    exact congrArg D (ih fun D' hD' => hBase D' (List.mem_cons_of_mem D hD'))
  | swap D₁ D₂ l =>
    simp only [iteratedJet_cons]
    have hD₂ : HasBaseFieldPairing ω o x D₂ := hBase D₂ List.mem_cons_self
    have hD₁ : HasBaseFieldPairing ω o x D₁ :=
      hBase D₁ (List.mem_cons_of_mem D₂ List.mem_cons_self)
    have hTailMem : iteratedJet l z ∈ verticalInvariantField k x :=
      iteratedJet_mem_verticalInvariantField hClosed hSpan hChart l
        (fun D' hD' => hBase D' (List.mem_cons_of_mem D₂ (List.mem_cons_of_mem D₁ hD'))) hz
    exact commute_on_verticalInvariantField_of_baseFieldPairing hClosed hSpan hChart
      hD₂ hD₁ hTailMem
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hBase).trans (ih₂ fun D hD => hBase D (h₁₂.mem_iff.mpr hD))

/-- **Arbitrary-Order Maurer–Cartan Jet Identity on Polynomials and Rational Coordinate Functions**:
Under `ω.Closed`, `ω.Spanning`, and `ω.InChart o x`, any permuted lists `List.Perm π₁ π₂` of
base-field-paired `k`-derivations agree at arbitrary order on every evaluated polynomial
`MvPolynomial.aeval x P` and on every rational coordinate function
`z ∈ IntermediateField.adjoin k (Set.range x)`. -/
theorem iteratedJet_perm_eq_aeval
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hChart : ω.InChart o x)
    {π₁ π₂ : List (Derivation k L L)} (hPerm : List.Perm π₁ π₂)
    (hBase : ∀ D ∈ π₁, HasBaseFieldPairing ω o x D)
    (P : MvPolynomial (Fin (r + 1)) k) :
    iteratedJet π₁ (MvPolynomial.aeval x P) = iteratedJet π₂ (MvPolynomial.aeval x P) :=
  iteratedJet_perm_eq_on_verticalInvariantField hClosed hSpan hChart hPerm hBase
    (aeval_mem_verticalInvariantField x P)

theorem iteratedJet_perm_eq_on_adjoin
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hChart : ω.InChart o x)
    {π₁ π₂ : List (Derivation k L L)} (hPerm : List.Perm π₁ π₂)
    (hBase : ∀ D ∈ π₁, HasBaseFieldPairing ω o x D)
    {z : L} (hz : z ∈ IntermediateField.adjoin k (Set.range x)) :
    iteratedJet π₁ z = iteratedJet π₂ z :=
  iteratedJet_perm_eq_on_verticalInvariantField hClosed hSpan hChart hPerm hBase
    (adjoin_range_le_verticalInvariantField k x hz)

/-- **Global Function-Field Arbitrary-Order Jet Commutation at `LogForms.IsGenericPoint`**:
When `ω.IsGenericPoint o ξ` holds on `K` (`IntermediateField.adjoin k (Set.range ξ) = ⊤`),
`verticalInvariantField k ξ = ⊤`, so base-field-paired `k`-derivations commute at arbitrary order on
**every** element `z : K` of the function field `K`. -/
theorem iteratedJet_perm_eq_globally_of_isGenericPoint
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (hGen : ω.IsGenericPoint o ξ)
    {π₁ π₂ : List (Derivation k K K)} (hPerm : List.Perm π₁ π₂)
    (hBase : ∀ D ∈ π₁, HasBaseFieldPairing ω o ξ D) (z : K) :
    iteratedJet π₁ z = iteratedJet π₂ z := by
  have hTop : verticalInvariantField k ξ = ⊤ :=
    top_unique (hGen.2.1 ▸ adjoin_range_le_verticalInvariantField k ξ)
  exact iteratedJet_perm_eq_on_verticalInvariantField hClosed hSpan hGen.1 hPerm hBase
    (hTop.symm ▸ IntermediateField.mem_top)

/-- Canonical multi-index word `[D₀, ..., D₀, ..., D_{s-1}, ..., D_{s-1}]` realizing `D^α`. -/
def multiIndexWord {k L : Type} [Field k] [Field L] [Algebra k L]
    {s : ℕ} (D : Fin s → Derivation k L L) (α : Fin s → ℕ) : List (Derivation k L L) :=
  (List.finRange s).flatMap fun i => List.replicate (α i) (D i)

/-- Canonical multi-index jet `D^α z := iteratedJet (multiIndexWord D α) z`. -/
def multiIndexJet {k L : Type} [Field k] [Field L] [Algebra k L]
    {s : ℕ} (D : Fin s → Derivation k L L) (α : Fin s → ℕ) (z : L) : L :=
  iteratedJet (multiIndexWord D α) z

private lemma multiIndexWord_append_perm {k L : Type} [Field k] [Field L] [Algebra k L]
    {s : ℕ} (D : Fin s → Derivation k L L) (α β : Fin s → ℕ) :
    List.Perm (multiIndexWord D α ++ multiIndexWord D β)
      (multiIndexWord D (fun i => α i + β i)) := by
  unfold multiIndexWord
  suffices ∀ l : List (Fin s),
      List.Perm
        ((l.flatMap fun i => List.replicate (α i) (D i)) ++
          (l.flatMap fun i => List.replicate (β i) (D i)))
        (l.flatMap fun i => List.replicate (α i + β i) (D i)) from
    this (List.finRange s)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons]
    rw [List.replicate_add]
    set A₁ := List.replicate (α i) (D i)
    set A₂ := l.flatMap fun j => List.replicate (α j) (D j)
    set B₁ := List.replicate (β i) (D i)
    set B₂ := l.flatMap fun j => List.replicate (β j) (D j)
    have hp1 : List.Perm ((A₁ ++ A₂) ++ (B₁ ++ B₂)) ((A₁ ++ B₁) ++ (A₂ ++ B₂)) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left A₁ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right B₂ List.perm_append_comm
    exact hp1.trans (List.Perm.append_left (A₁ ++ B₁) ih)

/-- **Multi-Index Jet Semigroup Law (`D^α (D^β z) = D^{α + β} z`)**:
Under `ω.Closed`, `ω.Spanning`, and `ω.InChart o x`, for any `s`-tuple of base-field-paired
`k`-derivations `D : Fin s → Derivation k L L`, all multi-indices `α, β : Fin s → ℕ`, and every
`z ∈ verticalInvariantField k x`, `multiIndexJet D α (multiIndexJet D β z) = multiIndexJet D (α + β) z`. -/
theorem multiIndexJet_add_eq
    {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (hClosed : ω.Closed) (hSpan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hChart : ω.InChart o x)
    {s : ℕ} (D : Fin s → Derivation k L L)
    (hD : ∀ i : Fin s, HasBaseFieldPairing ω o x (D i))
    (α β : Fin s → ℕ) {z : L} (hz : z ∈ verticalInvariantField k x) :
    multiIndexJet D α (multiIndexJet D β z) = multiIndexJet D (fun i => α i + β i) z := by
  unfold multiIndexJet
  rw [← iteratedJet_append]
  refine iteratedJet_perm_eq_on_verticalInvariantField hClosed hSpan hChart
    (multiIndexWord_append_perm D α β) ?_ hz
  intro D' hD'
  rw [List.mem_append] at hD'
  rcases hD' with hMem | hMem <;> {
    unfold multiIndexWord at hMem
    rw [List.mem_flatMap] at hMem
    rcases hMem with ⟨i, _, hRep⟩
    rw [List.eq_of_mem_replicate hRep]
    exact hD i
  }

/-! ## Section 4: Sharp Order-`2` Obstruction When `Closed` Is Omitted -/

/-- Chart-level `1`-form pairing functional `∑ l, aeval x (c a l) * D (x l)`. -/
noncomputable def chartPairing {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {r g : ℕ}
    (c : Fin g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (x : Fin (r + 1) → A) (a : Fin g) (D : Derivation k A A) : A :=
  ∑ l : Fin (r + 1), MvPolynomial.aeval x (c a l) * D (x l)

/-- **Sharpness of the Maurer–Cartan `Closed` Hypothesis Already at Order `2`**:
On `R = MvPolynomial (Fin 2) ℚ` with chart coordinates `x = ![1, X 0, X 1]` and the non-closed
`2`-form frame `c 0 = ![0, 1, 0]` (`dX₁`), `c 1 = ![0, -X 2, 1]` (`dX₂ - X₂ dX₁`):
1. `c` spans all chart derivations (`∀ D : Derivation ℚ R R, (∀ a, chartPairing c x a D = 0) → ∀ l, D (x l) = 0`),
2. the two `ℚ`-derivations `D₁ = pderiv 0 + X 1 • pderiv 1` and `D₂ = pderiv 1` have pairings
   `chartPairing c x a Dᵢ ∈ Set.range (algebraMap ℚ R)` for all `a : Fin 2`, yet
3. `D₁ (D₂ (MvPolynomial.aeval x (MvPolynomial.X 2))) ≠
    D₂ (D₁ (MvPolynomial.aeval x (MvPolynomial.X 2)))` (`0 ≠ 1`). -/
theorem chartSpanning_without_closed_noncommuting_aeval :
    let R := MvPolynomial (Fin 2) ℚ
    let t₀ : R := MvPolynomial.X 0
    let t₁ : R := MvPolynomial.X 1
    let x : Fin 3 → R := ![1, t₀, t₁]
    let c : Fin 2 → Fin 3 → MvPolynomial (Fin 3) ℚ :=
      ![![0, 1, 0], ![0, -MvPolynomial.X 2, 1]]
    (∀ D : Derivation ℚ R R, (∀ a : Fin 2, chartPairing c x a D = 0) → ∀ l : Fin 3, D (x l) = 0) ∧
      ∃ D₁ D₂ : Derivation ℚ R R,
        (∀ a : Fin 2, chartPairing c x a D₁ ∈ Set.range (algebraMap ℚ R)) ∧
        (∀ a : Fin 2, chartPairing c x a D₂ ∈ Set.range (algebraMap ℚ R)) ∧
        D₁ (D₂ (MvPolynomial.aeval x (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ))) ≠
          D₂ (D₁ (MvPolynomial.aeval x (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ))) := by
  intro R t₀ t₁ x c
  have hPair0 : ∀ D : Derivation ℚ R R, chartPairing c x 0 D = D t₀ := by
    intro D
    unfold chartPairing
    simp [Fin.sum_univ_three, c, x]
  have hPair1 : ∀ D : Derivation ℚ R R, chartPairing c x 1 D = -t₁ * D t₀ + D t₁ := by
    intro D
    unfold chartPairing
    simp [Fin.sum_univ_three, c, x]
  refine ⟨fun D hZero l => ?_, ?_⟩
  · have h0 : D t₀ = 0 := by rw [← hPair0 D]; exact hZero 0
    have h1 : D t₁ = 0 := by
      have hp1 := hZero 1
      rw [hPair1 D, h0, mul_zero, zero_add] at hp1
      exact hp1
    fin_cases l
    · simp [x]
    · simpa [x] using h0
    · simpa [x] using h1
  · let D₁ : Derivation ℚ R R := MvPolynomial.pderiv 0 + t₁ • MvPolynomial.pderiv 1
    let D₂ : Derivation ℚ R R := MvPolynomial.pderiv 1
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    have hD₁_t₀ : D₁ t₀ = 1 := by
      change (MvPolynomial.pderiv 0) (MvPolynomial.X 0) +
        t₁ * (MvPolynomial.pderiv 1) (MvPolynomial.X 0) = 1
      rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h01, mul_zero, add_zero]
    have hD₁_t₁ : D₁ t₁ = t₁ := by
      change (MvPolynomial.pderiv 0) (MvPolynomial.X 1) +
        t₁ * (MvPolynomial.pderiv 1) (MvPolynomial.X 1) = t₁
      rw [MvPolynomial.pderiv_X_of_ne h01.symm, MvPolynomial.pderiv_X_self, mul_one, zero_add]
    have hD₂_t₀ : D₂ t₀ = 0 := MvPolynomial.pderiv_X_of_ne h01
    have hD₂_t₁ : D₂ t₁ = 1 := MvPolynomial.pderiv_X_self 1
    refine ⟨D₁, D₂, ?_, ?_, ?_⟩
    · intro a
      fin_cases a
      · change chartPairing c x 0 D₁ ∈ Set.range (algebraMap ℚ R)
        rw [hPair0 D₁, hD₁_t₀]; exact ⟨1, map_one _⟩
      · change chartPairing c x 1 D₁ ∈ Set.range (algebraMap ℚ R)
        rw [hPair1 D₁, hD₁_t₀, hD₁_t₁, mul_one, neg_add_cancel]; exact ⟨0, map_zero _⟩
    · intro a
      fin_cases a
      · change chartPairing c x 0 D₂ ∈ Set.range (algebraMap ℚ R)
        rw [hPair0 D₂, hD₂_t₀]; exact ⟨0, map_zero _⟩
      · change chartPairing c x 1 D₂ ∈ Set.range (algebraMap ℚ R)
        rw [hPair1 D₂, hD₂_t₀, hD₂_t₁, mul_zero, zero_add]; exact ⟨1, map_one _⟩
    · have hEval : MvPolynomial.aeval x (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) = t₁ := by
        simp [x]
      rw [hEval, hD₂_t₁, Derivation.map_one_eq_zero, hD₁_t₁, hD₂_t₁]
      exact zero_ne_one

end TruthMines.EffectiveRidoutSubspaceAndJetReductions
