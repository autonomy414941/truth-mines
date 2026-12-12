import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Labeling-Universal Lemma 5.1 Error Bounds and Lemma 4.4 Query-Retention Obstructions

Extends the pure-kernel analysis of Jan Krajíček's `AC⁰[p]`-Frege pseudo-solution reduction
(`arXiv:2609.35927`, 28 September 2026, §§4–6) from unpruned search trees to **both** the exact
Lemma 5.1 design-sampling model across all leaf labelings and the actual conflict-to-live-variable
trees produced by Lemma 4.4:

1. **Labeling-Universal Actual Error Lower Bound in Krajíček's Lemma 5.1 Model
   (`readOnceColumnTree_actualError_universal_lower_bound`,
   `lemmaFiveOneExpectedError_readOnceColumnTree_ge`,
   `lemmaFiveOneExpectedError_readOnceColumnTree_degreeTwo_ge`)**:
   Formalizes the literal finite restricted design space `PhpFiniteDesign Fq d ρ` (`Des(n, d)^ρ`)
   on `S(n, d)` and proves by conditional matched-fiber double-counting (`ρ(iStar) = jZero`) that
   for **every** leaf labeling `lab : (Fin e → Fq) → PhpVar n` of `readOnceColumnTree`,
   `((n - 2d) / n) * (1 - (2d + 1)(2d) / (n(n - 1))) ≤ E_ρ[Err(ρ)]`, while the Lemma 5.2
   uniform-path Equation (3) bound `card {(ρ, P) // χ(P, ρ) = 1} * n ≤ card Res(n, d) * ((n - 2d) + 2d |Fq|^{2d + 1})`
   holds simultaneously across every leaf labeling `lab`.

2. **Four-Hole Selective Degree-Two Design and Mandatory Query Retention for Lemma 4.4 Trees
   (`selectiveDegreeTwoPhpDesign`, `lemmaFourTree_depth_unprunable_lower_bound`)**:
   Constructs a division-free four-hole single-pair degree-two design `L_sel ∈ Des(n, 2)^ρ` over
   every field `Fq` (avoiding the `C(5, 2) = 10 ≡ 0 (mod 2)` parity cancellation of symmetric
   three-hole designs in characteristic `2`) witnessing `(phpHoleSum Fq j₀, phpHoleSum Fq j₁)`
   as a genuine conflict pair, and proves that **every** search tree `T'` satisfying Krajíček's
   Lemma 4.4 specification must satisfy `n - 3 ≤ |Fq|^e` (cannot delete its `Ω(log n)` queries).

3. **Literal Unpadded Lemma 4.4 Binary-Search Tree and §6 `Ω(1)` Refutation
   (`lemmaFourHoleSumTree`, `lemmaFourHoleSumTree_satisfies_lemmaFour`,
   `lemmaFourHoleSumTree_lemmaFiveOneExpectedError_ge`,
   `lemmaFourHoleSumTree_krajicekEquationThree_upper_bound`)**:
   Constructs the unpadded `(2, 2k + 1)` Lemma 4.4 binary-search tree (`n + 1 ≤ 2^k`) and proves
   that it queries only degree-`≤ 2` polynomials, satisfies Lemma 4.4 unconditionally, has actual
   Lemma 5.1 error at least `(n - 2d) / n`, and collapses to at most `1` surviving path whenever
   `j₀, j₁ ∉ R^ρ`, yielding `Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{-(2k + 1)} + 4d / n = o(1)` for
   `d = o(n)` and refuting §6's `Ω(1)` conjecture on an actual unprunable Lemma 4.4 tree.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPBarriers.LemmaFour

/-! ## Section 1: The Algebraic Pigeonhole System `¬PHP_n` and `V(n, d)` -/

/-- Variable index set `[n + 1] × [n]` of `¬PHP_n` (`Fin (n + 1)` pigeons, `Fin n` holes). -/
abbrev PhpVar (n : ℕ) : Type := Fin (n + 1) × Fin n

/-- Pigeon-collision polynomial `x_{i₁, j} · x_{i₂, j}` (`i₁ ≠ i₂`) from Krajíček §1 (`Q_{i₁, i₂; j}`). -/
noncomputable def phpPigeonCollision (Fq : Type*) [CommRing Fq] {n : ℕ}
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) : MvPolynomial (PhpVar n) Fq :=
  MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)

/-- Hole-collision polynomial `x_{i, j₁} · x_{i, j₂}` (`j₁ ≠ j₂`) from Krajíček §1 (`Q_{i; j₁, j₂}`). -/
noncomputable def phpHoleCollision (Fq : Type*) [CommRing Fq] {n : ℕ}
    (i : Fin (n + 1)) (j₁ j₂ : Fin n) : MvPolynomial (PhpVar n) Fq :=
  MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)

/-- Pigeon-totality polynomial `1 - ∑_j x_{i, j}` from Krajíček §1 (`Q_i`). -/
noncomputable def phpPigeonTotality (Fq : Type*) [CommRing Fq] {n : ℕ}
    (i : Fin (n + 1)) : MvPolynomial (PhpVar n) Fq :=
  1 - ∑ j : Fin n, MvPolynomial.X (i, j)

/-- Boolean axiom `x_{i, j}^2 - x_{i, j}` from Krajíček §1. -/
noncomputable def phpBoolAxiom (Fq : Type*) [CommRing Fq] {n : ℕ}
    (p : PhpVar n) : MvPolynomial (PhpVar n) Fq :=
  MvPolynomial.X p ^ 2 - MvPolynomial.X p

/-- The exact polynomial system `¬PHP_n` over `Fq` (`arXiv:2609.35927`, §1, lines 216–233). -/
def negPhpAxioms (Fq : Type*) [CommRing Fq] (n : ℕ) : Set (MvPolynomial (PhpVar n) Fq) :=
  { f |
    (∃ (i₁ i₂ : Fin (n + 1)) (j : Fin n), i₁ ≠ i₂ ∧ f = phpPigeonCollision Fq i₁ i₂ j) ∨
    (∃ (i : Fin (n + 1)) (j₁ j₂ : Fin n), j₁ ≠ j₂ ∧ f = phpHoleCollision Fq i j₁ j₂) ∨
    (∃ i : Fin (n + 1), f = phpPigeonTotality Fq i) ∨
    (∃ p : PhpVar n, f = phpBoolAxiom Fq p) }

/-- Krajíček's degree-`≤ d` Polynomial Calculus subspace
`V(n, d) = Span{g · f | f ∈ ¬PHP_n ∧ deg(g · f) ≤ d}` (`arXiv:2609.35927`, §4, line 466). -/
noncomputable def phpPcSubspace (Fq : Type*) [CommRing Fq] (n d : ℕ) :
    Submodule Fq (MvPolynomial (PhpVar n) Fq) :=
  Submodule.span Fq
    { q : MvPolynomial (PhpVar n) Fq |
      ∃ f ∈ negPhpAxioms Fq n, ∃ g : MvPolynomial (PhpVar n) Fq,
        (g * f).totalDegree ≤ d ∧ q = g * f }

/-! ## Section 2: Partial Injective Restrictions `Res(n, d)` and Double-Counting Identities -/

/-- Partial injective restriction `ρ : ⊆ Fin (n + 1) → Fin n` leaving exactly `m` holes unmapped
(`|R^ρ| = m`, so `m = 2 * d` models Krajíček's `Res(n, d)` with `n_ρ = 2d`). -/
@[ext]
structure PhpRestriction (n m : ℕ) where
  toFun : Fin (n + 1) → Option (Fin n)
  injective' : ∀ (i₁ i₂ : Fin (n + 1)) (j : Fin n),
    toFun i₁ = some j → toFun i₂ = some j → i₁ = i₂
  card_liveHoles' :
    ((Finset.univ : Finset (Fin n)).filter
      (fun j => ∀ i : Fin (n + 1), toFun i ≠ some j)).card = m

instance instDecidableEqPhpRestriction (n m : ℕ) : DecidableEq (PhpRestriction n m) :=
  fun a b => decidable_of_iff (a.toFun = b.toFun) PhpRestriction.ext_iff.symm

/-- Equivalence between `PhpRestriction n m` and its underlying subtype of partial maps. -/
def phpRestrictionEquivSubtype (n m : ℕ) :
    PhpRestriction n m ≃
      { f : Fin (n + 1) → Option (Fin n) //
        (∀ (i₁ i₂ : Fin (n + 1)) (j : Fin n), f i₁ = some j → f i₂ = some j → i₁ = i₂) ∧
          ((Finset.univ : Finset (Fin n)).filter
            (fun j => ∀ i : Fin (n + 1), f i ≠ some j)).card = m } where
  toFun ρ := ⟨ρ.toFun, ρ.injective', ρ.card_liveHoles'⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv ρ := by cases ρ; rfl
  right_inv s := by cases s; rfl

noncomputable instance instFintypePhpRestriction (n m : ℕ) : Fintype (PhpRestriction n m) := by
  classical
  exact Fintype.ofEquiv _ (phpRestrictionEquivSubtype n m).symm

/-- Unmapped live pigeons `D^ρ = [n + 1] \ dom(ρ)`. -/
def livePigeons {n m : ℕ} (ρ : PhpRestriction n m) : Finset (Fin (n + 1)) :=
  (Finset.univ : Finset (Fin (n + 1))).filter (fun i => ρ.toFun i = none)

/-- Unmapped live holes `R^ρ = [n] \ rng(ρ)`. -/
def liveHoles {n m : ℕ} (ρ : PhpRestriction n m) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun j => ∀ i : Fin (n + 1), ρ.toFun i ≠ some j)

theorem mem_livePigeons_iff {n m : ℕ} (ρ : PhpRestriction n m) (i : Fin (n + 1)) :
    i ∈ livePigeons ρ ↔ ρ.toFun i = none := by
  simp [livePigeons]

theorem mem_liveHoles_iff {n m : ℕ} (ρ : PhpRestriction n m) (j : Fin n) :
    j ∈ liveHoles ρ ↔ ∀ i : Fin (n + 1), ρ.toFun i ≠ some j := by
  simp [liveHoles]

theorem card_liveHoles {n m : ℕ} (ρ : PhpRestriction n m) :
    (liveHoles ρ).card = m :=
  ρ.card_liveHoles'

/-- Canonical partial injection mapping `0, …, n - m - 1` to themselves and leaving `m` live holes. -/
def canonicalPhpRestriction {n m : ℕ} (hmn : m ≤ n) : PhpRestriction n m where
  toFun i := if h : i.1 < n - m then some ⟨i.1, by omega⟩ else none
  injective' := by
    intro i₁ i₂ j h₁ h₂
    split_ifs at h₁ with hi₁
    split_ifs at h₂ with hi₂
    have hj₁ : i₁.1 = j.1 := congrArg Fin.val (Option.some.inj h₁)
    have hj₂ : i₂.1 = j.1 := congrArg Fin.val (Option.some.inj h₂)
    exact Fin.ext (by omega)
  card_liveHoles' := by
    have hEq :
        ((Finset.univ : Finset (Fin n)).filter
          (fun j : Fin n => ∀ i : Fin (n + 1),
            (if h : i.1 < n - m then some (⟨i.1, by omega⟩ : Fin n) else none) ≠ some j)) =
        (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => n - m ≤ j.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hAll
        by_contra hLt
        have hLt' : j.1 < n - m := by omega
        have hHit := hAll ⟨j.1, by omega⟩
        simp [hLt'] at hHit
      · intro hGe i hSome
        split_ifs at hSome with hi
        · have hj : i.1 = j.1 := congrArg Fin.val (Option.some.inj hSome)
          omega
    rw [hEq]
    symm
    conv_lhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
    refine Finset.card_bij (fun (k : Fin m) _ => (⟨n - m + k.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro k₁ _ k₂ _ hEqFin
      have hVal := congrArg Fin.val hEqFin
      exact Fin.ext (by dsimp at hVal; omega)
    · intro j hj
      have hjGe : n - m ≤ j.1 := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1 - (n - m), by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by dsimp; omega)

theorem card_phpRestriction_pos {n m : ℕ} (hmn : m ≤ n) :
    0 < Fintype.card (PhpRestriction n m) :=
  Fintype.card_pos_iff.mpr ⟨canonicalPhpRestriction hmn⟩

/-- Every `ρ : PhpRestriction n m` (`m ≤ n`) maps exactly `n - m` pigeons and leaves `m + 1`
live pigeons (`|D^ρ| = m + 1`). -/
theorem card_mappedPigeons {n m : ℕ} (ρ : PhpRestriction n m) (hmn : m ≤ n) :
    ((Finset.univ : Finset (Fin (n + 1))).filter (fun i => ρ.toFun i ≠ none)).card = n - m := by
  have _ := hmn
  classical
  let mappedPigeons := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => ρ.toFun i ≠ none)
  let mappedHoles := (Finset.univ : Finset (Fin n)).filter
    (fun j => ¬ ∀ i : Fin (n + 1), ρ.toFun i ≠ some j)
  have hHolePart : (liveHoles ρ).card + mappedHoles.card = n := by
    simpa [liveHoles, mappedHoles, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun j : Fin n => ∀ i : Fin (n + 1), ρ.toFun i ≠ some j))
  have hLiveHoles := card_liveHoles ρ
  have hMappedHolesCard : mappedHoles.card = n - m := by omega
  rw [← hMappedHolesCard]
  refine Finset.card_bij
    (fun i hi => (ρ.toFun i).get (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hi).2))
    ?_ ?_ ?_
  · intro i hi
    simp only [mappedHoles, Finset.mem_filter, Finset.mem_univ, true_and]
    push Not
    exact ⟨i, (Option.some_get _).symm⟩
  · intro i₁ hi₁ i₂ hi₂ hEqJ
    have h₁ : ρ.toFun i₁ =
        some ((ρ.toFun i₁).get (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hi₁).2)) :=
      (Option.some_get _).symm
    have h₂ : ρ.toFun i₂ =
        some ((ρ.toFun i₂).get (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hi₂).2)) :=
      (Option.some_get _).symm
    rw [hEqJ] at h₁
    exact ρ.injective' i₁ i₂ _ h₁ h₂
  · intro j hj
    have hEx : ¬ ∀ i : Fin (n + 1), ρ.toFun i ≠ some j := (Finset.mem_filter.mp hj).2
    push Not at hEx
    rcases hEx with ⟨i, hi⟩
    have hNe : ρ.toFun i ≠ none := by rw [hi]; simp
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hNe⟩, ?_⟩
    have hSome : some ((ρ.toFun i).get (Option.isSome_iff_ne_none.mpr hNe)) = some j := by
      rw [Option.some_get, hi]
    exact Option.some.inj hSome

theorem card_livePigeons {n m : ℕ} (ρ : PhpRestriction n m) (hmn : m ≤ n) :
    (livePigeons ρ).card = m + 1 := by
  have hPart : (livePigeons ρ).card +
      ((Finset.univ : Finset (Fin (n + 1))).filter (fun i => ρ.toFun i ≠ none)).card = n + 1 := by
    simpa [livePigeons, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1))))
        (p := fun i : Fin (n + 1) => ρ.toFun i = none))
  have hMap := card_mappedPigeons ρ hmn
  omega

/-- Action of `Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin n)` on `PhpRestriction n m`. -/
def permPhpRestriction {n m : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n))
    (ρ : PhpRestriction n m) : PhpRestriction n m where
  toFun i := (ρ.toFun (σ.symm i)).map τ
  injective' := by
    intro i₁ i₂ j h₁ h₂
    cases hOpt₁ : ρ.toFun (σ.symm i₁) with
    | none => simp [hOpt₁] at h₁
    | some k₁ =>
      cases hOpt₂ : ρ.toFun (σ.symm i₂) with
      | none => simp [hOpt₂] at h₂
      | some k₂ =>
        simp only [hOpt₁, hOpt₂, Option.map_some, Option.some.injEq] at h₁ h₂
        have hk : k₁ = k₂ := τ.injective (h₁.trans h₂.symm)
        rw [hk] at hOpt₁
        exact σ.symm.injective (ρ.injective' _ _ k₂ hOpt₁ hOpt₂)
  card_liveHoles' := by
    have hMap :
        ((Finset.univ : Finset (Fin n)).filter
          (fun j => ∀ i : Fin (n + 1), (ρ.toFun (σ.symm i)).map τ ≠ some j)) =
        (liveHoles ρ).map τ.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply, mem_liveHoles_iff]
      constructor
      · intro hAll
        refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
        intro i' hEq
        have hHit := hAll (σ i')
        simp [hEq] at hHit
      · rintro ⟨k, hk, rfl⟩ i hSome
        cases hOpt : ρ.toFun (σ.symm i) with
        | none => simp [hOpt] at hSome
        | some k' =>
          simp only [hOpt, Option.map_some, Option.some.injEq] at hSome
          have hkEq : k' = k := τ.injective hSome
          rw [hkEq] at hOpt
          exact hk (σ.symm i) hOpt
    rw [hMap, Finset.card_map, card_liveHoles]

/-- `permPhpRestriction σ τ` as a self-equivalence of `PhpRestriction n m`. -/
def permPhpRestrictionEquiv {n m : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)) :
    PhpRestriction n m ≃ PhpRestriction n m where
  toFun := permPhpRestriction σ τ
  invFun := permPhpRestriction σ.symm τ.symm
  left_inv ρ := by
    apply PhpRestriction.ext
    funext i
    simp only [permPhpRestriction, Equiv.symm_symm, Equiv.symm_apply_apply]
    cases ρ.toFun i <;> simp
  right_inv ρ := by
    apply PhpRestriction.ext
    funext i
    simp only [permPhpRestriction, Equiv.symm_symm, Equiv.apply_symm_apply]
    cases ρ.toFun i <;> simp

lemma permPhpRestriction_toFun_apply {n m : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n))
    (ρ : PhpRestriction n m) (i : Fin (n + 1)) (j : Fin n) :
    (permPhpRestriction σ τ ρ).toFun (σ i) = some (τ j) ↔ ρ.toFun i = some j := by
  simp only [permPhpRestriction, Equiv.symm_apply_apply]
  cases ρ.toFun i <;> simp [τ.injective.eq_iff]

lemma mem_livePigeons_permPhpRestriction {n m : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n))
    (ρ : PhpRestriction n m) (i : Fin (n + 1)) :
    σ i ∈ livePigeons (permPhpRestriction σ τ ρ) ↔ i ∈ livePigeons ρ := by
  simp only [mem_livePigeons_iff, permPhpRestriction, Equiv.symm_apply_apply]
  cases ρ.toFun i <;> simp

lemma mem_liveHoles_permPhpRestriction {n m : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n))
    (ρ : PhpRestriction n m) (j : Fin n) :
    τ j ∈ liveHoles (permPhpRestriction σ τ ρ) ↔ j ∈ liveHoles ρ := by
  simp only [mem_liveHoles_iff]
  constructor
  · intro hAll i hEq
    exact hAll (σ i) ((permPhpRestriction_toFun_apply σ τ ρ i j).mpr hEq)
  · intro hAll i' hEq
    have hEq' : (permPhpRestriction σ τ ρ).toFun (σ (σ.symm i')) = some (τ j) := by
      simpa using hEq
    exact hAll (σ.symm i') ((permPhpRestriction_toFun_apply σ τ ρ (σ.symm i') j).mp hEq')

/-- Exact double-counting identity for live variable pairs `(i₀, j₀) ∈ D^ρ × R^ρ`:
`card {ρ | (i₀, j₀) ∈ D^ρ × R^ρ} * ((n + 1) * n) = card (PhpRestriction n m) * ((m + 1) * m)`. -/
theorem card_restrictions_livePair_mul {n m : ℕ} (hmn : m ≤ n) (p₀ : PhpVar n) :
    ((Finset.univ : Finset (PhpRestriction n m)).filter
      (fun ρ => p₀.1 ∈ livePigeons ρ ∧ p₀.2 ∈ liveHoles ρ)).card * ((n + 1) * n) =
      Fintype.card (PhpRestriction n m) * ((m + 1) * m) := by
  classical
  let countAt (p : PhpVar n) : ℕ :=
    ((Finset.univ : Finset (PhpRestriction n m)).filter
      (fun ρ => p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ)).card
  have hConst : ∀ p : PhpVar n, countAt p = countAt p₀ := by
    intro p
    dsimp only [countAt]
    let σ := Equiv.swap p₀.1 p.1
    let τ := Equiv.swap p₀.2 p.2
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨ρ, hρ⟩ =>
          ⟨(permPhpRestrictionEquiv σ τ).symm ρ, by
            have hp := (Finset.mem_filter.mp hρ).2
            have hApply : permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ) = ρ :=
              (permPhpRestrictionEquiv σ τ).apply_symm_apply ρ
            have h₁ : σ p₀.1 ∈ livePigeons (permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ)) := by
              rw [hApply]; simpa [σ] using hp.1
            have h₂ : τ p₀.2 ∈ liveHoles (permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ)) := by
              rw [hApply]; simpa [τ] using hp.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (mem_livePigeons_permPhpRestriction σ τ _ p₀.1).mp h₁,
              (mem_liveHoles_permPhpRestriction σ τ _ p₀.2).mp h₂⟩⟩
        invFun := fun ⟨ρ, hρ⟩ =>
          ⟨permPhpRestrictionEquiv σ τ ρ, by
            have hp₀ := (Finset.mem_filter.mp hρ).2
            have h₁ : p.1 ∈ livePigeons (permPhpRestrictionEquiv σ τ ρ) := by
              change p.1 ∈ livePigeons (permPhpRestriction σ τ ρ)
              have h' := (mem_livePigeons_permPhpRestriction σ τ ρ p₀.1).mpr hp₀.1
              simpa [σ] using h'
            have h₂ : p.2 ∈ liveHoles (permPhpRestrictionEquiv σ τ ρ) := by
              change p.2 ∈ liveHoles (permPhpRestriction σ τ ρ)
              have h' := (mem_liveHoles_permPhpRestriction σ τ ρ p₀.2).mpr hp₀.2
              simpa [τ] using h'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩⟩
        left_inv := fun ⟨ρ, _⟩ => Subtype.ext ((permPhpRestrictionEquiv σ τ).apply_symm_apply ρ)
        right_inv := fun ⟨ρ, _⟩ => Subtype.ext ((permPhpRestrictionEquiv σ τ).symm_apply_apply ρ) }
  have hSumLeft : (∑ p : PhpVar n, countAt p) = countAt p₀ * ((n + 1) * n) := by
    calc
      (∑ p : PhpVar n, countAt p) = ∑ _p : PhpVar n, countAt p₀ :=
        Finset.sum_congr rfl fun p _ => hConst p
      _ = Fintype.card (PhpVar n) * countAt p₀ := by simp
      _ = countAt p₀ * ((n + 1) * n) := by
        simp [PhpVar, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hSumRight : (∑ p : PhpVar n, countAt p) =
      Fintype.card (PhpRestriction n m) * ((m + 1) * m) := by
    dsimp only [countAt]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hPerRho : ∀ ρ : PhpRestriction n m,
        (∑ p : PhpVar n, if p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ then 1 else 0) =
          (m + 1) * m := by
      intro ρ
      rw [← Finset.card_filter]
      have hProd : ((Finset.univ : Finset (PhpVar n)).filter
          (fun p : PhpVar n => p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ)) =
          livePigeons ρ ×ˢ liveHoles ρ := by
        ext ⟨i, j⟩
        simp
      rw [hProd, Finset.card_product, card_livePigeons ρ hmn, card_liveHoles ρ]
    calc
      (∑ ρ : PhpRestriction n m,
          ∑ p : PhpVar n, if p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ then 1 else 0)
        = ∑ _ρ : PhpRestriction n m, ((m + 1) * m) :=
            Finset.sum_congr rfl fun ρ _ => hPerRho ρ
      _ = Fintype.card (PhpRestriction n m) * ((m + 1) * m) := by simp
  exact hSumLeft.symm.trans hSumRight

/-- Exact double-counting identity for a fixed hole `j₀ ∈ R^ρ`:
`card {ρ | j₀ ∈ liveHoles ρ} * n = card (PhpRestriction n m) * m`. -/
theorem card_restrictions_liveHole_mul {n m : ℕ} (j₀ : Fin n) :
    ((Finset.univ : Finset (PhpRestriction n m)).filter
      (fun ρ => j₀ ∈ liveHoles ρ)).card * n =
      Fintype.card (PhpRestriction n m) * m := by
  classical
  let countHole (j : Fin n) : ℕ :=
    ((Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => j ∈ liveHoles ρ)).card
  have hConst : ∀ j : Fin n, countHole j = countHole j₀ := by
    intro j
    dsimp only [countHole]
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.refl _
    let τ := Equiv.swap j₀ j
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨ρ, hρ⟩ =>
          ⟨(permPhpRestrictionEquiv σ τ).symm ρ, by
            have hj := (Finset.mem_filter.mp hρ).2
            have hApply : permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ) = ρ :=
              (permPhpRestrictionEquiv σ τ).apply_symm_apply ρ
            have h₁ : τ j₀ ∈ liveHoles (permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ)) := by
              rw [hApply]; simpa [τ] using hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (mem_liveHoles_permPhpRestriction σ τ _ j₀).mp h₁⟩⟩
        invFun := fun ⟨ρ, hρ⟩ =>
          ⟨permPhpRestrictionEquiv σ τ ρ, by
            have hj₀ := (Finset.mem_filter.mp hρ).2
            have h₁ : j ∈ liveHoles (permPhpRestrictionEquiv σ τ ρ) := by
              change j ∈ liveHoles (permPhpRestriction σ τ ρ)
              have h' := (mem_liveHoles_permPhpRestriction σ τ ρ j₀).mpr hj₀
              simpa [τ] using h'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩
        left_inv := fun ⟨ρ, _⟩ => Subtype.ext ((permPhpRestrictionEquiv σ τ).apply_symm_apply ρ)
        right_inv := fun ⟨ρ, _⟩ => Subtype.ext ((permPhpRestrictionEquiv σ τ).symm_apply_apply ρ) }
  have hSumLeft : (∑ j : Fin n, countHole j) = countHole j₀ * n := by
    calc
      (∑ j : Fin n, countHole j) = ∑ _j : Fin n, countHole j₀ :=
        Finset.sum_congr rfl fun j _ => hConst j
      _ = n * countHole j₀ := by simp [Fintype.card_fin]
      _ = countHole j₀ * n := Nat.mul_comm _ _
  have hSumRight : (∑ j : Fin n, countHole j) = Fintype.card (PhpRestriction n m) * m := by
    dsimp only [countHole]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hPerRho : ∀ ρ : PhpRestriction n m,
        (∑ j : Fin n, if j ∈ liveHoles ρ then 1 else 0) = m := by
      intro ρ
      rw [← Finset.card_filter]
      have hEq : (Finset.univ : Finset (Fin n)).filter (fun j => j ∈ liveHoles ρ) = liveHoles ρ := by
        ext j; simp
      rw [hEq, card_liveHoles]
    calc
      (∑ ρ : PhpRestriction n m, ∑ j : Fin n, if j ∈ liveHoles ρ then 1 else 0)
        = ∑ _ρ : PhpRestriction n m, m := Finset.sum_congr rfl fun ρ _ => hPerRho ρ
      _ = Fintype.card (PhpRestriction n m) * m := by simp
  exact hSumLeft.symm.trans hSumRight

/-- Exact double-counting identity for matched variable pairs `ρ(i₀) = j₀`:
`card {ρ | ρ.toFun i₀ = some j₀} * ((n + 1) * n) = card (PhpRestriction n m) * (n - m)`. -/
theorem card_restrictions_matchedPair_mul {n m : ℕ} (hmn : m ≤ n) (p₀ : PhpVar n) :
    ((Finset.univ : Finset (PhpRestriction n m)).filter
      (fun ρ => ρ.toFun p₀.1 = some p₀.2)).card * ((n + 1) * n) =
      Fintype.card (PhpRestriction n m) * (n - m) := by
  classical
  let countMatch (p : PhpVar n) : ℕ :=
    ((Finset.univ : Finset (PhpRestriction n m)).filter
      (fun ρ => ρ.toFun p.1 = some p.2)).card
  have hConst : ∀ p : PhpVar n, countMatch p = countMatch p₀ := by
    intro p
    dsimp only [countMatch]
    let σ := Equiv.swap p₀.1 p.1
    let τ := Equiv.swap p₀.2 p.2
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨ρ, hρ⟩ =>
          ⟨(permPhpRestrictionEquiv σ τ).symm ρ, by
            have hp := (Finset.mem_filter.mp hρ).2
            have hApply : permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ) = ρ :=
              (permPhpRestrictionEquiv σ τ).apply_symm_apply ρ
            have h₁ : (permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ)).toFun (σ p₀.1) =
                some (τ p₀.2) := by
              rw [hApply]; simpa [σ, τ] using hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (permPhpRestriction_toFun_apply σ τ _ p₀.1 p₀.2).mp h₁⟩⟩
        invFun := fun ⟨ρ, hρ⟩ =>
          ⟨permPhpRestrictionEquiv σ τ ρ, by
            have hp₀ := (Finset.mem_filter.mp hρ).2
            have h₁ : (permPhpRestrictionEquiv σ τ ρ).toFun p.1 = some p.2 := by
              change (permPhpRestriction σ τ ρ).toFun p.1 = some p.2
              have h' := (permPhpRestriction_toFun_apply σ τ ρ p₀.1 p₀.2).mpr hp₀
              simpa [σ, τ] using h'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩
        left_inv := fun ⟨ρ, _⟩ => Subtype.ext ((permPhpRestrictionEquiv σ τ).apply_symm_apply ρ)
        right_inv := fun ⟨ρ, _⟩ => Subtype.ext ((permPhpRestrictionEquiv σ τ).symm_apply_apply ρ) }
  have hSumLeft : (∑ p : PhpVar n, countMatch p) = countMatch p₀ * ((n + 1) * n) := by
    calc
      (∑ p : PhpVar n, countMatch p) = ∑ _p : PhpVar n, countMatch p₀ :=
        Finset.sum_congr rfl fun p _ => hConst p
      _ = Fintype.card (PhpVar n) * countMatch p₀ := by simp
      _ = countMatch p₀ * ((n + 1) * n) := by
        simp [PhpVar, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hSumRight : (∑ p : PhpVar n, countMatch p) =
      Fintype.card (PhpRestriction n m) * (n - m) := by
    dsimp only [countMatch]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hPerRho : ∀ ρ : PhpRestriction n m,
        (∑ p : PhpVar n, if ρ.toFun p.1 = some p.2 then 1 else 0) = n - m := by
      intro ρ
      rw [← Finset.card_filter, ← card_mappedPigeons ρ hmn]
      refine Finset.card_bij
        (fun (p : PhpVar n) _ => p.1) ?_ ?_ ?_
      · intro p hp
        have hSome := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, ?_⟩
        rw [hSome]; simp
      · intro p₁ hp₁ p₂ hp₂ hEq1
        have h₁ := (Finset.mem_filter.mp hp₁).2
        have h₂ := (Finset.mem_filter.mp hp₂).2
        rw [hEq1] at h₁
        have hEq2 : p₁.2 = p₂.2 := Option.some.inj (h₁.symm.trans h₂)
        exact Prod.ext hEq1 hEq2
      · intro i hi
        have hNe := (Finset.mem_filter.mp hi).2
        cases hOpt : ρ.toFun i with
        | none => exact absurd hOpt hNe
        | some j =>
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOpt⟩, rfl⟩
    calc
      (∑ ρ : PhpRestriction n m, ∑ p : PhpVar n, if ρ.toFun p.1 = some p.2 then 1 else 0)
        = ∑ _ρ : PhpRestriction n m, (n - m) := Finset.sum_congr rfl fun ρ _ => hPerRho ρ
      _ = Fintype.card (PhpRestriction n m) * (n - m) := by simp
  exact hSumLeft.symm.trans hSumRight

/-! ## Section 3: Exact Restriction Substitution `g ↦ g^ρ` and Krajíček's Equation (2) -/

/-- Variable substitution `x_{i, j}^ρ` from Krajíček §4 (`arXiv:2609.35927`, lines 509–515):
`1` if `ρ(i) = j`, `X (i, j)` if `(i, j) ∈ D^ρ × R^ρ`, and `0` otherwise. -/
noncomputable def restrictedPhpVar (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (p : PhpVar n) : MvPolynomial (PhpVar n) Fq :=
  if ρ.toFun p.1 = some p.2 then 1
  else if p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ then MvPolynomial.X p
  else 0

/-- Algebra endomorphism `g ↦ g^ρ` on `MvPolynomial (PhpVar n) Fq`. -/
noncomputable def applyPhpRestriction (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) :
    MvPolynomial (PhpVar n) Fq →ₐ[Fq] MvPolynomial (PhpVar n) Fq :=
  MvPolynomial.aeval (restrictedPhpVar Fq ρ)

lemma restrictedPhpVar_eq_zero_iff (Fq : Type*) [CommRing Fq] [Nontrivial Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (p : PhpVar n) :
    restrictedPhpVar Fq ρ p = 0 ↔
      ρ.toFun p.1 ≠ some p.2 ∧ ¬ (p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ) := by
  dsimp only [restrictedPhpVar]
  by_cases hSome : ρ.toFun p.1 = some p.2
  · simp [hSome]
  · by_cases hLive : p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ
    · simp only [hSome, ↓reduceIte, hLive]
      constructor
      · intro hX
        exact absurd hX (MvPolynomial.X_ne_zero p : (MvPolynomial.X p : MvPolynomial (PhpVar n) Fq) ≠ 0)
      · rintro ⟨_, hNot⟩
        exact False.elim (hNot ⟨trivial, trivial⟩)
    · simp [hSome, hLive]


/-- Uniform-depth-`e` `𝔽_q[Var(¬PHP_n)]`-search tree with leaf labels in `PhpVar n = [n + 1] × [n]`
(`arXiv:2609.35927`, §§3, 5). -/
inductive PhpSearchTree (Fq : Type*) [CommRing Fq] (n : ℕ) : ℕ → Type _
  | leaf : PhpVar n → PhpSearchTree Fq n 0
  | query {e : ℕ} : MvPolynomial (PhpVar n) Fq →
      (Fq → PhpSearchTree Fq n e) → PhpSearchTree Fq n (e + 1)

/-- Tail of a path `P : Fin (e + 1) → Fq`. -/
def tailPhpPath {Fq : Type*} {e : ℕ} (P : Fin (e + 1) → Fq) : Fin e → Fq :=
  fun t => P t.succ

@[simp]
lemma tailPhpPath_cons {Fq : Type*} {e : ℕ} (a : Fq) (P : Fin e → Fq) :
    tailPhpPath (Fin.cons a P) = P := by
  funext _
  rfl

/-- Leaf label `lab(P) ∈ [n + 1] × [n]` of path `P` in `T`. -/
def phpTreeLabel {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ}, PhpSearchTree Fq n e → (Fin e → Fq) → PhpVar n
  | 0, .leaf lbl, _ => lbl
  | _ + 1, .query _ child, P => phpTreeLabel (child (P 0)) (tailPhpPath P)

/-- Sequence of polynomials `g_t` queried along path `P` in `T`. -/
noncomputable def phpPathQueries {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ}, PhpSearchTree Fq n e → (Fin e → Fq) → Fin e → MvPolynomial (PhpVar n) Fq
  | 0, .leaf _, _, i => i.elim0
  | _ + 1, .query g child, P, i =>
      Fin.cases g (fun j => phpPathQueries (child (P 0)) (tailPhpPath P) j) i

/-- Path equations `A(P) = {g_t - a_t | t < e}` from Krajíček §5 (`arXiv:2609.35927`, lines 608–611). -/
noncomputable def phpPathEquations {Fq : Type*} [CommRing Fq] {n e : ℕ}
    (T : PhpSearchTree Fq n e) (P : Fin e → Fq) (t : Fin e) : MvPolynomial (PhpVar n) Fq :=
  phpPathQueries T P t - MvPolynomial.C (P t)

/-- Restricted path span `Span(W(P)^ρ) = (V(n, d) ⊔ Span(A(P))).map (g ↦ g^ρ)` from Krajíček §5. -/
noncomputable def phpRestrictedPathSpan {Fq : Type*} [CommRing Fq] {n m e : ℕ}
    (d : ℕ) (ρ : PhpRestriction n m) (T : PhpSearchTree Fq n e) (P : Fin e → Fq) :
    Submodule Fq (MvPolynomial (PhpVar n) Fq) :=
  (phpPcSubspace Fq n d ⊔ Submodule.span Fq (Set.range (phpPathEquations T P))).map
    (applyPhpRestriction Fq ρ).toLinearMap

/-- **Krajíček's Equation (2) Event (`χ(P, ρ) = 1`)** (`arXiv:2609.35927`, §5, Eq. (2)):
holds iff **both** (1) the leaf label errs by lying outside `D^ρ × R^ρ` and (2) the path `P`
survives restriction `ρ` (`1 ∉ Span(W(P)^ρ)`). -/
def krajicekChiEvent {Fq : Type*} [CommRing Fq] {n m e : ℕ}
    (d : ℕ) (T : PhpSearchTree Fq n e) (ρ : PhpRestriction n m) (P : Fin e → Fq) : Prop :=
  ¬ ((phpTreeLabel T P).1 ∈ livePigeons ρ ∧ (phpTreeLabel T P).2 ∈ liveHoles ρ) ∧
    (1 : MvPolynomial (PhpVar n) Fq) ∉ phpRestrictedPathSpan d ρ T P

/-! ## Section 4: Explicit Division-Free All-Characteristic Degree-Two Design on `¬PHP_n^ρ` -/

/-- Degree-one exponent `single p 1`. -/
noncomputable def expSingle {n : ℕ} (p : PhpVar n) : PhpVar n →₀ ℕ :=
  Finsupp.single p 1

/-- Degree-two exponent `single p₁ 1 + single p₂ 1`. -/
noncomputable def expPair {n : ℕ} (p₁ p₂ : PhpVar n) : PhpVar n →₀ ℕ :=
  Finsupp.single p₁ 1 + Finsupp.single p₂ 1

lemma expSingle_ne_zero {n : ℕ} (p : PhpVar n) : expSingle p ≠ 0 := by
  intro h
  have hAt := DFunLike.congr_fun h p
  simp [expSingle] at hAt

lemma expPair_ne_zero {n : ℕ} (p₁ p₂ : PhpVar n) : expPair p₁ p₂ ≠ 0 := by
  intro h
  have hAt := DFunLike.congr_fun h p₁
  by_cases hEq : p₂ = p₁
  · subst hEq; simp [expPair] at hAt
  · simp [expPair, hEq] at hAt

lemma expSingle_eq_iff {n : ℕ} (p q : PhpVar n) :
    expSingle p = expSingle q ↔ p = q := by
  constructor
  · intro h
    by_contra hNe
    have hAt := DFunLike.congr_fun h p
    simp [expSingle, hNe] at hAt
  · rintro rfl; rfl

lemma expPair_ne_expSingle {n : ℕ} (p₁ p₂ q : PhpVar n) :
    expPair p₁ p₂ ≠ expSingle q := by
  intro h
  by_cases h₁₂ : p₁ = p₂
  · subst h₁₂
    have hAt := DFunLike.congr_fun h p₁
    by_cases hq : q = p₁
    · subst hq; simp [expPair, expSingle] at hAt
    · simp [expPair, expSingle, hq] at hAt
  · have hAt₁ := DFunLike.congr_fun h p₁
    have hAt₂ := DFunLike.congr_fun h p₂
    have hq₁ : q = p₁ := by
      by_contra hNe
      simp [expPair, expSingle, h₁₂, hNe] at hAt₁
    have hq₂ : q = p₂ := by
      by_contra hNe
      have h₂₁ : p₂ ≠ p₁ := Ne.symm h₁₂
      simp [expPair, expSingle, h₂₁, hNe] at hAt₂
    exact h₁₂ (hq₁.symm.trans hq₂)

lemma expPair_eq_expPair_iff {n : ℕ} (a b c d : PhpVar n) :
    expPair a b = expPair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hAtA := DFunLike.congr_fun h a
    have hHit : a = c ∨ a = d := by
      by_contra hNeither
      push Not at hNeither
      rcases hNeither with ⟨hac, had⟩
      have hca : c ≠ a := Ne.symm hac
      have hda : d ≠ a := Ne.symm had
      by_cases hab : b = a
      · subst hab; simp [expPair, hca, hda] at hAtA
      · simp [expPair, hab, hca, hda] at hAtA
    rcases hHit with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hSub : expSingle b = expSingle d := add_left_cancel h
      exact (expSingle_eq_iff b d).mp hSub
    · right
      refine ⟨rfl, ?_⟩
      have h' : expSingle a + expSingle b = expSingle a + expSingle c := by
        change Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single a 1 + Finsupp.single c 1
        simpa [expPair, add_comm] using h
      exact (expSingle_eq_iff b c).mp (add_left_cancel h')
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [expPair, add_comm]

lemma X_eq_monomial_expSingle (Fq : Type*) [CommRing Fq] {n : ℕ} (p : PhpVar n) :
    (MvPolynomial.X p : MvPolynomial (PhpVar n) Fq) = MvPolynomial.monomial (expSingle p) 1 :=
  rfl

lemma X_mul_X_eq_monomial_expPair (Fq : Type*) [CommRing Fq] {n : ℕ} (p₁ p₂ : PhpVar n) :
    (MvPolynomial.X p₁ * MvPolynomial.X p₂ : MvPolynomial (PhpVar n) Fq) =
      MvPolynomial.monomial (expPair p₁ p₂) 1 := by
  rw [X_eq_monomial_expSingle, X_eq_monomial_expSingle, MvPolynomial.monomial_mul_monomial, mul_one]
  rfl

/-- **Explicit Three-Hole Division-Free Degree-Two Design `L ∈ Des(n, 2)^ρ`**:
given three distinct live holes `h₀, h₁, h₂ ∈ liveHoles ρ`, assigns `L(1) = 1`,
`L(x_{i, h₀}) = L(x_{i, h₀}^2) = 1` (`i ∈ D^ρ`), and the zero-diagonal `3 × 3` bilinear weights
`+1` on `x_{i₁, h₀} x_{i₂, h₂}` and `x_{i₁, h₁} x_{i₂, h₀}` and `-1` on `x_{i₁, h₁} x_{i₂, h₂}`
for `i₁ < i₂` in `D^ρ`. Valid over every commutative ring `Fq` with zero divisions. -/
noncomputable def explicitDegreeTwoPhpDesign (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (h₀ h₁ h₂ : Fin n) :
    MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq :=
  MvPolynomial.lcoeff Fq 0 +
    (∑ i ∈ livePigeons ρ,
      (MvPolynomial.lcoeff Fq (expSingle (i, h₀)) +
        MvPolynomial.lcoeff Fq (expPair (i, h₀) (i, h₀)))) +
    ∑ i₁ ∈ livePigeons ρ, ∑ i₂ ∈ (livePigeons ρ).filter (fun i => i₁ < i),
      (MvPolynomial.lcoeff Fq (expPair (i₁, h₀) (i₂, h₂)) +
        MvPolynomial.lcoeff Fq (expPair (i₁, h₁) (i₂, h₀)) -
        MvPolynomial.lcoeff Fq (expPair (i₁, h₁) (i₂, h₂)))

theorem explicitDegreeTwoPhpDesign_one (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (h₀ h₁ h₂ : Fin n) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂ 1 = 1 := by
  have hOne : (1 : MvPolynomial (PhpVar n) Fq) = MvPolynomial.monomial 0 1 :=
    MvPolynomial.C_1.symm
  simp only [explicitDegreeTwoPhpDesign, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, MvPolynomial.lcoeff_apply, hOne, MvPolynomial.coeff_monomial]
  have hS1 : (∑ i ∈ livePigeons ρ,
      ((if (0 : PhpVar n →₀ ℕ) = expSingle (i, h₀) then (1 : Fq) else 0) +
        (if (0 : PhpVar n →₀ ℕ) = expPair (i, h₀) (i, h₀) then (1 : Fq) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hNe1 : (0 : PhpVar n →₀ ℕ) ≠ expSingle (i, h₀) := (expSingle_ne_zero _).symm
    have hNe2 : (0 : PhpVar n →₀ ℕ) ≠ expPair (i, h₀) (i, h₀) := (expPair_ne_zero _ _).symm
    simp [hNe1, hNe2]
  have hS2 : (∑ i₁ ∈ livePigeons ρ, ∑ i₂ ∈ (livePigeons ρ).filter (fun i => i₁ < i),
      ((if (0 : PhpVar n →₀ ℕ) = expPair (i₁, h₀) (i₂, h₂) then (1 : Fq) else 0) +
        (if (0 : PhpVar n →₀ ℕ) = expPair (i₁, h₁) (i₂, h₀) then (1 : Fq) else 0) -
        (if (0 : PhpVar n →₀ ℕ) = expPair (i₁, h₁) (i₂, h₂) then (1 : Fq) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ => ?_
    simp [(expPair_ne_zero _ _).symm]
  rw [hS1, hS2]
  simp

theorem explicitDegreeTwoPhpDesign_X (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (h₀ h₁ h₂ : Fin n) (p : PhpVar n) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂ (MvPolynomial.X p) =
      if p.1 ∈ livePigeons ρ ∧ p.2 = h₀ then 1 else 0 := by
  simp only [explicitDegreeTwoPhpDesign, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, MvPolynomial.lcoeff_apply, X_eq_monomial_expSingle,
    MvPolynomial.coeff_monomial]
  have h0 : expSingle p ≠ 0 := expSingle_ne_zero p
  have hS2 : (∑ i₁ ∈ livePigeons ρ, ∑ i₂ ∈ (livePigeons ρ).filter (fun i => i₁ < i),
      ((if expSingle p = expPair (i₁, h₀) (i₂, h₂) then (1 : Fq) else 0) +
        (if expSingle p = expPair (i₁, h₁) (i₂, h₀) then (1 : Fq) else 0) -
        (if expSingle p = expPair (i₁, h₁) (i₂, h₂) then (1 : Fq) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ => ?_
    simp [(expPair_ne_expSingle _ _ p).symm]
  have hS1 : (∑ i ∈ livePigeons ρ,
      ((if expSingle p = expSingle (i, h₀) then (1 : Fq) else 0) +
        (if expSingle p = expPair (i, h₀) (i, h₀) then (1 : Fq) else 0))) =
      if p.1 ∈ livePigeons ρ ∧ p.2 = h₀ then 1 else 0 := by
    have hSimp : ∀ i ∈ livePigeons ρ,
        ((if expSingle p = expSingle (i, h₀) then (1 : Fq) else 0) +
          (if expSingle p = expPair (i, h₀) (i, h₀) then (1 : Fq) else 0)) =
        if p.1 = i ∧ p.2 = h₀ then 1 else 0 := by
      intro i _
      have hNe : expSingle p ≠ expPair (i, h₀) (i, h₀) := (expPair_ne_expSingle _ _ p).symm
      simp only [hNe, ↓reduceIte, add_zero, expSingle_eq_iff, Prod.ext_iff]
    rw [Finset.sum_congr rfl hSimp]
    rcases p with ⟨pi, pj⟩
    by_cases hIn : pi ∈ livePigeons ρ ∧ pj = h₀
    · rcases hIn with ⟨hPi, rfl⟩
      simp only [hPi, and_true, ↓reduceIte]
      rw [Finset.sum_eq_single pi]
      · simp
      · intro i _ hNe; simp [hNe.symm]
      · intro hAbs; exact absurd hPi hAbs
    · simp only [hIn, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hNot : ¬ (pi = i ∧ pj = h₀) := by
        rintro ⟨rfl, rfl⟩; exact hIn ⟨hi, rfl⟩
      simp [hNot]
  rw [hS1, hS2]
  simp [h0]

theorem explicitDegreeTwoPhpDesign_X_sq (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (h₀ h₁ h₂ : Fin n) (p : PhpVar n) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂ (MvPolynomial.X p ^ 2) =
      if p.1 ∈ livePigeons ρ ∧ p.2 = h₀ then 1 else 0 := by
  rw [sq, X_mul_X_eq_monomial_expPair]
  simp only [explicitDegreeTwoPhpDesign, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  have h0 : expPair p p ≠ 0 := expPair_ne_zero p p
  have hS2 : (∑ i₁ ∈ livePigeons ρ, ∑ i₂ ∈ (livePigeons ρ).filter (fun i => i₁ < i),
      ((if expPair p p = expPair (i₁, h₀) (i₂, h₂) then (1 : Fq) else 0) +
        (if expPair p p = expPair (i₁, h₁) (i₂, h₀) then (1 : Fq) else 0) -
        (if expPair p p = expPair (i₁, h₁) (i₂, h₂) then (1 : Fq) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ hi₂ => ?_
    have hLt : i₁ < i₂ := (Finset.mem_filter.mp hi₂).2
    have hNeI : i₁ ≠ i₂ := ne_of_lt hLt
    have hNot : ∀ a b : Fin n, expPair p p ≠ expPair (i₁, a) (i₂, b) := by
      intro a b hEq
      rcases (expPair_eq_expPair_iff p p (i₁, a) (i₂, b)).mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hNeI (congrArg Prod.fst (h1.symm.trans h2))
      · exact hNeI (congrArg Prod.fst (h2.symm.trans h1))
    simp [hNot]
  have hS1 : (∑ i ∈ livePigeons ρ,
      ((if expPair p p = expSingle (i, h₀) then (1 : Fq) else 0) +
        (if expPair p p = expPair (i, h₀) (i, h₀) then (1 : Fq) else 0))) =
      if p.1 ∈ livePigeons ρ ∧ p.2 = h₀ then 1 else 0 := by
    have hSimp : ∀ i ∈ livePigeons ρ,
        ((if expPair p p = expSingle (i, h₀) then (1 : Fq) else 0) +
          (if expPair p p = expPair (i, h₀) (i, h₀) then (1 : Fq) else 0)) =
        if p.1 = i ∧ p.2 = h₀ then 1 else 0 := by
      intro i _
      have hNe : expPair p p ≠ expSingle (i, h₀) := expPair_ne_expSingle p p _
      have hEqIff : expPair p p = expPair (i, h₀) (i, h₀) ↔ p.1 = i ∧ p.2 = h₀ := by
        rw [expPair_eq_expPair_iff]
        simp [Prod.ext_iff]
      simp [hNe, hEqIff]
    rw [Finset.sum_congr rfl hSimp]
    rcases p with ⟨pi, pj⟩
    by_cases hIn : pi ∈ livePigeons ρ ∧ pj = h₀
    · rcases hIn with ⟨hPi, rfl⟩
      simp only [hPi, and_true, ↓reduceIte]
      rw [Finset.sum_eq_single pi]
      · simp
      · intro i _ hNe; simp [hNe.symm]
      · intro hAbs; exact absurd hPi hAbs
    · simp only [hIn, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hNot : ¬ (pi = i ∧ pj = h₀) := by
        rintro ⟨rfl, rfl⟩; exact hIn ⟨hi, rfl⟩
      simp [hNot]
  rw [hS1, hS2]
  simp [h0]

/-- Off-diagonal evaluation of `explicitDegreeTwoPhpDesign` on `X (i₁, j₁) * X (i₂, j₂)`
for `i₁ < i₂`. -/
theorem explicitDegreeTwoPhpDesign_mul_X_of_lt (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (h₀ h₁ h₂ : Fin n)
    {i₁ i₂ : Fin (n + 1)} (hLt : i₁ < i₂) (j₁ j₂ : Fin n) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
        (MvPolynomial.X (i₁, j₁) * MvPolynomial.X (i₂, j₂)) =
      if i₁ ∈ livePigeons ρ ∧ i₂ ∈ livePigeons ρ then
        (if j₁ = h₀ ∧ j₂ = h₂ then 1 else 0) +
        (if j₁ = h₁ ∧ j₂ = h₀ then 1 else 0) -
        (if j₁ = h₁ ∧ j₂ = h₂ then 1 else 0)
      else 0 := by
  rw [X_mul_X_eq_monomial_expPair]
  simp only [explicitDegreeTwoPhpDesign, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  have hNeI : i₁ ≠ i₂ := ne_of_lt hLt
  have h0 : expPair (i₁, j₁) (i₂, j₂) ≠ 0 := expPair_ne_zero _ _
  have hS1 : (∑ i ∈ livePigeons ρ,
      ((if expPair (i₁, j₁) (i₂, j₂) = expSingle (i, h₀) then (1 : Fq) else 0) +
        (if expPair (i₁, j₁) (i₂, j₂) = expPair (i, h₀) (i, h₀) then (1 : Fq) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hNe1 : expPair (i₁, j₁) (i₂, j₂) ≠ expSingle (i, h₀) := expPair_ne_expSingle _ _ _
    have hNe2 : expPair (i₁, j₁) (i₂, j₂) ≠ expPair (i, h₀) (i, h₀) := by
      intro hEq
      rcases (expPair_eq_expPair_iff _ _ _ _).mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hNeI (congrArg Prod.fst (h1.trans h2.symm))
      · exact hNeI (congrArg Prod.fst (h1.trans h2.symm))
    simp [hNe1, hNe2]
  have hPairMatch : ∀ (a₁ a₂ : Fin (n + 1)) (b₁ b₂ : Fin n), a₁ < a₂ →
      (expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, b₁) (a₂, b₂) ↔
        (a₁ = i₁ ∧ a₂ = i₂ ∧ j₁ = b₁ ∧ j₂ = b₂)) := by
    intro a₁ a₂ b₁ b₂ haLt
    rw [expPair_eq_expPair_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩
        rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have h1' := congrArg Prod.fst h1
        have h2' := congrArg Prod.fst h2
        dsimp at h1' h2'
        omega
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
  by_cases hBoth : i₁ ∈ livePigeons ρ ∧ i₂ ∈ livePigeons ρ
  · rcases hBoth with ⟨hi₁, hi₂⟩
    have hS2 : (∑ a₁ ∈ livePigeons ρ, ∑ a₂ ∈ (livePigeons ρ).filter (fun i => a₁ < i),
        ((if expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₀) (a₂, h₂) then (1 : Fq) else 0) +
          (if expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₁) (a₂, h₀) then (1 : Fq) else 0) -
          (if expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₁) (a₂, h₂) then (1 : Fq) else 0))) =
        (if j₁ = h₀ ∧ j₂ = h₂ then 1 else 0) +
        (if j₁ = h₁ ∧ j₂ = h₀ then 1 else 0) -
        (if j₁ = h₁ ∧ j₂ = h₂ then 1 else 0) := by
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single i₂]
        · simp [hPairMatch i₁ i₂ _ _ hLt]
        · intro a₂ ha₂ hNe2
          have haLt : i₁ < a₂ := (Finset.mem_filter.mp ha₂).2
          simp [hPairMatch i₁ a₂ _ _ haLt, hNe2]
        · intro hNotIn
          exact absurd (Finset.mem_filter.mpr ⟨hi₂, hLt⟩) hNotIn
      · intro a₁ _ hNe1
        refine Finset.sum_eq_zero fun a₂ ha₂ => ?_
        have haLt : a₁ < a₂ := (Finset.mem_filter.mp ha₂).2
        simp [hPairMatch a₁ a₂ _ _ haLt, hNe1]
      · intro hAbs; exact absurd hi₁ hAbs
    rw [hS1, hS2]
    simp [h0, hi₁, hi₂]
  · have hS2 : (∑ a₁ ∈ livePigeons ρ, ∑ a₂ ∈ (livePigeons ρ).filter (fun i => a₁ < i),
        ((if expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₀) (a₂, h₂) then (1 : Fq) else 0) +
          (if expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₁) (a₂, h₀) then (1 : Fq) else 0) -
          (if expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₁) (a₂, h₂) then (1 : Fq) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun a₁ ha₁ => Finset.sum_eq_zero fun a₂ ha₂ => ?_
      have ha₂Mem : a₂ ∈ livePigeons ρ := (Finset.mem_filter.mp ha₂).1
      have haLt : a₁ < a₂ := (Finset.mem_filter.mp ha₂).2
      have hNotEq : ¬ (a₁ = i₁ ∧ a₂ = i₂) := by
        rintro ⟨rfl, rfl⟩; exact hBoth ⟨ha₁, ha₂Mem⟩
      have nc1 : ¬ (expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₀) (a₂, h₂)) := by
        rw [hPairMatch a₁ a₂ _ _ haLt]; rintro ⟨h1, h2, _, _⟩; exact hNotEq ⟨h1, h2⟩
      have nc2 : ¬ (expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₁) (a₂, h₀)) := by
        rw [hPairMatch a₁ a₂ _ _ haLt]; rintro ⟨h1, h2, _, _⟩; exact hNotEq ⟨h1, h2⟩
      have nc3 : ¬ (expPair (i₁, j₁) (i₂, j₂) = expPair (a₁, h₁) (a₂, h₂)) := by
        rw [hPairMatch a₁ a₂ _ _ haLt]; rintro ⟨h1, h2, _, _⟩; exact hNotEq ⟨h1, h2⟩
      simp [nc1, nc2, nc3]
    rw [hS1, hS2]
    simp [h0, hBoth]

theorem explicitDegreeTwoPhpDesign_holeCollision (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (h₀ h₁ h₂ : Fin n)
    (i : Fin (n + 1)) {j₁ j₂ : Fin n} (hNeJ : j₁ ≠ j₂) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
        (MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)) = 0 := by
  rw [X_mul_X_eq_monomial_expPair]
  simp only [explicitDegreeTwoPhpDesign, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  have h0 : expPair (i, j₁) (i, j₂) ≠ 0 := expPair_ne_zero _ _
  have hS1 : (∑ a ∈ livePigeons ρ,
      ((if expPair (i, j₁) (i, j₂) = expSingle (a, h₀) then (1 : Fq) else 0) +
        (if expPair (i, j₁) (i, j₂) = expPair (a, h₀) (a, h₀) then (1 : Fq) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hNe1 : expPair (i, j₁) (i, j₂) ≠ expSingle (a, h₀) := expPair_ne_expSingle _ _ _
    have hNe2 : expPair (i, j₁) (i, j₂) ≠ expPair (a, h₀) (a, h₀) := by
      intro hEq
      rcases (expPair_eq_expPair_iff _ _ _ _).mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hNeJ (congrArg Prod.snd (h1.trans h2.symm))
      · exact hNeJ (congrArg Prod.snd (h1.trans h2.symm))
    simp [hNe1, hNe2]
  have hS2 : (∑ a₁ ∈ livePigeons ρ, ∑ a₂ ∈ (livePigeons ρ).filter (fun k => a₁ < k),
      ((if expPair (i, j₁) (i, j₂) = expPair (a₁, h₀) (a₂, h₂) then (1 : Fq) else 0) +
        (if expPair (i, j₁) (i, j₂) = expPair (a₁, h₁) (a₂, h₀) then (1 : Fq) else 0) -
        (if expPair (i, j₁) (i, j₂) = expPair (a₁, h₁) (a₂, h₂) then (1 : Fq) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ ha₂ => ?_
    have haLt : a₁ < a₂ := (Finset.mem_filter.mp ha₂).2
    have hNeA : a₁ ≠ a₂ := ne_of_lt haLt
    have hNot : ∀ b₁ b₂ : Fin n, expPair (i, j₁) (i, j₂) ≠ expPair (a₁, b₁) (a₂, b₂) := by
      intro b₁ b₂ hEq
      rcases (expPair_eq_expPair_iff _ _ _ _).mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hNeA ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
      · exact hNeA ((congrArg Prod.fst h2).symm.trans (congrArg Prod.fst h1))
    simp [hNot]
  rw [hS1, hS2]
  simp [h0]

theorem explicitDegreeTwoPhpDesign_pigeonCollision (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) {h₀ h₁ h₂ : Fin n}
    (h₀₁ : h₀ ≠ h₁) (h₀₂ : h₀ ≠ h₂) (h₁₂ : h₁ ≠ h₂)
    {i₁ i₂ : Fin (n + 1)} (hNeI : i₁ ≠ i₂) (j : Fin n) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
        (MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)) = 0 := by
  rcases lt_or_gt_of_ne hNeI with hLt | hGt
  · rw [explicitDegreeTwoPhpDesign_mul_X_of_lt Fq ρ h₀ h₁ h₂ hLt j j]
    have c1 : ¬ (j = h₀ ∧ j = h₂) := by rintro ⟨rfl, h⟩; exact h₀₂ h
    have c2 : ¬ (j = h₁ ∧ j = h₀) := by rintro ⟨rfl, h⟩; exact h₀₁.symm h
    have c3 : ¬ (j = h₁ ∧ j = h₂) := by rintro ⟨rfl, h⟩; exact h₁₂ h
    simp [c1, c2, c3]
  · rw [mul_comm, explicitDegreeTwoPhpDesign_mul_X_of_lt Fq ρ h₀ h₁ h₂ hGt j j]
    have c1 : ¬ (j = h₀ ∧ j = h₂) := by rintro ⟨rfl, h⟩; exact h₀₂ h
    have c2 : ¬ (j = h₁ ∧ j = h₀) := by rintro ⟨rfl, h⟩; exact h₀₁.symm h
    have c3 : ¬ (j = h₁ ∧ j = h₂) := by rintro ⟨rfl, h⟩; exact h₁₂ h
    simp [c1, c2, c3]

/-- Restriction of each `¬PHP_n` axiom under `applyPhpRestriction Fq ρ`. -/
lemma applyPhpRestriction_pigeonCollision (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) {i₁ i₂ : Fin (n + 1)} (hNe : i₁ ≠ i₂) (j : Fin n) :
    applyPhpRestriction Fq ρ (phpPigeonCollision Fq i₁ i₂ j) =
      if i₁ ∈ livePigeons ρ ∧ i₂ ∈ livePigeons ρ ∧ j ∈ liveHoles ρ then
        MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)
      else 0 := by
  simp only [applyPhpRestriction, phpPigeonCollision, map_mul, MvPolynomial.aeval_X,
    restrictedPhpVar]
  by_cases hS1 : ρ.toFun i₁ = some j
  · have hNotS2 : ρ.toFun i₂ ≠ some j := fun hS2 => hNe (ρ.injective' i₁ i₂ j hS1 hS2)
    have hNotHole : j ∉ liveHoles ρ := by
      rw [mem_liveHoles_iff]; push Not; exact ⟨i₁, hS1⟩
    simp [hS1, hNotS2, hNotHole]
  · by_cases hS2 : ρ.toFun i₂ = some j
    · have hNotHole : j ∉ liveHoles ρ := by
        rw [mem_liveHoles_iff]; push Not; exact ⟨i₂, hS2⟩
      simp [hS1, hS2, hNotHole]
    · by_cases hAll : i₁ ∈ livePigeons ρ ∧ i₂ ∈ livePigeons ρ ∧ j ∈ liveHoles ρ
      · rcases hAll with ⟨h1, h2, h3⟩
        simp [hS1, hS2, h1, h2, h3]
      · simp only [hS1, hS2, ↓reduceIte, hAll]
        by_cases hL1 : i₁ ∈ livePigeons ρ ∧ j ∈ liveHoles ρ
        · have hNotPig2 : i₂ ∉ livePigeons ρ := fun h2 =>
            hAll ⟨hL1.1, h2, hL1.2⟩
          simp [hL1.1, hL1.2, hNotPig2]
        · simp [hL1]

lemma applyPhpRestriction_holeCollision (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (i : Fin (n + 1)) {j₁ j₂ : Fin n} (hNe : j₁ ≠ j₂) :
    applyPhpRestriction Fq ρ (phpHoleCollision Fq i j₁ j₂) =
      if i ∈ livePigeons ρ ∧ j₁ ∈ liveHoles ρ ∧ j₂ ∈ liveHoles ρ then
        MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)
      else 0 := by
  simp only [applyPhpRestriction, phpHoleCollision, map_mul, MvPolynomial.aeval_X,
    restrictedPhpVar]
  by_cases hS1 : ρ.toFun i = some j₁
  · have hNotPig : i ∉ livePigeons ρ := by rw [mem_livePigeons_iff, hS1]; simp
    simp [hS1, hNe, hNotPig]
  · by_cases hS2 : ρ.toFun i = some j₂
    · have hNotPig : i ∉ livePigeons ρ := by rw [mem_livePigeons_iff, hS2]; simp
      simp [hS2, hNe.symm, hNotPig]
    · by_cases hAll : i ∈ livePigeons ρ ∧ j₁ ∈ liveHoles ρ ∧ j₂ ∈ liveHoles ρ
      · rcases hAll with ⟨h1, h2, h3⟩
        simp [hS1, hS2, h1, h2, h3]
      · simp only [hS1, hS2, ↓reduceIte, hAll]
        by_cases hL1 : i ∈ livePigeons ρ ∧ j₁ ∈ liveHoles ρ
        · have hNotHole2 : j₂ ∉ liveHoles ρ := fun h2 =>
            hAll ⟨hL1.1, hL1.2, h2⟩
          simp [hL1.1, hL1.2, hNotHole2]
        · simp [hL1]

lemma applyPhpRestriction_boolAxiom (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (p : PhpVar n) :
    applyPhpRestriction Fq ρ (phpBoolAxiom Fq p) =
      if p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ then phpBoolAxiom Fq p else 0 := by
  simp only [applyPhpRestriction, phpBoolAxiom, map_sub, map_pow, MvPolynomial.aeval_X,
    restrictedPhpVar]
  by_cases hS : ρ.toFun p.1 = some p.2
  · have hNotPig : p.1 ∉ livePigeons ρ := by rw [mem_livePigeons_iff, hS]; simp
    simp [hS, hNotPig]
  · by_cases hL : p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ
    · simp [hS, hL]
    · simp [hS, hL]

lemma applyPhpRestriction_pigeonTotality (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (i : Fin (n + 1)) :
    applyPhpRestriction Fq ρ (phpPigeonTotality Fq i) =
      if i ∈ livePigeons ρ then 1 - ∑ j ∈ liveHoles ρ, MvPolynomial.X (i, j) else 0 := by
  simp only [applyPhpRestriction, phpPigeonTotality, map_sub, map_one, map_sum,
    MvPolynomial.aeval_X, restrictedPhpVar]
  by_cases hPig : i ∈ livePigeons ρ
  · have hNone : ρ.toFun i = none := (mem_livePigeons_iff ρ i).mp hPig
    simp only [hPig, ↓reduceIte, hNone, reduceCtorEq]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp
  · simp only [hPig, ↓reduceIte, false_and]
    have hNeNone : ρ.toFun i ≠ none := by
      rwa [mem_livePigeons_iff] at hPig
    cases hOpt : ρ.toFun i with
    | none => exact absurd hOpt hNeNone
    | some j₀ =>
      have hSum : (∑ x : Fin n, if some j₀ = some x then (1 : MvPolynomial (PhpVar n) Fq) else 0) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hNe; simp [hNe.symm]
        · intro hAbs; exact absurd (Finset.mem_univ j₀) hAbs
      rw [hSum, sub_self]

/-- `explicitDegreeTwoPhpDesign` vanishes on every restricted `¬PHP_n` axiom and on every
`X p' * (phpPigeonTotality Fq i)^ρ`. -/
theorem explicitDegreeTwoPhpDesign_restricted_totality (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) {h₀ h₁ h₂ : Fin n} (hh₀ : h₀ ∈ liveHoles ρ) (i : Fin (n + 1)) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
      (applyPhpRestriction Fq ρ (phpPigeonTotality Fq i)) = 0 := by
  rw [applyPhpRestriction_pigeonTotality]
  by_cases hPig : i ∈ livePigeons ρ
  · simp only [hPig, ↓reduceIte, map_sub, map_sum, explicitDegreeTwoPhpDesign_one,
      explicitDegreeTwoPhpDesign_X, true_and]
    rw [Finset.sum_eq_single h₀]
    · simp
    · intro j _ hNe; simp [hNe]
    · intro hAbs; exact absurd hh₀ hAbs
  · simp [hPig]

theorem explicitDegreeTwoPhpDesign_X_mul_restricted_totality (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) {h₀ h₁ h₂ : Fin n}
    (hh₀ : h₀ ∈ liveHoles ρ) (hh₁ : h₁ ∈ liveHoles ρ) (hh₂ : h₂ ∈ liveHoles ρ)
    (h₀₁ : h₀ ≠ h₁) (h₀₂ : h₀ ≠ h₂) (h₁₂ : h₁ ≠ h₂)
    (p' : PhpVar n) (i : Fin (n + 1)) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
      (applyPhpRestriction Fq ρ (MvPolynomial.X p') *
        applyPhpRestriction Fq ρ (phpPigeonTotality Fq i)) = 0 := by
  rw [applyPhpRestriction_pigeonTotality]
  by_cases hPigI : i ∈ livePigeons ρ
  · simp only [hPigI, ↓reduceIte]
    dsimp only [applyPhpRestriction]
    rw [MvPolynomial.aeval_X]
    dsimp only [restrictedPhpVar]
    by_cases hSome : ρ.toFun p'.1 = some p'.2
    · simp only [hSome, ↓reduceIte, one_mul]
      simpa [applyPhpRestriction_pigeonTotality, hPigI] using
        explicitDegreeTwoPhpDesign_restricted_totality Fq ρ hh₀ i
    · by_cases hLiveP : p'.1 ∈ livePigeons ρ ∧ p'.2 ∈ liveHoles ρ
      · simp only [hSome, ↓reduceIte, hLiveP, and_self, mul_sub, mul_one, Finset.mul_sum,
          map_sub, map_sum]
        rcases p' with ⟨i', j'⟩
        rcases hLiveP with ⟨hPigI', hHoleJ'⟩
        rw [explicitDegreeTwoPhpDesign_X]
        dsimp only
        by_cases hEqI : i' = i
        · subst hEqI
          have hSum : (∑ j ∈ liveHoles ρ,
              explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
                (MvPolynomial.X (i', j') * MvPolynomial.X (i', j))) =
              if i' ∈ livePigeons ρ ∧ j' = h₀ then 1 else 0 := by
            rw [Finset.sum_eq_single j']
            · simpa [sq] using explicitDegreeTwoPhpDesign_X_sq Fq ρ h₀ h₁ h₂ (i', j')
            · intro j _ hNe
              exact explicitDegreeTwoPhpDesign_holeCollision Fq ρ h₀ h₁ h₂ i' (Ne.symm hNe)
            · intro hAbs; exact absurd hHoleJ' hAbs
          rw [hSum, sub_self]
        · rcases lt_or_gt_of_ne hEqI with hLt | hGt
          · have hTerm : ∀ j ∈ liveHoles ρ,
                explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
                  (MvPolynomial.X (i', j') * MvPolynomial.X (i, j)) =
                (if j' = h₀ ∧ j = h₂ then 1 else 0) +
                (if j' = h₁ ∧ j = h₀ then 1 else 0) -
                (if j' = h₁ ∧ j = h₂ then 1 else 0) := by
              intro j _
              by_cases hNeJ : j' = j
              · subst hNeJ
                rw [explicitDegreeTwoPhpDesign_pigeonCollision Fq ρ h₀₁ h₀₂ h₁₂ hEqI j']
                have c1 : ¬ (j' = h₀ ∧ j' = h₂) := by rintro ⟨rfl, h⟩; exact h₀₂ h
                have c2 : ¬ (j' = h₁ ∧ j' = h₀) := by rintro ⟨rfl, h⟩; exact h₀₁.symm h
                have c3 : ¬ (j' = h₁ ∧ j' = h₂) := by rintro ⟨rfl, h⟩; exact h₁₂ h
                simp [c1, c2, c3]
              · rw [explicitDegreeTwoPhpDesign_mul_X_of_lt Fq ρ h₀ h₁ h₂ hLt j' j]
                simp [hPigI', hPigI]
            rw [Finset.sum_congr rfl hTerm]
            by_cases hj₀ : j' = h₀
            · subst hj₀
              simp only [hPigI', true_and, ↓reduceIte, h₀₁, false_and, sub_zero, add_zero]
              rw [Finset.sum_eq_single h₂]
              · simp
              · intro j _ hNe; simp [hNe]
              · intro hAbs; exact absurd hh₂ hAbs
            · simp only [hPigI', hj₀, and_false, ↓reduceIte, false_and, zero_add]
              by_cases hj₁ : j' = h₁
              · subst hj₁
                simp only [true_and, Finset.sum_sub_distrib]
                have hA : (∑ x ∈ liveHoles ρ, if x = h₀ then (1 : Fq) else 0) = 1 := by
                  rw [Finset.sum_eq_single h₀]; · simp
                  · intro j _ hNe; simp [hNe]
                  · intro hAbs; exact absurd hh₀ hAbs
                have hB : (∑ x ∈ liveHoles ρ, if x = h₂ then (1 : Fq) else 0) = 1 := by
                  rw [Finset.sum_eq_single h₂]; · simp
                  · intro j _ hNe; simp [hNe]
                  · intro hAbs; exact absurd hh₂ hAbs
                rw [hA, hB]; ring
              · simp [hj₁]
          · have hTerm : ∀ j ∈ liveHoles ρ,
                explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
                  (MvPolynomial.X (i', j') * MvPolynomial.X (i, j)) =
                (if j = h₀ ∧ j' = h₂ then 1 else 0) +
                (if j = h₁ ∧ j' = h₀ then 1 else 0) -
                (if j = h₁ ∧ j' = h₂ then 1 else 0) := by
              intro j _
              rw [mul_comm]
              by_cases hNeJ : j = j'
              · subst hNeJ
                rw [explicitDegreeTwoPhpDesign_pigeonCollision Fq ρ h₀₁ h₀₂ h₁₂ (Ne.symm hEqI) j]
                have c1 : ¬ (j = h₀ ∧ j = h₂) := by rintro ⟨rfl, h⟩; exact h₀₂ h
                have c2 : ¬ (j = h₁ ∧ j = h₀) := by rintro ⟨rfl, h⟩; exact h₀₁.symm h
                have c3 : ¬ (j = h₁ ∧ j = h₂) := by rintro ⟨rfl, h⟩; exact h₁₂ h
                simp [c1, c2, c3]
              · rw [explicitDegreeTwoPhpDesign_mul_X_of_lt Fq ρ h₀ h₁ h₂ hGt j j']
                simp [hPigI, hPigI']
            rw [Finset.sum_congr rfl hTerm]
            by_cases hj₀ : j' = h₀
            · rw [hj₀]
              have hSumH1 : (∑ x ∈ liveHoles ρ,
                  ((if x = h₀ ∧ h₀ = h₂ then (1 : Fq) else 0) +
                    (if x = h₁ ∧ h₀ = h₀ then 1 else 0) -
                    (if x = h₁ ∧ h₀ = h₂ then 1 else 0))) = 1 := by
                rw [Finset.sum_eq_single h₁]
                · simp [h₀₂]
                · intro j _ hNe; simp [hNe, h₀₂]
                · intro hAbs; exact absurd hh₁ hAbs
              rw [hSumH1]
              simp [hPigI']
            · simp only [hPigI', hj₀, and_false, ↓reduceIte, add_zero]
              by_cases hj₂ : j' = h₂
              · subst hj₂
                simp only [and_true, Finset.sum_sub_distrib]
                have hA : (∑ x ∈ liveHoles ρ, if x = h₀ then (1 : Fq) else 0) = 1 := by
                  rw [Finset.sum_eq_single h₀]; · simp
                  · intro j _ hNe; simp [hNe]
                  · intro hAbs; exact absurd hh₀ hAbs
                have hB : (∑ x ∈ liveHoles ρ, if x = h₁ then (1 : Fq) else 0) = 1 := by
                  rw [Finset.sum_eq_single h₁]; · simp
                  · intro j _ hNe; simp [hNe]
                  · intro hAbs; exact absurd hh₁ hAbs
                rw [hA, hB]; ring
              · simp [hj₂]
      · simp [hSome, hLiveP]
  · simp [hPigI]

/-! ### Exact Syntactic Degree Control on `g * f` (`(g * f).totalDegree ≤ 2`) -/

lemma finsupp_degree_add {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).sum (fun _ k => k) = a.sum (fun _ k => k) + b.sum (fun _ k => k) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma finsupp_degree_single {σ : Type*} (p : σ) (v : ℕ) :
    (Finsupp.single p v).sum (fun _ k => k) = v := by
  simp

lemma coeff_eq_zero_of_totalDegree_lt {Fq σ : Type*} [CommRing Fq]
    (g : MvPolynomial σ Fq) {e : σ →₀ ℕ} (hLt : g.totalDegree < e.sum (fun _ k => k)) :
    g.coeff e = 0 := by
  by_contra hNe
  have hMem : e ∈ g.support := MvPolynomial.mem_support_iff.mpr hNe
  exact not_le_of_gt hLt (MvPolynomial.le_totalDegree hMem)

lemma exists_max_degree_monomial {Fq σ : Type*} [CommRing Fq]
    {g : MvPolynomial σ Fq} (hg : g ≠ 0) :
    ∃ e ∈ g.support, e.sum (fun _ k => k) = g.totalDegree := by
  have hNonempty : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
  rcases Finset.exists_mem_eq_sup g.support hNonempty (fun s : σ →₀ ℕ => s.sum (fun _ k => k)) with
    ⟨e, he, hSup⟩
  rw [MvPolynomial.totalDegree]
  exact ⟨e, he, hSup.symm⟩

lemma totalDegree_eq_zero_of_mul_expPair_le_two {Fq : Type*} [Field Fq] {n : ℕ}
    {g : MvPolynomial (PhpVar n) Fq} (hg : g ≠ 0) (p₁ p₂ : PhpVar n)
    (hDeg : (g * (MvPolynomial.X p₁ * MvPolynomial.X p₂)).totalDegree ≤ 2) :
    g.totalDegree = 0 := by
  rcases exists_max_degree_monomial hg with ⟨e, heMem, heDeg⟩
  rw [X_mul_X_eq_monomial_expPair] at hDeg
  have hCoeff : (g * MvPolynomial.monomial (expPair p₁ p₂) 1).coeff (e + expPair p₁ p₂) =
      g.coeff e := by
    rw [MvPolynomial.coeff_mul_monomial, mul_one]
  have hNe : (g * MvPolynomial.monomial (expPair p₁ p₂) 1).coeff (e + expPair p₁ p₂) ≠ 0 := by
    rw [hCoeff]; exact MvPolynomial.mem_support_iff.mp heMem
  have hLe := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hNe)
  have hPairDeg : (expPair p₁ p₂).sum (fun _ k => k) = 2 := by
    simp [expPair, finsupp_degree_add]
  have hSumDeg : (e + expPair p₁ p₂).sum (fun _ k => k) = g.totalDegree + 2 := by
    rw [finsupp_degree_add, heDeg, hPairDeg]
  omega

lemma php_coeff_sub {Fq σ : Type*} [CommRing Fq]
    (p q : MvPolynomial σ Fq) (e : σ →₀ ℕ) :
    (p - q).coeff e = p.coeff e - q.coeff e :=
  map_sub (MvPolynomial.lcoeff Fq e) p q

lemma totalDegree_eq_zero_of_mul_boolAxiom_le_two {Fq : Type*} [Field Fq] {n : ℕ}
    {g : MvPolynomial (PhpVar n) Fq} (hg : g ≠ 0) (p : PhpVar n)
    (hDeg : (g * phpBoolAxiom Fq p).totalDegree ≤ 2) :
    g.totalDegree = 0 := by
  rcases exists_max_degree_monomial hg with ⟨e, heMem, heDeg⟩
  let target := e + expPair p p
  have hTargetDeg : target.sum (fun _ k => k) = g.totalDegree + 2 := by
    simp [target, expPair, finsupp_degree_add, heDeg]
  have hSubDeg : (g * MvPolynomial.X p).totalDegree ≤ g.totalDegree + 1 := by
    calc
      (g * MvPolynomial.X p).totalDegree ≤ g.totalDegree + (MvPolynomial.X p : MvPolynomial (PhpVar n) Fq).totalDegree :=
        MvPolynomial.totalDegree_mul g _
      _ ≤ g.totalDegree + 1 := by
        rw [MvPolynomial.totalDegree_X]
  have hZeroLow : (g * MvPolynomial.X p).coeff target = 0 :=
    coeff_eq_zero_of_totalDegree_lt _ (e := target) (by omega)
  have hCoeffSq : (g * MvPolynomial.X p ^ 2).coeff target = g.coeff e := by
    rw [sq, X_mul_X_eq_monomial_expPair, MvPolynomial.coeff_mul_monomial, mul_one]
  have hCoeff : (g * phpBoolAxiom Fq p).coeff target = g.coeff e := by
    simp only [phpBoolAxiom, mul_sub, php_coeff_sub, hCoeffSq, hZeroLow, sub_zero]
  have hNe : (g * phpBoolAxiom Fq p).coeff target ≠ 0 := by
    rw [hCoeff]; exact MvPolynomial.mem_support_iff.mp heMem
  have hLe := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hNe)
  omega

lemma totalDegree_le_one_of_mul_pigeonTotality_le_two {Fq : Type*} [Field Fq] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (PhpVar n) Fq} (hg : g ≠ 0) (i : Fin (n + 1))
    (hDeg : (g * phpPigeonTotality Fq i).totalDegree ≤ 2) :
    g.totalDegree ≤ 1 := by
  classical
  rcases exists_max_degree_monomial hg with ⟨e₀, he₀Mem, he₀Deg⟩
  let k := g.totalDegree
  let topSupp := g.support.filter (fun e => e.sum (fun _ v => v) = k)
  have hTopNonempty : topSupp.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨he₀Mem, he₀Deg⟩⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  rcases Finset.exists_max_image topSupp (fun e => e (i, j₀)) hTopNonempty with ⟨e₁, he₁Top, hMax⟩
  have he₁Supp : e₁ ∈ g.support := (Finset.mem_filter.mp he₁Top).1
  have he₁Deg : e₁.sum (fun _ v => v) = k := (Finset.mem_filter.mp he₁Top).2
  let target := e₁ + expSingle (i, j₀)
  have hTargetDeg : target.sum (fun _ v => v) = k + 1 := by
    simp [target, expSingle, finsupp_degree_add, he₁Deg]
  have hCoeffG : g.coeff target = 0 :=
    coeff_eq_zero_of_totalDegree_lt g (e := target) (by dsimp [k] at hTargetDeg; omega)
  have hOtherZero : ∀ j : Fin n, j ≠ j₀ →
      (g * MvPolynomial.X (i, j)).coeff target = 0 := by
    intro j hNeJ
    rw [X_eq_monomial_expSingle, MvPolynomial.coeff_mul_monomial']
    split_ifs with hLeExp
    · by_contra hCoeffNe
      let a := target - expSingle (i, j)
      have haEq : a + expSingle (i, j) = target := tsub_add_cancel_of_le hLeExp
      have haSupp : a ∈ g.support := MvPolynomial.mem_support_iff.mpr (by simpa [a] using hCoeffNe)
      have haDegSum := congrArg (fun x : PhpVar n →₀ ℕ => x.sum (fun _ v => v)) haEq
      simp only [finsupp_degree_add, expSingle, finsupp_degree_single, hTargetDeg] at haDegSum
      have haTop : a ∈ topSupp := Finset.mem_filter.mpr ⟨haSupp, by omega⟩
      have haLe := hMax a haTop
      have hEval := DFunLike.congr_fun haEq (i, j₀)
      have hPairNe : (i, j) ≠ (i, j₀) := fun hEqP => hNeJ (Prod.ext_iff.mp hEqP).2
      simp only [target, expSingle, Finsupp.add_apply, Finsupp.single_apply, hPairNe,
        ↓reduceIte, add_zero] at hEval
      omega
    · rfl
  have hSelf : (g * MvPolynomial.X (i, j₀)).coeff target = g.coeff e₁ := by
    rw [X_eq_monomial_expSingle, MvPolynomial.coeff_mul_monomial, mul_one]
  have hCoeff : (g * phpPigeonTotality Fq i).coeff target = - g.coeff e₁ := by
    simp only [phpPigeonTotality, mul_sub, mul_one, Finset.mul_sum, php_coeff_sub,
      MvPolynomial.coeff_sum, hCoeffG, zero_sub, neg_inj]
    rw [Finset.sum_eq_single j₀]
    · exact hSelf
    · intro j _ hNeJ; exact hOtherZero j hNeJ
    · intro hAbs; exact absurd (Finset.mem_univ j₀) hAbs
  have hNe : (g * phpPigeonTotality Fq i).coeff target ≠ 0 := by
    rw [hCoeff, neg_ne_zero]; exact MvPolynomial.mem_support_iff.mp he₁Supp
  have hLe := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hNe)
  omega

lemma monomial_eq_one_or_X_of_degree_le_one {n : ℕ}
    {e : PhpVar n →₀ ℕ} (hDeg : e.sum (fun _ v => v) ≤ 1) :
    e = 0 ∨ ∃ p : PhpVar n, e = expSingle p := by
  classical
  by_cases hZero : e = 0
  · exact Or.inl hZero
  · right
    have hSuppNonempty : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr hZero
    rcases hSuppNonempty with ⟨p, hp⟩
    have hpPos : 1 ≤ e p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    refine ⟨p, ?_⟩
    ext q
    by_cases hqp : q = p
    · subst hqp
      have hpLe : e q ≤ e.sum (fun _ v => v) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
      have hpEq : e q = 1 := by omega
      simp [expSingle, hpEq]
    · have hNePQ : p ≠ q := Ne.symm hqp
      simp only [expSingle, Finsupp.single_apply, hNePQ, ↓reduceIte]
      by_contra hqNe
      have hqMem : q ∈ e.support := Finsupp.mem_support_iff.mpr hqNe
      have hqPos : 1 ≤ e q := Nat.one_le_iff_ne_zero.mpr hqNe
      have hPairSub : ({p, q} : Finset (PhpVar n)) ⊆ e.support := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hp
        · rw [Finset.mem_singleton.mp hx']; exact hqMem
      have hTwo : 2 ≤ e p + e q := by omega
      have hLeSum : e p + e q ≤ e.sum (fun _ v => v) := by
        calc
          e p + e q = ∑ x ∈ ({p, q} : Finset (PhpVar n)), e x := (Finset.sum_pair (Ne.symm hqp)).symm
          _ ≤ ∑ x ∈ e.support, e x :=
            Finset.sum_le_sum_of_subset_of_nonneg hPairSub (fun _ _ _ => Nat.zero_le _)
          _ = e.sum (fun _ v => v) := rfl
      omega

lemma exists_three_distinct_liveHoles {n m : ℕ} (hm : 3 ≤ m) (ρ : PhpRestriction n m) :
    ∃ h₀ h₁ h₂ : Fin n,
      h₀ ∈ liveHoles ρ ∧ h₁ ∈ liveHoles ρ ∧ h₂ ∈ liveHoles ρ ∧
        h₀ ≠ h₁ ∧ h₀ ≠ h₂ ∧ h₁ ≠ h₂ := by
  classical
  have hCard0 : 0 < (liveHoles ρ).card := by rw [card_liveHoles]; omega
  rcases Finset.card_pos.mp hCard0 with ⟨h₀, hh₀⟩
  let s₁ := (liveHoles ρ).erase h₀
  have hCard1 : 0 < s₁.card := by
    rw [Finset.card_erase_of_mem hh₀, card_liveHoles]; omega
  rcases Finset.card_pos.mp hCard1 with ⟨h₁, hh₁Mem⟩
  have hh₁ : h₁ ∈ liveHoles ρ := Finset.mem_of_mem_erase hh₁Mem
  have h₀₁ : h₀ ≠ h₁ := (Finset.ne_of_mem_erase hh₁Mem).symm
  let s₂ := s₁.erase h₁
  have hCard2 : 0 < s₂.card := by
    rw [Finset.card_erase_of_mem hh₁Mem, Finset.card_erase_of_mem hh₀, card_liveHoles]; omega
  rcases Finset.card_pos.mp hCard2 with ⟨h₂, hh₂Mem⟩
  have hh₂InS₁ : h₂ ∈ s₁ := Finset.mem_of_mem_erase hh₂Mem
  have hh₂ : h₂ ∈ liveHoles ρ := Finset.mem_of_mem_erase hh₂InS₁
  have h₁₂ : h₁ ≠ h₂ := (Finset.ne_of_mem_erase hh₂Mem).symm
  have h₀₂ : h₀ ≠ h₂ := (Finset.ne_of_mem_erase hh₂InS₁).symm
  exact ⟨h₀, h₁, h₂, hh₀, hh₁, hh₂, h₀₁, h₀₂, h₁₂⟩

/-- `explicitDegreeTwoPhpDesign` vanishes identically on the entire restricted degree-`≤ 2`
Polynomial Calculus subspace `V(n, 2)^ρ`. -/
theorem explicitDegreeTwoPhpDesign_vanishes_on_restrictedPc {Fq : Type*} [Field Fq] {n m : ℕ}
    (hn : 1 ≤ n) (ρ : PhpRestriction n m) {h₀ h₁ h₂ : Fin n}
    (hh₀ : h₀ ∈ liveHoles ρ) (hh₁ : h₁ ∈ liveHoles ρ) (hh₂ : h₂ ∈ liveHoles ρ)
    (h₀₁ : h₀ ≠ h₁) (h₀₂ : h₀ ≠ h₂) (h₁₂ : h₁ ≠ h₂)
    {v : MvPolynomial (PhpVar n) Fq}
    (hv : v ∈ (phpPcSubspace Fq n 2).map (applyPhpRestriction Fq ρ).toLinearMap) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂ v = 0 := by
  classical
  let L := explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
  rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
  change (L.comp (applyPhpRestriction Fq ρ).toLinearMap) u = 0
  rw [← LinearMap.mem_ker]
  have hSpanLe : phpPcSubspace Fq n 2 ≤
      LinearMap.ker (L.comp (applyPhpRestriction Fq ρ).toLinearMap) := by
    refine Submodule.span_le.mpr ?_
    rintro q ⟨f, hf, g, hDeg, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
    change L (applyPhpRestriction Fq ρ (g * f)) = 0
    have hApplyCSmul : ∀ (c : Fq) (x : MvPolynomial (PhpVar n) Fq),
        applyPhpRestriction Fq ρ (MvPolynomial.C c) * x = c • x := by
      intro c x
      rw [show applyPhpRestriction Fq ρ (MvPolynomial.C c) = algebraMap Fq _ c from
        MvPolynomial.aeval_C (restrictedPhpVar Fq ρ) c, ← Algebra.smul_def]
    by_cases hg : g = 0
    · subst hg; simp
    · rcases hf with (⟨i₁, i₂, j, hNe, rfl⟩ | ⟨i, j₁, j₂, hNe, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩)
      · have hDegG : g.totalDegree = 0 :=
          totalDegree_eq_zero_of_mul_expPair_le_two hg (i₁, j) (i₂, j) hDeg
        rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum, map_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        have heDeg : e.sum (fun _ v => v) = 0 := by
          have hLe := MvPolynomial.le_totalDegree he; omega
        rcases monomial_eq_one_or_X_of_degree_le_one (by omega : e.sum (fun _ v => v) ≤ 1) with rfl | ⟨p', rfl⟩
        · rw [MvPolynomial.monomial_zero', map_mul, hApplyCSmul, map_smul,
            applyPhpRestriction_pigeonCollision Fq ρ hNe j]
          split_ifs
          · simp [L, explicitDegreeTwoPhpDesign_pigeonCollision Fq ρ h₀₁ h₀₂ h₁₂ hNe j]
          · simp
        · simp [expSingle] at heDeg
      · have hDegG : g.totalDegree = 0 :=
          totalDegree_eq_zero_of_mul_expPair_le_two hg (i, j₁) (i, j₂) hDeg
        rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum, map_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        have heDeg : e.sum (fun _ v => v) = 0 := by
          have hLe := MvPolynomial.le_totalDegree he; omega
        rcases monomial_eq_one_or_X_of_degree_le_one (by omega : e.sum (fun _ v => v) ≤ 1) with rfl | ⟨p', rfl⟩
        · rw [MvPolynomial.monomial_zero', map_mul, hApplyCSmul, map_smul,
            applyPhpRestriction_holeCollision Fq ρ i hNe]
          split_ifs
          · simp [L, explicitDegreeTwoPhpDesign_holeCollision Fq ρ h₀ h₁ h₂ i hNe]
          · simp
        · simp [expSingle] at heDeg
      · have hDegG : g.totalDegree ≤ 1 :=
          totalDegree_le_one_of_mul_pigeonTotality_le_two hn hg i hDeg
        rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum, map_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        have heDeg : e.sum (fun _ v => v) ≤ 1 := le_trans (MvPolynomial.le_totalDegree he) hDegG
        rcases monomial_eq_one_or_X_of_degree_le_one heDeg with rfl | ⟨p', rfl⟩
        · rw [MvPolynomial.monomial_zero', map_mul, hApplyCSmul, map_smul]
          simp [L, explicitDegreeTwoPhpDesign_restricted_totality Fq ρ hh₀ i]
        · have hMon : MvPolynomial.monomial (expSingle p') (g.coeff (expSingle p')) =
              MvPolynomial.C (g.coeff (expSingle p')) * MvPolynomial.X p' := by
            rw [X_eq_monomial_expSingle, MvPolynomial.C_mul_monomial, mul_one]
          rw [hMon, mul_assoc, map_mul, hApplyCSmul, map_smul, map_mul]
          change g.coeff (expSingle p') •
            L (applyPhpRestriction Fq ρ (MvPolynomial.X p') *
              applyPhpRestriction Fq ρ (phpPigeonTotality Fq i)) = 0
          rw [explicitDegreeTwoPhpDesign_X_mul_restricted_totality Fq ρ hh₀ hh₁ hh₂ h₀₁ h₀₂ h₁₂ p' i,
            smul_zero]
      · have hDegG : g.totalDegree = 0 :=
          totalDegree_eq_zero_of_mul_boolAxiom_le_two hg p hDeg
        rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum, map_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        have heDeg : e.sum (fun _ v => v) = 0 := by
          have hLe := MvPolynomial.le_totalDegree he; omega
        rcases monomial_eq_one_or_X_of_degree_le_one (by omega : e.sum (fun _ v => v) ≤ 1) with rfl | ⟨p', rfl⟩
        · rw [MvPolynomial.monomial_zero', map_mul, hApplyCSmul, map_smul,
            applyPhpRestriction_boolAxiom Fq ρ p]
          split_ifs
          · simp [L, phpBoolAxiom, map_sub, explicitDegreeTwoPhpDesign_X_sq,
              explicitDegreeTwoPhpDesign_X]
          · simp
        · simp [expSingle] at heDeg
  exact hSpanLe hu

/-- **All-Characteristic Non-Refutability of Restricted `¬PHP_n` at Degree Two**:
for every field `Fq`, `1 ≤ n`, `3 ≤ m`, and `ρ : PhpRestriction n m`, `1 ∉ V(n, 2)^ρ`. -/
theorem one_not_mem_restrictedPhpPcSubspace_degreeTwo {Fq : Type*} [Field Fq] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 3 ≤ m) (ρ : PhpRestriction n m) :
    (1 : MvPolynomial (PhpVar n) Fq) ∉
      (phpPcSubspace Fq n 2).map (applyPhpRestriction Fq ρ).toLinearMap := by
  rcases exists_three_distinct_liveHoles hm ρ with ⟨h₀, h₁, h₂, hh₀, hh₁, hh₂, h₀₁, h₀₂, h₁₂⟩
  intro hMem
  have hZero := explicitDegreeTwoPhpDesign_vanishes_on_restrictedPc hn ρ
    hh₀ hh₁ hh₂ h₀₁ h₀₂ h₁₂ hMem
  rw [explicitDegreeTwoPhpDesign_one] at hZero
  exact one_ne_zero hZero


/-! ### Read-Once Column Variable Search Tree and Refined Equation (3) Upper Bound -/

/-- Oblivious uniform-depth-`e` `¬PHP_n` search tree querying `queries t` at depth `t` and labeling
leaf `P : Fin e → Fq` by `lab P`. -/
noncomputable def obliviousPhpTree {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ}, (Fin e → MvPolynomial (PhpVar n) Fq) → ((Fin e → Fq) → PhpVar n) →
      PhpSearchTree Fq n e
  | 0, _, lab => .leaf (lab fun i => i.elim0)
  | _ + 1, queries, lab =>
      .query (queries 0) (fun a =>
        obliviousPhpTree (fun t => queries t.succ) (fun tail => lab (Fin.cons a tail)))

lemma phpTreeLabel_obliviousPhpTree {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ} (queries : Fin e → MvPolynomial (PhpVar n) Fq)
      (lab : (Fin e → Fq) → PhpVar n) (P : Fin e → Fq),
      phpTreeLabel (obliviousPhpTree queries lab) P = lab P
  | 0, _, lab, P => by
      dsimp only [obliviousPhpTree, phpTreeLabel]
      congr 1; funext i; exact i.elim0
  | _ + 1, queries, lab, P => by
      simp only [obliviousPhpTree, phpTreeLabel]
      rw [phpTreeLabel_obliviousPhpTree]
      congr 1
      ext i
      refine Fin.cases rfl (fun _ => rfl) i

lemma phpPathQueries_obliviousPhpTree {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ} (queries : Fin e → MvPolynomial (PhpVar n) Fq)
      (lab : (Fin e → Fq) → PhpVar n) (P : Fin e → Fq) (t : Fin e),
      phpPathQueries (obliviousPhpTree queries lab) P t = queries t
  | 0, _, _, _, t => t.elim0
  | _ + 1, queries, lab, P, t => by
      refine Fin.cases rfl (fun j => ?_) t
      simpa [obliviousPhpTree, phpPathQueries] using
        phpPathQueries_obliviousPhpTree (fun s => queries s.succ)
          (fun tail => lab (Fin.cons (P 0) tail)) (tailPhpPath P) j

/-- **Read-Once Column Variable Search Tree**: queries the `e` pairwise distinct variables
`X (0, j₀), X (1, j₀), …, X (e - 1, j₀)` (`e ≤ n + 1`) along every path with leaf labels `lab`. -/
noncomputable def readOnceColumnTree (Fq : Type*) [CommRing Fq] {n e : ℕ}
    (he : e ≤ n + 1) (j₀ : Fin n) (lab : (Fin e → Fq) → PhpVar n) :
    PhpSearchTree Fq n e :=
  obliviousPhpTree (fun t : Fin e => MvPolynomial.X ((⟨t.1, by omega⟩ : Fin (n + 1)), j₀)) lab

/-- Every path in `readOnceColumnTree` queries `e` pairwise distinct variables (strictly read-once). -/
theorem readOnceColumnTree_queries_injective (Fq : Type*) [CommRing Fq] [Nontrivial Fq] {n e : ℕ}
    (he : e ≤ n + 1) (j₀ : Fin n) (lab : (Fin e → Fq) → PhpVar n) (P : Fin e → Fq) :
    Function.Injective (phpPathQueries (readOnceColumnTree Fq he j₀ lab) P) := by
  intro t₁ t₂ hEq
  simp only [readOnceColumnTree, phpPathQueries_obliviousPhpTree] at hEq
  have hPair : ((⟨t₁.1, by omega⟩ : Fin (n + 1)), j₀) = (⟨t₂.1, by omega⟩, j₀) :=
    MvPolynomial.X_injective hEq
  exact Fin.ext (congrArg (fun p : PhpVar n => p.1.1) hPair)

/-- Collapsed scalar value `0` or `1` of a variable `p ∉ D^ρ × R^ρ` under `ρ`. -/
def collapsedPhpScalar (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (p : PhpVar n) : Fq :=
  if ρ.toFun p.1 = some p.2 then 1 else 0

lemma restrictedPhpVar_eq_C_of_not_live (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) {p : PhpVar n}
    (hNotLive : ¬ (p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ)) :
    restrictedPhpVar Fq ρ p = MvPolynomial.C (collapsedPhpScalar Fq ρ p) := by
  dsimp only [restrictedPhpVar, collapsedPhpScalar]
  by_cases hSome : ρ.toFun p.1 = some p.2
  · simp [hSome]
  · simp [hSome, hNotLive]

lemma readOnceColumnTree_survivingPath_eq_collapsed {Fq : Type*} [Field Fq] {n m e : ℕ}
    (d : ℕ) (he : e ≤ n + 1) (j₀ : Fin n) (lab : (Fin e → Fq) → PhpVar n)
    (ρ : PhpRestriction n m) (P : Fin e → Fq)
    (hSurv : (1 : MvPolynomial (PhpVar n) Fq) ∉
      phpRestrictedPathSpan d ρ (readOnceColumnTree Fq he j₀ lab) P)
    (t : Fin e)
    (hNotLive : ¬ ((⟨t.1, by omega⟩ : Fin (n + 1)) ∈ livePigeons ρ ∧ j₀ ∈ liveHoles ρ)) :
    P t = collapsedPhpScalar Fq ρ (⟨t.1, by omega⟩, j₀) := by
  by_contra hNe
  let c : Fq := collapsedPhpScalar Fq ρ (⟨t.1, by omega⟩, j₀) - P t
  have hcNe : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hNe)
  have hMemEq : phpPathEquations (readOnceColumnTree Fq he j₀ lab) P t ∈
      phpPcSubspace Fq n d ⊔
        Submodule.span Fq (Set.range (phpPathEquations (readOnceColumnTree Fq he j₀ lab) P)) :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩)
  have hMapMem : applyPhpRestriction Fq ρ
      (phpPathEquations (readOnceColumnTree Fq he j₀ lab) P t) ∈
      phpRestrictedPathSpan d ρ (readOnceColumnTree Fq he j₀ lab) P :=
    Submodule.mem_map_of_mem hMemEq
  have hEvalC : applyPhpRestriction Fq ρ
      (phpPathEquations (readOnceColumnTree Fq he j₀ lab) P t) = MvPolynomial.C c := by
    dsimp only [phpPathEquations, readOnceColumnTree]
    rw [phpPathQueries_obliviousPhpTree, map_sub]
    dsimp only [applyPhpRestriction]
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      restrictedPhpVar_eq_C_of_not_live Fq ρ (p := (⟨t.1, by omega⟩, j₀)) hNotLive, ← map_sub]
  rw [hEvalC] at hMapMem
  have hOneMem := Submodule.smul_mem _ (c⁻¹) hMapMem
  have hScale : c⁻¹ • (MvPolynomial.C c : MvPolynomial (PhpVar n) Fq) = 1 := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul, inv_mul_cancel₀ hcNe, map_one]
  rw [hScale] at hOneMem
  exact hSurv hOneMem

lemma card_chiPaths_readOnceColumnTree_le_one_of_not_liveHole {Fq : Type*} [Field Fq] [Fintype Fq]
    {n m e : ℕ} (d : ℕ) (he : e ≤ n + 1) (j₀ : Fin n) (lab : (Fin e → Fq) → PhpVar n)
    (ρ : PhpRestriction n m) (hNotHole : j₀ ∉ liveHoles ρ)
    [DecidablePred (fun P : Fin e → Fq =>
      krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) ρ P)] :
    ((Finset.univ : Finset (Fin e → Fq)).filter
      (fun P => krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) ρ P)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun P₁ h₁ P₂ h₂ => ?_
  funext t
  have hNotLive : ¬ ((⟨t.1, by omega⟩ : Fin (n + 1)) ∈ livePigeons ρ ∧ j₀ ∈ liveHoles ρ) :=
    fun h => hNotHole h.2
  have hEq1 := readOnceColumnTree_survivingPath_eq_collapsed d he j₀ lab ρ P₁
    (Finset.mem_filter.mp h₁).2.2 t hNotLive
  have hEq2 := readOnceColumnTree_survivingPath_eq_collapsed d he j₀ lab ρ P₂
    (Finset.mem_filter.mp h₂).2.2 t hNotLive
  exact hEq1.trans hEq2.symm

lemma card_chiPaths_readOnceColumnTree_le_pow {Fq : Type*} [Field Fq] [Fintype Fq]
    {n m e : ℕ} (hmn : m ≤ n) (d : ℕ) (he : e ≤ n + 1) (j₀ : Fin n)
    (lab : (Fin e → Fq) → PhpVar n) (ρ : PhpRestriction n m)
    [DecidablePred (fun P : Fin e → Fq =>
      krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) ρ P)] :
    ((Finset.univ : Finset (Fin e → Fq)).filter
      (fun P => krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) ρ P)).card ≤
      (Fintype.card Fq) ^ (m + 1) := by
  classical
  let liveSteps := (Finset.univ : Finset (Fin e)).filter
    (fun t : Fin e => (⟨t.1, by omega⟩ : Fin (n + 1)) ∈ livePigeons ρ)
  have hStepsLe : liveSteps.card ≤ m + 1 := by
    rw [← card_livePigeons ρ hmn]
    refine Finset.card_le_card_of_injOn (fun t : Fin e => (⟨t.1, by omega⟩ : Fin (n + 1)))
      (fun t ht => (Finset.mem_filter.mp ht).2) ?_
    intro t₁ _ t₂ _ hEq
    dsimp only at hEq
    exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) hEq)
  let chiSet := (Finset.univ : Finset (Fin e → Fq)).filter
    (fun P => krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) ρ P)
  have hInj : Function.Injective (fun (P : { x : Fin e → Fq // x ∈ chiSet }) =>
      (fun s : { t : Fin e // t ∈ liveSteps } => P.1 s.1)) := by
    intro P₁ P₂ hEq
    apply Subtype.ext
    funext t
    by_cases ht : t ∈ liveSteps
    · exact congrFun hEq ⟨t, ht⟩
    · have hNotPig : (⟨t.1, by omega⟩ : Fin (n + 1)) ∉ livePigeons ρ := by
        simpa [liveSteps] using ht
      have hNotLive : ¬ ((⟨t.1, by omega⟩ : Fin (n + 1)) ∈ livePigeons ρ ∧ j₀ ∈ liveHoles ρ) :=
        fun h => hNotPig h.1
      have h1 := readOnceColumnTree_survivingPath_eq_collapsed d he j₀ lab ρ P₁.1
        (Finset.mem_filter.mp P₁.2).2.2 t hNotLive
      have h2 := readOnceColumnTree_survivingPath_eq_collapsed d he j₀ lab ρ P₂.1
        (Finset.mem_filter.mp P₂.2).2.2 t hNotLive
      exact h1.trans h2.symm
  calc
    chiSet.card = Fintype.card { x : Fin e → Fq // x ∈ chiSet } := (Fintype.card_coe chiSet).symm
    _ ≤ Fintype.card ({ t : Fin e // t ∈ liveSteps } → Fq) :=
        Fintype.card_le_of_injective _ hInj
    _ = (Fintype.card Fq) ^ liveSteps.card := by
        rw [Fintype.card_fun, Fintype.card_coe]
    _ ≤ (Fintype.card Fq) ^ (m + 1) :=
        Nat.pow_le_pow_right Fintype.card_pos hStepsLe

/-- **Read-Once Distinct-Variable Uniform Upper-Bound Obstruction to Krajíček's Equation (3)**:
for **every** finite field `Fq`, degree `d`, live-hole count `m ≤ n` (`m = 2 * d`), depth
`e ≤ n + 1`, hole `j₀`, and **every** leaf labeling `lab`,
`card {(ρ, P) // χ(P, ρ) = 1} ≤ card (PhpRestriction n m) * |Fq|^{m + 1}`
(hence `Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{-(e - (2d + 1))}` at `m = 2d`). -/
theorem readOnceColumnTree_krajicekEquationThree_uniform_upper_bound
    {Fq : Type*} [Field Fq] [Fintype Fq] {n m e : ℕ}
    (hmn : m ≤ n) (d : ℕ) (he : e ≤ n + 1) (j₀ : Fin n) (lab : (Fin e → Fq) → PhpVar n)
    [DecidablePred (fun x : PhpRestriction n m × (Fin e → Fq) =>
      krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) x.1 x.2)] :
    Fintype.card { x : PhpRestriction n m × (Fin e → Fq) //
        krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) x.1 x.2 } ≤
      Fintype.card (PhpRestriction n m) * (Fintype.card Fq) ^ (m + 1) := by
  let T := readOnceColumnTree Fq he j₀ lab
  rw [Fintype.card_subtype]
  let lhsSet := (Finset.univ : Finset (PhpRestriction n m × (Fin e → Fq))).filter
    (fun x => krajicekChiEvent d T x.1 x.2)
  change lhsSet.card ≤ _
  classical
  have hCount : lhsSet.card =
      ∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin e → Fq)).filter (fun P => krajicekChiEvent d T ρ P)).card := by
    have hEqLhs : lhsSet = ((Finset.univ : Finset (PhpRestriction n m)) ×ˢ
        (Finset.univ : Finset (Fin e → Fq))).filter
        (fun x => krajicekChiEvent d T x.1 x.2) := by
      ext x; simp [lhsSet]
    rw [hEqLhs, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun P _ => by simp
  rw [hCount]
  calc
    (∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin e → Fq)).filter (fun P => krajicekChiEvent d T ρ P)).card)
      ≤ ∑ _ρ : PhpRestriction n m, (Fintype.card Fq) ^ (m + 1) :=
          Finset.sum_le_sum fun ρ _ =>
            card_chiPaths_readOnceColumnTree_le_pow hmn d he j₀ lab ρ
    _ = Fintype.card (PhpRestriction n m) * (Fintype.card Fq) ^ (m + 1) := by simp

/-- **Refined Read-Once Upper-Bound Obstruction Refuting Krajíček's §6 `Ω(1)` Conjecture**:
accounting for `j₀ ∉ liveHoles ρ` (probability `(n - m) / n`, where at most `1` path out of
`|Fq|^e` survives), `readOnceColumnTree` satisfies for **every** leaf labeling `lab`:
`card {(ρ, P) // χ(P, ρ) = 1} * n ≤ card (PhpRestriction n m) * ((n - m) + m * |Fq|^{m + 1})`
(so `Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{-e} + (2d) / n = o(1)` whenever `d = o(n)` and `e = ω(1)`). -/
theorem readOnceColumnTree_krajicekEquationThree_refined_upper_bound
    {Fq : Type*} [Field Fq] [Fintype Fq] {n m e : ℕ}
    (hmn : m ≤ n) (d : ℕ) (he : e ≤ n + 1) (j₀ : Fin n) (lab : (Fin e → Fq) → PhpVar n)
    [DecidablePred (fun x : PhpRestriction n m × (Fin e → Fq) =>
      krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) x.1 x.2)] :
    Fintype.card { x : PhpRestriction n m × (Fin e → Fq) //
        krajicekChiEvent d (readOnceColumnTree Fq he j₀ lab) x.1 x.2 } * n ≤
      Fintype.card (PhpRestriction n m) * ((n - m) + m * (Fintype.card Fq) ^ (m + 1)) := by
  let T := readOnceColumnTree Fq he j₀ lab
  rw [Fintype.card_subtype]
  let lhsSet := (Finset.univ : Finset (PhpRestriction n m × (Fin e → Fq))).filter
    (fun x => krajicekChiEvent d T x.1 x.2)
  change lhsSet.card * n ≤ _
  classical
  let sLive := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => j₀ ∈ liveHoles ρ)
  let sDead := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => j₀ ∉ liveHoles ρ)
  have hCount : lhsSet.card =
      ∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin e → Fq)).filter (fun P => krajicekChiEvent d T ρ P)).card := by
    have hEqLhs : lhsSet = ((Finset.univ : Finset (PhpRestriction n m)) ×ˢ
        (Finset.univ : Finset (Fin e → Fq))).filter
        (fun x => krajicekChiEvent d T x.1 x.2) := by
      ext x; simp [lhsSet]
    rw [hEqLhs, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun P _ => by simp
  have hSplit : (∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin e → Fq)).filter (fun P => krajicekChiEvent d T ρ P)).card) ≤
      sDead.card + sLive.card * (Fintype.card Fq) ^ (m + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (PhpRestriction n m))
      (fun ρ => j₀ ∈ liveHoles ρ)]
    have h1 : (∑ ρ ∈ sLive,
        ((Finset.univ : Finset (Fin e → Fq)).filter (fun P => krajicekChiEvent d T ρ P)).card) ≤
        sLive.card * (Fintype.card Fq) ^ (m + 1) := by
      calc
        (∑ ρ ∈ sLive, ((Finset.univ : Finset (Fin e → Fq)).filter
            (fun P => krajicekChiEvent d T ρ P)).card)
          ≤ ∑ _ρ ∈ sLive, (Fintype.card Fq) ^ (m + 1) :=
              Finset.sum_le_sum fun ρ _ =>
                card_chiPaths_readOnceColumnTree_le_pow hmn d he j₀ lab ρ
        _ = sLive.card * (Fintype.card Fq) ^ (m + 1) := by simp
    have h2 : (∑ ρ ∈ sDead,
        ((Finset.univ : Finset (Fin e → Fq)).filter (fun P => krajicekChiEvent d T ρ P)).card) ≤
        sDead.card := by
      calc
        (∑ ρ ∈ sDead, ((Finset.univ : Finset (Fin e → Fq)).filter
            (fun P => krajicekChiEvent d T ρ P)).card)
          ≤ ∑ _ρ ∈ sDead, 1 := Finset.sum_le_sum fun ρ hρ =>
              card_chiPaths_readOnceColumnTree_le_one_of_not_liveHole d he j₀ lab ρ
                (Finset.mem_filter.mp hρ).2
        _ = sDead.card := by simp
    rw [Nat.add_comm sDead.card]
    exact Nat.add_le_add h1 h2
  have hLiveMul : sLive.card * n = Fintype.card (PhpRestriction n m) * m :=
    card_restrictions_liveHole_mul j₀
  have hPart : sLive.card + sDead.card = Fintype.card (PhpRestriction n m) := by
    simpa [sLive, sDead] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (PhpRestriction n m)))
        (p := fun ρ : PhpRestriction n m => j₀ ∈ liveHoles ρ))
  have hDeadMul : sDead.card * n = Fintype.card (PhpRestriction n m) * (n - m) := by
    have hSumMul : (sLive.card + sDead.card) * n = Fintype.card (PhpRestriction n m) * n := by
      rw [hPart]
    have hSub : Fintype.card (PhpRestriction n m) * m +
        Fintype.card (PhpRestriction n m) * (n - m) =
        Fintype.card (PhpRestriction n m) * n := by
      rw [← Nat.mul_add]; congr 1; omega
    nlinarith
  rw [hCount]
  calc
    (∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin e → Fq)).filter (fun P => krajicekChiEvent d T ρ P)).card) * n
      ≤ (sDead.card + sLive.card * (Fintype.card Fq) ^ (m + 1)) * n :=
          Nat.mul_le_mul_right n hSplit
    _ = sDead.card * n + (sLive.card * n) * (Fintype.card Fq) ^ (m + 1) := by ring
    _ = Fintype.card (PhpRestriction n m) * ((n - m) + m * (Fintype.card Fq) ^ (m + 1)) := by
        rw [hDeadMul, hLiveMul]; ring



/-! ## Section 5: Krajíček's Lemma 5.1 Sampling Model and Labeling-Universal Error Lower Bound -/

/-- A linear functional `L` is a restricted degree-`d` design on `(¬PHP_n)^ρ` (`L ∈ Des(n, d)^ρ`,
`arXiv:2609.35927`, Corollary 4.2 & Definition 4.3) iff `L(1) = 1` and `L` vanishes on `V(n, d)^ρ`. -/
def IsPhpRestrictedDesign {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (d : ℕ) (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) : Prop :=
  L 1 = 1 ∧ ∀ v ∈ (phpPcSubspace Fq n d).map (applyPhpRestriction Fq ρ).toLinearMap, L v = 0

theorem isPhpRestrictedDesign_explicitDegreeTwoPhpDesign {Fq : Type*} [Field Fq] {n m : ℕ}
    (hn : 1 ≤ n) (ρ : PhpRestriction n m) {h₀ h₁ h₂ : Fin n}
    (hh₀ : h₀ ∈ liveHoles ρ) (hh₁ : h₁ ∈ liveHoles ρ) (hh₂ : h₂ ∈ liveHoles ρ)
    (h₀₁ : h₀ ≠ h₁) (h₀₂ : h₀ ≠ h₂) (h₁₂ : h₁ ≠ h₂) :
    IsPhpRestrictedDesign 2 ρ (explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂) :=
  ⟨explicitDegreeTwoPhpDesign_one Fq ρ h₀ h₁ h₂,
   fun _ hv => explicitDegreeTwoPhpDesign_vanishes_on_restrictedPc hn ρ hh₀ hh₁ hh₂ h₀₁ h₀₂ h₁₂ hv⟩

/-- Monomial exponent tables of total degree at most `d` on `PhpVar n` (`S(n, d)` basis). -/
abbrev PhpBoundedMonomial (n d : ℕ) : Type :=
  { f : PhpVar n → Fin (d + 1) // (∑ p : PhpVar n, (f p).1) ≤ d }

/-- Conversion from `PhpBoundedMonomial n d` to `PhpVar n →₀ ℕ`. -/
noncomputable def boundedMonomialToFinsupp {n d : ℕ} (f : PhpBoundedMonomial n d) :
    PhpVar n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun p => (f.1 p).1) (fun _ _ => Finset.mem_univ _)

lemma exists_boundedMonomial_of_degree_le {n d : ℕ} {e : PhpVar n →₀ ℕ}
    (he : e.sum (fun _ k => k) ≤ d) :
    ∃ f : PhpBoundedMonomial n d, boundedMonomialToFinsupp f = e := by
  have hSumEq : (∑ p : PhpVar n, e p) = e.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hEach : ∀ p : PhpVar n, e p < d + 1 := by
    intro p
    have hpLe : e p ≤ ∑ q : PhpVar n, e q :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    omega
  let f₀ : PhpVar n → Fin (d + 1) := fun p => ⟨e p, hEach p⟩
  have hf₀ : (∑ p : PhpVar n, (f₀ p).1) ≤ d := by
    dsimp only [f₀]
    omega
  refine ⟨⟨f₀, hf₀⟩, ?_⟩
  ext p
  rfl

/-- Linear map assigning to each finite table `w : PhpBoundedMonomial n d → Fq` on `S(n, d)`
its degree-`≤ d` linear functional on `MvPolynomial (PhpVar n) Fq`. -/
noncomputable def linearMapOfBoundedTable (Fq : Type*) [CommRing Fq] (n d : ℕ) :
    (PhpBoundedMonomial n d → Fq) →ₗ[Fq] (MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) where
  toFun w := ∑ f : PhpBoundedMonomial n d, w f • MvPolynomial.lcoeff Fq (boundedMonomialToFinsupp f)
  map_add' w₁ w₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma lcoeff_mem_range_linearMapOfBoundedTable (Fq : Type*) [CommRing Fq] {n d : ℕ}
    {e : PhpVar n →₀ ℕ} (he : e.sum (fun _ k => k) ≤ d) :
    MvPolynomial.lcoeff Fq e ∈ LinearMap.range (linearMapOfBoundedTable Fq n d) := by
  classical
  rcases exists_boundedMonomial_of_degree_le he with ⟨f₀, rfl⟩
  rw [LinearMap.mem_range]
  refine ⟨fun f => if f = f₀ then 1 else 0, ?_⟩
  dsimp only [linearMapOfBoundedTable, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single f₀]
  · simp
  · intro f _ hNe; simp [hNe]
  · intro hAbs; exact absurd (Finset.mem_univ f₀) hAbs

lemma explicitDegreeTwoPhpDesign_mem_range_boundedTable (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (h₀ h₁ h₂ : Fin n) :
    explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂ ∈
      LinearMap.range (linearMapOfBoundedTable Fq n 2) := by
  unfold explicitDegreeTwoPhpDesign
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact lcoeff_mem_range_linearMapOfBoundedTable Fq (by simp)
  · refine Submodule.sum_mem _ fun i _ => Submodule.add_mem _ ?_ ?_
    · exact lcoeff_mem_range_linearMapOfBoundedTable Fq (by simp [expSingle])
    · exact lcoeff_mem_range_linearMapOfBoundedTable Fq (by simp [expPair, finsupp_degree_add])
  · refine Submodule.sum_mem _ fun i₁ _ => Submodule.sum_mem _ fun i₂ _ =>
      Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact lcoeff_mem_range_linearMapOfBoundedTable Fq (by simp [expPair, finsupp_degree_add])
    · exact lcoeff_mem_range_linearMapOfBoundedTable Fq (by simp [expPair, finsupp_degree_add])
    · exact lcoeff_mem_range_linearMapOfBoundedTable Fq (by simp [expPair, finsupp_degree_add])

/-- Krajíček's finite set `Des(n, d)^ρ` of restricted degree-`d` designs on `S(n, d)`
(`arXiv:2609.35927`, Corollary 4.2, Definition 4.3, and Lemma 5.1). -/
structure PhpFiniteDesign (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (d : ℕ) (ρ : PhpRestriction n m) where
  table : PhpBoundedMonomial n d → Fq
  isDesign : IsPhpRestrictedDesign d ρ (linearMapOfBoundedTable Fq n d table)

instance instFinitePhpFiniteDesign (Fq : Type*) [CommRing Fq] [Finite Fq]
    {n m : ℕ} (d : ℕ) (ρ : PhpRestriction n m) : Finite (PhpFiniteDesign Fq d ρ) :=
  Finite.of_injective (fun D => D.table) (fun a b h => by cases a; cases b; congr)

noncomputable instance instFintypePhpFiniteDesign (Fq : Type*) [CommRing Fq] [Fintype Fq]
    {n m : ℕ} (d : ℕ) (ρ : PhpRestriction n m) : Fintype (PhpFiniteDesign Fq d ρ) :=
  Fintype.ofFinite (PhpFiniteDesign Fq d ρ)

/-- Underlying linear functional of `D : PhpFiniteDesign Fq d ρ`. -/
noncomputable def phpFiniteDesignLinearMap {Fq : Type*} [CommRing Fq] {n m d : ℕ}
    {ρ : PhpRestriction n m} (D : PhpFiniteDesign Fq d ρ) :
    MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq :=
  linearMapOfBoundedTable Fq n d D.table

theorem nonempty_phpFiniteDesign_degreeTwo {Fq : Type*} [Field Fq] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 3 ≤ m) (ρ : PhpRestriction n m) :
    Nonempty (PhpFiniteDesign Fq 2 ρ) := by
  rcases exists_three_distinct_liveHoles hm ρ with ⟨h₀, h₁, h₂, hh₀, hh₁, hh₂, h₀₁, h₀₂, h₁₂⟩
  rcases LinearMap.mem_range.mp (explicitDegreeTwoPhpDesign_mem_range_boundedTable Fq ρ h₀ h₁ h₂) with
    ⟨w, hw⟩
  refine ⟨⟨w, ?_⟩⟩
  rw [hw]
  exact isPhpRestrictedDesign_explicitDegreeTwoPhpDesign hn ρ hh₀ hh₁ hh₂ h₀₁ h₀₂ h₁₂

/-- Path `P : Fin e → Fq` followed by pseudo-solution `ω = (ρ, L)` (`ω(g) = L(g^ρ)`) in `T`. -/
noncomputable def evalPhpTreePath {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) :
    ∀ {e : ℕ}, PhpSearchTree Fq n e → (Fin e → Fq)
  | 0, .leaf _ => fun i => i.elim0
  | _ + 1, .query g child =>
      let a := L (applyPhpRestriction Fq ρ g)
      Fin.cons a (evalPhpTreePath ρ L (child a))

/-- Leaf label `T'(ω) ∈ [n + 1] × [n]` output by `T` on `ω = (ρ, L)` (`arXiv:2609.35927`, §4–5). -/
noncomputable def evalPhpSearchTree {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) :
    ∀ {e : ℕ}, PhpSearchTree Fq n e → PhpVar n
  | 0, .leaf lbl => lbl
  | _ + 1, .query g child =>
      evalPhpSearchTree ρ L (child (L (applyPhpRestriction Fq ρ g)))

/-- `T` errs on `ω = (ρ, L)` iff `T(ω) ∉ D^ρ × R^ρ` (`arXiv:2609.35927`, §5, line 603). -/
def phpTreeErrsOn {Fq : Type*} [CommRing Fq] {n m e : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq)
    (T : PhpSearchTree Fq n e) : Prop :=
  ¬ ((evalPhpSearchTree ρ L T).1 ∈ livePigeons ρ ∧
    (evalPhpSearchTree ρ L T).2 ∈ liveHoles ρ)

lemma phpTreeLabel_evalPhpTreePath {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) :
    ∀ {e : ℕ} (T : PhpSearchTree Fq n e),
      phpTreeLabel T (evalPhpTreePath ρ L T) = evalPhpSearchTree ρ L T
  | 0, .leaf _ => rfl
  | _ + 1, .query g child => by
      simp only [evalPhpTreePath, phpTreeLabel, tailPhpPath_cons, evalPhpSearchTree]
      exact phpTreeLabel_evalPhpTreePath ρ L (child (L (applyPhpRestriction Fq ρ g)))

lemma evalPhpTreePath_eq_eval_query {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) :
    ∀ {e : ℕ} (T : PhpSearchTree Fq n e) (t : Fin e),
      evalPhpTreePath ρ L T t =
        L (applyPhpRestriction Fq ρ (phpPathQueries T (evalPhpTreePath ρ L T) t))
  | 0, .leaf _, t => t.elim0
  | _ + 1, .query g child, t => by
      refine Fin.cases ?_ (fun j => ?_) t
      · simp [evalPhpTreePath, phpPathQueries]
      · simpa [evalPhpTreePath, phpPathQueries] using
          evalPhpTreePath_eq_eval_query ρ L (child (L (applyPhpRestriction Fq ρ g))) j

lemma linearMap_C_eq_of_one {Fq σ : Type*} [CommRing Fq]
    (L : MvPolynomial σ Fq →ₗ[Fq] Fq) (hOne : L 1 = 1) (c : Fq) :
    L (MvPolynomial.C c) = c := by
  have hEq : (MvPolynomial.C c : MvPolynomial σ Fq) = c • 1 := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
  rw [hEq, map_smul, smul_eq_mul, hOne, mul_one]

/-- Every path followed by a valid design `L ∈ Des(n, d)^ρ` survives restriction `ρ`, so
Krajíček's Equation (2) event holds on `evalPhpTreePath ρ L T` iff `T` errs on `(ρ, L)`. -/
theorem evalPhpTreePath_survives_of_isPhpRestrictedDesign {Fq : Type*} [CommRing Fq] [Nontrivial Fq]
    {n m e : ℕ} (d : ℕ) (ρ : PhpRestriction n m)
    (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) (hDes : IsPhpRestrictedDesign d ρ L)
    (T : PhpSearchTree Fq n e) :
    (1 : MvPolynomial (PhpVar n) Fq) ∉ phpRestrictedPathSpan d ρ T (evalPhpTreePath ρ L T) := by
  intro hOneMem
  have hVanish : ∀ v ∈ phpRestrictedPathSpan d ρ T (evalPhpTreePath ρ L T), L v = 0 := by
    intro v hv
    dsimp only [phpRestrictedPathSpan] at hv
    rw [Submodule.map_sup] at hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add, hDes.2 v₁ hv₁, zero_add, ← LinearMap.mem_ker]
    have hSubKer : (Submodule.span Fq
        (Set.range (phpPathEquations T (evalPhpTreePath ρ L T)))).map
        (applyPhpRestriction Fq ρ).toLinearMap ≤ LinearMap.ker L := by
      rw [LinearMap.map_span_le]
      rintro _ ⟨t, rfl⟩
      rw [LinearMap.mem_ker]
      change L (applyPhpRestriction Fq ρ (phpPathQueries T (evalPhpTreePath ρ L T) t -
        MvPolynomial.C (evalPhpTreePath ρ L T t))) = 0
      rw [map_sub, map_sub]
      have hApplyC : applyPhpRestriction Fq ρ (MvPolynomial.C (evalPhpTreePath ρ L T t)) =
          MvPolynomial.C (evalPhpTreePath ρ L T t) := by
        simp [applyPhpRestriction]
      rw [hApplyC, linearMap_C_eq_of_one L hDes.1, ← evalPhpTreePath_eq_eval_query ρ L T t,
        sub_self]
    exact hSubKer hv₂
  have hZero := hVanish 1 hOneMem
  rw [hDes.1] at hZero
  exact one_ne_zero hZero

theorem krajicekChiEvent_evalPhpTreePath_iff {Fq : Type*} [CommRing Fq] [Nontrivial Fq]
    {n m e : ℕ} (d : ℕ) (ρ : PhpRestriction n m)
    (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) (hDes : IsPhpRestrictedDesign d ρ L)
    (T : PhpSearchTree Fq n e) :
    krajicekChiEvent d T ρ (evalPhpTreePath ρ L T) ↔ phpTreeErrsOn ρ L T := by
  dsimp only [krajicekChiEvent, phpTreeErrsOn]
  rw [phpTreeLabel_evalPhpTreePath]
  exact ⟨fun h => h.1, fun h => ⟨h, evalPhpTreePath_survives_of_isPhpRestrictedDesign d ρ L hDes T⟩⟩

/-! ### Conditional Matched-Fiber Double-Counting and Labeling-Universal Error on `readOnceColumnTree` -/

/-- Fiber of restrictions `ρ ∈ PhpRestriction n m` matching pigeon `iStar` to hole `jZero`. -/
noncomputable def matchedPhpFiber {n m : ℕ} (iStar : Fin (n + 1)) (jZero : Fin n) :
    Finset (PhpRestriction n m) :=
  (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => ρ.toFun iStar = some jZero)

/-- Exact conditional double-counting identity on `matchedPhpFiber iStar jZero`:
once `ρ(iStar) = jZero` is revealed, every remaining candidate pair `(pStar, hStar)` with
`pStar ≠ iStar` and `hStar ≠ jZero` lies in `D^ρ × R^ρ` on exactly `((m + 1) * m) / (n * (n - 1))`
of the fiber. -/
theorem card_matchedPhpFiber_livePair_mul {n m : ℕ} (hmn : m ≤ n)
    (iStar pStar : Fin (n + 1)) (jZero hStar : Fin n)
    (hpNe : pStar ≠ iStar) (hhNe : hStar ≠ jZero) :
    ((matchedPhpFiber (n := n) (m := m) iStar jZero).filter
      (fun ρ => pStar ∈ livePigeons ρ ∧ hStar ∈ liveHoles ρ)).card * (n * (n - 1)) =
      (matchedPhpFiber (n := n) (m := m) iStar jZero).card * ((m + 1) * m) := by
  classical
  let validPairs : Finset (PhpVar n) :=
    ((Finset.univ : Finset (Fin (n + 1))).erase iStar) ×ˢ
      ((Finset.univ : Finset (Fin n)).erase jZero)
  let hitAt (p : PhpVar n) : ℕ :=
    ((matchedPhpFiber (n := n) (m := m) iStar jZero).filter
      (fun ρ => p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ)).card
  have hConst : ∀ p ∈ validPairs, hitAt p = hitAt (pStar, hStar) := by
    intro p hpMem
    rcases Finset.mem_product.mp hpMem with ⟨hp1Mem, hp2Mem⟩
    have hp1Ne : p.1 ≠ iStar := Finset.ne_of_mem_erase hp1Mem
    have hp2Ne : p.2 ≠ jZero := Finset.ne_of_mem_erase hp2Mem
    dsimp only [hitAt]
    let σ := Equiv.swap pStar p.1
    let τ := Equiv.swap hStar p.2
    have hFixI : σ iStar = iStar := Equiv.swap_apply_of_ne_of_ne hpNe.symm hp1Ne.symm
    have hFixJ : τ jZero = jZero := Equiv.swap_apply_of_ne_of_ne hhNe.symm hp2Ne.symm
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨ρ, hρ⟩ =>
          ⟨(permPhpRestrictionEquiv σ τ).symm ρ, by
            rcases Finset.mem_filter.mp hρ with ⟨hFib, hpLive⟩
            have hMatch : ρ.toFun iStar = some jZero := (Finset.mem_filter.mp hFib).2
            have hApply : permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ) = ρ :=
              (permPhpRestrictionEquiv σ τ).apply_symm_apply ρ
            have hMatch' : ((permPhpRestrictionEquiv σ τ).symm ρ).toFun iStar = some jZero := by
              have hTmp : (permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ)).toFun (σ iStar) =
                  some (τ jZero) := by
                rw [hApply, hFixI, hFixJ, hMatch]
              exact (permPhpRestriction_toFun_apply σ τ _ iStar jZero).mp hTmp
            have h₁ : σ pStar ∈ livePigeons (permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ)) := by
              rw [hApply]; simpa [σ] using hpLive.1
            have h₂ : τ hStar ∈ liveHoles (permPhpRestriction σ τ ((permPhpRestrictionEquiv σ τ).symm ρ)) := by
              rw [hApply]; simpa [τ] using hpLive.2
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMatch'⟩,
               (mem_livePigeons_permPhpRestriction σ τ _ pStar).mp h₁,
               (mem_liveHoles_permPhpRestriction σ τ _ hStar).mp h₂⟩⟩
        invFun := fun ⟨ρ, hρ⟩ =>
          ⟨permPhpRestrictionEquiv σ τ ρ, by
            rcases Finset.mem_filter.mp hρ with ⟨hFib, hpLive⟩
            have hMatch : ρ.toFun iStar = some jZero := (Finset.mem_filter.mp hFib).2
            have hMatch' : (permPhpRestrictionEquiv σ τ ρ).toFun iStar = some jZero := by
              change (permPhpRestriction σ τ ρ).toFun iStar = some jZero
              rw [← hFixI, ← hFixJ]
              exact (permPhpRestriction_toFun_apply σ τ ρ iStar jZero).mpr hMatch
            have h₁ : p.1 ∈ livePigeons (permPhpRestrictionEquiv σ τ ρ) := by
              change p.1 ∈ livePigeons (permPhpRestriction σ τ ρ)
              have h' := (mem_livePigeons_permPhpRestriction σ τ ρ pStar).mpr hpLive.1
              simpa [σ] using h'
            have h₂ : p.2 ∈ liveHoles (permPhpRestrictionEquiv σ τ ρ) := by
              change p.2 ∈ liveHoles (permPhpRestriction σ τ ρ)
              have h' := (mem_liveHoles_permPhpRestriction σ τ ρ hStar).mpr hpLive.2
              simpa [τ] using h'
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMatch'⟩, h₁, h₂⟩⟩
        left_inv := fun ⟨ρ, _⟩ => Subtype.ext ((permPhpRestrictionEquiv σ τ).apply_symm_apply ρ)
        right_inv := fun ⟨ρ, _⟩ => Subtype.ext ((permPhpRestrictionEquiv σ τ).symm_apply_apply ρ) }
  have hCardValid : validPairs.card = n * (n - 1) := by
    simp only [validPairs, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hSumLeft : (∑ p ∈ validPairs, hitAt p) = hitAt (pStar, hStar) * (n * (n - 1)) := by
    calc
      (∑ p ∈ validPairs, hitAt p) = ∑ _p ∈ validPairs, hitAt (pStar, hStar) :=
        Finset.sum_congr rfl hConst
      _ = validPairs.card * hitAt (pStar, hStar) := by simp
      _ = hitAt (pStar, hStar) * (n * (n - 1)) := by rw [hCardValid, Nat.mul_comm]
  have hSumRight : (∑ p ∈ validPairs, hitAt p) =
      (matchedPhpFiber (n := n) (m := m) iStar jZero).card * ((m + 1) * m) := by
    dsimp only [hitAt]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hPerRho : ∀ ρ ∈ matchedPhpFiber (n := n) (m := m) iStar jZero,
        (∑ p ∈ validPairs, if p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ then 1 else 0) =
          (m + 1) * m := by
      intro ρ hρ
      have hMatch : ρ.toFun iStar = some jZero := (Finset.mem_filter.mp hρ).2
      rw [← Finset.card_filter]
      have hEqProd : validPairs.filter (fun p => p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ) =
          livePigeons ρ ×ˢ liveHoles ρ := by
        ext ⟨i, j⟩
        simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · exact fun h => h.2
        · rintro ⟨hiLive, hjLive⟩
          have hiNe : i ≠ iStar := by
            rintro rfl
            have hNone := (mem_livePigeons_iff ρ i).mp hiLive
            rw [hMatch] at hNone
            simp at hNone
          have hjNe : j ≠ jZero := by
            rintro rfl
            exact (mem_liveHoles_iff ρ j).mp hjLive iStar hMatch
          exact ⟨⟨hiNe, hjNe⟩, hiLive, hjLive⟩
      rw [hEqProd, Finset.card_product, card_livePigeons ρ hmn, card_liveHoles ρ]
    calc
      (∑ ρ ∈ matchedPhpFiber iStar jZero,
          ∑ p ∈ validPairs, if p.1 ∈ livePigeons ρ ∧ p.2 ∈ liveHoles ρ then 1 else 0)
        = ∑ _ρ ∈ matchedPhpFiber iStar jZero, ((m + 1) * m) :=
            Finset.sum_congr rfl hPerRho
      _ = (matchedPhpFiber iStar jZero).card * ((m + 1) * m) := by simp
  exact hSumLeft.symm.trans hSumRight

lemma card_matchedPhpFiber_livePair_mul_le {n m : ℕ} (hmn : m ≤ n)
    (iStar : Fin (n + 1)) (jZero : Fin n) (lbl : PhpVar n) :
    ((matchedPhpFiber (n := n) (m := m) iStar jZero).filter
      (fun ρ => lbl.1 ∈ livePigeons ρ ∧ lbl.2 ∈ liveHoles ρ)).card * (n * (n - 1)) ≤
      (matchedPhpFiber (n := n) (m := m) iStar jZero).card * ((m + 1) * m) := by
  by_cases hp : lbl.1 = iStar
  · have hEmpty : (matchedPhpFiber (n := n) (m := m) iStar jZero).filter
        (fun ρ => lbl.1 ∈ livePigeons ρ ∧ lbl.2 ∈ liveHoles ρ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ hρ ⟨hPig, _⟩
      rw [hp] at hPig
      have hNone := (mem_livePigeons_iff ρ iStar).mp hPig
      rw [(Finset.mem_filter.mp hρ).2] at hNone
      simp at hNone
    rw [hEmpty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  · by_cases hh : lbl.2 = jZero
    · have hEmpty : (matchedPhpFiber (n := n) (m := m) iStar jZero).filter
          (fun ρ => lbl.1 ∈ livePigeons ρ ∧ lbl.2 ∈ liveHoles ρ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ρ hρ ⟨_, hHole⟩
        rw [hh] at hHole
        exact (mem_liveHoles_iff ρ jZero).mp hHole iStar (Finset.mem_filter.mp hρ).2
      rw [hEmpty, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
    · exact le_of_eq (card_matchedPhpFiber_livePair_mul hmn iStar lbl.1 jZero lbl.2 hp hh)

lemma card_matchedPhpFiber_notLivePair_mul_ge {n m : ℕ} (hmn : m + 1 ≤ n)
    (iStar : Fin (n + 1)) (jZero : Fin n) (lbl : PhpVar n) :
    (matchedPhpFiber (n := n) (m := m) iStar jZero).card * (n * (n - 1) - (m + 1) * m) ≤
      ((matchedPhpFiber (n := n) (m := m) iStar jZero).filter
        (fun ρ => ¬ (lbl.1 ∈ livePigeons ρ ∧ lbl.2 ∈ liveHoles ρ))).card * (n * (n - 1)) := by
  have hLeProd : (m + 1) * m ≤ n * (n - 1) :=
    Nat.mul_le_mul hmn (by omega : m ≤ n - 1)
  have hPart := Finset.card_filter_add_card_filter_not
    (s := matchedPhpFiber (n := n) (m := m) iStar jZero)
    (p := fun ρ => lbl.1 ∈ livePigeons ρ ∧ lbl.2 ∈ liveHoles ρ)
  have hLiveLe := card_matchedPhpFiber_livePair_mul_le (by omega : m ≤ n) iStar jZero lbl
  have hPartMul :
      ((matchedPhpFiber (n := n) (m := m) iStar jZero).filter
          (fun ρ => lbl.1 ∈ livePigeons ρ ∧ lbl.2 ∈ liveHoles ρ)).card * (n * (n - 1)) +
        ((matchedPhpFiber (n := n) (m := m) iStar jZero).filter
          (fun ρ => ¬ (lbl.1 ∈ livePigeons ρ ∧ lbl.2 ∈ liveHoles ρ))).card * (n * (n - 1)) =
      (matchedPhpFiber (n := n) (m := m) iStar jZero).card * (n * (n - 1)) := by
    rw [← Nat.add_mul, hPart]
  have hSubSplit :
      (matchedPhpFiber (n := n) (m := m) iStar jZero).card * ((m + 1) * m) +
        (matchedPhpFiber (n := n) (m := m) iStar jZero).card * (n * (n - 1) - (m + 1) * m) =
      (matchedPhpFiber (n := n) (m := m) iStar jZero).card * (n * (n - 1)) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hLeProd]
  omega

/-- Deterministic column transcript produced on `readOnceColumnTree` when hole `jZero` is matched
to pigeon `iStar` (`ρ(iStar) = some jZero`). -/
def matchedColumnTranscript (Fq : Type*) [CommRing Fq] {n e : ℕ}
    (_he : e ≤ n + 1) (iStar : Fin (n + 1)) : Fin e → Fq :=
  fun t => if t.1 = iStar.1 then 1 else 0

lemma evalPhpSearchTree_obliviousPhpTree {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) :
    ∀ {e : ℕ} (queries : Fin e → MvPolynomial (PhpVar n) Fq)
      (lab : (Fin e → Fq) → PhpVar n),
      evalPhpSearchTree ρ L (obliviousPhpTree queries lab) =
        lab (fun t => L (applyPhpRestriction Fq ρ (queries t)))
  | 0, _, lab => by
      dsimp only [obliviousPhpTree, evalPhpSearchTree]
      congr 1; funext i; exact i.elim0
  | _ + 1, queries, lab => by
      simp only [obliviousPhpTree, evalPhpSearchTree]
      rw [evalPhpSearchTree_obliviousPhpTree]
      congr 1; funext i
      refine Fin.cases rfl (fun _ => rfl) i

lemma evalPhpSearchTree_readOnceColumnTree_of_matched {Fq : Type*} [CommRing Fq] {n m e : ℕ}
    (he : e ≤ n + 1) (jZero : Fin n) (lab : (Fin e → Fq) → PhpVar n)
    (iStar : Fin (n + 1)) (ρ : PhpRestriction n m) (hMatch : ρ.toFun iStar = some jZero)
    (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) (hOne : L 1 = 1) :
    evalPhpSearchTree ρ L (readOnceColumnTree Fq he jZero lab) =
      lab (matchedColumnTranscript Fq he iStar) := by
  dsimp only [readOnceColumnTree]
  rw [evalPhpSearchTree_obliviousPhpTree]
  congr 1; funext t
  dsimp only [matchedColumnTranscript, applyPhpRestriction]
  rw [MvPolynomial.aeval_X]
  dsimp only [restrictedPhpVar]
  by_cases hEqVal : t.1 = iStar.1
  · simp [hEqVal, hMatch, hOne]
  · have hNeFin : (⟨t.1, by omega⟩ : Fin (n + 1)) ≠ iStar := fun h => hEqVal (congrArg Fin.val h)
    have hNotMatch : ρ.toFun (⟨t.1, by omega⟩ : Fin (n + 1)) ≠ some jZero :=
      fun hOther => hNeFin (ρ.injective' _ iStar jZero hOther hMatch)
    have hNotHole : jZero ∉ liveHoles ρ := fun hHole =>
      (mem_liveHoles_iff ρ jZero).mp hHole iStar hMatch
    simp [hEqVal, hNotMatch, hNotHole]

/-- **Labeling-Universal Actual Error Lower Bound on `readOnceColumnTree` (Division-Free Form)**:
for **every** leaf labeling `lab : (Fin e → Fq) → PhpVar n` and **every** per-restriction linear
functional family `L` with `L ρ 1 = 1` (`m + 1 ≤ n`),
`card (PhpRestriction n m) * (n - m) * (n * (n - 1) - (m + 1) * m) ≤
  card {ρ | phpTreeErrsOn ρ (L ρ) (readOnceColumnTree Fq he jZero lab)} * (n * n * (n - 1))`. -/
theorem readOnceColumnTree_actualError_universal_lower_bound
    {Fq : Type*} [CommRing Fq] {n m e : ℕ}
    (hmn : m + 1 ≤ n) (he : e ≤ n + 1) (jZero : Fin n) (lab : (Fin e → Fq) → PhpVar n)
    (L : PhpRestriction n m → (MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq))
    (hOne : ∀ ρ : PhpRestriction n m, L ρ 1 = 1)
    [DecidablePred (fun ρ : PhpRestriction n m =>
      phpTreeErrsOn ρ (L ρ) (readOnceColumnTree Fq he jZero lab))] :
    Fintype.card (PhpRestriction n m) * (n - m) * (n * (n - 1) - (m + 1) * m) ≤
      ((Finset.univ : Finset (PhpRestriction n m)).filter
        (fun ρ => phpTreeErrsOn ρ (L ρ) (readOnceColumnTree Fq he jZero lab))).card *
        (n * n * (n - 1)) := by
  let T := readOnceColumnTree Fq he jZero lab
  let errSet := (Finset.univ : Finset (PhpRestriction n m)).filter
    (fun ρ => phpTreeErrsOn ρ (L ρ) T)
  change _ ≤ errSet.card * (n * n * (n - 1))
  classical
  let errFiber (iStar : Fin (n + 1)) : Finset (PhpRestriction n m) :=
    (matchedPhpFiber (n := n) (m := m) iStar jZero).filter
      (fun ρ => ¬ ((lab (matchedColumnTranscript Fq he iStar)).1 ∈ livePigeons ρ ∧
        (lab (matchedColumnTranscript Fq he iStar)).2 ∈ liveHoles ρ))
  have hPairwiseFib : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
      (fun iStar => matchedPhpFiber (n := n) (m := m) iStar jZero) := by
    intro i₁ _ i₂ _ hNe
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ h₁ h₂
    exact hNe (ρ.injective' i₁ i₂ jZero (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  have hPairwiseErr : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1)))) errFiber := by
    intro i₁ hi₁ i₂ hi₂ hNe
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hPairwiseFib hi₁ hi₂ hNe)
  have hDeadUnion : (Finset.univ : Finset (Fin (n + 1))).biUnion
      (fun iStar => matchedPhpFiber (n := n) (m := m) iStar jZero) =
      (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => jZero ∉ liveHoles ρ) := by
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, matchedPhpFiber,
      Finset.mem_filter, mem_liveHoles_iff]
    exact ⟨fun ⟨a, ha⟩ hAll => hAll a ha, fun hNot => by push Not at hNot; exact hNot⟩
  let sDead := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => jZero ∉ liveHoles ρ)
  have hSumFibers : (∑ iStar : Fin (n + 1),
      (matchedPhpFiber (n := n) (m := m) iStar jZero).card) = sDead.card := by
    rw [← Finset.card_biUnion hPairwiseFib, hDeadUnion]
  have hErrSub : (Finset.univ : Finset (Fin (n + 1))).biUnion errFiber ⊆ errSet := by
    intro ρ hMem
    rcases Finset.mem_biUnion.mp hMem with ⟨iStar, _, hInFib⟩
    rcases Finset.mem_filter.mp hInFib with ⟨hFib, hNotLive⟩
    have hMatch : ρ.toFun iStar = some jZero := (Finset.mem_filter.mp hFib).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, ?_⟩
    dsimp only [phpTreeErrsOn, T]
    rwa [evalPhpSearchTree_readOnceColumnTree_of_matched he jZero lab iStar ρ hMatch (L ρ) (hOne ρ)]
  have hSumErrLe : (∑ iStar : Fin (n + 1), (errFiber iStar).card) ≤ errSet.card := by
    rw [← Finset.card_biUnion hPairwiseErr]
    exact Finset.card_le_card hErrSub
  have hSumBound : sDead.card * (n * (n - 1) - (m + 1) * m) ≤
      errSet.card * (n * (n - 1)) := by
    calc
      sDead.card * (n * (n - 1) - (m + 1) * m)
        = (∑ iStar : Fin (n + 1), (matchedPhpFiber (n := n) (m := m) iStar jZero).card) *
            (n * (n - 1) - (m + 1) * m) := by rw [hSumFibers]
      _ = ∑ iStar : Fin (n + 1),
            (matchedPhpFiber (n := n) (m := m) iStar jZero).card *
              (n * (n - 1) - (m + 1) * m) := Finset.sum_mul _ _ _
      _ ≤ ∑ iStar : Fin (n + 1), (errFiber iStar).card * (n * (n - 1)) :=
            Finset.sum_le_sum fun iStar _ =>
              card_matchedPhpFiber_notLivePair_mul_ge hmn iStar jZero
                (lab (matchedColumnTranscript Fq he iStar))
      _ = (∑ iStar : Fin (n + 1), (errFiber iStar).card) * (n * (n - 1)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ errSet.card * (n * (n - 1)) := Nat.mul_le_mul_right _ hSumErrLe
  have hPart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (PhpRestriction n m)))
    (p := fun ρ : PhpRestriction n m => jZero ∈ liveHoles ρ)
  have hLiveMul := card_restrictions_liveHole_mul (n := n) (m := m) jZero
  have hDeadMul : sDead.card * n = Fintype.card (PhpRestriction n m) * (n - m) := by
    have hLivePlusDead :
        ((Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => jZero ∈ liveHoles ρ)).card +
          sDead.card = Fintype.card (PhpRestriction n m) := by
      simpa [sDead] using hPart
    have hSumMul :
        (((Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => jZero ∈ liveHoles ρ)).card +
          sDead.card) * n = Fintype.card (PhpRestriction n m) * n := by
      rw [hLivePlusDead]
    have hSplitR : Fintype.card (PhpRestriction n m) * m +
        Fintype.card (PhpRestriction n m) * (n - m) = Fintype.card (PhpRestriction n m) * n := by
      rw [← Nat.mul_add]; congr 1; omega
    nlinarith
  calc
    Fintype.card (PhpRestriction n m) * (n - m) * (n * (n - 1) - (m + 1) * m)
      = (sDead.card * n) * (n * (n - 1) - (m + 1) * m) := by rw [hDeadMul]
    _ = (sDead.card * (n * (n - 1) - (m + 1) * m)) * n := by ring
    _ ≤ (errSet.card * (n * (n - 1))) * n := Nat.mul_le_mul_right n hSumBound
    _ = errSet.card * (n * n * (n - 1)) := by ring

/-- **Krajíček's Exact Lemma 5.1 Expected Pseudo-Solution Error `E_ρ[Err(ρ)]`** (`ℚ`-valued):
`ρ` is sampled uniformly from `PhpRestriction n m`, and `D` is sampled uniformly from the finite
restricted design space `PhpFiniteDesign Fq d ρ` (`Des(n, d)^ρ`, `arXiv:2609.35927`, Lemma 5.1). -/
noncomputable def lemmaFiveOneExpectedError {Fq : Type*} [CommRing Fq] [Fintype Fq]
    {n m e : ℕ} (d : ℕ) (T : PhpSearchTree Fq n e) : ℚ :=
  (∑ ρ : PhpRestriction n m,
    ((@Finset.filter (PhpFiniteDesign Fq d ρ)
        (fun D => phpTreeErrsOn ρ (phpFiniteDesignLinearMap D) T)
        (Classical.decPred _) Finset.univ).card : ℚ) /
    (Fintype.card (PhpFiniteDesign Fq d ρ) : ℚ)) /
  (Fintype.card (PhpRestriction n m) : ℚ)

/-- **Labeling-Universal Lower Bound Directly in Krajíček's Lemma 5.1 Sampling Model**:
for **every** leaf labeling `lab : (Fin e → Fq) → PhpVar n` of `readOnceColumnTree` (`m + 1 ≤ n`,
`2 ≤ n`, assuming `Des(n, d)^ρ` is nonempty for each `ρ`),
`((n - m) / n) * (1 - ((m + 1) * m) / (n * (n - 1))) ≤ E_ρ[Err(ρ)]`. -/
theorem lemmaFiveOneExpectedError_readOnceColumnTree_ge
    {Fq : Type*} [CommRing Fq] [Fintype Fq] {n m e : ℕ}
    (hn : 2 ≤ n) (hmn : m + 1 ≤ n) (d : ℕ) (he : e ≤ n + 1)
    (jZero : Fin n) (lab : (Fin e → Fq) → PhpVar n)
    (hNonempty : ∀ ρ : PhpRestriction n m, Nonempty (PhpFiniteDesign Fq d ρ)) :
    (((n - m : ℕ) : ℚ) / (n : ℚ)) *
        (1 - ((((m + 1) * m : ℕ) : ℚ) / ((n * (n - 1) : ℕ) : ℚ))) ≤
      lemmaFiveOneExpectedError (m := m) d (readOnceColumnTree Fq he jZero lab) := by
  classical
  let T := readOnceColumnTree Fq he jZero lab
  let errFiber (iStar : Fin (n + 1)) : Finset (PhpRestriction n m) :=
    (matchedPhpFiber (n := n) (m := m) iStar jZero).filter
      (fun ρ => ¬ ((lab (matchedColumnTranscript Fq he iStar)).1 ∈ livePigeons ρ ∧
        (lab (matchedColumnTranscript Fq he iStar)).2 ∈ liveHoles ρ))
  let goodDead := (Finset.univ : Finset (Fin (n + 1))).biUnion errFiber
  have hPairwiseFib : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
      (fun iStar => matchedPhpFiber (n := n) (m := m) iStar jZero) := by
    intro i₁ _ i₂ _ hNe
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ h₁ h₂
    exact hNe (ρ.injective' i₁ i₂ jZero (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  have hPairwiseErr : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1)))) errFiber :=
    fun i₁ hi₁ i₂ hi₂ hNe =>
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hPairwiseFib hi₁ hi₂ hNe)
  have hDeadUnion : (Finset.univ : Finset (Fin (n + 1))).biUnion
      (fun iStar => matchedPhpFiber (n := n) (m := m) iStar jZero) =
      (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => jZero ∉ liveHoles ρ) := by
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, matchedPhpFiber,
      Finset.mem_filter, mem_liveHoles_iff]
    exact ⟨fun ⟨a, ha⟩ hAll => hAll a ha, fun hNot => by push Not at hNot; exact hNot⟩
  let sDead := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => jZero ∉ liveHoles ρ)
  have hSumFibers : (∑ iStar : Fin (n + 1),
      (matchedPhpFiber (n := n) (m := m) iStar jZero).card) = sDead.card := by
    rw [← Finset.card_biUnion hPairwiseFib, hDeadUnion]
  have hGoodBoundNat : Fintype.card (PhpRestriction n m) * (n - m) *
      (n * (n - 1) - (m + 1) * m) ≤ goodDead.card * (n * n * (n - 1)) := by
    have h1 : sDead.card * (n * (n - 1) - (m + 1) * m) ≤ goodDead.card * (n * (n - 1)) := by
      rw [Finset.card_biUnion hPairwiseErr, ← hSumFibers, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun iStar _ =>
        card_matchedPhpFiber_notLivePair_mul_ge hmn iStar jZero
          (lab (matchedColumnTranscript Fq he iStar))
    have hPart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (PhpRestriction n m)))
      (p := fun ρ : PhpRestriction n m => jZero ∈ liveHoles ρ)
    have hLiveMul := card_restrictions_liveHole_mul (n := n) (m := m) jZero
    have hDeadMul : sDead.card * n = Fintype.card (PhpRestriction n m) * (n - m) := by
      have hLP : ((Finset.univ : Finset (PhpRestriction n m)).filter
          (fun ρ => jZero ∈ liveHoles ρ)).card + sDead.card = Fintype.card (PhpRestriction n m) := by
        simpa [sDead] using hPart
      have hSM : (((Finset.univ : Finset (PhpRestriction n m)).filter
          (fun ρ => jZero ∈ liveHoles ρ)).card + sDead.card) * n =
          Fintype.card (PhpRestriction n m) * n := by rw [hLP]
      have hSR : Fintype.card (PhpRestriction n m) * m +
          Fintype.card (PhpRestriction n m) * (n - m) = Fintype.card (PhpRestriction n m) * n := by
        rw [← Nat.mul_add]; congr 1; omega
      nlinarith
    calc
      Fintype.card (PhpRestriction n m) * (n - m) * (n * (n - 1) - (m + 1) * m)
        = (sDead.card * n) * (n * (n - 1) - (m + 1) * m) := by rw [hDeadMul]
      _ = (sDead.card * (n * (n - 1) - (m + 1) * m)) * n := by ring
      _ ≤ (goodDead.card * (n * (n - 1))) * n := Nat.mul_le_mul_right n h1
      _ = goodDead.card * (n * n * (n - 1)) := by ring
  let rhoRatio (ρ : PhpRestriction n m) : ℚ :=
    ((@Finset.filter (PhpFiniteDesign Fq d ρ)
        (fun D => phpTreeErrsOn ρ (phpFiniteDesignLinearMap D) T)
        (Classical.decPred _) Finset.univ).card : ℚ) /
      (Fintype.card (PhpFiniteDesign Fq d ρ) : ℚ)
  have hAllErrOnGood : ∀ ρ ∈ goodDead, rhoRatio ρ = 1 := by
    intro ρ hρ
    rcases Finset.mem_biUnion.mp hρ with ⟨iStar, _, hInFib⟩
    rcases Finset.mem_filter.mp hInFib with ⟨hFib, hNotLive⟩
    have hMatch : ρ.toFun iStar = some jZero := (Finset.mem_filter.mp hFib).2
    have hEqUniv : @Finset.filter (PhpFiniteDesign Fq d ρ)
        (fun D => phpTreeErrsOn ρ (phpFiniteDesignLinearMap D) T)
        (Classical.decPred _) Finset.univ = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro D _
      dsimp only [phpTreeErrsOn, T]
      rwa [evalPhpSearchTree_readOnceColumnTree_of_matched he jZero lab iStar ρ hMatch
        (phpFiniteDesignLinearMap D) D.isDesign.1]
    dsimp only [rhoRatio]
    rw [hEqUniv, Finset.card_univ]
    have hCardPos : 0 < Fintype.card (PhpFiniteDesign Fq d ρ) :=
      @Fintype.card_pos _ _ (hNonempty ρ)
    exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hCardPos))
  have hSumGe : (goodDead.card : ℚ) ≤ ∑ ρ : PhpRestriction n m, rhoRatio ρ := by
    calc
      (goodDead.card : ℚ) = ∑ _ρ ∈ goodDead, (1 : ℚ) := by simp
      _ = ∑ ρ ∈ goodDead, rhoRatio ρ :=
          Finset.sum_congr rfl fun ρ hρ => (hAllErrOnGood ρ hρ).symm
      _ ≤ ∑ ρ ∈ (Finset.univ : Finset (PhpRestriction n m)), rhoRatio ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodDead)
            (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hRPosNat : 0 < Fintype.card (PhpRestriction n m) :=
    card_phpRestriction_pos (by omega : m ≤ n)
  have hRPos : (0 : ℚ) < (Fintype.card (PhpRestriction n m) : ℚ) := Nat.cast_pos.mpr hRPosNat
  have hNPos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hNNPos : (0 : ℚ) < ((n * (n - 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hLeProd : (m + 1) * m ≤ n * (n - 1) :=
    Nat.mul_le_mul hmn (by omega : m ≤ n - 1)
  have hCastBound : (Fintype.card (PhpRestriction n m) : ℚ) * ((n - m : ℕ) : ℚ) *
      (((n * (n - 1) : ℕ) : ℚ) - (((m + 1) * m : ℕ) : ℚ)) ≤
      (goodDead.card : ℚ) * ((n : ℚ) * ((n * (n - 1) : ℕ) : ℚ)) := by
    have hQ : ((Fintype.card (PhpRestriction n m) * (n - m) *
        (n * (n - 1) - (m + 1) * m) : ℕ) : ℚ) ≤
        ((goodDead.card * (n * n * (n - 1)) : ℕ) : ℚ) := by
      exact_mod_cast hGoodBoundNat
    have hSubCast : (((n * (n - 1) - (m + 1) * m : ℕ)) : ℚ) =
        ((n * (n - 1) : ℕ) : ℚ) - (((m + 1) * m : ℕ) : ℚ) :=
      Nat.cast_sub hLeProd
    push_cast [hSubCast] at hQ ⊢
    rw [← mul_assoc (n : ℚ) (n : ℚ)]
    exact hQ
  change _ ≤ (∑ ρ : PhpRestriction n m, rhoRatio ρ) / (Fintype.card (PhpRestriction n m) : ℚ)
  rw [le_div_iff₀ hRPos]
  have hLhsEq : (((n - m : ℕ) : ℚ) / (n : ℚ)) *
      (1 - ((((m + 1) * m : ℕ) : ℚ) / ((n * (n - 1) : ℕ) : ℚ))) *
      (Fintype.card (PhpRestriction n m) : ℚ) =
      ((Fintype.card (PhpRestriction n m) : ℚ) * ((n - m : ℕ) : ℚ) *
        (((n * (n - 1) : ℕ) : ℚ) - (((m + 1) * m : ℕ) : ℚ))) /
      ((n : ℚ) * ((n * (n - 1) : ℕ) : ℚ)) := by
    have hNNNe : ((n * (n - 1) : ℕ) : ℚ) ≠ 0 := ne_of_gt hNNPos
    rw [one_sub_div hNNNe]
    ring
  rw [hLhsEq, div_le_iff₀ (mul_pos hNPos hNNPos)]
  exact le_trans hCastBound (mul_le_mul_of_nonneg_right hSumGe (le_of_lt (mul_pos hNPos hNNPos)))

/-- **Unconditional Degree-Two Specialization (`d = 2, n_ρ = 2d = 4`)**:
without assuming Razborov's theorem externally, for every finite field `Fq`, `5 ≤ n`, `e ≤ n + 1`,
`jZero : Fin n`, and **every** leaf labeling `lab`, Krajíček's Lemma 5.1 expected error satisfies
`((n - 4) / n) * (1 - 20 / (n * (n - 1))) ≤ lemmaFiveOneExpectedError 2 (readOnceColumnTree Fq he jZero lab)`. -/
theorem lemmaFiveOneExpectedError_readOnceColumnTree_degreeTwo_ge
    {Fq : Type*} [Field Fq] [Fintype Fq] {n e : ℕ}
    (hn : 5 ≤ n) (he : e ≤ n + 1) (jZero : Fin n) (lab : (Fin e → Fq) → PhpVar n) :
    (((n - 4 : ℕ) : ℚ) / (n : ℚ)) *
        (1 - ((20 : ℚ) / ((n * (n - 1) : ℕ) : ℚ))) ≤
      lemmaFiveOneExpectedError (m := 4) 2 (readOnceColumnTree Fq he jZero lab) := by
  simpa using
    lemmaFiveOneExpectedError_readOnceColumnTree_ge (Fq := Fq) (m := 4)
      (by omega) (by omega) 2 he jZero lab
      (fun ρ => nonempty_phpFiniteDesign_degreeTwo (by omega) (by omega) ρ)

/-! ## Section 6: Four-Hole Selective Degree-Two Design and Lemma 4.4 Query-Retention Bound -/

/-- `(g₁, g₂)` is a degree-`≤ d` conflict pair for pseudo-solution `ω = (ρ, L)`
(`arXiv:2609.35927`, §3, lines 348–353). -/
def isPhpConflictPair {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (d : ℕ) (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq)
    (g₁ g₂ : MvPolynomial (PhpVar n) Fq) : Prop :=
  (g₁ * g₂).totalDegree ≤ d ∧
    L (applyPhpRestriction Fq ρ g₁) * L (applyPhpRestriction Fq ρ g₂) ≠
      L (applyPhpRestriction Fq ρ (g₁ * g₂))

/-- Krajíček's Lemma 4.4 conflict-to-live-variable specification (`arXiv:2609.35927`, Lemma 4.4,
lines 580–587) specialized to the depth-zero tree outputting `(g₁, g₂)`:
for **every** `ρ` and **every** design `L ∈ Des(n, d)^ρ`, whenever `(g₁, g₂)` is a conflict pair
for `(ρ, L)`, `T'(ρ, L)` must output a live pair in `D^ρ × R^ρ`. -/
def SatisfiesKrajicekLemmaFour {Fq : Type*} [CommRing Fq] {n m e : ℕ}
    (d : ℕ) (g₁ g₂ : MvPolynomial (PhpVar n) Fq) (T' : PhpSearchTree Fq n e) : Prop :=
  ∀ (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq),
    IsPhpRestrictedDesign d ρ L →
    isPhpConflictPair d ρ L g₁ g₂ →
    (evalPhpSearchTree ρ L T').1 ∈ livePigeons ρ ∧
      (evalPhpSearchTree ρ L T').2 ∈ liveHoles ρ

/-- Column-sum polynomial `∑_{i : Fin (n + 1)} x_{i, j}` for hole `j`. -/
noncomputable def phpHoleSum (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j : Fin n) : MvPolynomial (PhpVar n) Fq :=
  ∑ i : Fin (n + 1), MvPolynomial.X (i, j)

lemma totalDegree_X_le_one (Fq : Type*) [CommRing Fq] {n : ℕ} (p : PhpVar n) :
    (MvPolynomial.X p : MvPolynomial (PhpVar n) Fq).totalDegree ≤ 1 := by
  rw [X_eq_monomial_expSingle]
  refine le_trans (MvPolynomial.totalDegree_monomial_le (expSingle p) (1 : Fq)) ?_
  simp [expSingle]

lemma totalDegree_phpHoleSum_le_one (Fq : Type*) [CommRing Fq] {n : ℕ} (j : Fin n) :
    (phpHoleSum Fq j).totalDegree ≤ 1 := by
  unfold phpHoleSum
  exact MvPolynomial.totalDegree_finsetSum_le (fun i _ => totalDegree_X_le_one Fq (i, j))

lemma totalDegree_phpHoleSum_mul_le_two (Fq : Type*) [CommRing Fq] {n : ℕ} (j₀ j₁ : Fin n) :
    (phpHoleSum Fq j₀ * phpHoleSum Fq j₁).totalDegree ≤ 2 := by
  calc
    (phpHoleSum Fq j₀ * phpHoleSum Fq j₁).totalDegree
      ≤ (phpHoleSum Fq j₀).totalDegree + (phpHoleSum Fq j₁).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_phpHoleSum_le_one Fq j₀)
        (totalDegree_phpHoleSum_le_one Fq j₁)

lemma applyPhpRestriction_phpHoleSum_of_liveHole (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) {j : Fin n} (hj : j ∈ liveHoles ρ) :
    applyPhpRestriction Fq ρ (phpHoleSum Fq j) =
      ∑ i ∈ livePigeons ρ, MvPolynomial.X (i, j) := by
  simp only [phpHoleSum, applyPhpRestriction, map_sum, MvPolynomial.aeval_X, restrictedPhpVar]
  have hNoMatch : ∀ i : Fin (n + 1), ρ.toFun i ≠ some j := (mem_liveHoles_iff ρ j).mp hj
  simp only [hNoMatch, ↓reduceIte, hj, and_true]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext a
  simp

lemma applyPhpRestriction_phpHoleSum_of_not_liveHole (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) {j : Fin n} (hj : j ∉ liveHoles ρ) :
    applyPhpRestriction Fq ρ (phpHoleSum Fq j) = 1 := by
  have hEx : ¬ ∀ i : Fin (n + 1), ρ.toFun i ≠ some j := by
    rwa [mem_liveHoles_iff] at hj
  push Not at hEx
  rcases hEx with ⟨iStar, hMatch⟩
  simp only [phpHoleSum, applyPhpRestriction, map_sum, MvPolynomial.aeval_X]
  rw [Finset.sum_eq_single iStar]
  · simp [restrictedPhpVar, hMatch]
  · intro i _ hNe
    have hNot : ρ.toFun i ≠ some j := fun hOther => hNe (ρ.injective' i iStar j hOther hMatch)
    simp [restrictedPhpVar, hNot, hj]
  · intro hAbs; exact absurd (Finset.mem_univ iStar) hAbs

/-- Single-pair three-hole bilinear block functional supported on `{i₀, i₁} × {ha, hb, hc}`. -/
noncomputable def pairThreeHoleBlock (Fq : Type*) [CommRing Fq] {n : ℕ}
    (i₀ i₁ : Fin (n + 1)) (ha hb hc : Fin n) :
    MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq :=
  MvPolynomial.lcoeff Fq (expPair (i₀, ha) (i₁, hc)) +
    MvPolynomial.lcoeff Fq (expPair (i₀, hb) (i₁, ha)) -
    MvPolynomial.lcoeff Fq (expPair (i₀, hb) (i₁, hc))

lemma pairThreeHoleBlock_one (Fq : Type*) [CommRing Fq] {n : ℕ}
    (i₀ i₁ : Fin (n + 1)) (ha hb hc : Fin n) :
    pairThreeHoleBlock Fq i₀ i₁ ha hb hc 1 = 0 := by
  have hOne : (1 : MvPolynomial (PhpVar n) Fq) = MvPolynomial.monomial 0 1 :=
    MvPolynomial.C_1.symm
  have h1 : (0 : PhpVar n →₀ ℕ) ≠ expPair (i₀, ha) (i₁, hc) := (expPair_ne_zero _ _).symm
  have h2 : (0 : PhpVar n →₀ ℕ) ≠ expPair (i₀, hb) (i₁, ha) := (expPair_ne_zero _ _).symm
  have h3 : (0 : PhpVar n →₀ ℕ) ≠ expPair (i₀, hb) (i₁, hc) := (expPair_ne_zero _ _).symm
  rw [hOne]
  simp only [pairThreeHoleBlock, LinearMap.sub_apply, LinearMap.add_apply,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
    h1, h2, h3, ↓reduceIte, add_zero, sub_zero]

lemma pairThreeHoleBlock_X (Fq : Type*) [CommRing Fq] {n : ℕ}
    (i₀ i₁ : Fin (n + 1)) (ha hb hc : Fin n) (p : PhpVar n) :
    pairThreeHoleBlock Fq i₀ i₁ ha hb hc (MvPolynomial.X p) = 0 := by
  simp [pairThreeHoleBlock, X_eq_monomial_expSingle, MvPolynomial.coeff_monomial,
    (expPair_ne_expSingle _ _ p).symm]

lemma pairThreeHoleBlock_X_sq (Fq : Type*) [CommRing Fq] {n : ℕ}
    {i₀ i₁ : Fin (n + 1)} (hNeI : i₀ ≠ i₁) (ha hb hc : Fin n) (p : PhpVar n) :
    pairThreeHoleBlock Fq i₀ i₁ ha hb hc (MvPolynomial.X p ^ 2) = 0 := by
  rw [sq, X_mul_X_eq_monomial_expPair]
  have hNot : ∀ x y : Fin n, expPair p p ≠ expPair (i₀, x) (i₁, y) := by
    intro x y hEq
    rcases (expPair_eq_expPair_iff p p (i₀, x) (i₁, y)).mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hNeI (congrArg Prod.fst (h1.symm.trans h2))
    · exact hNeI (congrArg Prod.fst (h2.symm.trans h1))
  simp [pairThreeHoleBlock, MvPolynomial.coeff_monomial, hNot]

lemma pairThreeHoleBlock_mul_X_of_lt (Fq : Type*) [CommRing Fq] {n : ℕ}
    {i₀ i₁ : Fin (n + 1)} (hLt₀ : i₀ < i₁) (ha hb hc : Fin n)
    {a₁ a₂ : Fin (n + 1)} (hLt : a₁ < a₂) (j₁ j₂ : Fin n) :
    pairThreeHoleBlock Fq i₀ i₁ ha hb hc
        (MvPolynomial.X (a₁, j₁) * MvPolynomial.X (a₂, j₂)) =
      if a₁ = i₀ ∧ a₂ = i₁ then
        (if j₁ = ha ∧ j₂ = hc then 1 else 0) +
        (if j₁ = hb ∧ j₂ = ha then 1 else 0) -
        (if j₁ = hb ∧ j₂ = hc then 1 else 0)
      else 0 := by
  rw [X_mul_X_eq_monomial_expPair]
  have hMatch : ∀ b₁ b₂ : Fin n,
      expPair (a₁, j₁) (a₂, j₂) = expPair (i₀, b₁) (i₁, b₂) ↔
        (a₁ = i₀ ∧ a₂ = i₁ ∧ j₁ = b₁ ∧ j₂ = b₂) := by
    intro b₁ b₂
    rw [expPair_eq_expPair_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩
        rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have h1' := congrArg Prod.fst h1
        have h2' := congrArg Prod.fst h2
        dsimp at h1' h2'
        omega
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
  simp only [pairThreeHoleBlock, LinearMap.sub_apply, LinearMap.add_apply,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, hMatch]
  by_cases hPair : a₁ = i₀ ∧ a₂ = i₁
  · rcases hPair with ⟨rfl, rfl⟩
    simp
  · have n1 : ¬ (a₁ = i₀ ∧ a₂ = i₁ ∧ j₁ = ha ∧ j₂ = hc) := fun h => hPair ⟨h.1, h.2.1⟩
    have n2 : ¬ (a₁ = i₀ ∧ a₂ = i₁ ∧ j₁ = hb ∧ j₂ = ha) := fun h => hPair ⟨h.1, h.2.1⟩
    have n3 : ¬ (a₁ = i₀ ∧ a₂ = i₁ ∧ j₁ = hb ∧ j₂ = hc) := fun h => hPair ⟨h.1, h.2.1⟩
    simp [hPair, n1, n2, n3]

lemma pairThreeHoleBlock_holeCollision (Fq : Type*) [CommRing Fq] {n : ℕ}
    {i₀ i₁ : Fin (n + 1)} (hNeI : i₀ ≠ i₁) (ha hb hc : Fin n)
    (i : Fin (n + 1)) (j₁ j₂ : Fin n) :
    pairThreeHoleBlock Fq i₀ i₁ ha hb hc
      (MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)) = 0 := by
  rw [X_mul_X_eq_monomial_expPair]
  have hNot : ∀ b₁ b₂ : Fin n, expPair (i, j₁) (i, j₂) ≠ expPair (i₀, b₁) (i₁, b₂) := by
    intro b₁ b₂ hEq
    rcases (expPair_eq_expPair_iff _ _ _ _).mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hNeI ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
    · exact hNeI ((congrArg Prod.fst h2).symm.trans (congrArg Prod.fst h1))
  simp [pairThreeHoleBlock, MvPolynomial.coeff_monomial, hNot]

lemma pairThreeHoleBlock_pigeonCollision (Fq : Type*) [CommRing Fq] {n : ℕ}
    {i₀ i₁ : Fin (n + 1)} (hLt₀ : i₀ < i₁) {ha hb hc : Fin n}
    (hab : ha ≠ hb) (hac : ha ≠ hc) (hbc : hb ≠ hc)
    {a₁ a₂ : Fin (n + 1)} (hNeA : a₁ ≠ a₂) (j : Fin n) :
    pairThreeHoleBlock Fq i₀ i₁ ha hb hc
      (MvPolynomial.X (a₁, j) * MvPolynomial.X (a₂, j)) = 0 := by
  rcases lt_or_gt_of_ne hNeA with hLt | hGt
  · rw [pairThreeHoleBlock_mul_X_of_lt Fq hLt₀ ha hb hc hLt j j]
    have c1 : ¬ (j = ha ∧ j = hc) := by rintro ⟨rfl, h⟩; exact hac h
    have c2 : ¬ (j = hb ∧ j = ha) := by rintro ⟨rfl, h⟩; exact hab.symm h
    have c3 : ¬ (j = hb ∧ j = hc) := by rintro ⟨rfl, h⟩; exact hbc h
    simp [c1, c2, c3]
  · rw [mul_comm, pairThreeHoleBlock_mul_X_of_lt Fq hLt₀ ha hb hc hGt j j]
    have c1 : ¬ (j = ha ∧ j = hc) := by rintro ⟨rfl, h⟩; exact hac h
    have c2 : ¬ (j = hb ∧ j = ha) := by rintro ⟨rfl, h⟩; exact hab.symm h
    have c3 : ¬ (j = hb ∧ j = hc) := by rintro ⟨rfl, h⟩; exact hbc h
    simp [c1, c2, c3]

lemma pairThreeHoleBlock_restricted_totality (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (i₀ i₁ : Fin (n + 1)) (ha hb hc : Fin n) (i : Fin (n + 1)) :
    pairThreeHoleBlock Fq i₀ i₁ ha hb hc
      (applyPhpRestriction Fq ρ (phpPigeonTotality Fq i)) = 0 := by
  rw [applyPhpRestriction_pigeonTotality]
  by_cases hPig : i ∈ livePigeons ρ
  · simp [hPig, map_sub, map_sum, pairThreeHoleBlock_one, pairThreeHoleBlock_X]
  · simp [hPig]

/-- Crucially, `pairThreeHoleBlock Fq i₀ i₁ ha hb hc` evaluated on `(X p')^ρ * (totality i)^ρ`
depends ONLY on `(i₀, i₁, ha)` and is independent of `(hb, hc)` whenever `ha, hb, hc ∈ liveHoles ρ`
are pairwise distinct! -/
lemma pairThreeHoleBlock_X_mul_restricted_totality (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) {i₀ i₁ : Fin (n + 1)} (hLt₀ : i₀ < i₁)
    {ha hb hc : Fin n}
    (hha : ha ∈ liveHoles ρ) (hhb : hb ∈ liveHoles ρ) (hhc : hc ∈ liveHoles ρ)
    (hab : ha ≠ hb) (hac : ha ≠ hc) (_hbc : hb ≠ hc)
    (p' : PhpVar n) (i : Fin (n + 1)) :
    pairThreeHoleBlock Fq i₀ i₁ ha hb hc
      (applyPhpRestriction Fq ρ (MvPolynomial.X p') *
        applyPhpRestriction Fq ρ (phpPigeonTotality Fq i)) =
      if i ∈ livePigeons ρ ∧ p'.1 ∈ livePigeons ρ ∧ p'.2 ∈ liveHoles ρ ∧
          ((p'.1 = i₀ ∧ i = i₁) ∨ (p'.1 = i₁ ∧ i = i₀)) ∧ p'.2 = ha then
        (-1 : Fq)
      else 0 := by
  rw [applyPhpRestriction_pigeonTotality]
  by_cases hPigI : i ∈ livePigeons ρ
  · simp only [hPigI, ↓reduceIte, true_and]
    dsimp only [applyPhpRestriction]
    rw [MvPolynomial.aeval_X]
    dsimp only [restrictedPhpVar]
    by_cases hSome : ρ.toFun p'.1 = some p'.2
    · have hNotPigP : p'.1 ∉ livePigeons ρ := by rw [mem_livePigeons_iff, hSome]; simp
      simp only [hSome, ↓reduceIte, one_mul, hNotPigP, false_and]
      simpa [applyPhpRestriction_pigeonTotality, hPigI] using
        pairThreeHoleBlock_restricted_totality Fq ρ i₀ i₁ ha hb hc i
    · by_cases hLiveP : p'.1 ∈ livePigeons ρ ∧ p'.2 ∈ liveHoles ρ
      · rcases p' with ⟨i', j'⟩
        rcases hLiveP with ⟨hPigI', hHoleJ'⟩
        simp only [hSome, ↓reduceIte, hPigI', hHoleJ', and_self, true_and, mul_sub, mul_one,
          Finset.mul_sum, map_sub, map_sum, pairThreeHoleBlock_X, zero_sub]
        by_cases hEqI : i' = i
        · subst hEqI
          have hNoPair : ¬ ((i' = i₀ ∧ i' = i₁) ∨ (i' = i₁ ∧ i' = i₀)) := by
            rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact (ne_of_lt hLt₀) (by omega)
          simp only [hNoPair, false_and, ↓reduceIte]
          have hZeroSum : (∑ j ∈ liveHoles ρ,
              pairThreeHoleBlock Fq i₀ i₁ ha hb hc
                (MvPolynomial.X (i', j') * MvPolynomial.X (i', j))) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            exact pairThreeHoleBlock_holeCollision Fq (ne_of_lt hLt₀) ha hb hc i' j' j
          rw [hZeroSum, neg_zero]
        · rcases lt_or_gt_of_ne hEqI with hLt | hGt
          · have hOrIff : ((i' = i₀ ∧ i = i₁) ∨ (i' = i₁ ∧ i = i₀)) ↔ (i' = i₀ ∧ i = i₁) := by
              constructor
              · rintro (h | ⟨rfl, rfl⟩)
                · exact h
                · exfalso; omega
              · exact Or.inl
            simp only [hOrIff]
            have hTerm : ∀ j ∈ liveHoles ρ,
                pairThreeHoleBlock Fq i₀ i₁ ha hb hc
                  (MvPolynomial.X (i', j') * MvPolynomial.X (i, j)) =
                if i' = i₀ ∧ i = i₁ then
                  (if j' = ha ∧ j = hc then 1 else 0) +
                  (if j' = hb ∧ j = ha then 1 else 0) -
                  (if j' = hb ∧ j = hc then 1 else 0)
                else 0 := by
              intro j _
              exact pairThreeHoleBlock_mul_X_of_lt Fq hLt₀ ha hb hc hLt j' j
            rw [Finset.sum_congr rfl hTerm]
            by_cases hPair : i' = i₀ ∧ i = i₁
            · simp only [hPair, ↓reduceIte, true_and]
              by_cases hja : j' = ha
              · rw [hja]
                have hSum1 : (∑ x ∈ liveHoles ρ,
                    ((if ha = ha ∧ x = hc then (1 : Fq) else 0) +
                      (if ha = hb ∧ x = ha then 1 else 0) -
                      (if ha = hb ∧ x = hc then 1 else 0))) = 1 := by
                  rw [Finset.sum_eq_single hc]
                  · simp [hab]
                  · intro j _ hNe; simp [hNe, hab]
                  · intro hAbs; exact absurd hhc hAbs
                rw [hSum1]; simp
              · simp only [hja, ↓reduceIte, false_and, zero_add]
                by_cases hjb : j' = hb
                · rw [hjb]
                  simp only [true_and, Finset.sum_sub_distrib]
                  have hA : (∑ x ∈ liveHoles ρ, if x = ha then (1 : Fq) else 0) = 1 := by
                    rw [Finset.sum_eq_single ha]; · simp
                    · intro j _ hNe; simp [hNe]
                    · intro hAbs; exact absurd hha hAbs
                  have hC : (∑ x ∈ liveHoles ρ, if x = hc then (1 : Fq) else 0) = 1 := by
                    rw [Finset.sum_eq_single hc]; · simp
                    · intro j _ hNe; simp [hNe]
                    · intro hAbs; exact absurd hhc hAbs
                  rw [hA, hC, sub_self, neg_zero]
                · simp [hjb]
            · simp [hPair]
          · have hOrIff : ((i' = i₀ ∧ i = i₁) ∨ (i' = i₁ ∧ i = i₀)) ↔ (i' = i₁ ∧ i = i₀) := by
              constructor
              · rintro (⟨rfl, rfl⟩ | h)
                · exfalso; omega
                · exact h
              · exact Or.inr
            simp only [hOrIff]
            have hTerm : ∀ j ∈ liveHoles ρ,
                pairThreeHoleBlock Fq i₀ i₁ ha hb hc
                  (MvPolynomial.X (i', j') * MvPolynomial.X (i, j)) =
                if i = i₀ ∧ i' = i₁ then
                  (if j = ha ∧ j' = hc then 1 else 0) +
                  (if j = hb ∧ j' = ha then 1 else 0) -
                  (if j = hb ∧ j' = hc then 1 else 0)
                else 0 := by
              intro j _
              rw [mul_comm]
              exact pairThreeHoleBlock_mul_X_of_lt Fq hLt₀ ha hb hc hGt j j'
            rw [Finset.sum_congr rfl hTerm]
            by_cases hPair : i' = i₁ ∧ i = i₀
            · rcases hPair with ⟨rfl, rfl⟩
              simp only [and_self, ↓reduceIte, true_and]
              by_cases hja : j' = ha
              · rw [hja]
                have hSum1 : (∑ x ∈ liveHoles ρ,
                    ((if x = ha ∧ ha = hc then (1 : Fq) else 0) +
                      (if x = hb ∧ ha = ha then 1 else 0) -
                      (if x = hb ∧ ha = hc then 1 else 0))) = 1 := by
                  rw [Finset.sum_eq_single hb]
                  · simp [hac]
                  · intro j _ hNe; simp [hNe, hac]
                  · intro hAbs; exact absurd hhb hAbs
                rw [hSum1]; simp
              · simp only [hja, ↓reduceIte, and_false, add_zero]
                by_cases hjc : j' = hc
                · rw [hjc]
                  simp only [and_true, Finset.sum_sub_distrib]
                  have hA : (∑ x ∈ liveHoles ρ, if x = ha then (1 : Fq) else 0) = 1 := by
                    rw [Finset.sum_eq_single ha]; · simp
                    · intro j _ hNe; simp [hNe]
                    · intro hAbs; exact absurd hha hAbs
                  have hB : (∑ x ∈ liveHoles ρ, if x = hb then (1 : Fq) else 0) = 1 := by
                    rw [Finset.sum_eq_single hb]; · simp
                    · intro j _ hNe; simp [hNe]
                    · intro hAbs; exact absurd hhb hAbs
                  rw [hA, hB, sub_self, neg_zero]
                · simp [hjc]
            · have hNotSwap : ¬ (i = i₀ ∧ i' = i₁) := fun h => hPair ⟨h.2, h.1⟩
              simp [hPair, hNotSwap]
      · have hNotCond : ¬ (p'.1 ∈ livePigeons ρ ∧ p'.2 ∈ liveHoles ρ ∧
            ((p'.1 = i₀ ∧ i = i₁) ∨ (p'.1 = i₁ ∧ i = i₀)) ∧ p'.2 = ha) :=
          fun h => hLiveP ⟨h.1, h.2.1⟩
        simp [hSome, hLiveP, hNotCond]
  · simp [hPigI]

/-- **Four-Hole Single-Pair Selective Degree-Two Design `L_sel ∈ Des(n, 2)^ρ`**:
uses `{h₀, h₂, h₃}` on all live-pigeon pairs except `(i₀, i₁)` (`i₀ < i₁`), where it swaps in
`{h₀, h₁, h₂}`. Valid and division-free over **every** field `Fq` (including characteristic `2`,
avoiding the `C(5, 2) = 10 ≡ 0 (mod 2)` parity cancellation of symmetric designs). -/
noncomputable def selectiveDegreeTwoPhpDesign (Fq : Type*) [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (i₀ i₁ : Fin (n + 1)) (h₀ h₁ h₂ h₃ : Fin n) :
    MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq :=
  explicitDegreeTwoPhpDesign Fq ρ h₀ h₂ h₃ +
    (pairThreeHoleBlock Fq i₀ i₁ h₀ h₁ h₂ - pairThreeHoleBlock Fq i₀ i₁ h₀ h₂ h₃)

theorem isPhpRestrictedDesign_selectiveDegreeTwoPhpDesign {Fq : Type*} [Field Fq] {n m : ℕ}
    (hn : 1 ≤ n) (ρ : PhpRestriction n m)
    {i₀ i₁ : Fin (n + 1)} (hLt₀ : i₀ < i₁)
    {h₀ h₁ h₂ h₃ : Fin n}
    (hh₀ : h₀ ∈ liveHoles ρ) (hh₁ : h₁ ∈ liveHoles ρ)
    (hh₂ : h₂ ∈ liveHoles ρ) (hh₃ : h₃ ∈ liveHoles ρ)
    (h₀₁ : h₀ ≠ h₁) (h₀₂ : h₀ ≠ h₂) (h₀₃ : h₀ ≠ h₃)
    (h₁₂ : h₁ ≠ h₂) (h₂₃ : h₂ ≠ h₃) :
    IsPhpRestrictedDesign 2 ρ (selectiveDegreeTwoPhpDesign Fq ρ i₀ i₁ h₀ h₁ h₂ h₃) := by
  refine ⟨?_, ?_⟩
  · simp [selectiveDegreeTwoPhpDesign, explicitDegreeTwoPhpDesign_one, pairThreeHoleBlock_one]
  · intro v hv
    dsimp only [selectiveDegreeTwoPhpDesign]
    rw [LinearMap.add_apply,
      explicitDegreeTwoPhpDesign_vanishes_on_restrictedPc hn ρ hh₀ hh₂ hh₃ h₀₂ h₀₃ h₂₃ hv,
      zero_add]
    let ΔL := pairThreeHoleBlock Fq i₀ i₁ h₀ h₁ h₂ - pairThreeHoleBlock Fq i₀ i₁ h₀ h₂ h₃
    rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
    change (ΔL.comp (applyPhpRestriction Fq ρ).toLinearMap) u = 0
    rw [← LinearMap.mem_ker]
    have hSpanLe : phpPcSubspace Fq n 2 ≤
        LinearMap.ker (ΔL.comp (applyPhpRestriction Fq ρ).toLinearMap) := by
      refine Submodule.span_le.mpr ?_
      rintro q ⟨f, hf, g, hDeg, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      change ΔL (applyPhpRestriction Fq ρ (g * f)) = 0
      have hApplyCSmul : ∀ (c : Fq) (x : MvPolynomial (PhpVar n) Fq),
          applyPhpRestriction Fq ρ (MvPolynomial.C c) * x = c • x := by
        intro c x
        rw [show applyPhpRestriction Fq ρ (MvPolynomial.C c) = algebraMap Fq _ c from
          MvPolynomial.aeval_C (restrictedPhpVar Fq ρ) c, ← Algebra.smul_def]
      by_cases hg : g = 0
      · subst hg; simp
      · rcases hf with (⟨a₁, a₂, j, hNe, rfl⟩ | ⟨i, j₁, j₂, hNe, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩)
        · have hDegG : g.totalDegree = 0 :=
            totalDegree_eq_zero_of_mul_expPair_le_two hg (a₁, j) (a₂, j) hDeg
          rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum, map_sum]
          refine Finset.sum_eq_zero fun e he => ?_
          have heDeg : e.sum (fun _ v => v) = 0 := by
            have hLe := MvPolynomial.le_totalDegree he; omega
          rcases monomial_eq_one_or_X_of_degree_le_one (by omega : e.sum (fun _ v => v) ≤ 1) with
            rfl | ⟨p', rfl⟩
          · rw [MvPolynomial.monomial_zero', map_mul, hApplyCSmul, map_smul,
              applyPhpRestriction_pigeonCollision Fq ρ hNe j]
            split_ifs
            · simp [ΔL, pairThreeHoleBlock_pigeonCollision Fq hLt₀ h₀₁ h₀₂ h₁₂ hNe j,
                pairThreeHoleBlock_pigeonCollision Fq hLt₀ h₀₂ h₀₃ h₂₃ hNe j]
            · simp
          · simp [expSingle] at heDeg
        · have hDegG : g.totalDegree = 0 :=
            totalDegree_eq_zero_of_mul_expPair_le_two hg (i, j₁) (i, j₂) hDeg
          rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum, map_sum]
          refine Finset.sum_eq_zero fun e he => ?_
          have heDeg : e.sum (fun _ v => v) = 0 := by
            have hLe := MvPolynomial.le_totalDegree he; omega
          rcases monomial_eq_one_or_X_of_degree_le_one (by omega : e.sum (fun _ v => v) ≤ 1) with
            rfl | ⟨p', rfl⟩
          · rw [MvPolynomial.monomial_zero', map_mul, hApplyCSmul, map_smul,
              applyPhpRestriction_holeCollision Fq ρ i hNe]
            split_ifs
            · simp [ΔL, pairThreeHoleBlock_holeCollision Fq (ne_of_lt hLt₀)]
            · simp
          · simp [expSingle] at heDeg
        · have hDegG : g.totalDegree ≤ 1 :=
            totalDegree_le_one_of_mul_pigeonTotality_le_two hn hg i hDeg
          rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum, map_sum]
          refine Finset.sum_eq_zero fun e he => ?_
          have heDeg : e.sum (fun _ v => v) ≤ 1 := le_trans (MvPolynomial.le_totalDegree he) hDegG
          rcases monomial_eq_one_or_X_of_degree_le_one heDeg with rfl | ⟨p', rfl⟩
          · rw [MvPolynomial.monomial_zero', map_mul, hApplyCSmul, map_smul]
            simp [ΔL, pairThreeHoleBlock_restricted_totality]
          · have hMon : MvPolynomial.monomial (expSingle p') (g.coeff (expSingle p')) =
                MvPolynomial.C (g.coeff (expSingle p')) * MvPolynomial.X p' := by
              rw [X_eq_monomial_expSingle, MvPolynomial.C_mul_monomial, mul_one]
            rw [hMon, mul_assoc, map_mul, hApplyCSmul, map_smul, map_mul]
            change g.coeff (expSingle p') •
              ΔL (applyPhpRestriction Fq ρ (MvPolynomial.X p') *
                applyPhpRestriction Fq ρ (phpPigeonTotality Fq i)) = 0
            dsimp only [ΔL]
            rw [LinearMap.sub_apply,
              pairThreeHoleBlock_X_mul_restricted_totality Fq ρ hLt₀ hh₀ hh₁ hh₂ h₀₁ h₀₂ h₁₂ p' i,
              pairThreeHoleBlock_X_mul_restricted_totality Fq ρ hLt₀ hh₀ hh₂ hh₃ h₀₂ h₀₃ h₂₃ p' i,
              sub_self, smul_zero]
        · have hDegG : g.totalDegree = 0 :=
            totalDegree_eq_zero_of_mul_boolAxiom_le_two hg p hDeg
          rw [MvPolynomial.as_sum g, Finset.sum_mul, map_sum, map_sum]
          refine Finset.sum_eq_zero fun e he => ?_
          have heDeg : e.sum (fun _ v => v) = 0 := by
            have hLe := MvPolynomial.le_totalDegree he; omega
          rcases monomial_eq_one_or_X_of_degree_le_one (by omega : e.sum (fun _ v => v) ≤ 1) with
            rfl | ⟨p', rfl⟩
          · rw [MvPolynomial.monomial_zero', map_mul, hApplyCSmul, map_smul,
              applyPhpRestriction_boolAxiom Fq ρ p]
            split_ifs
            · simp [ΔL, phpBoolAxiom, map_sub, pairThreeHoleBlock_X_sq Fq (ne_of_lt hLt₀),
                pairThreeHoleBlock_X]
            · simp
          · simp [expSingle] at heDeg
    exact hSpanLe hu

/-- Over **every** field `Fq`, `(phpHoleSum Fq h₀, phpHoleSum Fq h₁)` is a genuine degree-`≤ 2`
conflict pair for `(ρ, selectiveDegreeTwoPhpDesign Fq ρ i₀ i₁ h₀ h₁ h₂ h₃)`. -/
theorem isPhpConflictPair_phpHoleSum_selectiveDegreeTwoPhpDesign
    {Fq : Type*} [Field Fq] {n m : ℕ} (ρ : PhpRestriction n m)
    {i₀ i₁ : Fin (n + 1)} (hi₀ : i₀ ∈ livePigeons ρ) (hi₁ : i₁ ∈ livePigeons ρ) (hLt₀ : i₀ < i₁)
    {h₀ h₁ h₂ h₃ : Fin n}
    (hh₀ : h₀ ∈ liveHoles ρ) (hh₁ : h₁ ∈ liveHoles ρ)
    (h₀₁ : h₀ ≠ h₁) (h₀₂ : h₀ ≠ h₂) (h₁₂ : h₁ ≠ h₂) (h₁₃ : h₁ ≠ h₃) :
    isPhpConflictPair 2 ρ (selectiveDegreeTwoPhpDesign Fq ρ i₀ i₁ h₀ h₁ h₂ h₃)
      (phpHoleSum Fq h₀) (phpHoleSum Fq h₁) := by
  refine ⟨totalDegree_phpHoleSum_mul_le_two Fq h₀ h₁, ?_⟩
  let L := selectiveDegreeTwoPhpDesign Fq ρ i₀ i₁ h₀ h₁ h₂ h₃
  have hEvalG₁ : L (applyPhpRestriction Fq ρ (phpHoleSum Fq h₁)) = 0 := by
    rw [applyPhpRestriction_phpHoleSum_of_liveHole Fq ρ hh₁, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [L, selectiveDegreeTwoPhpDesign, explicitDegreeTwoPhpDesign_X, h₀₁.symm,
      pairThreeHoleBlock_X]
  have hBaseZero : ∀ a b : Fin (n + 1),
      explicitDegreeTwoPhpDesign Fq ρ h₀ h₂ h₃
        (MvPolynomial.X (a, h₀) * MvPolynomial.X (b, h₁)) = 0 := by
    intro a b
    by_cases hEq : a = b
    · subst hEq
      exact explicitDegreeTwoPhpDesign_holeCollision Fq ρ h₀ h₂ h₃ a h₀₁
    · rcases lt_or_gt_of_ne hEq with hLt | hGt
      · rw [explicitDegreeTwoPhpDesign_mul_X_of_lt Fq ρ h₀ h₂ h₃ hLt h₀ h₁]
        simp [h₁₃, h₀₁.symm]
      · rw [mul_comm, explicitDegreeTwoPhpDesign_mul_X_of_lt Fq ρ h₀ h₂ h₃ hGt h₁ h₀]
        simp [h₀₁.symm, h₁₂]
  have hBlockTwoZero : ∀ a b : Fin (n + 1),
      pairThreeHoleBlock Fq i₀ i₁ h₀ h₂ h₃
        (MvPolynomial.X (a, h₀) * MvPolynomial.X (b, h₁)) = 0 := by
    intro a b
    by_cases hEq : a = b
    · subst hEq
      exact pairThreeHoleBlock_holeCollision Fq (ne_of_lt hLt₀) h₀ h₂ h₃ a h₀ h₁
    · rcases lt_or_gt_of_ne hEq with hLt | hGt
      · rw [pairThreeHoleBlock_mul_X_of_lt Fq hLt₀ h₀ h₂ h₃ hLt h₀ h₁]
        simp [h₁₃, h₀₁.symm]
      · rw [mul_comm, pairThreeHoleBlock_mul_X_of_lt Fq hLt₀ h₀ h₂ h₃ hGt h₁ h₀]
        simp [h₀₁.symm, h₁₂]
  have hBlockOneEval : ∀ a b : Fin (n + 1),
      pairThreeHoleBlock Fq i₀ i₁ h₀ h₁ h₂
        (MvPolynomial.X (a, h₀) * MvPolynomial.X (b, h₁)) =
      if a = i₁ ∧ b = i₀ then 1 else 0 := by
    intro a b
    by_cases hEq : a = b
    · subst hEq
      have hNot : ¬ (a = i₁ ∧ a = i₀) := by rintro ⟨rfl, h⟩; exact (ne_of_lt hLt₀) h.symm
      rw [pairThreeHoleBlock_holeCollision Fq (ne_of_lt hLt₀) h₀ h₁ h₂ a h₀ h₁]
      simp [hNot]
    · rcases lt_or_gt_of_ne hEq with hLt | hGt
      · have hNot : ¬ (a = i₁ ∧ b = i₀) := by rintro ⟨rfl, rfl⟩; omega
        rw [pairThreeHoleBlock_mul_X_of_lt Fq hLt₀ h₀ h₁ h₂ hLt h₀ h₁]
        simp [hNot, h₁₂, h₀₁]
      · rw [mul_comm, pairThreeHoleBlock_mul_X_of_lt Fq hLt₀ h₀ h₁ h₂ hGt h₁ h₀]
        by_cases hHit : b = i₀ ∧ a = i₁
        · rcases hHit with ⟨rfl, rfl⟩
          simp [h₀₁.symm, h₀₂]
        · have hHit' : ¬ (a = i₁ ∧ b = i₀) := fun h => hHit ⟨h.2, h.1⟩
          simp [hHit, hHit']
  have hEvalProd : L (applyPhpRestriction Fq ρ (phpHoleSum Fq h₀ * phpHoleSum Fq h₁)) = 1 := by
    rw [map_mul, applyPhpRestriction_phpHoleSum_of_liveHole Fq ρ hh₀,
      applyPhpRestriction_phpHoleSum_of_liveHole Fq ρ hh₁, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [map_sum]
    simp_rw [map_sum]
    have hSimp : ∀ a ∈ livePigeons ρ,
        (∑ b ∈ livePigeons ρ, L (MvPolynomial.X (a, h₀) * MvPolynomial.X (b, h₁))) =
          if a = i₁ then 1 else 0 := by
      intro a _
      have hInner : ∀ b ∈ livePigeons ρ,
          L (MvPolynomial.X (a, h₀) * MvPolynomial.X (b, h₁)) =
            if a = i₁ ∧ b = i₀ then 1 else 0 := by
        intro b _
        dsimp only [L, selectiveDegreeTwoPhpDesign]
        rw [LinearMap.add_apply, LinearMap.sub_apply, hBaseZero, hBlockTwoZero, hBlockOneEval]
        ring
      rw [Finset.sum_congr rfl hInner]
      by_cases ha : a = i₁
      · subst ha
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hNe; simp [hNe]
        · intro hAbs; exact absurd hi₀ hAbs
      · simp [ha]
    rw [Finset.sum_congr rfl hSimp, Finset.sum_eq_single i₁]
    · simp
    · intro a _ hNe; simp [hNe]
    · intro hAbs; exact absurd hi₁ hAbs
  change L (applyPhpRestriction Fq ρ (phpHoleSum Fq h₀)) *
      L (applyPhpRestriction Fq ρ (phpHoleSum Fq h₁)) ≠
    L (applyPhpRestriction Fq ρ (phpHoleSum Fq h₀ * phpHoleSum Fq h₁))
  rw [hEvalG₁, mul_zero, hEvalProd]
  exact zero_ne_one

/-- For every `4 ≤ n`, every pair of distinct holes `j₀ ≠ j₁`, and every `5`-element pigeon subset
`D ⊆ Fin (n + 1)`, there exists `ρ ∈ PhpRestriction n 4` (`Res(n, 2)`) whose live pigeons equal `D`
and whose live holes contain `{j₀, j₁}` along with two further distinct holes `h₂, h₃`. -/
lemma exists_phpRestriction_with_livePigeons_and_four_liveHoles {n : ℕ} (hn : 4 ≤ n)
    {j₀ j₁ : Fin n} (h₀₁ : j₀ ≠ j₁) (D : Finset (Fin (n + 1))) (hCardD : D.card = 5) :
    ∃ (ρ : PhpRestriction n 4) (h₂ h₃ : Fin n),
      livePigeons ρ = D ∧
        j₀ ∈ liveHoles ρ ∧ j₁ ∈ liveHoles ρ ∧ h₂ ∈ liveHoles ρ ∧ h₃ ∈ liveHoles ρ ∧
        j₀ ≠ h₂ ∧ j₀ ≠ h₃ ∧ j₁ ≠ h₂ ∧ j₁ ≠ h₃ ∧ h₂ ≠ h₃ := by
  classical
  let rem₁ := ((Finset.univ : Finset (Fin n)).erase j₀).erase j₁
  have hj₁InErase : j₁ ∈ (Finset.univ : Finset (Fin n)).erase j₀ :=
    Finset.mem_erase.mpr ⟨h₀₁.symm, Finset.mem_univ j₁⟩
  have hCardRem₁ : rem₁.card = n - 2 := by
    dsimp only [rem₁]
    rw [Finset.card_erase_of_mem hj₁InErase, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hPos₁ : 0 < rem₁.card := by omega
  rcases Finset.card_pos.mp hPos₁ with ⟨h₂, hh₂Mem⟩
  have hj₁h₂ : j₁ ≠ h₂ := (Finset.ne_of_mem_erase hh₂Mem).symm
  have hj₀h₂ : j₀ ≠ h₂ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hh₂Mem)).symm
  let rem₂ := rem₁.erase h₂
  have hPos₂ : 0 < rem₂.card := by
    rw [Finset.card_erase_of_mem hh₂Mem, hCardRem₁]; omega
  rcases Finset.card_pos.mp hPos₂ with ⟨h₃, hh₃Mem⟩
  have hh₂h₃ : h₂ ≠ h₃ := (Finset.ne_of_mem_erase hh₃Mem).symm
  have hh₃InRem₁ : h₃ ∈ rem₁ := Finset.mem_of_mem_erase hh₃Mem
  have hj₁h₃ : j₁ ≠ h₃ := (Finset.ne_of_mem_erase hh₃InRem₁).symm
  have hj₀h₃ : j₀ ≠ h₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hh₃InRem₁)).symm
  let R : Finset (Fin n) := {j₀, j₁, h₂, h₃}
  have hCardR : R.card = 4 := by
    dsimp only [R]
    rw [Finset.card_insert_of_notMem (by simp [h₀₁, hj₀h₂, hj₀h₃]),
      Finset.card_insert_of_notMem (by simp [hj₁h₂, hj₁h₃]),
      Finset.card_insert_of_notMem (by simp [hh₂h₃]),
      Finset.card_singleton]
  let domP : Finset (Fin (n + 1)) := Finset.univ \ D
  let imgH : Finset (Fin n) := Finset.univ \ R
  have hCardDomP : domP.card = n - 4 := by
    dsimp only [domP]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ,
      Fintype.card_fin, hCardD]
    omega
  have hCardImgH : imgH.card = n - 4 := by
    dsimp only [imgH]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
      Fintype.card_fin, hCardR]
  let bij : domP ≃ imgH := Finset.equivOfCardEq (hCardDomP.trans hCardImgH.symm)
  let f : Fin (n + 1) → Option (Fin n) :=
    fun i => if hi : i ∈ domP then some (bij ⟨i, hi⟩).1 else none
  have hInj : ∀ (a₁ a₂ : Fin (n + 1)) (j : Fin n),
      f a₁ = some j → f a₂ = some j → a₁ = a₂ := by
    intro a₁ a₂ j h₁ h₂
    dsimp only [f] at h₁ h₂
    split_ifs at h₁ with ha₁
    split_ifs at h₂ with ha₂
    have hVal : (bij ⟨a₁, ha₁⟩).1 = (bij ⟨a₂, ha₂⟩).1 :=
      (Option.some.inj h₁).trans (Option.some.inj h₂).symm
    have hSub : (⟨a₁, ha₁⟩ : domP) = ⟨a₂, ha₂⟩ := bij.injective (Subtype.ext hVal)
    exact congrArg Subtype.val hSub
  have hLiveHolesEq : (Finset.univ : Finset (Fin n)).filter
      (fun j => ∀ i : Fin (n + 1), f i ≠ some j) = R := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hAll
      by_contra hjNotR
      have hjImg : j ∈ imgH := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjNotR⟩
      let iSub := bij.symm ⟨j, hjImg⟩
      have hHit : f iSub.1 = some j := by
        dsimp only [f]
        split_ifs with hMem
        · have hEq : (⟨iSub.1, hMem⟩ : domP) = iSub := Subtype.ext rfl
          rw [hEq]
          simp [iSub]
        · exact absurd iSub.2 hMem
      exact hAll iSub.1 hHit
    · intro hjR i hSome
      dsimp only [f] at hSome
      split_ifs at hSome with hi
      have hInImg : (bij ⟨i, hi⟩).1 ∈ imgH := (bij ⟨i, hi⟩).2
      rw [Option.some.inj hSome] at hInImg
      exact (Finset.mem_sdiff.mp hInImg).2 hjR
  let ρ : PhpRestriction n 4 :=
    { toFun := f
      injective' := hInj
      card_liveHoles' := by rw [hLiveHolesEq, hCardR] }
  have hLiveHolesRho : liveHoles ρ = R := hLiveHolesEq
  have hLivePigeonsRho : livePigeons ρ = D := by
    ext i
    simp only [livePigeons, Finset.mem_filter, Finset.mem_univ, true_and, ρ, f, domP,
      Finset.mem_sdiff]
    by_cases hiD : i ∈ D
    · simp [hiD]
    · simp [hiD]
  refine ⟨ρ, h₂, h₃, hLivePigeonsRho, ?_, ?_, ?_, ?_, hj₀h₂, hj₀h₃, hj₁h₂, hj₁h₃, hh₂h₃⟩
  · rw [hLiveHolesRho]; simp [R]
  · rw [hLiveHolesRho]; simp [R]
  · rw [hLiveHolesRho]; simp [R]
  · rw [hLiveHolesRho]; simp [R]

lemma exists_two_lt_in_finset {n : ℕ} {D : Finset (Fin (n + 1))} (hCard : 2 ≤ D.card) :
    ∃ i₀ i₁ : Fin (n + 1), i₀ ∈ D ∧ i₁ ∈ D ∧ i₀ < i₁ := by
  classical
  have hPos0 : 0 < D.card := by omega
  rcases Finset.card_pos.mp hPos0 with ⟨a, ha⟩
  have hPos1 : 0 < (D.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  rcases Finset.card_pos.mp hPos1 with ⟨b, hbMem⟩
  have hb : b ∈ D := Finset.mem_of_mem_erase hbMem
  have hNe : b ≠ a := Finset.ne_of_mem_erase hbMem
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · exact ⟨b, a, hb, ha, hLt⟩
  · exact ⟨a, b, ha, hb, hGt⟩

/-- **Mandatory Query-Retention Lower Bound for ALL Krajíček Lemma 4.4 Trees (`n - 3 ≤ |Fq|^e`)**:
over **every** finite field `Fq`, for every `4 ≤ n`, every `j₀ ≠ j₁`, and **every** depth-`e`
search tree `T'` satisfying Krajíček's Lemma 4.4 specification on `(phpHoleSum Fq j₀, phpHoleSum Fq j₁)`
over `Res(n, 2)` (`PhpRestriction n 4`), `n - 3 ≤ |Fq|^e` (hence `T'` cannot delete its `Ω(log n)`
queries as a constant-label tree can). -/
theorem lemmaFourTree_depth_unprunable_lower_bound
    {Fq : Type*} [Field Fq] [Fintype Fq] {n e : ℕ}
    (hn : 4 ≤ n) {j₀ j₁ : Fin n} (h₀₁ : j₀ ≠ j₁) (T' : PhpSearchTree Fq n e)
    (hLemmaFour : SatisfiesKrajicekLemmaFour (m := 4) 2
      (phpHoleSum Fq j₀) (phpHoleSum Fq j₁) T') :
    n - 3 ≤ (Fintype.card Fq) ^ e := by
  classical
  let leafPigeons : Finset (Fin (n + 1)) :=
    (Finset.univ : Finset (Fin e → Fq)).image (fun P => (phpTreeLabel T' P).1)
  have hCardLePow : leafPigeons.card ≤ (Fintype.card Fq) ^ e := by
    calc
      leafPigeons.card ≤ (Finset.univ : Finset (Fin e → Fq)).card := Finset.card_image_le
      _ = (Fintype.card Fq) ^ e := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  suffices hGe : n - 3 ≤ leafPigeons.card from le_trans hGe hCardLePow
  by_contra hLt
  have hComplCard : 5 ≤ ((Finset.univ : Finset (Fin (n + 1))) \ leafPigeons).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ leafPigeons), Finset.card_univ,
      Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hComplCard with ⟨D, hDSub, hDCard⟩
  rcases exists_phpRestriction_with_livePigeons_and_four_liveHoles hn h₀₁ D hDCard with
    ⟨ρ, h₂, h₃, hLiveP, hj₀H, hj₁H, hh₂H, hh₃H, hj₀₂, hj₀₃, hj₁₂, hj₁₃, hh₂₃⟩
  rcases exists_two_lt_in_finset (D := D) (by omega) with ⟨i₀, i₁, hi₀D, hi₁D, hLt₀⟩
  have hi₀P : i₀ ∈ livePigeons ρ := by rwa [hLiveP]
  have hi₁P : i₁ ∈ livePigeons ρ := by rwa [hLiveP]
  let L := selectiveDegreeTwoPhpDesign Fq ρ i₀ i₁ j₀ j₁ h₂ h₃
  have hDes : IsPhpRestrictedDesign 2 ρ L :=
    isPhpRestrictedDesign_selectiveDegreeTwoPhpDesign (by omega) ρ hLt₀
      hj₀H hj₁H hh₂H hh₃H h₀₁ hj₀₂ hj₀₃ hj₁₂ hh₂₃
  have hConf : isPhpConflictPair 2 ρ L (phpHoleSum Fq j₀) (phpHoleSum Fq j₁) :=
    isPhpConflictPair_phpHoleSum_selectiveDegreeTwoPhpDesign ρ hi₀P hi₁P hLt₀
      hj₀H hj₁H h₀₁ hj₀₂ hj₁₂ hj₁₃
  have hOutLive := (hLemmaFour ρ L hDes hConf).1
  rw [hLiveP] at hOutLive
  have hOutInLeaf : (evalPhpSearchTree ρ L T').1 ∈ leafPigeons := by
    rw [← phpTreeLabel_evalPhpTreePath ρ L T']
    exact Finset.mem_image.mpr ⟨evalPhpTreePath ρ L T', Finset.mem_univ _, rfl⟩
  exact (Finset.mem_sdiff.mp (hDSub hOutLive)).2 hOutInLeaf

/-! ## Section 7: Literal Unpadded Lemma 4.4 Binary-Search Tree and §6 `Ω(1)` Refutation -/

/-- Partial column-sum polynomial `∑_{lo ≤ i < hi} x_{i, j₀}` used in Krajíček's Lemma 4.4
binary search (`arXiv:2609.35927`, lines 589–594). -/
noncomputable def phpHoleIntervalSum (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ : Fin n) (lo hi : ℕ) : MvPolynomial (PhpVar n) Fq :=
  ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => lo ≤ i.1 ∧ i.1 < hi),
    MvPolynomial.X (i, j₀)

lemma phpPathQueries_query_zero {Fq : Type*} [CommRing Fq] {n e : ℕ}
    (g : MvPolynomial (PhpVar n) Fq) (child : Fq → PhpSearchTree Fq n e)
    (P : Fin (e + 1) → Fq) :
    phpPathQueries (.query g child) P 0 = g := rfl

lemma phpPathQueries_query_succ {Fq : Type*} [CommRing Fq] {n e : ℕ}
    (g : MvPolynomial (PhpVar n) Fq) (child : Fq → PhpSearchTree Fq n e)
    (P : Fin (e + 1) → Fq) (j : Fin e) :
    phpPathQueries (.query g child) P j.succ =
      phpPathQueries (child (P 0)) (tailPhpPath P) j := rfl

lemma evalPhpSearchTree_query {Fq : Type*} [CommRing Fq] {n m e : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq)
    (g : MvPolynomial (PhpVar n) Fq) (child : Fq → PhpSearchTree Fq n e) :
    evalPhpSearchTree ρ L (.query g child) =
      evalPhpSearchTree ρ L (child (L (applyPhpRestriction Fq ρ g))) := rfl

lemma phpTreeLabel_query {Fq : Type*} [CommRing Fq] {n e : ℕ}
    (g : MvPolynomial (PhpVar n) Fq) (child : Fq → PhpSearchTree Fq n e)
    (P : Fin (e + 1) → Fq) :
    phpTreeLabel (.query g child) P = phpTreeLabel (child (P 0)) (tailPhpPath P) := rfl

lemma phpHoleIntervalSum_zero_full (Fq : Type*) [CommRing Fq] {n : ℕ} (j₀ : Fin n) :
    phpHoleIntervalSum Fq j₀ 0 (n + 1) = phpHoleSum Fq j₀ := by
  dsimp only [phpHoleIntervalSum, phpHoleSum]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp

lemma phpHoleIntervalSum_eq_zero_of_le (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ : Fin n) {lo hi : ℕ} (hLe : hi ≤ lo) :
    phpHoleIntervalSum Fq j₀ lo hi = 0 := by
  dsimp only [phpHoleIntervalSum]
  refine Finset.sum_eq_zero fun i hiMem => ?_
  have hBounds := (Finset.mem_filter.mp hiMem).2
  omega

lemma phpHoleIntervalSum_split (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ : Fin n) {lo mid hi : ℕ} (hLoMid : lo ≤ mid) (hMidHi : mid ≤ hi) :
    phpHoleIntervalSum Fq j₀ lo hi =
      phpHoleIntervalSum Fq j₀ lo mid + phpHoleIntervalSum Fq j₀ mid hi := by
  dsimp only [phpHoleIntervalSum]
  have hDisj : Disjoint
      ((Finset.univ : Finset (Fin (n + 1))).filter (fun i => lo ≤ i.1 ∧ i.1 < mid))
      ((Finset.univ : Finset (Fin (n + 1))).filter (fun i => mid ≤ i.1 ∧ i.1 < hi)) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    have b₁ := (Finset.mem_filter.mp h₁).2
    have b₂ := (Finset.mem_filter.mp h₂).2
    omega
  rw [← Finset.sum_union hDisj]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  omega

lemma phpHoleIntervalSum_singleton (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ : Fin n) {lo : ℕ} (hLt : lo < n + 1) :
    phpHoleIntervalSum Fq j₀ lo (lo + 1) = MvPolynomial.X (⟨lo, hLt⟩, j₀) := by
  dsimp only [phpHoleIntervalSum]
  have hEqSing : ((Finset.univ : Finset (Fin (n + 1))).filter
      (fun i => lo ≤ i.1 ∧ i.1 < lo + 1)) = {⟨lo, hLt⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hEqSing, Finset.sum_singleton]

lemma totalDegree_phpHoleIntervalSum_le_one (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ : Fin n) (lo hi : ℕ) :
    (phpHoleIntervalSum Fq j₀ lo hi).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le (fun i _ => totalDegree_X_le_one Fq (i, j₀))

lemma applyPhpRestriction_phpHoleIntervalSum_of_not_liveHole (Fq : Type*) [CommRing Fq]
    {n m : ℕ} (ρ : PhpRestriction n m) {j₀ : Fin n} (hj₀ : j₀ ∉ liveHoles ρ) (lo hi : ℕ) :
    ∃ c : Fq, applyPhpRestriction Fq ρ (phpHoleIntervalSum Fq j₀ lo hi) = MvPolynomial.C c := by
  refine ⟨∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => lo ≤ i.1 ∧ i.1 < hi),
    collapsedPhpScalar Fq ρ (i, j₀), ?_⟩
  simp only [phpHoleIntervalSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [applyPhpRestriction]
  rw [MvPolynomial.aeval_X]
  exact restrictedPhpVar_eq_C_of_not_live Fq ρ (p := (i, j₀)) (fun h => hj₀ h.2)

/-- Recursive `k`-step binary-search subtree of depth `2 * k` from Krajíček's Lemma 4.4:
given the root evaluation `v₁ = ω(phpHoleSum Fq j₁)`, bisects `[lo, hi)` by querying
`uLeft = phpHoleIntervalSum Fq j₀ lo mid` and `uLeft * phpHoleSum Fq j₁` (both of degree `≤ 2`). -/
noncomputable def lemmaFourBisectTree (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (v₁ : Fq) :
    ∀ (k lo hi : ℕ), lo < hi → hi ≤ n + 1 → PhpSearchTree Fq n (2 * k)
  | 0, lo, _, hLt, hHi => .leaf (⟨lo, Nat.lt_of_lt_of_le hLt hHi⟩, j₀)
  | k + 1, lo, hi, hLt, hHi =>
      let mid := (lo + hi) / 2
      let uLeft := phpHoleIntervalSum Fq j₀ lo mid
      .query uLeft (fun aU =>
        .query (uLeft * phpHoleSum Fq j₁) (fun aProd => by
          classical
          exact
            if hLeft : aProd ≠ aU * v₁ ∧ lo < mid then
              lemmaFourBisectTree Fq j₀ j₁ v₁ k lo mid hLeft.2 (by omega)
            else
              lemmaFourBisectTree Fq j₀ j₁ v₁ k mid hi (by omega) hHi))

/-- **Literal Unpadded Krajíček Lemma 4.4 Binary-Search Tree (`PhpSearchTree Fq n (2 * k + 1)`)**:
queries `phpHoleSum Fq j₁` at the root, then performs `k` bisection rounds (`2^k ≥ n + 1`) to
isolate a live variable `(i, j₀) ∈ D^ρ × R^ρ` whenever `(phpHoleSum Fq j₀, phpHoleSum Fq j₁)`
is a conflict pair for `ω = (ρ, L)`. -/
noncomputable def lemmaFourHoleSumTree (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (k : ℕ) : PhpSearchTree Fq n (2 * k + 1) :=
  .query (phpHoleSum Fq j₁) (fun v₁ =>
    lemmaFourBisectTree Fq j₀ j₁ v₁ k 0 (n + 1) (Nat.zero_lt_succ n) (le_refl (n + 1)))

lemma lemmaFourBisectTree_queries_totalDegree_le_two {Fq : Type*} [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (v₁ : Fq) :
    ∀ (k lo hi : ℕ) (hLt : lo < hi) (hHi : hi ≤ n + 1)
      (P : Fin (2 * k) → Fq) (t : Fin (2 * k)),
      (phpPathQueries (lemmaFourBisectTree Fq j₀ j₁ v₁ k lo hi hLt hHi) P t).totalDegree ≤ 2
  | 0, _, _, _, _, _, t => t.elim0
  | k + 1, lo, hi, hLt, hHi, P, t => by
      refine Fin.cases (motive := fun t : Fin (2 * k + 1 + 1) =>
        (phpPathQueries (lemmaFourBisectTree Fq j₀ j₁ v₁ (k + 1) lo hi hLt hHi) P t).totalDegree ≤ 2)
        ?_ (fun t₁ => ?_) t
      · rw [lemmaFourBisectTree, phpPathQueries_query_zero]
        exact le_trans (totalDegree_phpHoleIntervalSum_le_one Fq j₀ lo ((lo + hi) / 2)) (by omega)
      · refine Fin.cases ?_ (fun t₂ => ?_) t₁
        · rw [lemmaFourBisectTree, phpPathQueries_query_succ, phpPathQueries_query_zero]
          calc
            (phpHoleIntervalSum Fq j₀ lo ((lo + hi) / 2) * phpHoleSum Fq j₁).totalDegree
              ≤ (phpHoleIntervalSum Fq j₀ lo ((lo + hi) / 2)).totalDegree +
                  (phpHoleSum Fq j₁).totalDegree := MvPolynomial.totalDegree_mul _ _
            _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_phpHoleIntervalSum_le_one Fq j₀ _ _)
                (totalDegree_phpHoleSum_le_one Fq j₁)
        · rw [lemmaFourBisectTree, phpPathQueries_query_succ, phpPathQueries_query_succ]
          split_ifs with hLeft
          · exact lemmaFourBisectTree_queries_totalDegree_le_two j₀ j₁ v₁ k lo ((lo + hi) / 2)
              hLeft.2 (by omega) (tailPhpPath (tailPhpPath P)) t₂
          · exact lemmaFourBisectTree_queries_totalDegree_le_two j₀ j₁ v₁ k ((lo + hi) / 2) hi
              (by omega) hHi (tailPhpPath (tailPhpPath P)) t₂

/-- Every polynomial queried in `lemmaFourHoleSumTree` has syntactic total degree at most `2`. -/
theorem lemmaFourHoleSumTree_queries_totalDegree_le_two {Fq : Type*} [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (k : ℕ) (P : Fin (2 * k + 1) → Fq) (t : Fin (2 * k + 1)) :
    (phpPathQueries (lemmaFourHoleSumTree Fq j₀ j₁ k) P t).totalDegree ≤ 2 := by
  refine Fin.cases ?_ (fun t₁ => ?_) t
  · rw [lemmaFourHoleSumTree, phpPathQueries_query_zero]
    exact le_trans (totalDegree_phpHoleSum_le_one Fq j₁) (by omega)
  · rw [lemmaFourHoleSumTree, phpPathQueries_query_succ]
    exact lemmaFourBisectTree_queries_totalDegree_le_two j₀ j₁ (P 0) k 0 (n + 1)
      (Nat.zero_lt_succ n) (le_refl (n + 1)) (tailPhpPath P) t₁

lemma lemmaFourBisectTree_live_of_discrepancy {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) (hOne : L 1 = 1)
    (j₀ j₁ : Fin n) :
    ∀ (k lo hi : ℕ) (hLt : lo < hi) (hHi : hi ≤ n + 1),
      hi - lo ≤ 2 ^ k →
      L (applyPhpRestriction Fq ρ (phpHoleIntervalSum Fq j₀ lo hi * phpHoleSum Fq j₁)) ≠
        L (applyPhpRestriction Fq ρ (phpHoleIntervalSum Fq j₀ lo hi)) *
          L (applyPhpRestriction Fq ρ (phpHoleSum Fq j₁)) →
      (evalPhpSearchTree ρ L
          (lemmaFourBisectTree Fq j₀ j₁ (L (applyPhpRestriction Fq ρ (phpHoleSum Fq j₁)))
            k lo hi hLt hHi)).1 ∈ livePigeons ρ ∧
        (evalPhpSearchTree ρ L
          (lemmaFourBisectTree Fq j₀ j₁ (L (applyPhpRestriction Fq ρ (phpHoleSum Fq j₁)))
            k lo hi hLt hHi)).2 ∈ liveHoles ρ
  | 0, lo, hi, hLt, hHi, hLen, hDisc => by
      have hEqHi : hi = lo + 1 := by simp at hLen; omega
      subst hEqHi
      dsimp only [lemmaFourBisectTree, evalPhpSearchTree]
      rw [phpHoleIntervalSum_singleton Fq j₀ (Nat.lt_of_lt_of_le hLt hHi)] at hDisc
      by_contra hNotLive
      have hScalar := restrictedPhpVar_eq_C_of_not_live Fq ρ
        (p := (⟨lo, Nat.lt_of_lt_of_le hLt hHi⟩, j₀)) hNotLive
      let c := collapsedPhpScalar Fq ρ (⟨lo, Nat.lt_of_lt_of_le hLt hHi⟩, j₀)
      have hXEq : applyPhpRestriction Fq ρ
          (MvPolynomial.X (⟨lo, Nat.lt_of_lt_of_le hLt hHi⟩, j₀)) = MvPolynomial.C c := by
        simpa [applyPhpRestriction, c] using hScalar
      have hLhs : L (applyPhpRestriction Fq ρ
          (MvPolynomial.X (⟨lo, Nat.lt_of_lt_of_le hLt hHi⟩, j₀) * phpHoleSum Fq j₁)) =
          c * L (applyPhpRestriction Fq ρ (phpHoleSum Fq j₁)) := by
        rw [map_mul, hXEq, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, smul_eq_mul]
      have hRhs : L (applyPhpRestriction Fq ρ
          (MvPolynomial.X (⟨lo, Nat.lt_of_lt_of_le hLt hHi⟩, j₀))) *
          L (applyPhpRestriction Fq ρ (phpHoleSum Fq j₁)) =
          c * L (applyPhpRestriction Fq ρ (phpHoleSum Fq j₁)) := by
        rw [hXEq, linearMap_C_eq_of_one L hOne c]
      exact hDisc (hLhs.trans hRhs.symm)
  | k + 1, lo, hi, hLt, hHi, hLen, hDisc => by
      let v₁ := L (applyPhpRestriction Fq ρ (phpHoleSum Fq j₁))
      let mid := (lo + hi) / 2
      let uLeft := phpHoleIntervalSum Fq j₀ lo mid
      let uRight := phpHoleIntervalSum Fq j₀ mid hi
      have hLoMid : lo ≤ mid := by omega
      have hMidHi : mid ≤ hi := by omega
      have hSplit := phpHoleIntervalSum_split Fq j₀ hLoMid hMidHi
      rw [lemmaFourBisectTree, evalPhpSearchTree_query, evalPhpSearchTree_query]
      split_ifs with hLeftCond
      · have hLeftLen : mid - lo ≤ 2 ^ k := by
          have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        exact lemmaFourBisectTree_live_of_discrepancy ρ L hOne j₀ j₁ k lo mid hLeftCond.2
          (by omega) hLeftLen hLeftCond.1
      · have hLeftEq : L (applyPhpRestriction Fq ρ (uLeft * phpHoleSum Fq j₁)) =
            L (applyPhpRestriction Fq ρ uLeft) * v₁ := by
          by_contra hNeLeft
          have hLoLtMid : lo < mid := by
            by_contra hNotLt
            have hZeroU : uLeft = 0 := phpHoleIntervalSum_eq_zero_of_le Fq j₀ (by omega)
            simp [hZeroU] at hNeLeft
          exact hLeftCond ⟨hNeLeft, hLoLtMid⟩
        have hRightDisc : L (applyPhpRestriction Fq ρ (uRight * phpHoleSum Fq j₁)) ≠
            L (applyPhpRestriction Fq ρ uRight) * v₁ := by
          intro hRightEq
          have hSumProd : L (applyPhpRestriction Fq ρ
              (phpHoleIntervalSum Fq j₀ lo hi * phpHoleSum Fq j₁)) =
              L (applyPhpRestriction Fq ρ (uLeft * phpHoleSum Fq j₁)) +
                L (applyPhpRestriction Fq ρ (uRight * phpHoleSum Fq j₁)) := by
            rw [hSplit, add_mul, map_add, map_add]
          have hSumVal : L (applyPhpRestriction Fq ρ (phpHoleIntervalSum Fq j₀ lo hi)) * v₁ =
              L (applyPhpRestriction Fq ρ uLeft) * v₁ +
                L (applyPhpRestriction Fq ρ uRight) * v₁ := by
            rw [hSplit, map_add, map_add, add_mul]
          apply hDisc
          change L (applyPhpRestriction Fq ρ
              (phpHoleIntervalSum Fq j₀ lo hi * phpHoleSum Fq j₁)) =
            L (applyPhpRestriction Fq ρ (phpHoleIntervalSum Fq j₀ lo hi)) * v₁
          rw [hSumProd, hSumVal, hLeftEq, hRightEq]
        have hRightLen : hi - mid ≤ 2 ^ k := by
          have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        exact lemmaFourBisectTree_live_of_discrepancy ρ L hOne j₀ j₁ k mid hi (by omega)
          hHi hRightLen hRightDisc

/-- **`lemmaFourHoleSumTree` Satisfies Krajíček's Lemma 4.4 Specification Unconditionally**:
whenever `n + 1 ≤ 2 ^ k`, on every `ω = (ρ, L) ∈ Ω(n, d)` for which `(phpHoleSum Fq j₀, phpHoleSum Fq j₁)`
is a conflict pair, `lemmaFourHoleSumTree` outputs a live variable `(i, j₀) ∈ D^ρ × R^ρ`. -/
theorem lemmaFourHoleSumTree_satisfies_lemmaFour {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (d : ℕ) (j₀ j₁ : Fin n) {k : ℕ} (hk : n + 1 ≤ 2 ^ k) :
    SatisfiesKrajicekLemmaFour (m := m) d (phpHoleSum Fq j₀) (phpHoleSum Fq j₁)
      (lemmaFourHoleSumTree Fq j₀ j₁ k) := by
  intro ρ L hDes hConf
  rw [lemmaFourHoleSumTree, evalPhpSearchTree_query]
  apply lemmaFourBisectTree_live_of_discrepancy ρ L hDes.1 j₀ j₁ k 0 (n + 1)
    (Nat.zero_lt_succ n) (le_refl (n + 1)) (by omega)
  rw [phpHoleIntervalSum_zero_full]
  exact hConf.2.symm

lemma lemmaFourBisectTree_leaf_snd_eq {Fq : Type*} [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (v₁ : Fq) :
    ∀ (k lo hi : ℕ) (hLt : lo < hi) (hHi : hi ≤ n + 1) (P : Fin (2 * k) → Fq),
      (phpTreeLabel (lemmaFourBisectTree Fq j₀ j₁ v₁ k lo hi hLt hHi) P).2 = j₀
  | 0, _, _, _, _, _ => rfl
  | k + 1, lo, hi, hLt, hHi, P => by
      rw [lemmaFourBisectTree, phpTreeLabel_query, phpTreeLabel_query]
      split_ifs with hLeft
      · exact lemmaFourBisectTree_leaf_snd_eq j₀ j₁ v₁ k lo ((lo + hi) / 2)
          hLeft.2 (by omega) (tailPhpPath (tailPhpPath P))
      · exact lemmaFourBisectTree_leaf_snd_eq j₀ j₁ v₁ k ((lo + hi) / 2) hi
          (by omega) hHi (tailPhpPath (tailPhpPath P))

lemma lemmaFourHoleSumTree_leaf_snd_eq {Fq : Type*} [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (k : ℕ) (P : Fin (2 * k + 1) → Fq) :
    (phpTreeLabel (lemmaFourHoleSumTree Fq j₀ j₁ k) P).2 = j₀ := by
  rw [lemmaFourHoleSumTree, phpTreeLabel_query]
  exact lemmaFourBisectTree_leaf_snd_eq j₀ j₁ (P 0) k 0 (n + 1)
    (Nat.zero_lt_succ n) (le_refl (n + 1)) (tailPhpPath P)

/-- **Actual Lemma 5.1 Error Lower Bound on `lemmaFourHoleSumTree`**:
in Krajíček's Lemma 5.1 sampling model, `lemmaFourHoleSumTree` errs with probability at least
`(n - m) / n` (`= 1 - 2d / n` at `m = 2d`). -/
theorem lemmaFourHoleSumTree_lemmaFiveOneExpectedError_ge
    {Fq : Type*} [CommRing Fq] [Fintype Fq] {n m : ℕ}
    (hn : 1 ≤ n) (hmn : m ≤ n) (d : ℕ) (j₀ j₁ : Fin n) (k : ℕ)
    (hNonempty : ∀ ρ : PhpRestriction n m, Nonempty (PhpFiniteDesign Fq d ρ)) :
    ((n - m : ℕ) : ℚ) / (n : ℚ) ≤
      lemmaFiveOneExpectedError (m := m) d (lemmaFourHoleSumTree Fq j₀ j₁ k) := by
  classical
  let T := lemmaFourHoleSumTree Fq j₀ j₁ k
  let sDead := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => j₀ ∉ liveHoles ρ)
  let rhoRatio (ρ : PhpRestriction n m) : ℚ :=
    ((@Finset.filter (PhpFiniteDesign Fq d ρ)
        (fun D => phpTreeErrsOn ρ (phpFiniteDesignLinearMap D) T)
        (Classical.decPred _) Finset.univ).card : ℚ) /
      (Fintype.card (PhpFiniteDesign Fq d ρ) : ℚ)
  have hAllErr : ∀ ρ ∈ sDead, rhoRatio ρ = 1 := by
    intro ρ hρ
    have hjNot : j₀ ∉ liveHoles ρ := (Finset.mem_filter.mp hρ).2
    have hEqUniv : @Finset.filter (PhpFiniteDesign Fq d ρ)
        (fun D => phpTreeErrsOn ρ (phpFiniteDesignLinearMap D) T)
        (Classical.decPred _) Finset.univ = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro D _ hLive
      rw [← phpTreeLabel_evalPhpTreePath, lemmaFourHoleSumTree_leaf_snd_eq] at hLive
      exact hjNot hLive.2
    dsimp only [rhoRatio]
    rw [hEqUniv, Finset.card_univ]
    have hPos : 0 < Fintype.card (PhpFiniteDesign Fq d ρ) :=
      @Fintype.card_pos _ _ (hNonempty ρ)
    exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hPos))
  have hSumGe : (sDead.card : ℚ) ≤ ∑ ρ : PhpRestriction n m, rhoRatio ρ := by
    calc
      (sDead.card : ℚ) = ∑ _ρ ∈ sDead, (1 : ℚ) := by simp
      _ = ∑ ρ ∈ sDead, rhoRatio ρ :=
          Finset.sum_congr rfl fun ρ hρ => (hAllErr ρ hρ).symm
      _ ≤ ∑ ρ ∈ (Finset.univ : Finset (PhpRestriction n m)), rhoRatio ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ sDead)
            (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hPart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (PhpRestriction n m)))
    (p := fun ρ : PhpRestriction n m => j₀ ∈ liveHoles ρ)
  have hLiveMul := card_restrictions_liveHole_mul (n := n) (m := m) j₀
  have hDeadMul : sDead.card * n = Fintype.card (PhpRestriction n m) * (n - m) := by
    have hLP : ((Finset.univ : Finset (PhpRestriction n m)).filter
        (fun ρ => j₀ ∈ liveHoles ρ)).card + sDead.card = Fintype.card (PhpRestriction n m) := by
      simpa [sDead] using hPart
    have hSM : (((Finset.univ : Finset (PhpRestriction n m)).filter
        (fun ρ => j₀ ∈ liveHoles ρ)).card + sDead.card) * n =
        Fintype.card (PhpRestriction n m) * n := by rw [hLP]
    have hSR : Fintype.card (PhpRestriction n m) * m +
        Fintype.card (PhpRestriction n m) * (n - m) = Fintype.card (PhpRestriction n m) * n := by
      rw [← Nat.mul_add]; congr 1; omega
    nlinarith
  have hDeadMulQ : (sDead.card : ℚ) * (n : ℚ) =
      (Fintype.card (PhpRestriction n m) : ℚ) * ((n - m : ℕ) : ℚ) := by
    exact_mod_cast hDeadMul
  have hRPos : (0 : ℚ) < (Fintype.card (PhpRestriction n m) : ℚ) :=
    Nat.cast_pos.mpr (card_phpRestriction_pos hmn)
  have hNPos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  change ((n - m : ℕ) : ℚ) / (n : ℚ) ≤
    (∑ ρ : PhpRestriction n m, rhoRatio ρ) / (Fintype.card (PhpRestriction n m) : ℚ)
  rw [le_div_iff₀ hRPos, div_mul_eq_mul_div, div_le_iff₀ hNPos]
  nlinarith

/-! ### Adaptive Scalar-Collapse Uniqueness and Equation (3) Upper Bound on `lemmaFourHoleSumTree` -/

lemma survivingPath_unique_of_all_queries_scalar {Fq : Type*} [Field Fq]
    {n m : ℕ} (d : ℕ) (ρ : PhpRestriction n m) :
    ∀ {e : ℕ} (T : PhpSearchTree Fq n e),
      (∀ (P : Fin e → Fq) (t : Fin e),
        ∃ c : Fq, applyPhpRestriction Fq ρ (phpPathQueries T P t) = MvPolynomial.C c) →
      ∀ (P₁ P₂ : Fin e → Fq),
        (1 : MvPolynomial (PhpVar n) Fq) ∉ phpRestrictedPathSpan d ρ T P₁ →
        (1 : MvPolynomial (PhpVar n) Fq) ∉ phpRestrictedPathSpan d ρ T P₂ →
        P₁ = P₂
  | 0, .leaf _, _, P₁, P₂, _, _ => by
      funext i; exact i.elim0
  | _ + 1, .query g child, hScalar, P₁, P₂, hSurv₁, hSurv₂ => by
      rcases hScalar P₁ 0 with ⟨c₀, hc₀⟩
      rw [phpPathQueries_query_zero] at hc₀
      have hHeadEq : ∀ (P : Fin (_ + 1) → Fq),
          (1 : MvPolynomial (PhpVar n) Fq) ∉ phpRestrictedPathSpan d ρ (.query g child) P →
          P 0 = c₀ := by
        intro P hSurv
        by_contra hNe
        let δ : Fq := c₀ - P 0
        have hδNe : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hNe)
        have hMemEq : phpPathEquations (.query g child) P 0 ∈
            phpPcSubspace Fq n d ⊔
              Submodule.span Fq (Set.range (phpPathEquations (.query g child) P)) :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩)
        have hMapMem : applyPhpRestriction Fq ρ (phpPathEquations (.query g child) P 0) ∈
            phpRestrictedPathSpan d ρ (.query g child) P :=
          Submodule.mem_map_of_mem hMemEq
        have hEvalC : applyPhpRestriction Fq ρ (phpPathEquations (.query g child) P 0) =
            MvPolynomial.C δ := by
          rw [phpPathEquations, phpPathQueries_query_zero, map_sub, hc₀]
          have hC : applyPhpRestriction Fq ρ (MvPolynomial.C (P 0)) = MvPolynomial.C (P 0) := by
            simp [applyPhpRestriction]
          rw [hC, ← map_sub]
        rw [hEvalC] at hMapMem
        have hOneMem := Submodule.smul_mem _ (δ⁻¹) hMapMem
        have hScale : δ⁻¹ • (MvPolynomial.C δ : MvPolynomial (PhpVar n) Fq) = 1 := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul, inv_mul_cancel₀ hδNe, map_one]
        rw [hScale] at hOneMem
        exact hSurv hOneMem
      have hP₁0 : P₁ 0 = c₀ := hHeadEq P₁ hSurv₁
      have hP₂0 : P₂ 0 = c₀ := hHeadEq P₂ hSurv₂
      have hTailSurv : ∀ (P : Fin (_ + 1) → Fq), P 0 = c₀ →
          (1 : MvPolynomial (PhpVar n) Fq) ∉ phpRestrictedPathSpan d ρ (.query g child) P →
          (1 : MvPolynomial (PhpVar n) Fq) ∉ phpRestrictedPathSpan d ρ (child c₀) (tailPhpPath P) := by
        intro P hP0 hSurv hOneChild
        apply hSurv
        have hSubSpan : phpRestrictedPathSpan d ρ (child c₀) (tailPhpPath P) ≤
            phpRestrictedPathSpan d ρ (.query g child) P := by
          dsimp only [phpRestrictedPathSpan]
          refine Submodule.map_mono (sup_le_sup_left (Submodule.span_mono ?_) _)
          rintro _ ⟨j, rfl⟩
          refine ⟨j.succ, ?_⟩
          rw [phpPathEquations, phpPathEquations, phpPathQueries_query_succ]
          dsimp only [tailPhpPath]
          rw [hP0]
        exact hSubSpan hOneChild
      have hChildScalar : ∀ (Q : Fin _ → Fq) (j : Fin _),
          ∃ c : Fq, applyPhpRestriction Fq ρ (phpPathQueries (child c₀) Q j) = MvPolynomial.C c := by
        intro Q j
        rcases hScalar (Fin.cons c₀ Q) j.succ with ⟨c, hc⟩
        rw [phpPathQueries_query_succ, tailPhpPath_cons, Fin.cons_zero] at hc
        exact ⟨c, hc⟩
      have hTailEq := survivingPath_unique_of_all_queries_scalar d ρ (child c₀) hChildScalar
        (tailPhpPath P₁) (tailPhpPath P₂)
        (hTailSurv P₁ hP₁0 hSurv₁) (hTailSurv P₂ hP₂0 hSurv₂)
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hP₁0.trans hP₂0.symm
      · exact congrFun hTailEq j

lemma lemmaFourBisectTree_queries_scalar_of_not_liveHoles {Fq : Type*} [CommRing Fq]
    {n m : ℕ} (ρ : PhpRestriction n m) {j₀ j₁ : Fin n}
    (hj₀ : j₀ ∉ liveHoles ρ) (hj₁ : j₁ ∉ liveHoles ρ) (v₁ : Fq) :
    ∀ (k lo hi : ℕ) (hLt : lo < hi) (hHi : hi ≤ n + 1)
      (P : Fin (2 * k) → Fq) (t : Fin (2 * k)),
      ∃ c : Fq, applyPhpRestriction Fq ρ
        (phpPathQueries (lemmaFourBisectTree Fq j₀ j₁ v₁ k lo hi hLt hHi) P t) =
        MvPolynomial.C c
  | 0, _, _, _, _, _, t => t.elim0
  | k + 1, lo, hi, hLt, hHi, P, t => by
      refine Fin.cases (motive := fun t : Fin (2 * k + 1 + 1) =>
        ∃ c : Fq, applyPhpRestriction Fq ρ
          (phpPathQueries (lemmaFourBisectTree Fq j₀ j₁ v₁ (k + 1) lo hi hLt hHi) P t) =
          MvPolynomial.C c) ?_ (fun t₁ => ?_) t
      · rw [lemmaFourBisectTree, phpPathQueries_query_zero]
        exact applyPhpRestriction_phpHoleIntervalSum_of_not_liveHole Fq ρ hj₀ lo ((lo + hi) / 2)
      · refine Fin.cases ?_ (fun t₂ => ?_) t₁
        · rw [lemmaFourBisectTree, phpPathQueries_query_succ, phpPathQueries_query_zero]
          rcases applyPhpRestriction_phpHoleIntervalSum_of_not_liveHole Fq ρ hj₀ lo ((lo + hi) / 2) with
            ⟨c, hc⟩
          refine ⟨c, ?_⟩
          rw [map_mul, hc, applyPhpRestriction_phpHoleSum_of_not_liveHole Fq ρ hj₁, mul_one]
        · rw [lemmaFourBisectTree, phpPathQueries_query_succ, phpPathQueries_query_succ]
          split_ifs with hLeft
          · exact lemmaFourBisectTree_queries_scalar_of_not_liveHoles ρ hj₀ hj₁ v₁ k
              lo ((lo + hi) / 2) hLeft.2 (by omega) (tailPhpPath (tailPhpPath P)) t₂
          · exact lemmaFourBisectTree_queries_scalar_of_not_liveHoles ρ hj₀ hj₁ v₁ k
              ((lo + hi) / 2) hi (by omega) hHi (tailPhpPath (tailPhpPath P)) t₂

lemma lemmaFourHoleSumTree_queries_scalar_of_not_liveHoles {Fq : Type*} [CommRing Fq]
    {n m : ℕ} (ρ : PhpRestriction n m) {j₀ j₁ : Fin n}
    (hj₀ : j₀ ∉ liveHoles ρ) (hj₁ : j₁ ∉ liveHoles ρ) (k : ℕ)
    (P : Fin (2 * k + 1) → Fq) (t : Fin (2 * k + 1)) :
    ∃ c : Fq, applyPhpRestriction Fq ρ
      (phpPathQueries (lemmaFourHoleSumTree Fq j₀ j₁ k) P t) = MvPolynomial.C c := by
  refine Fin.cases ?_ (fun t₁ => ?_) t
  · refine ⟨1, ?_⟩
    rw [lemmaFourHoleSumTree, phpPathQueries_query_zero,
      applyPhpRestriction_phpHoleSum_of_not_liveHole Fq ρ hj₁, map_one]
  · rw [lemmaFourHoleSumTree, phpPathQueries_query_succ]
    exact lemmaFourBisectTree_queries_scalar_of_not_liveHoles ρ hj₀ hj₁ (P 0) k 0 (n + 1)
      (Nat.zero_lt_succ n) (le_refl (n + 1)) (tailPhpPath P) t₁

/-- **Uniform-Path Equation (3) Collapse on the Literal Unpadded Lemma 4.4 Tree `lemmaFourHoleSumTree`**:
for every finite field `Fq`, degree `d`, live-hole count `m` (`m = 2d`), holes `j₀, j₁`, and
bisection depth `k`,
`card {(ρ, P) // χ(P, ρ) = 1} * n ≤ card (PhpRestriction n m) * (n + 2 * m * |Fq|^{2 * k + 1})`.
Thus `Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{-(2k + 1)} + (4d) / n = o(1)` whenever `2^k ≥ n + 1` and
`d = o(n)`—refuting Krajíček's §6 `Ω(1)` conjecture on an actual unpadded Lemma 4.4 tree whose
`Ω(log n)` queries cannot be pruned (`n - 3 ≤ |Fq|^e`) and whose true Lemma 5.1 error is
at least `1 - 2d / n`. -/
theorem lemmaFourHoleSumTree_krajicekEquationThree_upper_bound
    {Fq : Type*} [Field Fq] [Fintype Fq] {n m : ℕ}
    (d : ℕ) (j₀ j₁ : Fin n) (k : ℕ)
    [DecidablePred (fun x : PhpRestriction n m × (Fin (2 * k + 1) → Fq) =>
      krajicekChiEvent d (lemmaFourHoleSumTree Fq j₀ j₁ k) x.1 x.2)] :
    Fintype.card { x : PhpRestriction n m × (Fin (2 * k + 1) → Fq) //
        krajicekChiEvent d (lemmaFourHoleSumTree Fq j₀ j₁ k) x.1 x.2 } * n ≤
      Fintype.card (PhpRestriction n m) *
        (n + 2 * m * (Fintype.card Fq) ^ (2 * k + 1)) := by
  let T := lemmaFourHoleSumTree Fq j₀ j₁ k
  rw [Fintype.card_subtype]
  let lhsSet := (Finset.univ : Finset (PhpRestriction n m × (Fin (2 * k + 1) → Fq))).filter
    (fun x => krajicekChiEvent d T x.1 x.2)
  change lhsSet.card * n ≤ _
  classical
  let sHit := (Finset.univ : Finset (PhpRestriction n m)).filter
    (fun ρ => j₀ ∈ liveHoles ρ ∨ j₁ ∈ liveHoles ρ)
  let sAvoid := (Finset.univ : Finset (PhpRestriction n m)).filter
    (fun ρ => ¬ (j₀ ∈ liveHoles ρ ∨ j₁ ∈ liveHoles ρ))
  have hCount : lhsSet.card =
      ∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card := by
    have hEqLhs : lhsSet = ((Finset.univ : Finset (PhpRestriction n m)) ×ˢ
        (Finset.univ : Finset (Fin (2 * k + 1) → Fq))).filter
        (fun x => krajicekChiEvent d T x.1 x.2) := by
      ext x; simp [lhsSet]
    rw [hEqLhs, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun P _ => by simp
  have hAvoidLeOne : ∀ ρ ∈ sAvoid,
      ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
        (fun P => krajicekChiEvent d T ρ P)).card ≤ 1 := by
    intro ρ hρ
    have hNeither := (Finset.mem_filter.mp hρ).2
    push Not at hNeither
    refine Finset.card_le_one.mpr fun P₁ h₁ P₂ h₂ => ?_
    exact survivingPath_unique_of_all_queries_scalar d ρ T
      (lemmaFourHoleSumTree_queries_scalar_of_not_liveHoles ρ hNeither.1 hNeither.2 k)
      P₁ P₂ (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).2.2
  have hHitLePow : ∀ ρ ∈ sHit,
      ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
        (fun P => krajicekChiEvent d T ρ P)).card ≤ (Fintype.card Fq) ^ (2 * k + 1) := by
    intro ρ _
    calc
      ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card
        ≤ (Finset.univ : Finset (Fin (2 * k + 1) → Fq)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
      _ = (Fintype.card Fq) ^ (2 * k + 1) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hSplit : (∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card) ≤
      sAvoid.card + sHit.card * (Fintype.card Fq) ^ (2 * k + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (PhpRestriction n m))
      (fun ρ => j₀ ∈ liveHoles ρ ∨ j₁ ∈ liveHoles ρ)]
    have h1 : (∑ ρ ∈ sHit,
        ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card) ≤
        sHit.card * (Fintype.card Fq) ^ (2 * k + 1) := by
      calc
        (∑ ρ ∈ sHit, ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
            (fun P => krajicekChiEvent d T ρ P)).card)
          ≤ ∑ _ρ ∈ sHit, (Fintype.card Fq) ^ (2 * k + 1) := Finset.sum_le_sum hHitLePow
        _ = sHit.card * (Fintype.card Fq) ^ (2 * k + 1) := by simp
    have h2 : (∑ ρ ∈ sAvoid,
        ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card) ≤ sAvoid.card := by
      calc
        (∑ ρ ∈ sAvoid, ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
            (fun P => krajicekChiEvent d T ρ P)).card)
          ≤ ∑ _ρ ∈ sAvoid, 1 := Finset.sum_le_sum hAvoidLeOne
        _ = sAvoid.card := by simp
    rw [Nat.add_comm sAvoid.card]
    exact Nat.add_le_add h1 h2
  have hAvoidCardLe : sAvoid.card ≤ Fintype.card (PhpRestriction n m) := by
    simpa using Finset.card_le_card (Finset.subset_univ sAvoid)
  have hHitMulLe : sHit.card * n ≤ Fintype.card (PhpRestriction n m) * (2 * m) := by
    let s₀ := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => j₀ ∈ liveHoles ρ)
    let s₁ := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => j₁ ∈ liveHoles ρ)
    have hSub : sHit ⊆ s₀ ∪ s₁ := by
      intro ρ hρ
      rcases (Finset.mem_filter.mp hρ).2 with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h1⟩)
    have hCardLe : sHit.card ≤ s₀.card + s₁.card :=
      le_trans (Finset.card_le_card hSub) (Finset.card_union_le s₀ s₁)
    calc
      sHit.card * n ≤ (s₀.card + s₁.card) * n := Nat.mul_le_mul_right n hCardLe
      _ = s₀.card * n + s₁.card * n := Nat.add_mul _ _ _
      _ = Fintype.card (PhpRestriction n m) * m + Fintype.card (PhpRestriction n m) * m := by
            rw [card_restrictions_liveHole_mul j₀, card_restrictions_liveHole_mul j₁]
      _ = Fintype.card (PhpRestriction n m) * (2 * m) := by ring
  rw [hCount]
  calc
    (∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin (2 * k + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card) * n
      ≤ (sAvoid.card + sHit.card * (Fintype.card Fq) ^ (2 * k + 1)) * n :=
          Nat.mul_le_mul_right n hSplit
    _ = sAvoid.card * n + (sHit.card * n) * (Fintype.card Fq) ^ (2 * k + 1) := by ring
    _ ≤ Fintype.card (PhpRestriction n m) * n +
          (Fintype.card (PhpRestriction n m) * (2 * m)) * (Fintype.card Fq) ^ (2 * k + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right n hAvoidCardLe)
            (Nat.mul_le_mul_right _ hHitMulLe)
    _ = Fintype.card (PhpRestriction n m) *
          (n + 2 * m * (Fintype.card Fq) ^ (2 * k + 1)) := by ring

/-! ### Compressed Depth-`(b + 1)` Single-Query Bisection Tree `U * (S₁ - v₁)` -/

lemma totalDegree_sub_C_le_one {Fq σ : Type*} [CommRing Fq]
    (p : MvPolynomial σ Fq) (hp : p.totalDegree ≤ 1) (c : Fq) :
    (p - MvPolynomial.C c).totalDegree ≤ 1 := by
  have hEq : p - MvPolynomial.C c = p + MvPolynomial.C (-c) := by
    rw [sub_eq_add_neg, map_neg]
  rw [hEq]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  omega

/-- Compressed `b`-step degree-two bisection subtree of depth `b`:
given the root evaluation `v₁ = ω(phpHoleSum Fq j₁)`, queries the single shifted degree-two
polynomial `uLeft * (phpHoleSum Fq j₁ - C v₁)` in each bisection round (`arXiv:2609.35927`,
Lemma 4.4 & §6), evaluating by linearity to `aProd - aU * v₁` and halving the bisection depth
from `2 * b` to `b` while reaching the exact same leaf on every linear functional. -/
noncomputable def compressedLemmaFourBisectTree (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (v₁ : Fq) :
    ∀ (b lo hi : ℕ), lo < hi → hi ≤ n + 1 → PhpSearchTree Fq n b
  | 0, lo, _, hLt, hHi => .leaf (⟨lo, Nat.lt_of_lt_of_le hLt hHi⟩, j₀)
  | b + 1, lo, hi, hLt, hHi =>
      let mid := (lo + hi) / 2
      let uLeft := phpHoleIntervalSum Fq j₀ lo mid
      .query (uLeft * (phpHoleSum Fq j₁ - MvPolynomial.C v₁)) (fun aDiff => by
        classical
        exact
          if hLeft : aDiff ≠ 0 ∧ lo < mid then
            compressedLemmaFourBisectTree Fq j₀ j₁ v₁ b lo mid hLeft.2 (by omega)
          else
            compressedLemmaFourBisectTree Fq j₀ j₁ v₁ b mid hi (by omega) hHi)

/-- **Compressed Depth-`(b + 1)` Krajíček Lemma 4.4 Binary-Search Tree
(`PhpSearchTree Fq n (b + 1)`)**:
queries `phpHoleSum Fq j₁` at the root (`v₁`), then performs `b` single-query degree-two bisection
rounds querying `U * (S₁ - v₁)`, achieving depth `b + 1` (within an additive constant of the
`n - 3 ≤ |Fq|^e` lower bound at `q = 2` when `b = ⌈log_2(n + 1)⌉`). -/
noncomputable def compressedLemmaFourHoleSumTree (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (b : ℕ) : PhpSearchTree Fq n (b + 1) :=
  .query (phpHoleSum Fq j₁) (fun v₁ =>
    compressedLemmaFourBisectTree Fq j₀ j₁ v₁ b 0 (n + 1) (Nat.zero_lt_succ n) (le_refl (n + 1)))

lemma compressedLemmaFourBisectTree_queries_totalDegree_le_two {Fq : Type*} [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (v₁ : Fq) :
    ∀ (b lo hi : ℕ) (hLt : lo < hi) (hHi : hi ≤ n + 1)
      (P : Fin b → Fq) (t : Fin b),
      (phpPathQueries (compressedLemmaFourBisectTree Fq j₀ j₁ v₁ b lo hi hLt hHi) P t).totalDegree ≤ 2
  | 0, _, _, _, _, _, t => t.elim0
  | b + 1, lo, hi, hLt, hHi, P, t => by
      refine Fin.cases (motive := fun t : Fin (b + 1) =>
        (phpPathQueries (compressedLemmaFourBisectTree Fq j₀ j₁ v₁ (b + 1) lo hi hLt hHi) P t).totalDegree ≤ 2)
        ?_ (fun t₁ => ?_) t
      · rw [compressedLemmaFourBisectTree, phpPathQueries_query_zero]
        calc
          (phpHoleIntervalSum Fq j₀ lo ((lo + hi) / 2) *
              (phpHoleSum Fq j₁ - MvPolynomial.C v₁)).totalDegree
            ≤ (phpHoleIntervalSum Fq j₀ lo ((lo + hi) / 2)).totalDegree +
                (phpHoleSum Fq j₁ - MvPolynomial.C v₁).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + 1 := Nat.add_le_add
              (totalDegree_phpHoleIntervalSum_le_one Fq j₀ _ _)
              (totalDegree_sub_C_le_one (phpHoleSum Fq j₁)
                (totalDegree_phpHoleSum_le_one Fq j₁) v₁)
      · rw [compressedLemmaFourBisectTree, phpPathQueries_query_succ]
        split_ifs with hLeft
        · exact compressedLemmaFourBisectTree_queries_totalDegree_le_two j₀ j₁ v₁ b
            lo ((lo + hi) / 2) hLeft.2 (by omega) (tailPhpPath P) t₁
        · exact compressedLemmaFourBisectTree_queries_totalDegree_le_two j₀ j₁ v₁ b
            ((lo + hi) / 2) hi (by omega) hHi (tailPhpPath P) t₁

/-- Every polynomial queried in `compressedLemmaFourHoleSumTree` has syntactic total degree `≤ 2`. -/
theorem compressedLemmaFourHoleSumTree_queries_totalDegree_le_two
    {Fq : Type*} [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (b : ℕ) (P : Fin (b + 1) → Fq) (t : Fin (b + 1)) :
    (phpPathQueries (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) P t).totalDegree ≤ 2 := by
  refine Fin.cases ?_ (fun t₁ => ?_) t
  · rw [compressedLemmaFourHoleSumTree, phpPathQueries_query_zero]
    exact le_trans (totalDegree_phpHoleSum_le_one Fq j₁) (by omega)
  · rw [compressedLemmaFourHoleSumTree, phpPathQueries_query_succ]
    exact compressedLemmaFourBisectTree_queries_totalDegree_le_two j₀ j₁ (P 0) b 0 (n + 1)
      (Nat.zero_lt_succ n) (le_refl (n + 1)) (tailPhpPath P) t₁

lemma linearMap_applyPhpRestriction_mul_sub_C {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq)
    (u s : MvPolynomial (PhpVar n) Fq) (v₁ : Fq) :
    L (applyPhpRestriction Fq ρ (u * (s - MvPolynomial.C v₁))) =
      L (applyPhpRestriction Fq ρ (u * s)) - L (applyPhpRestriction Fq ρ u) * v₁ := by
  have hCv : u * MvPolynomial.C v₁ = v₁ • u := by
    rw [mul_comm, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [mul_sub, map_sub, hCv, map_smul, map_sub, map_smul, smul_eq_mul, mul_comm v₁]

lemma evalPhpSearchTree_compressedLemmaFourBisectTree_eq
    {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq)
    (j₀ j₁ : Fin n) (v₁ : Fq) :
    ∀ (b lo hi : ℕ) (hLt : lo < hi) (hHi : hi ≤ n + 1),
      evalPhpSearchTree ρ L (compressedLemmaFourBisectTree Fq j₀ j₁ v₁ b lo hi hLt hHi) =
        evalPhpSearchTree ρ L (lemmaFourBisectTree Fq j₀ j₁ v₁ b lo hi hLt hHi)
  | 0, _, _, _, _ => rfl
  | b + 1, lo, hi, hLt, hHi => by
      let mid := (lo + hi) / 2
      let uLeft := phpHoleIntervalSum Fq j₀ lo mid
      have hLin :
          L (applyPhpRestriction Fq ρ (uLeft * (phpHoleSum Fq j₁ - MvPolynomial.C v₁))) =
            L (applyPhpRestriction Fq ρ (uLeft * phpHoleSum Fq j₁)) -
              L (applyPhpRestriction Fq ρ uLeft) * v₁ :=
        linearMap_applyPhpRestriction_mul_sub_C ρ L uLeft (phpHoleSum Fq j₁) v₁
      dsimp only [uLeft, mid] at hLin
      rw [compressedLemmaFourBisectTree, lemmaFourBisectTree, evalPhpSearchTree_query,
        evalPhpSearchTree_query, evalPhpSearchTree_query]
      split_ifs with h₁ h₂ h₂
      · exact evalPhpSearchTree_compressedLemmaFourBisectTree_eq ρ L j₀ j₁ v₁ b lo mid h₁.2
          (by omega)
      · exfalso
        apply h₂
        refine ⟨?_, h₁.2⟩
        have hNeZero : L (applyPhpRestriction Fq ρ
            (phpHoleIntervalSum Fq j₀ lo ((lo + hi) / 2) * phpHoleSum Fq j₁)) -
            L (applyPhpRestriction Fq ρ (phpHoleIntervalSum Fq j₀ lo ((lo + hi) / 2))) * v₁ ≠ 0 := by
          rw [← hLin]
          exact h₁.1
        exact sub_ne_zero.mp hNeZero
      · exfalso
        apply h₁
        refine ⟨?_, h₂.2⟩
        change L (applyPhpRestriction Fq ρ
          (phpHoleIntervalSum Fq j₀ lo ((lo + hi) / 2) *
            (phpHoleSum Fq j₁ - MvPolynomial.C v₁))) ≠ 0
        rw [hLin]
        exact sub_ne_zero.mpr h₂.1
      · exact evalPhpSearchTree_compressedLemmaFourBisectTree_eq ρ L j₀ j₁ v₁ b mid hi
          (by omega) hHi

/-- **Exact Leaf Equivalence of `compressedLemmaFourHoleSumTree` and `lemmaFourHoleSumTree`**:
across **every** partial restriction `ρ` and **every** `Fq`-linear functional `L` (in particular,
every design `L ∈ Des(n, d)^ρ`), `compressedLemmaFourHoleSumTree` (depth `b + 1`) reaches the
exact same leaf as `lemmaFourHoleSumTree` (depth `2 * b + 1`). -/
theorem evalPhpSearchTree_compressedLemmaFourHoleSumTree_eq
    {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq)
    (j₀ j₁ : Fin n) (b : ℕ) :
    evalPhpSearchTree ρ L (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) =
      evalPhpSearchTree ρ L (lemmaFourHoleSumTree Fq j₀ j₁ b) := by
  rw [compressedLemmaFourHoleSumTree, lemmaFourHoleSumTree, evalPhpSearchTree_query,
    evalPhpSearchTree_query]
  exact evalPhpSearchTree_compressedLemmaFourBisectTree_eq ρ L j₀ j₁
    (L (applyPhpRestriction Fq ρ (phpHoleSum Fq j₁))) b 0 (n + 1)
    (Nat.zero_lt_succ n) (le_refl (n + 1))

lemma phpTreeErrsOn_compressedLemmaFourHoleSumTree_iff
    {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq)
    (j₀ j₁ : Fin n) (b : ℕ) :
    phpTreeErrsOn ρ L (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) ↔
      phpTreeErrsOn ρ L (lemmaFourHoleSumTree Fq j₀ j₁ b) := by
  simp [phpTreeErrsOn, evalPhpSearchTree_compressedLemmaFourHoleSumTree_eq]

/-- `compressedLemmaFourHoleSumTree` has **identical** Lemma 5.1 expected error to
`lemmaFourHoleSumTree`. -/
theorem lemmaFiveOneExpectedError_compressedLemmaFourHoleSumTree_eq
    {Fq : Type*} [CommRing Fq] [Fintype Fq] {n m : ℕ}
    (d : ℕ) (j₀ j₁ : Fin n) (b : ℕ) :
    lemmaFiveOneExpectedError (m := m) d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) =
      lemmaFiveOneExpectedError (m := m) d (lemmaFourHoleSumTree Fq j₀ j₁ b) := by
  classical
  dsimp only [lemmaFiveOneExpectedError]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hFilterEq :
      @Finset.filter (PhpFiniteDesign Fq d ρ)
        (fun D => phpTreeErrsOn ρ (phpFiniteDesignLinearMap D)
          (compressedLemmaFourHoleSumTree Fq j₀ j₁ b))
        (Classical.decPred _) Finset.univ =
      @Finset.filter (PhpFiniteDesign Fq d ρ)
        (fun D => phpTreeErrsOn ρ (phpFiniteDesignLinearMap D)
          (lemmaFourHoleSumTree Fq j₀ j₁ b))
        (Classical.decPred _) Finset.univ := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact phpTreeErrsOn_compressedLemmaFourHoleSumTree_iff ρ (phpFiniteDesignLinearMap D) j₀ j₁ b
  rw [hFilterEq]

/-- `compressedLemmaFourHoleSumTree` satisfies Krajíček's Lemma 4.4 specification whenever
`n + 1 ≤ 2 ^ b`. -/
theorem compressedLemmaFourHoleSumTree_satisfies_lemmaFour
    {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (d : ℕ) (j₀ j₁ : Fin n) {b : ℕ} (hb : n + 1 ≤ 2 ^ b) :
    SatisfiesKrajicekLemmaFour (m := m) d (phpHoleSum Fq j₀) (phpHoleSum Fq j₁)
      (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) := by
  intro ρ L hDes hConf
  rw [evalPhpSearchTree_compressedLemmaFourHoleSumTree_eq]
  exact lemmaFourHoleSumTree_satisfies_lemmaFour d j₀ j₁ hb ρ L hDes hConf

/-- Actual Lemma 5.1 expected error of `compressedLemmaFourHoleSumTree` is at least `(n - m) / n`. -/
theorem compressedLemmaFourHoleSumTree_lemmaFiveOneExpectedError_ge
    {Fq : Type*} [CommRing Fq] [Fintype Fq] {n m : ℕ}
    (hn : 1 ≤ n) (hmn : m ≤ n) (d : ℕ) (j₀ j₁ : Fin n) (b : ℕ)
    (hNonempty : ∀ ρ : PhpRestriction n m, Nonempty (PhpFiniteDesign Fq d ρ)) :
    ((n - m : ℕ) : ℚ) / (n : ℚ) ≤
      lemmaFiveOneExpectedError (m := m) d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) := by
  rw [lemmaFiveOneExpectedError_compressedLemmaFourHoleSumTree_eq]
  exact lemmaFourHoleSumTree_lemmaFiveOneExpectedError_ge hn hmn d j₀ j₁ b hNonempty

lemma compressedLemmaFourBisectTree_queries_scalar_of_not_liveHoles
    {Fq : Type*} [CommRing Fq] {n m : ℕ} (ρ : PhpRestriction n m) {j₀ j₁ : Fin n}
    (hj₀ : j₀ ∉ liveHoles ρ) (hj₁ : j₁ ∉ liveHoles ρ) (v₁ : Fq) :
    ∀ (b lo hi : ℕ) (hLt : lo < hi) (hHi : hi ≤ n + 1)
      (P : Fin b → Fq) (t : Fin b),
      ∃ c : Fq, applyPhpRestriction Fq ρ
        (phpPathQueries (compressedLemmaFourBisectTree Fq j₀ j₁ v₁ b lo hi hLt hHi) P t) =
        MvPolynomial.C c
  | 0, _, _, _, _, _, t => t.elim0
  | b + 1, lo, hi, hLt, hHi, P, t => by
      refine Fin.cases (motive := fun t : Fin (b + 1) =>
        ∃ c : Fq, applyPhpRestriction Fq ρ
          (phpPathQueries (compressedLemmaFourBisectTree Fq j₀ j₁ v₁ (b + 1) lo hi hLt hHi) P t) =
          MvPolynomial.C c) ?_ (fun t₁ => ?_) t
      · rw [compressedLemmaFourBisectTree, phpPathQueries_query_zero]
        rcases applyPhpRestriction_phpHoleIntervalSum_of_not_liveHole Fq ρ hj₀ lo ((lo + hi) / 2) with
          ⟨c, hc⟩
        refine ⟨c * (1 - v₁), ?_⟩
        have hCv : applyPhpRestriction Fq ρ (MvPolynomial.C v₁) = MvPolynomial.C v₁ := by
          simp [applyPhpRestriction]
        rw [map_mul, map_sub, hc, applyPhpRestriction_phpHoleSum_of_not_liveHole Fq ρ hj₁, hCv,
          ← map_one MvPolynomial.C, ← map_sub, ← map_mul]
      · rw [compressedLemmaFourBisectTree, phpPathQueries_query_succ]
        split_ifs with hLeft
        · exact compressedLemmaFourBisectTree_queries_scalar_of_not_liveHoles ρ hj₀ hj₁ v₁ b
            lo ((lo + hi) / 2) hLeft.2 (by omega) (tailPhpPath P) t₁
        · exact compressedLemmaFourBisectTree_queries_scalar_of_not_liveHoles ρ hj₀ hj₁ v₁ b
            ((lo + hi) / 2) hi (by omega) hHi (tailPhpPath P) t₁

lemma compressedLemmaFourHoleSumTree_queries_scalar_of_not_liveHoles
    {Fq : Type*} [CommRing Fq] {n m : ℕ} (ρ : PhpRestriction n m) {j₀ j₁ : Fin n}
    (hj₀ : j₀ ∉ liveHoles ρ) (hj₁ : j₁ ∉ liveHoles ρ) (b : ℕ)
    (P : Fin (b + 1) → Fq) (t : Fin (b + 1)) :
    ∃ c : Fq, applyPhpRestriction Fq ρ
      (phpPathQueries (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) P t) = MvPolynomial.C c := by
  refine Fin.cases ?_ (fun t₁ => ?_) t
  · refine ⟨1, ?_⟩
    rw [compressedLemmaFourHoleSumTree, phpPathQueries_query_zero,
      applyPhpRestriction_phpHoleSum_of_not_liveHole Fq ρ hj₁, map_one]
  · rw [compressedLemmaFourHoleSumTree, phpPathQueries_query_succ]
    exact compressedLemmaFourBisectTree_queries_scalar_of_not_liveHoles ρ hj₀ hj₁ (P 0) b 0 (n + 1)
      (Nat.zero_lt_succ n) (le_refl (n + 1)) (tailPhpPath P) t₁

/-- **Compressed-Depth Uniform-Path Equation (3) Collapse on `compressedLemmaFourHoleSumTree`**:
for every finite field `Fq`, degree `d`, live-hole count `m`, holes `j₀, j₁`, and bisection rounds
`b`,
`card {(ρ, P) // χ(P, ρ) = 1} * n ≤ card (PhpRestriction n m) * (n + 2 * m * |Fq|^{b + 1})`. -/
theorem compressedLemmaFourHoleSumTree_krajicekEquationThree_upper_bound
    {Fq : Type*} [Field Fq] [Fintype Fq] {n m : ℕ}
    (d : ℕ) (j₀ j₁ : Fin n) (b : ℕ)
    [DecidablePred (fun x : PhpRestriction n m × (Fin (b + 1) → Fq) =>
      krajicekChiEvent d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) x.1 x.2)] :
    Fintype.card { x : PhpRestriction n m × (Fin (b + 1) → Fq) //
        krajicekChiEvent d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) x.1 x.2 } * n ≤
      Fintype.card (PhpRestriction n m) *
        (n + 2 * m * (Fintype.card Fq) ^ (b + 1)) := by
  let T := compressedLemmaFourHoleSumTree Fq j₀ j₁ b
  rw [Fintype.card_subtype]
  let lhsSet := (Finset.univ : Finset (PhpRestriction n m × (Fin (b + 1) → Fq))).filter
    (fun x => krajicekChiEvent d T x.1 x.2)
  change lhsSet.card * n ≤ _
  classical
  let sHit := (Finset.univ : Finset (PhpRestriction n m)).filter
    (fun ρ => j₀ ∈ liveHoles ρ ∨ j₁ ∈ liveHoles ρ)
  let sAvoid := (Finset.univ : Finset (PhpRestriction n m)).filter
    (fun ρ => ¬ (j₀ ∈ liveHoles ρ ∨ j₁ ∈ liveHoles ρ))
  have hCount : lhsSet.card =
      ∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card := by
    have hEqLhs : lhsSet = ((Finset.univ : Finset (PhpRestriction n m)) ×ˢ
        (Finset.univ : Finset (Fin (b + 1) → Fq))).filter
        (fun x => krajicekChiEvent d T x.1 x.2) := by
      ext x; simp [lhsSet]
    rw [hEqLhs, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun P _ => by simp
  have hAvoidLeOne : ∀ ρ ∈ sAvoid,
      ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
        (fun P => krajicekChiEvent d T ρ P)).card ≤ 1 := by
    intro ρ hρ
    have hNeither := (Finset.mem_filter.mp hρ).2
    push Not at hNeither
    refine Finset.card_le_one.mpr fun P₁ h₁ P₂ h₂ => ?_
    exact survivingPath_unique_of_all_queries_scalar d ρ T
      (compressedLemmaFourHoleSumTree_queries_scalar_of_not_liveHoles ρ hNeither.1 hNeither.2 b)
      P₁ P₂ (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).2.2
  have hHitLePow : ∀ ρ ∈ sHit,
      ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
        (fun P => krajicekChiEvent d T ρ P)).card ≤ (Fintype.card Fq) ^ (b + 1) := by
    intro ρ _
    calc
      ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card
        ≤ (Finset.univ : Finset (Fin (b + 1) → Fq)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
      _ = (Fintype.card Fq) ^ (b + 1) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hSplit : (∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card) ≤
      sAvoid.card + sHit.card * (Fintype.card Fq) ^ (b + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (PhpRestriction n m))
      (fun ρ => j₀ ∈ liveHoles ρ ∨ j₁ ∈ liveHoles ρ)]
    have h1 : (∑ ρ ∈ sHit,
        ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card) ≤
        sHit.card * (Fintype.card Fq) ^ (b + 1) := by
      calc
        (∑ ρ ∈ sHit, ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
            (fun P => krajicekChiEvent d T ρ P)).card)
          ≤ ∑ _ρ ∈ sHit, (Fintype.card Fq) ^ (b + 1) := Finset.sum_le_sum hHitLePow
        _ = sHit.card * (Fintype.card Fq) ^ (b + 1) := by simp
    have h2 : (∑ ρ ∈ sAvoid,
        ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card) ≤ sAvoid.card := by
      calc
        (∑ ρ ∈ sAvoid, ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
            (fun P => krajicekChiEvent d T ρ P)).card)
          ≤ ∑ _ρ ∈ sAvoid, 1 := Finset.sum_le_sum hAvoidLeOne
        _ = sAvoid.card := by simp
    rw [Nat.add_comm sAvoid.card]
    exact Nat.add_le_add h1 h2
  have hAvoidCardLe : sAvoid.card ≤ Fintype.card (PhpRestriction n m) := by
    simpa using Finset.card_le_card (Finset.subset_univ sAvoid)
  have hHitMulLe : sHit.card * n ≤ Fintype.card (PhpRestriction n m) * (2 * m) := by
    let s₀ := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => j₀ ∈ liveHoles ρ)
    let s₁ := (Finset.univ : Finset (PhpRestriction n m)).filter (fun ρ => j₁ ∈ liveHoles ρ)
    have hSub : sHit ⊆ s₀ ∪ s₁ := by
      intro ρ hρ
      rcases (Finset.mem_filter.mp hρ).2 with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h1⟩)
    have hCardLe : sHit.card ≤ s₀.card + s₁.card :=
      le_trans (Finset.card_le_card hSub) (Finset.card_union_le s₀ s₁)
    calc
      sHit.card * n ≤ (s₀.card + s₁.card) * n := Nat.mul_le_mul_right n hCardLe
      _ = s₀.card * n + s₁.card * n := Nat.add_mul _ _ _
      _ = Fintype.card (PhpRestriction n m) * m + Fintype.card (PhpRestriction n m) * m := by
            rw [card_restrictions_liveHole_mul j₀, card_restrictions_liveHole_mul j₁]
      _ = Fintype.card (PhpRestriction n m) * (2 * m) := by ring
  rw [hCount]
  calc
    (∑ ρ : PhpRestriction n m,
        ((Finset.univ : Finset (Fin (b + 1) → Fq)).filter
          (fun P => krajicekChiEvent d T ρ P)).card) * n
      ≤ (sAvoid.card + sHit.card * (Fintype.card Fq) ^ (b + 1)) * n :=
          Nat.mul_le_mul_right n hSplit
    _ = sAvoid.card * n + (sHit.card * n) * (Fintype.card Fq) ^ (b + 1) := by ring
    _ ≤ Fintype.card (PhpRestriction n m) * n +
          (Fintype.card (PhpRestriction n m) * (2 * m)) * (Fintype.card Fq) ^ (b + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right n hAvoidCardLe)
            (Nat.mul_le_mul_right _ hHitMulLe)
    _ = Fintype.card (PhpRestriction n m) *
          (n + 2 * m * (Fintype.card Fq) ^ (b + 1)) := by ring

/-- **Explicit Rational Uniform-Path Equation (3) Probability Bound
`Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{-(b + 1)} + 4d / n` on `compressedLemmaFourHoleSumTree`**:
at `m = 2d` (`2d ≤ n`, `1 ≤ n`), uniform-path Equation (3) on the compressed depth-`(b + 1)`
degree-two tree is bounded above over every finite field `Fq` by `1 / |Fq|^{b + 1} + (4 * d) / n`
(so at `q = 2, d = 2` and `b = ⌈log_2(n + 1)⌉`, depth `b + 1` is within an additive constant of the
proved `n - 3 ≤ |Fq|^e` minimum while `Pr[χ = 1] ≤ 1 / (2(n + 1)) + 8 / n → 0`, isolating an
optimal-depth obstruction at `q = 2` to Krajíček's §6 constant bound suggestion while leaving
inverse-polynomial Eq. (3) open). -/
theorem compressedLemmaFourHoleSumTree_krajicekEquationThree_prob_le
    {Fq : Type*} [Field Fq] [Fintype Fq] {n d : ℕ}
    (hn : 1 ≤ n) (hd : 2 * d ≤ n) (j₀ j₁ : Fin n) (b : ℕ)
    [DecidablePred (fun x : PhpRestriction n (2 * d) × (Fin (b + 1) → Fq) =>
      krajicekChiEvent d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) x.1 x.2)] :
    (Fintype.card { x : PhpRestriction n (2 * d) × (Fin (b + 1) → Fq) //
        krajicekChiEvent d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) x.1 x.2 } : ℚ) /
      ((Fintype.card (PhpRestriction n (2 * d)) : ℚ) *
        ((Fintype.card Fq : ℚ) ^ (b + 1))) ≤
    (1 : ℚ) / ((Fintype.card Fq : ℚ) ^ (b + 1)) +
      ((4 * d : ℕ) : ℚ) / (n : ℚ) := by
  have hNat :
      Fintype.card { x : PhpRestriction n (2 * d) × (Fin (b + 1) → Fq) //
          krajicekChiEvent d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) x.1 x.2 } * n ≤
        Fintype.card (PhpRestriction n (2 * d)) *
          (n + (4 * d) * (Fintype.card Fq) ^ (b + 1)) := by
    simpa [Nat.mul_assoc, show 2 * (2 * d) = 4 * d by omega] using
      (compressedLemmaFourHoleSumTree_krajicekEquationThree_upper_bound
        (Fq := Fq) (m := 2 * d) d j₀ j₁ b)
  have hCast :
      (Fintype.card { x : PhpRestriction n (2 * d) × (Fin (b + 1) → Fq) //
          krajicekChiEvent d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) x.1 x.2 } : ℚ) *
        (n : ℚ) ≤
      (Fintype.card (PhpRestriction n (2 * d)) : ℚ) *
        ((n : ℚ) + ((4 * d : ℕ) : ℚ) * ((Fintype.card Fq : ℚ) ^ (b + 1))) := by
    exact_mod_cast hNat
  let CRes : ℚ := (Fintype.card (PhpRestriction n (2 * d)) : ℚ)
  let QPow : ℚ := ((Fintype.card Fq : ℚ) ^ (b + 1))
  let Nq : ℚ := (n : ℚ)
  have hCResPos : (0 : ℚ) < CRes := Nat.cast_pos.mpr (card_phpRestriction_pos hd)
  have hQPowPos : (0 : ℚ) < QPow := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (b + 1)
  have hNqPos : (0 : ℚ) < Nq := Nat.cast_pos.mpr hn
  have hDenPos : (0 : ℚ) < (CRes * QPow) * Nq := mul_pos (mul_pos hCResPos hQPowPos) hNqPos
  have hCResNe : CRes ≠ 0 := ne_of_gt hCResPos
  have hQPowNe : QPow ≠ 0 := ne_of_gt hQPowPos
  have hNqNe : Nq ≠ 0 := ne_of_gt hNqPos
  calc
    (Fintype.card { x : PhpRestriction n (2 * d) × (Fin (b + 1) → Fq) //
        krajicekChiEvent d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) x.1 x.2 } : ℚ) /
        (CRes * QPow)
      = ((Fintype.card { x : PhpRestriction n (2 * d) × (Fin (b + 1) → Fq) //
            krajicekChiEvent d (compressedLemmaFourHoleSumTree Fq j₀ j₁ b) x.1 x.2 } : ℚ) * Nq) /
          ((CRes * QPow) * Nq) :=
        (mul_div_mul_right _ _ hNqNe).symm
    _ ≤ (CRes * (Nq + ((4 * d : ℕ) : ℚ) * QPow)) / ((CRes * QPow) * Nq) :=
        div_le_div_of_nonneg_right hCast (le_of_lt hDenPos)
    _ = (Nq + ((4 * d : ℕ) : ℚ) * QPow) / (QPow * Nq) := by
        rw [mul_assoc CRes QPow Nq]
        exact mul_div_mul_left _ _ hCResNe
    _ = Nq / (QPow * Nq) + (((4 * d : ℕ) : ℚ) * QPow) / (QPow * Nq) :=
        add_div _ _ _
    _ = (1 : ℚ) / QPow + ((4 * d : ℕ) : ℚ) / Nq := by
        have h1 : Nq / (QPow * Nq) = (1 : ℚ) / QPow := by
          simpa [one_mul] using (mul_div_mul_right (1 : ℚ) QPow hNqNe)
        have h2 : (((4 * d : ℕ) : ℚ) * QPow) / (QPow * Nq) = ((4 * d : ℕ) : ℚ) / Nq := by
          rw [mul_comm QPow Nq]
          exact mul_div_mul_right ((4 * d : ℕ) : ℚ) Nq hQPowNe
        rw [h1, h2]

end TruthMines.PvsNPBarriers.LemmaFour
