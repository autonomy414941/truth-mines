module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

/-!
# Vocabulary for Krajíček's `¬PHP_n` Polynomial Calculus Search Trees, Designs, and Lemma 4.4 / 5.1

Defines `¬PHP_n` polynomial axioms, the degree-`≤ d` PC subspace, partial injective restrictions
`PhpRestriction`, `PhpSearchTree`, Equation (2) event `krajicekChiEvent`, `PhpFiniteDesign`,
Lemma 5.1 expected error `lemma5_1ExpectedError`, `SatisfiesKrajicekLemma4`, `readOnceColumnTree`,
`lemma4HoleSumTree`, `compressedLemma4HoleSumTree`, and `zeroEvalPath`.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.PvsNPBarriers.Lemma4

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

/-- Uniform-depth-`e` `𝔽_q[Var(¬PHP_n)]`-search tree with leaf labels in `PhpVar n = [n + 1] × [n]`
(`arXiv:2609.35927`, §§3, 5). -/
inductive PhpSearchTree (Fq : Type*) [CommRing Fq] (n : ℕ) : ℕ → Type _
  | leaf : PhpVar n → PhpSearchTree Fq n 0
  | query {e : ℕ} : MvPolynomial (PhpVar n) Fq →
      (Fq → PhpSearchTree Fq n e) → PhpSearchTree Fq n (e + 1)

/-- Tail of a path `P : Fin (e + 1) → Fq`. -/
def tailPhpPath {Fq : Type*} {e : ℕ} (P : Fin (e + 1) → Fq) : Fin e → Fq :=
  fun t => P t.succ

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

/-- Oblivious uniform-depth-`e` `¬PHP_n` search tree querying `queries t` at depth `t` and labeling
leaf `P : Fin e → Fq` by `lab P`. -/
noncomputable def obliviousPhpTree {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ}, (Fin e → MvPolynomial (PhpVar n) Fq) → ((Fin e → Fq) → PhpVar n) →
      PhpSearchTree Fq n e
  | 0, _, lab => .leaf (lab fun i => i.elim0)
  | _ + 1, queries, lab =>
      .query (queries 0) (fun a =>
        obliviousPhpTree (fun t => queries t.succ) (fun tail => lab (Fin.cons a tail)))

/-- **Read-Once Column Variable Search Tree**: queries the `e` pairwise distinct variables
`X (0, j₀), X (1, j₀), …, X (e - 1, j₀)` (`e ≤ n + 1`) along every path with leaf labels `lab`. -/
noncomputable def readOnceColumnTree (Fq : Type*) [CommRing Fq] {n e : ℕ}
    (he : e ≤ n + 1) (j₀ : Fin n) (lab : (Fin e → Fq) → PhpVar n) :
    PhpSearchTree Fq n e :=
  obliviousPhpTree (fun t : Fin e => MvPolynomial.X ((⟨t.1, by omega⟩ : Fin (n + 1)), j₀)) lab

/-- A linear functional `L` is a restricted degree-`d` design on `(¬PHP_n)^ρ` (`L ∈ Des(n, d)^ρ`,
`arXiv:2609.35927`, Corollary 4.2 & Definition 4.3) iff `L(1) = 1` and `L` vanishes on `V(n, d)^ρ`. -/
def IsPhpRestrictedDesign {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (d : ℕ) (ρ : PhpRestriction n m) (L : MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) : Prop :=
  L 1 = 1 ∧ ∀ v ∈ (phpPcSubspace Fq n d).map (applyPhpRestriction Fq ρ).toLinearMap, L v = 0

/-- Monomial exponent tables of total degree at most `d` on `PhpVar n` (`S(n, d)` basis). -/
abbrev PhpBoundedMonomial (n d : ℕ) : Type :=
  { f : PhpVar n → Fin (d + 1) // (∑ p : PhpVar n, (f p).1) ≤ d }

/-- Conversion from `PhpBoundedMonomial n d` to `PhpVar n →₀ ℕ`. -/
noncomputable def boundedMonomialToFinsupp {n d : ℕ} (f : PhpBoundedMonomial n d) :
    PhpVar n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun p => (f.1 p).1) (fun _ _ => Finset.mem_univ _)

/-- Linear map assigning to each finite table `w : PhpBoundedMonomial n d → Fq` on `S(n, d)`
its degree-`≤ d` linear functional on `MvPolynomial (PhpVar n) Fq`. -/
noncomputable def linearMapOfBoundedTable (Fq : Type*) [CommRing Fq] (n d : ℕ) :
    (PhpBoundedMonomial n d → Fq) →ₗ[Fq] (MvPolynomial (PhpVar n) Fq →ₗ[Fq] Fq) where
  toFun w := ∑ f : PhpBoundedMonomial n d, w f • MvPolynomial.lcoeff Fq (boundedMonomialToFinsupp f)
  map_add' w₁ w₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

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

/-- **Krajíček's Exact Lemma 5.1 Expected Pseudo-Solution Error `E_ρ[Err(ρ)]`** (`ℚ`-valued):
`ρ` is sampled uniformly from `PhpRestriction n m`, and `D` is sampled uniformly from the finite
restricted design space `PhpFiniteDesign Fq d ρ` (`Des(n, d)^ρ`, `arXiv:2609.35927`, Lemma 5.1). -/
noncomputable def lemma5_1ExpectedError {Fq : Type*} [CommRing Fq] [Fintype Fq]
    {n m e : ℕ} (d : ℕ) (T : PhpSearchTree Fq n e) : ℚ :=
  (∑ ρ : PhpRestriction n m,
    ((@Finset.filter (PhpFiniteDesign Fq d ρ)
        (fun D => phpTreeErrsOn ρ (phpFiniteDesignLinearMap D) T)
        (Classical.decPred _) Finset.univ).card : ℚ) /
    (Fintype.card (PhpFiniteDesign Fq d ρ) : ℚ)) /
  (Fintype.card (PhpRestriction n m) : ℚ)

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
def SatisfiesKrajicekLemma4 {Fq : Type*} [CommRing Fq] {n m e : ℕ}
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

/-- Partial column-sum polynomial `∑_{lo ≤ i < hi} x_{i, j₀}` used in Krajíček's Lemma 4.4
binary search (`arXiv:2609.35927`, lines 589–594). -/
noncomputable def phpHoleIntervalSum (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ : Fin n) (lo hi : ℕ) : MvPolynomial (PhpVar n) Fq :=
  ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => lo ≤ i.1 ∧ i.1 < hi),
    MvPolynomial.X (i, j₀)

/-- Recursive `k`-step binary-search subtree of depth `2 * k` from Krajíček's Lemma 4.4:
given the root evaluation `v₁ = ω(phpHoleSum Fq j₁)`, bisects `[lo, hi)` by querying
`uLeft = phpHoleIntervalSum Fq j₀ lo mid` and `uLeft * phpHoleSum Fq j₁` (both of degree `≤ 2`). -/
noncomputable def lemma4BisectTree (Fq : Type*) [CommRing Fq] {n : ℕ}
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
              lemma4BisectTree Fq j₀ j₁ v₁ k lo mid hLeft.2 (by omega)
            else
              lemma4BisectTree Fq j₀ j₁ v₁ k mid hi (by omega) hHi))

/-- **Literal Unpadded Krajíček Lemma 4.4 Binary-Search Tree (`PhpSearchTree Fq n (2 * k + 1)`)**:
queries `phpHoleSum Fq j₁` at the root, then performs `k` bisection rounds (`2^k ≥ n + 1`) to
isolate a live variable `(i, j₀) ∈ D^ρ × R^ρ` whenever `(phpHoleSum Fq j₀, phpHoleSum Fq j₁)`
is a conflict pair for `ω = (ρ, L)`. -/
noncomputable def lemma4HoleSumTree (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (k : ℕ) : PhpSearchTree Fq n (2 * k + 1) :=
  .query (phpHoleSum Fq j₁) (fun v₁ =>
    lemma4BisectTree Fq j₀ j₁ v₁ k 0 (n + 1) (Nat.zero_lt_succ n) (le_refl (n + 1)))

/-- Recursive `b`-step compressed binary-search subtree of depth `b`:
given the root evaluation `v₁ = ω(phpHoleSum Fq j₁)`, queries the single shifted degree-two
polynomial `uLeft * (phpHoleSum Fq j₁ - C v₁)` in each bisection round (`arXiv:2609.35927`,
Lemma 4.4 & §6), evaluating by linearity to `aProd - aU * v₁` and halving the bisection depth
from `2 * b` to `b` while reaching the exact same leaf on every linear functional. -/
noncomputable def compressedLemma4BisectTree (Fq : Type*) [CommRing Fq] {n : ℕ}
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
            compressedLemma4BisectTree Fq j₀ j₁ v₁ b lo mid hLeft.2 (by omega)
          else
            compressedLemma4BisectTree Fq j₀ j₁ v₁ b mid hi (by omega) hHi)

/-- **Compressed Depth-`(b + 1)` Krajíček Lemma 4.4 Binary-Search Tree
(`PhpSearchTree Fq n (b + 1)`)**:
queries `phpHoleSum Fq j₁` at the root (`v₁`), then performs `b` single-query degree-two bisection
rounds querying `U * (S₁ - v₁)`, achieving depth `b + 1`. -/
noncomputable def compressedLemma4HoleSumTree (Fq : Type*) [CommRing Fq] {n : ℕ}
    (j₀ j₁ : Fin n) (b : ℕ) : PhpSearchTree Fq n (b + 1) :=
  .query (phpHoleSum Fq j₁) (fun v₁ =>
    compressedLemma4BisectTree Fq j₀ j₁ v₁ b 0 (n + 1) (Nat.zero_lt_succ n) (le_refl (n + 1)))

end TruthMines.Results.PvsNPBarriers.Lemma4

namespace TruthMines.Results.PvsNPBarriers

/-- Canonical zero-evaluation path `P_const` in `T : Lemma4.PhpSearchTree Fq n e`, answering
each query `g` by `g(0)` (`MvPolynomial.constantCoeff g`). -/
noncomputable def zeroEvalPath {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ}, Lemma4.PhpSearchTree Fq n e → (Fin e → Fq)
  | 0, .leaf _ => fun i => i.elim0
  | _ + 1, .query g child =>
      Fin.cons (MvPolynomial.constantCoeff g)
        (zeroEvalPath (child (MvPolynomial.constantCoeff g)))

end TruthMines.Results.PvsNPBarriers
