import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-!
# Maurer–Cartan Flatness of `LogForms` and Unconditional Ackermann–Computability Clauses of `EffectiveFaltingsCosets`

Reconstructs and machine-checks two core pillars of Levent Alpöge's `EffectiveFaltingsCosets.lean`
(publicly released December 7, 2026):

1. **Pure-`Derivation` Maurer–Cartan Flatness & Group-Translation Invariance
   (`maurerCartan_lieBracket_value_zero_of_baseFieldPairing`,
   `maurerCartan_dualDerivations_commute_on_mvPolynomial`,
   `groupLaw_invariant_preserves_logForms_of_constantTranslate`)**:
   Formalizes `Corollaries.LogCotangent.LogForms` (`InChart`, `value`, `Spanning`, `Closed`,
   `Point`, `Point.Has`, `GroupLaw`, `GroupLaw.invariant`) verbatim. Proves that whenever `ω` is
   both `Closed` (`D (ω_a(D')) - D' (ω_a(D)) = ω_a(⁅D, D'⁆)`) and `Spanning`, any two
   `k`-derivations `D, D' : Derivation k L L` whose 1-form pairings at `(o, x)` lie in the base
   field `k` (such as a dual basis `ω_a(D_b) = δ_{ab}`) satisfy `ω_a(⁅D, D'⁆) = 0` for all `a`,
   hence `⁅D, D'⁆ (x l) = 0` for all `l`, and therefore commute identically across the entire
   coordinate polynomial ring `k[X₀, ..., Xᵣ]` (`D (D' (aeval x P)) = D' (D (aeval x P))`). This
   establishes order-independent higher Stepanov–Taylor differential jets without `p`-adic
   integration or formal group logarithms, while `GroupLaw.invariant` preserves all logarithmic
   1-form values under translation by `D`-constant points.

2. **Unconditional Settlement of the Computability and Ackermann-Hierarchy Clauses of
   `EffectiveFaltingsCosets.ExplicitWith vojtaConst`
   (`primrec_iterate_jump_vojtaConst`, `computable_iterate_jump_vojtaConst`,
   `iterate_jump_vojtaConst_le_ack`)**:
   Formalizes `constantSizeC`, `comparisonConstant`, `comparisonConstantDiagonal`,
   `auxiliaryConstant`, `constantM`, `constantC`, `constantH`, `derivativeConstant`,
   `constantZero`, `primitiveElementConstant`, `normFormConstant`, `cRel`, `blockSize`, `jump`,
   `baseBound`, `vojtaBound`, and `vojtaConst` verbatim from `EffectiveFaltingsCosets.lean`, and
   proves unconditionally:
   - `∀ j : ℕ, Computable (jump^[j] vojtaConst)` (in fact `Primrec (jump^[j] vojtaConst)` for
     every fixed `j : ℕ`), and
   - `∀ j b : ℕ, jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5)`,
   settling the first two top-level conjuncts of `ExplicitWith vojtaConst` outright and certifying
   the numerical transition `(12 + 5, 12 + 6) = (17, 18)` from `ExplicitWith vojtaConst` to
   `AckermannBounds`.
-/

set_option autoImplicit false

namespace TruthMines.MaurerCartanRidoutSkolemReductions

/-! ## Section 1: Verbatim `LogForms` Maurer–Cartan Flatness & Translation Invariance -/

section LogFormsMaurerCartan

open MvPolynomial

/-- Projective interior condition from `EffectiveFaltingsCosets.lean` (`Corollaries.LogCotangent.Interior`). -/
def LogCotangentInterior {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

/-- Tangent condition from `EffectiveFaltingsCosets.lean` (`Arithmetic.AmpleCotangent.Tangent`). -/
def AmpleCotangentTangent {F : Type} [Field F] {r : ℕ} {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L]
    (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

/-- Chart-local logarithmic 1-form evaluation (`Corollaries.LogCotangent.logValue`) from
`EffectiveFaltingsCosets.lean`. -/
noncomputable def logCotangentValue {k : Type} [Field k] {r : ℕ}
    (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

/-- Verbatim `Corollaries.LogCotangent.LogForms` structure from `EffectiveFaltingsCosets.lean`. -/
structure VerbatimLogForms {k : Type} [Field k] {r : ℕ} {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
    (∀ i, aeval x (ρ i) = 0) → LogCotangentInterior Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  radial : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
    (∀ i, aeval x (ρ i) = 0) → LogCotangentInterior Λ x →
    ∀ a b, x b ≠ 0 → logCotangentValue M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L),
    AmpleCotangentTangent ρ x y → LogCotangentInterior Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 →
      logCotangentValue M (c a b) (Λ b) b x y = logCotangentValue M (c a b') (Λ b') b' x y

namespace VerbatimLogForms

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

/-- Verbatim `LogForms.InChart` from `EffectiveFaltingsCosets.lean`. -/
def InChart (ω : VerbatimLogForms ρ) (o : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

/-- Verbatim `LogForms.value` from `EffectiveFaltingsCosets.lean`. -/
noncomputable def value (ω : VerbatimLogForms ρ) (a : Fin ω.g) (o : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

/-- Verbatim `LogForms.Spanning` from `EffectiveFaltingsCosets.lean`. -/
def Spanning (ω : VerbatimLogForms ρ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L),
    ω.InChart o x →
    ∀ D : Derivation k L L, (∀ a, ω.value a o x D = 0) → ∀ l, D (x l) = 0

/-- Verbatim `LogForms.Closed` (Maurer–Cartan exterior differential vanishing) from
`EffectiveFaltingsCosets.lean`. -/
def Closed (ω : VerbatimLogForms ρ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L),
    ω.InChart o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value a o x D') - D' (ω.value a o x D) =
        ω.value a o x (⁅D, D'⁆ : Derivation k L L)

/-- Verbatim projective interior points `LogForms.Point` from `EffectiveFaltingsCosets.lean`. -/
def Point (ω : VerbatimLogForms ρ) (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) //
    (∀ i, aeval P.rep (ρ i) = 0) ∧ LogCotangentInterior ω.Λ P.rep}

/-- Verbatim projective coordinate representation `LogForms.Point.Has`. -/
def Point.Has {ω : VerbatimLogForms ρ} {L : Type} [Field L] [Algebra k L]
    (P : ω.Point L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

/-- Verbatim algebraic group-law structure `LogForms.GroupLaw` from `EffectiveFaltingsCosets.lean`. -/
structure GroupLaw (ω : VerbatimLogForms ρ) where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.Point L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) (x y : Fin (r + 1) → L),
    P.Has x → Q.Has y → ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) (x y : Fin (r + 1) → L),
    P.Has x → Q.Has y → ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 →
      ((group L).sub P Q).Has fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L)
    (x y z : Fin (r + 1) → L) (o o' o'' : Fin (r + 1)),
    P.Has x → Q.Has y → ((group L).sub P Q).Has z →
    ω.InChart o x → ω.InChart o' y → ω.InChart o'' z →
    ∀ a (D : Derivation k L L), ω.value a o'' z D = ω.value a o x D - ω.value a o' y D

/-- **Maurer–Cartan Lie-Bracket Vanishing on Base-Field Pairings**:
If `ω` is `Closed` at `(o, x)` and two `k`-derivations `D, D' : Derivation k L L` take base-field
values `c_a, c'_a ∈ k` under `ω.value a o x`, then `ω.value a o x ⁅D, D'⁆ = 0` for every `a`. -/
theorem maurerCartan_lieBracket_value_zero_of_baseFieldPairing
    (ω : VerbatimLogForms ρ) (hclosed : ω.Closed)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hchart : ω.InChart o x) (D D' : Derivation k L L)
    (hD : ∀ a : Fin ω.g, ∃ c : k, ω.value a o x D = algebraMap k L c)
    (hD' : ∀ a : Fin ω.g, ∃ c' : k, ω.value a o x D' = algebraMap k L c') :
    ∀ a : Fin ω.g, ω.value a o x (⁅D, D'⁆ : Derivation k L L) = 0 := by
  intro a
  rcases hD a with ⟨c, hc⟩
  rcases hD' a with ⟨c', hc'⟩
  rw [← hclosed L o x hchart a D D', hc, hc', Derivation.map_algebraMap,
    Derivation.map_algebraMap, sub_self]

/-- **Pure-Algebraic Commutativity of Dual Logarithmic Derivations on the Coordinate Ring**:
If `ω` satisfies both `Closed` and `Spanning`, then any two `k`-derivations `D, D' : Derivation k L L`
with base-field 1-form pairings at `(o, x)` (in particular any dual basis `ω_a(D_b) = δ_{ab}`)
annihilate every coordinate under `⁅D, D'⁆` and commute identically on `aeval x P` for every
multivariate polynomial `P ∈ k[X₀, ..., Xᵣ]`, yielding order-independent higher Stepanov–Taylor
differential jets without `p`-adic integration. -/
theorem maurerCartan_dualDerivations_commute_on_mvPolynomial
    (ω : VerbatimLogForms ρ) (hclosed : ω.Closed) (hspan : ω.Spanning)
    {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hchart : ω.InChart o x) (D D' : Derivation k L L)
    (hD : ∀ a : Fin ω.g, ∃ c : k, ω.value a o x D = algebraMap k L c)
    (hD' : ∀ a : Fin ω.g, ∃ c' : k, ω.value a o x D' = algebraMap k L c')
    (P : MvPolynomial (Fin (r + 1)) k) :
    D (D' (aeval x P)) = D' (D (aeval x P)) := by
  have hval0 : ∀ a : Fin ω.g, ω.value a o x (⁅D, D'⁆ : Derivation k L L) = 0 :=
    ω.maurerCartan_lieBracket_value_zero_of_baseFieldPairing hclosed hchart D D' hD hD'
  have hcoord : ∀ l : Fin (r + 1), (⁅D, D'⁆ : Derivation k L L) (x l) = 0 :=
    hspan L o x hchart (⁅D, D'⁆ : Derivation k L L) hval0
  suffices hlie : (⁅D, D'⁆ : Derivation k L L) (aeval x P) = 0 by
    rw [Derivation.commutator_apply, sub_eq_zero] at hlie
    exact hlie
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, Derivation.map_algebraMap]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, add_zero]
  | mul_X p l ihp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, ihp, hcoord l, mul_zero, smul_eq_mul,
      zero_add]

/-- **Group-Translation Invariance of Logarithmic 1-Forms Along `D`-Constant Coset Shifts**:
Under `G.invariant`, subtracting a point `Q` with chart coordinates `(o', y)` annihilated by `D`
(`∀ l, D (y l) = 0`, e.g. an algebraic coset translate constant over the differentiation base)
preserves every logarithmic 1-form evaluation identically: `ω.value a o'' z D = ω.value a o x D`. -/
theorem groupLaw_invariant_preserves_logForms_of_constantTranslate
    (ω : VerbatimLogForms ρ) (G : ω.GroupLaw)
    {L : Type} [Field L] [Algebra k L] {P Q : ω.Point L}
    {x y z : Fin (r + 1) → L} {o o' o'' : Fin (r + 1)}
    (hx : P.Has x) (hy : Q.Has y) (hz : ((G.group L).sub P Q).Has z)
    (hxo : ω.InChart o x) (hyo : ω.InChart o' y) (hzo : ω.InChart o'' z)
    (D : Derivation k L L) (hy_const : ∀ l : Fin (r + 1), D (y l) = 0)
    (a : Fin ω.g) :
    ω.value a o'' z D = ω.value a o x D := by
  rw [G.invariant L P Q x y z o o' o'' hx hy hz hxo hyo hzo a D]
  have hy_val : ω.value a o' y D = 0 := by
    unfold value
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hy_const l, mul_zero]
  rw [hy_val, sub_zero]

end VerbatimLogForms

end LogFormsMaurerCartan

/-! ## Section 2: Verbatim `vojtaConst` Spine, `Primrec` / `Computable` Closure, and `ack (12 + j) (b + 5)` -/

section VojtaAckermannHierarchy

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)

def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (constantSizeC k) + 1) * constantSizeC k

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))

def constantZero : ℕ → ℕ := derivativeConstant comparisonConstantDiagonal auxiliaryConstant

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def blockSize (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k)

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def baseBound (B blk : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blk j) + 1) * (blk j + 1)

def vojtaBound (B blk : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blk)

def vojtaConst : ℕ → ℕ := vojtaBound constantZero blockSize

/-! ### Part 2A: Unconditional `Primrec` & `Computable` Proofs for `jump^[j] vojtaConst` -/

lemma primrec₂_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma primrec_pow_const {f : ℕ → ℕ} (hf : Primrec f) (c : ℕ) :
    Primrec (fun k => f k ^ c) :=
  primrec₂_nat_pow.comp hf (Primrec.const c)

private lemma primrec_const_pow (c : ℕ) {f : ℕ → ℕ} (hf : Primrec f) :
    Primrec (fun k => c ^ f k) :=
  primrec₂_nat_pow.comp (Primrec.const c) hf

private lemma primrec_finset_sum_range {g : ℕ → ℕ} (hg : Primrec g) :
    Primrec (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), g j) := by
  have hfold : Primrec (fun k : ℕ =>
      (List.range (k + 1)).foldl (fun acc j => acc + g j) 0) :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
      (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (hg.comp (Primrec.snd.comp Primrec.snd))).to₂
  refine hfold.of_eq fun k => ?_
  have haux : ∀ n : ℕ, (List.range n).foldl (fun acc j => acc + g j) 0 =
      ∑ j ∈ Finset.range n, g j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]
  exact haux (k + 1)

lemma primrec_constantSizeC : Primrec constantSizeC :=
  primrec_const_pow 2 (primrec_const_pow 2 (primrec_const_pow 2
    (Primrec.nat_add.comp Primrec.id (Primrec.const 4))))

lemma primrec_comparisonConstantDiagonal : Primrec comparisonConstantDiagonal := by
  have hb : Primrec (fun k : ℕ => k ^ 2) := primrec_pow_const Primrec.id 2
  have hE : Primrec (fun k : ℕ =>
      100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) := by
    have h1 : Primrec (fun k => 100 * (k ^ 2 + 1) * k) :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 100) (Primrec.nat_add.comp hb (Primrec.const 1)))
        Primrec.id
    have h2 : Primrec (fun k => (2 * k ^ 2) ^ (k ^ 2)) :=
      primrec₂_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) hb) hb
    have h3 : Primrec (fun k => 10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1) :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_mul.comp (Primrec.const (10 ^ 4)) (primrec_pow_const hb 2)) h2)
          Primrec.id)
        (Primrec.const 1)
    exact Primrec.nat_mul.comp h1 h3
  have hAb : Primrec (fun k : ℕ =>
      4 * k * (5 + (k ^ 2 + 2) *
        (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
        2 * k ^ 2)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 5)
          (Primrec.nat_mul.comp (Primrec.nat_add.comp hb (Primrec.const 2)) hE))
        (Primrec.nat_mul.comp (Primrec.const 2) hb))
  have hH : Primrec (fun k : ℕ =>
      (3 ^ (25 + k ^ 2) *
        (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^
          (k ^ 2 + 2)) ^ (8 * k ^ 2)) :=
    primrec₂_nat_pow.comp
      (Primrec.nat_mul.comp
        (primrec_const_pow 3 (Primrec.nat_add.comp (Primrec.const 25) hb))
        (primrec₂_nat_pow.comp hE (Primrec.nat_add.comp hb (Primrec.const 2))))
      (Primrec.nat_mul.comp (Primrec.const 8) hb)
  have hY : Primrec (fun k : ℕ =>
      7 * k *
        ((3 ^ (25 + k ^ 2) *
          (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^
            (k ^ 2 + 2)) ^ (8 * k ^ 2)) *
        k ^ 2 *
        (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^ 3 *
        (4 * k * (5 + (k ^ 2 + 2) *
          (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
          2 * k ^ 2)) ^ 2) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id) hH)
          hb)
        (primrec_pow_const hE 3))
      (primrec_pow_const hAb 2)
  refine (Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_mul.comp (Primrec.const 100) hb) Primrec.id)
          (primrec_pow_const hE 3))
        hAb)
      (primrec₂_nat_pow.comp hY (Primrec.nat_mul.comp (Primrec.const 2) hb)))
    (Primrec.const 100)).of_eq fun _ => rfl

lemma primrec_auxiliaryConstant : Primrec auxiliaryConstant :=
  primrec_const_pow 2 (primrec_const_pow 2
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 100000) Primrec.id)
      (Primrec.const 100000)))

lemma primrec_constantZero : Primrec constantZero := by
  have hM : Primrec (constantM comparisonConstantDiagonal auxiliaryConstant) :=
    primrec_auxiliaryConstant.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (primrec_comparisonConstantDiagonal.comp
          (Primrec.nat_mul.comp (Primrec.const 20) (primrec_pow_const Primrec.id 4))))
  have hC : Primrec (constantC (constantM comparisonConstantDiagonal auxiliaryConstant)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_add.comp (hM.comp primrec_constantSizeC) (Primrec.const 1))
      primrec_constantSizeC
  exact primrec_pow_const
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const (10 ^ 4)) (primrec_pow_const Primrec.id 8))
      (Primrec.nat_add.comp
        (hC.comp (Primrec.nat_mul.comp (Primrec.const 1000) (primrec_pow_const Primrec.id 8)))
        (Primrec.const 1))) 2

lemma primrec_blockSize : Primrec blockSize := by
  have h1 : Primrec primitiveElementConstant :=
    Primrec.nat_mul.comp (Primrec.const 16)
      (primrec_pow_const (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) 3)
  have h2 : Primrec normFormConstant :=
    Primrec.nat_mul.comp (Primrec.const 16)
      (primrec_pow_const (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) 5)
  have h3 : Primrec (fun k => cRel k k) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 128)
        (primrec_pow_const (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) 2))
      (primrec_pow_const (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) 5)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 32)
      (primrec_pow_const (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) 2))
    (Primrec.nat_add.comp (Primrec.nat_add.comp h3 h2) h1)

lemma primrec_baseBound_constantZero : Primrec (baseBound constantZero blockSize) := by
  have hterm : Primrec (fun j : ℕ => (constantZero (blockSize j) + 1) * (blockSize j + 1)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_add.comp (primrec_constantZero.comp primrec_blockSize) (Primrec.const 1))
      (Primrec.nat_add.comp primrec_blockSize (Primrec.const 1))
  have hpow : Primrec (fun k : ℕ => (k + 2) ^ (k + 2)) :=
    primrec₂_nat_pow.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
  exact Primrec.nat_add.comp hpow (primrec_finset_sum_range hterm)

lemma primrec_jump {G : ℕ → ℕ} (hG : Primrec G) : Primrec (jump G) := by
  have h99 : Primrec (G^[99]) :=
    Primrec.nat_iterate (Primrec.const 99) Primrec.id (hG.comp Primrec.snd).to₂
  exact Primrec.nat_iterate h99 Primrec.id (hG.comp Primrec.snd).to₂

lemma primrec_iterate_jump {G : ℕ → ℕ} (hG : Primrec G) : ∀ k : ℕ, Primrec (jump^[k] G)
  | 0 => hG
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact primrec_jump (primrec_iterate_jump hG k)

/-- **Unconditional Proof of the First Clause of `EffectiveFaltingsCosets.ExplicitWith vojtaConst`**:
For every `j : ℕ`, `jump^[j] vojtaConst` is primitive recursive, and hence `Computable`. -/
theorem primrec_iterate_jump_vojtaConst (j : ℕ) : Primrec (jump^[j] vojtaConst) := by
  unfold vojtaConst vojtaBound
  rw [← Function.iterate_add_apply]
  exact primrec_iterate_jump primrec_baseBound_constantZero (j + 7)

theorem computable_iterate_jump_vojtaConst (j : ℕ) : Computable (jump^[j] vojtaConst) :=
  (primrec_iterate_jump_vojtaConst j).to_comp

/-! ### Part 2B: Unconditional Proof of `jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5)` -/

lemma iterate_ack_mono (m r : ℕ) : Monotone ((ack m)^[r]) := by
  induction r with
  | zero => exact monotone_id
  | succ r ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ack_mono_right m (ih hab)

lemma self_le_iterate_ack (m r x : ℕ) : x ≤ (ack m)^[r] x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_ack_right m _).le

lemma iterate_ack_le_ack_succ (m k z : ℕ) : (ack m)^[k] z ≤ ack (m + 1) (z + k) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    exact (lt_ack_right (m + 1) z).le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      ack m ((ack m)^[k] z) ≤ ack m (ack (m + 1) (z + k)) := ack_mono_right m ih
      _ = ack (m + 1) (z + k + 1) := (ack_succ_succ m (z + k)).symm

private lemma two_pow_add_two_le_ack_three (n : ℕ) : 2 ^ (n + 2) ≤ ack 3 n := by
  rw [ack_three, Nat.pow_succ 2 (n + 2)]
  have h4 : 4 ≤ 2 ^ (n + 2) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma six_mul_le_two_pow_add_two : ∀ n : ℕ, 6 * n ≤ 2 ^ (n + 2)
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | n + 4 => by
    have ih := six_mul_le_two_pow_add_two (n + 3)
    have h6 : 6 ≤ 2 ^ ((n + 3) + 2) := by
      calc
        6 ≤ 2 ^ 5 := by norm_num
        _ ≤ 2 ^ ((n + 3) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 2 ^ ((n + 4) + 2) = 2 ^ ((n + 3) + 2) * 2 := by
      rw [show (n + 4) + 2 = ((n + 3) + 2) + 1 by omega, Nat.pow_succ]
    omega

private lemma six_mul_le_ack_three (n : ℕ) : 6 * n ≤ ack 3 n :=
  (six_mul_le_two_pow_add_two n).trans (two_pow_add_two_le_ack_three n)

private lemma sq_le_two_pow_add_two : ∀ s : ℕ, s ^ 2 ≤ 2 ^ (s + 2)
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | s + 4 => by
    have ih := sq_le_two_pow_add_two (s + 3)
    have hpow : 2 ^ ((s + 4) + 2) = 2 ^ ((s + 3) + 2) * 2 := by
      rw [show (s + 4) + 2 = ((s + 3) + 2) + 1 by omega, Nat.pow_succ 2 ((s + 3) + 2)]
    have hring : (s + 4) ^ 2 + (s * s + 4 * s + 2) = (s + 3) ^ 2 * 2 := by ring
    omega

private lemma mul_le_iterate_ack_three_two (a b : ℕ) : a * b ≤ (ack 3)^[2] (a + b) := by
  have hsq : a * b ≤ (a + b) ^ 2 := by nlinarith
  have h1 : a * b ≤ ack 3 (a + b) :=
    (hsq.trans (sq_le_two_pow_add_two (a + b))).trans (two_pow_add_two_le_ack_three (a + b))
  exact h1.trans (self_le_iterate_ack 3 1 (ack 3 (a + b)))

private lemma pow_le_iterate_ack_three_three (a b : ℕ) : a ^ b ≤ (ack 3)^[3] (a + b) := by
  by_cases ha : a = 0
  · subst ha
    have h01 : 0 ^ b ≤ 1 := by cases b <;> simp
    have h1 : 1 ≤ ack 3 0 := by rw [ack_three]; norm_num
    exact h01.trans (h1.trans ((iterate_ack_mono 3 1 (Nat.zero_le _)).trans
      (self_le_iterate_ack 3 1 _)))
  · have ha_le : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
    have hab : a ^ b ≤ 2 ^ (a * b) := by
      calc
        a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left ha_le b
        _ = 2 ^ (a * b) := (Nat.pow_mul 2 a b).symm
    have h2ab : 2 ^ (a * b) ≤ ack 3 (a * b) :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2)).trans
        (two_pow_add_two_le_ack_three (a * b))
    calc
      a ^ b ≤ ack 3 (a * b) := hab.trans h2ab
      _ ≤ ack 3 ((ack 3)^[2] (a + b)) := ack_mono_right 3 (mul_le_iterate_ack_three_two a b)
      _ = (ack 3)^[3] (a + b) := rfl

private lemma large_linear_le_iterate_ack_three_three (x : ℕ) :
    100000 * x + 100000 ≤ (ack 3)^[3] x := by
  have h253 : 253 ≤ (ack 3)^[2] x := by
    have h0 : 253 ≤ (ack 3)^[2] 0 := by
      change 253 ≤ ack 3 (ack 3 0)
      norm_num [ack_three]
    exact h0.trans (iterate_ack_mono 3 2 (Nat.zero_le x))
  have hx_le : x ≤ (ack 3)^[2] x := self_le_iterate_ack 3 2 x
  set y := (ack 3)^[2] x
  have h2y : 100000 * y + 100000 ≤ 2 ^ (y + 2) := by
    have hy20 : 20 ≤ y := by omega
    have hsplit : y + 2 = 22 + (y - 20) := by omega
    rw [hsplit, Nat.pow_add]
    have h22 : 2 ^ 22 = 4194304 := by norm_num
    rw [h22]
    have hlt : y - 20 < 2 ^ (y - 20) := Nat.lt_two_pow_self
    have h1 : 1 ≤ 2 ^ (y - 20) := Nat.one_le_two_pow
    nlinarith
  calc
    100000 * x + 100000 ≤ 100000 * y + 100000 := by omega
    _ ≤ 2 ^ (y + 2) := h2y
    _ ≤ ack 3 y := two_pow_add_two_le_ack_three y
    _ = (ack 3)^[3] x := rfl

@[irreducible] private def ack3Iter (r k : ℕ) : ℕ := (ack 3)^[r] k

private lemma ack3Iter_def (r k : ℕ) : ack3Iter r k = (ack 3)^[r] k := by
  unfold ack3Iter; rfl

private lemma ack3Iter_mono (r : ℕ) : Monotone (ack3Iter r) := by
  intro a b hab
  rw [ack3Iter_def, ack3Iter_def]
  exact iterate_ack_mono 3 r hab

/-- `R3At r f`: `f k ≤ ack3Iter r k` for every `k : ℕ`, keeping the iterate count `r` opaque to `whnf`. -/
private def R3At (r : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, f k ≤ ack3Iter r k

private lemma r3_id : R3At 0 (fun k => k) :=
  fun k => by rw [ack3Iter_def]; exact le_rfl

private lemma r3_linear_large : R3At 3 (fun m => 100000 * m + 100000) :=
  fun m => by rw [ack3Iter_def]; exact large_linear_le_iterate_ack_three_three m

private lemma r3_const (c : ℕ) (hc : c ≤ 100000) : R3At 3 (fun _ => c) :=
  fun k => by
    have h : 100000 * k + 100000 ≤ ack3Iter 3 k := r3_linear_large k
    show c ≤ ack3Iter 3 k
    omega

private lemma r3_lift {r M : ℕ} (h : r ≤ M) (x : ℕ) :
    ack3Iter r x ≤ ack3Iter M x := by
  rw [ack3Iter_def, ack3Iter_def]
  have hsplit : M = (M - r) + r := by omega
  rw [hsplit, Function.iterate_add_apply]
  exact self_le_iterate_ack 3 (M - r) ((ack 3)^[r] x)

private lemma r3_mono {r M : ℕ} (h : r ≤ M) {f : ℕ → ℕ} (hf : R3At r f) : R3At M f :=
  fun k => (hf k).trans (r3_lift h k)

private lemma r3_add {r s : ℕ} {f g : ℕ → ℕ} (hf : R3At r f) (hg : R3At s g) :
    R3At (max r s + 1) (fun k => f k + g k) := by
  intro k
  have hfk : f k ≤ ack3Iter (max r s) k := (hf k).trans (r3_lift (le_max_left r s) k)
  have hgk : g k ≤ ack3Iter (max r s) k := (hg k).trans (r3_lift (le_max_right r s) k)
  rw [ack3Iter_def] at hfk hgk ⊢
  calc
    f k + g k ≤ 6 * (ack 3)^[max r s] k := by omega
    _ ≤ ack 3 ((ack 3)^[max r s] k) := six_mul_le_ack_three _
    _ = (ack 3)^[max r s + 1] k := (Function.iterate_succ_apply' (ack 3) (max r s) k).symm

private lemma r3_mul {r s : ℕ} {f g : ℕ → ℕ} (hf : R3At r f) (hg : R3At s g) :
    R3At (max r s + 3) (fun k => f k * g k) := by
  intro k
  have hadd := r3_add hf hg k
  rw [ack3Iter_def] at hadd ⊢
  calc
    f k * g k ≤ (ack 3)^[2] (f k + g k) := mul_le_iterate_ack_three_two (f k) (g k)
    _ ≤ (ack 3)^[2] ((ack 3)^[max r s + 1] k) := iterate_ack_mono 3 2 hadd
    _ = (ack 3)^[max r s + 3] k := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega

private lemma r3_pow {r s : ℕ} {f g : ℕ → ℕ} (hf : R3At r f) (hg : R3At s g) :
    R3At (max r s + 4) (fun k => f k ^ g k) := by
  intro k
  have hadd := r3_add hf hg k
  rw [ack3Iter_def] at hadd ⊢
  calc
    f k ^ g k ≤ (ack 3)^[3] (f k + g k) := pow_le_iterate_ack_three_three (f k) (g k)
    _ ≤ (ack 3)^[3] ((ack 3)^[max r s + 1] k) := iterate_ack_mono 3 3 hadd
    _ = (ack 3)^[max r s + 4] k := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega

private lemma r3_comp {r s : ℕ} {f g : ℕ → ℕ} (hf : R3At r f) (hg : R3At s g) :
    R3At (r + s) (fun k => f (g k)) := by
  intro k
  have h1 := hf (g k)
  have h2 := hg k
  rw [ack3Iter_def] at h1 h2 ⊢
  calc
    f (g k) ≤ (ack 3)^[r] (g k) := h1
    _ ≤ (ack 3)^[r] ((ack 3)^[s] k) := iterate_ack_mono 3 r h2
    _ = (ack 3)^[r + s] k := (Function.iterate_add_apply (ack 3) r s k).symm

private lemma r3_constantSizeC : R3At 20 constantSizeC :=
  r3_mono (by norm_num) <|
    r3_pow (r3_const 2 (by norm_num))
      (r3_pow (r3_const 2 (by norm_num))
        (r3_pow (r3_const 2 (by norm_num)) (r3_add r3_id (r3_const 4 (by norm_num)))))

private lemma r3_comparisonConstantDiagonal : R3At 120 comparisonConstantDiagonal := by
  have hb : R3At 7 (fun k => k ^ 2) :=
    r3_mono (by norm_num) (r3_pow r3_id (r3_const 2 (by norm_num)))
  have hE : R3At 35 (fun k =>
      100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) :=
    r3_mono (by norm_num) <|
      r3_mul
        (r3_mul (r3_mul (r3_const 100 (by norm_num)) (r3_add hb (r3_const 1 (by norm_num)))) r3_id)
        (r3_add
          (r3_mul
            (r3_mul
              (r3_mul (r3_const (10 ^ 4) (by norm_num)) (r3_pow hb (r3_const 2 (by norm_num))))
              (r3_pow (r3_mul (r3_const 2 (by norm_num)) hb) hb))
            r3_id)
          (r3_const 1 (by norm_num)))
  have hAb : R3At 50 (fun k =>
      4 * k * (5 + (k ^ 2 + 2) *
        (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
        2 * k ^ 2)) :=
    r3_mono (by norm_num) <|
      r3_mul (r3_mul (r3_const 4 (by norm_num)) r3_id)
        (r3_add
          (r3_add (r3_const 5 (by norm_num))
            (r3_mul (r3_add hb (r3_const 2 (by norm_num))) hE))
          (r3_mul (r3_const 2 (by norm_num)) hb))
  have hH : R3At 70 (fun k =>
      (3 ^ (25 + k ^ 2) *
        (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^
          (k ^ 2 + 2)) ^ (8 * k ^ 2)) :=
    r3_mono (by norm_num) <|
      r3_pow
        (r3_mul
          (r3_pow (r3_const 3 (by norm_num)) (r3_add (r3_const 25 (by norm_num)) hb))
          (r3_pow hE (r3_add hb (r3_const 2 (by norm_num)))))
        (r3_mul (r3_const 8 (by norm_num)) hb)
  have hY : R3At 90 (fun k =>
      7 * k *
        ((3 ^ (25 + k ^ 2) *
          (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^
            (k ^ 2 + 2)) ^ (8 * k ^ 2)) *
        k ^ 2 *
        (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^ 3 *
        (4 * k * (5 + (k ^ 2 + 2) *
          (100 * (k ^ 2 + 1) * k * (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
          2 * k ^ 2)) ^ 2) :=
    r3_mono (by norm_num) <|
      r3_mul
        (r3_mul
          (r3_mul (r3_mul (r3_mul (r3_const 7 (by norm_num)) r3_id) hH) hb)
          (r3_pow hE (r3_const 3 (by norm_num))))
        (r3_pow hAb (r3_const 2 (by norm_num)))
  exact r3_mono (by norm_num) <|
    r3_add
      (r3_mul
        (r3_mul
          (r3_mul
            (r3_mul (r3_mul (r3_const 100 (by norm_num)) hb) r3_id)
            (r3_pow hE (r3_const 3 (by norm_num))))
          hAb)
        (r3_pow hY (r3_mul (r3_const 2 (by norm_num)) hb)))
      (r3_const 100 (by norm_num))

private lemma r3_auxiliaryConstant : R3At 15 auxiliaryConstant :=
  r3_mono (by norm_num) <|
    r3_pow (r3_const 2 (by norm_num))
      (r3_pow (r3_const 2 (by norm_num)) r3_linear_large)

private lemma r3_constantM {rD rP : ℕ} {D P : ℕ → ℕ} (hD : R3At rD D) (hP : R3At rP P) :
    R3At (rP + (max 6 (rD + 10) + 3)) (constantM D P) := by
  unfold constantM
  exact r3_comp hP
    (r3_mul
      (show R3At 6 (fun k => 2 * k) from r3_mono (by norm_num) (r3_mul (r3_const 2 (by norm_num)) r3_id))
      (r3_comp hD
        (show R3At 10 (fun k => 20 * k ^ 4) from r3_mono (by norm_num)
          (r3_mul (r3_const 20 (by norm_num)) (r3_pow r3_id (r3_const 4 (by norm_num)))))))

private lemma r3_constantC {rF : ℕ} {F : ℕ → ℕ} (hF : R3At rF F) :
    R3At (max (max (rF + 20) 3 + 1) 20 + 3) (constantC F) := by
  unfold constantC
  exact r3_mul (r3_add (r3_comp hF r3_constantSizeC) (r3_const 1 (by norm_num))) r3_constantSizeC

private lemma r3_constantH {rF : ℕ} {F : ℕ → ℕ} (hF : R3At rF F) :
    R3At (max (max 10 (max (rF + 10) 3 + 1) + 3) 3 + 4) (constantH F) := by
  unfold constantH
  exact r3_pow
    (r3_mul
      (show R3At 10 (fun k => 10 ^ 4 * k ^ 8) from r3_mono (by norm_num)
        (r3_mul (r3_const (10 ^ 4) (by norm_num)) (r3_pow r3_id (r3_const 8 (by norm_num)))))
      (r3_add
        (r3_comp hF (show R3At 10 (fun k => 1000 * k ^ 8) from r3_mono (by norm_num)
          (r3_mul (r3_const 1000 (by norm_num)) (r3_pow r3_id (r3_const 8 (by norm_num))))))
        (r3_const 1 (by norm_num))))
    (r3_const 2 (by norm_num))

private lemma r3_constantZero : R3At 250 constantZero := by
  unfold constantZero derivativeConstant
  exact r3_mono (by norm_num)
    (r3_constantH (r3_constantC (r3_constantM r3_comparisonConstantDiagonal r3_auxiliaryConstant)))

private lemma r3_blockSize : R3At 40 blockSize :=
  r3_mono (by norm_num) <|
    r3_mul
      (r3_mul (r3_const 32 (by norm_num))
        (r3_pow (r3_add r3_id (r3_const 1 (by norm_num))) (r3_const 2 (by norm_num))))
      (r3_add
        (r3_add
          (r3_mul
            (r3_mul (r3_const 128 (by norm_num))
              (r3_pow (r3_add r3_id (r3_const 2 (by norm_num))) (r3_const 2 (by norm_num))))
            (r3_pow (r3_add r3_id (r3_const 2 (by norm_num))) (r3_const 5 (by norm_num))))
          (r3_mul (r3_const 16 (by norm_num))
            (r3_pow (r3_add r3_id (r3_const 2 (by norm_num))) (r3_const 5 (by norm_num)))))
        (r3_mul (r3_const 16 (by norm_num))
          (r3_pow (r3_add r3_id (r3_const 1 (by norm_num))) (r3_const 3 (by norm_num)))))

private lemma r3_sum_range {r : ℕ} {f : ℕ → ℕ} (hf : R3At r f) :
    R3At (max 4 r + 3) (fun k => ∑ j ∈ Finset.range (k + 1), f j) := by
  have hprod : R3At (max 4 r + 3) (fun k => (k + 1) * ack3Iter r k) :=
    r3_mul
      (show R3At 4 (fun k => k + 1) from r3_mono (by norm_num) (r3_add r3_id (r3_const 1 (by norm_num))))
      (show R3At r (ack3Iter r) from fun _ => le_rfl)
  intro k
  refine le_trans ?_ (hprod k)
  calc
    ∑ j ∈ Finset.range (k + 1), f j
      ≤ ∑ _j ∈ Finset.range (k + 1), ack3Iter r k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := by rw [Finset.mem_range] at hj; omega
        exact (hf j).trans (ack3Iter_mono r hjk)
    _ = (k + 1) * ack3Iter r k := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma r3_baseBound : R3At 400 (baseBound constantZero blockSize) := by
  have hterm : R3At 300 (fun j => (constantZero (blockSize j) + 1) * (blockSize j + 1)) :=
    r3_mono (by norm_num) <|
      r3_mul
        (r3_add (r3_comp r3_constantZero r3_blockSize) (r3_const 1 (by norm_num)))
        (r3_add r3_blockSize (r3_const 1 (by norm_num)))
  exact r3_mono (by norm_num) <|
    r3_add
      (r3_pow (r3_add r3_id (r3_const 2 (by norm_num))) (r3_add r3_id (r3_const 2 (by norm_num))))
      (r3_sum_range hterm)

private lemma add_const_le_ack_ge_four {m C : ℕ} (hm : 4 ≤ m) (hC : C ≤ 15000) (x : ℕ) :
    x + C ≤ ack m (x + 2) := by
  have hack4_1 : 32768 ≤ ack 4 1 := by
    have h40 : ack 4 0 = 13 := by
      rw [ack_succ_zero, ack_three]
      norm_num
    have h41 : ack 4 1 = ack 3 13 := by
      rw [ack_succ_succ 3 0, h40]
    rw [h41]
    exact (by norm_num : 32768 ≤ 2 ^ (13 + 2)).trans (two_pow_add_two_le_ack_three 13)
  rcases le_or_gt x 15000 with hx | hx
  · have h1 : x + C ≤ 32768 := by omega
    exact h1.trans (hack4_1.trans (ack_le_ack hm (by omega)))
  · have h1 : x + C ≤ 6 * (x + 2) := by omega
    exact h1.trans ((six_mul_le_ack_three (x + 2)).trans (ack_le_ack (by omega) le_rfl))

private lemma baseBound_le_ack_four_triple (k : ℕ) :
    baseBound constantZero blockSize k ≤ (ack 4)^[3] (k + 2) := by
  have h0 : baseBound constantZero blockSize k ≤ (ack 3)^[400] k := by
    rw [← ack3Iter_def]; exact r3_baseBound k
  have h1 : baseBound constantZero blockSize k ≤ ack 4 (k + 400) :=
    h0.trans (iterate_ack_le_ack_succ 3 400 k)
  have h2 : ack 4 (k + 400) ≤ ack 4 (ack 4 (k + 2)) :=
    ack_mono_right 4 (add_const_le_ack_ge_four (by omega) (by norm_num) k)
  exact (h1.trans h2).trans (self_le_iterate_ack 4 1 _)

private lemma jump_preserves_ack_triple {m : ℕ} (hm : 4 ≤ m) {G : ℕ → ℕ}
    (hG : ∀ x : ℕ, G x ≤ (ack m)^[3] (x + 2)) (x : ℕ) :
    jump G x ≤ (ack (m + 1))^[3] (x + 2) := by
  have hG4 : ∀ y : ℕ, G y ≤ (ack m)^[4] y := by
    intro y
    have hy2 : y + 2 ≤ ack m y := by
      have := add_add_one_le_ack m y
      omega
    calc
      G y ≤ (ack m)^[3] (y + 2) := hG y
      _ ≤ (ack m)^[3] (ack m y) := iterate_ack_mono m 3 hy2
      _ = (ack m)^[4] y := (Function.iterate_succ_apply (ack m) 3 y).symm
  have hiter : ∀ t y : ℕ, G^[t] y ≤ (ack m)^[4 * t] y := by
    intro t
    induction t with
    | zero => intro y; simp
    | succ t ih =>
      intro y
      rw [Function.iterate_succ_apply']
      calc
        G (G^[t] y) ≤ (ack m)^[4] (G^[t] y) := hG4 _
        _ ≤ (ack m)^[4] ((ack m)^[4 * t] y) := iterate_ack_mono m 4 (ih y)
        _ = (ack m)^[4 * (t + 1)] y := by
          rw [← Function.iterate_add_apply]
          congr 1
          omega
  have hT : G^[99] x ≤ ack (m + 1) (x + 396) :=
    (hiter 99 x).trans (iterate_ack_le_ack_succ m (4 * 99) x)
  have hj1 : jump G x ≤ ack (m + 1) (x + 4 * ack (m + 1) (x + 396)) := by
    unfold jump
    calc
      G^[G^[99] x] x ≤ (ack m)^[4 * G^[99] x] x := hiter (G^[99] x) x
      _ ≤ ack (m + 1) (x + 4 * G^[99] x) := iterate_ack_le_ack_succ m _ x
      _ ≤ ack (m + 1) (x + 4 * ack (m + 1) (x + 396)) :=
        ack_mono_right (m + 1) (by omega)
  set A := ack (m + 1) (x + 396)
  have hx_le_A : x ≤ A := by
    have := (lt_ack_right (m + 1) (x + 396)).le
    omega
  have h6A : x + 4 * A ≤ ack (m + 1) (x + 397) := by
    calc
      x + 4 * A ≤ 6 * A := by omega
      _ ≤ ack 3 A := six_mul_le_ack_three A
      _ ≤ ack m A := ack_le_ack (by omega) le_rfl
      _ = ack (m + 1) (x + 397) := (ack_succ_succ m (x + 396)).symm
  have h397 : ack (m + 1) (x + 397) ≤ (ack (m + 1))^[2] (x + 2) :=
    ack_mono_right (m + 1) (add_const_le_ack_ge_four (by omega) (by norm_num) x)
  calc
    jump G x ≤ ack (m + 1) (ack (m + 1) (x + 397)) := hj1.trans (ack_mono_right (m + 1) h6A)
    _ ≤ ack (m + 1) ((ack (m + 1))^[2] (x + 2)) := ack_mono_right (m + 1) h397
    _ = (ack (m + 1))^[3] (x + 2) := rfl

private lemma iterate_jump_baseBound_le_ack_triple :
    ∀ k x : ℕ, (jump^[k] (baseBound constantZero blockSize)) x ≤ (ack (4 + k))^[3] (x + 2)
  | 0, x => by simpa using baseBound_le_ack_four_triple x
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    have hstep := jump_preserves_ack_triple (m := 4 + k) (by omega)
      (iterate_jump_baseBound_le_ack_triple k) x
    have hidx : 4 + k + 1 = 4 + (k + 1) := by omega
    rwa [hidx] at hstep

/-- **Unconditional Proof of the Second Clause of `EffectiveFaltingsCosets.ExplicitWith vojtaConst`**:
For every `j b : ℕ`, `jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5)`. -/
theorem iterate_jump_vojtaConst_le_ack (j b : ℕ) :
    jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5) := by
  have h1 : jump^[j] vojtaConst b = (jump^[j + 7] (baseBound constantZero blockSize)) b := by
    unfold vojtaConst vojtaBound
    rw [← Function.iterate_add_apply]
  rw [h1]
  calc
    (jump^[j + 7] (baseBound constantZero blockSize)) b
      ≤ (ack (4 + (j + 7)))^[3] (b + 2) := iterate_jump_baseBound_le_ack_triple (j + 7) b
    _ ≤ ack (4 + (j + 7) + 1) ((b + 2) + 3) := iterate_ack_le_ack_succ (4 + (j + 7)) 3 (b + 2)
    _ = ack (12 + j) (b + 5) := by
      have hm : 4 + (j + 7) + 1 = 12 + j := by omega
      have hb : (b + 2) + 3 = b + 5 := by omega
      rw [hm, hb]

/-- Specialization to `j = 5` and `j = 6`: certifies the `(ack 17, ack 18)` domination of
`jump^[5] vojtaConst` and `jump^[6] vojtaConst` linking `ExplicitWith vojtaConst` to
`AckermannBounds` in `EffectiveFaltingsCosets.lean`. -/
theorem jump_five_six_vojtaConst_le_ack_seventeen_eighteen (g d : ℕ) :
    jump^[5] vojtaConst g ≤ ack 17 (g + 5) ∧
    jump^[5] vojtaConst (g + d) ≤ ack 17 (g + d + 5) ∧
    jump^[6] vojtaConst g ≤ ack 18 (g + 5) ∧
    jump^[6] vojtaConst (g + d) ≤ ack 18 (g + d + 5) :=
  ⟨iterate_jump_vojtaConst_le_ack 5 g,
   iterate_jump_vojtaConst_le_ack 5 (g + d),
   iterate_jump_vojtaConst_le_ack 6 g,
   iterate_jump_vojtaConst_le_ack 6 (g + d)⟩

end VojtaAckermannHierarchy

end TruthMines.MaurerCartanRidoutSkolemReductions
