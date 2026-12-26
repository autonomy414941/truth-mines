module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Ranked elementary divisors over elementary abelian two-groups

In the finite reductions of a matrix over the two-adic group ring of
an elementary abelian two-group, strictly increasing weights give a
complete Smith profile from the rank jumps of the ordered generators.
The hypotheses involve only the residual augmentations of the
singular-block coefficients; the matrices need not commute.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators

/-- The elementary abelian group of rank `g`, with its natural binary
vector-space structure. -/
abbrev Group (g : ℕ) := Fin g → ZMod 2

/-- The coefficient group ring modulo `2^(n+1)`. -/
abbrev RingAt (n : ℕ) (G : Type*) [AddMonoid G] :=
  AddMonoidAlgebra (ZMod (2 ^ (n + 1))) G

/-- The group-ring augmentation, followed by reduction modulo two. -/
def residualAugmentation (n : ℕ) (G : Type*) [AddMonoid G] :
    RingAt n G →+* ZMod 2 :=
  (ZMod.castHom (by exact dvd_pow_self 2 (Nat.succ_ne_zero n)) (ZMod 2)).comp
    (AddMonoidAlgebra.lift (ZMod (2 ^ (n + 1))) (ZMod (2 ^ (n + 1))) G
      (1 : Multiplicative G →* ZMod (2 ^ (n + 1)))).toRingHom

/-- Difference of a group element and the identity in the group ring. -/
def difference (n : ℕ) {G : Type*} [AddMonoid G] (v : G) : RingAt n G :=
  AddMonoidAlgebra.single v 1 - 1

/-- The diagonal nonsingular block and the zero block of a presentation. -/
def initialBlock (n : ℕ) (G : Type*) [AddMonoid G] {r t : ℕ}
    (e : Fin r → ℕ) : Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n G) :=
  Matrix.fromBlocks (Matrix.diagonal fun i => (2 : RingAt n G) ^ e i) 0 0 0

/-- The ranked matrix presentation. Coefficients are arbitrary matrices
over the actual group ring, not merely scalar or commuting matrices. -/
def presentation (n : ℕ) {G : Type*} [AddMonoid G] {m r t : ℕ}
    (e : Fin r → ℕ) (v : Fin m → G) (a : Fin m → ℕ)
    (C : Fin m → Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n G)) :
    Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n G) :=
  initialBlock n G e + ∑ j, ((2 : RingAt n G) ^ a j * difference n (v j)) • C j

/-- Span of the generators strictly preceding an index. -/
def previousSpan {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {m : ℕ} (v : Fin m → G) (j : Fin m) : Submodule (ZMod 2) G :=
  Submodule.span (ZMod 2) { x | ∃ i : Fin m, i < j ∧ v i = x }

/-- Rank preceding an index in the ordered generator list. -/
def previousRank {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {m : ℕ} (v : Fin m → G) (j : Fin m) : ℕ :=
  Module.finrank (ZMod 2) (previousSpan v j)

/-- The exact exponent of the finite cokernel cardinality. Every rank
jump contributes a complete block of elementary divisors. -/
def profileExponent {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {m r : ℕ} (g t n : ℕ) (e : Fin r → ℕ) (v : Fin m → G)
    (a : Fin m → ℕ) : ℕ :=
  t * (n + 1) + 2 ^ g * (∑ i, min (n + 1) (e i)) +
    ∑ j : Fin m, if v j ∈ previousSpan v j then 0 else
      t * 2 ^ (g - previousRank v j - 1) *
        min (n + 1) (a j + previousRank v j)

/-- The actual additive cokernel cardinality of a square matrix. -/
def matrixCokernelCard {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) : ℕ :=
  Nat.card ((ι → R) ⧸ A.mulVecLin.toAddMonoidHom.range)

/-- The group-ring case of the matrix cokernel. -/
abbrev cokernelCard {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid G] {n : ℕ} (A : Matrix ι ι (RingAt n G)) : ℕ :=
  matrixCokernelCard A

/-- Full finite-reduction Smith profile, for arbitrary ordered spanning
lists and arbitrary quotient identifications of an elementary abelian
two-group, including dependent or zero generators. For compatible
reductions of a two-adic matrix, these counts for every positive
precision determine every elementary divisor and the free rank. -/
def Claim.ranked_elementary_divisors : Prop :=
  ∀ (g m r t n : ℕ) (e : Fin r → ℕ) (v : Fin m → Group g)
    (a : Fin m → ℕ)
    (C : Fin m → Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n (Group g))),
    Submodule.span (ZMod 2) (Set.range v) = ⊤ →
    StrictMono a →
    (∀ i j, e i ≤ a j) →
    (∀ j, v j ∉ previousSpan v j →
      (Matrix.map ((C j).submatrix Sum.inr Sum.inr)
      (residualAugmentation n (Group g))).det ≠ 0) →
    cokernelCard (presentation n e v a C) =
      2 ^ profileExponent g t n e v a

/-- The weighted Cayley multigraph Laplacian. Each direction has
multiplicity `2 ^ a j * (2 * u j + 1)`; loop terms cancel. -/
def cayleyLaplacian (g m n : ℕ) (v : Fin m → Group g)
    (a u : Fin m → ℕ) : Matrix (Group g) (Group g) (ZMod (2 ^ (n + 1))) :=
  fun x y =>
    (if x = y then ∑ j, ((2 ^ a j * (2 * u j + 1) : ℕ) : ZMod (2 ^ (n + 1))) else 0) -
    ∑ j, if x + v j = y then
      ((2 ^ a j * (2 * u j + 1) : ℕ) : ZMod (2 ^ (n + 1))) else 0

/-- Complete two-primary Smith profile for actual weighted Cayley
multigraph Laplacians, extending the count of cyclic factors to all
elementary divisors within the ranked-multiplicity family. -/
def Claim.ranked_cayley_laplacian : Prop :=
  ∀ (g m n : ℕ) (v : Fin m → Group g) (a u : Fin m → ℕ),
    Submodule.span (ZMod 2) (Set.range v) = ⊤ →
    StrictMono a →
    matrixCokernelCard (cayleyLaplacian g m n v a u) =
      2 ^ profileExponent g 1 n (fun i : Fin 0 => i.elim0) v a

/-- The values of a two-valued character of the additive group, realized
inside the coefficient ring. -/
def binarySign (n : ℕ) : Multiplicative (ZMod 2) →* ZMod (2 ^ (n + 1)) where
  toFun x := if x.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' x y := by
    change (if x.toAdd + y.toAdd = 0 then 1 else -1) =
      (if x.toAdd = 0 then 1 else -1) * (if y.toAdd = 0 then 1 else -1)
    have h : ∀ a b : ZMod 2,
        (if a + b = 0 then 1 else -1 : ZMod (2 ^ (n + 1))) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
      intro a b
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
        simp [show (1 + 1 : ZMod 2) = 0 by decide]
    exact h _ _

/-- Evaluation at the actual binary linear character. -/
def characterEval (n : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (χ : G →ₗ[ZMod 2] ZMod 2) :
    RingAt n G →+* ZMod (2 ^ (n + 1)) :=
  (AddMonoidAlgebra.lift (ZMod (2 ^ (n + 1))) (ZMod (2 ^ (n + 1))) G
    ((binarySign n).comp χ.toAddMonoidHom.toMultiplicative)).toRingHom

instance finiteBinaryLinearMaps {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Finite G] : Finite (G →ₗ[ZMod 2] ZMod 2) :=
  Finite.of_injective (fun f : G →ₗ[ZMod 2] ZMod 2 => (f : G → ZMod 2))
    DFunLike.coe_injective

/-- The product of the specialized cokernel cardinalities at all
binary linear characters, including the trivial character. -/
def characterCokernels (g n r t : ℕ)
    (A : Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n (Group g))) : ℕ := by
  classical
  letI : Fintype (Group g →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  exact ∏ χ : Group g →ₗ[ZMod 2] ZMod 2, matrixCokernelCard (A.map (characterEval n χ))

/-- The exact denominator comparing the full group-ring cokernel with
all character-specialized cokernels. The positive precision bound
makes every finite exponent contributed by a pivot visible. -/
def Claim.ranked_character_discrepancy : Prop :=
  ∀ (g m r t n : ℕ) (e : Fin r → ℕ) (v : Fin m → Group g)
    (a : Fin m → ℕ)
    (C : Fin m → Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) (RingAt n (Group g))),
    Submodule.span (ZMod 2) (Set.range v) = ⊤ →
    StrictMono a →
    (∀ i j, e i ≤ a j) →
    (∀ j, v j ∉ previousSpan v j →
      (Matrix.map ((C j).submatrix Sum.inr Sum.inr)
        (residualAugmentation n (Group g))).det ≠ 0) →
    (∀ j, a j + g + 1 ≤ n + 1) →
    characterCokernels g n r t (presentation n e v a C) =
      2 ^ (g * t) * cokernelCard (presentation n e v a C)

end TruthMines.Results.RankedTwoGroupSmith
