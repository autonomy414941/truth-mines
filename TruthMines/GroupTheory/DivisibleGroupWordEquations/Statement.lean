module

public import Mathlib.GroupTheory.Solvable

/-!
# Definitions and Claims for Universal Word Equations in Uniquely Divisible Groups

Declares the formal specification of Conjecture 1.4 of Hillar, Levine, and Rhea
(*Bull. Lond. Math. Soc.* 45 (2013), 61–79) and the metabelian counterexample obstruction:
- `Claim.hillarLevineRheaConjecture`: six-way TFAE characterization of totally decomposable words.
- `Claim.nonDecomposableMetabelianObstruction`: every non-totally-decomposable word fails
  universality in a uniquely divisible metabelian group.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.GroupTheory.DivisibleGroupWordEquations

/-- Alphabet `{X, A}` for one-variable word equations `w(X, A) = B` with parameter `A`. -/
inductive Letter : Type
  | X : Letter
  | A : Letter
  deriving DecidableEq, Repr

/-- A word in `X` and `A`, evaluated left-to-right by group multiplication. -/
abbrev Word : Type := List Letter

/-- Evaluate a word `w` in a monoid `M` by substituting `x` for `X` and `a` for `A`. -/
def Word.eval {M : Type*} [Monoid M] (w : Word) (x a : M) : M :=
  (w.map fun
    | Letter.X => x
    | Letter.A => a).prod

/-- The pure parameter word `A^k`. -/
def aPow (k : ℕ) : Word :=
  List.replicate k Letter.A

/-- Helper concatenating `m` copies of `u` followed by `v`: `u^m v`. -/
def iterPrefix (m : ℕ) (u v : Word) : Word :=
  match m with
  | 0 => v
  | m + 1 => u ++ iterPrefix m u v

/-- The Hillar–Levine–Rhea block operation `v ↦ (v A^k)^{r-1} v` (for `k ≥ 0, r ≥ 2`). -/
def blockOp (v : Word) (k r : ℕ) : Word :=
  iterPrefix (r - 1) (v ++ aPow k) v

/-- A word is *totally decomposable* if it is generated from `X` by prepending `A`,
appending `A`, and applying `v ↦ (v A^k)^{r-1} v` with `k ≥ 0` and `r ≥ 2`. -/
inductive IsTotallyDecomposable : Word → Prop
  | base : IsTotallyDecomposable [Letter.X]
  | prependA {v : Word} : IsTotallyDecomposable v → IsTotallyDecomposable ([Letter.A] ++ v)
  | appendA {v : Word} : IsTotallyDecomposable v → IsTotallyDecomposable (v ++ [Letter.A])
  | block {v : Word} (k r : ℕ) (hr : 2 ≤ r) :
      IsTotallyDecomposable v → IsTotallyDecomposable (blockOp v k r)

/-- A group `G` is *uniquely divisible* if `g ↦ g^m` is bijective for every positive integer `m`. -/
def IsUniquelyDivisible (G : Type*) [Group G] : Prop :=
  ∀ m : ℕ, 0 < m → Function.Bijective (fun g : G => g ^ m)

/-- Unique `m`-th root `g^{1/m}` in a uniquely divisible group (`m > 0`). -/
noncomputable def nthRoot {G : Type*} [Group G] (hG : IsUniquelyDivisible G)
    (m : ℕ) (hm : 0 < m) (g : G) : G :=
  Function.surjInv (hG m hm).surjective g

/-- Radical expressions in `A` and `B` built using multiplication, inverse, and positive integer roots. -/
inductive RadicalExpr : Type
  | varA : RadicalExpr
  | varB : RadicalExpr
  | mul : RadicalExpr → RadicalExpr → RadicalExpr
  | inv : RadicalExpr → RadicalExpr
  | root : (m : ℕ) → 0 < m → RadicalExpr → RadicalExpr

/-- Evaluate a radical expression in any uniquely divisible group `G` at `(a, b)`. -/
noncomputable def RadicalExpr.eval {G : Type*} [Group G] (hG : IsUniquelyDivisible G)
    (a b : G) : RadicalExpr → G
  | .varA => a
  | .varB => b
  | .mul e₁ e₂ => e₁.eval hG a b * e₂.eval hG a b
  | .inv e => (e.eval hG a b)⁻¹
  | .root m hm e => nthRoot hG m hm (e.eval hG a b)

/-- A word `w` admits a universal radical solution if a single `RadicalExpr` solves `w(X, A) = B`
identically in every uniquely divisible group. -/
def AdmitsRadicalSolution (w : Word) : Prop :=
  ∃ e : RadicalExpr,
    ∀ {G : Type*} [Group G] (hG : IsUniquelyDivisible G) (a b : G),
      w.eval (e.eval hG a b) a = b

/-- Setoid identifying radical expressions that agree under every evaluation in every `Type 0`
uniquely divisible group. -/
def radicalSetoid : Setoid RadicalExpr where
  r e₁ e₂ := ∀ (G : Type) [Group G] (hG : IsUniquelyDivisible G) (a b : G),
    e₁.eval hG a b = e₂.eval hG a b
  iseqv := {
    refl := fun _ _ _ _ _ _ => rfl
    symm := fun h G _ hG a b => (h G hG a b).symm
    trans := fun h₁ h₂ G _ hG a b => (h₁ G hG a b).trans (h₂ G hG a b)
  }

/-- The free uniquely divisible group on two generators `A, B`. -/
def FreeUniquelyDivisibleGroup : Type :=
  Quotient radicalSetoid

namespace FreeUniquelyDivisibleGroup

/-- Canonical projection from `RadicalExpr` to `FreeUniquelyDivisibleGroup`. -/
def mk (e : RadicalExpr) : FreeUniquelyDivisibleGroup :=
  Quotient.mk radicalSetoid e

/-- Generator `A` of the free uniquely divisible group. -/
def genA : FreeUniquelyDivisibleGroup := mk .varA

/-- Generator `B` of the free uniquely divisible group. -/
def genB : FreeUniquelyDivisibleGroup := mk .varB

noncomputable instance : Group FreeUniquelyDivisibleGroup where
  one := mk (.mul .varA (.inv .varA))
  mul := Quotient.lift₂ (fun e₁ e₂ => mk (.mul e₁ e₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound fun G _ hG a b => by
      simp [RadicalExpr.eval, h₁ G hG a b, h₂ G hG a b])
  inv := Quotient.lift (fun e => mk (.inv e))
    (fun _ _ h => Quotient.sound fun G _ hG a b => by
      simp [RadicalExpr.eval, h G hG a b])
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun e₁ e₂ e₃ =>
    Quotient.sound fun G _ hG a b => by simp [RadicalExpr.eval, mul_assoc]
  one_mul x := Quotient.inductionOn x fun e =>
    Quotient.sound fun G _ hG a b => by simp [RadicalExpr.eval]
  mul_one x := Quotient.inductionOn x fun e =>
    Quotient.sound fun G _ hG a b => by simp [RadicalExpr.eval]
  inv_mul_cancel x := Quotient.inductionOn x fun e =>
    Quotient.sound fun G _ hG a b => by simp [RadicalExpr.eval]

end FreeUniquelyDivisibleGroup

/-- Conjecture 1.4 of Hillar, Levine and Rhea: a word `w(X, A)` is totally decomposable
exactly when `w(X, A) = B` has a unique solution in every uniquely divisible group, exactly
when it always has a solution there, exactly when it always has a solution in uniquely
divisible metabelian groups, exactly when one radical expression solves it, and exactly when
it is solvable in the free uniquely divisible group on `A` and `B`. -/
def HillarLevineRheaConjecture : Prop :=
  ∀ w : Word,
    [IsTotallyDecomposable w,
      ∀ (G : Type) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃! x : G, w.eval x a = b,
      ∀ (G : Type) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃ x : G, w.eval x a = b,
      ∀ (G : Type) [Group G], IsUniquelyDivisible G → derivedSeries G 2 = ⊥ →
        ∀ a b : G, ∃ x : G, w.eval x a = b,
      AdmitsRadicalSolution.{0} w,
      ∃ x : FreeUniquelyDivisibleGroup,
        w.eval x FreeUniquelyDivisibleGroup.genA = FreeUniquelyDivisibleGroup.genB].TFAE

/-- Every word that is not totally decomposable already fails to be universal in some
uniquely divisible metabelian group. -/
def NonDecomposableMetabelianObstruction : Prop :=
  ∀ w : Word, ¬ IsTotallyDecomposable w →
    ∃ (G : Type) (_ : Group G), IsUniquelyDivisible G ∧ derivedSeries G 2 = ⊥ ∧
      ∃ a b : G, ∀ x : G, w.eval x a ≠ b

/-! ## Claims -/

def Claim.hillarLevineRheaConjecture : Prop :=
  HillarLevineRheaConjecture

def Claim.nonDecomposableMetabelianObstruction : Prop :=
  NonDecomposableMetabelianObstruction

end TruthMines.GroupTheory.DivisibleGroupWordEquations
