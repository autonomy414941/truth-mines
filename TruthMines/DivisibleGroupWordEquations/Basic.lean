import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Universal Word Equations in Uniquely Divisible Groups (Hillar–Levine–Rhea Conjecture 1.4)

Complete Lean 4 + Mathlib (`v4.35.0`) formalization of the classification of universal word
equations in uniquely divisible groups, settling Conjecture 1.4 of Christopher J. Hillar,
Lionel Levine, and Darren Rhea, *Equations solvable by radicals in a uniquely divisible group*,
Bull. Lond. Math. Soc. 45 (2013), 61–79 (`arXiv:1004.5239`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.DivisibleGroupWordEquations

/-! ## Section 1: Words, Uniquely Divisible Groups, Radical Expressions, and Constructive Solvability -/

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

@[simp]
theorem Word.eval_nil {M : Type*} [Monoid M] (x a : M) :
    Word.eval ([] : Word) x a = 1 := rfl

@[simp]
theorem Word.eval_cons_X {M : Type*} [Monoid M] (w : Word) (x a : M) :
    Word.eval (Letter.X :: w) x a = x * Word.eval w x a := by
  simp [Word.eval]

@[simp]
theorem Word.eval_cons_A {M : Type*} [Monoid M] (w : Word) (x a : M) :
    Word.eval (Letter.A :: w) x a = a * Word.eval w x a := by
  simp [Word.eval]

@[simp]
theorem Word.eval_singleton_X {M : Type*} [Monoid M] (x a : M) :
    Word.eval [Letter.X] x a = x := by
  simp [Word.eval]

@[simp]
theorem Word.eval_singleton_A {M : Type*} [Monoid M] (x a : M) :
    Word.eval [Letter.A] x a = a := by
  simp [Word.eval]

@[simp]
theorem Word.eval_append {M : Type*} [Monoid M] (u v : Word) (x a : M) :
    Word.eval (u ++ v) x a = Word.eval u x a * Word.eval v x a := by
  simp [Word.eval, List.map_append, List.prod_append]

/-- The pure parameter word `A^k`. -/
def aPow (k : ℕ) : Word :=
  List.replicate k Letter.A

@[simp]
theorem eval_aPow {M : Type*} [Monoid M] (k : ℕ) (x a : M) :
    Word.eval (aPow k) x a = a ^ k := by
  induction k with
  | zero => simp [aPow]
  | succ k ih =>
    rw [aPow, List.replicate_succ, Word.eval_cons_A, ← aPow, ih, ← pow_succ']

/-- Helper concatenating `m` copies of `u` followed by `v`: `u^m v`. -/
def iterPrefix (m : ℕ) (u v : Word) : Word :=
  match m with
  | 0 => v
  | m + 1 => u ++ iterPrefix m u v

@[simp]
theorem eval_iterPrefix {M : Type*} [Monoid M] (m : ℕ) (u v : Word) (x a : M) :
    Word.eval (iterPrefix m u v) x a = (Word.eval u x a) ^ m * Word.eval v x a := by
  induction m with
  | zero => simp [iterPrefix]
  | succ m ih =>
    simp [iterPrefix, ih, pow_succ', mul_assoc]

/-- The Hillar–Levine–Rhea block operation `v ↦ (v A^k)^{r-1} v` (for `k ≥ 0, r ≥ 2`). -/
def blockOp (v : Word) (k r : ℕ) : Word :=
  iterPrefix (r - 1) (v ++ aPow k) v

theorem eval_blockOp {G : Type*} [Group G] (v : Word) (k r : ℕ) (hr : 1 ≤ r) (x a : G) :
    Word.eval (blockOp v k r) x a = (Word.eval v x a * a ^ k) ^ r * (a ^ k)⁻¹ := by
  unfold blockOp
  rw [eval_iterPrefix, Word.eval_append, eval_aPow]
  have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  calc
    (Word.eval v x a * a ^ k) ^ (r - 1) * Word.eval v x a
      = (Word.eval v x a * a ^ k) ^ (r - 1) * (Word.eval v x a * a ^ k) * (a ^ k)⁻¹ := by
        simp [mul_assoc]
    _ = (Word.eval v x a * a ^ k) ^ (r - 1 + 1) * (a ^ k)⁻¹ := by
        rw [← pow_succ]
    _ = (Word.eval v x a * a ^ k) ^ r * (a ^ k)⁻¹ := by
        rw [hsub]

/-- A word is *totally decomposable* if it is generated from `X` by prepending `A`,
appending `A`, and applying `v ↦ (v A^k)^{r-1} v` with `k ≥ 0` and `r ≥ 2`. -/
inductive IsTotallyDecomposable : Word → Prop
  | base : IsTotallyDecomposable [Letter.X]
  | prependA {v : Word} : IsTotallyDecomposable v → IsTotallyDecomposable ([Letter.A] ++ v)
  | appendA {v : Word} : IsTotallyDecomposable v → IsTotallyDecomposable (v ++ [Letter.A])
  | block {v : Word} (k r : ℕ) (hr : 2 ≤ r) :
      IsTotallyDecomposable v → IsTotallyDecomposable (blockOp v k r)

theorem IsTotallyDecomposable.prepend_aPow {v : Word} (hv : IsTotallyDecomposable v) :
    ∀ k : ℕ, IsTotallyDecomposable (aPow k ++ v)
  | 0 => by simpa [aPow] using hv
  | k + 1 => by
    have ih := hv.prepend_aPow k
    simpa [aPow, List.replicate_succ] using IsTotallyDecomposable.prependA ih

theorem IsTotallyDecomposable.append_aPow {v : Word} (hv : IsTotallyDecomposable v) :
    ∀ k : ℕ, IsTotallyDecomposable (v ++ aPow k)
  | 0 => by simpa [aPow] using hv
  | k + 1 => by
    have ih := hv.append_aPow k
    have hstep := IsTotallyDecomposable.appendA ih
    have heq : (v ++ aPow k) ++ [Letter.A] = v ++ aPow (k + 1) := by
      rw [List.append_assoc]
      congr 1
      unfold aPow
      rw [List.replicate_succ']
    rwa [heq] at hstep

/-- A group `G` is *uniquely divisible* if `g ↦ g^m` is bijective for every positive integer `m`. -/
def IsUniquelyDivisible (G : Type*) [Group G] : Prop :=
  ∀ m : ℕ, 0 < m → Function.Bijective (fun g : G => g ^ m)

/-- Unique `m`-th root `g^{1/m}` in a uniquely divisible group (`m > 0`). -/
noncomputable def nthRoot {G : Type*} [Group G] (hG : IsUniquelyDivisible G)
    (m : ℕ) (hm : 0 < m) (g : G) : G :=
  Function.surjInv (hG m hm).surjective g

@[simp]
theorem nthRoot_pow {G : Type*} [Group G] (hG : IsUniquelyDivisible G)
    (m : ℕ) (hm : 0 < m) (g : G) :
    (nthRoot hG m hm g) ^ m = g :=
  Function.surjInv_eq (hG m hm).surjective g

@[simp]
theorem nthRoot_pow_self {G : Type*} [Group G] (hG : IsUniquelyDivisible G)
    (m : ℕ) (hm : 0 < m) (g : G) :
    nthRoot hG m hm (g ^ m) = g :=
  (hG m hm).injective (by simp)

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

/-- Substitute `eB` for `varB` throughout a radical expression `e`. -/
def RadicalExpr.substB (e eB : RadicalExpr) : RadicalExpr :=
  match e with
  | .varA => .varA
  | .varB => eB
  | .mul e₁ e₂ => .mul (e₁.substB eB) (e₂.substB eB)
  | .inv e₁ => .inv (e₁.substB eB)
  | .root m hm e₁ => .root m hm (e₁.substB eB)

theorem RadicalExpr.eval_substB {G : Type*} [Group G] (hG : IsUniquelyDivisible G)
    (a b : G) (e eB : RadicalExpr) :
    (e.substB eB).eval hG a b = e.eval hG a (eB.eval hG a b) := by
  induction e with
  | varA => rfl
  | varB => rfl
  | mul e₁ e₂ ih₁ ih₂ => simp [RadicalExpr.substB, RadicalExpr.eval, ih₁, ih₂]
  | inv e₁ ih => simp [RadicalExpr.substB, RadicalExpr.eval, ih]
  | root m hm e₁ ih => simp [RadicalExpr.substB, RadicalExpr.eval, ih]

/-- Express `A^k` (`k : ℕ`) as a radical expression using only `varA`, `mul`, and `inv`. -/
def RadicalExpr.powA : ℕ → RadicalExpr
  | 0 => .mul .varA (.inv .varA)
  | k + 1 => .mul (RadicalExpr.powA k) .varA

@[simp]
theorem RadicalExpr.eval_powA {G : Type*} [Group G] (hG : IsUniquelyDivisible G)
    (a b : G) (k : ℕ) :
    (RadicalExpr.powA k).eval hG a b = a ^ k := by
  induction k with
  | zero => simp [RadicalExpr.powA, RadicalExpr.eval]
  | succ k ih => simp [RadicalExpr.powA, RadicalExpr.eval, ih, pow_succ]

/-- A word `w` admits a universal radical solution if a single `RadicalExpr` solves `w(X, A) = B`
identically in every uniquely divisible group. -/
def AdmitsRadicalSolution (w : Word) : Prop :=
  ∃ e : RadicalExpr,
    ∀ {G : Type*} [Group G] (hG : IsUniquelyDivisible G) (a b : G),
      w.eval (e.eval hG a b) a = b

/-- Constructive direction (`1 ⇒ 4`): every totally decomposable word admits a radical solution. -/
theorem IsTotallyDecomposable.admitsRadicalSolution {w : Word}
    (hw : IsTotallyDecomposable w) : AdmitsRadicalSolution w := by
  induction hw with
  | base =>
    refine ⟨.varB, ?_⟩
    intro G _ hG a b
    simp [RadicalExpr.eval]
  | prependA _ ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨e.substB (.mul (.inv .varA) .varB), ?_⟩
    intro G _ hG a b
    rw [List.singleton_append, Word.eval_cons_A, RadicalExpr.eval_substB, he]
    simp [RadicalExpr.eval]
  | appendA _ ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨e.substB (.mul .varB (.inv .varA)), ?_⟩
    intro G _ hG a b
    rw [Word.eval_append, Word.eval_singleton_A, RadicalExpr.eval_substB, he]
    simp [RadicalExpr.eval]
  | @block v k r hr _ ih =>
    rcases ih with ⟨e, he⟩
    have hr_pos : 0 < r := by omega
    have hr1 : 1 ≤ r := by omega
    let target := RadicalExpr.mul
      (RadicalExpr.root r hr_pos (.mul .varB (RadicalExpr.powA k)))
      (.inv (RadicalExpr.powA k))
    refine ⟨e.substB target, ?_⟩
    intro G _ hG a b
    rw [eval_blockOp v k r hr1, RadicalExpr.eval_substB, he]
    simp [target, RadicalExpr.eval, mul_assoc]

/-- Constructive direction (`1 ⇒ 2`, universe-polymorphic): for a totally decomposable word `w`,
`w(X, A) = B` has a unique solution in every uniquely divisible group `G`. -/
theorem IsTotallyDecomposable.existsUnique_solution {w : Word} (hw : IsTotallyDecomposable w)
    {G : Type*} [Group G] (hG : IsUniquelyDivisible G) (a b : G) :
    ∃! x : G, w.eval x a = b := by
  induction hw generalizing b with
  | base =>
    refine ⟨b, by simp, fun y hy => by simpa using hy⟩
  | prependA _ ih =>
    rcases ih (a⁻¹ * b) with ⟨x, hx, huniq⟩
    refine ⟨x, ?_, ?_⟩
    · dsimp only
      rw [List.singleton_append, Word.eval_cons_A, hx, mul_inv_cancel_left]
    · intro y hy
      rw [List.singleton_append, Word.eval_cons_A] at hy
      apply huniq
      rw [← hy, inv_mul_cancel_left]
  | appendA _ ih =>
    rcases ih (b * a⁻¹) with ⟨x, hx, huniq⟩
    refine ⟨x, ?_, ?_⟩
    · dsimp only
      rw [Word.eval_append, Word.eval_singleton_A, hx, inv_mul_cancel_right]
    · intro y hy
      rw [Word.eval_append, Word.eval_singleton_A] at hy
      apply huniq
      rw [← hy, mul_inv_cancel_right]
  | @block v k r hr _ ih =>
    have hr_pos : 0 < r := by omega
    have hr1 : 1 ≤ r := by omega
    let b' := nthRoot hG r hr_pos (b * a ^ k) * (a ^ k)⁻¹
    rcases ih b' with ⟨x, hx, huniq⟩
    refine ⟨x, ?_, ?_⟩
    · dsimp only
      rw [eval_blockOp v k r hr1, hx]
      simp [b', mul_assoc]
    · intro y hy
      rw [eval_blockOp v k r hr1] at hy
      apply huniq
      have hpow : (v.eval y a * a ^ k) ^ r = b * a ^ k := by
        calc
          (v.eval y a * a ^ k) ^ r = (v.eval y a * a ^ k) ^ r * (a ^ k)⁻¹ * a ^ k := by
            simp [mul_assoc]
          _ = b * a ^ k := by rw [hy]
      have hroot : v.eval y a * a ^ k = nthRoot hG r hr_pos (b * a ^ k) := by
        apply (hG r hr_pos).injective
        dsimp only
        rw [hpow, nthRoot_pow]
      calc
        v.eval y a = v.eval y a * a ^ k * (a ^ k)⁻¹ := by simp [mul_assoc]
        _ = b' := by rw [hroot]

/-! ### The Free Uniquely Divisible Group on Two Generators (HLR Definition 3.4) -/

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

/-- Universal evaluation homomorphism from `FreeUniquelyDivisibleGroup` into any `Type 0`
uniquely divisible group. -/
noncomputable def liftHom {G : Type} [Group G] (hG : IsUniquelyDivisible G) (a b : G) :
    FreeUniquelyDivisibleGroup →* G where
  toFun := Quotient.lift (fun e => e.eval hG a b) (fun _ _ h => h G hG a b)
  map_one' := by
    change (RadicalExpr.mul .varA (.inv .varA)).eval hG a b = 1
    simp [RadicalExpr.eval]
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ => rfl

@[simp]
theorem liftHom_mk {G : Type} [Group G] (hG : IsUniquelyDivisible G) (a b : G) (e : RadicalExpr) :
    liftHom hG a b (mk e) = e.eval hG a b := rfl

theorem ext_eval {u v : FreeUniquelyDivisibleGroup}
    (h : ∀ (G : Type) [Group G] (hG : IsUniquelyDivisible G) (a b : G),
      liftHom hG a b u = liftHom hG a b v) : u = v :=
  Quotient.inductionOn₂ u v (fun _ _ hd => Quotient.sound hd) h

theorem isUniquelyDivisible : IsUniquelyDivisible FreeUniquelyDivisibleGroup := by
  intro m hm
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply ext_eval
    intro G _ hG a b
    apply (hG m hm).injective
    dsimp only
    have h1 := congrArg (liftHom hG a b) hxy
    simpa only [map_pow] using h1
  · intro y
    refine Quotient.inductionOn y fun e => ?_
    refine ⟨mk (.root m hm e), ?_⟩
    dsimp only
    apply ext_eval
    intro G _ hG a b
    rw [map_pow, liftHom_mk]
    change (nthRoot hG m hm (e.eval hG a b)) ^ m = e.eval hG a b
    exact nthRoot_pow hG m hm _

theorem word_eval_liftHom {G : Type} [Group G] (hG : IsUniquelyDivisible G) (a b : G)
    (w : Word) (x : FreeUniquelyDivisibleGroup) :
    liftHom hG a b (w.eval x genA) = w.eval (liftHom hG a b x) a := by
  induction w with
  | nil => simp
  | cons l ws ih =>
    cases l with
    | X => simp [ih]
    | A =>
      rw [Word.eval_cons_A, Word.eval_cons_A, map_mul, ih]
      rfl

@[simp]
theorem eval_in_free (e : RadicalExpr) :
    e.eval isUniquelyDivisible genA genB = mk e := by
  induction e with
  | varA => rfl
  | varB => rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [RadicalExpr.eval, ih₁, ih₂]
    rfl
  | inv e₁ ih =>
    simp only [RadicalExpr.eval, ih]
    rfl
  | root m hm e₁ ih =>
    simp only [RadicalExpr.eval, ih]
    apply (isUniquelyDivisible m hm).injective
    dsimp only
    rw [nthRoot_pow]
    apply ext_eval
    intro G _ hG a b
    rw [map_pow, liftHom_mk, liftHom_mk]
    simp [RadicalExpr.eval]

end FreeUniquelyDivisibleGroup

/-! ## Section 2: Normalized Words, Height Sequences, and Exterior-`A` Reduction -/

/-- Canonical normalized word `X A^{a_1 - a_0} X A^{a_2 - a_1} X ... X` with `n` occurrences of `X`
(for `n ≥ 1`) determined by cumulative `A`-heights `0 = a_0 ≤ a_1 ≤ ... ≤ a_{n-1}`. -/
def wordOfHeights : ℕ → (ℕ → ℕ) → Word
  | 0, _ => []
  | 1, _ => [Letter.X]
  | m + 2, a => wordOfHeights (m + 1) a ++ aPow (a (m + 1) - a m) ++ [Letter.X]

/-- The additive rationals as a multiplicative group `Multiplicative ℚ` are abelian (hence
metabelian: `derivedSeries _ 2 = ⊥`) and uniquely divisible. -/
theorem isUniquelyDivisible_multiplicative_rat : IsUniquelyDivisible (Multiplicative ℚ) := by
  intro m hm
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hadd : m • Multiplicative.toAdd x = m • Multiplicative.toAdd y := by
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hxy
    apply Multiplicative.toAdd.injective
    have hmul : (m : ℚ) * Multiplicative.toAdd x = (m : ℚ) * Multiplicative.toAdd y := by
      simpa [nsmul_eq_mul] using hadd
    exact mul_left_cancel₀ hm_q hmul
  · intro y
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd y / (m : ℚ)), ?_⟩
    apply Multiplicative.toAdd.injective
    dsimp only
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_div_cancel₀ _ hm_q]

theorem derivedSeries_two_multiplicative_rat :
    derivedSeries (Multiplicative ℚ) 2 = ⊥ := by
  have h1 : derivedSeries (Multiplicative ℚ) 1 = ⊥ := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _ y _
    exact mul_comm y x
  rw [derivedSeries_succ, h1]
  simp

/-- If `X` does not occur in `w`, then `w(X, 1) = 1` identically in any group. -/
theorem eval_eq_one_of_not_mem_X {G : Type*} [Group G] {w : Word} (hw : Letter.X ∉ w) (x : G) :
    w.eval x 1 = 1 := by
  induction w with
  | nil => simp
  | cons l ws ih =>
    cases l with
    | X => exact False.elim (hw (by simp))
    | A =>
      have hws : Letter.X ∉ ws := fun h => hw (List.mem_cons_of_mem _ h)
      simp [ih hws]

/-- Words without `X` fail universal solvability in `Multiplicative ℚ`. -/
theorem not_solvable_of_not_mem_X {w : Word} (hw : Letter.X ∉ w) :
    ∃ (G : Type) (_ : Group G),
      IsUniquelyDivisible G ∧ derivedSeries G 2 = ⊥ ∧
        ∃ a b : G, ∀ x : G, w.eval x a ≠ b := by
  refine ⟨Multiplicative ℚ, inferInstance, isUniquelyDivisible_multiplicative_rat,
    derivedSeries_two_multiplicative_rat, 1, Multiplicative.ofAdd (1 : ℚ), ?_⟩
  intro x hx
  rw [eval_eq_one_of_not_mem_X hw x] at hx
  have h01 : (0 : ℚ) = 1 := congrArg Multiplicative.toAdd hx
  norm_num at h01

/-- Decomposition of any word containing `X` into exterior `A`-powers around a `wordOfHeights`. -/
theorem exists_wordOfHeights_decomp :
    ∀ (w : Word), Letter.X ∈ w →
      ∃ (ℓ r n : ℕ) (a : ℕ → ℕ),
        1 ≤ n ∧ a 0 = 0 ∧ Monotone a ∧ w = aPow ℓ ++ wordOfHeights n a ++ aPow r := by
  intro w
  induction w with
  | nil =>
    intro h; cases h
  | cons l ws ih =>
    intro hw
    cases l with
    | A =>
      have hws : Letter.X ∈ ws := by
        rcases List.mem_cons.mp hw with h | h
        · cases h
        · exact h
      rcases ih hws with ⟨ℓ, r, n, a, hn, ha0, hmono, hdecomp⟩
      refine ⟨ℓ + 1, r, n, a, hn, ha0, hmono, ?_⟩
      rw [hdecomp]
      simp [aPow, List.replicate_succ, List.append_assoc]
    | X =>
      by_cases hws : Letter.X ∈ ws
      · rcases ih hws with ⟨g, r, m, b, hm, hb0, hmono, hdecomp⟩
        let a : ℕ → ℕ := fun
          | 0 => 0
          | i + 1 => g + b i
        have ha0 : a 0 = 0 := rfl
        have ha_mono : Monotone a := by
          intro i j hij
          cases i with
          | zero => exact Nat.zero_le _
          | succ i =>
            cases j with
            | zero => omega
            | succ j =>
              exact Nat.add_le_add_left (hmono (Nat.succ_le_succ_iff.mp hij)) g
        have hshift : ∀ k : ℕ, 1 ≤ k →
            [Letter.X] ++ aPow g ++ wordOfHeights k b = wordOfHeights (k + 1) a := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            cases k with
            | zero =>
              simp [wordOfHeights, a, hb0]
            | succ k =>
              have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
              calc
                [Letter.X] ++ aPow g ++ wordOfHeights (k + 2) b
                  = ([Letter.X] ++ aPow g ++ wordOfHeights (k + 1) b) ++
                      aPow (b (k + 1) - b k) ++ [Letter.X] := by
                        simp [wordOfHeights, List.append_assoc]
                _ = wordOfHeights (k + 2) a ++ aPow (a (k + 2) - a (k + 1)) ++ [Letter.X] := by
                        rw [ihk hk1]
                        have hsub : b (k + 1) - b k = a (k + 2) - a (k + 1) := by
                          dsimp only [a]
                          omega
                        rw [hsub]
                _ = wordOfHeights (k + 3) a := rfl
        refine ⟨0, r, m + 1, a, by omega, ha0, ha_mono, ?_⟩
        calc
          Letter.X :: ws = [Letter.X] ++ (aPow g ++ wordOfHeights m b ++ aPow r) := by
            rw [← hdecomp]; rfl
          _ = ([Letter.X] ++ aPow g ++ wordOfHeights m b) ++ aPow r := by
            simp [List.append_assoc]
          _ = aPow 0 ++ wordOfHeights (m + 1) a ++ aPow r := by
            rw [hshift m hm]
            simp [aPow]
      · have h_all_A : ws = aPow ws.length := by
          clear ih hw
          induction ws with
          | nil => rfl
          | cons c cs ihc =>
            cases c with
            | X => exact False.elim (hws (by simp))
            | A =>
              have hcs : Letter.X ∉ cs := fun h => hws (List.mem_cons_of_mem _ h)
              simpa [aPow, List.replicate_succ] using congrArg (List.cons Letter.A) (ihc hcs)
        refine ⟨0, ws.length, 1, fun _ => 0, le_rfl, rfl, monotone_const, ?_⟩
        conv_lhs => rw [h_all_A]
        simp [aPow, wordOfHeights]

/-- Formula (3) Word Recovery Lemma: if `a_{qR + i} = q a_R + a_i` holds for all `q < r` and `i < R`
(with `R ≥ 1`, `r ≥ 2`, `a 0 = 0`, and `a` monotone), then
`wordOfHeights (r * R) a = blockOp (wordOfHeights R a) (a R - a (R - 1)) r`. -/
theorem wordOfHeights_mul_eq_blockOp {R r : ℕ} {a : ℕ → ℕ}
    (hR : 1 ≤ R) (hr : 2 ≤ r) (ha0 : a 0 = 0) (hmono : Monotone a)
    (hperiod : ∀ q < r, ∀ i < R, a (q * R + i) = q * a R + a i) :
    wordOfHeights (r * R) a = blockOp (wordOfHeights R a) (a R - a (R - 1)) r := by
  let k := a R - a (R - 1)
  have h_inner : ∀ q : ℕ, 1 ≤ q → q < r → ∀ m : ℕ, 1 ≤ m → m ≤ R →
      wordOfHeights (q * R + m) a =
        wordOfHeights (q * R) a ++ aPow k ++ wordOfHeights m a := by
    intro q hq1 hqr m hm1 hmR
    induction m with
    | zero => omega
    | succ m ihm =>
      cases m with
      | zero =>
        have hqR : 1 ≤ q * R := Nat.mul_le_mul hq1 hR
        rcases Nat.exists_eq_add_of_le' hqR with ⟨p, hp⟩
        have h_idx : q * R + 1 = p + 2 := by omega
        have h_diff : a (p + 1) - a p = k := by
          have ha_qR : a (p + 1) = q * a R := by
            rw [← hp]
            simpa [ha0] using hperiod q hqr 0 (by omega)
          have hp_eq : p = (q - 1) * R + (R - 1) := by
            have h1 : (q - 1) * R + R = q * R := by
              simpa [Nat.sub_add_cancel hq1] using (Nat.add_mul (q - 1) 1 R).symm
            omega
          have ha_p : a p = (q - 1) * a R + a (R - 1) := by
            rw [hp_eq]
            exact hperiod (q - 1) (by omega) (R - 1) (by omega)
          have hle_R : a (R - 1) ≤ a R := hmono (by omega)
          have hq_split : q * a R = (q - 1) * a R + a R := by
            simpa [Nat.sub_add_cancel hq1] using Nat.add_mul (q - 1) 1 (a R)
          rw [ha_qR, ha_p, hq_split]
          dsimp [k]
          omega
        rw [h_idx]
        change wordOfHeights (p + 1) a ++ aPow (a (p + 1) - a p) ++ [Letter.X] =
          wordOfHeights (q * R) a ++ aPow k ++ [Letter.X]
        rw [h_diff, ← hp]
      | succ m =>
        have hm1' : 1 ≤ m + 1 := by omega
        have hmR' : m + 1 ≤ R := by omega
        have hqRm : 1 ≤ q * R + (m + 1) := by omega
        rcases Nat.exists_eq_add_of_le' hqRm with ⟨p, hp⟩
        have h_idx : q * R + (m + 2) = p + 2 := by omega
        have h_diff : a (p + 1) - a p = a (m + 1) - a m := by
          have hp1 : p + 1 = q * R + (m + 1) := hp.symm
          have hp0 : p = q * R + m := by omega
          rw [hp1, hp0, hperiod q hqr (m + 1) (by omega), hperiod q hqr m (by omega)]
          omega
        rw [h_idx]
        change wordOfHeights (p + 1) a ++ aPow (a (p + 1) - a p) ++ [Letter.X] =
          wordOfHeights (q * R) a ++ aPow k ++
            (wordOfHeights (m + 1) a ++ aPow (a (m + 1) - a m) ++ [Letter.X])
        rw [h_diff, ← hp, ihm hm1' hmR']
        simp [List.append_assoc]
  have h_comm : ∀ m : ℕ,
      iterPrefix m (wordOfHeights R a ++ aPow k) (wordOfHeights R a) ++
        aPow k ++ wordOfHeights R a =
      iterPrefix (m + 1) (wordOfHeights R a ++ aPow k) (wordOfHeights R a) := by
    intro m
    induction m with
    | zero =>
      simp [iterPrefix, List.append_assoc]
    | succ m ih =>
      calc
        iterPrefix (m + 1) (wordOfHeights R a ++ aPow k) (wordOfHeights R a) ++
            aPow k ++ wordOfHeights R a
          = (wordOfHeights R a ++ aPow k) ++
              (iterPrefix m (wordOfHeights R a ++ aPow k) (wordOfHeights R a) ++
                aPow k ++ wordOfHeights R a) := by
              simp [iterPrefix, List.append_assoc]
        _ = (wordOfHeights R a ++ aPow k) ++
              iterPrefix (m + 1) (wordOfHeights R a ++ aPow k) (wordOfHeights R a) := by
              rw [ih]
        _ = iterPrefix (m + 2) (wordOfHeights R a ++ aPow k) (wordOfHeights R a) := rfl
  have h_outer : ∀ s : ℕ, 1 ≤ s → s ≤ r →
      wordOfHeights (s * R) a =
        iterPrefix (s - 1) (wordOfHeights R a ++ aPow k) (wordOfHeights R a) := by
    intro s hs1 hsr
    induction s with
    | zero => omega
    | succ s ihs =>
      cases s with
      | zero =>
        simp [iterPrefix]
      | succ s =>
        have hs1' : 1 ≤ s + 1 := by omega
        have hsr' : s + 1 < r := by omega
        calc
          wordOfHeights ((s + 2) * R) a
            = wordOfHeights ((s + 1) * R + R) a := by rw [Nat.succ_mul]
          _ = wordOfHeights ((s + 1) * R) a ++ aPow k ++ wordOfHeights R a :=
              h_inner (s + 1) hs1' hsr' R hR le_rfl
          _ = iterPrefix s (wordOfHeights R a ++ aPow k) (wordOfHeights R a) ++
                aPow k ++ wordOfHeights R a := by
              rw [ihs hs1' (Nat.le_of_lt hsr')]
              rfl
          _ = iterPrefix (s + 1) (wordOfHeights R a ++ aPow k) (wordOfHeights R a) :=
              h_comm s
  exact h_outer r (by omega) le_rfl

/-! ## Section 3: Lemma 1 — Metabelian Group from a Zero of the Word Polynomial -/

/-- Two nonzero complex numbers `s, t` are *multiplicatively independent* if `s^i t^j = 1`
for integers `i, j` implies `i = j = 0`. -/
def MultiplicativelyIndependent (s t : ℂ) : Prop :=
  s ≠ 0 ∧ t ≠ 0 ∧ ∀ i j : ℤ, s ^ i * t ^ j = 1 → i = 0 ∧ j = 0

/-- Character `χ : ℚ × ℚ → ℂ` defined by `χ(u, v) = exp(u L_s + v L_t)`. -/
noncomputable def chiCQ2 (Ls Lt : ℂ) (b : ℚ × ℚ) : ℂ :=
  Complex.exp ((b.1 : ℂ) * Ls + (b.2 : ℂ) * Lt)

@[simp]
theorem chiCQ2_zero (Ls Lt : ℂ) : chiCQ2 Ls Lt (0, 0) = 1 := by
  simp [chiCQ2]

theorem chiCQ2_zero' (Ls Lt : ℂ) : chiCQ2 Ls Lt 0 = 1 := by
  change chiCQ2 Ls Lt (0, 0) = 1
  simp

theorem chiCQ2_add (Ls Lt : ℂ) (b c : ℚ × ℚ) :
    chiCQ2 Ls Lt (b + c) = chiCQ2 Ls Lt b * chiCQ2 Ls Lt c := by
  unfold chiCQ2
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem chiCQ2_neg (Ls Lt : ℂ) (b : ℚ × ℚ) :
    chiCQ2 Ls Lt (-b) = (chiCQ2 Ls Lt b)⁻¹ := by
  unfold chiCQ2
  rw [← Complex.exp_neg]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem chiCQ2_nsmul (Ls Lt : ℂ) (m : ℕ) (b : ℚ × ℚ) :
    chiCQ2 Ls Lt (m • b) = (chiCQ2 Ls Lt b) ^ m := by
  induction m with
  | zero => simp [chiCQ2_zero']
  | succ m ih =>
    rw [succ_nsmul, chiCQ2_add, ih, pow_succ]

theorem chiCQ2_intCast (Ls Lt : ℂ) (i j : ℤ) :
    chiCQ2 Ls Lt ((i : ℚ), (j : ℚ)) = (Complex.exp Ls) ^ i * (Complex.exp Lt) ^ j := by
  unfold chiCQ2
  rw [Complex.exp_add]
  push_cast
  rw [Complex.exp_int_mul, Complex.exp_int_mul]

theorem chiCQ2_natCast (Ls Lt : ℂ) (i j : ℕ) :
    chiCQ2 Ls Lt ((i : ℚ), (j : ℚ)) = (Complex.exp Ls) ^ i * (Complex.exp Lt) ^ j := by
  simpa using chiCQ2_intCast Ls Lt (i : ℤ) (j : ℤ)

/-- If `(exp Ls, exp Lt)` are multiplicatively independent, the image of `chiCQ2 Ls Lt`
contains no nonidentity root of unity. -/
theorem chiCQ2_pow_eq_one_iff {Ls Lt : ℂ}
    (hind : MultiplicativelyIndependent (Complex.exp Ls) (Complex.exp Lt))
    {b : ℚ × ℚ} {m : ℕ} (hm : 0 < m) (hpow : (chiCQ2 Ls Lt b) ^ m = 1) :
    b = 0 := by
  let L : ℕ := b.1.den * b.2.den
  have hL_pos : 0 < L := Nat.mul_pos b.1.pos b.2.pos
  have hpowL : (chiCQ2 Ls Lt b) ^ (m * L) = 1 := by
    rw [pow_mul, hpow, one_pow]
  rw [← chiCQ2_nsmul] at hpowL
  let I1 : ℤ := (m : ℤ) * b.1.num * (b.2.den : ℤ)
  let I2 : ℤ := (m : ℤ) * b.2.num * (b.1.den : ℤ)
  have hb1 : ((m * L) • b).1 = (I1 : ℚ) := by
    change ((m * (b.1.den * b.2.den) : ℕ) : ℚ) * b.1 = (I1 : ℚ)
    have hrat1 : b.1 * (b.1.den : ℚ) = (b.1.num : ℚ) := Rat.mul_den_eq_num b.1
    calc
      ((m * (b.1.den * b.2.den) : ℕ) : ℚ) * b.1
        = (m : ℚ) * (b.2.den : ℚ) * (b.1 * (b.1.den : ℚ)) := by push_cast; ring
      _ = (m : ℚ) * (b.2.den : ℚ) * (b.1.num : ℚ) := by rw [hrat1]
      _ = (I1 : ℚ) := by dsimp [I1]; push_cast; ring
  have hb2 : ((m * L) • b).2 = (I2 : ℚ) := by
    change ((m * (b.1.den * b.2.den) : ℕ) : ℚ) * b.2 = (I2 : ℚ)
    have hrat2 : b.2 * (b.2.den : ℚ) = (b.2.num : ℚ) := Rat.mul_den_eq_num b.2
    calc
      ((m * (b.1.den * b.2.den) : ℕ) : ℚ) * b.2
        = (m : ℚ) * (b.1.den : ℚ) * (b.2 * (b.2.den : ℚ)) := by push_cast; ring
      _ = (m : ℚ) * (b.1.den : ℚ) * (b.2.num : ℚ) := by rw [hrat2]
      _ = (I2 : ℚ) := by dsimp [I2]; push_cast; ring
  have hpair : (m * L) • b = ((I1 : ℚ), (I2 : ℚ)) := Prod.ext hb1 hb2
  rw [hpair, chiCQ2_intCast] at hpowL
  rcases hind.2.2 I1 I2 hpowL with ⟨hI1, hI2⟩
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hd2Z : (b.2.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.2.pos)
  have hd1Z : (b.1.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.1.pos)
  have hnum1 : b.1.num = 0 := by
    dsimp [I1] at hI1
    rcases mul_eq_zero.mp hI1 with h1 | h2
    · rcases mul_eq_zero.mp h1 with hm0 | hn0
      · exact False.elim (hmZ hm0)
      · exact hn0
    · exact False.elim (hd2Z h2)
  have hnum2 : b.2.num = 0 := by
    dsimp [I2] at hI2
    rcases mul_eq_zero.mp hI2 with h1 | h2
    · rcases mul_eq_zero.mp h1 with hm0 | hn0
      · exact False.elim (hmZ hm0)
      · exact hn0
    · exact False.elim (hd1Z h2)
  exact Prod.ext (Rat.num_eq_zero.mp hnum1) (Rat.num_eq_zero.mp hnum2)

/-- The semidirect product `G = ℂ ⋊_χ ℚ²` with multiplication `(z, b)(v, c) = (z + χ(b)v, b + c)`. -/
@[ext]
structure SemidirectCQ2 (Ls Lt : ℂ) : Type where
  z : ℂ
  b : ℚ × ℚ

namespace SemidirectCQ2

noncomputable instance (Ls Lt : ℂ) : Group (SemidirectCQ2 Ls Lt) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.z + chiCQ2 Ls Lt x.b * y.z, x.b + y.b⟩
  inv x := ⟨-(chiCQ2 Ls Lt (-x.b) * x.z), -x.b⟩
  mul_assoc x y w := by
    ext
    · change x.z + chiCQ2 Ls Lt x.b * y.z + chiCQ2 Ls Lt (x.b + y.b) * w.z =
        x.z + chiCQ2 Ls Lt x.b * (y.z + chiCQ2 Ls Lt y.b * w.z)
      rw [chiCQ2_add]
      ring
    · exact add_assoc x.b.1 y.b.1 w.b.1
    · exact add_assoc x.b.2 y.b.2 w.b.2
  one_mul x := by
    ext
    · change (0 : ℂ) + chiCQ2 Ls Lt 0 * x.z = x.z
      rw [chiCQ2_zero']
      ring
    · exact zero_add x.b.1
    · exact zero_add x.b.2
  mul_one x := by
    ext
    · change x.z + chiCQ2 Ls Lt x.b * 0 = x.z
      ring
    · exact add_zero x.b.1
    · exact add_zero x.b.2
  inv_mul_cancel x := by
    ext
    · change -(chiCQ2 Ls Lt (-x.b) * x.z) + chiCQ2 Ls Lt (-x.b) * x.z = 0
      ring
    · exact neg_add_cancel x.b.1
    · exact neg_add_cancel x.b.2

@[simp]
theorem one_z (Ls Lt : ℂ) : (1 : SemidirectCQ2 Ls Lt).z = 0 := rfl

@[simp]
theorem one_b (Ls Lt : ℂ) : (1 : SemidirectCQ2 Ls Lt).b = 0 := rfl

@[simp]
theorem mul_z (Ls Lt : ℂ) (x y : SemidirectCQ2 Ls Lt) :
    (x * y).z = x.z + chiCQ2 Ls Lt x.b * y.z := rfl

@[simp]
theorem mul_b (Ls Lt : ℂ) (x y : SemidirectCQ2 Ls Lt) :
    (x * y).b = x.b + y.b := rfl

@[simp]
theorem inv_b (Ls Lt : ℂ) (x : SemidirectCQ2 Ls Lt) :
    (x⁻¹).b = -x.b := rfl

/-- Abelian translation subgroup `{(z, 0) | z ∈ ℂ}` of `SemidirectCQ2 Ls Lt`. -/
noncomputable def translationSubgroup (Ls Lt : ℂ) : Subgroup (SemidirectCQ2 Ls Lt) where
  carrier := { g | g.b = 0 }
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change (x * y).b = 0
    rw [mul_b, hx, hy, add_zero]
  inv_mem' {x} hx := by
    change (x⁻¹).b = 0
    rw [inv_b, hx, neg_zero]

/-- `SemidirectCQ2 Ls Lt` is metabelian (`derivedSeries _ 2 = ⊥`). -/
theorem derivedSeries_two_eq_bot (Ls Lt : ℂ) :
    derivedSeries (SemidirectCQ2 Ls Lt) 2 = ⊥ := by
  have h1 : derivedSeries (SemidirectCQ2 Ls Lt) 1 ≤ translationSubgroup Ls Lt := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro g _ h _
    rw [commutatorElement_def]
    change (g * h * g⁻¹ * h⁻¹).b = 0
    simp only [mul_b, inv_b]
    ext <;> dsimp <;> ring
  have h2 : derivedSeries (SemidirectCQ2 Ls Lt) 2 ≤ ⊥ := by
    rw [derivedSeries_succ]
    refine le_trans (Subgroup.commutator_mono h1 h1) ?_
    rw [Subgroup.commutator_le]
    intro g hg h hh
    rw [Subgroup.mem_bot, commutatorElement_def]
    have hgb : g.b = 0 := hg
    have hhb : h.b = 0 := hh
    have hcomm : g * h = h * g := by
      ext
      · simp [hgb, hhb, chiCQ2_zero', add_comm]
      · simp [hgb, hhb]
      · simp [hgb, hhb]
    rw [hcomm]
    simp
  exact le_antisymm h2 bot_le

theorem pow_eq (Ls Lt : ℂ) (g : SemidirectCQ2 Ls Lt) (m : ℕ) :
    g ^ m = ⟨g.z * ∑ j ∈ Finset.range m, (chiCQ2 Ls Lt g.b) ^ j, m • g.b⟩ := by
  induction m with
  | zero =>
    ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext
    · simp only [mul_z, chiCQ2_nsmul, Finset.sum_range_succ]
      ring
    · simp only [mul_b, succ_nsmul]
    · simp only [mul_b, succ_nsmul]

theorem geom_mult_ne_zero {Ls Lt : ℂ}
    (hind : MultiplicativelyIndependent (Complex.exp Ls) (Complex.exp Lt))
    (b : ℚ × ℚ) {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ Finset.range m, (chiCQ2 Ls Lt b) ^ j) ≠ 0 := by
  by_cases hchi : chiCQ2 Ls Lt b = 1
  · rw [Finset.sum_congr rfl (fun j _ => by rw [hchi, one_pow]), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  · intro hsum
    have hgm := geom_sum_mul (chiCQ2 Ls Lt b) m
    rw [hsum, zero_mul] at hgm
    have hpow : (chiCQ2 Ls Lt b) ^ m = 1 := sub_eq_zero.mp hgm.symm
    have hb0 : b = 0 := chiCQ2_pow_eq_one_iff hind hm hpow
    rw [hb0, chiCQ2_zero'] at hchi
    exact hchi rfl

/-- When `(exp Ls, exp Lt)` are multiplicatively independent, `SemidirectCQ2 Ls Lt` is
uniquely divisible. -/
theorem isUniquelyDivisible {Ls Lt : ℂ}
    (hind : MultiplicativelyIndependent (Complex.exp Ls) (Complex.exp Lt)) :
    IsUniquelyDivisible (SemidirectCQ2 Ls Lt) := by
  intro m hm
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    dsimp only at hxy
    rw [pow_eq, pow_eq] at hxy
    have hb_eq : m • x.b = m • y.b := congrArg SemidirectCQ2.b hxy
    have hxb : x.b = y.b := by
      ext
      · have h1 : (m : ℚ) * x.b.1 = (m : ℚ) * y.b.1 := by
          simpa [nsmul_eq_mul] using congrArg Prod.fst hb_eq
        exact mul_left_cancel₀ hm_q h1
      · have h2 : (m : ℚ) * x.b.2 = (m : ℚ) * y.b.2 := by
          simpa [nsmul_eq_mul] using congrArg Prod.snd hb_eq
        exact mul_left_cancel₀ hm_q h2
    have hz_eq : x.z * (∑ j ∈ Finset.range m, (chiCQ2 Ls Lt x.b) ^ j) =
        y.z * (∑ j ∈ Finset.range m, (chiCQ2 Ls Lt y.b) ^ j) :=
      congrArg SemidirectCQ2.z hxy
    rw [hxb] at hz_eq
    have hxz : x.z = y.z := mul_right_cancel₀ (geom_mult_ne_zero hind y.b hm) hz_eq
    exact SemidirectCQ2.ext hxz hxb
  · intro y
    let b : ℚ × ℚ := (y.b.1 / (m : ℚ), y.b.2 / (m : ℚ))
    let mult : ℂ := ∑ j ∈ Finset.range m, (chiCQ2 Ls Lt b) ^ j
    have hmult : mult ≠ 0 := geom_mult_ne_zero hind b hm
    refine ⟨⟨y.z / mult, b⟩, ?_⟩
    dsimp only
    rw [pow_eq]
    ext
    · change (y.z / mult) * mult = y.z
      exact div_mul_cancel₀ y.z hmult
    · change m • (y.b.1 / (m : ℚ)) = y.b.1
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hm_q]
    · change m • (y.b.2 / (m : ℚ)) = y.b.2
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hm_q]

theorem eval_aPow_e2 (Ls Lt : ℂ) (x : SemidirectCQ2 Ls Lt) (d : ℕ) :
    Word.eval (aPow d) x ⟨0, (0, 1)⟩ = ⟨0, (0, (d : ℚ))⟩ := by
  rw [eval_aPow, pow_eq]
  ext <;> simp

theorem eval_wordOfHeights_b (Ls Lt : ℂ) {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a) (x : SemidirectCQ2 Ls Lt) :
    (Word.eval (wordOfHeights n a) x ⟨0, (0, 1)⟩).b =
      n • x.b + (0, (a (n - 1) : ℚ)) := by
  induction n with
  | zero => omega
  | succ n ihn =>
    cases n with
    | zero =>
      simp [wordOfHeights, ha0]
    | succ n =>
      have hn1 : 1 ≤ n + 1 := by omega
      change (Word.eval (wordOfHeights (n + 1) a ++ aPow (a (n + 1) - a n) ++ [Letter.X]) x
        ⟨0, (0, 1)⟩).b = (n + 2) • x.b + (0, (a (n + 1) : ℚ))
      rw [Word.eval_append, Word.eval_append, Word.eval_singleton_X, eval_aPow_e2]
      simp only [mul_b, ihn hn1]
      have hle : a n ≤ a (n + 1) := hmono (Nat.le_succ n)
      have hcast : (a n : ℚ) + ((a (n + 1) - a n : ℕ) : ℚ) = (a (n + 1) : ℚ) := by
        exact_mod_cast Nat.add_sub_of_le hle
      ext
      · simp
        ring
      · dsimp
        rw [nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        linarith [hcast]

theorem eval_wordOfHeights_e1 (Ls Lt : ℂ) {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a) (z : ℂ) :
    Word.eval (wordOfHeights n a) (⟨z, (1, 0)⟩ : SemidirectCQ2 Ls Lt) ⟨0, (0, 1)⟩ =
      ⟨z * ∑ i ∈ Finset.range n, (Complex.exp Ls) ^ i * (Complex.exp Lt) ^ (a i),
        ((n : ℚ), (a (n - 1) : ℚ))⟩ := by
  induction n with
  | zero => omega
  | succ n ihn =>
    cases n with
    | zero =>
      ext <;> simp [wordOfHeights, ha0]
    | succ n =>
      have hn1 : 1 ≤ n + 1 := by omega
      change Word.eval (wordOfHeights (n + 1) a ++ aPow (a (n + 1) - a n) ++ [Letter.X])
        (⟨z, (1, 0)⟩ : SemidirectCQ2 Ls Lt) ⟨0, (0, 1)⟩ = _
      rw [Word.eval_append, Word.eval_append, Word.eval_singleton_X, eval_aPow_e2, ihn hn1]
      have hle : a n ≤ a (n + 1) := hmono (Nat.le_succ n)
      have hcast : (a n : ℚ) + ((a (n + 1) - a n : ℕ) : ℚ) = (a (n + 1) : ℚ) := by
        exact_mod_cast Nat.add_sub_of_le hle
      ext
      · simp only [mul_z, mul_b, mul_zero, add_zero]
        have hb_sum : (((n + 1 : ℕ) : ℚ), (a n : ℚ)) + ((0 : ℚ), ((a (n + 1) - a n : ℕ) : ℚ)) =
            (((n + 1 : ℕ) : ℚ), (a (n + 1) : ℚ)) := by
          ext
          · simp
          · simpa using hcast
        simp only [Nat.add_sub_cancel]
        rw [hb_sum, chiCQ2_natCast]
        conv_rhs => rw [Finset.sum_range_succ]
        ring
      · simp
      · dsimp
        linarith [hcast]

end SemidirectCQ2

/-- **Lemma 1 (Hillar–Levine–Rhea Metabelian Zero Witness):**
If the word polynomial `P(s, t) = ∑_{i=0}^{n-1} s^i t^{a_i}` vanishes at a multiplicatively
independent pair `(s, t) ∈ (ℂˣ)²`, then `wordOfHeights n a` fails universal solvability in a
uniquely divisible metabelian group (`derivedSeries G 2 = ⊥`). -/
theorem lemma1_metabelian_zero_obstruction {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a)
    {s t : ℂ} (hind : MultiplicativelyIndependent s t)
    (hzero : (∑ i ∈ Finset.range n, s ^ i * t ^ (a i)) = 0) :
    ∃ (G : Type) (_ : Group G),
      IsUniquelyDivisible G ∧ derivedSeries G 2 = ⊥ ∧
        ∃ A B : G, ∀ X : G, (wordOfHeights n a).eval X A ≠ B := by
  let Ls := Complex.log s
  let Lt := Complex.log t
  have hs : Complex.exp Ls = s := Complex.exp_log hind.1
  have ht : Complex.exp Lt = t := Complex.exp_log hind.2.1
  have hind' : MultiplicativelyIndependent (Complex.exp Ls) (Complex.exp Lt) := by
    rwa [hs, ht]
  refine ⟨SemidirectCQ2 Ls Lt, inferInstance,
    SemidirectCQ2.isUniquelyDivisible hind',
    SemidirectCQ2.derivedSeries_two_eq_bot Ls Lt,
    ⟨0, (0, 1)⟩, ⟨1, ((n : ℚ), (a (n - 1) : ℚ))⟩, ?_⟩
  intro X hX
  have hb := SemidirectCQ2.eval_wordOfHeights_b Ls Lt hn ha0 hmono X
  rw [hX] at hb
  have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hXb : X.b = (1, 0) := by
    ext
    · have h1 : (n : ℚ) = (n : ℚ) * X.b.1 + 0 := by
        simpa [nsmul_eq_mul] using congrArg Prod.fst hb
      have h1' : (n : ℚ) * X.b.1 = (n : ℚ) * 1 := by linarith
      exact mul_left_cancel₀ hn_q h1'
    · have h2 : (a (n - 1) : ℚ) = (n : ℚ) * X.b.2 + (a (n - 1) : ℚ) := by
        simpa [nsmul_eq_mul] using congrArg Prod.snd hb
      have h2' : (n : ℚ) * X.b.2 = (n : ℚ) * 0 := by linarith
      exact mul_left_cancel₀ hn_q h2'
  have hX_eq : X = ⟨X.z, (1, 0)⟩ := SemidirectCQ2.ext rfl hXb
  rw [hX_eq, SemidirectCQ2.eval_wordOfHeights_e1 Ls Lt hn ha0 hmono X.z] at hX
  have hz : X.z * (∑ i ∈ Finset.range n, (Complex.exp Ls) ^ i * (Complex.exp Lt) ^ (a i)) = 1 :=
    congrArg SemidirectCQ2.z hX
  rw [hs, ht, hzero, mul_zero] at hz
  exact zero_ne_one hz


/-! ## Section 4: Lemma 3 — Reusable Finite Mixed-Radix de Bruijn Decomposition -/

section MixedRadixDeBruijn

/-- A finite family of subsets `S : ι → Finset ℕ` containing `0` *directly tiles* `[0, N)` if
all componentwise sums lie in `[0, N)` and every `m < N` has a unique componentwise representation. -/
structure IsDirectTiling {ι : Type*} [Fintype ι] (S : ι → Finset ℕ) (N : ℕ) : Prop where
  zero_mem : ∀ j : ι, 0 ∈ S j
  sum_lt : ∀ b : ι → ℕ, (∀ j : ι, b j ∈ S j) → (∑ j : ι, b j) < N
  existsUnique_repr : ∀ m < N, ∃! b : ι → ℕ, (∀ j : ι, b j ∈ S j) ∧ (∑ j : ι, b j) = m

/-- Base case `N = 1` of a direct tiling: every set `S j` is `{0}`. -/
theorem IsDirectTiling.eq_singleton_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset ℕ} (hT : IsDirectTiling S 1) (j₀ : ι) :
    S j₀ = {0} := by
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    let b : ι → ℕ := fun j => if j = j₀ then x else 0
    have hb : ∀ j : ι, b j ∈ S j := by
      intro j
      dsimp [b]
      split_ifs with h
      · subst h; exact hx
      · exact hT.zero_mem j
    have hlt := hT.sum_lt b hb
    have hsum : (∑ j : ι, b j) = x := by
      simp [b]
    rw [hsum] at hlt
    omega
  · intro hx
    subst hx
    exact hT.zero_mem j₀

/-- One-step low-radix extraction (core block-structure step of de Bruijn's Lemma 3):
when `1 < N` and `IsDirectTiling S N`, there exist a distinguished index `j₀ : ι` (`1 ∈ S j₀`)
and radix `k ≥ 2` (`k ∣ N`) such that the divided sets
`S' j = ((S j).filter (k ∣ ·)).image (· / k)` satisfy `IsDirectTiling S' (N / k)`,
every element of `S j` (`j ≠ j₀`) is divisible by `k`, and
`m * k + t ∈ S j₀ ↔ m ∈ S' j₀` for all `m : ℕ` and `t < k`. -/
theorem extract_low_radix_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset ℕ} {N : ℕ} (hN : 1 < N) (hT : IsDirectTiling S N) :
    ∃ (j₀ : ι) (k : ℕ),
      2 ≤ k ∧ k ∣ N ∧
      let S' : ι → Finset ℕ := fun j => ((S j).filter (fun x => k ∣ x)).image (fun x => x / k)
      IsDirectTiling S' (N / k) ∧
      (∀ j : ι, j ≠ j₀ → ∀ x ∈ S j, k ∣ x) ∧
      (∀ m : ℕ, ∀ t < k, m * k + t ∈ S j₀ ↔ m ∈ S' j₀) := by
  classical
  have hN_pos : 0 < N := by omega
  -- 1. Unique representation of `1 < N` selects `j₀` with `1 ∈ S j₀`.
  rcases hT.existsUnique_repr 1 hN with ⟨b1, ⟨hb1_mem, hb1_sum⟩, _⟩
  have hex_j0 : ∃ j₀ : ι, b1 j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have : (∑ j : ι, b1 j) = 0 := Finset.sum_eq_zero fun j _ => hall j
    omega
  rcases hex_j0 with ⟨j₀, hj₀_ne⟩
  have hb1_le : b1 j₀ ≤ ∑ j : ι, b1 j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (b1 j)) (Finset.mem_univ j₀)
  have hb1_eq : b1 j₀ = 1 := by omega
  have h1_mem : 1 ∈ S j₀ := by rw [← hb1_eq]; exact hb1_mem j₀
  -- 2. Least nonnegative integer `k` missing from `S j₀`.
  have hN_not_mem : N ∉ S j₀ := by
    intro hmem
    let bN : ι → ℕ := fun j => if j = j₀ then N else 0
    have hbN : ∀ j, bN j ∈ S j := fun j => by
      dsimp [bN]; split_ifs with h
      · subst h; exact hmem
      · exact hT.zero_mem j
    have hlt := hT.sum_lt bN hbN
    have hsum : (∑ j : ι, bN j) = N := by simp [bN]
    omega
  have hex_miss : ∃ x : ℕ, x ∉ S j₀ := ⟨N, hN_not_mem⟩
  let k : ℕ := Nat.find hex_miss
  have hk_not_mem : k ∉ S j₀ := Nat.find_spec hex_miss
  have hlt_k_mem : ∀ t < k, t ∈ S j₀ := by
    intro t ht
    by_contra hnot
    exact Nat.find_min hex_miss ht hnot
  have hk_ge_two : 2 ≤ k := by
    by_contra hlt2
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with h0 | h1
    · exact hk_not_mem (h0 ▸ hT.zero_mem j₀)
    · exact hk_not_mem (h1 ▸ h1_mem)
  -- 3. Direct sum `A ⊕ B = ℕ` where `A = S j₀` and `B = (⊕_{j ≠ j₀} S j) + N ℕ`.
  let inB : ℕ → Prop := fun y =>
    ∃ (b : ι → ℕ) (q : ℕ), b j₀ = 0 ∧ (∀ j, b j ∈ S j) ∧ y = (∑ j, b j) + q * N
  have h0_inB : inB 0 := ⟨fun _ => 0, 0, rfl, fun j => hT.zero_mem j, by simp⟩
  have hN_inB : inB N := ⟨fun _ => 0, 1, rfl, fun j => hT.zero_mem j, by simp⟩
  have hother_inB : ∀ j ≠ j₀, ∀ x ∈ S j, inB x := by
    intro j hj x hx
    let b : ι → ℕ := fun i => if i = j then x else 0
    refine ⟨b, 0, ?_, ?_, ?_⟩
    · simp [b, Ne.symm hj]
    · intro i; dsimp [b]; split_ifs with h
      · subst h; exact hx
      · exact hT.zero_mem i
    · simp [b]
  have ab_exists : ∀ n : ℕ, ∃ a y : ℕ, a ∈ S j₀ ∧ inB y ∧ a + y = n := by
    intro n
    have hrem : n % N < N := Nat.mod_lt n hN_pos
    rcases hT.existsUnique_repr (n % N) hrem with ⟨b, ⟨hb_mem, hb_sum⟩, _⟩
    let b' : ι → ℕ := fun j => if j = j₀ then 0 else b j
    have hb'_j0 : b' j₀ = 0 := by simp [b']
    have hb'_mem : ∀ j, b' j ∈ S j := fun j => by
      dsimp [b']; split_ifs with h
      · exact hT.zero_mem j
      · exact hb_mem j
    have hsplit : b j₀ + (∑ j : ι, b' j) = n % N := by
      have h1 : (∑ j : ι, b j) = b j₀ + ∑ j ∈ Finset.univ.erase j₀, b j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have h2 : (∑ j : ι, b' j) = ∑ j ∈ Finset.univ.erase j₀, b j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hb'_j0, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [b', hjne]
      omega
    refine ⟨b j₀, (∑ j, b' j) + (n / N) * N, hb_mem j₀, ⟨b', n / N, hb'_j0, hb'_mem, rfl⟩, ?_⟩
    have hdiv := Nat.mod_add_div n N
    have hmul : N * (n / N) = (n / N) * N := Nat.mul_comm _ _
    omega
  have ab_unique : ∀ {a₁ y₁ a₂ y₂ : ℕ},
      a₁ ∈ S j₀ → inB y₁ → a₂ ∈ S j₀ → inB y₂ → a₁ + y₁ = a₂ + y₂ →
      a₁ = a₂ ∧ y₁ = y₂ := by
    intro a₁ y₁ a₂ y₂ ha₁ ⟨b₁, q₁, hb₁0, hb₁m, hy₁⟩ ha₂ ⟨b₂, q₂, hb₂0, hb₂m, hy₂⟩ heq
    let c₁ : ι → ℕ := fun j => if j = j₀ then a₁ else b₁ j
    let c₂ : ι → ℕ := fun j => if j = j₀ then a₂ else b₂ j
    have hc₁m : ∀ j, c₁ j ∈ S j := fun j => by
      dsimp [c₁]; split_ifs with h
      · subst h; exact ha₁
      · exact hb₁m j
    have hc₂m : ∀ j, c₂ j ∈ S j := fun j => by
      dsimp [c₂]; split_ifs with h
      · subst h; exact ha₂
      · exact hb₂m j
    have hc₁_sum : (∑ j, c₁ j) = a₁ + ∑ j, b₁ j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have : (∑ j, b₁ j) = ∑ j ∈ Finset.univ.erase j₀, b₁ j := by
        conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        rw [hb₁0, zero_add]
      rw [this]
      simp only [c₁, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
    have hc₂_sum : (∑ j, c₂ j) = a₂ + ∑ j, b₂ j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have : (∑ j, b₂ j) = ∑ j ∈ Finset.univ.erase j₀, b₂ j := by
        conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        rw [hb₂0, zero_add]
      rw [this]
      simp only [c₂, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
    have hlt₁ : (∑ j, c₁ j) < N := hT.sum_lt c₁ hc₁m
    have hlt₂ : (∑ j, c₂ j) < N := hT.sum_lt c₂ hc₂m
    have htot : (∑ j, c₁ j) + q₁ * N = (∑ j, c₂ j) + q₂ * N := by omega
    have hmod₁ : ((∑ j, c₁ j) + q₁ * N) % N = ∑ j, c₁ j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt₁]
    have hmod₂ : ((∑ j, c₂ j) + q₂ * N) % N = ∑ j, c₂ j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt₂]
    have hsum_eq : (∑ j, c₁ j) = ∑ j, c₂ j := by rw [← hmod₁, htot, hmod₂]
    rcases hT.existsUnique_repr (∑ j, c₁ j) hlt₁ with ⟨_, _, huniq⟩
    have hc_eq : c₁ = c₂ := (huniq c₁ ⟨hc₁m, rfl⟩).trans (huniq c₂ ⟨hc₂m, hsum_eq.symm⟩).symm
    have ha_eq : a₁ = a₂ := by
      have := congrFun hc_eq j₀
      simpa [c₁, c₂] using this
    exact ⟨ha_eq, by omega⟩
  -- 4. Block induction on `I_m = [m * k, (m + 1) * k)`.
  have no_B_lt_k : ∀ t, 0 < t → t < k → ¬ inB t := by
    intro t ht0 htk hBt
    have h := ab_unique (hlt_k_mem t htk) h0_inB (hT.zero_mem j₀) hBt (by omega)
    omega
  have hk_inB : inB k := by
    rcases ab_exists k with ⟨a, y, ha, hy, hay⟩
    by_cases hy0 : y = 0
    · exfalso; have hak : a = k := by omega
      exact hk_not_mem (hak ▸ ha)
    · by_cases hylt : y < k
      · exfalso; exact no_B_lt_k y (by omega) hylt hy
      · have hyk : y = k := by omega
        rwa [← hyk]
  have block_prop : ∀ m : ℕ,
      ((∀ t < k, m * k + t ∈ S j₀) ∨ (∀ t < k, m * k + t ∉ S j₀)) ∧
      (∀ t, 0 < t → t < k → ¬ inB (m * k + t)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero =>
        refine ⟨Or.inl fun t ht => by simpa using hlt_k_mem t ht, ?_⟩
        intro t ht0 htk
        simpa using no_B_lt_k t ht0 htk
      | succ m0 =>
        let m := m0 + 1
        have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
        change ((∀ t < k, m * k + t ∈ S j₀) ∨ (∀ t < k, m * k + t ∉ S j₀)) ∧
          (∀ t, 0 < t → t < k → ¬ inB (m * k + t))
        by_cases h_earlier : ∃ a y : ℕ,
            a ∈ S j₀ ∧ inB y ∧ a < m * k ∧ y < m * k ∧ m * k ≤ a + y ∧ a + y < (m + 1) * k
        · -- Subcase I: two entries from earlier blocks sum into `I_m`.
          rcases h_earlier with ⟨a, y, ha, hy, ha_lt, hy_lt, hsum_lo, hsum_hi⟩
          have hk_pos : 0 < k := by omega
          let m2 := y / k
          let r2 := y % k
          have hy_div : m2 * k + r2 = y := by
            simpa [Nat.mul_comm] using Nat.div_add_mod y k
          have hm2_lt : m2 < m := (Nat.div_lt_iff_lt_mul hk_pos).mpr hy_lt
          have hr2_lt : r2 < k := Nat.mod_lt y hk_pos
          have hr2_zero : r2 = 0 := by
            by_contra hr2_ne
            exact (ih m2 hm2_lt).2 r2 (by omega) hr2_lt (by rwa [hy_div])
          have hy_eq : y = m2 * k := by omega
          have hm2_pos : 1 ≤ m2 := by
            rcases Nat.eq_zero_or_pos m2 with hm2z | hm2p
            · rw [hm2z, zero_mul] at hy_eq
              omega
            · exact hm2p
          let m1 := a / k
          let r1 := a % k
          have ha_div : m1 * k + r1 = a := by
            simpa [Nat.mul_comm] using Nat.div_add_mod a k
          have hm1_lt : m1 < m := (Nat.div_lt_iff_lt_mul hk_pos).mpr ha_lt
          have hr1_lt : r1 < k := Nat.mod_lt a hk_pos
          have hm12 : m1 + m2 = m := by
            have h1 : (m1 + m2) * k + r1 = a + y := by
              rw [Nat.add_mul, ← hy_eq, add_right_comm, ha_div]
            have hlo : m * k ≤ (m1 + m2) * k + r1 := by omega
            have hhi : (m1 + m2) * k + r1 < (m + 1) * k := by omega
            have hle1 : m ≤ m1 + m2 := by
              by_contra hlt
              have : m1 + m2 + 1 ≤ m := by omega
              have : (m1 + m2 + 1) * k ≤ m * k := Nat.mul_le_mul_right k this
              rw [Nat.add_mul, one_mul] at this
              omega
            have hle2 : m1 + m2 ≤ m := by
              by_contra hgt
              have : m + 1 ≤ m1 + m2 := by omega
              have : (m + 1) * k ≤ (m1 + m2) * k := Nat.mul_le_mul_right k this
              omega
            omega
          have hblock_m1 : ∀ t < k, m1 * k + t ∈ S j₀ := by
            rcases (ih m1 hm1_lt).1 with h_all | h_none
            · exact h_all
            · exfalso; exact h_none r1 hr1_lt (by rwa [ha_div])
          have hfill : ∀ t < k, (m1 * k + t) + y = m * k + t ∧ m1 * k + t < m * k := by
            intro t ht
            constructor
            · rw [hy_eq, ← hm12, Nat.add_mul]; omega
            · have : m1 + 1 ≤ m := by omega
              have hmul : (m1 + 1) * k ≤ m * k := Nat.mul_le_mul_right k this
              rw [Nat.add_mul, one_mul] at hmul
              omega
          refine ⟨Or.inr ?_, ?_⟩
          · intro t ht hmem
            have huniq := ab_unique (hblock_m1 t ht) hy hmem h0_inB (by rw [(hfill t ht).1, add_zero])
            have hlt_a := (hfill t ht).2
            omega
          · intro t ht0 htk hBt
            have huniq := ab_unique (hblock_m1 t htk) hy (hT.zero_mem j₀) hBt
              (by rw [(hfill t htk).1, zero_add])
            omega
        · -- Subcase II: no pair of entries `< m * k` sums into `I_m`.
          push Not at h_earlier
          rcases ab_exists (m * k) with ⟨a0, y0, ha0, hy0, hay0⟩
          have hmk_succ : (m + 1) * k = m * k + k := Nat.succ_mul m k
          have hk_pos_loc : 0 < k := by omega
          have h_end : (a0 = 0 ∧ y0 = m * k) ∨ (a0 = m * k ∧ y0 = 0) := by
            by_cases ha_lt : a0 < m * k
            · by_cases hy_lt : y0 < m * k
              · exfalso
                have hhi := h_earlier a0 y0 ha0 hy0 ha_lt hy_lt (by omega)
                omega
              · left; omega
            · right; omega
          rcases h_end with ⟨_, hy0_eq⟩ | ⟨ha0_eq, _⟩
          · -- Subcase IIa: `m * k ∈ B`.
            have hmk_inB : inB (m * k) := hy0_eq ▸ hy0
            refine ⟨Or.inr ?_, ?_⟩
            · intro t ht hmem
              have hlt_mk : t < m * k := by
                have : 1 * k ≤ m * k := Nat.mul_le_mul_right k hm_pos
                omega
              have huniq := ab_unique (hlt_k_mem t ht) hmk_inB hmem h0_inB (by omega)
              omega
            · intro t ht0 htk hBt
              have huniq := ab_unique (hlt_k_mem t htk) hmk_inB (hT.zero_mem j₀) hBt (by omega)
              omega
          · -- Subcase IIb: `m * k ∈ A = S j₀`.
            have hmk_inA : m * k ∈ S j₀ := ha0_eq ▸ ha0
            have hno_B_Im : ∀ t, 0 < t → t < k → ¬ inB (m * k + t) := by
              intro t ht0 htk hBt
              have hkt : k - t < k := by omega
              have hkt_inA : k - t ∈ S j₀ := hlt_k_mem (k - t) hkt
              have hsum2 : m * k + k = (k - t) + (m * k + t) := by omega
              have huniq := ab_unique hmk_inA hk_inB hkt_inA hBt hsum2
              have hmk_ge_k : k ≤ m * k := by
                simpa using Nat.mul_le_mul_right k hm_pos
              omega
            have hmk_not_B : ¬ inB (m * k) := by
              intro hBmk
              have hmk_pos : 0 < m * k := Nat.mul_pos (by omega) (by omega)
              have huniq := ab_unique hmk_inA h0_inB (hT.zero_mem j₀) hBmk (by omega)
              omega
            refine ⟨Or.inl ?_, hno_B_Im⟩
            intro t ht
            rcases ab_exists (m * k + t) with ⟨a, y, ha, hy, hay⟩
            by_cases hy_zero : y = 0
            · have ha_eq : a = m * k + t := by omega
              exact ha_eq ▸ ha
            · exfalso
              have hy_ge_k : k ≤ y := by
                by_contra hylt
                exact no_B_lt_k y (by omega) (by omega) hy
              have hy_lt_mk : y < m * k := by
                by_contra hy_ge_mk
                have hy_le : y ≤ m * k + t := by omega
                by_cases hyeq : y = m * k
                · exact hmk_not_B (hyeq ▸ hy)
                · exact hno_B_Im (y - m * k) (by omega) (by omega) (by
                    have : m * k + (y - m * k) = y := by omega
                    rwa [this])
              have ha_lt_mk : a < m * k := by omega
              have hhi := h_earlier a y ha hy ha_lt_mk hy_lt_mk (by omega)
              omega
  -- 5. Consequences: `k` divides every element of `B` (hence `N` and `S j` for `j ≠ j₀`).
  have hk_pos : 0 < k := by omega
  have inB_dvd : ∀ y : ℕ, inB y → k ∣ y := by
    intro y hy
    let q := y / k
    let r := y % k
    have hdiv : q * k + r = y := by simpa [Nat.mul_comm] using Nat.div_add_mod y k
    have hr_lt : r < k := Nat.mod_lt y hk_pos
    have hr0 : r = 0 := by
      by_contra hr_ne
      exact (block_prop q).2 r (by omega) hr_lt (by rwa [hdiv])
    exact Nat.dvd_of_mod_eq_zero hr0
  have hk_dvd_N : k ∣ N := inB_dvd N hN_inB
  have hother_dvd : ∀ j : ι, j ≠ j₀ → ∀ x ∈ S j, k ∣ x :=
    fun j hj x hx => inB_dvd x (hother_inB j hj x hx)
  let S' : ι → Finset ℕ := fun j => ((S j).filter (fun x => k ∣ x)).image (fun x => x / k)
  have hmem_S' : ∀ j : ι, ∀ m : ℕ, m ∈ S' j ↔ m * k ∈ S j := by
    intro j m
    simp only [S', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxS, hkx⟩, rfl⟩
      rcases hkx with ⟨q, rfl⟩
      rw [Nat.mul_div_right q hk_pos, Nat.mul_comm]
      exact hxS
    · intro hmk
      refine ⟨m * k, ⟨hmk, ⟨m, Nat.mul_comm m k⟩⟩, Nat.mul_div_left m hk_pos⟩
  have hj0_block : ∀ m : ℕ, ∀ t < k, m * k + t ∈ S j₀ ↔ m ∈ S' j₀ := by
    intro m t ht
    rw [hmem_S']
    rcases (block_prop m).1 with h_all | h_none
    · exact ⟨fun _ => by simpa using h_all 0 hk_pos, fun _ => h_all t ht⟩
    · exact ⟨fun h => False.elim (h_none t ht h),
        fun h0 => False.elim (h_none 0 hk_pos (by simpa using h0))⟩
  -- 6. Verify `IsDirectTiling S' (N / k)`.
  have hT' : IsDirectTiling S' (N / k) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hmem_S', zero_mul]
      exact hT.zero_mem j
    · intro b' hb'
      let b : ι → ℕ := fun j => b' j * k
      have hb : ∀ j, b j ∈ S j := fun j => (hmem_S' j (b' j)).mp (hb' j)
      have hlt := hT.sum_lt b hb
      have hsum : (∑ j, b j) = (∑ j, b' j) * k := by
        simpa [b] using (Finset.sum_mul (Finset.univ : Finset ι) b' k).symm
      rw [hsum] at hlt
      rcases hk_dvd_N with ⟨Q, rfl⟩
      rw [Nat.mul_div_right Q hk_pos]
      rw [Nat.mul_comm k Q] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    · intro m' hm'
      rcases hk_dvd_N with ⟨Q, hN_eq⟩
      have hQ : N / k = Q := by rw [hN_eq, Nat.mul_div_right Q hk_pos]
      rw [hQ] at hm'
      have hm'k_lt : m' * k < N := by
        rw [hN_eq, Nat.mul_comm k Q]
        exact Nat.mul_lt_mul_of_pos_right hm' hk_pos
      rcases hT.existsUnique_repr (m' * k) hm'k_lt with ⟨b, ⟨hbm, hbsum⟩, hb_uniq⟩
      have hbj_dvd : ∀ j, k ∣ b j := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          have hrest_dvd : k ∣ ∑ i ∈ Finset.univ.erase j, b i :=
            Finset.dvd_sum fun i hi => hother_dvd i (Finset.ne_of_mem_erase hi) (b i) (hbm i)
          have htot_dvd : k ∣ (b j + ∑ i ∈ Finset.univ.erase j, b i) := by
            rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), hbsum]
            exact ⟨m', Nat.mul_comm m' k⟩
          exact (Nat.dvd_add_iff_left hrest_dvd).mpr htot_dvd
        · exact hother_dvd j hj (b j) (hbm j)
      let b' : ι → ℕ := fun j => b j / k
      have hb'_mul : ∀ j, b' j * k = b j := fun j => Nat.div_mul_cancel (hbj_dvd j)
      refine ⟨b', ⟨?_, ?_⟩, ?_⟩
      · intro j; rw [hmem_S', hb'_mul]; exact hbm j
      · have hmul : (∑ j, b' j) * k = m' * k := by
          rw [Finset.sum_mul]
          simpa [hb'_mul] using hbsum
        exact Nat.eq_of_mul_eq_mul_right hk_pos hmul
      · intro c' ⟨hc'm, hc'sum⟩
        let c : ι → ℕ := fun j => c' j * k
        have hcm : ∀ j, c j ∈ S j := fun j => (hmem_S' j (c' j)).mp (hc'm j)
        have hcsum : (∑ j, c j) = m' * k := by
          rw [← hc'sum, Finset.sum_mul]
        have hcb : c = b := hb_uniq c ⟨hcm, hcsum⟩
        funext j
        have hcj : c' j * k = b j := congrFun hcb j
        rw [← hb'_mul j] at hcj
        exact Nat.eq_of_mul_eq_mul_right hk_pos hcj
  exact ⟨j₀, k, hk_ge_two, hk_dvd_N, hT', hother_dvd, hj0_block⟩

/-- A mixed-radix place `(placeVal, radix, color)` with `radix ≥ 2`. -/
structure MixedPlace (ι : Type*) where
  placeVal : ℕ
  radix : ℕ
  color : ι

/-- Evaluate a `Fin m`-indexed digit vector `d` on color `j : ι`. -/
def colorEval {ι : Type*} [DecidableEq ι] {m : ℕ}
    (P : Fin m → MixedPlace ι) (d : Fin m → ℕ) (j : ι) : ℕ :=
  ∑ i : Fin m, if (P i).color = j then d i * (P i).placeVal else 0

theorem sum_colorEval {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (P : Fin m → MixedPlace ι) (d : Fin m → ℕ) :
    (∑ j : ι, colorEval P d j) = ∑ i : Fin m, d i * (P i).placeVal := by
  unfold colorEval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Specification of a finite mixed-radix place decomposition of `S : ι → Finset ℕ` on `[0, N)`
(Lemma 3 of the paper / finite de Bruijn additive-system decomposition). -/
structure IsMixedRadixSystem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (P : Fin m → MixedPlace ι) (S : ι → Finset ℕ) (N : ℕ) : Prop where
  radices_ge_two : ∀ i : Fin m, 2 ≤ (P i).radix
  placeVal_eq : ∀ i : Fin m,
    (P i).placeVal = ∏ ℓ : Fin m, if ℓ.val < i.val then (P ℓ).radix else 1
  prod_radices : (∏ i : Fin m, (P i).radix) = N
  colorEval_mem : ∀ d : Fin m → ℕ, (∀ i : Fin m, d i < (P i).radix) →
    ∀ j : ι, colorEval P d j ∈ S j
  color_direct_sum : ∀ (j : ι) (x : ℕ),
    x ∈ S j ↔ ∃! d : Fin m → ℕ,
      (∀ i : Fin m, d i < (P i).radix) ∧
      (∀ i : Fin m, (P i).color ≠ j → d i = 0) ∧
      colorEval P d j = x

/-- Standard mixed-radix existence on `[0, ∏ r_i)`: for any place system `P : Fin m → MixedPlace ι`
satisfying `radices_ge_two` and `placeVal_eq`, every `n < ∏ i, (P i).radix` has a bounded digit
expansion `∑ i, d i * (P i).placeVal = n`. -/
theorem exists_mixedRadix_digits {ι : Type*} :
    ∀ {m : ℕ} (P : Fin m → MixedPlace ι),
      (∀ i : Fin m, 2 ≤ (P i).radix) →
      (∀ i : Fin m, (P i).placeVal = ∏ ℓ : Fin m, if ℓ.val < i.val then (P ℓ).radix else 1) →
      ∀ n < (∏ i : Fin m, (P i).radix),
        ∃ d : Fin m → ℕ, (∀ i : Fin m, d i < (P i).radix) ∧
          (∑ i : Fin m, d i * (P i).placeVal) = n := by
  intro m
  induction m with
  | zero =>
    intro P _ _ n hn
    have hn0 : n = 0 := by simpa using hn
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hn0]⟩
  | succ m ih =>
    intro P hrad hval n hn
    let P_init : Fin m → MixedPlace ι := fun i => P i.castSucc
    have hrad_init : ∀ i : Fin m, 2 ≤ (P_init i).radix := fun i => hrad i.castSucc
    have hval_init : ∀ i : Fin m,
        (P_init i).placeVal = ∏ ℓ : Fin m, if ℓ.val < i.val then (P_init ℓ).radix else 1 := by
      intro i
      rw [hval i.castSucc, Fin.prod_univ_castSucc]
      simp [P_init, Fin.last, Nat.not_lt.mpr (Nat.le_of_lt i.isLt)]
    let R : ℕ := ∏ i : Fin m, (P_init i).radix
    have hR_pos : 0 < R := Finset.prod_pos fun i _ =>
      lt_of_lt_of_le (by decide : 0 < 2) (hrad_init i)
    have hprod_split : (∏ i : Fin (m + 1), (P i).radix) = R * (P (Fin.last m)).radix := by
      rw [Fin.prod_univ_castSucc]
    have hlast_val : (P (Fin.last m)).placeVal = R := by
      rw [hval (Fin.last m), Fin.prod_univ_castSucc]
      simp [P_init, R]
    have hrem : n % R < R := Nat.mod_lt n hR_pos
    have hquot : n / R < (P (Fin.last m)).radix := by
      rw [hprod_split, Nat.mul_comm] at hn
      exact (Nat.div_lt_iff_lt_mul hR_pos).mpr hn
    rcases ih P_init hrad_init hval_init (n % R) hrem with ⟨d₀, hd₀_lt, hd₀_sum⟩
    let d : Fin (m + 1) → ℕ := Fin.snoc d₀ (n / R)
    refine ⟨d, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [d] using hquot
      · intro j; simpa [d] using hd₀_lt j
    · rw [Fin.sum_univ_castSucc]
      simp only [d, Fin.snoc_castSucc, Fin.snoc_last, hlast_val]
      change (∑ i : Fin m, d₀ i * (P_init i).placeVal) + (n / R) * R = n
      rw [hd₀_sum, Nat.mul_comm (n / R) R, Nat.mod_add_div]

/-- **Lemma 3 (Finite Mixed-Radix de Bruijn Theorem):**
Every finite family `S : ι → Finset ℕ` containing `0` that directly tiles `[0, N)` (`0 < N`)
admits a mixed-radix place system `P : Fin m → MixedPlace ι` such that `∏_i r_i = N`,
`R_i = ∏_{ℓ < i} r_ℓ`, and each `S_j = ⊕_{i : c_i = j} R_i [0, r_i)`. -/
theorem exists_mixedRadixSystem {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (N : ℕ), 0 < N → ∀ (S : ι → Finset ℕ), IsDirectTiling S N →
      ∃ (m : ℕ) (P : Fin m → MixedPlace ι), IsMixedRadixSystem P S N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN_pos S hT
    by_cases hN1 : N = 1
    · subst hN1
      refine ⟨0, fun i => Fin.elim0 i, ?_⟩
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp, ?_, ?_⟩
      · intro _ _ j
        simp [colorEval, hT.zero_mem j]
      · intro j x
        rw [hT.eq_singleton_zero j, Finset.mem_singleton]
        constructor
        · intro hx
          subst hx
          refine ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [colorEval]⟩, ?_⟩
          intro y _
          funext i
          exact Fin.elim0 i
        · rintro ⟨d, ⟨_, _, hsum⟩, _⟩
          simpa [colorEval] using hsum.symm
    · have hN_gt1 : 1 < N := by omega
      rcases extract_low_radix_step hN_gt1 hT with ⟨j₀, k, hk2, hk_dvd, hT', hother_dvd, hj0_blk⟩
      have hk_pos : 0 < k := by omega
      rcases hk_dvd with ⟨Q, hN_eq⟩
      have hQ_eq : N / k = Q := by rw [hN_eq, Nat.mul_div_right Q hk_pos]
      have hQ_pos : 0 < N / k := by
        rw [hQ_eq]
        by_contra hQ0
        have : Q = 0 := by omega
        rw [this, mul_zero] at hN_eq
        omega
      have hQ_lt : N / k < N := Nat.div_lt_self hN_pos (by omega)
      let S' : ι → Finset ℕ := fun j => ((S j).filter (fun x => k ∣ x)).image (fun x => x / k)
      have hmem_S' : ∀ j : ι, ∀ u : ℕ, u ∈ S' j ↔ u * k ∈ S j := by
        intro j u
        simp only [S', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxS, ⟨q, rfl⟩⟩, rfl⟩
          rw [Nat.mul_div_right q hk_pos, Nat.mul_comm]
          exact hxS
        · intro huk
          exact ⟨u * k, ⟨huk, ⟨u, Nat.mul_comm u k⟩⟩, Nat.mul_div_left u hk_pos⟩
      rcases ih (N / k) hQ_lt hQ_pos S' hT' with ⟨m, P', hSys'⟩
      let P : Fin (m + 1) → MixedPlace ι :=
        Fin.cons ⟨1, k, j₀⟩ (fun i => ⟨k * (P' i).placeVal, (P' i).radix, (P' i).color⟩)
      have hcolorEval_cons : ∀ (d0 : ℕ) (d' : Fin m → ℕ) (j : ι),
          colorEval P (Fin.cons d0 d') j =
            (if j₀ = j then d0 else 0) + k * colorEval P' d' j := by
        intro d0 d' j
        unfold colorEval
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [P, Fin.cons_zero, Fin.cons_succ, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      refine ⟨m + 1, P, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hk2 (fun i' => hSys'.radices_ge_two i') i
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [P]
        · intro i'
          simp only [P, Fin.cons_succ]
          rw [Fin.prod_univ_succ]
          have h0 : (0 : Fin (m + 1)).val < i'.succ.val := Nat.zero_lt_succ i'.val
          simp only [Fin.cons_zero, h0, ↓reduceIte]
          congr 1
          rw [hSys'.placeVal_eq i']
          refine Finset.prod_congr rfl fun ℓ _ => ?_
          simp
      · rw [Fin.prod_univ_succ]
        simp only [P, Fin.cons_zero, Fin.cons_succ]
        rw [hSys'.prod_radices, hQ_eq, ← hN_eq]
      · intro d hd j
        let d0 := d 0
        let d' : Fin m → ℕ := fun i => d i.succ
        have hd_eq : d = Fin.cons d0 d' := (Fin.cons_self_tail d).symm
        rw [hd_eq, hcolorEval_cons]
        have hd0_lt : d0 < k := hd 0
        have hd'_lt : ∀ i, d' i < (P' i).radix := fun i => hd i.succ
        have hmem' : colorEval P' d' j ∈ S' j := hSys'.colorEval_mem d' hd'_lt j
        by_cases hj : j₀ = j
        · subst hj
          simp only [↓reduceIte]
          rw [Nat.mul_comm k _, add_comm]
          exact (hj0_blk (colorEval P' d' j₀) d0 hd0_lt).mpr hmem'
        · simp only [hj, ↓reduceIte, zero_add]
          rw [Nat.mul_comm]
          exact (hmem_S' j _).mp hmem'
      · intro j x
        by_cases hj : j₀ = j
        · subst hj
          -- `x = (x / k) * k + (x % k)` with `x % k < k`!
          have hx_split : (x / k) * k + (x % k) = x := by
            simpa [Nat.mul_comm] using Nat.div_add_mod x k
          have hrem_lt : x % k < k := Nat.mod_lt x hk_pos
          constructor
          · intro hxS
            have hquot_mem : x / k ∈ S' j₀ := (hj0_blk (x / k) (x % k) hrem_lt).mp (by rwa [hx_split])
            rcases (hSys'.color_direct_sum j₀ (x / k)).mp hquot_mem with
              ⟨d', ⟨hd'_lt, hd'_supp, hd'_eval⟩, hd'_uniq⟩
            let d : Fin (m + 1) → ℕ := Fin.cons (x % k) d'
            refine ⟨d, ⟨?_, ?_, ?_⟩, ?_⟩
            · intro i; refine Fin.cases hrem_lt (fun i' => hd'_lt i') i
            · intro i; refine Fin.cases (fun hne => False.elim (hne rfl)) (fun i' hne => hd'_supp i' hne) i
            · rw [hcolorEval_cons]
              simp only [↓reduceIte, hd'_eval]
              rw [Nat.mul_comm k (x / k), add_comm, hx_split]
            · intro y ⟨hy_lt, hy_supp, hy_eval⟩
              let y0 := y 0
              let y' : Fin m → ℕ := fun i => y i.succ
              have hy_eq : y = Fin.cons y0 y' := (Fin.cons_self_tail y).symm
              rw [hy_eq, hcolorEval_cons] at hy_eval
              simp only [↓reduceIte] at hy_eval
              have hy0_lt : y0 < k := hy_lt 0
              have hy0_eq : y0 = x % k := by
                have : (y0 + k * colorEval P' y' j₀) % k = x % k := by rw [hy_eval]
                rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy0_lt] at this
              have hy'_sum : colorEval P' y' j₀ = x / k := by
                have : (y0 + k * colorEval P' y' j₀) / k = x / k := by rw [hy_eval]
                rwa [Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt hy0_lt, zero_add] at this
              have hy'_eq : y' = d' := hd'_uniq y' ⟨fun i => hy_lt i.succ, fun i => hy_supp i.succ, hy'_sum⟩
              rw [hy_eq, hy0_eq, hy'_eq]
          · rintro ⟨d, ⟨hd_lt, _, hd_eval⟩, _⟩
            let d0 := d 0
            let d' : Fin m → ℕ := fun i => d i.succ
            have hd_eq : d = Fin.cons d0 d' := (Fin.cons_self_tail d).symm
            rw [hd_eq, hcolorEval_cons] at hd_eval
            simp only [↓reduceIte] at hd_eval
            have hmem' : colorEval P' d' j₀ ∈ S' j₀ := hSys'.colorEval_mem d' (fun i => hd_lt i.succ) j₀
            have : colorEval P' d' j₀ * k + d0 ∈ S j₀ := (hj0_blk _ d0 (hd_lt 0)).mpr hmem'
            rwa [Nat.mul_comm _ k, add_comm, hd_eval] at this
        · -- `j₀ ≠ j`: digit 0 must be `0`, and `k ∣ x` for all `x ∈ S j`!
          have hj_ne : j ≠ j₀ := Ne.symm hj
          constructor
          · intro hxS
            have hkx : k ∣ x := hother_dvd j hj_ne x hxS
            have hx_mul : (x / k) * k = x := Nat.div_mul_cancel hkx
            have hquot_mem : x / k ∈ S' j := (hmem_S' j (x / k)).mpr (by rwa [hx_mul])
            rcases (hSys'.color_direct_sum j (x / k)).mp hquot_mem with
              ⟨d', ⟨hd'_lt, hd'_supp, hd'_eval⟩, hd'_uniq⟩
            let d : Fin (m + 1) → ℕ := Fin.cons 0 d'
            refine ⟨d, ⟨?_, ?_, ?_⟩, ?_⟩
            · intro i; refine Fin.cases hk_pos (fun i' => hd'_lt i') i
            · intro i; refine Fin.cases (fun _ => rfl) (fun i' hne => hd'_supp i' hne) i
            · rw [hcolorEval_cons]
              simp only [hj, ↓reduceIte, zero_add, hd'_eval]
              rw [Nat.mul_comm, hx_mul]
            · intro y ⟨hy_lt, hy_supp, hy_eval⟩
              let y0 := y 0
              let y' : Fin m → ℕ := fun i => y i.succ
              have hy_eq : y = Fin.cons y0 y' := (Fin.cons_self_tail y).symm
              have hy0_zero : y0 = 0 := hy_supp 0 hj
              rw [hy_eq, hcolorEval_cons] at hy_eval
              simp only [hj, ↓reduceIte, zero_add] at hy_eval
              have hy'_sum : colorEval P' y' j = x / k := by
                have : k * colorEval P' y' j = k * (x / k) := by
                  rw [hy_eval, Nat.mul_comm k (x / k), hx_mul]
                exact Nat.eq_of_mul_eq_mul_left hk_pos this
              have hy'_eq : y' = d' := hd'_uniq y' ⟨fun i => hy_lt i.succ, fun i => hy_supp i.succ, hy'_sum⟩
              rw [hy_eq, hy0_zero, hy'_eq]
          · rintro ⟨d, ⟨hd_lt, _, hd_eval⟩, _⟩
            let d0 := d 0
            let d' : Fin m → ℕ := fun i => d i.succ
            have hd_eq : d = Fin.cons d0 d' := (Fin.cons_self_tail d).symm
            rw [hd_eq, hcolorEval_cons] at hd_eval
            simp only [hj, ↓reduceIte, zero_add] at hd_eval
            have hmem' : colorEval P' d' j ∈ S' j := hSys'.colorEval_mem d' (fun i => hd_lt i.succ) j
            have : colorEval P' d' j * k ∈ S j := (hmem_S' j _).mp hmem'
            rwa [Nat.mul_comm, hd_eval] at this

/-- Top-down Word Recovery Theorem from a Mixed-Radix Slope Tiling:
if `S : ι → Finset ℕ` directly tiles `[0, n)` (`1 ≤ n`) and every componentwise choice `b_j ∈ S_j`
satisfies the slope linearity law `D * a (∑_j b_j) = ∑_j slope(j) * b_j` (with `0 < D`, `a 0 = 0`,
and `a` monotone), then `wordOfHeights n a` is totally decomposable. -/
theorem isTotallyDecomposable_wordOfHeights_of_slope_tiling
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset ℕ} {n D : ℕ} {a : ℕ → ℕ} {slope : ι → ℕ}
    (hn : 1 ≤ n) (hD : 0 < D) (ha0 : a 0 = 0) (hmono : Monotone a)
    (hT : IsDirectTiling S n)
    (hslope : ∀ b : ι → ℕ, (∀ j : ι, b j ∈ S j) →
      D * a (∑ j : ι, b j) = ∑ j : ι, slope j * b j) :
    IsTotallyDecomposable (wordOfHeights n a) := by
  rcases exists_mixedRadixSystem n (by omega) S hT with ⟨m, P, hSys⟩
  -- Induct top-down on the number of places `m` (peeling `Fin.last` at each step)!
  have h_ind : ∀ (m : ℕ) (P : Fin m → MixedPlace ι),
      (∀ i : Fin m, 2 ≤ (P i).radix) →
      (∀ i : Fin m, (P i).placeVal = ∏ ℓ : Fin m, if ℓ.val < i.val then (P ℓ).radix else 1) →
      (∀ d : Fin m → ℕ, (∀ i : Fin m, d i < (P i).radix) → ∀ j : ι, colorEval P d j ∈ S j) →
      IsTotallyDecomposable (wordOfHeights (∏ i : Fin m, (P i).radix) a) := by
    intro m0
    induction m0 with
    | zero =>
      intro P0 _ _ _
      simpa [wordOfHeights] using IsTotallyDecomposable.base
    | succ m0 ih =>
      intro P0 hrad hval hmem
      let P_init : Fin m0 → MixedPlace ι := fun i => P0 i.castSucc
      have hrad_init : ∀ i : Fin m0, 2 ≤ (P_init i).radix := fun i => hrad i.castSucc
      have hval_init : ∀ i : Fin m0,
          (P_init i).placeVal = ∏ ℓ : Fin m0, if ℓ.val < i.val then (P_init ℓ).radix else 1 := by
        intro i
        rw [hval i.castSucc, Fin.prod_univ_castSucc]
        simp [P_init, Fin.last, Nat.not_lt.mpr (Nat.le_of_lt i.isLt)]
      have hcolor_snoc : ∀ (d₀ : Fin m0 → ℕ) (q : ℕ) (j : ι),
          colorEval P0 (Fin.snoc d₀ q) j =
            colorEval P_init d₀ j +
              (if (P0 (Fin.last m0)).color = j then q * (P0 (Fin.last m0)).placeVal else 0) := by
        intro d₀ q j
        unfold colorEval
        rw [Fin.sum_univ_castSucc]
        simp [P_init]
      have hmem_init : ∀ d₀ : Fin m0 → ℕ, (∀ i : Fin m0, d₀ i < (P_init i).radix) →
          ∀ j : ι, colorEval P_init d₀ j ∈ S j := by
        intro d₀ hd₀ j
        have hlast_pos : 0 < (P0 (Fin.last m0)).radix := by
          have := hrad (Fin.last m0); omega
        have h := hmem (Fin.snoc d₀ 0) (fun i => Fin.lastCases (by simpa using hlast_pos)
          (fun i' => by simpa using hd₀ i') i) j
        simpa [hcolor_snoc] using h
      let R : ℕ := ∏ i : Fin m0, (P_init i).radix
      let r : ℕ := (P0 (Fin.last m0)).radix
      let c : ι := (P0 (Fin.last m0)).color
      have hR1 : 1 ≤ R := Finset.one_le_prod fun i _ =>
        le_trans (by decide : 1 ≤ 2) (hrad_init i)
      have hr2 : 2 ≤ r := hrad (Fin.last m0)
      have hlast_val : (P0 (Fin.last m0)).placeVal = R := by
        rw [hval (Fin.last m0), Fin.prod_univ_castSucc]
        simp [P_init, R]
      -- Compute `D * a R = slope c * R` via digit `1` at `Fin.last m0` and `0` elsewhere!
      have haR_eq : D * a R = slope c * R := by
        let dR : Fin (m0 + 1) → ℕ := Fin.snoc (fun _ => 0) 1
        have hdR_lt : ∀ i, dR i < (P0 i).radix := fun i =>
          Fin.lastCases (by simpa [dR] using lt_of_lt_of_le one_lt_two hr2)
            (fun i' => by
              have := hrad i'.castSucc
              dsimp [dR]; rw [Fin.snoc_castSucc]; omega) i
        have hbR := hslope (colorEval P0 dR) (hmem dR hdR_lt)
        have hsumR : (∑ j : ι, colorEval P0 dR j) = R := by
          rw [sum_colorEval, Fin.sum_univ_castSucc]
          simp [dR, hlast_val]
        have hrhsR : (∑ j : ι, slope j * colorEval P0 dR j) = slope c * R := by
          have hval_j : ∀ j : ι, colorEval P0 dR j = if c = j then R else 0 := by
            intro j
            rw [hcolor_snoc]
            have hz : colorEval P_init (fun _ => 0) j = 0 := by simp [colorEval]
            rw [hz, zero_add, hlast_val, one_mul]
          simp [hval_j]
        rw [hsumR, hrhsR] at hbR
        exact hbR
      -- Prove Formula (3): `∀ q < r, ∀ i < R, a (q * R + i) = q * a R + a i`!
      have hperiod : ∀ q < r, ∀ i < R, a (q * R + i) = q * a R + a i := by
        intro q hqr i hiR
        rcases exists_mixedRadix_digits P_init hrad_init hval_init i hiR with ⟨d₀, hd₀_lt, hd₀_sum⟩
        let di : Fin (m0 + 1) → ℕ := Fin.snoc d₀ 0
        let dqi : Fin (m0 + 1) → ℕ := Fin.snoc d₀ q
        have hdi_lt : ∀ idx, di idx < (P0 idx).radix := fun idx =>
          Fin.lastCases (by dsimp [di]; rw [Fin.snoc_last]; omega)
            (fun i' => by simpa [di] using hd₀_lt i') idx
        have hdqi_lt : ∀ idx, dqi idx < (P0 idx).radix := fun idx =>
          Fin.lastCases (by simpa [dqi] using hqr)
            (fun i' => by simpa [dqi] using hd₀_lt i') idx
        have hbi := hslope (colorEval P0 di) (hmem di hdi_lt)
        have hbqi := hslope (colorEval P0 dqi) (hmem dqi hdqi_lt)
        have hsum_i : (∑ j : ι, colorEval P0 di j) = i := by
          rw [sum_colorEval, Fin.sum_univ_castSucc]
          simpa [di, P_init] using hd₀_sum
        have hsum_qi : (∑ j : ι, colorEval P0 dqi j) = q * R + i := by
          rw [sum_colorEval, Fin.sum_univ_castSucc]
          simp only [dqi, Fin.snoc_castSucc, Fin.snoc_last, hlast_val]
          change (∑ idx : Fin m0, d₀ idx * (P_init idx).placeVal) + q * R = q * R + i
          rw [hd₀_sum, add_comm]
        have hrhs_qi : (∑ j : ι, slope j * colorEval P0 dqi j) =
            (∑ j : ι, slope j * colorEval P0 di j) + q * (slope c * R) := by
          have hpt : ∀ j : ι, colorEval P0 dqi j =
              colorEval P0 di j + (if c = j then q * R else 0) := by
            intro j
            rw [hcolor_snoc d₀ q j, hcolor_snoc d₀ 0 j, hlast_val]
            simp [c]
          simp only [hpt, Nat.mul_add, Finset.sum_add_distrib]
          congr 1
          have hite : ∀ j : ι, slope j * (if c = j then q * R else 0) =
              if c = j then slope c * (q * R) else 0 := by
            intro j; split_ifs with h <;> simp [h]
          simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        rw [hsum_i] at hbi
        rw [hsum_qi, hrhs_qi, ← hbi, ← haR_eq] at hbqi
        have hD_eq : D * a (q * R + i) = D * (q * a R + a i) := by
          linarith [hbqi]
        exact Nat.eq_of_mul_eq_mul_left hD hD_eq
      have hprod_eq : (∏ i : Fin (m0 + 1), (P0 i).radix) = r * R := by
        rw [Fin.prod_univ_castSucc, Nat.mul_comm]
      rw [hprod_eq, wordOfHeights_mul_eq_blockOp hR1 hr2 ha0 hmono hperiod]
      exact IsTotallyDecomposable.block (a R - a (R - 1)) r hr2
        (ih P_init hrad_init hval_init hmem_init)
  rw [← hSys.prod_radices]
  exact h_ind m P hSys.radices_ge_two hSys.placeVal_eq hSys.colorEval_mem

end MixedRadixDeBruijn


/-! ## Section 5: Transcendental Specialization & Lemma 2 (Lower-Face Support Theorem) -/

/-- Concrete real transcendental `t = 1 + L_2 > 1`, where `L_2` is the base-2 Liouville number. -/
noncomputable def transBaseReal : ℝ :=
  1 + liouvilleNumber (2 : ℕ)

theorem liouvilleNumber_two_pos : 0 < liouvilleNumber (2 : ℕ) := by
  have hm : (1 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  rw [← LiouvilleNumber.partialSum_add_remainder hm 0]
  have hrem : 0 < LiouvilleNumber.remainder ((2 : ℕ) : ℝ) 0 :=
    LiouvilleNumber.remainder_pos hm 0
  have hpart : 0 ≤ LiouvilleNumber.partialSum ((2 : ℕ) : ℝ) 0 := by
    unfold LiouvilleNumber.partialSum
    refine Finset.sum_nonneg fun i _ => ?_
    positivity
  linarith

theorem one_lt_transBaseReal : 1 < transBaseReal := by
  unfold transBaseReal
  linarith [liouvilleNumber_two_pos]

theorem transBaseReal_pos : 0 < transBaseReal :=
  lt_trans zero_lt_one one_lt_transBaseReal

theorem transBaseComplex_ne_zero : (transBaseReal : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt transBaseReal_pos)

/-- Since `transBaseReal > 1`, no nonzero integer power of `(transBaseReal : ℂ)` equals `1`. -/
theorem transBaseComplex_zpow_ne_one {v : ℤ} (hv : v ≠ 0) :
    (transBaseReal : ℂ) ^ v ≠ 1 := by
  intro h
  have hreal : transBaseReal ^ v = 1 := by
    have hc : ((transBaseReal ^ v : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_zpow] using h
    exact Complex.ofReal_injective hc
  rcases lt_trichotomy v 0 with hlt | rfl | hgt
  · have hpos : 0 < -v := by omega
    have hgt1 : 1 < transBaseReal ^ (-v) := one_lt_zpow₀ one_lt_transBaseReal hpos
    rw [zpow_neg, hreal, inv_one] at hgt1
    exact lt_irrefl 1 hgt1
  · exact hv rfl
  · have hgt1 : 1 < transBaseReal ^ v := one_lt_zpow₀ one_lt_transBaseReal hgt
    rw [hreal] at hgt1
    exact lt_irrefl 1 hgt1

/-- `(transBaseReal : ℂ)` is transcendental over `ℤ`. -/
theorem transcendental_transBaseComplex : Transcendental ℤ (transBaseReal : ℂ) := by
  have hL : Transcendental ℤ (liouvilleNumber (2 : ℕ)) :=
    transcendental_liouvilleNumber (by decide : 2 ≤ 2)
  intro hAlg
  rcases hAlg with ⟨p, hp_ne, hp_eval⟩
  let q : Polynomial ℤ := p.comp (Polynomial.X + 1)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hback : q.comp (Polynomial.X - 1) = p := by
      dsimp [q]
      rw [Polynomial.comp_assoc]
      simp
    rw [hq0, Polynomial.zero_comp] at hback
    exact hp_ne hback.symm
  have hq_real : Polynomial.aeval (liouvilleNumber (2 : ℕ)) q = 0 := by
    apply Complex.ofReal_injective
    have hmap : ((Polynomial.aeval (liouvilleNumber (2 : ℕ)) q : ℝ) : ℂ) =
        Polynomial.aeval ((liouvilleNumber (2 : ℕ) : ℝ) : ℂ) q := by
      change Complex.ofRealHom (q.eval₂ (algebraMap ℤ ℝ) (liouvilleNumber (2 : ℕ))) =
        q.eval₂ (algebraMap ℤ ℂ) ((liouvilleNumber (2 : ℕ) : ℝ) : ℂ)
      rw [Polynomial.hom_eval₂]
      have hring : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
        RingHom.ext_int _ _
      rw [hring]
      rfl
    rw [hmap]
    dsimp [q]
    rw [Polynomial.aeval_comp]
    have harg : (Polynomial.aeval ((liouvilleNumber 2 : ℝ) : ℂ))
        (Polynomial.X + 1 : Polynomial ℤ) = (transBaseReal : ℂ) := by
      simp [transBaseReal, add_comm]
    change (Polynomial.aeval ((Polynomial.aeval ((liouvilleNumber 2 : ℝ) : ℂ))
      (Polynomial.X + 1 : Polynomial ℤ))) p = ((0 : ℝ) : ℂ)
    rw [harg, hp_eval, Complex.ofReal_zero]
  exact hL ⟨q, hq_ne, hq_real⟩

/-- Positive real `D`-th root `U = t^{1/D}` coerced to `ℂ`. -/
noncomputable def transRoot (D : ℕ) : ℂ :=
  ((transBaseReal ^ ((1 : ℝ) / (D : ℝ)) : ℝ) : ℂ)

theorem transRoot_ne_zero (D : ℕ) : transRoot D ≠ 0 := by
  unfold transRoot
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos transBaseReal_pos _))

theorem transRoot_pow (D : ℕ) (hD : 0 < D) :
    (transRoot D) ^ D = (transBaseReal : ℂ) := by
  unfold transRoot
  rw [← Complex.ofReal_pow]
  congr 1
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt transBaseReal_pos),
    one_div_mul_cancel hD_ne, Real.rpow_one]

/-- `U = t^{1/D}` (`D > 0`) is transcendental over the ring `integralClosure ℤ ℂ` of algebraic
integers in `ℂ`. -/
theorem transcendental_integralClosure_transRoot (D : ℕ) (hD : 0 < D) :
    Transcendental (integralClosure ℤ ℂ) (transRoot D) := by
  have hZ : Transcendental ℤ (transRoot D) := by
    intro hAlg
    have hpow : IsAlgebraic ℤ ((transRoot D) ^ D) := hAlg.pow D
    rw [transRoot_pow D hD] at hpow
    exact transcendental_transBaseComplex hpow
  exact hZ.integralClosure

/-- **Lemma 2 (Lower-Face Support and Direct-Sum Theorem):**
Whenever a shifted bivariate factorization `P(x, U^D) = ∏_h Q_h(x U^h)` holds over a
characteristic-zero integral domain `A` with distinct integer slopes `slope : ι → ℤ`, each `Q_h`
having constant term `1` and positive degree `deg h ≥ 1` (`(Q h).coeff (deg h) ≠ 0`), and
`a : ℕ → ℕ` monotone (`0 < D`, `1 ≤ n`):
1. Every occurring slope `slope h` is nonnegative (`0 ≤ slope h`).
2. Every coefficient of `Q h` lies in `{0, 1}`.
3. The support digit sets `S_h = (Q h).support` directly tile `[0, n)` (`IsDirectTiling S n`).
4. Every componentwise choice `b_h ∈ S_h` satisfies `D * a (∑_h b_h) = ∑_h (slope h).toNat * b_h`. -/
theorem lemma2_lower_face_support
    {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (slope : ι → ℤ) (hslope_inj : Function.Injective slope)
    (deg : ι → ℕ) (hdeg_pos : ∀ g : ι, 1 ≤ deg g)
    (Q : ι → Polynomial A)
    (hQ0 : ∀ g : ι, (Q g).coeff 0 = 1)
    (hQdeg : ∀ g : ι, (Q g).coeff (deg g) ≠ 0)
    (hQgt : ∀ g : ι, ∀ k : ℕ, deg g < k → (Q g).coeff k = 0)
    {n D B : ℕ} {a : ℕ → ℕ}
    (_hn : 1 ≤ n) (_hD : 0 < D) (hmono : Monotone a)
    (hB : ∀ g : ι, 0 ≤ slope g + (B : ℤ))
    (hmaster : ∀ i j : ℕ,
      (if i < n ∧ j = D * a i + B * i then (1 : A) else 0) =
        ∑ b ∈ (Fintype.piFinset fun g : ι => Finset.range (deg g + 1)).filter
          (fun b => (∑ g : ι, b g) = i ∧
            (∑ g : ι, (slope g + (B : ℤ)).toNat * b g) = j),
          ∏ g : ι, (Q g).coeff (b g)) :
    (∀ h : ι, 0 ≤ slope h) ∧
    (∀ (h : ι) (k : ℕ), (Q h).coeff k = 0 ∨ (Q h).coeff k = 1) ∧
    IsDirectTiling (fun g : ι => (Q g).support) n ∧
    (∀ b : ι → ℕ, (∀ g : ι, b g ∈ (Q g).support) →
      D * a (∑ g : ι, b g) = ∑ g : ι, (slope g).toNat * b g) := by
  let gShift : ι → ℕ := fun g => (slope g + (B : ℤ)).toNat
  have hgShift_cast : ∀ g : ι, (gShift g : ℤ) = slope g + (B : ℤ) := fun g =>
    Int.toNat_of_nonneg (hB g)
  let Bset : Finset (ι → ℕ) := Fintype.piFinset fun g : ι => Finset.range (deg g + 1)
  have hmem_Bset : ∀ b : ι → ℕ, b ∈ Bset ↔ ∀ g : ι, b g ≤ deg g := by
    intro b
    simp only [Bset, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  have h_edge : ∀ h : ι,
      0 ≤ slope h ∧ ∀ k : ℕ, (Q h).coeff k = 0 ∨ (Q h).coeff k = 1 := by
    intro h
    let bStar : ℕ → ι → ℕ := fun k g =>
      if slope g < slope h then deg g else if g = h then k else 0
    let Ih : ℕ := ∑ g : ι, if slope g < slope h then deg g else 0
    let Jh : ℕ := ∑ g : ι, if slope g < slope h then gShift g * deg g else 0
    have hbStar_mem : ∀ {k : ℕ}, k ≤ deg h → bStar k ∈ Bset := by
      intro k hk
      rw [hmem_Bset]
      intro g
      dsimp [bStar]
      split_ifs with hlt heq
      · exact le_rfl
      · subst heq; exact hk
      · exact Nat.zero_le _
    have hbStar_sum : ∀ k : ℕ, (∑ g : ι, bStar k g) = Ih + k := by
      intro k
      have hsplit : ∀ g : ι, bStar k g =
          (if slope g < slope h then deg g else 0) + (if g = h then k else 0) := by
        intro g
        by_cases hlt : slope g < slope h
        · have hne : g ≠ h := fun he => lt_irrefl _ (he ▸ hlt)
          simp [bStar, hlt, hne]
        · by_cases heq : g = h
          · subst heq; simp [bStar]
          · simp [bStar, hlt, heq]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp [Ih]
    have hbStar_wsum : ∀ k : ℕ, (∑ g : ι, gShift g * bStar k g) = Jh + gShift h * k := by
      intro k
      have hsplit : ∀ g : ι, gShift g * bStar k g =
          (if slope g < slope h then gShift g * deg g else 0) +
            (if g = h then gShift h * k else 0) := by
        intro g
        by_cases hlt : slope g < slope h
        · have hne : g ≠ h := fun he => lt_irrefl _ (he ▸ hlt)
          simp [bStar, hlt, hne]
        · by_cases heq : g = h
          · subst heq; simp [bStar]
          · simp [bStar, hlt, heq]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp [Jh]
    have hfilter_eq : ∀ {k : ℕ} (hk : k ≤ deg h),
        Bset.filter (fun b => (∑ g : ι, b g) = Ih + k ∧
          (∑ g : ι, gShift g * b g) = Jh + gShift h * k) = {bStar k} := by
      intro k hk
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hbB, hbsum, hbwsum⟩
        have hb_le := (hmem_Bset b).mp hbB
        have hw_term_le : ∀ g : ι,
            (slope g - slope h) * (bStar k g : ℤ) ≤ (slope g - slope h) * (b g : ℤ) := by
          intro g
          dsimp [bStar]
          split_ifs with hlt heq
          · have hneg : slope g - slope h ≤ 0 := by omega
            have hble : (b g : ℤ) ≤ (deg g : ℤ) := Nat.cast_le.mpr (hb_le g)
            exact mul_le_mul_of_nonpos_left hble hneg
          · subst heq; simp
          · have hgt : 0 ≤ slope g - slope h := by
              have hne : slope g ≠ slope h := fun he => heq (hslope_inj he)
              omega
            simpa using mul_nonneg hgt (Nat.cast_nonneg (b g))
        have hw_eq : (∑ g : ι, (slope g - slope h) * (bStar k g : ℤ)) =
            ∑ g : ι, (slope g - slope h) * (b g : ℤ) := by
          have hcalc : ∀ x : ι → ℕ,
              (∑ g : ι, (slope g - slope h) * (x g : ℤ)) =
                ((∑ g : ι, gShift g * x g : ℕ) : ℤ) -
                  (gShift h : ℤ) * ((∑ g : ι, x g : ℕ) : ℤ) := by
            intro x
            push_cast
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hgShift_cast g, hgShift_cast h]
            ring
          rw [hcalc (bStar k), hcalc b, hbStar_sum k, hbStar_wsum k, hbsum, hbwsum]
        have hterm_eq : ∀ g ∈ Finset.univ,
            (slope g - slope h) * (bStar k g : ℤ) = (slope g - slope h) * (b g : ℤ) :=
          (Finset.sum_eq_sum_iff_of_le fun g _ => hw_term_le g).mp hw_eq
        have hother_eq : ∀ g : ι, g ≠ h → b g = bStar k g := by
          intro g hne
          have hdiff_ne : slope g - slope h ≠ 0 :=
            sub_ne_zero.mpr fun he => hne (hslope_inj he)
          have heqZ : (bStar k g : ℤ) = (b g : ℤ) :=
            mul_left_cancel₀ hdiff_ne (hterm_eq g (Finset.mem_univ g))
          exact Nat.cast_injective heqZ.symm
        funext g
        by_cases hgh : g = h
        · subst hgh
          have h1 : (∑ g' : ι, b g') = ∑ g' : ι, bStar k g' := by rw [hbsum, hbStar_sum k]
          rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ g),
              ← Finset.add_sum_erase Finset.univ (bStar k) (Finset.mem_univ g)] at h1
          have herase : (∑ g' ∈ Finset.univ.erase g, b g') =
              ∑ g' ∈ Finset.univ.erase g, bStar k g' :=
            Finset.sum_congr rfl fun g' hg' => hother_eq g' (Finset.ne_of_mem_erase hg')
          rw [herase] at h1
          dsimp [bStar] at h1 ⊢
          have hnlt : ¬ slope g < slope g := lt_irrefl _
          simp only [hnlt, ↓reduceIte] at h1 ⊢
          omega
        · exact hother_eq g hgh
      · rintro rfl
        exact ⟨hbStar_mem hk, hbStar_sum k, hbStar_wsum k⟩
    let ch : A := ∏ g ∈ Finset.univ.filter (fun g : ι => slope g < slope h), (Q g).coeff (deg g)
    have hch_ne : ch ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hQdeg g
    have hprod_bStar : ∀ k : ℕ,
        (∏ g : ι, (Q g).coeff (bStar k g)) = ch * (Q h).coeff k := by
      intro k
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
      have hh_val : (Q h).coeff (bStar k h) = (Q h).coeff k := by
        dsimp [bStar]; simp
      rw [hh_val, mul_comm ((Q h).coeff k)]
      congr 1
      have hsub : Finset.univ.filter (fun g : ι => slope g < slope h) ⊆ Finset.univ.erase h := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        exact Finset.mem_erase.mpr ⟨fun he => lt_irrefl _ (he ▸ hg), Finset.mem_univ g⟩
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun g hg => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        dsimp [bStar]
        simp [hg]
      · intro g hg hnot
        have hne : g ≠ h := (Finset.mem_erase.mp hg).1
        have hnlt : ¬ slope g < slope h := by simpa using hnot
        dsimp [bStar]
        simp [hnlt, hne, hQ0 g]
    have hmaster_k : ∀ {k : ℕ} (hk : k ≤ deg h),
        (if Ih + k < n ∧ Jh + gShift h * k = D * a (Ih + k) + B * (Ih + k)
         then (1 : A) else 0) = ch * (Q h).coeff k := by
      intro k hk
      have hm := hmaster (Ih + k) (Jh + gShift h * k)
      change (if Ih + k < n ∧ Jh + gShift h * k = D * a (Ih + k) + B * (Ih + k)
        then (1 : A) else 0) =
        ∑ b ∈ Bset.filter (fun b => (∑ g : ι, b g) = Ih + k ∧
          (∑ g : ι, gShift g * b g) = Jh + gShift h * k),
          ∏ g : ι, (Q g).coeff (b g) at hm
      rw [hfilter_eq hk, Finset.sum_singleton, hprod_bStar k] at hm
      exact hm
    have hm0 := hmaster_k (Nat.zero_le (deg h))
    rw [hQ0 h, mul_one, add_zero, mul_zero, add_zero] at hm0
    have hcond0 : Ih < n ∧ Jh = D * a Ih + B * Ih := by
      split_ifs at hm0 with hc
      · exact hc
      · exact False.elim (hch_ne hm0.symm)
    have hch_one : ch = 1 := by
      simp only [hcond0, and_self, ↓reduceIte] at hm0
      exact hm0.symm
    have hcoeff_01 : ∀ k : ℕ, (Q h).coeff k = 0 ∨ (Q h).coeff k = 1 := by
      intro k
      by_cases hk : k ≤ deg h
      · have hmk := hmaster_k hk
        rw [hch_one, one_mul] at hmk
        split_ifs at hmk
        · exact Or.inr hmk.symm
        · exact Or.inl hmk.symm
      · exact Or.inl (hQgt h k (by omega))
    have hmd := hmaster_k (le_refl (deg h))
    rw [hch_one, one_mul] at hmd
    have hcond_d : Ih + deg h < n ∧
        Jh + gShift h * deg h = D * a (Ih + deg h) + B * (Ih + deg h) := by
      split_ifs at hmd with hc
      · exact hc
      · exact False.elim (hQdeg h hmd.symm)
    have hsl_nonneg : 0 ≤ slope h := by
      have heqZ : (Jh : ℤ) + (gShift h : ℤ) * (deg h : ℤ) =
          (D : ℤ) * (a (Ih + deg h) : ℤ) + (B : ℤ) * ((Ih : ℤ) + (deg h : ℤ)) := by
        exact_mod_cast hcond_d.2
      have hJ0Z : (Jh : ℤ) = (D : ℤ) * (a Ih : ℤ) + (B : ℤ) * (Ih : ℤ) := by
        exact_mod_cast hcond0.2
      rw [hJ0Z, hgShift_cast h] at heqZ
      have hdiff : slope h * (deg h : ℤ) =
          (D : ℤ) * ((a (Ih + deg h) : ℤ) - (a Ih : ℤ)) := by
        linarith
      have hmono_le : (a Ih : ℤ) ≤ (a (Ih + deg h) : ℤ) :=
        Nat.cast_le.mpr (hmono (Nat.le_add_right Ih (deg h)))
      have hrhs_nn : 0 ≤ (D : ℤ) * ((a (Ih + deg h) : ℤ) - (a Ih : ℤ)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hmono_le)
      rw [← hdiff] at hrhs_nn
      have hdegZ_pos : (0 : ℤ) < (deg h : ℤ) := by
        have := hdeg_pos h; positivity
      exact nonneg_of_mul_nonneg_left hrhs_nn hdegZ_pos
    exact ⟨hsl_nonneg, hcoeff_01⟩
  have hslope_nn : ∀ h : ι, 0 ≤ slope h := fun h => (h_edge h).1
  have hcoeff_01 : ∀ (h : ι) (k : ℕ), (Q h).coeff k = 0 ∨ (Q h).coeff k = 1 :=
    fun h k => (h_edge h).2 k
  let S : ι → Finset ℕ := fun g => (Q g).support
  let Sset : Finset (ι → ℕ) := Fintype.piFinset S
  have hS_sub_range : ∀ g : ι, S g ⊆ Finset.range (deg g + 1) := by
    intro g k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hnot
    exact (Polynomial.mem_support_iff.mp hk) (hQgt g k (by omega))
  have hSset_sub : Sset ⊆ Bset := Fintype.piFinset_subset _ _ hS_sub_range
  have hprod_indicator : ∀ b ∈ Bset,
      (∏ g : ι, (Q g).coeff (b g)) = if b ∈ Sset then (1 : A) else 0 := by
    intro b _
    by_cases hbS : b ∈ Sset
    · simp only [hbS, ↓reduceIte]
      refine Finset.prod_eq_one fun g _ => ?_
      have hbg : b g ∈ S g := (Fintype.mem_piFinset.mp hbS) g
      have hne : (Q g).coeff (b g) ≠ 0 := Polynomial.mem_support_iff.mp hbg
      rcases hcoeff_01 g (b g) with h0 | h1
      · exact False.elim (hne h0)
      · exact h1
    · simp only [hbS, ↓reduceIte]
      simp only [Sset, Fintype.mem_piFinset, not_forall] at hbS
      rcases hbS with ⟨g, hg_not⟩
      have hz : (Q g).coeff (b g) = 0 := by
        simpa [S, Polynomial.mem_support_iff] using hg_not
      exact Finset.prod_eq_zero (Finset.mem_univ g) hz
  have hcard_master : ∀ i j : ℕ,
      (Sset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j)).card =
        if i < n ∧ j = D * a i + B * i then 1 else 0 := by
    intro i j
    have hm := hmaster i j
    change (if i < n ∧ j = D * a i + B * i then (1 : A) else 0) =
      ∑ b ∈ Bset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j),
        ∏ g : ι, (Q g).coeff (b g) at hm
    have hsum_eq :
        (∑ b ∈ Bset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j),
          ∏ g : ι, (Q g).coeff (b g)) =
        ((Sset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j)).card : A) := by
      have hcongr :
          (∑ b ∈ Bset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j),
            ∏ g : ι, (Q g).coeff (b g)) =
          ∑ b ∈ Bset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j),
            if b ∈ Sset then (1 : A) else 0 :=
        Finset.sum_congr rfl fun b hb => hprod_indicator b (Finset.mem_filter.mp hb).1
      rw [hcongr, ← Finset.sum_filter]
      have hfilt_eq :
          (Bset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j)).filter
            (fun b => b ∈ Sset) =
          Sset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j) := by
        ext b
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨_, hcond⟩, hbS⟩ => ⟨hbS, hcond⟩,
          fun ⟨hbS, hcond⟩ => ⟨⟨hSset_sub hbS, hcond⟩, hbS⟩⟩
      rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq] at hm
    apply Nat.cast_injective (R := A)
    rw [← hm]
    split_ifs <;> simp
  have hb_props : ∀ b : ι → ℕ, (∀ g : ι, b g ∈ S g) →
      (∑ g : ι, b g) < n ∧
      (∑ g : ι, gShift g * b g) = D * a (∑ g : ι, b g) + B * (∑ g : ι, b g) := by
    intro b hb
    have hbS : b ∈ Sset := Fintype.mem_piFinset.mpr hb
    let i0 := ∑ g : ι, b g
    let j0 := ∑ g : ι, gShift g * b g
    have hmem_f : b ∈ Sset.filter
        (fun b' => (∑ g : ι, b' g) = i0 ∧ (∑ g : ι, gShift g * b' g) = j0) :=
      Finset.mem_filter.mpr ⟨hbS, rfl, rfl⟩
    have hpos : 0 < (Sset.filter
        (fun b' => (∑ g : ι, b' g) = i0 ∧ (∑ g : ι, gShift g * b' g) = j0)).card :=
      Finset.card_pos.mpr ⟨b, hmem_f⟩
    rw [hcard_master i0 j0] at hpos
    split_ifs at hpos with hc
    · exact hc
    · exact False.elim (lt_irrefl 0 hpos)
  have hslope_law : ∀ b : ι → ℕ, (∀ g : ι, b g ∈ S g) →
      D * a (∑ g : ι, b g) = ∑ g : ι, (slope g).toNat * b g := by
    intro b hb
    have hj := (hb_props b hb).2
    have hgShift_split : ∀ g : ι, gShift g = (slope g).toNat + B := by
      intro g
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [hgShift_cast g, Int.toNat_of_nonneg (hslope_nn g)]
    have hlhs : (∑ g : ι, gShift g * b g) =
        (∑ g : ι, (slope g).toNat * b g) + B * (∑ g : ι, b g) := by
      simp_rw [hgShift_split, Nat.add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    omega
  have hTiling : IsDirectTiling S n := by
    refine ⟨?_, ?_, ?_⟩
    · intro g
      rw [Polynomial.mem_support_iff, hQ0 g]
      exact one_ne_zero
    · intro b hb
      exact (hb_props b hb).1
    · intro m hm
      have hcard1 := hcard_master m (D * a m + B * m)
      simp only [hm, true_and, ↓reduceIte] at hcard1
      have hfilt_simp :
          Sset.filter (fun b => (∑ g : ι, b g) = m ∧
            (∑ g : ι, gShift g * b g) = D * a m + B * m) =
          Sset.filter (fun b => (∑ g : ι, b g) = m) := by
        ext b
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hbS, h1, _⟩ => ⟨hbS, h1⟩, fun ⟨hbS, h1⟩ => ⟨hbS, h1, ?_⟩⟩
        have hj := (hb_props b (Fintype.mem_piFinset.mp hbS)).2
        rwa [h1] at hj
      rw [hfilt_simp] at hcard1
      rcases Finset.card_eq_one.mp hcard1 with ⟨b0, hb0_eq⟩
      have hb0_mem : b0 ∈ Sset.filter (fun b => (∑ g : ι, b g) = m) := by
        rw [hb0_eq]; exact Finset.mem_singleton_self b0
      rcases Finset.mem_filter.mp hb0_mem with ⟨hb0S, hb0_sum⟩
      refine ⟨b0, ⟨Fintype.mem_piFinset.mp hb0S, hb0_sum⟩, ?_⟩
      intro b' ⟨hb'S, hb'_sum⟩
      have hb'_mem : b' ∈ Sset.filter (fun b => (∑ g : ι, b g) = m) :=
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hb'S, hb'_sum⟩
      rw [hb0_eq, Finset.mem_singleton] at hb'_mem
      exact hb'_mem
  exact ⟨hslope_nn, hcoeff_01, hTiling, hslope_law⟩

/-! ### Transcendental Specialization Factorization (Identity (1)) -/

theorem monic_list_prod_X_sub_C (L : List ℂ) :
    ((L.map fun r => Polynomial.X - Polynomial.C r).prod).Monic := by
  induction L with
  | nil => exact Polynomial.monic_one
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Polynomial.monic_X_sub_C r).mul ih

theorem natDegree_list_prod_X_sub_C (L : List ℂ) :
    ((L.map fun r => Polynomial.X - Polynomial.C r).prod).natDegree = L.length := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul (monic_list_prod_X_sub_C rs),
      Polynomial.natDegree_X_sub_C, ih]
    omega

theorem list_prod_map_eq_fin_prod {M : Type*} [CommMonoid M] (L : List ℂ) (f : ℂ → M) :
    (L.map f).prod = ∏ idx : Fin L.length, f (L.get idx) := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ fun idx : Fin (rs.length + 1) => f ((r :: rs).get idx)).symm

theorem prod_one_sub_C_mul_X_props {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (c : α → R) :
    (∏ idx ∈ s, (1 - Polynomial.C (c idx) * Polynomial.X)).coeff 0 = 1 ∧
    (∀ k : ℕ, s.card < k →
      (∏ idx ∈ s, (1 - Polynomial.C (c idx) * Polynomial.X)).coeff k = 0) ∧
    (∏ idx ∈ s, (1 - Polynomial.C (c idx) * Polynomial.X)).coeff s.card =
      ∏ idx ∈ s, (- c idx) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk => ?_, by simp⟩
    have hk_ne : k ≠ 0 := by omega
    simp [Polynomial.coeff_one, hk_ne]
  | @insert a s has ih =>
    rcases ih with ⟨h0, hgt, htop⟩
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has]
    let P : Polynomial R := ∏ idx ∈ s, (1 - Polynomial.C (c idx) * Polynomial.X)
    have hmul_eq : (1 - Polynomial.C (c a) * Polynomial.X) * P =
        P - Polynomial.C (c a) * (Polynomial.X * P) := by ring
    change ((1 - Polynomial.C (c a) * Polynomial.X) * P).coeff 0 = 1 ∧
      (∀ k : ℕ, s.card + 1 < k → ((1 - Polynomial.C (c a) * Polynomial.X) * P).coeff k = 0) ∧
      ((1 - Polynomial.C (c a) * Polynomial.X) * P).coeff (s.card + 1) =
        (- c a) * ∏ idx ∈ s, (- c idx)
    rw [hmul_eq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        mul_zero, sub_zero]
      exact h0
    · intro k hk
      rcases k with _ | k'
      · omega
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        dsimp [P]
        rw [hgt (k' + 1) (by omega), hgt k' (by omega)]
        simp
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      dsimp [P]
      rw [hgt (s.card + 1) (by omega), htop]
      ring

theorem prod_C_mul_X_pow {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → R) (e : ι → ℕ) :
    (∏ g ∈ s, (Polynomial.C (c g) * Polynomial.X ^ (e g))) =
      Polynomial.C (∏ g ∈ s, c g) * Polynomial.X ^ (∑ g ∈ s, e g) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.sum_insert has, ih,
      map_mul, pow_add]
    ring

/-- If every complex root `s` of `P(s, transBaseReal) = 0` is multiplicatively dependent with
`transBaseReal`, then the lower-face polynomials `Q_h` at `U = transBaseReal^{1/D}` yield a
direct slope tiling of `[0, n)` satisfying `D * a (∑ b_g) = ∑ g.toNat * b_g`. -/
theorem exists_slope_tiling_of_dependent_roots {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a)
    (hdep : ∀ s : ℂ,
      (∑ i ∈ Finset.range n, s ^ i * (transBaseReal : ℂ) ^ (a i)) = 0 →
      ¬ MultiplicativelyIndependent s (transBaseReal : ℂ)) :
    ∃ (H : Finset ℤ) (S : {g : ℤ // g ∈ H} → Finset ℕ) (D : ℕ),
      0 < D ∧ IsDirectTiling S n ∧
        (∀ b : {g : ℤ // g ∈ H} → ℕ, (∀ g : {g : ℤ // g ∈ H}, b g ∈ S g) →
          D * a (∑ g : {g : ℤ // g ∈ H}, b g) =
            ∑ g : {g : ℤ // g ∈ H}, g.val.toNat * b g) := by
  let t : ℂ := (transBaseReal : ℂ)
  have ht_ne : t ≠ 0 := transBaseComplex_ne_zero
  let Rt : Polynomial ℂ :=
    ∑ i ∈ Finset.range n, Polynomial.C (t ^ (a i)) * Polynomial.X ^ (n - 1 - i)
  have hRt_gt : ∀ k : ℕ, n - 1 < k → Rt.coeff k = 0 := by
    intro k hk
    dsimp [Rt]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ n - 1 - i := by omega
    simp [hne]
  have hRt_top : Rt.coeff (n - 1) = 1 := by
    dsimp [Rt]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range n,
        (Polynomial.C (t ^ (a i)) * Polynomial.X ^ (n - 1 - i)).coeff (n - 1) =
          if i = 0 then 1 else 0 := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi0 : i = 0
      · subst hi0; simp [ha0]
      · have hne : n - 1 ≠ n - 1 - i := by omega
        simp [hi0, hne]
    rw [Finset.sum_congr rfl hterm]
    have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    simp [h0_mem]
  have hRt_deg : Rt.natDegree = n - 1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hRt_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hRt_top]; exact one_ne_zero)
  have hRt_lead : Rt.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hRt_deg, hRt_top]
  rcases Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits Rt) with ⟨M, hM⟩
  rw [hRt_lead, map_one, one_mul] at hM
  rcases Quotient.exists_rep M with ⟨L, rfl⟩
  have hRt_prod_list : Rt = (L.map fun r => Polynomial.X - Polynomial.C r).prod := hM
  have hL_len : L.length = n - 1 := by
    rw [← natDegree_list_prod_X_sub_C L, ← hRt_prod_list, hRt_deg]
  let d : ℕ := L.length
  let ρ : Fin d → ℂ := L.get
  have hRt_prod : Rt = ∏ idx : Fin d, (Polynomial.X - Polynomial.C (ρ idx)) := by
    rw [hRt_prod_list, list_prod_map_eq_fin_prod]
  let Pt : Polynomial ℂ :=
    ∑ i ∈ Finset.range n, Polynomial.C (t ^ (a i)) * Polynomial.X ^ i
  have hPt_prod : Pt = ∏ idx : Fin d, (1 - Polynomial.C (ρ idx) * Polynomial.X) := by
    apply Polynomial.funext
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [Polynomial.eval_finsetSum, Polynomial.eval_prod]
      have hlhs : (∑ i ∈ Finset.range n,
          (Polynomial.C (t ^ (a i)) * Polynomial.X ^ i).eval 0) = 1 := by
        have hterm : ∀ i ∈ Finset.range n,
            (Polynomial.C (t ^ (a i)) * Polynomial.X ^ i).eval 0 = if i = 0 then 1 else 0 := by
          intro i _
          by_cases hi0 : i = 0
          · subst hi0; simp [ha0]
          · simp [hi0, zero_pow hi0]
        rw [Finset.sum_congr rfl hterm]
        have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        simp [h0_mem]
      rw [hlhs]
      symm
      refine Finset.prod_eq_one fun idx _ => ?_
      simp
    · have hlhs : Pt.eval x = x ^ (n - 1) * Rt.eval x⁻¹ := by
        dsimp [Pt, Rt]
        rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hsplit_pow : x ^ (n - 1) = x ^ (n - 1 - i) * x ^ i := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ n - 1)]
        have hxpow : x ^ (n - 1) * (x⁻¹) ^ (n - 1 - i) = x ^ i := by
          calc
            x ^ (n - 1) * (x⁻¹) ^ (n - 1 - i)
                = x ^ i * (x ^ (n - 1 - i) * (x⁻¹) ^ (n - 1 - i)) := by
                  rw [hsplit_pow]; ring
            _ = x ^ i * (x * x⁻¹) ^ (n - 1 - i) := by rw [← mul_pow]
            _ = x ^ i := by simp [mul_inv_cancel₀ hx]
        calc
          t ^ (a i) * x ^ i = t ^ (a i) * (x ^ (n - 1) * (x⁻¹) ^ (n - 1 - i)) := by rw [hxpow]
          _ = x ^ (n - 1) * (t ^ (a i) * (x⁻¹) ^ (n - 1 - i)) := by ring
      rw [hlhs, ← hL_len, hRt_prod, Polynomial.eval_prod, Polynomial.eval_prod]
      have hx_prod : x ^ d = ∏ _idx : Fin d, x := by simp
      rw [hx_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun idx _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_mul]
      rw [mul_sub, mul_inv_cancel₀ hx]
      ring
  have hRt_eval_zero : Rt.eval 0 = t ^ (a (n - 1)) := by
    dsimp [Rt]
    rw [Polynomial.eval_finsetSum]
    have hterm : ∀ i ∈ Finset.range n,
        (Polynomial.C (t ^ (a i)) * Polynomial.X ^ (n - 1 - i)).eval 0 =
          if i = n - 1 then t ^ (a (n - 1)) else 0 := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      by_cases hin : i = n - 1
      · subst hin; simp
      · have hsub_ne : n - 1 - i ≠ 0 := by omega
        simp [hin, zero_pow hsub_ne]
    rw [Finset.sum_congr rfl hterm]
    have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    simp [hmem]
  have hρ_ne : ∀ idx : Fin d, ρ idx ≠ 0 := by
    intro idx hzero
    have hev0 : Rt.eval (ρ idx) = 0 := by
      rw [hRt_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ idx) (by simp)
    rw [hzero, hRt_eval_zero] at hev0
    exact pow_ne_zero (a (n - 1)) ht_ne hev0
  have hρ_inv_root : ∀ idx : Fin d,
      (∑ i ∈ Finset.range n, ((ρ idx)⁻¹) ^ i * t ^ (a i)) = 0 := by
    intro idx
    have hev : Pt.eval ((ρ idx)⁻¹) =
        ∑ i ∈ Finset.range n, ((ρ idx)⁻¹) ^ i * t ^ (a i) := by
      dsimp [Pt]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    rw [← hev, hPt_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ idx) (by simp [mul_inv_cancel₀ (hρ_ne idx)])
  have hρ_rel : ∀ idx : Fin d, ∃ m : ℕ, 0 < m ∧ ∃ k : ℤ, (ρ idx) ^ m = t ^ k := by
    intro idx
    have hs_ne : (ρ idx)⁻¹ ≠ 0 := inv_ne_zero (hρ_ne idx)
    have hnot_ind := hdep ((ρ idx)⁻¹) (hρ_inv_root idx)
    have hex_rel : ∃ u v : ℤ, ((ρ idx)⁻¹) ^ u * t ^ v = 1 ∧ ¬ (u = 0 ∧ v = 0) := by
      by_contra hno
      apply hnot_ind
      refine ⟨hs_ne, ht_ne, fun u v huv => ?_⟩
      by_contra hnz
      exact hno ⟨u, v, huv, hnz⟩
    rcases hex_rel with ⟨u, v, huv, hnot0⟩
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hv_ne : v ≠ 0 := fun hv0 => hnot0 ⟨hu0, hv0⟩
      rw [hu0, zpow_zero, one_mul] at huv
      exact transBaseComplex_zpow_ne_one hv_ne huv
    rw [inv_zpow] at huv
    rcases lt_trichotomy u 0 with hlt | hzero | hgt
    · refine ⟨u.natAbs, Int.natAbs_pos.mpr hu_ne, -v, ?_⟩
      have hu_eq : ((u.natAbs : ℕ) : ℤ) = -u := by omega
      have h1 : (ρ idx) ^ (u.natAbs) * t ^ v = 1 := by
        rw [← zpow_natCast (ρ idx), hu_eq, zpow_neg]
        exact huv
      calc
        (ρ idx) ^ u.natAbs = (ρ idx) ^ u.natAbs * t ^ v * (t ^ v)⁻¹ := by
          simp [zpow_ne_zero v ht_ne]
        _ = (t ^ v)⁻¹ := by rw [h1, one_mul]
        _ = t ^ (-v) := (zpow_neg t v).symm
    · exact False.elim (hu_ne hzero)
    · refine ⟨u.natAbs, Int.natAbs_pos.mpr hu_ne, v, ?_⟩
      have hu_eq : ((u.natAbs : ℕ) : ℤ) = u := by omega
      have h1 : ((ρ idx) ^ u.natAbs)⁻¹ * t ^ v = 1 := by
        rw [← zpow_natCast (ρ idx), hu_eq] at *
        exact huv
      calc
        (ρ idx) ^ u.natAbs = (ρ idx) ^ u.natAbs * (((ρ idx) ^ u.natAbs)⁻¹ * t ^ v) := by
          rw [h1, mul_one]
        _ = t ^ v := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hρ_ne idx)), one_mul]
  let m : Fin d → ℕ := fun idx => Classical.choose (hρ_rel idx)
  have hm_pos : ∀ idx : Fin d, 0 < m idx := fun idx => (Classical.choose_spec (hρ_rel idx)).1
  let k : Fin d → ℤ := fun idx => Classical.choose (Classical.choose_spec (hρ_rel idx)).2
  have hρ_pow : ∀ idx : Fin d, (ρ idx) ^ (m idx) = t ^ (k idx) :=
    fun idx => Classical.choose_spec (Classical.choose_spec (hρ_rel idx)).2
  let D : ℕ := ∏ idx : Fin d, m idx
  have hD_pos : 0 < D := Finset.prod_pos fun idx _ => hm_pos idx
  let U : ℂ := transRoot D
  have hU_ne : U ≠ 0 := transRoot_ne_zero D
  have hU_pow : U ^ D = t := transRoot_pow D hD_pos
  have hU_trans : Transcendental (integralClosure ℤ ℂ) U :=
    transcendental_integralClosure_transRoot D hD_pos
  let h : Fin d → ℤ := fun idx => ((D / m idx : ℕ) : ℤ) * k idx
  let ξC : Fin d → ℂ := fun idx => ρ idx * (U ^ (h idx))⁻¹
  have hm_dvd_D : ∀ idx : Fin d, m idx ∣ D :=
    fun idx => Finset.dvd_prod_of_mem m (Finset.mem_univ idx)
  have hξC_pow : ∀ idx : Fin d, (ξC idx) ^ (m idx) = 1 := by
    intro idx
    dsimp [ξC]
    rw [mul_pow, hρ_pow idx, inv_pow, ← zpow_natCast (U ^ (h idx)), ← zpow_mul]
    have hexp : h idx * ((m idx : ℕ) : ℤ) = (D : ℤ) * k idx := by
      dsimp [h]
      have hmul : (D / m idx) * m idx = D := Nat.div_mul_cancel (hm_dvd_D idx)
      calc
        ((D / m idx : ℕ) : ℤ) * k idx * ((m idx : ℕ) : ℤ)
            = (((D / m idx) * m idx : ℕ) : ℤ) * k idx := by push_cast; ring
        _ = (D : ℤ) * k idx := by rw [hmul]
    rw [hexp, zpow_mul, zpow_natCast, hU_pow]
    exact mul_inv_cancel₀ (zpow_ne_zero _ ht_ne)
  have hξC_ne : ∀ idx : Fin d, ξC idx ≠ 0 := by
    intro idx hz
    have h1 := hξC_pow idx
    rw [hz, zero_pow (Nat.ne_of_gt (hm_pos idx))] at h1
    exact zero_ne_one h1
  have hρ_eq : ∀ idx : Fin d, ρ idx = ξC idx * U ^ (h idx) := by
    intro idx
    dsimp [ξC]
    rw [mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hU_ne), mul_one]
  have hξ_int : ∀ idx : Fin d, ξC idx ∈ integralClosure ℤ ℂ := by
    intro idx
    rw [mem_integralClosure_iff]
    refine ⟨Polynomial.X ^ (m idx) - 1,
      Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt (hm_pos idx)), ?_⟩
    simp [hξC_pow idx]
  let Aring := integralClosure ℤ ℂ
  let ξ : Fin d → Aring := fun idx => ⟨ξC idx, hξ_int idx⟩
  have hξ_ne : ∀ idx : Fin d, ξ idx ≠ 0 := by
    intro idx hz
    exact hξC_ne idx (congrArg Subtype.val hz)
  let H : Finset ℤ := Finset.univ.image h
  let ι := {g : ℤ // g ∈ H}
  let slope : ι → ℤ := Subtype.val
  let F : ι → Finset (Fin d) := fun g => Finset.univ.filter (fun idx => h idx = g.val)
  let deg : ι → ℕ := fun g => (F g).card
  have hdeg_pos : ∀ g : ι, 1 ≤ deg g := by
    intro g
    rcases Finset.mem_image.mp g.2 with ⟨idx, _, hidx⟩
    exact Finset.card_pos.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩⟩
  let Q : ι → Polynomial Aring :=
    fun g => ∏ idx ∈ F g, (1 - Polynomial.C (ξ idx) * Polynomial.X)
  have hQ0 : ∀ g : ι, (Q g).coeff 0 = 1 :=
    fun g => (prod_one_sub_C_mul_X_props (F g) ξ).1
  have hQgt : ∀ g : ι, ∀ k : ℕ, deg g < k → (Q g).coeff k = 0 :=
    fun g => (prod_one_sub_C_mul_X_props (F g) ξ).2.1
  have hQdeg : ∀ g : ι, (Q g).coeff (deg g) ≠ 0 := by
    intro g
    rw [(prod_one_sub_C_mul_X_props (F g) ξ).2.2]
    exact Finset.prod_ne_zero_iff.mpr fun idx _ => neg_ne_zero.mpr (hξ_ne idx)
  let B : ℕ := ∑ g : ι, (slope g).natAbs
  have hB : ∀ g : ι, 0 ≤ slope g + (B : ℤ) := by
    intro g
    have hle_B : (slope g).natAbs ≤ B :=
      Finset.single_le_sum (f := fun g' : ι => (slope g').natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    have hleZ : ((slope g).natAbs : ℤ) ≤ (B : ℤ) := Nat.cast_le.mpr hle_B
    have habs : -((slope g).natAbs : ℤ) ≤ slope g := by omega
    linarith
  let gShift : ι → ℕ := fun g => (slope g + (B : ℤ)).toNat
  have hgShift_cast : ∀ g : ι, (gShift g : ℤ) = slope g + (B : ℤ) :=
    fun g => Int.toNat_of_nonneg (hB g)
  let Plhs : Polynomial ℂ :=
    ∑ i ∈ Finset.range n, Polynomial.C (U ^ (D * a i + B * i)) * Polynomial.X ^ i
  let QC : ι → Polynomial ℂ := fun g =>
    ∑ b ∈ Finset.range (deg g + 1),
      Polynomial.C ((((Q g).coeff b : Aring) : ℂ) * U ^ (gShift g * b)) * Polynomial.X ^ b
  have hPlhs_eq_prod : Plhs = ∏ g : ι, QC g := by
    apply Polynomial.funext
    intro x
    have hlhs_ev : Plhs.eval x = Pt.eval (U ^ B * x) := by
      dsimp [Plhs, Pt]
      rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [pow_add, pow_mul U D, pow_mul U B, hU_pow, mul_pow]
      ring
    have hQC_ev : ∀ g : ι, (QC g).eval x =
        ∏ idx ∈ F g, (1 - ρ idx * (U ^ B * x)) := by
      intro g
      dsimp [QC]
      rw [Polynomial.eval_finsetSum]
      have hmap_ev : (((Q g).map (algebraMap Aring ℂ)).eval (U ^ (gShift g) * x)) =
          ∑ b ∈ Finset.range (deg g + 1),
            ((((Q g).coeff b : Aring) : ℂ) * U ^ (gShift g * b)) * x ^ b := by
        rw [Polynomial.eval_eq_sum_range' (n := deg g + 1)]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Polynomial.coeff_map, mul_pow]
          change (((Q g).coeff b : Aring) : ℂ) * ((U ^ gShift g) ^ b * x ^ b) = _
          rw [← pow_mul]
          ring
        · rw [Nat.lt_succ_iff]
          exact le_trans Polynomial.natDegree_map_le
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hQgt g))
      have hsum_simp :
          (∑ b ∈ Finset.range (deg g + 1),
            (Polynomial.C ((((Q g).coeff b : Aring) : ℂ) * U ^ (gShift g * b)) *
              Polynomial.X ^ b).eval x) =
          ∑ b ∈ Finset.range (deg g + 1),
            ((((Q g).coeff b : Aring) : ℂ) * U ^ (gShift g * b)) * x ^ b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp
      rw [hsum_simp, ← hmap_ev]
      dsimp [Q]
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun idx hidx => ?_
      have hh_eq : h idx = slope g := (Finset.mem_filter.mp hidx).2
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hU_shift : U ^ (gShift g) = U ^ (h idx) * U ^ B := by
        rw [← zpow_natCast U (gShift g), ← zpow_natCast U B, hgShift_cast g, hh_eq,
          zpow_add₀ hU_ne]
      rw [hρ_eq idx, hU_shift]
      change 1 - ξC idx * (U ^ (h idx) * U ^ B * x) = 1 - ξC idx * U ^ (h idx) * (U ^ B * x)
      ring
    rw [hlhs_ev, hPt_prod, Polynomial.eval_prod, Polynomial.eval_prod]
    simp_rw [hQC_ev]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    have hattach : (∏ g : ι, ∏ idx ∈ F g, (1 - ρ idx * (U ^ B * x))) =
        ∏ g ∈ H, ∏ idx ∈ Finset.univ.filter (fun idx => h idx = g),
          (1 - ρ idx * (U ^ B * x)) := by
      simpa [ι, F] using (Finset.prod_coe_sort H
        (fun g => ∏ idx ∈ Finset.univ.filter (fun idx => h idx = g),
          (1 - ρ idx * (U ^ B * x))))
    rw [hattach]
    symm
    exact Finset.prod_fiberwise_of_maps_to
      (fun idx _ => Finset.mem_image_of_mem h (Finset.mem_univ idx)) _
  let Bset : Finset (ι → ℕ) := Fintype.piFinset fun g : ι => Finset.range (deg g + 1)
  have hprod_expand : (∏ g : ι, QC g) =
      ∑ b ∈ Bset,
        Polynomial.C ((((∏ g : ι, (Q g).coeff (b g) : Aring) : ℂ) *
          U ^ (∑ g : ι, gShift g * b g))) * Polynomial.X ^ (∑ g : ι, b g) := by
    dsimp [QC]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [prod_C_mul_X_pow]
    congr 2
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    push_cast
    rfl
  have hmaster : ∀ i j : ℕ,
      (if i < n ∧ j = D * a i + B * i then (1 : Aring) else 0) =
        ∑ b ∈ Bset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j),
          ∏ g : ι, (Q g).coeff (b g) := by
    intro i j
    let Li : Polynomial Aring :=
      if i < n then Polynomial.X ^ (D * a i + B * i) else 0
    let Ri : Polynomial Aring :=
      ∑ b ∈ Bset.filter (fun b => (∑ g : ι, b g) = i),
        Polynomial.C (∏ g : ι, (Q g).coeff (b g)) *
          Polynomial.X ^ (∑ g : ι, gShift g * b g)
    have hLi_eval : Polynomial.aeval U Li = Plhs.coeff i := by
      have h1 : Polynomial.aeval U Li = if i < n then U ^ (D * a i + B * i) else 0 := by
        dsimp [Li]
        split_ifs <;> simp
      have h2 : Plhs.coeff i = if i < n then U ^ (D * a i + B * i) else 0 := by
        dsimp [Plhs]
        rw [Polynomial.finsetSum_coeff]
        have hterm : ∀ i' ∈ Finset.range n,
            (Polynomial.C (U ^ (D * a i' + B * i')) * Polynomial.X ^ i').coeff i =
              if i' = i then U ^ (D * a i + B * i) else 0 := by
          intro i' _
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases heq : i' = i
          · subst heq; simp
          · have hne : i ≠ i' := Ne.symm heq
            simp [heq, hne]
        rw [Finset.sum_congr rfl hterm]
        by_cases hi : i < n
        · simp [hi]
        · simp [hi]
      rw [h1, h2]
    have hRi_eval : Polynomial.aeval U Ri = (∏ g : ι, QC g).coeff i := by
      dsimp [Ri]
      rw [hprod_expand, Polynomial.finsetSum_coeff, map_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Bset (fun b => (∑ g : ι, b g) = i)]
      have hnot_zero :
          (∑ b ∈ Bset.filter (fun b => ¬ (∑ g : ι, b g) = i),
            (Polynomial.C ((((∏ g : ι, (Q g).coeff (b g) : Aring) : ℂ) *
              U ^ (∑ g : ι, gShift g * b g))) *
              Polynomial.X ^ (∑ g : ι, b g)).coeff i) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : (∑ g : ι, b g) ≠ i := (Finset.mem_filter.mp hb).2
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm hne]
      rw [hnot_zero, add_zero]
      refine Finset.sum_congr rfl fun b hb => ?_
      have heq : (∑ g : ι, b g) = i := (Finset.mem_filter.mp hb).2
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp only [heq, ↓reduceIte, mul_one, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    have hLi_eq_Ri : Li = Ri := by
      by_contra hne
      have hsub_ne : Li - Ri ≠ 0 := sub_ne_zero.mpr hne
      have hev0 : Polynomial.aeval U (Li - Ri) = 0 := by
        rw [map_sub, hLi_eval, hRi_eval, hPlhs_eq_prod, sub_self]
      exact hU_trans ⟨Li - Ri, hsub_ne, hev0⟩
    have hcoeff_j := congrArg (fun p : Polynomial Aring => p.coeff j) hLi_eq_Ri
    have hLi_j : Li.coeff j = if i < n ∧ j = D * a i + B * i then (1 : Aring) else 0 := by
      dsimp [Li]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte, true_and, Polynomial.coeff_X_pow]
      · simp [hi]
    have hRi_j : Ri.coeff j =
        ∑ b ∈ Bset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j),
          ∏ g : ι, (Q g).coeff (b g) := by
      dsimp [Ri]
      rw [Polynomial.finsetSum_coeff]
      let F1 := Bset.filter (fun b => (∑ g : ι, b g) = i)
      rw [← Finset.sum_filter_add_sum_filter_not F1 (fun b => (∑ g : ι, gShift g * b g) = j)]
      have hnot_zero :
          (∑ b ∈ F1.filter (fun b => ¬ (∑ g : ι, gShift g * b g) = j),
            (Polynomial.C (∏ g : ι, (Q g).coeff (b g)) *
              Polynomial.X ^ (∑ g : ι, gShift g * b g)).coeff j) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : (∑ g : ι, gShift g * b g) ≠ j := (Finset.mem_filter.mp hb).2
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm hne]
      rw [hnot_zero, add_zero]
      have hfilt2 : F1.filter (fun b => (∑ g : ι, gShift g * b g) = j) =
          Bset.filter (fun b => (∑ g : ι, b g) = i ∧ (∑ g : ι, gShift g * b g) = j) := by
        ext b; simp [F1, Finset.mem_filter, and_assoc]
      rw [hfilt2]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hj_eq : (∑ g : ι, gShift g * b g) = j := (Finset.mem_filter.mp hb).2.2
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hj_eq]
    rw [← hLi_j, hcoeff_j, hRi_j]
  rcases lemma2_lower_face_support slope Subtype.val_injective deg hdeg_pos Q
    hQ0 hQdeg hQgt hn hD_pos hmono hB hmaster with ⟨_, _, hTiling, hslope_law⟩
  exact ⟨H, fun g => (Q g).support, D, hD_pos, hTiling, hslope_law⟩


/-! ## Section 6: Single-Specialization Reconstruction & Hillar–Levine–Rhea Conjecture 1.4 -/

/-- **Single-Specialization Reconstruction Theorem:**
If every complex zero `s` of `P(s, transBaseReal) = 0` is multiplicatively dependent with
`transBaseReal`, then `wordOfHeights n a` is totally decomposable. -/
theorem isTotallyDecomposable_wordOfHeights_of_dependent_roots {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a)
    (hdep : ∀ s : ℂ,
      (∑ i ∈ Finset.range n, s ^ i * (transBaseReal : ℂ) ^ (a i)) = 0 →
      ¬ MultiplicativelyIndependent s (transBaseReal : ℂ)) :
    IsTotallyDecomposable (wordOfHeights n a) := by
  rcases exists_slope_tiling_of_dependent_roots hn ha0 hmono hdep with
    ⟨_, S, D, hD, hTiling, hslope⟩
  exact isTotallyDecomposable_wordOfHeights_of_slope_tiling hn hD ha0 hmono hTiling hslope

/-- **Metabelian Counterexample Theorem (`Type 0`):**
Every word `w` that is *not* totally decomposable already fails universal solvability in a
uniquely divisible metabelian group (`derivedSeries G 2 = ⊥`). -/
theorem metabelian_counterexample_of_not_totallyDecomposable {w : Word}
    (hw : ¬ IsTotallyDecomposable w) :
    ∃ (G : Type) (_ : Group G),
      IsUniquelyDivisible G ∧ derivedSeries G 2 = ⊥ ∧
        ∃ a b : G, ∀ x : G, w.eval x a ≠ b := by
  by_cases hX : Letter.X ∈ w
  · rcases exists_wordOfHeights_decomp w hX with ⟨ℓ, r, n, a, hn, ha0, hmono, hdecomp⟩
    have hnot_norm : ¬ IsTotallyDecomposable (wordOfHeights n a) := by
      intro hv
      apply hw
      rw [hdecomp]
      exact (hv.prepend_aPow ℓ).append_aPow r
    have hex_ind_root : ∃ s : ℂ,
        (∑ i ∈ Finset.range n, s ^ i * (transBaseReal : ℂ) ^ (a i)) = 0 ∧
        MultiplicativelyIndependent s (transBaseReal : ℂ) := by
      by_contra hno
      apply hnot_norm
      refine isTotallyDecomposable_wordOfHeights_of_dependent_roots hn ha0 hmono ?_
      intro s hzero hind
      exact hno ⟨s, hzero, hind⟩
    rcases hex_ind_root with ⟨s, hzero, hind⟩
    rcases lemma1_metabelian_zero_obstruction hn ha0 hmono hind hzero with
      ⟨G, hGrp, hDiv, hMeta, A₀, B₀, hfail⟩
    let _ : Group G := hGrp
    refine ⟨G, hGrp, hDiv, hMeta, A₀, A₀ ^ ℓ * B₀ * A₀ ^ r, ?_⟩
    intro x hx
    rw [hdecomp, Word.eval_append, Word.eval_append, eval_aPow, eval_aPow] at hx
    have hx1 : A₀ ^ ℓ * (wordOfHeights n a).eval x A₀ = A₀ ^ ℓ * B₀ :=
      mul_right_cancel hx
    have hx2 : (wordOfHeights n a).eval x A₀ = B₀ :=
      mul_left_cancel hx1
    exact hfail x hx2
  · exact not_solvable_of_not_mem_X hX

/-- Canonical multiplicative equivalence `ULift.{u} G ≃* G` for universe-lifting counterexamples. -/
def uliftMulEquiv.{u} (G : Type) [Group G] : ULift.{u} G ≃* G where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem ulift_pow_down.{u} {G : Type} [Group G] (x : ULift.{u} G) (m : ℕ) :
    (x ^ m).down = x.down ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact congrArg₂ (· * ·) ih rfl

theorem isUniquelyDivisible_ulift.{u} {G : Type} [Group G] (hG : IsUniquelyDivisible G) :
    IsUniquelyDivisible (ULift.{u} G) := by
  intro m hm
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hdown : x.down ^ m = y.down ^ m := by
      rw [← ulift_pow_down, ← ulift_pow_down]
      exact congrArg ULift.down hxy
    exact ULift.ext ((hG m hm).injective hdown)
  · intro y
    rcases (hG m hm).surjective y.down with ⟨x, hx⟩
    refine ⟨ULift.up x, ULift.ext ?_⟩
    rw [ulift_pow_down]
    exact hx

theorem radicalExpr_eval_ulift_down.{u} {G : Type} [Group G] (hG : IsUniquelyDivisible G)
    (a b : G) (e : RadicalExpr) :
    (e.eval (isUniquelyDivisible_ulift.{u} hG) (ULift.up a) (ULift.up b)).down =
      e.eval hG a b := by
  induction e with
  | varA => rfl
  | varB => rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [RadicalExpr.eval]
    exact congrArg₂ (· * ·) ih₁ ih₂
  | inv e₁ ih =>
    simp only [RadicalExpr.eval]
    exact congrArg Inv.inv ih
  | root m hm e₁ ih =>
    simp only [RadicalExpr.eval]
    apply (hG m hm).injective
    dsimp only
    rw [nthRoot_pow, ← ulift_pow_down]
    have hp := congrArg ULift.down
      (nthRoot_pow (isUniquelyDivisible_ulift.{u} hG) m hm
        (e₁.eval (isUniquelyDivisible_ulift.{u} hG) (ULift.up a) (ULift.up b)))
    rw [hp, ih]

theorem map_derivedSeries_mulEquiv {H G : Type*} [Group H] [Group G] (e : H ≃* G) :
    ∀ k : ℕ, Subgroup.map e.toMonoidHom (derivedSeries H k) = derivedSeries G k
  | 0 => by
    rw [derivedSeries_zero, derivedSeries_zero]
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨e.symm y, by simp⟩
  | k + 1 => by
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator,
      map_derivedSeries_mulEquiv e k]

theorem derivedSeries_two_ulift_eq_bot.{u} {G : Type} [Group G]
    (h : derivedSeries G 2 = ⊥) : derivedSeries (ULift.{u} G) 2 = ⊥ := by
  have hmap := map_derivedSeries_mulEquiv (uliftMulEquiv.{u} G) 2
  rw [h] at hmap
  rw [eq_bot_iff]
  intro x hx
  have hmem : (uliftMulEquiv.{u} G).toMonoidHom x ∈ (⊥ : Subgroup G) := by
    rw [← hmap]
    exact Subgroup.mem_map_of_mem _ hx
  rw [Subgroup.mem_bot] at hmem ⊢
  exact (uliftMulEquiv.{u} G).injective (by simpa using hmem)

theorem word_eval_ulift_down.{u} {G : Type} [Group G] (w : Word) (x a : ULift.{u} G) :
    (w.eval x a).down = w.eval x.down a.down := by
  induction w with
  | nil => rfl
  | cons l ws ih =>
    cases l <;> simp [ih]

/-- Universe-polymorphic metabelian counterexample theorem in any universe `Type u`. -/
theorem metabelian_counterexample_of_not_totallyDecomposable_univ.{u} {w : Word}
    (hw : ¬ IsTotallyDecomposable w) :
    ∃ (G : Type u) (_ : Group G),
      IsUniquelyDivisible G ∧ derivedSeries G 2 = ⊥ ∧
        ∃ a b : G, ∀ x : G, w.eval x a ≠ b := by
  rcases metabelian_counterexample_of_not_totallyDecomposable hw with
    ⟨G₀, hGrp₀, hDiv₀, hMeta₀, a₀, b₀, hfail₀⟩
  let _ : Group G₀ := hGrp₀
  refine ⟨ULift.{u} G₀, inferInstance, isUniquelyDivisible_ulift.{u} hDiv₀,
    derivedSeries_two_ulift_eq_bot.{u} hMeta₀, ULift.up a₀, ULift.up b₀, ?_⟩
  intro x hx
  have hdown : (w.eval x (ULift.up a₀)).down = b₀ := congrArg ULift.down hx
  rw [word_eval_ulift_down] at hdown
  exact hfail₀ x.down hdown

/-- Direct equivalence (`4 ↔ 4'`) between admitting a single radical expression and admitting a
solution in `FreeUniquelyDivisibleGroup` (HLR Definition 3.4). -/
theorem admitsRadicalSolution_iff_solvable_in_free.{u} (w : Word) :
    AdmitsRadicalSolution.{u} w ↔
      ∃ x : FreeUniquelyDivisibleGroup,
        w.eval x FreeUniquelyDivisibleGroup.genA = FreeUniquelyDivisibleGroup.genB := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨FreeUniquelyDivisibleGroup.mk e, ?_⟩
    have h := he (isUniquelyDivisible_ulift.{u} FreeUniquelyDivisibleGroup.isUniquelyDivisible)
      (ULift.up FreeUniquelyDivisibleGroup.genA) (ULift.up FreeUniquelyDivisibleGroup.genB)
    have hdown : (w.eval
        (e.eval (isUniquelyDivisible_ulift.{u} FreeUniquelyDivisibleGroup.isUniquelyDivisible)
          (ULift.up FreeUniquelyDivisibleGroup.genA)
          (ULift.up FreeUniquelyDivisibleGroup.genB))
        (ULift.up FreeUniquelyDivisibleGroup.genA)).down = FreeUniquelyDivisibleGroup.genB :=
      congrArg ULift.down h
    rw [word_eval_ulift_down,
      radicalExpr_eval_ulift_down FreeUniquelyDivisibleGroup.isUniquelyDivisible,
      FreeUniquelyDivisibleGroup.eval_in_free] at hdown
    exact hdown
  · rintro ⟨x, hx⟩
    have hw : IsTotallyDecomposable w := by
      by_contra hnot
      rcases metabelian_counterexample_of_not_totallyDecomposable hnot with
        ⟨G, hGrp, hDiv, _, a, b, hfail⟩
      let _ : Group G := hGrp
      have hsol : w.eval (FreeUniquelyDivisibleGroup.liftHom hDiv a b x) a = b := by
        rw [← FreeUniquelyDivisibleGroup.word_eval_liftHom hDiv a b w x, hx]
        rfl
      exact hfail _ hsol
    exact hw.admitsRadicalSolution

/-- **Hillar–Levine–Rhea Conjecture 1.4 (`List.TFAE`, universe-polymorphic):**
For every word `w` in `{X, A}`, the following six properties are equivalent:
1. `w` is totally decomposable (`IsTotallyDecomposable w`).
2. For every uniquely divisible group `G` and every `A, B ∈ G`, `w(X, A) = B` has a unique solution.
3. For every uniquely divisible group `G` and every `A, B ∈ G`, `w(X, A) = B` has a solution.
4. For every uniquely divisible *metabelian* group `G` (`derivedSeries G 2 = ⊥`) and every `A, B ∈ G`,
   `w(X, A) = B` has a solution.
5. `w(X, A) = B` admits a radical expression for a solution (`AdmitsRadicalSolution w`).
6. `w(X, A) = B` has a solution in the free uniquely divisible group on `A, B` (HLR Definition 3.4). -/
theorem hillar_levine_rhea_tfae.{u} (w : Word) :
    List.TFAE
      [ IsTotallyDecomposable w,
        ∀ (G : Type u) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃! x : G, w.eval x a = b,
        ∀ (G : Type u) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃ x : G, w.eval x a = b,
        ∀ (G : Type u) [Group G], IsUniquelyDivisible G → derivedSeries G 2 = ⊥ →
          ∀ a b : G, ∃ x : G, w.eval x a = b,
        AdmitsRadicalSolution.{u} w,
        ∃ x : FreeUniquelyDivisibleGroup,
          w.eval x FreeUniquelyDivisibleGroup.genA = FreeUniquelyDivisibleGroup.genB ] := by
  tfae_have 1 → 2 := fun hw G _ hG a b => hw.existsUnique_solution hG a b
  tfae_have 2 → 3 := fun h G _ hG a b => (h G hG a b).exists
  tfae_have 3 → 4 := fun h G _ hG _ a b => h G hG a b
  tfae_have 4 → 1 := by
    intro hmeta
    by_contra hnot
    rcases metabelian_counterexample_of_not_totallyDecomposable_univ.{u} hnot with
      ⟨G, hGrp, hDiv, hMeta, a, b, hfail⟩
    let _ : Group G := hGrp
    rcases hmeta G hDiv hMeta a b with ⟨x, hx⟩
    exact hfail x hx
  tfae_have 1 → 5 := fun hw => hw.admitsRadicalSolution
  tfae_have 5 → 6 := (admitsRadicalSolution_iff_solvable_in_free.{u} w).mp
  tfae_have 6 → 1 := by
    rintro ⟨x, hx⟩
    by_contra hnot
    rcases metabelian_counterexample_of_not_totallyDecomposable hnot with
      ⟨G, hGrp, hDiv, _, a, b, hfail⟩
    let _ : Group G := hGrp
    have hsol : w.eval (FreeUniquelyDivisibleGroup.liftHom hDiv a b x) a = b := by
      rw [← FreeUniquelyDivisibleGroup.word_eval_liftHom hDiv a b w x, hx]
      rfl
    exact hfail _ hsol
  tfae_finish

/-- **Main Theorem (Hillar–Levine–Rhea Conjecture 1.4):**
Structured equivalence record packaging all equivalences of the theorem together with the
metabelian counterexample guarantee outside `IsTotallyDecomposable`. -/
theorem hillar_levine_rhea_conjecture.{u} (w : Word) :
    (IsTotallyDecomposable w ↔
      ∀ (G : Type u) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃! x : G, w.eval x a = b) ∧
    (IsTotallyDecomposable w ↔
      ∀ (G : Type u) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃ x : G, w.eval x a = b) ∧
    (IsTotallyDecomposable w ↔
      ∀ (G : Type u) [Group G], IsUniquelyDivisible G → derivedSeries G 2 = ⊥ →
        ∀ a b : G, ∃ x : G, w.eval x a = b) ∧
    (IsTotallyDecomposable w ↔ AdmitsRadicalSolution.{u} w) ∧
    (IsTotallyDecomposable w ↔
      ∃ x : FreeUniquelyDivisibleGroup,
        w.eval x FreeUniquelyDivisibleGroup.genA = FreeUniquelyDivisibleGroup.genB) := by
  have h := hillar_levine_rhea_tfae.{u} w
  refine ⟨h.out 1 2, h.out 1 3, h.out 1 4, h.out 1 5, h.out 1 6⟩

theorem isTotallyDecomposable_iff_forall_existsUnique.{u} (w : Word) :
    IsTotallyDecomposable w ↔
      ∀ (G : Type u) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃! x : G, w.eval x a = b :=
  (hillar_levine_rhea_tfae.{u} w).out 1 2

theorem isTotallyDecomposable_iff_forall_exists.{u} (w : Word) :
    IsTotallyDecomposable w ↔
      ∀ (G : Type u) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃ x : G, w.eval x a = b :=
  (hillar_levine_rhea_tfae.{u} w).out 1 3

theorem isTotallyDecomposable_iff_metabelian_forall_exists.{u} (w : Word) :
    IsTotallyDecomposable w ↔
      ∀ (G : Type u) [Group G], IsUniquelyDivisible G → derivedSeries G 2 = ⊥ →
        ∀ a b : G, ∃ x : G, w.eval x a = b :=
  (hillar_levine_rhea_tfae.{u} w).out 1 4

theorem isTotallyDecomposable_iff_admitsRadicalSolution.{u} (w : Word) :
    IsTotallyDecomposable w ↔ AdmitsRadicalSolution.{u} w :=
  (hillar_levine_rhea_tfae.{u} w).out 1 5

theorem isTotallyDecomposable_iff_solvable_in_free (w : Word) :
    IsTotallyDecomposable w ↔
      ∃ x : FreeUniquelyDivisibleGroup,
        w.eval x FreeUniquelyDivisibleGroup.genA = FreeUniquelyDivisibleGroup.genB :=
  (hillar_levine_rhea_tfae.{0} w).out 1 6


/-! ## Section 7: Geometric-Sum (HLR Lemma 5.2) & Primitive Cyclotomic Factorization Characterizations -/

/-- Bivariate integer polynomial ring `(ℤ[y])[x]`. -/
abbrev BivarIntPoly : Type := Polynomial (Polynomial ℤ)

/-- Indeterminate `x` in `(ℤ[y])[x]`. -/
noncomputable def bivarX : BivarIntPoly := Polynomial.X

/-- Indeterminate `y` in `(ℤ[y])[x]`. -/
noncomputable def bivarY : BivarIntPoly := Polynomial.C Polynomial.X

/-- Bivariate word polynomial `P(x, y) = ∑_{i=0}^{n-1} x^i y^{a_i}` in `(ℤ[y])[x]`. -/
noncomputable def wordBivarPoly (n : ℕ) (a : ℕ → ℕ) : BivarIntPoly :=
  ∑ i ∈ Finset.range n, bivarX ^ i * bivarY ^ (a i)

/-- Ring homomorphism evaluating `F(x, y) ∈ (ℤ[y])[x]` at `(s, t) ∈ ℂ × ℂ`. -/
noncomputable def evalBivarComplex (s t : ℂ) : BivarIntPoly →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom ℂ) t) s

@[simp]
theorem evalBivarComplex_bivarX (s t : ℂ) : evalBivarComplex s t bivarX = s := by
  simp [evalBivarComplex, bivarX]

@[simp]
theorem evalBivarComplex_bivarY (s t : ℂ) : evalBivarComplex s t bivarY = t := by
  simp [evalBivarComplex, bivarY]

theorem evalBivarComplex_wordBivarPoly (s t : ℂ) (n : ℕ) (a : ℕ → ℕ) :
    evalBivarComplex s t (wordBivarPoly n a) =
      ∑ i ∈ Finset.range n, s ^ i * t ^ (a i) := by
  simp [wordBivarPoly, map_sum, map_mul, map_pow]

theorem evalBivarComplex_aeval (s t : ℂ) (z : BivarIntPoly) (p : Polynomial ℤ) :
    evalBivarComplex s t (Polynomial.aeval z p) =
      Polynomial.aeval (evalBivarComplex s t z) p := by
  change evalBivarComplex s t (p.eval₂ (algebraMap ℤ BivarIntPoly) z) =
    p.eval₂ (algebraMap ℤ ℂ) (evalBivarComplex s t z)
  rw [Polynomial.hom_eval₂]
  have hring : (evalBivarComplex s t).comp (algebraMap ℤ BivarIntPoly) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  rw [hring]

/-- Univariate geometric sum polynomial `G_r(Z) = 1 + Z + ⋯ + Z^{r-1} ∈ ℤ[Z]`. -/
noncomputable def geomIntPoly (r : ℕ) : Polynomial ℤ :=
  ∑ q ∈ Finset.range r, Polynomial.X ^ q

/-- **Reusable Cyclotomic Identity for Geometric Sums:**
For `r ≥ 1` and `g ≥ 1`, `G_r(Z^g) = ∏_{m ∈ div(rg) \ div(g)} Φ_m(Z)` in `ℤ[Z]`. -/
theorem geomIntPoly_comp_X_pow_eq_prod_cyclotomic {r g : ℕ} (hr : 1 ≤ r) (hg : 1 ≤ g) :
    (geomIntPoly r).comp (Polynomial.X ^ g) =
      ∏ m ∈ (r * g).divisors \ g.divisors, Polynomial.cyclotomic m ℤ := by
  have hg_pos : 0 < g := by omega
  have hrg_pos : 0 < r * g := Nat.mul_pos (by omega) hg_pos
  have hsub_ne : (Polynomial.X ^ g - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
    have hg0 : 0 ≠ g := by omega
    simp [Polynomial.coeff_X_pow, hg0] at hc
  apply mul_right_cancel₀ hsub_ne
  have hlhs : (geomIntPoly r).comp (Polynomial.X ^ g) * (Polynomial.X ^ g - 1) =
      Polynomial.X ^ (r * g) - 1 := by
    unfold geomIntPoly
    rw [Polynomial.sum_comp]
    have hsum : (∑ x ∈ Finset.range r, (Polynomial.X ^ x : Polynomial ℤ).comp (Polynomial.X ^ g)) =
        ∑ x ∈ Finset.range r, (Polynomial.X ^ g : Polynomial ℤ) ^ x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    rw [hsum, geom_sum_mul, ← pow_mul, mul_comm g r]
  have hdiv_sub : g.divisors ⊆ (r * g).divisors :=
    Nat.divisors_subset_of_dvd (Nat.ne_of_gt hrg_pos) (dvd_mul_left g r)
  have hrhs : (∏ m ∈ (r * g).divisors \ g.divisors, Polynomial.cyclotomic m ℤ) *
      (Polynomial.X ^ g - 1) = Polynomial.X ^ (r * g) - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hg_pos ℤ,
      Finset.prod_sdiff hdiv_sub,
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one hrg_pos ℤ]
  rw [hlhs, hrhs]

theorem two_le_of_mem_mul_divisors_sdiff {r g m : ℕ} (_hr : 1 ≤ r) (hg : 1 ≤ g)
    (hm : m ∈ (r * g).divisors \ g.divisors) : 2 ≤ m := by
  rcases Finset.mem_sdiff.mp hm with ⟨hm_rg, hm_not_g⟩
  have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm_rg
  have hm_ne_one : m ≠ 1 := by
    intro h1
    subst h1
    apply hm_not_g
    exact Nat.one_mem_divisors.mpr (by omega)
  omega

theorem sum_range_mul_eq_double_sum {M : Type*} [AddCommMonoid M]
    (r R : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.range (r * R), f k) =
      ∑ q ∈ Finset.range r, ∑ i ∈ Finset.range R, f (q * R + i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem wordBivarPoly_mul_eq_geom_mul {R r : ℕ} {a : ℕ → ℕ}
    (hperiod : ∀ q < r, ∀ i < R, a (q * R + i) = q * a R + a i) :
    wordBivarPoly (r * R) a =
      Polynomial.aeval (bivarX ^ R * bivarY ^ (a R)) (geomIntPoly r) *
        wordBivarPoly R a := by
  unfold wordBivarPoly geomIntPoly
  rw [sum_range_mul_eq_double_sum r R, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq_lt : q < r := Finset.mem_range.mp hq
  simp only [map_pow, Polynomial.aeval_X]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < R := Finset.mem_range.mp hi
  rw [hperiod q hq_lt i hi_lt, pow_add, pow_add, mul_comm q R, mul_comm q (a R),
    pow_mul, pow_mul, mul_pow]
  ring

/-- Data of a bivariate geometric-sum place factor `G_r(x^R y^A)` with `r ≥ 2`, `R ≥ 1`. -/
structure GeomPlaceFactor where
  radix : ℕ
  xExp : ℕ
  yExp : ℕ
  radix_ge_two : 2 ≤ radix
  xExp_pos : 1 ≤ xExp

noncomputable def GeomPlaceFactor.toPoly (f : GeomPlaceFactor) : BivarIntPoly :=
  Polynomial.aeval (bivarX ^ f.xExp * bivarY ^ f.yExp) (geomIntPoly f.radix)

/-- Data of a primitive bivariate cyclotomic factor `Φ_m(x^u y^v)` with `m ≥ 2`, `u ≥ 1`,
and `gcd(u, v) = 1`. -/
structure PrimCyclotomicFactor where
  order : ℕ
  xExp : ℕ
  yExp : ℕ
  order_ge_two : 2 ≤ order
  xExp_pos : 1 ≤ xExp
  coprime_exps : Nat.Coprime xExp yExp

noncomputable def PrimCyclotomicFactor.toPoly (f : PrimCyclotomicFactor) : BivarIntPoly :=
  Polynomial.aeval (bivarX ^ f.xExp * bivarY ^ f.yExp) (Polynomial.cyclotomic f.order ℤ)

theorem geomPlaceFactor_eq_prod_primCyclotomic (f : GeomPlaceFactor) :
    ∃ L : List PrimCyclotomicFactor,
      f.toPoly = (L.map PrimCyclotomicFactor.toPoly).prod := by
  let g : ℕ := Nat.gcd f.xExp f.yExp
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by have := f.xExp_pos; omega))
  have hg1 : 1 ≤ g := hg_pos
  let u : ℕ := f.xExp / g
  let v : ℕ := f.yExp / g
  have hu_mul : u * g = f.xExp := Nat.div_mul_cancel (Nat.gcd_dvd_left f.xExp f.yExp)
  have hv_mul : v * g = f.yExp := Nat.div_mul_cancel (Nat.gcd_dvd_right f.xExp f.yExp)
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hpos
    · rw [hu0, zero_mul] at hu_mul
      linarith [f.xExp_pos]
    · exact hpos
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  let Dset : Finset ℕ := (f.radix * g).divisors \ g.divisors
  rcases Quotient.exists_rep Dset.attach.val with ⟨Lm, hLm⟩
  let mkCF : {m : ℕ // m ∈ Dset} → PrimCyclotomicFactor := fun x =>
    { order := x.val
      xExp := u
      yExp := v
      order_ge_two := two_le_of_mem_mul_divisors_sdiff (le_trans (by decide) f.radix_ge_two) hg1 x.2
      xExp_pos := hu_pos
      coprime_exps := hcop }
  refine ⟨Lm.map mkCF, ?_⟩
  have hlist_eq : ((Lm.map mkCF).map PrimCyclotomicFactor.toPoly).prod =
      ∏ m ∈ Dset, Polynomial.aeval (bivarX ^ u * bivarY ^ v) (Polynomial.cyclotomic m ℤ) := by
    rw [← Finset.prod_attach Dset (fun m =>
      Polynomial.aeval (bivarX ^ u * bivarY ^ v) (Polynomial.cyclotomic m ℤ))]
    change ((Lm.map mkCF).map PrimCyclotomicFactor.toPoly).prod =
      (Dset.attach.val.map (fun x : {m : ℕ // m ∈ Dset} =>
        Polynomial.aeval (bivarX ^ u * bivarY ^ v) (Polynomial.cyclotomic x.val ℤ))).prod
    rw [← hLm, List.map_map]
    rfl
  rw [hlist_eq, ← map_prod, ← geomIntPoly_comp_X_pow_eq_prod_cyclotomic
    (le_trans (by decide) f.radix_ge_two) hg1, Polynomial.aeval_comp]
  simp only [GeomPlaceFactor.toPoly, map_pow, Polynomial.aeval_X]
  have hz_pow : (bivarX ^ u * bivarY ^ v) ^ g = bivarX ^ f.xExp * bivarY ^ f.yExp := by
    rw [mul_pow, ← pow_mul, ← pow_mul, hu_mul, hv_mul]
  rw [hz_pow]

theorem exists_primCyclotomic_of_geomPlace_list :
    ∀ (Lg : List GeomPlaceFactor),
      ∃ Lc : List PrimCyclotomicFactor,
        (Lg.map GeomPlaceFactor.toPoly).prod = (Lc.map PrimCyclotomicFactor.toPoly).prod
  | [] => ⟨[], by simp⟩
  | f :: fs => by
    rcases geomPlaceFactor_eq_prod_primCyclotomic f with ⟨L1, h1⟩
    rcases exists_primCyclotomic_of_geomPlace_list fs with ⟨L2, h2⟩
    refine ⟨L1 ++ L2, ?_⟩
    simp [List.map_append, List.prod_append, h1, h2]

theorem map_list_prod_ringHom {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (L : List R) :
    φ L.prod = (L.map φ).prod := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Every totally decomposable normalized word `wordOfHeights n a` factors in `(ℤ[y])[x]` as a
product of geometric place factors `G_{r_i}(x^{R_i} y^{a_{R_i}})` (`r_i ≥ 2`, `R_i ≥ 1`). -/
theorem exists_geomPlaceFactors_of_isTotallyDecomposable {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a)
    (hw : IsTotallyDecomposable (wordOfHeights n a)) :
    ∃ L : List GeomPlaceFactor,
      wordBivarPoly n a = (L.map GeomPlaceFactor.toPoly).prod ∧
      ∀ f ∈ L, f.yExp = a f.xExp := by
  have hdep : ∀ s : ℂ,
      (∑ i ∈ Finset.range n, s ^ i * (transBaseReal : ℂ) ^ (a i)) = 0 →
      ¬ MultiplicativelyIndependent s (transBaseReal : ℂ) := by
    intro s hzero hind
    rcases lemma1_metabelian_zero_obstruction hn ha0 hmono hind hzero with
      ⟨G, hGrp, hDiv, _, A, B, hfail⟩
    let _ : Group G := hGrp
    rcases (hw.existsUnique_solution hDiv A B).exists with ⟨X, hX⟩
    exact hfail X hX
  rcases exists_slope_tiling_of_dependent_roots hn ha0 hmono hdep with
    ⟨_, S, D, hD, hT, hslope⟩
  rcases exists_mixedRadixSystem n (by omega) S hT with ⟨m, P, hSys⟩
  have h_ind : ∀ (m0 : ℕ) (P0 : Fin m0 → MixedPlace _),
      (∀ i : Fin m0, 2 ≤ (P0 i).radix) →
      (∀ i : Fin m0, (P0 i).placeVal =
        ∏ ℓ : Fin m0, if ℓ.val < i.val then (P0 ℓ).radix else 1) →
      (∀ d : Fin m0 → ℕ, (∀ i : Fin m0, d i < (P0 i).radix) →
        ∀ j, colorEval P0 d j ∈ S j) →
      ∃ L : List GeomPlaceFactor,
        wordBivarPoly (∏ i : Fin m0, (P0 i).radix) a =
          (L.map GeomPlaceFactor.toPoly).prod ∧
        ∀ f ∈ L, f.yExp = a f.xExp := by
    intro m0
    induction m0 with
    | zero =>
      intro P0 _ _ _
      refine ⟨[], ?_, fun _ hf => False.elim (List.not_mem_nil hf)⟩
      simp [wordBivarPoly, ha0]
    | succ m0 ih =>
      intro P0 hrad hval hmem
      let P_init : Fin m0 → MixedPlace _ := fun i => P0 i.castSucc
      have hrad_init : ∀ i : Fin m0, 2 ≤ (P_init i).radix := fun i => hrad i.castSucc
      have hval_init : ∀ i : Fin m0,
          (P_init i).placeVal =
            ∏ ℓ : Fin m0, if ℓ.val < i.val then (P_init ℓ).radix else 1 := by
        intro i
        rw [hval i.castSucc, Fin.prod_univ_castSucc]
        simp [P_init, Fin.last, Nat.not_lt.mpr (Nat.le_of_lt i.isLt)]
      have hcolor_snoc : ∀ (d₀ : Fin m0 → ℕ) (q : ℕ) (j),
          colorEval P0 (Fin.snoc d₀ q) j =
            colorEval P_init d₀ j +
              (if (P0 (Fin.last m0)).color = j then q * (P0 (Fin.last m0)).placeVal else 0) := by
        intro d₀ q j
        unfold colorEval
        rw [Fin.sum_univ_castSucc]
        simp [P_init]
      have hmem_init : ∀ d₀ : Fin m0 → ℕ, (∀ i : Fin m0, d₀ i < (P_init i).radix) →
          ∀ j, colorEval P_init d₀ j ∈ S j := by
        intro d₀ hd₀ j
        have hlast_pos : 0 < (P0 (Fin.last m0)).radix := by
          have := hrad (Fin.last m0); omega
        have h := hmem (Fin.snoc d₀ 0) (fun i => Fin.lastCases (by simpa using hlast_pos)
          (fun i' => by simpa using hd₀ i') i) j
        simpa [hcolor_snoc] using h
      let R : ℕ := ∏ i : Fin m0, (P_init i).radix
      let r : ℕ := (P0 (Fin.last m0)).radix
      let c := (P0 (Fin.last m0)).color
      have hR1 : 1 ≤ R := Finset.one_le_prod fun i _ =>
        le_trans (by decide : 1 ≤ 2) (hrad_init i)
      have hr2 : 2 ≤ r := hrad (Fin.last m0)
      have hlast_val : (P0 (Fin.last m0)).placeVal = R := by
        rw [hval (Fin.last m0), Fin.prod_univ_castSucc]
        simp [P_init, R]
      have haR_eq : D * a R = c.val.toNat * R := by
        let dR : Fin (m0 + 1) → ℕ := Fin.snoc (fun _ => 0) 1
        have hdR_lt : ∀ i, dR i < (P0 i).radix := fun i =>
          Fin.lastCases (by simpa [dR] using lt_of_lt_of_le one_lt_two hr2)
            (fun i' => by
              have := hrad i'.castSucc
              dsimp [dR]; rw [Fin.snoc_castSucc]; omega) i
        have hbR := hslope (colorEval P0 dR) (hmem dR hdR_lt)
        have hsumR : (∑ j, colorEval P0 dR j) = R := by
          rw [sum_colorEval, Fin.sum_univ_castSucc]
          simp [dR, hlast_val]
        have hrhsR : (∑ j, j.val.toNat * colorEval P0 dR j) = c.val.toNat * R := by
          have hval_j : ∀ j, colorEval P0 dR j = if c = j then R else 0 := by
            intro j
            rw [hcolor_snoc]
            have hz : colorEval P_init (fun _ => 0) j = 0 := by simp [colorEval]
            rw [hz, zero_add, hlast_val, one_mul]
          simp [hval_j]
        rw [hsumR, hrhsR] at hbR
        exact hbR
      have hperiod : ∀ q < r, ∀ i < R, a (q * R + i) = q * a R + a i := by
        intro q hqr i hiR
        rcases exists_mixedRadix_digits P_init hrad_init hval_init i hiR with ⟨d₀, hd₀_lt, hd₀_sum⟩
        let di : Fin (m0 + 1) → ℕ := Fin.snoc d₀ 0
        let dqi : Fin (m0 + 1) → ℕ := Fin.snoc d₀ q
        have hdi_lt : ∀ idx, di idx < (P0 idx).radix := fun idx =>
          Fin.lastCases (by dsimp [di]; rw [Fin.snoc_last]; omega)
            (fun i' => by simpa [di] using hd₀_lt i') idx
        have hdqi_lt : ∀ idx, dqi idx < (P0 idx).radix := fun idx =>
          Fin.lastCases (by simpa [dqi] using hqr)
            (fun i' => by simpa [dqi] using hd₀_lt i') idx
        have hbi := hslope (colorEval P0 di) (hmem di hdi_lt)
        have hbqi := hslope (colorEval P0 dqi) (hmem dqi hdqi_lt)
        have hsum_i : (∑ j, colorEval P0 di j) = i := by
          rw [sum_colorEval, Fin.sum_univ_castSucc]
          simpa [di, P_init] using hd₀_sum
        have hsum_qi : (∑ j, colorEval P0 dqi j) = q * R + i := by
          rw [sum_colorEval, Fin.sum_univ_castSucc]
          simp only [dqi, Fin.snoc_castSucc, Fin.snoc_last, hlast_val]
          change (∑ idx : Fin m0, d₀ idx * (P_init idx).placeVal) + q * R = q * R + i
          rw [hd₀_sum, add_comm]
        have hrhs_qi : (∑ j, j.val.toNat * colorEval P0 dqi j) =
            (∑ j, j.val.toNat * colorEval P0 di j) + q * (c.val.toNat * R) := by
          have hpt : ∀ j, colorEval P0 dqi j =
              colorEval P0 di j + (if c = j then q * R else 0) := by
            intro j
            rw [hcolor_snoc d₀ q j, hcolor_snoc d₀ 0 j, hlast_val]
            simp [c]
          simp only [hpt, Nat.mul_add, Finset.sum_add_distrib]
          congr 1
          have hite : ∀ j, j.val.toNat * (if c = j then q * R else 0) =
              if c = j then c.val.toNat * (q * R) else 0 := by
            intro j; split_ifs with h <;> simp [h]
          simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        rw [hsum_i] at hbi
        rw [hsum_qi, hrhs_qi, ← hbi, ← haR_eq] at hbqi
        have hD_eq : D * a (q * R + i) = D * (q * a R + a i) := by
          linarith [hbqi]
        exact Nat.eq_of_mul_eq_mul_left hD hD_eq
      rcases ih P_init hrad_init hval_init hmem_init with ⟨L_init, hL_prod, hL_y⟩
      let f0 : GeomPlaceFactor := ⟨r, R, a R, hr2, hR1⟩
      refine ⟨f0 :: L_init, ?_, ?_⟩
      · have hprod_eq : (∏ i : Fin (m0 + 1), (P0 i).radix) = r * R := by
          rw [Fin.prod_univ_castSucc, Nat.mul_comm]
        rw [hprod_eq, wordBivarPoly_mul_eq_geom_mul hperiod]
        simp only [List.map_cons, List.prod_cons]
        rw [← hL_prod]
        rfl
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · rfl
        · exact hL_y f hf'
  rw [← hSys.prod_radices]
  exact h_ind m P hSys.radices_ge_two hSys.placeVal_eq hSys.colorEval_mem

/-- Converse of the cyclotomic characterization: if `wordBivarPoly n a` factors as a product of
primitive bivariate cyclotomic factors `Φ_m(x^u y^v)` (`m ≥ 2`, `u ≥ 1`, `gcd(u, v) = 1`),
then `wordOfHeights n a` is totally decomposable. -/
theorem isTotallyDecomposable_of_primCyclotomicFactors {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a)
    (L : List PrimCyclotomicFactor)
    (hfac : wordBivarPoly n a = (L.map PrimCyclotomicFactor.toPoly).prod) :
    IsTotallyDecomposable (wordOfHeights n a) := by
  refine isTotallyDecomposable_wordOfHeights_of_dependent_roots hn ha0 hmono ?_
  intro s hzero hind
  have hev := congrArg (evalBivarComplex s (transBaseReal : ℂ)) hfac
  rw [evalBivarComplex_wordBivarPoly, hzero, map_list_prod_ringHom, List.map_map] at hev
  have hprod_zero :
      (L.map (fun cf : PrimCyclotomicFactor =>
        evalBivarComplex s (transBaseReal : ℂ) cf.toPoly)).prod = 0 := hev.symm
  have h0_mem := List.prod_eq_zero_iff.mp hprod_zero
  rcases List.mem_map.mp h0_mem with ⟨cf, _, hz0⟩
  dsimp [PrimCyclotomicFactor.toPoly] at hz0
  rw [evalBivarComplex_aeval] at hz0
  simp only [map_mul, map_pow, evalBivarComplex_bivarX, evalBivarComplex_bivarY] at hz0
  rcases Polynomial.cyclotomic.dvd_X_pow_sub_one cf.order ℤ with ⟨q, hq⟩
  have hpow_sub : Polynomial.aeval (s ^ cf.xExp * (transBaseReal : ℂ) ^ cf.yExp)
      (Polynomial.X ^ cf.order - 1 : Polynomial ℤ) = 0 := by
    rw [hq, map_mul, hz0, zero_mul]
  simp only [map_sub, map_pow, map_one, Polynomial.aeval_X, sub_eq_zero] at hpow_sub
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow_sub
  have hzpow : s ^ ((cf.xExp * cf.order : ℕ) : ℤ) *
      (transBaseReal : ℂ) ^ ((cf.yExp * cf.order : ℕ) : ℤ) = 1 := by
    simpa only [zpow_natCast] using hpow_sub
  have hu0 : ((cf.xExp * cf.order : ℕ) : ℤ) = 0 := (hind.2.2 _ _ hzpow).1
  have hu_pos : 0 < cf.xExp * cf.order :=
    Nat.mul_pos (by have := cf.xExp_pos; omega) (by have := cf.order_ge_two; omega)
  omega

/-- **Three-Way Polynomial Characterization of Normalized Totally Decomposable Words**
(HLR Lemma 5.2 + Primitive Bivariate Cyclotomic Factorization):
For `1 ≤ n` and `0 = a_0 ≤ a_1 ≤ ⋯ ≤ a_{n-1}`, the following are equivalent:
1. `wordOfHeights n a` is totally decomposable.
2. `P(x, y) = ∑_{i<n} x^i y^{a_i}` factors in `(ℤ[y])[x]` as `∏_k G_{r_k}(x^{R_k} y^{a_{R_k}})`
   with `r_k ≥ 2`, `R_k ≥ 1`.
3. `P(x, y) = ∑_{i<n} x^i y^{a_i}` factors in `(ℤ[y])[x]` as `∏_k G_{r_k}(x^{R_k} y^{A_k})`
   with `r_k ≥ 2`, `R_k ≥ 1`.
4. `P(x, y) = ∑_{i<n} x^i y^{a_i}` factors in `(ℤ[y])[x]` as `∏_k Φ_{m_k}(x^{u_k} y^{v_k})`
   with `m_k ≥ 2`, `u_k ≥ 1`, `gcd(u_k, v_k) = 1`. -/
theorem wordOfHeights_poly_characterizations_tfae {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a) :
    List.TFAE
      [ IsTotallyDecomposable (wordOfHeights n a),
        ∃ L : List GeomPlaceFactor,
          wordBivarPoly n a = (L.map GeomPlaceFactor.toPoly).prod ∧
          ∀ f ∈ L, f.yExp = a f.xExp,
        ∃ L : List GeomPlaceFactor,
          wordBivarPoly n a = (L.map GeomPlaceFactor.toPoly).prod,
        ∃ L : List PrimCyclotomicFactor,
          wordBivarPoly n a = (L.map PrimCyclotomicFactor.toPoly).prod ] := by
  tfae_have 1 → 2 := exists_geomPlaceFactors_of_isTotallyDecomposable hn ha0 hmono
  tfae_have 2 → 3 := fun ⟨L, hprod, _⟩ => ⟨L, hprod⟩
  tfae_have 3 → 4 := by
    rintro ⟨Lg, hprod⟩
    rcases exists_primCyclotomic_of_geomPlace_list Lg with ⟨Lc, hLc⟩
    exact ⟨Lc, hprod.trans hLc⟩
  tfae_have 4 → 1 := fun ⟨Lc, hfac⟩ =>
    isTotallyDecomposable_of_primCyclotomicFactors hn ha0 hmono Lc hfac
  tfae_finish

/-- HLR Lemma 5.2: geometric-sum factorization characterization of total decomposability. -/
theorem isTotallyDecomposable_wordOfHeights_iff_geom_factorization {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a) :
    IsTotallyDecomposable (wordOfHeights n a) ↔
      ∃ L : List GeomPlaceFactor,
        wordBivarPoly n a = (L.map GeomPlaceFactor.toPoly).prod :=
  (wordOfHeights_poly_characterizations_tfae hn ha0 hmono).out 1 3

/-- Primitive bivariate cyclotomic factorization characterization of total decomposability. -/
theorem isTotallyDecomposable_wordOfHeights_iff_cyclotomic_factorization {n : ℕ} {a : ℕ → ℕ}
    (hn : 1 ≤ n) (ha0 : a 0 = 0) (hmono : Monotone a) :
    IsTotallyDecomposable (wordOfHeights n a) ↔
      ∃ L : List PrimCyclotomicFactor,
        wordBivarPoly n a = (L.map PrimCyclotomicFactor.toPoly).prod :=
  (wordOfHeights_poly_characterizations_tfae hn ha0 hmono).out 1 4

/-! ### Explicit Instance: Hillar–Levine–Rhea Example 1 (`w = X^2 A X`) -/

theorem pow_two_mod_three_ne_zero : ∀ m : ℕ, (2 ^ m) % 3 ≠ 0
  | 0 => by decide
  | m + 1 => by
    have ih := pow_two_mod_three_ne_zero m
    rw [pow_succ, Nat.mul_mod]
    omega

theorem multiplicativelyIndependent_two_neg_three_fourths :
    MultiplicativelyIndependent (2 : ℂ) (-3 / 4 : ℂ) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro i j hij
  have hQ : (2 : ℚ) ^ i * (-3 / 4 : ℚ) ^ j = 1 := by
    have hC : (((2 : ℚ) ^ i * (-3 / 4 : ℚ) ^ j : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by
      push_cast; exact hij
    exact Rat.cast_injective hC
  have habs : |(2 : ℚ) ^ i * (-3 / 4 : ℚ) ^ j| = 1 := by rw [hQ, abs_one]
  rw [abs_mul, abs_zpow, abs_zpow] at habs
  have h2abs : |(2 : ℚ)| = 2 := by norm_num
  have h34abs : |(-3 / 4 : ℚ)| = (3 : ℚ) / (2 : ℚ) ^ (2 : ℕ) := by norm_num
  rw [h2abs, h34abs, div_zpow, ← zpow_natCast (2 : ℚ) 2, ← zpow_mul] at habs
  have hcomb : (2 : ℚ) ^ (i - 2 * j) * (3 : ℚ) ^ j = 1 := by
    calc
      (2 : ℚ) ^ (i - 2 * j) * (3 : ℚ) ^ j
          = ((2 : ℚ) ^ i * ((2 : ℚ) ^ ((2 : ℤ) * j))⁻¹) * (3 : ℚ) ^ j := by
            rw [zpow_sub₀ (by norm_num), div_eq_mul_inv]
      _ = (2 : ℚ) ^ i * ((3 : ℚ) ^ j / (2 : ℚ) ^ ((2 : ℤ) * j)) := by
            rw [div_eq_mul_inv]; ring
      _ = 1 := habs
  have hj0 : j = 0 := by
    rcases lt_trichotomy j 0 with hlt | h0 | hgt
    · let k : ℕ := (-j).toNat
      have hk_ne : k ≠ 0 := by dsimp [k]; omega
      have h3mod0 : (3 ^ k) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hk_ne)
      have hj_eq : j = -(k : ℤ) := by dsimp [k]; omega
      rw [hj_eq, zpow_neg, zpow_natCast] at hcomb
      let e : ℤ := i - 2 * -(k : ℤ)
      have h3k_eq : (2 : ℚ) ^ e = (3 : ℚ) ^ k := by
        have h3ne : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        calc
          (2 : ℚ) ^ e = (2 : ℚ) ^ e * ((3 : ℚ) ^ k)⁻¹ * (3 : ℚ) ^ k := by
            rw [inv_mul_cancel_right₀ h3ne]
          _ = (3 : ℚ) ^ k := by dsimp [e]; rw [hcomb, one_mul]
      rcases le_or_gt 0 e with he | he
      · let m : ℕ := e.toNat
        have he_eq : e = (m : ℤ) := by dsimp [m]; omega
        rw [he_eq, zpow_natCast] at h3k_eq
        have hnatQ : ((2 ^ m : ℕ) : ℚ) = ((3 ^ k : ℕ) : ℚ) := by push_cast; exact h3k_eq
        have hnat : 2 ^ m = 3 ^ k := Nat.cast_injective hnatQ
        have hmod : (2 ^ m) % 3 = (3 ^ k) % 3 := congrArg (· % 3) hnat
        rw [h3mod0] at hmod
        exact False.elim (pow_two_mod_three_ne_zero m hmod)
      · let m : ℕ := (-e).toNat
        have he_eq : e = -(m : ℤ) := by dsimp [m]; omega
        rw [he_eq, zpow_neg, zpow_natCast] at h3k_eq
        have hmulQ : ((1 : ℕ) : ℚ) = (((3 ^ k) * (2 ^ m) : ℕ) : ℚ) := by
          push_cast
          have h2ne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
          calc
            (1 : ℚ) = ((2 : ℚ) ^ m)⁻¹ * (2 : ℚ) ^ m := (inv_mul_cancel₀ h2ne).symm
            _ = (3 : ℚ) ^ k * (2 : ℚ) ^ m := by rw [h3k_eq]
        have hnat : 1 = 3 ^ k * 2 ^ m := Nat.cast_injective hmulQ
        have hmod := congrArg (· % 3) hnat
        rw [Nat.mul_mod, h3mod0, zero_mul, Nat.zero_mod] at hmod
        norm_num at hmod
    · exact h0
    · let k : ℕ := j.toNat
      have hk_ne : k ≠ 0 := by dsimp [k]; omega
      have h3mod0 : (3 ^ k) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hk_ne)
      have hj_eq : j = (k : ℤ) := by dsimp [k]; omega
      rw [hj_eq, zpow_natCast] at hcomb
      let e : ℤ := i - 2 * (k : ℤ)
      have hcomb_e : (2 : ℚ) ^ e * (3 : ℚ) ^ k = 1 := hcomb
      rcases le_or_gt 0 e with he | he
      · let m : ℕ := e.toNat
        have he_eq : e = (m : ℤ) := by dsimp [m]; omega
        rw [he_eq, zpow_natCast] at hcomb_e
        have hnatQ : (((2 ^ m) * (3 ^ k) : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
          push_cast; exact hcomb_e
        have hnat : 2 ^ m * 3 ^ k = 1 := Nat.cast_injective hnatQ
        have hmod := congrArg (· % 3) hnat
        rw [Nat.mul_mod, h3mod0, mul_zero, Nat.zero_mod] at hmod
        norm_num at hmod
      · let m : ℕ := (-e).toNat
        have he_eq : e = -(m : ℤ) := by dsimp [m]; omega
        rw [he_eq, zpow_neg, zpow_natCast] at hcomb_e
        have hnatQ : ((3 ^ k : ℕ) : ℚ) = ((2 ^ m : ℕ) : ℚ) := by
          push_cast
          have h2ne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
          calc
            (3 : ℚ) ^ k = (2 : ℚ) ^ m * (((2 : ℚ) ^ m)⁻¹ * (3 : ℚ) ^ k) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
            _ = (2 : ℚ) ^ m := by rw [hcomb_e, mul_one]
        have hnat : 3 ^ k = 2 ^ m := Nat.cast_injective hnatQ
        have hmod : (2 ^ m) % 3 = (3 ^ k) % 3 := congrArg (· % 3) hnat.symm
        rw [h3mod0] at hmod
        exact False.elim (pow_two_mod_three_ne_zero m hmod)
  subst hj0
  simp only [mul_zero, sub_zero, zpow_zero, mul_one] at hcomb
  have hi0 : i = 0 := by
    rcases lt_trichotomy i 0 with hlt | h0 | hgt
    · have hlt1 : (1 : ℚ) < (2 : ℚ) ^ (-i) := one_lt_zpow₀ (by norm_num : (1 : ℚ) < 2) (by omega)
      rw [zpow_neg, hcomb, inv_one] at hlt1
      exact False.elim (lt_irrefl (1 : ℚ) hlt1)
    · exact h0
    · have hgt1 : (1 : ℚ) < (2 : ℚ) ^ i := one_lt_zpow₀ (by norm_num : (1 : ℚ) < 2) hgt
      rw [hcomb] at hgt1
      exact False.elim (lt_irrefl (1 : ℚ) hgt1)
  exact ⟨hi0, rfl⟩

/-- Hillar–Levine–Rhea Example 1: the word `X^2 A X` fails universal solvability in a uniquely
divisible metabelian group via `P_{X^2 A X}(2, -3/4) = 0`, and hence is not totally decomposable. -/
theorem example1_XXAX_metabelian_obstruction :
    ¬ IsTotallyDecomposable [Letter.X, Letter.X, Letter.A, Letter.X] ∧
    ∃ (G : Type) (_ : Group G),
      IsUniquelyDivisible G ∧ derivedSeries G 2 = ⊥ ∧
        ∃ a b : G, ∀ x : G, Word.eval [Letter.X, Letter.X, Letter.A, Letter.X] x a ≠ b := by
  let a : ℕ → ℕ
    | 0 => 0
    | 1 => 0
    | _ => 1
  have ha0 : a 0 = 0 := rfl
  have hmono : Monotone a := by
    intro i j hij
    rcases i with _ | _ | i' <;> rcases j with _ | _ | j' <;> simp [a] at hij ⊢
  have hword : wordOfHeights 3 a = [Letter.X, Letter.X, Letter.A, Letter.X] := rfl
  have hzero : (∑ i ∈ Finset.range 3, (2 : ℂ) ^ i * (-3 / 4 : ℂ) ^ (a i)) = 0 := by
    simp [Finset.sum_range_succ, a]
    norm_num
  have hobs := lemma1_metabelian_zero_obstruction (by decide : 1 ≤ 3) ha0 hmono
    multiplicativelyIndependent_two_neg_three_fourths hzero
  rw [hword] at hobs
  refine ⟨?_, hobs⟩
  intro htd
  rcases hobs with ⟨G, hGrp, hDiv, _, A, B, hfail⟩
  let _ : Group G := hGrp
  rcases (htd.existsUnique_solution hDiv A B).exists with ⟨X, hX⟩
  exact hfail X hX

end TruthMines.DivisibleGroupWordEquations
