module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring

/-!
# A comparison criterion for iterated truncation

Three algebraic arguments used in the study of hypersurfaces with isolated
singularities. The first is a width test for a product of operators. The
second is a lifting and homotopy argument for a commuting square of complexes.
In the third, it is applied to the leading terms of horizontal sections.

The inputs about exactness and filtrations are explicit. There are no
assumptions about a truth value of the Hodge conjecture. Realizing these
data by Brieskorn lattices, resolutions of graded rings, and algebraic
differential forms is outside the scope of this file.
-/

@[expose] public section

namespace TruthMines.Results.OpenSectionComparison

universe u

/-- A lattice and a quotient, with indices measured from the least step.
One unit of the original filtration can be scaled to an arbitrary
positive integer. -/
structure Filtered (width unit : ℕ) where
  L : Type u
  Q : Type u
  dir : Type u
  [addL : AddCommGroup L]
  [addQ : AddCommGroup Q]
  proj : L →+ Q
  onto : Function.Surjective proj
  V : ℕ → L → Prop
  initial : ∀ x, V 0 x
  bound : ∀ j x, width < j → V j x → proj x = 0
  D : dir → L →+ L
  act : dir → Q →+ Q
  shift : ∀ i j x, V j x → V (j + unit) (D i x)
  induced : ∀ i x, proj (D i x) = act i (proj x)

attribute [instance] Filtered.addL Filtered.addQ

/-- In the comparison of complexes, A i j is the group of homogeneous
maps from resolution module i to Koszul module j, for a fixed shift.
Horizontal and vertical maps are pre- and post-composition. -/
structure Grid where
  A : ℕ → ℕ → Type u
  [add : ∀ i j, AddCommGroup (A i j)]
  h : ∀ i j, A i j →+ A (i + 1) j
  v : ∀ i j, A i (j + 1) →+ A i j
  hh : ∀ i j x, h (i + 1) j (h i j x) = 0
  vv : ∀ i j x, v i j (v i (j + 1) x) = 0
  hv : ∀ i j x, h i j (v i j x) = v (i + 1) j (h i (j + 1) x)

attribute [instance] Grid.add

namespace Grid

variable (A : Grid.{u})

/-- At the last index g the *diagonal* entry must vanish. The vertical
exactness required below that index begins in positive degree. -/
structure Range (g : ℕ) : Prop where
  top : ∀ x : A.A g g, x = 0
  rows : ∀ i, i + 1 < g → ∀ x, A.h (i + 1) (i + 1) x = 0 →
    ∃ y, A.h i (i + 1) y = x
  first : 0 < g → ∀ x, A.h 0 0 x = 0 → x = 0
  columns : ∀ i, i + 1 < g → ∀ z, A.v (i + 2) i z = 0 →
    ∃ y, A.v (i + 2) (i + 1) y = z

/-- The first lifting condition or its translate along the diagonal. -/
def Lifts (i : ℕ) (x : A.A i i) : Prop :=
  ∃ y, A.h i i x = A.v (i + 1) i y

def Boundary (x : A.A 0 0) : Prop :=
  ∃ z, A.v 0 0 z = x

end Grid

/-- The truncations indexed from the initial step minus one. The groups
can be groups of local sections. Each D is an additive operation, so it
can include parameter differentiation. The group H records the class
modulo the ambient part. -/
structure Tower where
  C : ℕ → Type u
  H : Type u
  dir : Type u
  [addC : ∀ p, AddCommGroup (C p)]
  [addH : AddCommGroup H]
  inc : ∀ p, C (p + 1) →+ C p
  inj : ∀ p, Function.Injective (inc p)
  D : ∀ p, dir → C (p + 1) →+ C p
  comm : ∀ p i x, D p i (inc (p + 1) x) = inc p (D (p + 1) i x)
  cl : ∀ p, C p →+ H
  lower : ∀ p x, cl p (inc p x) = cl (p + 1) x

attribute [instance] Tower.addC Tower.addH

def Tower.Flat (T : Tower.{u}) (p : ℕ) (x : T.C (p + 1)) : Prop :=
  ∀ i, T.D p i x = 0

/-- A leading coefficient, a joint derivative test and an exactness
property allowing for a horizontal ambient summand.

The map 'test' applies an edge operation to derivative values. The map
'detect' represents reduction of a tuple of polynomials. Its kernel
consists of vertical boundaries in the range used here. -/
structure Leading (T : Tower.{u}) (p : ℕ) where
  A : Grid.{u}
  g : ℕ
  range : A.Range g
  E : Type u
  [addE : AddCommGroup E]
  lead : T.C (p + 1) → A.A 0 0
  test : (T.dir → T.C p) → E
  zero : test (fun _ => 0) = 0
  detect : A.A 1 0 → E
  ker : ∀ y, detect y = 0 → ∃ z, A.v 1 0 z = y
  action : ∀ x, detect (A.h 0 0 (lead x)) = test (fun i => T.D p i x)
  exactness : ∀ x, T.Flat p x → A.Boundary (lead x) →
    ∃ a, T.Flat p a ∧ T.cl (p + 1) a = 0 ∧ ∃ y, T.inc (p + 1) y = x - a

attribute [instance] Leading.addE

namespace Claim

def width : Prop :=
  ∀ {w s : ℕ} (F : Filtered.{u} w s) (l : List F.dir),
    w < l.length * s → ∀ x : F.Q, l.foldl (fun y i => F.act i y) x = 0

def comparison : Prop :=
  ∀ (A : Grid.{u}) (g : ℕ), A.Range g → ∀ x, A.Lifts 0 x → A.Boundary x

def step : Prop :=
  ∀ (T : Tower.{u}) (p : ℕ), Leading T p → ∀ x, T.Flat p x →
    ∃ y, T.Flat (p + 1) y ∧ T.cl (p + 2) y = T.cl (p + 1) x

def vanishing : Prop :=
  ∀ (T : Tower.{u}) (r : ℕ), (∀ p, p < r → Leading T p) →
    (∀ y, T.cl (r + 1) y = 0) → ∀ x, T.Flat 0 x → T.cl 1 x = 0

end Claim

end TruthMines.Results.OpenSectionComparison
