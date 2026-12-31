/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Closed symmetry subspaces of bounded Hölder functions

Invariance under any specified family of maps of the source is a closed
linear constraint, since evaluation at a point is continuous. In
particular, the separately even and separately 2π-periodic global Hölder
functions on ℝ² form a Banach space with their inherited Hölder norm.
This represents the even-even torus Hölder space by its periodic lift.
The product norm on ℝ × ℝ is the maximum norm, equivalent to the
Euclidean norm (not numerically identical).
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ≥0}

/-- The subspace of bounded Hölder functions invariant under every map
in a specified family. -/
def invariantSubmodule (S : Set (E → E)) : Submodule ℝ (BoundedHolder E F m α) where
  carrier := {u | ∀ g ∈ S, ∀ x : E, u (g x) = u x}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv g hg x
    rw [BoundedHolder.add_apply, BoundedHolder.add_apply, hu g hg, hv g hg]
  smul_mem' := by
    intro c u hu g hg x
    rw [BoundedHolder.smul_apply, BoundedHolder.smul_apply, hu g hg]

theorem mem_invariantSubmodule_iff (S : Set (E → E)) (u : BoundedHolder E F m α) :
    u ∈ invariantSubmodule S ↔ ∀ g ∈ S, ∀ x : E, u (g x) = u x := Iff.rfl

/-- The invariance constraint is closed, without requiring any continuity
assumptions on the individual maps in the family. -/
theorem invariantSubmodule_isClosed (S : Set (E → E)) :
    IsClosed (invariantSubmodule (F := F) (m := m) (α := α) S :
      Set (BoundedHolder E F m α)) := by
  have hset : (invariantSubmodule (F := F) (m := m) (α := α) S :
      Set (BoundedHolder E F m α)) =
    ⋂ (g : E → E), ⋂ (_ : g ∈ S), ⋂ (x : E), {u | u (g x) = u x} := by
    ext u
    simp only [SetLike.mem_coe, mem_invariantSubmodule_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  apply isClosed_iInter
  intro g
  apply isClosed_iInter
  intro hg
  apply isClosed_iInter
  intro x
  exact isClosed_eq (BoundedHolder.evalCLM (E := E) (F := F) (m := m) (α := α) (g x)).continuous
    (BoundedHolder.evalCLM (E := E) (F := F) (m := m) (α := α) x).continuous

/-- Invariant bounded Hölder functions form a Banach space for Banach
codomain. -/
instance invariantSubmodule_completeSpace [CompleteSpace F] (S : Set (E → E)) :
    CompleteSpace (invariantSubmodule (F := F) (m := m) (α := α) S) :=
  (invariantSubmodule_isClosed S).completeSpace_coe

/-- Translations by one period in either coordinate and the two separate
coordinate reflections. -/
def evenPeriodicGenerators (P : ℝ) : Set ((ℝ × ℝ) → (ℝ × ℝ)) :=
  { (fun z => (z.1 + P, z.2)), (fun z => (z.1, z.2 + P)),
    (fun z => (-z.1, z.2)), (fun z => (z.1, -z.2)) }

/-- The closed submodule of even-even P-periodic real-valued bounded
Hölder functions on the plane. -/
def evenPeriodicSubmodule2 (m : ℕ) (α : ℝ≥0) (P : ℝ) :
    Submodule ℝ (BoundedHolder (ℝ × ℝ) ℝ m α) :=
  invariantSubmodule (evenPeriodicGenerators P)

/-- This is exactly separate periodicity and separate even parity (the
equations also imply all the simultaneous reflections at corners). -/
theorem mem_evenPeriodicSubmodule2_iff (P : ℝ) (u : BoundedHolder (ℝ × ℝ) ℝ m α) :
    u ∈ evenPeriodicSubmodule2 m α P ↔
      (∀ x y : ℝ, u (x + P, y) = u (x,y)) ∧
      (∀ x y : ℝ, u (x, y + P) = u (x,y)) ∧
      (∀ x y : ℝ, u (-x, y) = u (x,y)) ∧
      (∀ x y : ℝ, u (x, -y) = u (x,y)) := by
  rw [evenPeriodicSubmodule2, mem_invariantSubmodule_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      exact h (fun z => (z.1 + P, z.2)) (by simp [evenPeriodicGenerators]) (x,y)
    · intro x y
      exact h (fun z => (z.1, z.2 + P)) (by simp [evenPeriodicGenerators]) (x,y)
    · intro x y
      exact h (fun z => (-z.1, z.2)) (by simp [evenPeriodicGenerators]) (x,y)
    · intro x y
      exact h (fun z => (z.1, -z.2)) (by simp [evenPeriodicGenerators]) (x,y)
  · intro h g hg z
    simp only [evenPeriodicGenerators, mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with h₁ | h₂ | h₃ | h₄
    · rw [h₁]; exact h.1 z.1 z.2
    · rw [h₂]; exact h.2.1 z.1 z.2
    · rw [h₃]; exact h.2.2.1 z.1 z.2
    · rw [h₄]; exact h.2.2.2 z.1 z.2

theorem evenPeriodicSubmodule2_isClosed (m : ℕ) (α : ℝ≥0) (P : ℝ) :
    IsClosed (evenPeriodicSubmodule2 m α P : Set (BoundedHolder (ℝ × ℝ) ℝ m α)) :=
  invariantSubmodule_isClosed _

/-- The even-even `C^{m,α}` space on the 2π-periodic two-torus, represented
as its actual periodic lift on ℝ². -/
abbrev EvenPeriodic2 (m : ℕ) (α : ℝ≥0) :=
  ↥(evenPeriodicSubmodule2 m α (2 * Real.pi))

instance evenPeriodic2_completeSpace (m : ℕ) (α : ℝ≥0) :
    CompleteSpace (EvenPeriodic2 m α) :=
  (evenPeriodicSubmodule2_isClosed m α _).completeSpace_coe

namespace EvenPeriodic2

instance : FunLike (EvenPeriodic2 m α) (ℝ × ℝ) ℝ where
  coe u := u.val
  coe_injective _ _ h := Subtype.ext (BoundedHolder.toFun_injective h)

theorem contDiff (u : EvenPeriodic2 m α) : ContDiff ℝ m (u : (ℝ × ℝ) → ℝ) :=
  u.val.contDiff

theorem hasBoundedHolder (u : EvenPeriodic2 m α) :
    HasBoundedHolder m α (u : (ℝ × ℝ) → ℝ) :=
  u.val.hasBoundedHolder

theorem period_x (u : EvenPeriodic2 m α) (x y : ℝ) :
    u (x + 2 * Real.pi, y) = u (x, y) :=
  ((mem_evenPeriodicSubmodule2_iff _ _).1 u.property).1 x y

theorem period_y (u : EvenPeriodic2 m α) (x y : ℝ) :
    u (x, y + 2 * Real.pi) = u (x, y) :=
  ((mem_evenPeriodicSubmodule2_iff _ _).1 u.property).2.1 x y

theorem even_x (u : EvenPeriodic2 m α) (x y : ℝ) :
    u (-x, y) = u (x, y) :=
  ((mem_evenPeriodicSubmodule2_iff _ _).1 u.property).2.2.1 x y

theorem even_y (u : EvenPeriodic2 m α) (x y : ℝ) :
    u (x, -y) = u (x, y) :=
  ((mem_evenPeriodicSubmodule2_iff _ _).1 u.property).2.2.2 x y

@[ext] theorem ext {u v : EvenPeriodic2 m α} (h : ∀ z : ℝ × ℝ, u z = v z) : u = v :=
  Subtype.ext (BoundedHolder.ext h)

/-- The ordinary function-level regularity and symmetry are enough to
construct members of the even periodic Banach space. -/
def ofFun (f : (ℝ × ℝ) → ℝ) (hf : HasBoundedHolder m α f)
    (hpx : ∀ x y : ℝ, f (x + 2 * Real.pi, y) = f (x,y))
    (hpy : ∀ x y : ℝ, f (x, y + 2 * Real.pi) = f (x,y))
    (hex : ∀ x y : ℝ, f (-x, y) = f (x,y))
    (hey : ∀ x y : ℝ, f (x, -y) = f (x,y)) : EvenPeriodic2 m α := by
  refine ⟨BoundedHolder.ofFun f hf, (mem_evenPeriodicSubmodule2_iff _ _).2 ?_⟩
  simpa only [BoundedHolder.coe_ofFun] using And.intro hpx (And.intro hpy (And.intro hex hey))

@[simp] theorem coe_ofFun (f : (ℝ × ℝ) → ℝ) (hf : HasBoundedHolder m α f)
    (hpx : ∀ x y : ℝ, f (x + 2 * Real.pi, y) = f (x,y))
    (hpy : ∀ x y : ℝ, f (x, y + 2 * Real.pi) = f (x,y))
    (hex : ∀ x y : ℝ, f (-x, y) = f (x,y))
    (hey : ∀ x y : ℝ, f (x, -y) = f (x,y)) :
    (ofFun f hf hpx hpy hex hey : (ℝ × ℝ) → ℝ) = f :=
  BoundedHolder.coe_ofFun f hf

end EvenPeriodic2

end TruthMines.Core.Analysis.HolderSpaces
end

