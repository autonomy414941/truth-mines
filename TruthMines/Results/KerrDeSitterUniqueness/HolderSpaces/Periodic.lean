/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Invariant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Even periodic Hölder functions in two variables

The even-even torus Hölder space is represented by the actual periodic
lift to the plane. The product norm on the plane is the maximum norm.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {m : ℕ} {α : ℝ≥0}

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

@[simp] theorem coe_val (u : EvenPeriodic2 m α) : (u.val : ℝ × ℝ → ℝ) = u := rfl

@[simp] theorem val_add (u v : EvenPeriodic2 m α) : (u+v).val = u.val+v.val := rfl

@[simp] theorem val_smul (c : ℝ) (u : EvenPeriodic2 m α) : (c • u).val = c • u.val := rfl

@[simp] theorem add_apply (u v : EvenPeriodic2 m α) (z : ℝ × ℝ) :
    (u+v) z = u z + v z := BoundedHolder.add_apply u.val v.val z

@[simp] theorem smul_apply (c : ℝ) (u : EvenPeriodic2 m α) (z : ℝ × ℝ) :
    (c • u) z = c * u z := BoundedHolder.smul_apply c u.val z

@[simp] theorem sub_apply (u v : EvenPeriodic2 m α) (z : ℝ × ℝ) :
    (u-v) z = u z - v z := by
  rw [sub_eq_add_neg, add_apply, ← neg_one_smul ℝ v, smul_apply, neg_one_mul, sub_eq_add_neg]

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

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
