module

public import TruthMines.LatticeSpectralCondition.Padding

/-!
# Lattice reflection positivity for local observables
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder

abbrev Offset := ℤ × (Fin 3 → ℤ)

/-- A choice of time direction and tangent lattice. The diagonal choices
parametrize a sublattice of index two, not a basis of the original lattice. -/
structure Frame where
  along : ℕ → (Fin 3 → ℤ) → Offset
  add : ∀ n m a b, along (n+m) (a+b) = along n a + along m b

def ordinary : Frame where
  along n a := (n,a)
  add := by intros; simp [Prod.mk_add_mk]

def diagonal (i : Fin 3) : Frame where
  along := tilt i
  add n m a b := by
    apply Prod.ext
    · simp [tilt]; ring
    · funext j
      by_cases h : j = i
      · subst j; simp [tilt]; ring
      · simp [tilt, h]

namespace Frame

theorem zero (D : Frame) : D.along 0 0 = 0 := by
  simpa using (D.add 0 0 0 0).symm

theorem combine (D : Frame) (n m ε : ℕ) (a b : Fin 3 → ℤ) :
    D.along ε 0 + D.along m b - (D.along 0 a - D.along n 0) =
      D.along (n+m+ε) (b-a) := by
  rw [sub_sub_eq_add_sub, sub_eq_iff_eq_add, ← D.add, ← D.add, ← D.add]
  simp only [add_zero, zero_add, sub_add_cancel]
  congr 1
  ac_rfl

end Frame

/-- Local observables and their Euclidean pairings. A stationary random
field gives this data by taking the pairing of two bounded observables to
be the expectation of the conjugate of the first times the second. -/
structure Field (α : Type*) where
  shift : Offset → α → α
  pair : α → α → ℂ
  shift_shift : ∀ a b x, shift a (shift b x) = shift (a+b) x
  stationary : ∀ a b x y, pair (shift a x) (shift b y) = pair x (shift (b-a) y)
  bounded : ∀ x y, ∃ B : ℝ, ∀ a, ‖pair x (shift a y)‖ ≤ B

variable {α : Type*} (G : Field α) (D : Frame)

/-- Positive-side observables, a geometric reflection and the two OS
inequalities. Locality means that a sufficiently large translation of any
one observable lies on the positive side. No common bound is required. -/
structure Reflection where
  future : Set α
  reflect : α → α
  involution : Function.Involutive reflect
  mirror : ∀ n a x, reflect (G.shift (D.along n a) x) =
    G.shift (D.along 0 a - D.along n 0) (reflect x)
  stable : ∀ n a x, x ∈ future → G.shift (D.along n a) x ∈ future
  localize : ∀ x, ∃ L : ℕ, ∀ n ≥ L, G.shift (D.along n 0) x ∈ future
  positive : ∀ ε : ℕ, ε ≤ 1 →
    (Matrix.of fun x y : future =>
      G.pair (reflect x) (G.shift (D.along ε 0) y)).PosSemidef

namespace Reflection

variable {G : Field α} {D : Frame} (R : Reflection G D)

def correlation : Kernel.Correlation R.future :=
  fun x y n a => G.pair (R.reflect x) (G.shift (D.along n a) y)

def translate (x : Kernel.Slot R.future) : R.future :=
  ⟨_, R.stable x.2.1 x.2.2 _ x.1.property⟩

theorem gram_positive (ε : ℕ) (he : ε ≤ 1) :
    (Kernel.gram R.correlation ε).PosSemidef := by
  have heq : Kernel.gram R.correlation ε = (Matrix.of fun x y : R.future =>
      G.pair (R.reflect x) (G.shift (D.along ε 0) y)).submatrix R.translate R.translate := by
    ext x y
    simp only [Kernel.gram, Matrix.of_apply, Matrix.submatrix_apply, translate,
      correlation, R.mirror, G.shift_shift, G.stationary, D.combine]
  rw [heq]
  exact (R.positive ε he).submatrix R.translate

theorem rp : Kernel.Positive R.correlation := by
  refine ⟨R.gram_positive 0 (by decide), R.gram_positive 1 le_rfl, fun x => ?_⟩
  obtain ⟨B, hB⟩ := G.bounded (R.reflect x) x
  exact ⟨B, fun n => hB (D.along n 0)⟩

end Reflection

end TruthMines.LatticeSpectralCondition
