module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCharacters

/-!
# The physical form of a reflection-positive lattice kernel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Kernel

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder

/-- A label may be a point field or a whole positive-time test. The second
coordinate is a nonnegative time and an arbitrary signed spatial offset. -/
abbrev Slot (ι : Type*) := ι × Index

abbrev Correlation (ι : Type*) := ι → ι → ℕ → (Fin 3 → ℤ) → ℂ

variable {ι : Type*}

/-- Reflection in a time plane turns differences of times into sums of times.
The parameter ε is zero for site positivity and one for the shifted form. -/
def gram (F : Correlation ι) (ε : ℕ) : Matrix (Slot ι) (Slot ι) ℂ :=
  Matrix.of fun x y => F x.1 y.1 (x.2.1 + y.2.1 + ε) (y.2.2 - x.2.2)

/-- Reflection-positive lattice two-point data. Positivity is the usual
positive semidefiniteness on *all* finitely supported coefficient vectors.
Only the diagonal, zero-displacement entries have a boundedness hypothesis. -/
structure Positive (F : Correlation ι) : Prop where
  site : (gram F 0).PosSemidef
  shifted : (gram F 1).PosSemidef
  bounded : ∀ i, ∃ B : ℝ, ∀ n, ‖F i i n 0‖ ≤ B

abbrev Tests (ι : Type*) := Slot ι →₀ ℂ

/-- Sesquilinear extension, conjugate linear in the first variable. -/
def pairing (M : Matrix (Slot ι) (Slot ι) ℂ) (p q : Tests ι) : ℂ :=
  star (Finsupp.linearCombination ℂ
    (fun x => star (Finsupp.linearCombination ℂ (M x) q)) p)

theorem pairing_sum (M : Matrix (Slot ι) (Slot ι) ℂ) (p q : Tests ι) :
    pairing M p q = p.sum (fun x a => q.sum (fun y b => star a * M x y * b)) := by
  simp only [pairing, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, star_sum,
    star_mul, star_star, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem pairing_add_left (M : Matrix (Slot ι) (Slot ι) ℂ) (p q r : Tests ι) :
    pairing M (p+q) r = pairing M p r + pairing M q r := by simp [pairing]

theorem pairing_single (M : Matrix (Slot ι) (Slot ι) ℂ) (x y : Slot ι) (a b : ℂ) :
    pairing M (Finsupp.single x a) (Finsupp.single y b) = star a * M x y * b := by
  simp only [pairing, Finsupp.linearCombination_single, smul_eq_mul, star_mul, star_star]
  ring

theorem pairing_nonneg {M : Matrix (Slot ι) (Slot ι) ℂ}
    (h : M.PosSemidef) (p : Tests ι) : 0 ≤ (pairing M p p).re := by
  rw [pairing_sum]
  exact (Complex.nonneg_iff.mp (h.2 p)).1

theorem pairing_hermitian {M : Matrix (Slot ι) (Slot ι) ℂ}
    (h : M.IsHermitian) (p q : Tests ι) : star (pairing M q p) = pairing M p q := by
  simp only [pairing_sum, Finsupp.sum, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [h.apply]
  ring

theorem pairing_add_right {M : Matrix (Slot ι) (Slot ι) ℂ} (h : M.IsHermitian)
    (p q r : Tests ι) : pairing M p (q+r) = pairing M p q + pairing M p r := by
  rw [← pairing_hermitian h, pairing_add_left, star_add, pairing_hermitian h,
    pairing_hermitian h]

variable {F : Correlation ι} (h : Positive F)

/-- Use the ordinary OS completion of the reflected Gram matrix. -/
@[instance_reducible] def Positive.form : PreInnerProductSpace.Core ℂ (Tests ι) where
  inner := pairing (gram F 0)
  conj_inner_symm := pairing_hermitian h.site.1
  re_inner_nonneg := pairing_nonneg h.site
  add_left := pairing_add_left _
  smul_left p q c := by
    simp only [pairing, map_smul, smul_eq_mul, star_mul]
    rw [mul_comm]
    rfl

end TruthMines.LatticeSpectralCondition.Kernel
