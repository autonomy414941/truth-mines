module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi

/-!
# Covariant curvature jets in dimension four

Independent components of an antisymmetric two-form have two ordered
indices. Its first and second covariant derivatives carry one and two
additional genuine tensor indices. At a point these give polynomial
variables of engineering dimensions 2, 3 and 4, respectively.
Coordinate reflections and permutations act by the ordinary covariant
tensor rule, and infinitesimal gauge transformations act by the
adjoint bracket on every color component.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

/-- Independent components of a genuine antisymmetric two-form. -/
abbrev Pair4 := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- Curvature, first covariant derivative, second covariant derivative. -/
abbrev JetSlot4 := Pair4 ⊕ ((Fin 4 × Pair4) ⊕ (Fin 4 × Fin 4 × Pair4))

abbrev Curvature4 (L : Type*) := Pair4 → L
abbrev Jet4 (L : Type*) := JetSlot4 → L

def slotWeight : JetSlot4 → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 3
  | .inr (.inr _) => 4

theorem two_le_slotWeight (s : JetSlot4) : 2 ≤ slotWeight s := by
  rcases s with p | (p | p) <;> simp [slotWeight]

theorem slotWeight_eq_two_iff (s : JetSlot4) :
    slotWeight s = 2 ↔ ∃ p : Pair4, s = Sum.inl p := by
  rcases s with p | (p | p) <;> simp [slotWeight]

section TensorSlots
variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- Restriction to the curvature part of the covariant jet. -/
def curvaturePart : Jet4 L →ₗ[ℝ] Curvature4 L where
  toFun J p := J (.inl p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Include a pure curvature tensor, with higher derivative slots zero. -/
def curvatureJet : Curvature4 L →ₗ[ℝ] Jet4 L where
  toFun F s := match s with
    | .inl p => F p
    | .inr _ => 0
  map_add' F G := by ext s; cases s <;> simp
  map_smul' c F := by ext s; cases s <;> simp

@[simp] theorem curvaturePart_curvatureJet (F : Curvature4 L) :
    curvaturePart (curvatureJet F) = F := rfl

/-- The actual antisymmetric matrix obtained from its independent
upper-triangular components. -/
def skewExpand (F : Curvature4 L) (i j : Fin 4) : L :=
  if h : i < j then F ⟨(i, j), h⟩
  else if h : j < i then -F ⟨(j, i), h⟩ else 0

omit [Module ℝ L] in
@[simp] theorem skewExpand_self (F : Curvature4 L) (i : Fin 4) :
    skewExpand F i i = 0 := by simp [skewExpand]

omit [Module ℝ L] in
theorem skewExpand_lt (F : Curvature4 L) {i j : Fin 4} (h : i < j) :
    skewExpand F i j = F ⟨(i, j), h⟩ := by simp [skewExpand, h]

omit [Module ℝ L] in
theorem skewExpand_gt (F : Curvature4 L) {i j : Fin 4} (h : j < i) :
    skewExpand F i j = -F ⟨(j, i), h⟩ := by
  simp [skewExpand, not_lt_of_ge h.le, h]

omit [Module ℝ L] in
theorem skewExpand_swap (F : Curvature4 L) (i j : Fin 4) :
    skewExpand F j i = -skewExpand F i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [skewExpand_lt F h, skewExpand_gt F h]
  · simp
  · rw [skewExpand_gt F h, skewExpand_lt F h, neg_neg]

/-- Sign of a covector component under reversal of axis k. -/
def axisSign (k i : Fin 4) : ℝ := if k = i then -1 else 1

def pairSign (k : Fin 4) (p : Pair4) : ℝ :=
  axisSign k p.1.1 * axisSign k p.1.2

/-- Actual curvature reflection (two covariant indices). -/
def reflectCurvature (k : Fin 4) (F : Curvature4 L) : Curvature4 L :=
  fun p ↦ pairSign k p • F p

/-- Actual covariant action of an axis reversal on all derivative slots. -/
def reflectJet (k : Fin 4) (J : Jet4 L) : Jet4 L
  | .inl p => reflectCurvature k (curvaturePart J) p
  | .inr (.inl (i, p)) => (axisSign k i * pairSign k p) • J (.inr (.inl (i, p)))
  | .inr (.inr (i, j, p)) =>
    (axisSign k i * axisSign k j * pairSign k p) • J (.inr (.inr (i, j, p)))

/-- Coordinate pullback on a two-form, with the sign of the ordered
pair encoded by its genuine antisymmetric matrix. -/
def permuteCurvature (σ : Equiv.Perm (Fin 4)) (F : Curvature4 L) : Curvature4 L :=
  fun p ↦ skewExpand F (σ p.1.1) (σ p.1.2)

/-- Coordinate pullback of curvature and both covariant derivatives. -/
def permuteJet (σ : Equiv.Perm (Fin 4)) (J : Jet4 L) : Jet4 L
  | .inl p => permuteCurvature σ (curvaturePart J) p
  | .inr (.inl (i, p)) =>
    skewExpand (fun q ↦ J (.inr (.inl (σ i, q)))) (σ p.1.1) (σ p.1.2)
  | .inr (.inr (i, j, p)) =>
    skewExpand (fun q ↦ J (.inr (.inr (σ i, σ j, q)))) (σ p.1.1) (σ p.1.2)

@[simp] theorem curvaturePart_reflectJet (k : Fin 4) (J : Jet4 L) :
    curvaturePart (reflectJet k J) = reflectCurvature k (curvaturePart J) := rfl

@[simp] theorem curvaturePart_permuteJet (σ : Equiv.Perm (Fin 4)) (J : Jet4 L) :
    curvaturePart (permuteJet σ J) = permuteCurvature σ (curvaturePart J) := rfl

end TensorSlots

section GaugeDirection

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Infinitesimal gauge transformation at a point on every color slot. -/
def gaugeDirection (x : L) (J : Jet4 L) : Jet4 L :=
  fun s ↦ ⁅x, J s⁆

def gaugeCurvatureDirection (x : L) (F : Curvature4 L) : Curvature4 L :=
  fun p ↦ ⁅x, F p⁆

@[simp] theorem curvaturePart_gaugeDirection (x : L) (J : Jet4 L) :
    curvaturePart (gaugeDirection x J) = gaugeCurvatureDirection x (curvaturePart J) := rfl

end GaugeDirection

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
