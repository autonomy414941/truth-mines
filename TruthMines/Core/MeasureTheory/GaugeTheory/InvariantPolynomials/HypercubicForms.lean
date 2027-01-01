module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.GaugeInvariance
public import Mathlib.Algebra.Lie.InvariantForm
import TruthMines.Core.Algebra.Lie.CompactSimpleInvariantForms
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Tactic.Linarith

/-!
# Hypercubic invariance of quadratic curvature forms

Independent reflections kill off-diagonal pair contractions. Coordinate
permutations identify all six diagonal coefficients, while the
compact-simple invariant form theorem identifies their color
contractions. The result is the single curvature norm-square
contraction.
-/

@[expose] public section

noncomputable section

open Module

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Wegner

section Algebra

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

private theorem reflectCurvature_add (k : Fin 4) (F G : Curvature4 L) :
    reflectCurvature k (F+G) = reflectCurvature k F + reflectCurvature k G := by
  funext p; simp [reflectCurvature,smul_add]

private theorem reflectCurvature_single (k : Fin 4) (p : PlaneAxes) (x : L) :
    reflectCurvature k (Pi.single p x) = pairSign k p • Pi.single p x := by
  classical
  funext q
  by_cases hq : q=p
  · subst q; simp [reflectCurvature]
  · simp [reflectCurvature,Pi.single_eq_of_ne hq]

/-- Two distinct unordered coordinate pairs are separated by an axis. -/
private theorem pair_axis_separates :
    ∀ p q : PlaneAxes, p ≠ q → ∃ k : Fin 4,
      (k=p.1.1 ∨ k=p.1.2) ∧ k≠q.1.1 ∧ k≠q.1.2 := by
  intro p q hpq
  by_contra h
  have hsub : planeAxesSet p ⊆ planeAxesSet q := by
    intro k hk
    by_contra hkq
    have hp : k=p.1.1 ∨ k=p.1.2 := by simpa [planeAxesSet] using hk
    have hq : k≠q.1.1 ∧ k≠q.1.2 := by
      simpa [planeAxesSet, not_or] using hkq
    exact h ⟨k,hp,hq.1,hq.2⟩
  exact hpq (planeAxesSet_injective (Finset.eq_of_subset_of_card_le hsub (by
    rw [card_planeAxesSet,card_planeAxesSet])))

private theorem pairSign_eq_neg_one {k : Fin 4} {p : PlaneAxes}
    (h : k=p.1.1 ∨ k=p.1.2) : pairSign k p = -1 := by
  have hne := ne_of_lt p.property
  rcases h with h|h
  · simp [pairSign,axisSign,h,hne]
  · simp [pairSign,axisSign,h,hne.symm]

private theorem pairSign_eq_one {k : Fin 4} {p : PlaneAxes}
    (h1 : k≠p.1.1) (h2 : k≠p.1.2) : pairSign k p = 1 := by
  simp [pairSign,axisSign,h1,h2]

private theorem reflection_invariant_B
    (B : LinearMap.BilinForm ℝ (Curvature4 L)) (hsym : ∀ F G, B F G = B G F)
    (href : ∀ k F, B (reflectCurvature k F) (reflectCurvature k F) = B F F)
    (k : Fin 4) (F G : Curvature4 L) :
    B (reflectCurvature k F) (reflectCurvature k G) = B F G := by
  have h := href k (F+G)
  rw [reflectCurvature_add, map_add, map_add] at h
  simp only [LinearMap.add_apply, map_add] at h
  rw [href k F,href k G,hsym (reflectCurvature k G) (reflectCurvature k F),hsym G F] at h
  linarith

private theorem off_diagonal_zero
    (B : LinearMap.BilinForm ℝ (Curvature4 L)) (hsym : ∀ F G, B F G = B G F)
    (href : ∀ k F, B (reflectCurvature k F) (reflectCurvature k F) = B F F)
    {p q : PlaneAxes} (hpq : p ≠ q) (x y : L) :
    B (Pi.single p x) (Pi.single q y) = 0 := by
  classical
  obtain ⟨k,hp,hq1,hq2⟩ := pair_axis_separates p q hpq
  have h := reflection_invariant_B B hsym href k (Pi.single p x) (Pi.single q y)
  rw [reflectCurvature_single,reflectCurvature_single,pairSign_eq_neg_one hp,
    pairSign_eq_one hq1 hq2] at h
  simp at h
  linarith

omit [Module ℝ L] in
/-- Pulling a single nonzero curvature pair back along a permutation
which maps the desired ordered pair onto it gives exactly that single
component, with no orientation ambiguity. -/
private theorem permuteCurvature_single
    (σ : Equiv.Perm (Fin 4)) (p q : PlaneAxes) (x : L)
    (h1 : σ p.1.1 = q.1.1) (h2 : σ p.1.2 = q.1.2) :
    permuteCurvature σ (Pi.single q x) = Pi.single p x := by
  classical
  funext r
  by_cases hr : r=p
  · subst r
    change skewExpand (Pi.single q x) (σ p.1.1) (σ p.1.2) = _
    rw [h1,h2,skewExpand_lt _ q.property]
    simp
  · change skewExpand (Pi.single q x) (σ r.1.1) (σ r.1.2) = _
    rw [Pi.single_eq_of_ne hr]
    rcases lt_trichotomy (σ r.1.1) (σ r.1.2) with hlt | heq | hgt
    · rw [skewExpand_lt _ hlt]
      apply Pi.single_eq_of_ne
      intro he
      have ha := congrArg (fun a : PlaneAxes ↦ a.1.1) he
      have hb := congrArg (fun a : PlaneAxes ↦ a.1.2) he
      apply hr
      exact Subtype.ext (Prod.ext (σ.injective (ha.trans h1.symm)) (σ.injective (hb.trans h2.symm)))
    · rw [heq,skewExpand_self]
    · rw [skewExpand_gt _ hgt]
      have hne : (⟨(σ r.1.2,σ r.1.1),hgt⟩ : PlaneAxes) ≠ q := by
        intro he
        have ha := congrArg (fun a : PlaneAxes ↦ a.1.1) he
        have hb := congrArg (fun a : PlaneAxes ↦ a.1.2) he
        have hra := σ.injective (ha.trans h1.symm)
        have hrb := σ.injective (hb.trans h2.symm)
        have hrr := r.property
        rw [hrb,hra] at hrr
        exact (not_lt_of_ge p.property.le) hrr
      rw [Pi.single_eq_of_ne hne,neg_zero]

private theorem exists_perm_pair (p q : PlaneAxes) :
    ∃ σ : Equiv.Perm (Fin 4), σ p.1.1=q.1.1 ∧ σ p.1.2=q.1.2 := by
  let : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 4)) (Fin 4)
      (Nat.card (Fin 4)) := Equiv.Perm.isMultiplyPretransitive _ _
  have htwo : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 4)) (Fin 4) 2 :=
    MulAction.isMultiplyPretransitive_of_le (by simp) le_rfl
  exact MulAction.is_two_pretransitive_iff.mp htwo
    (ne_of_lt p.property) (ne_of_lt q.property)

private def diagonalColorForm (B : LinearMap.BilinForm ℝ (Curvature4 L)) (p : PlaneAxes) :
    LinearMap.BilinForm ℝ L :=
  B.comp (LinearMap.single ℝ (fun _ : PlaneAxes ↦ L) p)
    (LinearMap.single ℝ (fun _ : PlaneAxes ↦ L) p)

private theorem quadratic_eq_diagonal_sum
    (B : LinearMap.BilinForm ℝ (Curvature4 L)) (hsym : ∀ F G, B F G = B G F)
    (href : ∀ k F, B (reflectCurvature k F) (reflectCurvature k F) = B F F)
    (F : Curvature4 L) :
    B F F = ∑ p, diagonalColorForm B p (F p) (F p) := by
  classical
  have hsum : (∑ p : PlaneAxes, Pi.single p (F p)) = F :=
    LinearMap.sum_single_apply (fun _ : PlaneAxes ↦ L) F
  calc
    B F F = B (∑ p : PlaneAxes, Pi.single p (F p)) (∑ q : PlaneAxes, Pi.single q (F q)) := by rw [hsum]
    _ = ∑ p : PlaneAxes, ∑ q : PlaneAxes, B (Pi.single p (F p)) (Pi.single q (F q)) := by
      simp [map_sum,LinearMap.sum_apply]
      rw [Finset.sum_comm]
    _ = ∑ p, diagonalColorForm B p (F p) (F p) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_eq_single p]
      · rfl
      · intro q _ hqp
        exact off_diagonal_zero B hsym href hqp.symm _ _
      · simp

end Algebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [LieAlgebra.IsSimple ℝ L] [FiniteDimensional ℝ L]

omit [LieAlgebra ℝ L] [LieAlgebra.IsSimple ℝ L] [FiniteDimensional ℝ L] in
private theorem gaugeCurvatureDirection_single (x y : L) (p : PlaneAxes) :
    gaugeCurvatureDirection x (Pi.single p y) = Pi.single p ⁅x,y⁆ := by
  classical
  funext q
  by_cases hq : q=p
  · subst q; simp [gaugeCurvatureDirection]
  · simp [gaugeCurvatureDirection,Pi.single_eq_of_ne hq]

/-- Hypercubic and infinitesimal-adjoint invariant quadratic
curvature forms on a compact simple Lie algebra are scalar
multiples of the diagonal invariant color contraction. -/
theorem hypercubic_invariant_quadratic_curvature
    (G : LinearMap.BilinForm ℝ L) (hGsym : ∀ x y, G x y=G y x)
    (hGpos : ∀ x, x≠0 → 0<G x x)
    (hGinv : G.lieInvariant L)
    (B : LinearMap.BilinForm ℝ (Curvature4 L)) (hsym : ∀ F H, B F H=B H F)
    (hinv : ∀ x F H, B (gaugeCurvatureDirection x F) H = -B F (gaugeCurvatureDirection x H))
    (href : ∀ k F, B (reflectCurvature k F) (reflectCurvature k F) = B F F)
    (hperm : ∀ σ F, B (permuteCurvature σ F) (permuteCurvature σ F) = B F F) :
    ∃ a : ℝ, ∀ F : Curvature4 L, B F F = a * ∑ p, G (F p) (F p) := by
  classical
  have hex (p : PlaneAxes) : ∃ a : ℝ, ∀ x y, diagonalColorForm B p x y = a*G x y := by
    apply TruthMines.Core.Algebra.Lie.invariant_symmetric_bilinForm_eq_smul_inner G
      hGsym hGpos hGinv (diagonalColorForm B p)
    · intro x y
      exact hsym _ _
    · intro x y z
      change B (Pi.single p ⁅x,y⁆) (Pi.single p z) =
        -B (Pi.single p y) (Pi.single p ⁅x,z⁆)
      rw [← gaugeCurvatureDirection_single,← gaugeCurvatureDirection_single]
      exact hinv _ _ _
  choose a ha using hex
  let : Nontrivial L := LieAlgebra.IsSimple.nontrivial ℝ L
  obtain ⟨x,hx⟩ : ∃ x : L, x≠0 := exists_ne 0
  have hequal (p q : PlaneAxes) : a p=a q := by
    obtain ⟨σ,hσ1,hσ2⟩ := exists_perm_pair p q
    have h := hperm σ (Pi.single q x)
    rw [permuteCurvature_single σ p q x hσ1 hσ2] at h
    change diagonalColorForm B p x x = diagonalColorForm B q x x at h
    rw [ha,ha] at h
    exact mul_right_cancel₀ (hGpos x hx).ne' h
  let p0 : PlaneAxes := ⟨(0,1),by decide⟩
  refine ⟨a p0,?_⟩
  intro F
  rw [quadratic_eq_diagonal_sum B hsym href,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [ha,hequal p p0]

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
