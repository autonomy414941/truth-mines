module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.HypercubicForms
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The curvature-square contraction is orthogonally invariant

The action is the actual covariant tensor action of a native
orthogonal matrix on all slots, not a scalar permutation surrogate.
The full two-index contraction is preserved by applying the ordinary
orthogonality identity successively in the two indices. Antisymmetry
identifies it with twice the independent-pair contraction.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Wegner

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- Actual covariant pullback of a two-form, retaining both indices. -/
def twoFormPullback (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Curvature4 L) (i j : Fin 4) : L :=
  ∑ a, ∑ b, (Q a i * Q b j) • skewExpand F a b

/-- The actual two-form on the independent-pair coordinates. -/
def orthogonalCurvature (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : Curvature4 L) : Curvature4 L :=
  fun p ↦ twoFormPullback Q.val F p.1.1 p.1.2

/-- The usual full covariant tensor pullback on every jet slot. -/
def orthogonalJet (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (J : Jet4 L) : Jet4 L
  | .inl p => orthogonalCurvature Q (curvaturePart J) p
  | .inr (.inl (i,p)) =>
    ∑ a, Q.val a i • twoFormPullback Q.val
      (fun q ↦ J (.inr (.inl (a,q)))) p.1.1 p.1.2
  | .inr (.inr (i,j,p)) =>
    ∑ a, ∑ b, (Q.val a i * Q.val b j) • twoFormPullback Q.val
      (fun q ↦ J (.inr (.inr (a,b,q)))) p.1.1 p.1.2

@[simp] theorem curvaturePart_orthogonalJet
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (J : Jet4 L) :
    curvaturePart (orthogonalJet Q J) = orthogonalCurvature Q (curvaturePart J) := rfl

/-- An individual coordinate-axis reflection as a native orthogonal matrix. -/
def axisReflection4 (k : Fin 4) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨Matrix.diagonal (axisSign k), by
    rw [Matrix.mem_orthogonalGroup_iff,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp [axisSign]
      split_ifs <;> norm_num
    · simp [h]⟩

/-- The actual orthogonal matrix used for coordinate reindexing. -/
def coordinatePermutation4 (σ : Equiv.Perm (Fin 4)) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨(σ⁻¹).permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff,Matrix.transpose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

private theorem axisReflection4_apply (k a i : Fin 4) :
    (axisReflection4 k).val a i = if a=i then axisSign k i else 0 := by
  change Matrix.diagonal (axisSign k) a i = _
  by_cases h : a=i
  · subst a; simp
  · simp [h]

private theorem coordinatePermutation4_apply (σ : Equiv.Perm (Fin 4)) (a i : Fin 4) :
    (coordinatePermutation4 σ).val a i = if a=σ i then 1 else 0 := by
  change (σ⁻¹).permMatrix ℝ a i = _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Equiv.eq_symm_apply, eq_comm]

private theorem twoFormPullback_monomial
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 4 → Fin 4) (d : Fin 4 → ℝ)
    (hQ : ∀ a i, Q a i = if a=f i then d i else 0)
    (F : Curvature4 L) (i j : Fin 4) :
    twoFormPullback Q F i j = (d i*d j) • skewExpand F (f i) (f j) := by
  unfold twoFormPullback
  simp [hQ,ite_mul,mul_ite,ite_smul]

/-- The literal reflection of the covariant jet agrees with the full
orthogonal tensor pullback by its axis-reflection matrix. -/
theorem orthogonalJet_axisReflection4 (k : Fin 4) (J : Jet4 L) :
    orthogonalJet (axisReflection4 k) J = reflectJet k J := by
  have h := twoFormPullback_monomial (L := L) (axisReflection4 k).val id (axisSign k)
    (axisReflection4_apply k)
  funext s
  rcases s with p | (⟨i,p⟩ | ⟨i,j,p⟩)
  · change twoFormPullback (axisReflection4 k).val (curvaturePart J) p.1.1 p.1.2 = _
    rw [h]
    simp [reflectJet,reflectCurvature,pairSign,skewExpand_lt _ p.property]
  · simp only [orthogonalJet,reflectJet]
    simp_rw [axisReflection4_apply,h, id,skewExpand_lt _ p.property]
    simp [ite_smul,smul_smul,pairSign]
  · simp only [orthogonalJet,reflectJet]
    simp_rw [axisReflection4_apply,h,id,skewExpand_lt _ p.property]
    simp [ite_mul,mul_ite,ite_smul,smul_smul,pairSign,mul_assoc]

/-- The literal coordinate permutation of the covariant jet agrees
with full orthogonal tensor pullback by its permutation matrix. -/
theorem orthogonalJet_coordinatePermutation4 (σ : Equiv.Perm (Fin 4)) (J : Jet4 L) :
    orthogonalJet (coordinatePermutation4 σ) J = permuteJet σ J := by
  have h := twoFormPullback_monomial (L := L) (coordinatePermutation4 σ).val σ (fun _ ↦ 1)
    (coordinatePermutation4_apply σ)
  funext s
  rcases s with p | (⟨i,p⟩ | ⟨i,j,p⟩)
  · change twoFormPullback (coordinatePermutation4 σ).val (curvaturePart J) p.1.1 p.1.2 = _
    rw [h]; simp [permuteJet,permuteCurvature]
  · simp only [orthogonalJet,permuteJet]
    simp_rw [coordinatePermutation4_apply,h]
    simp [ite_smul]
  · simp only [orthogonalJet,permuteJet]
    simp_rw [coordinatePermutation4_apply,h]
    simp [mul_ite,ite_smul]

private theorem twoFormPullback_swap (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Curvature4 L) (i j : Fin 4) :
    twoFormPullback Q F j i = -twoFormPullback Q F i j := by
  unfold twoFormPullback
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [skewExpand_swap,smul_neg,mul_comm (Q b j)]

private theorem twoFormPullback_self (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Curvature4 L) (i : Fin 4) : twoFormPullback Q F i i = 0 := by
  have h := twoFormPullback_swap Q F i i
  have h' : (2 : ℝ) • twoFormPullback Q F i i = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

/-- The reconstructed antisymmetric matrix of the pullback is
exactly the full transformation on both covariant indices. -/
theorem skewExpand_orthogonalCurvature (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : Curvature4 L) (i j : Fin 4) :
    skewExpand (orthogonalCurvature Q F) i j = twoFormPullback Q.val F i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [skewExpand_lt _ hij]; rfl
  · rw [skewExpand_self, twoFormPullback_self]
  · rw [skewExpand_gt _ hji]
    change -twoFormPullback Q.val F j i = _
    rw [twoFormPullback_swap,neg_neg]

private theorem orthogonal_one_index
    (G : LinearMap.BilinForm ℝ L) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (u : Fin 4 → L) :
    (∑ i, G (∑ a, Q.val a i • u a) (∑ b, Q.val b i • u b)) =
      ∑ a, G (u a) (u a) := by
  have hQ := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp Q.property
  have hrow (a b : Fin 4) :
      ∑ i, Q.val a i * Q.val b i = if a=b then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun A ↦ A a b) hQ
  calc
    (∑ i, G (∑ a, Q.val a i • u a) (∑ b, Q.val b i • u b)) =
        ∑ i, ∑ a, ∑ b, (Q.val a i * Q.val b i) * G (u a) (u b) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, ∑ b, (∑ i, Q.val a i * Q.val b i) * G (u a) (u b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
    _ = ∑ a, G (u a) (u a) := by
      simp [hrow,ite_mul]

private theorem twoFormPullback_contraction (G : LinearMap.BilinForm ℝ L)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : Curvature4 L) :
    (∑ i, ∑ j, G (twoFormPullback Q.val F i j) (twoFormPullback Q.val F i j)) =
      ∑ i, ∑ j, G (skewExpand F i j) (skewExpand F i j) := by
  have hsum (i j : Fin 4) : twoFormPullback Q.val F i j =
      ∑ a, Q.val a i • (∑ b, Q.val b j • skewExpand F a b) := by
    unfold twoFormPullback
    simp [Finset.smul_sum,smul_smul]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  calc
    (∑ j, ∑ i, G (∑ a, Q.val a i • ∑ b, Q.val b j • skewExpand F a b)
      (∑ a, Q.val a i • ∑ b, Q.val b j • skewExpand F a b)) =
      ∑ j, ∑ a, G (∑ b, Q.val b j • skewExpand F a b)
        (∑ b, Q.val b j • skewExpand F a b) := by
      apply Finset.sum_congr rfl
      intro j _
      exact orthogonal_one_index G Q (fun a ↦ ∑ b, Q.val b j • skewExpand F a b)
    _ = ∑ a, ∑ j, G (∑ b, Q.val b j • skewExpand F a b)
        (∑ b, Q.val b j • skewExpand F a b) := Finset.sum_comm
    _ = ∑ i, ∑ j, G (skewExpand F i j) (skewExpand F i j) := by
      apply Finset.sum_congr rfl
      intro a _
      exact orthogonal_one_index G Q (fun b ↦ skewExpand F a b)

omit [AddCommGroup L] [Module ℝ L] in
private theorem univ_pair4 :
    (Finset.univ : Finset PlaneAxes) =
      {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
       ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩} := by decide

private theorem full_contraction_eq_twice (G : LinearMap.BilinForm ℝ L) (F : Curvature4 L) :
    (∑ i : Fin 4, ∑ j : Fin 4, G (skewExpand F i j) (skewExpand F i j)) =
      2 * ∑ p : PlaneAxes, G (F p) (F p) := by
  classical
  rw [univ_pair4]
  norm_num [Fin.sum_univ_succ,skewExpand]
  ring

/-- The actual squared invariant color contraction of a two-form
is invariant under every orthogonal change of the four coordinates. -/
theorem curvature_contraction_orthogonal (G : LinearMap.BilinForm ℝ L)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : Curvature4 L) :
    (∑ p, G (orthogonalCurvature Q F p) (orthogonalCurvature Q F p)) =
      ∑ p, G (F p) (F p) := by
  have h := twoFormPullback_contraction G Q F
  simp_rw [← skewExpand_orthogonalCurvature Q F] at h
  rw [full_contraction_eq_twice,full_contraction_eq_twice] at h
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
