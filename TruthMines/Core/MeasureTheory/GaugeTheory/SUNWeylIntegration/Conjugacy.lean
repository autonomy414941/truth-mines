module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.TraceWords
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Data.Fintype.Card

/-! # Signed traces separate the actual special-unitary conjugacy classes

Equality of all nonnegative power sums determines each eigenvalue
multiplicity by polynomial interpolation at the finite union of spectra,
including repeated eigenvalues. A matching of the fibers gives the
permutation, whose matrix is special-unitarily adjusted by a phase.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Polynomial
open Finset Matrix Polynomial
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

open TruthMines.Core.LinearAlgebra

variable {N : ℕ}

private theorem equal_polynomial_sums (x y : Fin N → ℂ)
    (h : ∀ n : ℕ, (∑ i, x i ^ n) = ∑ i, y i ^ n) (p : ℂ[X]) :
    (∑ i, p.eval (x i)) = ∑ i, p.eval (y i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,Finset.sum_add_distrib,hp,hq]
  | monomial n c =>
    simp only [eval_monomial,← Finset.mul_sum,h n]

private theorem interpolation_eval (S : Finset ℂ) (z w : ℂ) (hw : w ∈ S) :
    (∏ u ∈ S.erase z, (C (z-u)⁻¹ * (X-C u)) : ℂ[X]).eval w =
      if w=z then 1 else 0 := by
  rw [eval_prod]
  by_cases hwz : w=z
  · subst w
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro u hu
    have hne : z-u ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hu).1.symm
    simp [hne]
  · rw [ite_eq_right hwz]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwz,hw⟩)
    simp

/-- Equality of all nonnegative power sums gives an exact permutation of finite spectra, including repetitions. -/
theorem exists_perm_of_power_sums (x y : Fin N → ℂ)
    (h : ∀ n : ℕ, (∑ i, x i ^ n) = ∑ i, y i ^ n) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, y (σ i) = x i := by
  classical
  let S := Finset.univ.image x ∪ Finset.univ.image y
  have hx (i : Fin N) : x i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hy (i : Fin N) : y i ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
  have hcard (z : ℂ) : Fintype.card {i // x i=z} = Fintype.card {i // y i=z} := by
    have he := equal_polynomial_sums x y h (∏ u ∈ S.erase z, C (z-u)⁻¹ * (X-C u))
    simp only [interpolation_eval S z _ (hx _),interpolation_eval S z _ (hy _)] at he
    simp only [Fintype.card_subtype]
    rw [← Nat.cast_inj (R := ℂ)]
    simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] using he
  let e (z : ℂ) := Fintype.equivOfCardEq (hcard z)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

private theorem perm_diagonal (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂ) :
    σ.permMatrix ℂ * Matrix.diagonal d * (σ.permMatrix ℂ)ᴴ =
      Matrix.diagonal (fun i => d (σ i)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.conjTranspose_permMatrix,
    Matrix.permMatrix_mulVec]
  funext i
  simp [Function.comp_def,Matrix.permMatrix_mulVec,Matrix.mulVec_diagonal]

private theorem torus_conjugate_of_power_sums (hN : 0 < N) (t u : Torus N)
    (h : ∀ n : ℕ, (∑ i, coord t i ^ n) = ∑ i, coord u i ^ n) :
    ∃ v : SUN N, t.val = v * u.val * v⁻¹ := by
  obtain ⟨σ,hσ⟩ := exists_perm_of_power_sums _ _ h
  let P := TruthMines.Core.LinearAlgebra.permUnitary σ⁻¹
  have hP : P.val = σ.permMatrix ℂ := by
    simp [P,TruthMines.Core.LinearAlgebra.permUnitary,Matrix.permMatrixHom_apply]
  obtain ⟨z,v,hz,he⟩ := SUNSchurWeingarten.scalar_times_sun hN P.prop
  have hc : t.val.val = P.val * u.val.val * P.valᴴ := by
    rw [hP,matrix_eq_diagonal t,matrix_eq_diagonal u,perm_diagonal]
    congr 1
    funext i
    exact (hσ i).symm
  refine ⟨v,Subtype.ext ?_⟩
  change t.val.val = v.val * u.val.val * v.valᴴ
  rw [hc,he,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h1 : z * star z = 1 := by rw [complex_mul_star_eq_norm_sq,hz]; norm_num
  rw [h1,one_smul]

/-- Equality of all nonnegative signed trace powers implies equality
of every continuous class function, on the actual group SU(N). -/
theorem class_eq_of_trace_eq (hN : 0 < N) (f : C(SUN N,ℂ)) (hf : CompactHarmonic.IsCentral f)
    (g h : SUN N) (he : ∀ n : ℕ, tracePower (n:ℤ) g = tracePower (n:ℤ) h) :
    f g = f h := by
  rw [isCentral_iff_conj_apply] at hf
  obtain ⟨v,t,hg⟩ := exists_torus_conjugate hN g
  obtain ⟨w,u,hh⟩ := exists_torus_conjugate hN h
  have ht (n : ℕ) : (∑ i, coord t i ^ n) = ∑ i, coord u i ^ n := by
    have e := he n
    rw [hg,hh,tracePower_conjugate,tracePower_conjugate] at e
    change ((t.val^(n:ℤ)).val).trace = ((u.val^(n:ℤ)).val).trace at e
    rw [← Subgroup.coe_zpow,← Subgroup.coe_zpow,matrix_eq_diagonal, matrix_eq_diagonal,
      Matrix.trace_diagonal,Matrix.trace_diagonal] at e
    simp_rw [coord_zpow] at e
    simpa only [zpow_natCast] using e
  obtain ⟨a,ha⟩ := torus_conjugate_of_power_sums hN t u ht
  rw [hg,hh,hf,hf,ha,hf]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
