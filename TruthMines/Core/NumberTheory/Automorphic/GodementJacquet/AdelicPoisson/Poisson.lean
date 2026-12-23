-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Growth
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.ArithmeticMatrixFourier
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Adelic matrix Poisson summation

The character is the arithmetic character on minus the matrix trace.
The measure is the actual entrywise product of the self-dual adelic
Haar measure. Both rational matrix sums converge absolutely.
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure NumberField Set
open TruthMines.Core.NumberTheory.Arith
open scoped Classical ENNReal Topology

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable {I K : Type*} [Fintype I] [Field K] [NumberField K]

private theorem vecFourier_add {f g : (I → Adele K) → ℂ}
    (hf : Integrable f (dxVec I K)) (hg : Integrable g (dxVec I K)) :
    vecFourier I K (f + g) = vecFourier I K f + vecFourier I K g := by
  funext y
  let p (x : I → Adele K) := Adele.psi (-(∑ i, y i * x i))
  have hp : AEStronglyMeasurable p (dxVec I K) :=
    (Adele.continuous_psi.comp ((continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).neg)).aestronglyMeasurable
  have hf' : Integrable (fun x => f x * p x) (dxVec I K) := hf.mono
    (hf.1.mul hp) (by filter_upwards [] with x; simp [p])
  have hg' : Integrable (fun x => g x * p x) (dxVec I K) := hg.mono
    (hg.1.mul hp) (by filter_upwards [] with x; simp [p])
  change (∫ x, (f x + g x) * p x ∂dxVec I K) = _
  simp only [add_mul, Pi.add_apply]
  exact integral_add hf' hg'

private theorem vecFourier_smul (c : ℂ) (f : (I → Adele K) → ℂ) :
    vecFourier I K (c • f) = c • vecFourier I K f := by
  ext y
  simp [vecFourier, smul_eq_mul, mul_assoc, integral_const_mul]


theorem schwartzBruhat_integrable {f : (I → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat I K) :
    Integrable f (dxVec I K) := by
  refine Submodule.span_induction (p := fun F _ => Integrable F (dxVec I K)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨T,rfl⟩
    exact T.integrable
  · exact integrable_zero _ _ _
  · intro f g _ _ hf hg
    exact hf.add hg
  · intro c f _ hf
    exact hf.smul c

private lemma vecFourier_zero : vecFourier I K (0 : (I → Adele K) → ℂ) = 0 := by
  ext x
  simp [vecFourier]

/-- The integral transform maps the entire Schwartz–Bruhat space to itself. -/
theorem vecFourier_mem {f : (I → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat I K) :
    vecFourier I K f ∈ SchwartzBruhat I K := by
  refine Submodule.span_induction (p := fun F _ => vecFourier I K F ∈ SchwartzBruhat I K)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨T,rfl⟩
    rw [← T.hat_eval]
    exact Submodule.subset_span ⟨_,rfl⟩
  · rw [vecFourier_zero]
    exact Submodule.zero_mem _
  · intro F G hF hG hF' hG'
    rw [vecFourier_add (schwartzBruhat_integrable hF) (schwartzBruhat_integrable hG)]
    exact Submodule.add_mem _ hF' hG'
  · intro c F _ hF
    rw [vecFourier_smul]
    exact Submodule.smul_mem _ c hF

/-- Fourier inversion with the arithmetic additive character and its self-dual Haar. -/
theorem vecFourier_inversion {f : (I → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat I K) :
    vecFourier I K (vecFourier I K f) = fun x => f (-x) := by
  refine Submodule.span_induction
    (p := fun F _ => vecFourier I K (vecFourier I K F) = fun x => F (-x))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨T,rfl⟩
    rw [← T.hat_eval, ← T.hat.hat_eval]
    exact funext T.hat_hat_eval
  · rw [vecFourier_zero, vecFourier_zero]
    rfl
  · intro F G hF hG hF' hG'
    rw [vecFourier_add (schwartzBruhat_integrable hF) (schwartzBruhat_integrable hG),
      vecFourier_add (schwartzBruhat_integrable (vecFourier_mem hF))
        (schwartzBruhat_integrable (vecFourier_mem hG)), hF', hG']
    rfl
  · intro c F _ hF
    rw [vecFourier_smul, vecFourier_smul, hF]
    rfl

private theorem RestrictedTest.poisson (T : RestrictedTest I K) :
    vecTraceSum I K T.eval = vecTraceSum I K (vecFourier I K T.eval) := by
  have hHat := T.hat_eval
  refine vecPoisson_of_fourier_inversion I K T.integrable T.continuous
    (hHat ▸ T.hat.integrable) (hHat ▸ T.hat.continuous)
    T.period_continuous (hHat ▸ T.hat.period_continuous)
    T.absolute_sum.of_norm (hHat ▸ T.hat.absolute_sum.of_norm) ?_
  intro y
  rw [← hHat, ← T.hat.hat_eval, T.hat_hat_eval]
  congr 1
  ext i
  simp [diagVec]

private theorem absolute_add {J : Type*} {f g : J → ℂ}
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun x => ‖g x‖)) :
    Summable (fun x => ‖(f+g) x‖) :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => norm_add_le (f x) (g x))

private theorem absolute_smul {J : Type*} {f : J → ℂ} (c : ℂ)
    (hf : Summable (fun x => ‖f x‖)) : Summable (fun x => ‖(c • f) x‖) := by
  simpa only [Pi.smul_apply, norm_smul] using hf.mul_left ‖c‖

theorem vector_poisson {f : (I → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat I K) :
    Summable (fun x : I → K => ‖f (diagVec I K x)‖) ∧
      Summable (fun x : I → K => ‖vecFourier I K f (diagVec I K x)‖) ∧
      vecTraceSum I K f = vecTraceSum I K (vecFourier I K f) := by
  let P (F : (I → Adele K) → ℂ) : Prop :=
    Integrable F (dxVec I K) ∧
    Summable (fun x : I → K => ‖F (diagVec I K x)‖) ∧
    Summable (fun x : I → K => ‖vecFourier I K F (diagVec I K x)‖) ∧
    vecTraceSum I K F = vecTraceSum I K (vecFourier I K F)
  suffices h : P f from h.2
  refine Submodule.span_induction (p := fun F _ => P F) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨T,rfl⟩
    exact ⟨T.integrable, T.absolute_sum, T.hat_eval ▸ T.hat.absolute_sum, T.poisson⟩
  · have e : vecFourier I K (0 : (I → Adele K) → ℂ) = 0 := by
      ext x
      simp [vecFourier]
    simp [P,e]
  · intro F G hF hG pF pG
    have e := vecFourier_add pF.1 pG.1
    refine ⟨pF.1.add pG.1, absolute_add pF.2.1 pG.2.1,
      e.symm ▸ absolute_add pF.2.2.1 pG.2.2.1, ?_⟩
    simp only [e, vecTraceSum, Pi.add_apply]
    rw [pF.2.1.of_norm.tsum_add pG.2.1.of_norm, pF.2.2.1.of_norm.tsum_add pG.2.2.1.of_norm]
    exact congrArg₂ (· + ·) pF.2.2.2 pG.2.2.2
  · intro c F hF pF
    have e := vecFourier_smul (I := I) (K := K) c F
    refine ⟨pF.1.smul c, absolute_smul c pF.2.1,
      e.symm ▸ absolute_smul c pF.2.2.1, ?_⟩
    unfold vecTraceSum
    simp only [e, Pi.smul_apply, smul_eq_mul, tsum_mul_left]
    exact congrArg (c * ·) pF.2.2.2

end

section Matrix

noncomputable section

variable (n : ℕ) (K : Type*) [Field K] [NumberField K]

abbrev MatrixAdeles := Matrix (Fin n) (Fin n) (Adele K)

def matrixEntries :
    MatrixAdeles n K ≃ᵐ (Fin n × Fin n → Adele K) :=
  flatten (I := Fin n) (J := Fin n) (β := fun _ _ => Adele K)

/-- The arithmetic additive Haar measure on matrices, in row/column coordinates. -/
def matrixMeasure : Measure (MatrixAdeles n K) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => Adele.dx K

private lemma matrixEntries_preserving :
    MeasurePreserving (matrixEntries n K) (matrixMeasure n K) (dxVec (Fin n × Fin n) K) :=
  flatten_measurePreserving (I := Fin n) (J := Fin n) (fun _ _ => Adele.dx K)

/-- Matrix Schwartz–Bruhat tests transported along the genuine entry equivalence. -/
def MatrixSchwartzBruhat (Φ : MatrixAdeles n K → ℂ) : Prop :=
  (fun z => Φ ((matrixEntries n K).symm z)) ∈ SchwartzBruhat (Fin n × Fin n) K

/-- The true global trace transform, with no rank restriction on the integration variable. -/
def matrixFourier (Φ : MatrixAdeles n K → ℂ) (Y : MatrixAdeles n K) : ℂ :=
  ∫ X, Φ X * Adele.psi (-Matrix.trace (X * Y)) ∂matrixMeasure n K

private lemma trace_as_dot {R : Type*} [CommSemiring R] (X Y : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (X * Y) = ∑ p : Fin n × Fin n, Y p.2 p.1 * X p.1 p.2 := by
  change (∑ i, (X * Y) i i) = _
  simp only [Fintype.sum_prod_type, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma matrixFourier_entries (Φ : MatrixAdeles n K → ℂ) (Y : MatrixAdeles n K) :
    matrixFourier n K Φ Y =
      vecFourier (Fin n × Fin n) K (fun z => Φ ((matrixEntries n K).symm z))
        (matrixEntries n K Y.transpose) := by
  let e := matrixEntries n K
  let f (x : Fin n × Fin n → Adele K) := Φ (e.symm x) *
    Adele.psi (-(∑ p, e Y.transpose p * x p))
  calc
    _ = ∫ X, f (e X) ∂matrixMeasure n K := by
      apply integral_congr_ae
      filter_upwards [] with X
      change Φ X * Adele.psi (-Matrix.trace (X * Y)) = f (e X)
      dsimp only [f]
      rw [e.symm_apply_apply, trace_as_dot]
      rfl
    _ = _ := (matrixEntries_preserving n K).integral_comp e.measurableEmbedding f

/-- The entries of a local matrix in the same ordering as the global matrix. -/
abbrev placeMatrixEntries (v : Place K) :
    Matrix (Fin n) (Fin n) v.Completion ≃ᵐ (Fin n × Fin n → v.Completion) :=
  flatten (I := Fin n) (J := Fin n) (β := fun _ _ => v.Completion)

/-- The finite vector operator is exactly the existing local matrix trace
operator, after identifying the entries and transposing the dual vector. -/
theorem placeMatrixTraceFourier_entries (v : Place K)
    (Φ : Matrix (Fin n) (Fin n) v.Completion → ℂ) (Y : Matrix (Fin n) (Fin n) v.Completion) :
    placeMatrixTraceFourier n v Φ Y =
      localVecFourier v (fun z => Φ ((placeMatrixEntries n K v).symm z))
        (placeMatrixEntries n K v Y.transpose) := by
  let e := placeMatrixEntries n K v
  let f (x : Fin n × Fin n → v.Completion) := Φ (e.symm x) * v.psi (-(∑ p, e Y.transpose p * x p))
  have h : MeasurePreserving e (placeMatrixSelfDualMeasure n v)
      (localVectorMeasure (Fin n × Fin n) K v) := flatten_measurePreserving (fun _ _ => v.dx)
  calc
    _ = ∫ X, f (e X) ∂placeMatrixSelfDualMeasure n v := by
      apply integral_congr_ae
      filter_upwards [] with X
      dsimp only [f]
      rw [mul_comm, e.symm_apply_apply, trace_as_dot]
      rfl
    _ = _ := h.integral_comp e.measurableEmbedding f

/-- The Euler factorization with the original placewise matrix transforms.
The archimedean component remains a single joint Fourier transform. -/
theorem matrixFourier_factorization (T : RestrictedTest (Fin n × Fin n) K)
    (Y : MatrixAdeles n K) :
    matrixFourier n K (fun X => T.eval (matrixEntries n K X)) Y =
      archVectorFourier (Fin n × Fin n) K T.arch
        (fun w p => (Y p.2 p.1) (Place.inf w)) *
      ∏ᶠ w : FinPlace K, placeMatrixTraceFourier n (Place.fin w)
        (fun X => T.fin w (placeMatrixEntries n K (Place.fin w) X))
        (Y.map (Adele.eval (Place.fin w))) := by
  rw [matrixFourier_entries]
  simp only [MeasurableEquiv.apply_symm_apply, T.fourier_eval]
  congr 1
  apply finprod_congr
  intro w
  rw [placeMatrixTraceFourier_entries]
  simp only [MeasurableEquiv.apply_symm_apply]
  rfl

/-- The adelic matrix Poisson formula used in Godement–Jacquet: for every
Schwartz–Bruhat test the two full rational lattice sums agree absolutely. -/
theorem matrix_poisson (Φ : MatrixAdeles n K → ℂ) (hΦ : MatrixSchwartzBruhat n K Φ) :
    (Summable fun X : Matrix (Fin n) (Fin n) K =>
      ‖Φ (X.map (algebraMap K (Adele K)))‖) ∧
    (Summable fun X : Matrix (Fin n) (Fin n) K =>
      ‖matrixFourier n K Φ (X.map (algebraMap K (Adele K)))‖) ∧
    (∑' X : Matrix (Fin n) (Fin n) K, Φ (X.map (algebraMap K (Adele K)))) =
    ∑' X : Matrix (Fin n) (Fin n) K, matrixFourier n K Φ (X.map (algebraMap K (Adele K))) := by
  let e : Matrix (Fin n) (Fin n) K ≃ (Fin n × Fin n → K) :=
    ⟨fun X p => X p.1 p.2, fun x i j => x (i,j), fun _ => rfl, fun _ => rfl⟩
  let t : Matrix (Fin n) (Fin n) K ≃ Matrix (Fin n) (Fin n) K :=
    ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩
  let f := fun z => Φ ((matrixEntries n K).symm z)
  have h := vector_poisson (I := Fin n × Fin n) (K := K) (f := f) hΦ
  have h₁ (X : Matrix (Fin n) (Fin n) K) :
      Φ (X.map (algebraMap K (Adele K))) = f (diagVec (Fin n × Fin n) K (e X)) := rfl
  have h₂ (X : Matrix (Fin n) (Fin n) K) :
      matrixFourier n K Φ (X.map (algebraMap K (Adele K))) =
        vecFourier (Fin n × Fin n) K f (diagVec (Fin n × Fin n) K ((t.trans e) X)) :=
    matrixFourier_entries n K Φ _
  simp only [h₁,h₂]
  exact ⟨e.summable_iff.mpr h.1, (t.trans e).summable_iff.mpr h.2.1,
    (e.tsum_eq _).trans (h.2.2.trans ((t.trans e).tsum_eq _).symm)⟩

end
end Matrix

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
