module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.GroupLayer
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FixedSpan
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Matrix Hilbert 90 for the actual finite-field Frobenius

Turn the norm-one matrix into a semilinear cocycle on column vectors.
A basis of fixed columns gives the Lang equation in the genuine
matrix general linear group.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Set Module
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

/-- Scalar matrices commute with taking a matrix entrywise ring automorphism. -/
theorem matrixScalar_aut_comp {S : Type*} [CommRing S] {n : ℕ} (σ : S ≃+* S) :
    (algebraMap S (Matrix (Fin n) (Fin n) S)).comp σ.toRingHom =
      σ.toRingHom.mapMatrix.comp (algebraMap S (Matrix (Fin n) (Fin n) S)) := by
  apply RingHom.ext
  intro c
  ext i j
  change (algebraMap S (Matrix (Fin n) (Fin n) S) (σ c)) i j =
    ((algebraMap S (Matrix (Fin n) (Fin n) S) c).map σ.toRingHom) i j
  simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self]
  split <;> simp

section Coefficients

variable {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]

/-- Apply a coefficient automorphism to every entry of a genuine invertible matrix. -/
def glCoefficients (n : ℕ) : Gal(L/k) →* MulAut (GeneralLinearGroup (Fin n) L) where
  toFun σ := Units.mapEquiv (σ.toRingEquiv.mapMatrix.toMulEquiv)
  map_one' := by
    ext A : 1
    apply Units.ext
    ext i j
    rfl
  map_mul' σ τ := by
    ext A : 1
    apply Units.ext
    ext i j
    rfl

@[simp] theorem glCoefficients_entry (n : ℕ) (σ : Gal(L/k))
    (A : GeneralLinearGroup (Fin n) L) (i j : Fin n) :
    glCoefficients n σ A i j = σ (A i j) := rfl

@[simp] theorem glCoefficients_pow_entry (n : ℕ) (σ : Gal(L/k)) (m : ℕ)
    (A : GeneralLinearGroup (Fin n) L) (i j : Fin n) :
    (glCoefficients n σ ^ m) A i j = (σ ^ m) (A i j) := by
  rw [← map_pow, glCoefficients_entry]

end Coefficients

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private def semilinearMatrix (n : ℕ) (σ : Gal(L/k)) (A : GeneralLinearGroup (Fin n) L) :
    (Fin n → L) →+ (Fin n → L) :=
  (Matrix.mulVecLin (↑A : Matrix (Fin n) (Fin n) L)).toAddMonoidHom.comp
    { toFun := fun v i ↦ σ (v i)
      map_zero' := funext fun _ ↦ map_zero σ
      map_add' := fun v w ↦ funext fun i ↦ map_add σ (v i) (w i) }

private theorem semilinearMatrix_scalar (n : ℕ) (σ : Gal(L/k)) (A : GeneralLinearGroup (Fin n) L)
    (c : L) (v : Fin n → L) : semilinearMatrix n σ A (c • v) = σ c • semilinearMatrix n σ A v := by
  change Matrix.mulVecLin (↑A : Matrix (Fin n) (Fin n) L) (fun i ↦ σ ((c • v) i)) =
    σ c • Matrix.mulVecLin (↑A : Matrix (Fin n) (Fin n) L) (fun i ↦ σ (v i))
  have h : (fun i ↦ σ ((c • v) i)) = σ c • (fun i ↦ σ (v i)) := by
    funext i
    exact map_mul σ c (v i)
  rw [h, map_smul]

private theorem iterate_semilinearMatrix (n : ℕ) (σ : Gal(L/k))
    (A : GeneralLinearGroup (Fin n) L) (m : ℕ) (v : Fin n → L) :
    (semilinearMatrix n σ A : (Fin n → L) → (Fin n → L))^[m] v =
      (↑(twistedNorm (glCoefficients n σ) m A) : Matrix (Fin n) (Fin n) L) *ᵥ
        (fun i ↦ (σ ^ m) (v i)) := by
  induction m generalizing v with
  | zero => simp [twistedNorm]
  | succ m hm =>
    rw [Function.iterate_succ_apply, hm]
    change
      (↑(twistedNorm (glCoefficients n σ) m A) : Matrix (Fin n) (Fin n) L) *ᵥ
        (fun j ↦ (σ ^ m) (((↑A : Matrix (Fin n) (Fin n) L) *ᵥ (fun i ↦ σ (v i))) j)) = _
    have he :
        (fun j ↦ (σ ^ m) (((↑A : Matrix (Fin n) (Fin n) L) *ᵥ (fun i ↦ σ (v i))) j)) =
        (↑((glCoefficients n σ ^ m) A) : Matrix (Fin n) (Fin n) L) *ᵥ
          (fun i ↦ (σ ^ (m + 1)) (v i)) := by
      funext j
      change (σ ^ m).toRingHom (((↑A : Matrix (Fin n) (Fin n) L) *ᵥ
        (fun i ↦ σ (v i))) j) = _
      rw [RingHom.map_mulVec (σ ^ m).toRingHom, ← map_pow, pow_succ]
      rfl
    rw [he, mulVec_mulVec]
    rfl

/-- Matrix Hilbert 90, in the orientation used by the Shintani norm:
the actual Frobenius cocycle norm being one gives a Lang witness. -/
theorem finiteField_matrix_hilbert90 [Fintype k] [Finite L] (n : ℕ)
    (A : GeneralLinearGroup (Fin n) L)
    (hN : twistedNorm (glCoefficients n (FiniteField.frobeniusAlgEquivOfAlgebraic k L))
      (Module.finrank k L) A = 1) :
    ∃ a : GeneralLinearGroup (Fin n) L,
      glCoefficients n (FiniteField.frobeniusAlgEquivOfAlgebraic k L) a = a * A := by
  classical
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  let d := Module.finrank k L
  let T := semilinearMatrix n σ A
  let V := Fin n → L
  have hσ : σ ^ d = 1 := by
    change (FiniteField.frobeniusAlgEquivOfAlgebraic k L) ^ Module.finrank k L = 1
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k L]
    exact pow_orderOf_eq_one σ
  have hTd (v : V) : (T : V → V)^[d] v = v := by
    change (semilinearMatrix n σ A : V → V)^[d] v = v
    rw [iterate_semilinearMatrix, hN, hσ]
    simp
  let S : Set V := {v | T v = v}
  have hS : Submodule.span L S = ⊤ :=
    span_fixed_eq_top_of_finiteField_frobenius T (semilinearMatrix_scalar n σ A) hTd
  have hn : Module.finrank L (Submodule.span L S) = n := by
    rw [hS, finrank_top]
    simp [V]
  obtain ⟨g, hg, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq L S
  let e := (finCongr hn).symm
  let f := g ∘ e
  have hf (i : Fin n) : T (f i) = f i := hg (e i)
  have hs : Submodule.span L (range f) = ⊤ := by
    change Submodule.span L (range (g ∘ e)) = ⊤
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ, hspan, hS]
  let b : Basis (Fin n) L V := Basis.mk (hli.comp e e.injective) (by rw [hs])
  have hb (i : Fin n) : b i = f i := by simp [b, f]
  let e₀ := Pi.basisFun L (Fin n)
  let B : GeneralLinearGroup (Fin n) L :=
    ⟨e₀.toMatrix b, b.toMatrix e₀,
      (e₀.toMatrix_mul_toMatrix b e₀).trans e₀.toMatrix_self,
      (b.toMatrix_mul_toMatrix e₀ b).trans b.toMatrix_self⟩
  have hB (i j : Fin n) : B i j = f j i := by
    change e₀.repr (b j) i = f j i
    rw [hb]
    simp [e₀]
  have hFix : A * glCoefficients n σ B = B := by
    apply Units.ext
    ext i j
    change (∑ t, A i t * σ (B t j)) = B i j
    simp only [hB]
    have hv := congrFun (hf j) i
    change (∑ t, A i t * σ (f j t)) = f j i at hv
    exact hv
  have he : glCoefficients n σ B = A⁻¹ * B := by
    calc
      glCoefficients n σ B = A⁻¹ * (A * glCoefficients n σ B) := by
        simp [← mul_assoc]
      _ = _ := by rw [hFix]
  exact ⟨B⁻¹, by rw [map_inv, he, _root_.mul_inv_rev, inv_inv]⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani
