/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SkolemNoether
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Matrix invariants of split central simple algebras

A finite Galois automorphism acting entrywise on a splitting
matrix of a base element differs from it by a single conjugation
independent of the element. This is the genuine semilinear descent
of the chosen split algebra via Skolem–Noether.
-/

@[expose] public noncomputable section
open scoped TensorProduct
open TensorProduct

namespace TruthMines.Core.Algebra.CentralSimple

universe u v
variable {K E : Type u} [Field K] [Field E] [Algebra K E]
variable {A : Type v} [Ring A] [Algebra K A] {n : ℕ}

/-- The actual embedding into the split matrix algebra, obtained
by scalar extension and the given splitting isomorphism. -/
def splitMatrixHom (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    A →ₐ[K] Matrix (Fin n) (Fin n) E :=
  (e.restrictScalars K).toAlgHom.comp Algebra.TensorProduct.includeRight

@[simp] theorem splitMatrixHom_apply (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    splitMatrixHom e a = e (1 ⊗ₜ[K] a) := rfl

/-- Galois coefficient action on the actual split matrices is
inner relative to the image of the base algebra, with a uniform
conjugating matrix for all its elements. -/
theorem splitMatrixHom_exists_galois_conjugator [NeZero n]
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (g : E ≃ₐ[K] E) :
    ∃ U : (Matrix (Fin n) (Fin n) E)ˣ, ∀ a : A,
      (splitMatrixHom e a).map g = (U : Matrix (Fin n) (Fin n) E) *
        splitMatrixHom e a * (↑U⁻¹ : Matrix (Fin n) (Fin n) E) := by
  let M := Matrix (Fin n) (Fin n) E
  let t : (E ⊗[K] A) ≃ₐ[K] (E ⊗[K] A) :=
    Algebra.TensorProduct.congr g (AlgEquiv.refl : A ≃ₐ[K] A)
  let θ : M ≃ₐ[K] M :=
    ((e.restrictScalars K).symm.trans t).trans (e.restrictScalars K)
  let γ : M ≃ₐ[K] M := g.mapMatrix
  have ht (z : E) : t (algebraMap E (E ⊗[K] A) z) =
      algebraMap E (E ⊗[K] A) (g z) := by
    change t (z ⊗ₜ[K] (1:A)) = g z ⊗ₜ[K] (1:A)
    simp [t,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul]
  have hθ (z : E) : θ (algebraMap E M z) = algebraMap E M (g z) := by
    change e (t (e.symm (algebraMap E M z))) = _
    rw [e.symm.commutes,ht,e.commutes]
  have hγ (z : E) : γ (algebraMap E M z) = algebraMap E M (g z) := by
    change Matrix.map (algebraMap E M z) g = _
    simp only [M,Matrix.algebraMap_eq_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.map_apply,h]
  let φ : M ≃ₐ[E] M := AlgEquiv.ofRingEquiv
    (f := (θ.symm.trans γ).toRingEquiv) (by
      intro z
      change γ (θ.symm (algebraMap E M z)) = _
      have hz : θ.symm (algebraMap E M z) = algebraMap E M (g.symm z) := by
        apply θ.injective
        rw [θ.apply_symm_apply,hθ,g.apply_symm_apply]
      rw [hz,hγ,g.apply_symm_apply])
  have hfix (a : A) : θ (splitMatrixHom e a) = splitMatrixHom e a := by
    rw [splitMatrixHom_apply]
    change e (t (e.symm (e (1 ⊗ₜ[K] a)))) = _
    simp [t,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul]
  obtain ⟨U,hU⟩ := skolemNoether_algEquiv φ
  refine ⟨U,fun a => ?_⟩
  have he : θ.symm (splitMatrixHom e a) = splitMatrixHom e a :=
    θ.symm_apply_eq.mpr (hfix a).symm
  change γ (splitMatrixHom e a) = _
  calc
    _ = φ (splitMatrixHom e a) := by change _ = γ (θ.symm (splitMatrixHom e a)); rw [he]
    _ = _ := hU _

/-- The characteristic polynomial of the actual splitting matrix
is fixed coefficientwise by a Galois automorphism. -/
theorem splitMatrixHom_charpoly_map [NeZero n]
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (g : E ≃ₐ[K] E) (a : A) :
    ((splitMatrixHom e a).charpoly).map g.toRingHom = (splitMatrixHom e a).charpoly := by
  obtain ⟨U,hU⟩ := splitMatrixHom_exists_galois_conjugator e g
  rw [← Matrix.charpoly_map]
  change ((splitMatrixHom e a).map g).charpoly = _
  rw [hU a,Matrix.charpoly_mul_comm,← mul_assoc,Units.inv_mul,one_mul]

end TruthMines.Core.Algebra.CentralSimple
