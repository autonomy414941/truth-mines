module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Projection

/-!
# Finite projective images of idempotent matrices

This interface relates Mathlib's finite projective modules and its
matrix-to-linear-map equivalence. It does not assume a matrix
representability or an isomorphism classification theorem.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Matrix
noncomputable section
variable {R : Type*} [CommRing R]
variable {a b c : ℕ}

/-- The genuine finite projective module represented by a finite square
matrix is its image inside the finite free module. -/
abbrev matrixImage (p : Matrix (Fin a) (Fin a) R) := (Matrix.toLin' p).range

/-- An idempotent matrix fixes the elements of its image. -/
theorem matrixImage_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι R} (hp : p * p = p) (x : (Matrix.toLin' p).range) :
    Matrix.toLin' p x.val = x.val := by
  have h : IsIdempotentElem (Matrix.toLin' p) := by
    change (Matrix.toLin' p).comp (Matrix.toLin' p) = Matrix.toLin' p
    rw [← Matrix.toLin'_mul, hp]
  exact (LinearMap.IsIdempotentElem.mem_range_iff h).mp x.property

theorem matrixImage_finite (p : Matrix (Fin a) (Fin a) R) :
    Module.Finite R (matrixImage p) := inferInstance

theorem matrixImage_projective {p : Matrix (Fin a) (Fin a) R} (hp : p * p = p) :
    Module.Projective R (matrixImage p) := by
  let : Module.Projective R (Fin a → R) := Module.Projective.of_basis (Pi.basisFun R (Fin a))
  refine Module.Projective.of_split (matrixImage p).subtype (Matrix.toLin' p).rangeRestrict ?_
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact matrixImage_fixed hp x

/-- Every genuine finite projective module is the image of a finite
idempotent matrix over the base ring. -/
theorem exists_matrixImage_of_finiteProjective (R P : Type*) [CommRing R] [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] :
    ∃ (n : ℕ) (p : Matrix (Fin n) (Fin n) R), p * p = p ∧ Nonempty (matrixImage p ≃ₗ[R] P) := by
  obtain ⟨n, f, g, hf, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  let p := LinearMap.toMatrix' (g.comp f)
  have hpl : Matrix.toLin' p = g.comp f := Matrix.toLin'_toMatrix' _
  have hp : p * p = p := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hpl]
    apply LinearMap.ext
    intro x
    change g (f (g (f x))) = g (f x)
    exact congrArg g (congrArg (fun h : P →ₗ[R] P => h (f x)) hfg)
  have hr : (Matrix.toLin' p).range = g.range := by
    rw [hpl]
    exact LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr hf)
  exact ⟨n, p, hp, ⟨(LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective g hg).symm⟩⟩

/-- A rectangular matrix supported at the two ends by its image
idempotents acts as a genuine map between the two projective modules. -/
private def imageMap
    {q : Matrix (Fin b) (Fin b) R} (p : Matrix (Fin a) (Fin a) R)
    (u : Matrix (Fin b) (Fin a) R) (hqu : q * u = u) :
    matrixImage p →ₗ[R] matrixImage q :=
  ((Matrix.toLin' u).comp (matrixImage p).subtype).codRestrict (matrixImage q) (fun x =>
    ⟨Matrix.toLin' u x.val, by
      change Matrix.toLin' q (Matrix.toLin' u x.val) = Matrix.toLin' u x.val
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hqu]⟩)

/-- Supported rectangular inverse matrices give an isomorphism of their
genuine finite projective modules. -/
@[no_expose] def matrixImage_equivOfRectangular
    {p : Matrix (Fin a) (Fin a) R} {q : Matrix (Fin b) (Fin b) R}
    (hp : p * p = p) (hq : q * q = q)
    (u : Matrix (Fin b) (Fin a) R) (v : Matrix (Fin a) (Fin b) R)
    (hqu : q * u = u) (hpv : p * v = v) (huv : u * v = q) (hvu : v * u = p) :
    matrixImage p ≃ₗ[R] matrixImage q := by
  let f := imageMap p u hqu
  let g := imageMap q v hpv
  have hf : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change Matrix.toLin' u (Matrix.toLin' v x.val) = x.val
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, huv]
    exact matrixImage_fixed hq x
  have hg : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change Matrix.toLin' v (Matrix.toLin' u x.val) = x.val
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hvu]
    exact matrixImage_fixed hp x
  exact LinearEquiv.ofLinearMap f g hf hg

/-- Conversely, an isomorphism of the two genuine projective images
extends by their idempotents to supported inverse rectangular matrices. -/
theorem rects_of_matrixImage_equiv
    {p : Matrix (Fin a) (Fin a) R} {q : Matrix (Fin b) (Fin b) R}
    (hp : p * p = p) (hq : q * q = q) (e : matrixImage p ≃ₗ[R] matrixImage q) :
    ∃ (u : Matrix (Fin b) (Fin a) R) (v : Matrix (Fin a) (Fin b) R),
      u * p = u ∧ q * u = u ∧ p * v = v ∧ v * q = v ∧ u * v = q ∧ v * u = p := by
  let pL := Matrix.toLin' p
  let qL := Matrix.toLin' q
  let uL := (matrixImage q).subtype.comp (e.toLinearMap.comp pL.rangeRestrict)
  let vL := (matrixImage p).subtype.comp (e.symm.toLinearMap.comp qL.rangeRestrict)
  refine ⟨LinearMap.toMatrix' uL, LinearMap.toMatrix' vL, ?_⟩
  have hs (x : matrixImage p) : pL.rangeRestrict x.val = x := Subtype.ext (matrixImage_fixed hp x)
  have ht (x : matrixImage q) : qL.rangeRestrict x.val = x := Subtype.ext (matrixImage_fixed hq x)
  have h₁ : uL.comp pL = uL := by
    apply LinearMap.ext
    intro x
    change (e (pL.rangeRestrict (pL x))).val = (e (pL.rangeRestrict x)).val
    rw [show pL x = (pL.rangeRestrict x).val from rfl, hs]
  have h₂ : qL.comp uL = uL := by
    apply LinearMap.ext
    intro x
    exact matrixImage_fixed hq (e (pL.rangeRestrict x))
  have h₃ : pL.comp vL = vL := by
    apply LinearMap.ext
    intro x
    exact matrixImage_fixed hp (e.symm (qL.rangeRestrict x))
  have h₄ : vL.comp qL = vL := by
    apply LinearMap.ext
    intro x
    change (e.symm (qL.rangeRestrict (qL x))).val = (e.symm (qL.rangeRestrict x)).val
    rw [show qL x = (qL.rangeRestrict x).val from rfl, ht]
  have h₅ : uL.comp vL = qL := by
    apply LinearMap.ext
    intro x
    change (e (pL.rangeRestrict (e.symm (qL.rangeRestrict x)).val)).val = (qL.rangeRestrict x).val
    rw [hs, LinearEquiv.apply_symm_apply]
  have h₆ : vL.comp uL = pL := by
    apply LinearMap.ext
    intro x
    change (e.symm (qL.rangeRestrict (e (pL.rangeRestrict x)).val)).val = (pL.rangeRestrict x).val
    rw [ht, LinearEquiv.symm_apply_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Matrix.toLin'.injective <;> simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆

end
end TruthMines.Core.AlgebraicGeometry.Hodge
