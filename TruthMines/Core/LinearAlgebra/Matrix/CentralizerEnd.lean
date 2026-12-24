/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.CyclicMatrixForm

/-!
# Matrix centralizers and polynomial module endomorphisms

The full commutant of an actual square matrix identifies with the
endomorphism ring of its polynomial module via the actual coordinate action.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Module Polynomial

namespace TruthMines.Core.LinearAlgebra.CyclicModules
variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]

abbrev Centralizer (u : Matrix κ κ R) := Subalgebra.centralizer R ({u} : Set _)

theorem centralizer_commutes (u : Matrix κ κ R) (a : Centralizer u) :
    Commute a.val u := by
  change a.val * u = u * a.val
  exact (((Subalgebra.mem_centralizer_iff R).mp a.property) u (by simp)).symm

def centralizerEnd (u : Matrix κ κ R) (a : Centralizer u) :
    Module.End R[X] (MatrixModule u) :=
  LinearMap.ofAEval (Matrix.toLin' u)
    ((Module.AEval'.of (Matrix.toLin' u)).toLinearMap.comp (Matrix.toLin' a.val))
    (fun v => by
      change (Module.AEval'.of (Matrix.toLin' u)) (Matrix.toLin' a.val (Matrix.toLin' u v)) =
        (Polynomial.X : R[X]) • (Module.AEval'.of (Matrix.toLin' u)) (Matrix.toLin' a.val v)
      rw [Module.AEval'.X_smul_of,← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,
        (centralizer_commutes u a).eq])

@[simp] theorem centralizerEnd_apply (u : Matrix κ κ R) (a : Centralizer u) (v : κ → R) :
    centralizerEnd u a ((Module.AEval'.of (Matrix.toLin' u)) v) =
      (Module.AEval'.of (Matrix.toLin' u)) (Matrix.toLin' a.val v) := by
  simp [centralizerEnd,LinearMap.ofAEval]

def centralizerEndHom (u : Matrix κ κ R) :
    Centralizer u →+* Module.End R[X] (MatrixModule u) where
  toFun := centralizerEnd u
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (Module.AEval'.of (Matrix.toLin' u)).surjective z
    rw [centralizerEnd_apply]
    change (Module.AEval'.of (Matrix.toLin' u)) (Matrix.toLin' (1 : Matrix κ κ R) v) = _
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (Module.AEval'.of (Matrix.toLin' u)).surjective z
    rw [Module.End.mul_apply,centralizerEnd_apply,centralizerEnd_apply,centralizerEnd_apply]
    change (Module.AEval'.of (Matrix.toLin' u)) (Matrix.toLin' (a.val*b.val) v) = _
    rw [Matrix.toLin'_mul_apply]
  map_zero' := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (Module.AEval'.of (Matrix.toLin' u)).surjective z
    rw [centralizerEnd_apply]
    change (Module.AEval'.of (Matrix.toLin' u)) (Matrix.toLin' (0 : Matrix κ κ R) v) = _
    simp
  map_add' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (Module.AEval'.of (Matrix.toLin' u)).surjective z
    rw [LinearMap.add_apply,centralizerEnd_apply,centralizerEnd_apply,centralizerEnd_apply]
    change (Module.AEval'.of (Matrix.toLin' u)) (Matrix.toLin' (a.val+b.val) v) = _
    simp

/-- The whole matrix centralizer algebra is the polynomial endomorphism
ring of the actual matrix module. -/
def centralizerEndEquiv (u : Matrix κ κ R) :
    Centralizer u ≃+* Module.End R[X] (MatrixModule u) :=
  RingEquiv.ofBijective (centralizerEndHom u) <| by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      apply (Module.AEval'.of (Matrix.toLin' u)).injective
      have h := congrArg (fun f : Module.End R[X] (MatrixModule u) =>
        f ((Module.AEval'.of (Matrix.toLin' u)) v)) hab
      change centralizerEnd u a ((Module.AEval'.of (Matrix.toLin' u)) v) =
        centralizerEnd u b ((Module.AEval'.of (Matrix.toLin' u)) v) at h
      simpa only [centralizerEnd_apply] using h
    · intro f
      let e := Module.AEval'.of (Matrix.toLin' u)
      let g : (κ → R) →ₗ[R] (κ → R) :=
        e.symm.toLinearMap.comp ((f.restrictScalars R).comp e.toLinearMap)
      let a := Matrix.toLinAlgEquiv'.symm g
      have ha : Matrix.toLin' a = g := Matrix.toLinAlgEquiv'.apply_symm_apply g
      have hcomm : Commute a u := by
        change a*u = u*a
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul,Matrix.toLin'_mul,ha]
        apply LinearMap.ext
        intro v
        change e.symm (f (e (Matrix.toLin' u v))) =
          Matrix.toLin' u (e.symm (f (e v)))
        apply e.injective
        rw [LinearEquiv.apply_symm_apply,← Module.AEval'.X_smul_of,
          f.map_smul,← Module.AEval'.X_smul_of,e.apply_symm_apply]
      have hmem : a ∈ Centralizer u := by
        apply (Subalgebra.mem_centralizer_iff R).mpr
        intro b hb
        have he : b = u := Set.mem_singleton_iff.mp hb
        subst b
        exact hcomm.eq.symm
      refine ⟨⟨a,hmem⟩,?_⟩
      apply LinearMap.ext
      intro z
      obtain ⟨v,rfl⟩ := e.surjective z
      change centralizerEnd u ⟨a,hmem⟩ (e v) = f (e v)
      rw [centralizerEnd_apply]
      change e (Matrix.toLin' a v) = f (e v)
      rw [ha]
      exact e.apply_symm_apply _
end TruthMines.Core.LinearAlgebra.CyclicModules
