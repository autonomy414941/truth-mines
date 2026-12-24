/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import Mathlib.RingTheory.Norm.Basic
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.Galois
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Transport of actual cyclic norms across field isomorphisms

A compatible isomorphism of field extensions conjugates the actual
Galois groups. The ordered norm, determinant norm, irreducibility and
generator condition are transported with the native matrix and scalar
maps. A degree-one extension gives the trivial exact norm case.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Module Algebra Polynomial

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

namespace FieldTransport
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis (Square)

variable {F E F' E' : Type*} [Field F] [Field E] [Field F'] [Field E']
  [Algebra F E] [Algebra F' E']

/-- Ordered matrix norms commute with actual coefficient isomorphisms. -/
theorem exactNorm_transport_iff (s : Square F E F' E')
    (σ : Gal(E/F)) {n : ℕ} (u : GeneralLinearGroup (Fin n) F) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
    ∃ a' : GeneralLinearGroup (Fin n) E',
      cyclicNorm (s.gal σ) n a' =
        GeneralLinearGroup.map (algebraMap F' E') (GeneralLinearGroup.map s.bot.toRingHom u) := by
  let g := s.gal
  let e := s.top
  let f := s.bot
  let j : GeneralLinearGroup (Fin n) E ≃* GeneralLinearGroup (Fin n) E' :=
    Units.mapEquiv e.mapMatrix.toMulEquiv
  have hj (a : GeneralLinearGroup (Fin n) E) :
      j (glCoefficients n σ a) = glCoefficients n (g σ) (j a) := by
    apply Units.ext
    apply Matrix.ext
    intro i k
    change e (σ (a i k)) = g σ (e (a i k))
    exact (s.gal_apply_top σ (a i k)).symm
  have hn (a : GeneralLinearGroup (Fin n) E) :
      j (cyclicNorm σ n a) = cyclicNorm (g σ) n (j a) := by
    change j (twistedNorm (glCoefficients n σ) (orderOf σ) a) =
      twistedNorm (glCoefficients n (g σ)) (orderOf (g σ)) (j a)
    rw [g.orderOf_eq]
    exact twistedNorm_map_intertwining j.toMonoidHom (glCoefficients n σ)
      (glCoefficients n (g σ)) hj (orderOf σ) a
  have hu : j (GeneralLinearGroup.map (algebraMap F E) u) =
      GeneralLinearGroup.map (algebraMap F' E') (GeneralLinearGroup.map f.toRingHom u) := by
    apply Units.ext
    apply Matrix.ext
    intro i k
    exact (DFunLike.congr_fun s.comm (u i k)).symm
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨j a,(hn a).symm.trans ((congrArg j ha).trans hu)⟩
  · rintro ⟨a',ha'⟩
    obtain ⟨a,rfl⟩ := j.surjective a'
    exact ⟨a,j.injective ((hn a).trans (ha'.trans hu.symm))⟩

/-- A scalar norm and determinant comparison is independent of the
compatible field isomorphisms. -/
theorem determinantNorm_transport_iff (s : Square F E F' E')
    {n : ℕ} (u : GeneralLinearGroup (Fin n) F) :
    (∃ y : Eˣ, Algebra.norm F y.val = u.val.det) ↔
    ∃ y' : E'ˣ, Algebra.norm F' y'.val = (GeneralLinearGroup.map s.bot.toRingHom u).val.det := by
  let f := s.bot
  let e := s.top
  let eU := Units.mapEquiv e.toMulEquiv
  have hn (y : Eˣ) : f (Algebra.norm F y.val) = Algebra.norm F' (eU y).val := by
    apply f.symm.injective
    rw [f.symm_apply_apply]
    exact Algebra.norm_eq_of_equiv_equiv f e s.comm y.val
  have hd : f u.val.det = (GeneralLinearGroup.map f.toRingHom u).val.det := by
    change f.toRingHom u.val.det = (f.toRingHom.mapMatrix u.val).det
    exact RingHom.map_det _ _
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨eU y,(hn y).symm.trans ((congrArg f hy).trans hd)⟩
  · rintro ⟨y',hy'⟩
    obtain ⟨y,rfl⟩ := eU.surjective y'
    exact ⟨y,f.injective ((hn y).trans (hy'.trans hd.symm))⟩

theorem square_gal_generator (s : Square F E F' E')
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    Subgroup.zpowers (s.gal σ) = ⊤ := by
  let t := s.gal
  change Subgroup.zpowers (t.toMonoidHom σ) = ⊤
  rw [← MonoidHom.map_zpowers t.toMonoidHom σ,hσ,Subgroup.map_top_of_surjective _ t.surjective]

theorem irreducible_charpoly_of_ringEquiv (f : F ≃+* F') {n : ℕ}
    (u : GeneralLinearGroup (Fin n) F) (hu : Irreducible u.val.charpoly) :
    Irreducible (GeneralLinearGroup.map f.toRingHom u).val.charpoly := by
  change Irreducible (u.val.map f.toRingHom).charpoly
  rw [Matrix.charpoly_map]
  change Irreducible ((Polynomial.mapEquiv f) u.val.charpoly)
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv f)).mpr hu

/-- A degree-one extension has every actual matrix as an exact norm,
and its scalar norm is onto. -/
theorem exactNorm_iff_det_of_finrank_one
    (h : Module.finrank F E = 1) {n : ℕ}
    (u : GeneralLinearGroup (Fin n) F) (σ : Gal(E/F)) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
    ∃ y : Eˣ, Algebra.norm F y.val = u.val.det := by
  let e : F ≃ₐ[F] E := AlgEquiv.ofBijective (Algebra.ofId F E)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)
  have hσ : σ = 1 := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    exact σ.commutes a
  constructor
  · intro _
    let y := Units.map e.toMonoidHom (GeneralLinearGroup.det u)
    refine ⟨y,?_⟩
    have hy := Algebra.norm_eq_of_algEquiv e.symm y.val
    rw [← hy]
    change Algebra.norm F (e.symm (e u.val.det)) = _
    rw [e.symm_apply_apply,Algebra.norm_self]
    rfl
  · intro _
    refine ⟨GeneralLinearGroup.map (algebraMap F E) u,?_⟩
    subst σ
    simp [cyclicNorm,twistedNorm]

end FieldTransport

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
