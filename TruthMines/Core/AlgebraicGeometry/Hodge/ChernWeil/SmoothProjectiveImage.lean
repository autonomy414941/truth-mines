
module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ZeroFormsFunctions
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothProjectorKZero
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectiveImageOperations

/-!
# Smooth projectors and finite projective modules over the smooth function ring

A finite matrix of genuine zero-forms acts on the finite free module over
the actual Mathlib ring of smooth complex-valued functions. The supported
rectangular relations are precisely isomorphisms of its finite projective
images, and every finite projective module occurs.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.SmoothProjectorRep

open scoped ContDiff Manifold TensorProduct
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual ring of smooth complex functions on the real manifold. -/
abbrev SmoothScalarRing (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯

/-- The idempotent matrix over the actual smooth function ring. -/
def scalarMatrix (p : SmoothProjectorRep E M) :
    Matrix (Fin p.size) (Fin p.size) (SmoothScalarRing E M) :=
  smoothZeroMatrixEquiv _ _ p.mat

/-- Geometric idempotence is ordinary idempotence over smooth functions. -/
theorem scalarMatrix_idem (p : SmoothProjectorRep E M) :
    p.scalarMatrix * p.scalarMatrix = p.scalarMatrix := by
  unfold scalarMatrix
  rw [← smoothZeroMatrixEquiv_wedge, p.idem]

/-- The image of the projector acting on the actual finite free module
over the smooth function ring. -/
abbrev projectiveImage (p : SmoothProjectorRep E M) := matrixImage p.scalarMatrix

theorem projectiveImage_finite (p : SmoothProjectorRep E M) :
    Module.Finite (SmoothScalarRing E M) p.projectiveImage :=
  matrixImage_finite p.scalarMatrix

theorem projectiveImage_projective (p : SmoothProjectorRep E M) :
    Module.Projective (SmoothScalarRing E M) p.projectiveImage :=
  matrixImage_projective p.scalarMatrix_idem

/-- Every genuine finite projective module over smooth complex functions
is obtained from an actual smooth projector. -/
theorem exists_projectiveImage
    (P : Type*) [AddCommGroup P] [Module (SmoothScalarRing E M) P]
    [Module.Finite (SmoothScalarRing E M) P] [Module.Projective (SmoothScalarRing E M) P] :
    ∃ p : SmoothProjectorRep E M, Nonempty (p.projectiveImage ≃ₗ[SmoothScalarRing E M] P) := by
  obtain ⟨n, A, hA, hiso⟩ := exists_matrixImage_of_finiteProjective (SmoothScalarRing E M) P
  let e := smoothZeroMatrixEquiv (E := E) (M := M) (Fin n) (Fin n)
  let a := e.symm A
  have ha : SmoothFormMatrix.wedge a a = a := by
    apply e.injective
    rw [smoothZeroMatrixEquiv_wedge, Equiv.apply_symm_apply, hA]
  let p : SmoothProjectorRep E M := ⟨n, a, ha⟩
  have hp : p.scalarMatrix = A := e.apply_symm_apply A
  change Nonempty (matrixImage A ≃ₗ[SmoothScalarRing E M] P) at hiso
  refine ⟨p, ?_⟩
  change Nonempty (matrixImage p.scalarMatrix ≃ₗ[SmoothScalarRing E M] P)
  rwa [hp]

/-- The exact equivalence relation in the projector presentation agrees
with isomorphism of genuine finite projective modules. -/
theorem equivalent_iff_projectiveImage (p q : SmoothProjectorRep E M) :
    p.Equivalent q ↔ Nonempty (p.projectiveImage ≃ₗ[SmoothScalarRing E M] q.projectiveImage) := by
  let ep := smoothZeroMatrixEquiv (E := E) (M := M) (Fin p.size) (Fin p.size)
  let eq := smoothZeroMatrixEquiv (E := E) (M := M) (Fin q.size) (Fin q.size)
  let eu := smoothZeroMatrixEquiv (E := E) (M := M) (Fin q.size) (Fin p.size)
  let ev := smoothZeroMatrixEquiv (E := E) (M := M) (Fin p.size) (Fin q.size)
  constructor
  · rintro ⟨u, v, _, hqu, hpv, _, huv, hvu⟩
    refine ⟨matrixImage_equivOfRectangular p.scalarMatrix_idem q.scalarMatrix_idem (eu u) (ev v)
      ?_ ?_ ?_ ?_⟩
    · change eq q.mat * eu u = _
      rw [← smoothZeroMatrixEquiv_wedge, hqu]
    · change ep p.mat * ev v = _
      rw [← smoothZeroMatrixEquiv_wedge, hpv]
    · change eu u * ev v = eq q.mat
      rw [← smoothZeroMatrixEquiv_wedge, huv]
    · change ev v * eu u = ep p.mat
      rw [← smoothZeroMatrixEquiv_wedge, hvu]
  · rintro ⟨f⟩
    obtain ⟨u, v, hup, hqu, hpv, hvq, huv, hvu⟩ :=
      rects_of_matrixImage_equiv p.scalarMatrix_idem q.scalarMatrix_idem f
    refine ⟨eu.symm u, ev.symm v, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply eu.injective
      rw [smoothZeroMatrixEquiv_wedge, Equiv.apply_symm_apply]
      exact hup
    · apply eu.injective
      rw [smoothZeroMatrixEquiv_wedge, Equiv.apply_symm_apply]
      exact hqu
    · apply ev.injective
      rw [smoothZeroMatrixEquiv_wedge, Equiv.apply_symm_apply]
      exact hpv
    · apply ev.injective
      rw [smoothZeroMatrixEquiv_wedge, Equiv.apply_symm_apply]
      exact hvq
    · apply eq.injective
      rw [smoothZeroMatrixEquiv_wedge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact huv
    · apply ep.injective
      rw [smoothZeroMatrixEquiv_wedge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hvu


/-- Block sums become the actual module direct sums of the corresponding
finite projective modules. -/
@[no_expose] def projectiveImage_directSum (p q : SmoothProjectorRep E M) :
    (p.directSum q).projectiveImage ≃ₗ[SmoothScalarRing E M] p.projectiveImage × q.projectiveImage := by
  let e := finSumFinEquiv (m := p.size) (n := q.size)
  have h : (p.directSum q).scalarMatrix =
      Matrix.reindex e e (Matrix.fromBlocks p.scalarMatrix 0 0 q.scalarMatrix) := by
    unfold scalarMatrix directSum
    rw [smoothZeroMatrixEquiv_reindex, smoothZeroMatrixEquiv_blocks,
      smoothZeroMatrixEquiv_zero, smoothZeroMatrixEquiv_zero]
  change (Matrix.toLin' (p.directSum q).scalarMatrix).range ≃ₗ[SmoothScalarRing E M]
    (Matrix.toLin' p.scalarMatrix).range × (Matrix.toLin' q.scalarMatrix).range
  rw [h]
  exact (reindex_imageEquiv e _).trans (fromBlocks_imageEquivProd p.scalarMatrix q.scalarMatrix)

/-- Kronecker tensor products become the actual tensor product of the
corresponding finite projective modules over smooth complex functions. -/
@[no_expose] def projectiveImage_tensor (p q : SmoothProjectorRep E M) :
    (p.tensor q).projectiveImage ≃ₗ[SmoothScalarRing E M] p.projectiveImage ⊗[SmoothScalarRing E M] q.projectiveImage := by
  let e := finProdFinEquiv (m := p.size) (n := q.size)
  have h : (p.tensor q).scalarMatrix =
      Matrix.reindex e e (Matrix.kronecker p.scalarMatrix q.scalarMatrix) := by
    unfold scalarMatrix tensor
    rw [smoothZeroMatrixEquiv_reindex, smoothZeroMatrixEquiv_kronecker]
  change (Matrix.toLin' (p.tensor q).scalarMatrix).range ≃ₗ[SmoothScalarRing E M]
    (Matrix.toLin' p.scalarMatrix).range ⊗[SmoothScalarRing E M] (Matrix.toLin' q.scalarMatrix).range
  rw [h]
  exact (reindex_imageEquiv e _).trans (kronecker_imageEquivTensor p.scalarMatrix_idem q.scalarMatrix_idem)

/-- The projector unit corresponds to the rank-one free module
over the actual smooth function ring. -/
@[no_expose] def projectiveImage_trivialLine :
    (trivialLine (E := E) (M := M)).projectiveImage ≃ₗ[SmoothScalarRing E M] SmoothScalarRing E M := by
  have h : (trivialLine (E := E) (M := M)).scalarMatrix = 1 := by
    ext1 i j
    change Fin 1 at i j
    change smoothZeroFormEquiv (constantZeroForm (E := E) (M := M) 1) =
      (1 : Matrix (Fin 1) (Fin 1) (SmoothScalarRing E M)) i j
    rw [Subsingleton.elim j i, Matrix.one_apply_eq, smoothZeroFormEquiv_one]
  change (Matrix.toLin' (trivialLine (E := E) (M := M)).scalarMatrix).range ≃ₗ[SmoothScalarRing E M] _
  rw [h, Matrix.toLin'_one]
  let s := SmoothScalarRing E M
  exact (LinearEquiv.ofEq _ _ (LinearMap.range_id (R := s) (M := Fin 1 → s))).trans
    ((Submodule.topEquiv (R := s) (M := Fin 1 → s)).trans (LinearEquiv.funUnique (Fin 1) s s))


end
end TruthMines.Core.AlgebraicGeometry.Hodge.SmoothProjectorRep
