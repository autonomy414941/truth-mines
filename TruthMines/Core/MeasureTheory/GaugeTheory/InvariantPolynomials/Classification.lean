module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.OrthogonalCurvature

/-!
# Absence of degree-four hypercubic anisotropy

For a finite-dimensional compact simple real Lie algebra, an
infinitesimal-gauge invariant scalar polynomial of weighted degree at
most four on the actual covariant curvature jets, invariant under all
independent coordinate reflections and permutations, is a constant
plus a scalar multiple of the invariant curvature-square contraction.
Consequently it is invariant under the full orthogonal group, not
just the lattice symmetries.
-/

@[expose] public section

noncomputable section

open Module

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

variable {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [LieAlgebra.IsSimple ℝ L] [FiniteDimensional ℝ L]

/-- Full coordinate hypercubic symmetry, including individual
axis reflections, on the literal polynomial in covariant jets. -/
def HypercubicInvariant (b : Basis ι ℝ L) (p : MvPolynomial (JetVar ι) ℝ) : Prop :=
  (∀ k J, evalJetPolynomial b p (reflectJet k J)=evalJetPolynomial b p J) ∧
  ∀ σ J, evalJetPolynomial b p (permuteJet σ J)=evalJetPolynomial b p J

/-- The engineering-degree-four classification of infinitesimal-gauge
and full-hypercubic invariant scalar covariant curvature-jet polynomials.
The positive definite adjoint-invariant form specifies compact type;
the color algebra is arbitrary finite-dimensional real simple. -/
theorem compactSimple_hypercubic_polynomial_le_four
    (G : LinearMap.BilinForm ℝ L) (hGsym : ∀ x y, G x y=G y x)
    (hGpos : ∀ x, x≠0 → 0<G x x)
    (hGinv : ∀ x y z : L, G ⁅x,y⁆ z = -G y ⁅x,z⁆)
    (b : Basis ι ℝ L) (p : MvPolynomial (JetVar ι) ℝ)
    (hp : p.weightedTotalDegree jetWeight ≤ 4)
    (hg : InfinitesimalGaugeInvariant b p)
    (hh : HypercubicInvariant b p) :
    ∃ c a : ℝ, ∀ J, evalJetPolynomial b p J =
      c + a * ∑ s : Pair4, G (curvaturePart J s) (curvaturePart J s) := by
  obtain ⟨c,B,hBsym,hBinv,hrep⟩ := gaugeInvariant_evalJetPolynomial_le_four b p hp hg
  have href (k : Fin 4) (F : Curvature4 L) :
      B (reflectCurvature k F) (reflectCurvature k F)=B F F := by
    have h := hh.1 k (curvatureJet F)
    rw [hrep,hrep,curvaturePart_reflectJet,curvaturePart_curvatureJet] at h
    exact add_left_cancel h
  have hperm (σ : Equiv.Perm (Fin 4)) (F : Curvature4 L) :
      B (permuteCurvature σ F) (permuteCurvature σ F)=B F F := by
    have h := hh.2 σ (curvatureJet F)
    rw [hrep,hrep,curvaturePart_permuteJet,curvaturePart_curvatureJet] at h
    exact add_left_cancel h
  obtain ⟨a,ha⟩ := hypercubic_invariant_quadratic_curvature
    G hGsym hGpos hGinv B hBsym hBinv href hperm
  exact ⟨c,a,fun J ↦ (hrep J).trans (congrArg (c+·) (ha (curvaturePart J)))⟩

/-- No hypercubic anisotropy survives: every scalar polynomial in the
classification is invariant under the genuine full O(4) covariant
tensor pullback, including rotations not preserving a lattice. -/
theorem compactSimple_no_hypercubic_anisotropy_le_four
    (G : LinearMap.BilinForm ℝ L) (hGsym : ∀ x y, G x y=G y x)
    (hGpos : ∀ x, x≠0 → 0<G x x)
    (hGinv : ∀ x y z : L, G ⁅x,y⁆ z = -G y ⁅x,z⁆)
    (b : Basis ι ℝ L) (p : MvPolynomial (JetVar ι) ℝ)
    (hp : p.weightedTotalDegree jetWeight ≤ 4)
    (hg : InfinitesimalGaugeInvariant b p)
    (hh : HypercubicInvariant b p) :
    ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (J : Jet4 L),
      evalJetPolynomial b p (orthogonalJet Q J)=evalJetPolynomial b p J := by
  obtain ⟨c,a,h⟩ := compactSimple_hypercubic_polynomial_le_four
    G hGsym hGpos hGinv b p hp hg hh
  intro Q J
  rw [h,h,curvaturePart_orthogonalJet,curvature_contraction_orthogonal]

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
