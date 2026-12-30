module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.GaugeProlongation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Algebra.Lie.OfAssociative

/-! # Regularity of the Utiyama curvature factor

The explicit zero-connection normal section is a continuous linear
map on the finite coordinate spaces. The unique equivariant factor
therefore has the same Cⁿ regularity as the input map, as in the
standard-fiber orbit-reduction theorem KMS §28.1 and Proposition 52.3.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open scoped ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I A G T : Type*} [Fintype I] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] [Group G] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The usual vector-space coordinates of the first connection fiber. -/
abbrev ConnectionJetCoordinateSpace (ι M : Type*) := (ι → M) × (ι → ι → M)

/-- The first-connection-jet coordinate identification. -/
def unpackConnectionJet (z : ConnectionJetCoordinateSpace I A) : ConnectionFirstJet I A :=
  ⟨z.1,z.2⟩

/-- The subspace of alternating curvature arrays in their standard
finite coordinate space. -/
def curvatureCoordinateSpace (ι M : Type*) [AddCommGroup M] [Module ℝ M] :
    Submodule ℝ (ι → ι → M) where
  carrier := {F | (∀ i, F i i = 0) ∧ ∀ i j, F j i = -F i j}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (∀ i, a i i = 0) ∧ (∀ i j, a j i = -a i j) at ha
    change (∀ i, b i i = 0) ∧ (∀ i j, b j i = -b i j) at hb
    exact ⟨fun i => by simp [ha.1 i,hb.1 i],fun i j => by
      change a j i + b j i = -(a i j + b i j)
      rw [ha.2 i j,hb.2 i j]
      abel⟩
  smul_mem' c a ha := by
    change (∀ i, a i i = 0) ∧ (∀ i j, a j i = -a i j) at ha
    exact ⟨fun i => by simp [ha.1 i], fun i j => by simp [ha.2 i j]⟩

/-- The curvature-subspace coordinates identify with the alternating
curvature fiber used in the algebraic action. -/
def unpackCurvature (z : curvatureCoordinateSpace I A) : AlternatingCurvature I A :=
  ⟨z.val,z.property⟩

/-- In standard coordinates the curvature normal section is linear. -/
def curvatureNormalLinear : curvatureCoordinateSpace I A →ₗ[ℝ] ConnectionJetCoordinateSpace I A where
  toFun F := ⟨0,(1/2 : ℝ) • F.val⟩
  map_add' F H := by
    apply Prod.ext
    · simp
    · change (1/2 : ℝ) • (F.val + H.val) = (1/2 : ℝ) • F.val + (1/2 : ℝ) • H.val
      exact smul_add _ _ _
  map_smul' c F := by
    apply Prod.ext
    · simp
    · change (1/2 : ℝ) • (c • F.val) = c • ((1/2 : ℝ) • F.val)
      rw [smul_smul,smul_smul,mul_comm]

/-- Smooth standard-fiber Proposition 52.3: the unique equivariant
curvature factor is as smooth as the original function, in the
actual finite-dimensional vector-space coordinates. -/
theorem firstJetInvariant_smooth_curvatureFactorization {n : ℕ∞ω}
    (Ad : GaugeAdjoint G A) [MulAction (GaugeResidualGroup I G) T]
    (f : ConnectionFirstJet I A → T)
    (hf : ∀ w J, f (gaugeProlongationAct Ad w J) =
      gaugeProlongationProjection Ad w • f J)
    (hs : ContDiff ℝ n (fun z : ConnectionJetCoordinateSpace I A => f (unpackConnectionJet z))) :
    ∃! g : AlternatingCurvature I A → T,
      (∀ J, f J = g (formalJetCurvature J)) ∧
      (∀ r F, g (residualCurvatureAct Ad r F) = r • g F) ∧
      ContDiff ℝ n (fun z : curvatureCoordinateSpace I A => g (unpackCurvature z)) := by
  obtain ⟨g,⟨hg,he⟩,hu⟩ := firstJetInvariant_equivariant_curvatureFactorization Ad f hf
  refine ⟨g,⟨hg,he,?_⟩,fun k hk => hu k ⟨hk.1,hk.2.1⟩⟩
  let N : curvatureCoordinateSpace I A →L[ℝ] ConnectionJetCoordinateSpace I A :=
    LinearMap.toContinuousLinearMap curvatureNormalLinear
  have hN (F : curvatureCoordinateSpace I A) :
      g (unpackCurvature F) = f (unpackConnectionJet (N F)) := by
    have h := hg (curvatureNormalJet (unpackCurvature F))
    rw [formalJetCurvature_normalJet] at h
    exact h.symm
  have hcomp : ContDiff ℝ n
      (fun F : curvatureCoordinateSpace I A => f (unpackConnectionJet (N F))) :=
    hs.comp N.contDiff
  rw [show (fun z : curvatureCoordinateSpace I A => g (unpackCurvature z)) =
    (fun z : curvatureCoordinateSpace I A => f (unpackConnectionJet (N z))) from funext hN]
  exact hcomp

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
