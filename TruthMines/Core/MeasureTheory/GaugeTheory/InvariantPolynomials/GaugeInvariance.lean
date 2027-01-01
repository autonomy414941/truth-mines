module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.PolynomialDegree
public import Mathlib.Algebra.Lie.Semisimple.Defs
import TruthMines.Core.Algebra.Lie.CompactSimpleInvariantForms
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinitesimal gauge invariance of covariant jet polynomials

Infinitesimal gauge invariance is expressed as a zero derivative of
the actual scalar polynomial in every adjoint-action direction.
Degree separation annihilates the linear part on a simple Lie algebra;
polarization then proves the usual invariant bilinear-form identity
on the remaining quadratic curvature form.
-/

@[expose] public section

noncomputable section

open Module

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Wegner

variable {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Gauge invariance at the infinitesimal level: the directional
derivative in every actual adjoint Lie-algebra direction is zero. -/
def InfinitesimalGaugeInvariant (b : Basis ι ℝ L)
    (p : MvPolynomial (JetVar ι) ℝ) : Prop :=
  ∀ (x : L) (J : Jet4 L), HasDerivAt
    (fun t : ℝ ↦ evalJetPolynomial b p (J+t • gaugeDirection x J)) 0 0

omit [LieAlgebra ℝ L] in
private theorem gaugeDirection_neg (x : L) (J : Jet4 L) :
    gaugeDirection x (-J) = -gaugeDirection x J := by
  funext s; simp [gaugeDirection,lie_neg]

omit [LieAlgebra ℝ L] in
private theorem gaugeCurvatureDirection_neg (x : L) (F : Curvature4 L) :
    gaugeCurvatureDirection x (-F) = -gaugeCurvatureDirection x F := by
  funext p; simp [gaugeCurvatureDirection,lie_neg]

omit [LieAlgebra ℝ L] in
private theorem gaugeCurvatureDirection_add (x : L) (F G : Curvature4 L) :
    gaugeCurvatureDirection x (F+G) =
      gaugeCurvatureDirection x F + gaugeCurvatureDirection x G := by
  funext p; simp [gaugeCurvatureDirection,lie_add]

omit [LieAlgebra ℝ L] in
private theorem gaugeDirection_single (x y : L) (s : JetSlot4) :
    gaugeDirection x (Pi.single s y) = Pi.single s ⁅x,y⁆ := by
  classical
  funext t
  by_cases ht : t=s
  · subst t; simp [gaugeDirection]
  · simp [gaugeDirection,Pi.single_eq_of_ne ht]

private theorem derivative_of_representation (b : Basis ι ℝ L)
    (p : MvPolynomial (JetVar ι) ℝ) (c : ℝ)
    (l : Jet4 L →ₗ[ℝ] ℝ) (B : LinearMap.BilinForm ℝ (Curvature4 L))
    (hrep : ∀ J, evalJetPolynomial b p J =
      c+l J+B (curvaturePart J) (curvaturePart J))
    (x : L) (J : Jet4 L) :
    HasDerivAt (fun t : ℝ ↦ evalJetPolynomial b p (J+t • gaugeDirection x J))
      (l (gaugeDirection x J) +
        B (gaugeCurvatureDirection x (curvaturePart J)) (curvaturePart J) +
        B (curvaturePart J) (gaugeCurvatureDirection x (curvaturePart J))) 0 := by
  let F := curvaturePart J
  let U := gaugeCurvatureDirection x F
  let k := c+l J+B F F
  let a := l (gaugeDirection x J)+B U F+B F U
  let d := B U U
  have he : (fun t : ℝ ↦ evalJetPolynomial b p (J+t • gaugeDirection x J)) =
      fun t : ℝ ↦ k+t*a+t^2*d := by
    funext t
    rw [hrep]
    simp [k,a,d,F,U,map_add,map_smul]
    ring
  rw [he]
  have h0 : HasDerivAt (fun _ : ℝ ↦ k) 0 0 := hasDerivAt_const _ _
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id' _
  have h2 : HasDerivAt (fun t : ℝ ↦ t^2) 0 0 := by
    simpa using h1.fun_pow 2
  have h3 : HasDerivAt (fun t : ℝ ↦ k+t*a) (0+1*a) 0 :=
    HasDerivAt.add h0 (HasDerivAt.mul_const h1 a)
  have h4 : HasDerivAt (fun t : ℝ ↦ k+t*a+t^2*d) (0+1*a+0*d) 0 :=
    HasDerivAt.add h3 (HasDerivAt.mul_const h2 d)
  simpa [a,F,U] using h4

variable [LieAlgebra.IsSimple ℝ L]

/-- The kernel of a linear functional annihilating the brackets is a Lie
ideal. Simplicity and noncommutativity force the ideal to be the whole
algebra. -/
private theorem invariant_linearMap_eq_zero (f : L →ₗ[ℝ] ℝ)
    (hf : ∀ x y : L, f ⁅x,y⁆=0) : f=0 := by
  let I : LieIdeal ℝ L :=
    { toSubmodule := f.ker
      lie_mem := fun {x y} _ => LinearMap.mem_ker.mpr (hf x y) }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hI | hI
  · exfalso
    apply LieAlgebra.IsSimple.non_abelian ℝ (L:=L)
    constructor
    intro x y
    have hm : ⁅x,y⁆∈I := LinearMap.mem_ker.mpr (hf x y)
    rw [hI] at hm
    simpa using hm
  · ext x
    have hm : x∈I := by rw [hI]; exact LieSubmodule.mem_top x
    exact LinearMap.mem_ker.mp hm

private theorem invariant_linearJet_eq_zero (l : Jet4 L →ₗ[ℝ] ℝ)
    (h : ∀ x J, l (gaugeDirection x J) = 0) : l=0 := by
  classical
  have hsingle (s : JetSlot4) : l.comp (LinearMap.single ℝ (fun _ : JetSlot4 ↦ L) s) = 0 := by
    apply invariant_linearMap_eq_zero
    intro x y
    change l (Pi.single s ⁅x,y⁆) = 0
    rw [← gaugeDirection_single]
    exact h x _
  apply LinearMap.ext
  intro J
  change l J = 0
  have hJ : (∑ s : JetSlot4, Pi.single s (J s)) = J := LinearMap.sum_single_apply (fun _ : JetSlot4 ↦ L) J
  calc
    l J = l (∑ s : JetSlot4, Pi.single s (J s)) := congrArg l hJ.symm
    _ = ∑ s : JetSlot4, l (Pi.single s (J s)) := map_sum _ _ _
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      exact DFunLike.congr_fun (hsingle s) (J s)

/-- Every degree-four polynomial invariant under infinitesimal gauge
transformations on a simple Lie algebra is a constant plus a
symmetric adjoint-invariant quadratic curvature form. -/
theorem gaugeInvariant_evalJetPolynomial_le_four (b : Basis ι ℝ L)
    (p : MvPolynomial (JetVar ι) ℝ)
    (hp : p.weightedTotalDegree jetWeight ≤ 4)
    (hg : InfinitesimalGaugeInvariant b p) :
    ∃ (c : ℝ) (B : LinearMap.BilinForm ℝ (Curvature4 L)),
      (∀ F G, B F G = B G F) ∧
      (∀ x F G, B (gaugeCurvatureDirection x F) G = -B F (gaugeCurvatureDirection x G)) ∧
      ∀ J, evalJetPolynomial b p J = c+B (curvaturePart J) (curvaturePart J) := by
  obtain ⟨c,l,B,hB,hrep⟩ := evalJetPolynomial_le_four b p hp
  have hd (x : L) (J : Jet4 L) :
      l (gaugeDirection x J) +
        B (gaugeCurvatureDirection x (curvaturePart J)) (curvaturePart J) +
        B (curvaturePart J) (gaugeCurvatureDirection x (curvaturePart J)) = 0 :=
    (derivative_of_representation b p c l B hrep x J).unique (hg x J)
  have hlinear (x : L) (J : Jet4 L) : l (gaugeDirection x J) = 0 := by
    have hpos := hd x J
    have hneg := hd x (-J)
    rw [gaugeDirection_neg, map_neg, map_neg, gaugeCurvatureDirection_neg] at hneg
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at hneg
    linarith
  have hzero := invariant_linearJet_eq_zero l hlinear
  have hdiag (x : L) (F : Curvature4 L) : B (gaugeCurvatureDirection x F) F = 0 := by
    have h := hd x (curvatureJet F)
    rw [hlinear, zero_add, curvaturePart_curvatureJet,
      hB F (gaugeCurvatureDirection x F)] at h
    linarith
  have hinv (x : L) (F G : Curvature4 L) :
      B (gaugeCurvatureDirection x F) G = -B F (gaugeCurvatureDirection x G) := by
    have h := hdiag x (F+G)
    rw [gaugeCurvatureDirection_add, map_add] at h
    simp only [LinearMap.add_apply, map_add] at h
    rw [hdiag, hdiag, hB (gaugeCurvatureDirection x G) F] at h
    linarith
  refine ⟨c,B,hB,hinv,?_⟩
  intro J
  rw [hrep,hzero]
  simp

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
