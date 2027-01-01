/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.HypercubicDegreeFive
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The actual one-dimensional marginal covariant polynomial space

Construct the nonzero curvature-square polynomial in the original
multivariate polynomial ring, verify infinitesimal gauge invariance and
full signed-coordinate invariance, and identify the entire homogeneous
weight-four invariant set with its one-dimensional span. The conclusion
is independent of the basis and holds for every simple real Lie algebra
with a positive invariant reference form.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Module MvPolynomial
namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Wegner

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L]

def curvatureSquarePolynomial (b : Basis ι ℝ L) (G : LinearMap.BilinForm ℝ L) :
    MvPolynomial (JetVar ι) ℝ :=
  ∑ p : PlaneAxes, ∑ i : ι, ∑ j : ι,
    C (G (b j) (b i)) * (X (Sum.inl p,i) * X (Sum.inl p,j))

theorem curvatureSquarePolynomial_weight (b : Basis ι ℝ L)
    (G : LinearMap.BilinForm ℝ L) :
    (curvatureSquarePolynomial b G).IsWeightedHomogeneous jetWeight 4 := by
  unfold curvatureSquarePolynomial
  apply IsWeightedHomogeneous.sum
  intro p _
  apply IsWeightedHomogeneous.sum
  intro i _
  apply IsWeightedHomogeneous.sum
  intro j _
  exact ((isWeightedHomogeneous_X (R:=ℝ) jetWeight (Sum.inl p,i)).mul
    (isWeightedHomogeneous_X (R:=ℝ) jetWeight (Sum.inl p,j))).C_mul _

theorem curvatureSquarePolynomial_eval (b : Basis ι ℝ L)
    (G : LinearMap.BilinForm ℝ L) (J : Jet4 L) :
    evalJetPolynomial b (curvatureSquarePolynomial b G) J =
      ∑ p : PlaneAxes, G (curvaturePart J p) (curvaturePart J p) := by
  unfold evalJetPolynomial curvatureSquarePolynomial
  simp only [map_sum,map_mul,eval_C,eval_X]
  apply Finset.sum_congr rfl
  intro p _
  change _ = G (J (Sum.inl p)) (J (Sum.inl p))
  calc
    _ = G (∑ i, b.repr (J (Sum.inl p)) i • b i)
        (∑ j, b.repr (J (Sum.inl p)) j • b j) := by
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [jetCoordinate,LinearMap.comp_apply,LinearMap.proj_apply,Basis.coord_apply]
      ring
    _ = _ := by simp only [Basis.sum_repr]

theorem curvatureSquarePolynomial_hypercubic (b : Basis ι ℝ L)
    (G : LinearMap.BilinForm ℝ L) : HypercubicInvariant b (curvatureSquarePolynomial b G) := by
  constructor
  · intro k J
    rw [curvatureSquarePolynomial_eval,curvatureSquarePolynomial_eval,← orthogonalJet_axisReflection4,
      curvaturePart_orthogonalJet,curvature_contraction_orthogonal]
  · intro σ J
    rw [curvatureSquarePolynomial_eval,curvatureSquarePolynomial_eval,← orthogonalJet_coordinatePermutation4,
      curvaturePart_orthogonalJet,curvature_contraction_orthogonal]

theorem curvatureSquarePolynomial_gauge (b : Basis ι ℝ L)
    (G : LinearMap.BilinForm ℝ L) (hG : G.lieInvariant L) :
    InfinitesimalGaugeInvariant b (curvatureSquarePolynomial b G) := by
  intro x J
  let A := ∑ p : PlaneAxes,G (J (.inl p)) (J (.inl p))
  let B := ∑ p : PlaneAxes,G ⁅x,J (.inl p)⁆ ⁅x,J (.inl p)⁆
  have he (t : ℝ) : evalJetPolynomial b (curvatureSquarePolynomial b G)
      (J+t • gaugeDirection x J) = A+t^2*B := by
    rw [curvatureSquarePolynomial_eval]
    unfold A B
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    change G (J (.inl p)+t • ⁅x,J (.inl p)⁆) (J (.inl p)+t • ⁅x,J (.inl p)⁆) = _
    change (∀ x y z : L, G ⁅x,y⁆ z = -G y ⁅x,z⁆) at hG
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [hG x (J (.inl p)) (J (.inl p))]
    ring
  have hd := (hasDerivAt_const (0:ℝ) A).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const B)
  have hfun : (fun t : ℝ => evalJetPolynomial b (curvatureSquarePolynomial b G)
      (J+t • gaugeDirection x J)) = fun t => A+t^2*B := funext he
  rw [hfun]
  convert hd using 1
  norm_num

theorem evalJetPolynomial_injective (b : Basis ι ℝ L) :
    Function.Injective (evalJetPolynomial b) := by
  intro p q h
  apply MvPolynomial.funext
  intro z
  let J : Jet4 L := fun s => b.equivFun.symm (fun i => z (s,i))
  have hz : (fun v : JetVar ι => jetCoordinate b v J)=z := by
    funext v
    rcases v with ⟨s,i⟩
    change b.coord i (b.equivFun.symm (fun i => z (s,i))) = z (s,i)
    change b.equivFun (b.equivFun.symm (fun i => z (s,i))) i = z (s,i)
    rw [LinearEquiv.apply_symm_apply]
  have hh := congrFun h J
  simpa [evalJetPolynomial,hz] using hh

theorem curvatureSquarePolynomial_ne_zero [LieAlgebra.IsSimple ℝ L]
    (b : Basis ι ℝ L) (G : LinearMap.BilinForm ℝ L)
    (hGpos : ∀ x, x≠0→0<G x x) :
    curvatureSquarePolynomial b G≠0 := by
  classical
  let : Nontrivial L := LieAlgebra.IsSimple.nontrivial ℝ L
  obtain ⟨x,hx⟩ := exists_ne (0:L)
  let s : PlaneAxes := ⟨(0,1),by decide⟩
  let F : Curvature4 L := Pi.single s x
  intro he
  have hh := curvatureSquarePolynomial_eval b G (curvatureJet F)
  rw [he,curvaturePart_curvatureJet] at hh
  simp only [evalJetPolynomial,map_zero] at hh
  rw [Finset.sum_eq_single s] at hh
  · exact (hGpos x hx).ne' (by simpa [F] using hh.symm)
  · intro p _ hp
    simp [F,Pi.single_eq_of_ne hp]
  · simp

/-- The full weight-four invariant set is exactly the polynomial span of
the nonzero curvature-square invariant. This is a literal linear-space
identification in the original polynomial ring, not a count of test
values or of a finite enumeration of Lie algebras. -/
theorem compactSimple_marginal_polynomials_eq_span [LieAlgebra.IsSimple ℝ L]
    [FiniteDimensional ℝ L] (b : Basis ι ℝ L) (G : LinearMap.BilinForm ℝ L)
    (hGsym : ∀ x y, G x y=G y x) (hGpos : ∀ x, x≠0→0<G x x)
    (hGinv : G.lieInvariant L) :
    {p : MvPolynomial (JetVar ι) ℝ | p.IsWeightedHomogeneous jetWeight 4 ∧
      InfinitesimalGaugeInvariant b p ∧ HypercubicInvariant b p} =
    (Submodule.span ℝ {curvatureSquarePolynomial b G} : Set (MvPolynomial (JetVar ι) ℝ)) := by
  ext p
  change (_ ∧ _ ∧ _) ↔ p∈Submodule.span ℝ {curvatureSquarePolynomial b G}
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hp,hg,hh⟩
    obtain ⟨a,ha,_⟩ := compactSimple_hypercubic_homogeneous_four G hGsym hGpos hGinv b p hp hg hh
    refine ⟨a,evalJetPolynomial_injective b ?_⟩
    funext J
    rw [ha J,← curvatureSquarePolynomial_eval b G]
    simp [evalJetPolynomial,smul_eq_C_mul]
  · rintro ⟨a,rfl⟩
    refine ⟨?_,?_,?_⟩
    · rw [smul_eq_C_mul]
      exact (curvatureSquarePolynomial_weight b G).C_mul a
    · intro x J
      have hh := (curvatureSquarePolynomial_gauge b G hGinv x J).const_mul a
      simpa [evalJetPolynomial,smul_eq_C_mul] using hh
    · obtain ⟨h₁,h₂⟩ := curvatureSquarePolynomial_hypercubic b G
      constructor
      · intro k J
        have h := congrArg (a*·) (h₁ k J)
        simpa [evalJetPolynomial,smul_eq_C_mul] using h
      · intro σ J
        have h := congrArg (a*·) (h₂ σ J)
        simpa [evalJetPolynomial,smul_eq_C_mul] using h

theorem compactSimple_marginal_span_finrank [LieAlgebra.IsSimple ℝ L]
    (b : Basis ι ℝ L) (G : LinearMap.BilinForm ℝ L)
    (hGpos : ∀ x, x≠0→0<G x x) :
    Module.finrank ℝ (Submodule.span ℝ ({curvatureSquarePolynomial b G} :
      Set (MvPolynomial (JetVar ι) ℝ)))=1 :=
  finrank_span_singleton (curvatureSquarePolynomial_ne_zero b G hGpos)

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
end
