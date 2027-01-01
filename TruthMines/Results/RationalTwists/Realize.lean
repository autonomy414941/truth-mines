module

public import TruthMines.Results.RationalTwists.Slices
public import TruthMines.Results.RationalTwists.Shifts

/-!
# Real models of rational plane curves

The polynomial relation produced by specialization can be used
on a real grid without changing its zero set on rational points.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open scoped Polynomial.Bivariate

def realCurve (P : Plane) : Curve :=
  MvPolynomial.aeval (duo (C X : Curve) Y) P

lemma real_eval (P : Plane) (x y : ℚ) :
    (realCurve P).evalEval (x : ℝ) (y : ℝ) =
      (MvPolynomial.aeval (duo x y) P : ℚ) := by
  let f : Curve →ₐ[ℚ] ℝ := (evalEvalRingHom (x : ℝ) (y : ℝ)).toRatAlgHom
  have he : f.comp (MvPolynomial.aeval (duo (C X : Curve) Y)) =
      (algebraMap ℚ ℝ).toRatAlgHom.comp (MvPolynomial.aeval (duo x y)) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    cases i
    · exact evalEval_X _ _
    · change evalEval (x : ℝ) (y : ℝ) (C X) = (x : ℝ)
      rw [evalEval_C,eval_X]
  exact DFunLike.congr_fun he P

lemma realCurve_ne {P : Plane} (hP : P ≠ 0) : realCurve P ≠ 0 := by
  intro he
  apply hP
  apply MvPolynomial.funext
  intro z
  have hh := real_eval P (z true) (z false)
  rw [he,evalEval_zero,MvPolynomial.aeval_eq_eval,
    show duo (z true) (z false) = z by funext i; cases i <;> rfl] at hh
  rw [map_zero]
  exact_mod_cast hh.symm

def exception (Q : Plane) (p : Point) :=
  MvPolynomial.aeval (duo (ratio p) (p.2 : ℚ)) Q = 0

def exceptCells (Q : Plane) (r : Finset ℤ) :=
  (slices (Bivariate.swap (realCurve Q)) r (fun i => (i : ℝ)) (fun i => 1/(i : ℝ))).image Prod.swap

lemma mem_exception {Q : Plane} {p : Point} {r : Finset ℤ}
    (hi : p.1 ∈ r) (hj : p.2 ∈ r) (hp : 0 < p.2) (h : exception Q p) : p ∈ exceptCells Q r := by
  have hp' : (0 : ℝ) < p.2 := by exact_mod_cast hp
  apply swapped_slices hi hj (show 0 < 1 / (p.2 : ℝ) by positivity)
  refine ⟨(ratio p : ℝ),?_,?_⟩
  · rw [show (ratio p : ℝ) = edge (1/(p.2 : ℝ)) p.1 by
      rw [ratio,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,edge]; ring]
    exact (edge_mem (by positivity) _).1
  · have hh := real_eval Q (ratio p) p.2
    rw [Rat.cast_intCast,h,Rat.cast_zero] at hh
    exact hh

def curveCost (P : Plane) := sliceCost (Bivariate.swap (realCurve P))

lemma card_exception {Q : Plane} (hQ : Q ≠ 0) (r : Finset ℤ) :
    #(exceptCells Q r) ≤ curveCost Q * #r := by
  have hc : Bivariate.swap (realCurve Q) ≠ 0 :=
    (map_ne_zero_iff _ Bivariate.swap.injective).mpr (realCurve_ne hQ)
  exact card_image_le.trans (card_slices hc r Int.cast_injective _)

end RationalTwists
