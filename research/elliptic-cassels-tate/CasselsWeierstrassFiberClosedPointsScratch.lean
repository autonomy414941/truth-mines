import CasselsWeierstrassResidueAvoidanceScratch
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassFiberClosedPointsScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassResidueAvoidanceScratch

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (W : WeierstrassCurve.Affine k)

private theorem verticalFiber_baseChange (a : k) :
    (verticalFiber W a).map (algebraMap k K) =
      verticalFiber (W.baseChange K) (algebraMap k K a) := by
  simp only [verticalFiber,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,Polynomial.map_neg,map_neg,map_pow,map_add,map_mul]
  rfl

private theorem horizontalFiber_baseChange (b : k) :
    (horizontalFiber W b).map (algebraMap k K) =
      horizontalFiber (W.baseChange K) (algebraMap k K b) := by
  simp only [horizontalFiber,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,Polynomial.map_sub,map_sub,map_pow,map_add,map_mul]
  rfl

variable [W.IsElliptic] (q : k[X]) [Fact (Irreducible q)]

/-- Each irreducible vertical factor gives a genuine point over its
residue extension; the x-coordinate is the chosen base value. -/
def verticalClosedPoint (a : k) (hq : q ∣ verticalFiber W a) :
    (W.baseChange (AdjoinRoot q)).Point := by
  let R := AdjoinRoot q
  letI : (W.baseChange R).IsElliptic :=
    inferInstanceAs (W.map (algebraMap k R)).IsElliptic
  refine Point.mk (x := algebraMap k R a) (y := AdjoinRoot.root q) ?_
  rw [← verticalFiber_equation,← verticalFiber_baseChange,Polynomial.eval_map]
  obtain ⟨s,hs⟩ := hq
  rw [hs,Polynomial.eval₂_mul]
  change q.eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q) * _ = _
  rw [AdjoinRoot.eval₂_root,zero_mul]

/-- Each irreducible horizontal factor likewise gives a genuine point
with the chosen y-coordinate. -/
def horizontalClosedPoint (b : k) (hq : q ∣ horizontalFiber W b) :
    (W.baseChange (AdjoinRoot q)).Point := by
  let R := AdjoinRoot q
  letI : (W.baseChange R).IsElliptic :=
    inferInstanceAs (W.map (algebraMap k R)).IsElliptic
  refine Point.mk (x := AdjoinRoot.root q) (y := algebraMap k R b) ?_
  rw [← horizontalFiber_equation,← horizontalFiber_baseChange,Polynomial.eval_map]
  obtain ⟨s,hs⟩ := hq
  rw [hs,Polynomial.eval₂_mul]
  change q.eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q) * _ = _
  rw [AdjoinRoot.eval₂_root,zero_mul]

theorem fiber_extension_degree : Module.finrank k (AdjoinRoot q) = q.natDegree :=
  finrank_quotient_span_eq_natDegree

#print axioms verticalClosedPoint
#print axioms horizontalClosedPoint
#print axioms fiber_extension_degree

end CasselsWeierstrassFiberClosedPointsScratch
