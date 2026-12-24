module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! # Universal quadratic contraction of the curvature slot commutators -/
@[expose] public section
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureWaveAlgebra
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable (R : V →ₗ[k] V →ₗ[k] Module.End k V)
/-- The curvature action on a tangent endomorphism, including its two argument slots. -/
def slotAction (s t a b : V) : Module.End k V :=
  ⁅R s t,R a b⁆ - R ((R s t) a) b - R a ((R s t) b)
/-- The sum of the two Bianchi commutation errors, using the first Bianchi identity. -/
theorem pointAlgebra (skew : ∀ x y, R x y = -R y x)
    (cyc : ∀ x y z, (R x y) z + (R y z) x + (R z x) y = 0) (e a b : V) :
    -(slotAction R e a b e + slotAction R e b e a) =
      ⁅R e a,R e b⁆ + ⁅R e a,R e b⁆ + R e ((R a b) e) +
        R b ((R e a) e) + R ((R e b) e) a := by
  have h : (R e a) b + (R a b) e - (R e b) a = 0 := by
    simpa only [skew b e, LinearMap.neg_apply, sub_eq_add_neg] using cyc e a b
  have hv : (R e b) a - (R e a) b = (R a b) e := by
    calc
      _ = (R a b) e - ((R e a) b + (R a b) e - (R e b) a) := by abel
      _ = _ := by rw [h,sub_zero]
  have hm : R e ((R e b) a) - R e ((R e a) b) = R e ((R a b) e) := by
    rw [← map_sub,hv]
  have swap : ⁅R e b,R e a⁆ = -⁅R e a,R e b⁆ := (lie_skew (R e b) (R e a)).symm
  unfold slotAction
  rw [skew b e,lie_neg,swap,skew ((R e a) b) e,←hm]
  abel

/-- Contract the Bianchi commutation errors: the remaining two Ricci terms vanish. -/
theorem contractedAlgebra {ι : Type*} [Fintype ι] (weight : ι → k) (F : ι → V)
    (skew : ∀ x y, R x y = -R y x)
    (cyc : ∀ x y z, (R x y) z + (R y z) x + (R z x) y = 0)
    (ric : ∀ x, ∑ i, weight i • ((R (F i) x) (F i)) = 0) (a b : V) :
    -(∑ i, weight i • (slotAction R (F i) a b (F i) +
        slotAction R (F i) b (F i) a)) =
    ∑ i, weight i • (⁅R (F i) a,R (F i) b⁆ + ⁅R (F i) a,R (F i) b⁆ +
      R (F i) ((R a b) (F i))) := by
  classical
  have tr1 : ∑ i, weight i • R b ((R (F i) a) (F i)) = 0 := by
    simpa only [map_sum,map_smul, map_zero] using congrArg (R b) (ric a)
  have tr2 : ∑ i, weight i • R ((R (F i) b) (F i)) a = 0 := by
    simpa only [map_sum,map_smul, LinearMap.flip_apply,map_zero] using congrArg (R.flip a) (ric b)
  rw [← Finset.sum_neg_distrib]
  simp_rw [← smul_neg, pointAlgebra R skew cyc]
  simp only [smul_add,Finset.sum_add_distrib] at tr1 tr2 ⊢
  rw [tr1,tr2,add_zero,add_zero]

end TruthMines.Core.Geometry.Lorentzian.CurvatureWaveAlgebra
