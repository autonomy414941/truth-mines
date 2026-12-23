module

public import TruthMines.HodgeChernLifting.Dihedral
public import TruthMines.HodgeChernLifting.TraceAlgebra
public import TruthMines.HodgeChernLifting.Basic

/-!
# Matrix-valued classes in the total Dolbeault algebra

The same closed graded traces extract the obstruction kernel in degree
two and its quartic pairings. Multiplication is the shuffle product
transported by the cohomology isomorphism.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open scoped DirectSum

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] (L : Submodule ℤ (V × V)) [DiscreteTopology L]
  [FiniteDimensional ℝ V] [IsZLattice ℝ L]

instance : Ring (Coh L) := DirectSum.ring (H L)

/-- Inclusion of one homogeneous component. -/
def pack (k : ℕ) : Mat (H L k) →ₗ[ℂ] Mat (Coh L) :=
  (DirectSum.lof ℂ ℕ (H L) k).mapMatrix

omit [FiniteDimensional ℝ V] [IsZLattice ℝ L] in
theorem pack_apply (k : ℕ) (a : Mat (H L k)) (i j : Fin 2) :
    pack L k a i j = DirectSum.of (H L) k (a i j) := rfl

theorem pack_compose {k l : ℕ} (a : Mat (H L k)) (b : Mat (H L l)) :
    pack L (k+l) (compose a b) = pack L k a * pack L l b := by
  ext i j : 1
  rw [pack_apply, compose, Matrix.mul_apply]
  simp only [map_sum,pack_apply,homogeneous_mul]

/-- The grading involution on the total matrix algebra. -/
def sign : Mat (Coh L) →+* Mat (Coh L) := (parity L).mapMatrix

theorem sign_apply (a : Mat (Coh L)) (i j : Fin 2) :
    sign L a i j = parity L (a i j) := rfl

theorem sign_involutive (a : Mat (Coh L)) : sign L (sign L a) = a := by
  ext i j : 1
  exact parity_involutive L (a i j)

theorem sign_one (a : Mat (H L 1)) : sign L (pack L 1 a) = -pack L 1 a := by
  ext i j : 1
  rw [sign_apply, Matrix.neg_apply, pack_apply, parity_of, pow_one, neg_one_smul, map_neg]

/-- Trace with a test tuple on the universal cover. -/
def test {n : ℕ} (v : Fin n → V × V) : Mat (Coh L) →ₗ[ℂ] ℂ :=
  (evaluate L v).comp (Matrix.traceLinearMap (Fin 2) ℂ (Coh L))

theorem test_apply {n : ℕ} (v : Fin n → V × V) (a : Mat (Coh L)) :
    test L v a = evaluate L v a.trace := rfl

theorem test_pack {n : ℕ} (v : Fin n → V × V) (a : Mat (H L n)) :
    test L v (pack L n a) = rep a.trace v := by
  have he : (pack L n a).trace = DirectSum.of (H L) n a.trace := by
    simp only [Matrix.trace, Matrix.diag, map_sum, pack_apply]
  rw [test_apply, he]
  change rep ((DirectSum.of (H L) n a.trace) n) v = _
  rw [DirectSum.of_eq_same]

theorem test_closed {n : ℕ} (hn : Even n) (v : Fin n → V × V) :
    IsTrace (sign L) (0 : Mat (Coh L) →ₗ[ℂ] Mat (Coh L)).toAddMonoidHom
      (test L v).toAddMonoidHom where
  cyclic a b := by
    change test L v (a*b) = test L v (b*sign L a)
    simp only [test_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum,sign_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      evaluate_cycle L hn v (a j i) (b i j)
  closed a := (test L v).map_zero

end TruthMines.HodgeChernLifting.Torus
