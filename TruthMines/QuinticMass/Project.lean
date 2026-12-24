module

public import TruthMines.QuinticMass.Different

/-!
# Separating the rational part of the mixed contraction
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

namespace Blocks
variable (s : Blocks V) (w : Cov V) (x y z t : V)

def pairSum : ℝ :=
  val4 w (s.P x) (s.P y) z t + val4 w (s.Q x) (s.Q y) z t

def bothSum : ℝ := s.pairSum w x y (s.P z) (s.P t) + s.pairSum w x y (s.Q z) (s.Q t)

def mixed : ℝ :=
  val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) +
    val4 w (s.Q x) (s.Q y) (s.P z) (s.P t)

theorem pair_project :
    10 * s.pairSum w x y z t = 5 * val4 w x y z t + val4 w (s.D x) (s.D y) z t := by
  let f := slots w z t
  have h : f x y = f (s.P x + s.Q x) (s.P y + s.Q y) := by rw [s.split,s.split]
  change 10 * (f (s.P x) (s.P y) + f (s.Q x) (s.Q y)) =
    5 * f x y + f (s.D x) (s.D y)
  rw [h, D, D, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc,← pow_two,s.d_sq]
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply]
  ring

theorem both_symmetric : s.bothSum w z t x y = s.bothSum w x y z t := by
  unfold bothSum pairSum
  rw [val4_pairs w (s.P x) (s.P y) (s.P z) (s.P t),
    val4_pairs w (s.P x) (s.P y) (s.Q z) (s.Q t),
    val4_pairs w (s.Q x) (s.Q y) (s.P z) (s.P t),
    val4_pairs w (s.Q x) (s.Q y) (s.Q z) (s.Q t)]
  ring

theorem both_project :
    10 * s.bothSum w x y z t = 5 * s.pairSum w x y z t + s.pairSum w x y (s.D z) (s.D t) := by
  rw [← s.both_symmetric, bothSum, mul_add,s.pair_project,s.pair_project]
  unfold pairSum
  rw [val4_pairs w (s.P x) (s.P y) z t,val4_pairs w (s.Q x) (s.Q y) z t,
    val4_pairs w (s.P x) (s.P y) (s.D z) (s.D t),
    val4_pairs w (s.Q x) (s.Q y) (s.D z) (s.D t)]
  ring

theorem mixed_project :
    10 * s.mixed w x y z t =
    5 * s.bothSum w x y z t - s.bothSum w (s.D x) y (s.D z) t := by
  unfold bothSum pairSum mixed
  rw [s.PD, s.PD, s.QD, s.QD]
  have h (X Y Z U : V) (c : ℝ) :
      val4 w X Y (c • Z) U = c * val4 w X Y Z U := by
    rw [val4_pairs w _ _ X Y,val4_smul₁, val4_pairs w X Y Z U]
  simp only [val4_smul₁,h,neg_mul,mul_neg,neg_neg,← mul_assoc,← pow_two,s.d_sq]
  ring

theorem mixed_symmetric : s.mixed w z t x y = s.mixed w x y z t := by
  unfold mixed
  rw [val4_pairs w (s.P x) (s.P y) (s.Q z) (s.Q t),
    val4_pairs w (s.Q x) (s.Q y) (s.P z) (s.P t), add_comm]

end Blocks

end

end TruthMines.QuinticMass
