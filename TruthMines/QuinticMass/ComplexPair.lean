module

public import TruthMines.QuinticMass.Pure
public import TruthMines.QuinticMass.Blocks

/-!
# The mixed term is separately of type (1,1)
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

namespace Blocks

variable (s : Blocks V) {w : Cov V}

theorem rotate_P (hw : Fixed w s.T) (x y z t : V) :
    val4 w (s.P (s.T x)) (s.P (s.T y)) (s.Q z) (s.Q t) =
    val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) := by
  rw [s.PT,s.PT]
  exact hw.pair s.distinct (s.rotP _) (s.rotP _) (s.rotQ _) (s.rotQ _)

theorem rotate_Q (hw : Fixed w s.T) (x y z t : V) :
    val4 w (s.P x) (s.P y) (s.Q (s.T z)) (s.Q (s.T t)) =
    val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) := by
  rw [s.QT,s.QT]
  exact hw.other s.distinct (s.rotP _) (s.rotP _) (s.rotQ _) (s.rotQ _)

theorem lie_Q (hw : Fixed w s.T) (x y z t : V) :
    val4 w (s.P x) (s.P y) (Complex.I • s.Q z) (s.Q t) +
      val4 w (s.P x) (s.P y) (s.Q z) (Complex.I • s.Q t) = 0 := by
  let f := slots w (s.P x) (s.P y)
  have e : f (s.T (s.Q z)) (s.T (s.Q t)) = f (s.Q z) (s.Q t) := by
    simp only [f,slots_apply]
    rw [val4_pairs w (s.P x) (s.P y),val4_pairs w (s.P x) (s.P y)]
    exact hw.other s.distinct (s.rotP _) (s.rotP _) (s.rotQ _) (s.rotQ _)
  have h : f (s.T (s.Q z)) (s.T (s.T (s.Q t))) = f (s.Q z) (s.T (s.Q t)) := by
    simp only [f,slots_apply]
    rw [val4_pairs w (s.P x) (s.P y),val4_pairs w (s.P x) (s.P y)]
    exact hw.other s.distinct (s.rotP _) (s.rotP _) (s.rotQ _) (s.rotQ _).step
  rw [show s.T (s.T (s.Q t)) = s.b • s.T (s.Q t) - s.Q t from s.rotQ t,
    map_sub,map_smul,smul_eq_mul,e] at h
  rw [val4_pairs w _ _ (s.P x) (s.P y),val4_pairs w _ _ (s.P x) (s.P y)]
  change f (Complex.I • s.Q z) (s.Q t) + f (s.Q z) (Complex.I • s.Q t) = 0
  rw [s.scalarQ,s.scalarQ]
  simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  linear_combination -2*s.c * h

theorem lie_P (hw : Fixed w s.T) (hp : Pure w) (x y z t : V) :
    val4 w (Complex.I • s.P x) (s.P y) (s.Q z) (s.Q t) +
      val4 w (s.P x) (Complex.I • s.P y) (s.Q z) (s.Q t) = 0 := by
  linear_combination hp (s.P x) (s.P y) (s.Q z) (s.Q t) - s.lie_Q hw x y z t

theorem J_P (hw : Fixed w s.T) (hp : Pure w) (x y z t : V) :
    val4 w (s.P (Complex.I • x)) (s.P (Complex.I • y)) (s.Q z) (s.Q t) =
    val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) := by
  have h := s.lie_P hw hp x (Complex.I • y) z t
  rw [s.PJ,smul_smul,Complex.I_mul_I,neg_one_smul] at h
  have e : val4 w (s.P x) (-s.P y) (s.Q z) (s.Q t) =
      -val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) :=
    map_neg (slots w (s.Q z) (s.Q t) (s.P x)) (s.P y)
  rw [e,← sub_eq_add_neg] at h
  rw [s.PJ,s.PJ]
  exact sub_eq_zero.mp h

theorem J_Q (hw : Fixed w s.T) (x y z t : V) :
    val4 w (s.P x) (s.P y) (s.Q (Complex.I • z)) (s.Q (Complex.I • t)) =
    val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) := by
  have h := s.lie_Q hw x y z (Complex.I • t)
  rw [s.QJ,smul_smul,Complex.I_mul_I,neg_one_smul] at h
  have e : val4 w (s.P x) (s.P y) (s.Q z) (-s.Q t) =
      -val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) := by
    rw [val4_pairs w _ _ (s.P x) (s.P y),val4_pairs w _ _ (s.P x) (s.P y)]
    exact map_neg (slots w (s.P x) (s.P y) (s.Q z)) (s.Q t)
  rw [e,← sub_eq_add_neg] at h
  rw [s.QJ,s.QJ]
  exact sub_eq_zero.mp h

end Blocks

end

end TruthMines.QuinticMass
