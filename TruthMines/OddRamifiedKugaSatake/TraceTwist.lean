module

public import TruthMines.OddRamifiedKugaSatake.Recognition
public import TruthMines.OddRamifiedKugaSatake.TwoTerms

/-!
# Applying the comparison theorem to the real quadratic form

The two trace forms have the same period plane and Hodge complement.
The comparison from the changed polarization to the original is
multiplication by 1 + √2/2, with trace two and norm one half.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open CliffordAlgebra
open scoped TensorProduct QuadraticAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]


open Descent

variable {Q : QuadraticForm (E ℚ) V}

def inverseTwist (V : Type*) [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
    [IsScalarTower ℚ (E ℚ) V] : Module.End ℚ V :=
  LinearMap.id + (1 / 2 : ℚ) • act V

theorem inverse_apply (v : V) : inverseTwist V v = v + (1 / 2 : ℚ) • act V v := rfl

theorem inverse_mul (v : V) : fieldMap V (eta ℚ) (inverseTwist V v) = v := by
  have e : (eta ℚ).re = 2 ∧ (eta ℚ).im = -1 := by
    simp [eta, root]
  rw [fieldMap_apply, e.1, e.2, inverse_apply, map_add, map_smul, act_twice]
  module

def inverseQuadratic (V : Type*) [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
    [IsScalarTower ℚ (E ℚ) V] : Descent.Quadratic (inverseTwist V) where
  t := 2
  n := 1 / 2
  trace_pos := by norm_num
  norm_pos := by norm_num
  disc_pos := by norm_num
  relation v := by
    simp only [inverse_apply, map_add, map_smul, act_twice]
    module

theorem inverse_compares (Q : QuadraticForm (E ℚ) V) :
    Frame.Compares (realForm (changed Q)) (realForm (original Q))
      ((inverseTwist V).baseChange ℝ) :=
  polar_base fun v w => by rw [polar_multiplier, inverse_mul]

theorem scale_positive : 0 < Weights.principal.a + Weights.principal.b * s := by
  have := s_pos
  change 0 < Real.sqrt (1 / 2 + s / 4) + 1 / (4 * Real.sqrt (1 / 2 + s / 4)) * s
  positivity

theorem normalized_axis (Q : QuadraticForm (E ℚ) V) {x : Space V} (hx : action V x = s • x) :
    normalize Q Weights.principal x = (Weights.principal.a + Weights.principal.b * s) • x := by
  rw [normalize_apply, scale_apply, hx, smul_smul, add_smul]

theorem changed_axis (Q : QuadraticForm (E ℚ) V) {x : Space V} (hx : action V x = s • x)
    (z : Space V) :
    QuadraticMap.polar (realForm (changed Q)) x z =
      (2 - s) * QuadraticMap.polar (realForm (original Q)) x z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, hz, hw, mul_add]
  | tmul a v =>
    rw [← smul_inc, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
      polar_multiplier_plane Q hx, smul_eq_mul, smul_eq_mul, mul_left_comm]

def Period.alignment (D : Period Q) : D.toFrame.Aligned D.target where
  factor := Weights.principal.a + Weights.principal.b * s
  pos := scale_positive
  first := normalized_axis Q D.fixedX
  second := normalized_axis Q D.fixedY
  complement z hx hy := by
    change QuadraticMap.polar (realForm (changed Q)) (normalize Q Weights.principal D.x) z = 0 ∧
      QuadraticMap.polar (realForm (changed Q)) (normalize Q Weights.principal D.y) z = 0
    rw [normalized_axis Q D.fixedX, normalized_axis Q D.fixedY,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      changed_axis Q D.fixedX, changed_axis Q D.fixedY, hx, hy]
    simp

theorem Period.optimal_pair [FiniteDimensional ℚ V] (D : Period Q)
    (hp : D.toFrame.NegativeComplement) (ht : D.target.NegativeComplement)
    (e : V) {d : V} (hd : changed Q d ≠ 0) : TwoTerms D.toFrame D.target e d :=
  (inverseQuadratic V).two_terms hp (inverse_compares Q) D.alignment ht e hd

end KS

end TruthMines.OddRamifiedKugaSatake
