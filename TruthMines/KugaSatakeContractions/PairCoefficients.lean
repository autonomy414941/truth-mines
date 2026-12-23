module

public import TruthMines.KugaSatakeContractions.Twin
public import TruthMines.KugaSatakeContractions.TwoIsometries

/-!
# Two rational coefficients on all even products

The same two rational vectors recover the transformed pair in
both signs. They solve a two-by-two rational system with determinant
the positive discriminant of the comparison polynomial.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable {A : Module.End ℚ V}

namespace Quadratic

/-- Solve the two simultaneous equations over the rationals. -/
theorem solve_pair {W : Type*} [AddCommGroup W] [Module ℚ W] (D : Quadratic A) (M N : W) :
    ∃ X Y : W, D.t • X + (2 * D.n) • Y = M ∧ D.t • Y + (2 : ℚ) • X = N := by
  let c := D.t ^ 2 - 4 * D.n
  let x := D.t • M - (2 * D.n) • N
  let y := D.t • N - (2 : ℚ) • M
  refine ⟨c⁻¹ • x, c⁻¹ • y, ?_, ?_⟩
  · rw [smul_comm D.t c⁻¹, smul_comm (2 * D.n) c⁻¹, ← smul_add,
      show D.t • x + (2 * D.n) • y = c • M by unfold x y c; module,
      inv_smul_smul₀ D.disc_pos.ne']
  · rw [smul_comm D.t c⁻¹, smul_comm (2 : ℚ) c⁻¹, ← smul_add,
      show D.t • y + (2 : ℚ) • x = c • N by unfold x y c; module,
      inv_smul_smul₀ D.disc_pos.ne']

theorem solve_real (D : Quadratic A) {a : ℝ} (ha : a ^ 2 = D.n)
    {X Y M N : even r} (hM : D.t • X + (2 * D.n) • Y = M)
    (hN : D.t • Y + (2 : ℚ) • X = N) :
    D.scale a ^ 2 • (realize r X + a • realize r Y) =
      realize r M + a • realize r N := by
  rw [D.scale_sq ha, ← hM, ← hN]
  simp only [map_add, map_smul (realize r), ← Rat.cast_smul_eq_qsmul ℝ,
    Rat.cast_mul, Rat.cast_ofNat]
  rw [← ha]
  module

/-- The constant term in the unnormalized product. -/
def main (D : Quadratic A) (r : QuadraticForm ℚ V) (v w : V) :=
  (even.ι r).bilin (A v) (A w) + D.n • (even.ι r).bilin v w

/-- The coefficient of the radical in the unnormalized product. -/
def cross (A : Module.End ℚ V) (r : QuadraticForm ℚ V) (v w : V) :=
  (even.ι r).bilin (A v) w + (even.ι r).bilin v (A w)

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

theorem unscaled {a : ℝ} (ha : a ^ 2 = D.n) (v w : V) :
    D.scale a ^ 2 • (even.ι (realForm r)).bilin
      (D.iso hp h ha (inc v)) (D.iso hp h ha (inc w)) =
      realize r (D.main r v w) + a • realize r (cross A r v w) := by
  let B := (even.ι (realForm r)).bilin
  have he (x y : Space V) :
      D.scale a ^ 2 • B ((D.scale a)⁻¹ • x) ((D.scale a)⁻¹ • y) = B x y := by
    rw [map_smul B, LinearMap.smul_apply, map_smul, smul_smul (D.scale a)⁻¹,
      ← sq, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (D.scale_ne ha))]
  rw [D.iso_inc hp h ha, D.iso_inc hp h ha, he]
  simp only [B, main, cross, map_add, LinearMap.add_apply, realize_pair, map_smul,
    LinearMap.smul_apply]
  rw [← Rat.cast_smul_eq_qsmul ℝ D.n, ← ha]
  module

theorem pair_twin (v w : V) :
    Twin D.delta r
      ((even.ι (realForm r)).bilin (D.iso hp h D.delta_sq (inc v)) (D.iso hp h D.delta_sq (inc w)))
      ((even.ι (realForm r)).bilin (D.iso hp h D.neg_sq (inc v)) (D.iso hp h D.neg_sq (inc w))) := by
  obtain ⟨X, Y, hM, hN⟩ := D.solve_pair (D.main r v w) (cross A r v w)
  refine ⟨X, Y, ?_, ?_⟩
  · apply smul_right_injective _ (pow_ne_zero 2 (D.scale_ne D.delta_sq))
    dsimp only
    rw [D.unscaled hp h D.delta_sq, D.solve_real D.delta_sq hM hN]
  · apply smul_right_injective _ (pow_ne_zero 2 (D.scale_ne D.neg_sq))
    dsimp only
    rw [sub_eq_add_neg, ← neg_smul, D.unscaled hp h D.neg_sq, D.solve_real D.neg_sq hM hN]

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions
