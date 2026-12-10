import TruthMines.Frontier
import TruthMines.FiniteDimensionalRotationStability.TensorPowers

/-! # Finite-dimensional stability of rotations: the quartic extension obstruction and its tensor powers -/

namespace TruthMines.FiniteDimensionalRotationStability

/-- At the exceptional exponent `p = 4`, the binomially weighted planes
`J_e (s, t) = (c_j (s + j t))_{j = 0, 2, 4}` and `J_o (s, t) = (c_j (s + j t))_{j = 1, 3, 5}`,
`c_j = binom(5, j)^{1/4}`, of `ℓ₄³` over `ℝ` or `ℂ` are injective with isometric ranges, so
`u = J_o J_e⁻¹` is a linear isometry between two planes of `ℓ₄³`; yet every linear extension
`T : ℓ₄³ → ℓ₄³` of `u` has `‖T‖⁴ ≥ 68608 / 66929 > 1`. This is the base case `h = 1` of the
even-exponent obstruction to extending isometries between subspaces of `ℓ_p^n` with distortion
bounded independently of the dimension (Cabello Sánchez–Ferenczi–Randrianantoanina, Problem 5.1). -/
@[open_question, search_keys "Cabello Sánchez Ferenczi Randrianantoanina"
  "finite-dimensional stability of rotations" "isometry extension l_p even exponent"]
def QuarticPlaneIsometryExtensionObstruction : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜],
    Function.Injective (evenPlane 𝕜) ∧ Function.Injective (oddPlane 𝕜) ∧
    (∀ z : 𝕜 × 𝕜, ‖oddPlane 𝕜 z‖ = ‖evenPlane 𝕜 z‖) ∧
    (∀ T : L4 𝕜 →L[𝕜] L4 𝕜, (∀ z, T (evenPlane 𝕜 z) = oddPlane 𝕜 z) →
      (68608 / 66929 : ℝ) ≤ ‖T‖ ^ 4) ∧
    ¬ ∃ T : L4 𝕜 →L[𝕜] L4 𝕜, ‖T‖ ≤ 1 ∧ ∀ z, T (evenPlane 𝕜 z) = oddPlane 𝕜 z

theorem quarticPlaneIsometryExtensionObstruction_proved :
    QuarticPlaneIsometryExtensionObstruction := fun _ _ =>
  ⟨evenPlane_injective, oddPlane_injective, norm_oddPlane_eq_norm_evenPlane,
    extension_opNorm_pow_four_ge, not_exists_contractive_extension⟩

/-- Tensor powers of the quartic example. Identify `ℓ₄^{3^h}` with `PiLp 4` over the words
`Fin h → Fin 3`, the elementary tensor of `f₁, …, f_h ∈ ℓ₄³` being `w ↦ ∏ l, f_l (w l)`. Every
linear `T : ℓ₄^{3^h} → ℓ₄^{3^h}` that sends `J_e z₁ ⊗ ⋯ ⊗ J_e z_h` to `J_o z₁ ⊗ ⋯ ⊗ J_o z_h` for
all `z₁, …, z_h ∈ 𝕜²` (that is, every extension of `u^{⊗h}`) has `‖T‖⁴ ≥ (68608 / 66929)^h`.
So the least norm of such an extension grows at least like the positive power
`(3^h)^{log(68608/66929) / (4 log 3)}` of the dimension. -/
@[open_question, search_keys "Cabello Sánchez Ferenczi Randrianantoanina"
  "tensor power isometry extension l_4" "isometry extension dimension growth"]
def QuarticTensorPowerExtensionGrowth : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (h : ℕ) (T : L4Pow 𝕜 h →L[𝕜] L4Pow 𝕜 h),
    (∀ z : Fin h → 𝕜 × 𝕜,
      T (tensorPow fun l => evenPlane 𝕜 (z l)) = tensorPow fun l => oddPlane 𝕜 (z l)) →
    (68608 / 66929 : ℝ) ^ h ≤ ‖T‖ ^ 4

theorem quarticTensorPowerExtensionGrowth_proved : QuarticTensorPowerExtensionGrowth :=
  fun _ _ h T hT => tensor_extension_opNorm_pow_four_ge h T hT

end TruthMines.FiniteDimensionalRotationStability
