module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions and Claims for Finite-Dimensional Stability of Rotations (Quartic Obstruction)

Defines the binomially weighted planes `evenPlane` (`J_e`) and `oddPlane` (`J_o`) in `ℓ₄³`,
their tensor powers in `ℓ₄^{3^h}`, and the two headline claims:
- `Claim.quarticPlaneIsometryExtensionObstruction`
- `Claim.quarticTensorPowerExtensionGrowth`
-/

open scoped ENNReal

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

instance fact_one_le_four_ennreal : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The space `ℓ₄³` over `𝕜`. -/
abbrev L4 (𝕜 : Type*) [RCLike 𝕜] := PiLp 4 (fun _ : Fin 3 => 𝕜)

/-- The binomial weight `c_j = binom(5, j)^{1/4}`. -/
noncomputable def weight (j : ℕ) : ℝ := ((Nat.choose 5 j : ℕ) : ℝ) ^ ((4 : ℕ)⁻¹ : ℝ)

/-- The map `(s, t) ↦ (c_{ν(i)} (s + ν(i) t))_i` for a choice of three nodes `ν`. -/
noncomputable def planeMap {𝕜 : Type*} [RCLike 𝕜] (node : Fin 3 → ℕ) : 𝕜 × 𝕜 →ₗ[𝕜] L4 𝕜 where
  toFun z := WithLp.toLp 4 (fun i => ((weight (node i) : ℝ) : 𝕜) * (z.1 + (node i : 𝕜) * z.2))
  map_add' z w := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
    ring
  map_smul' a z := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.smul_apply, RingHom.id_apply]
    ring

/-- `J_e`: the even nodes `0, 2, 4`. -/
noncomputable def evenPlane (𝕜 : Type*) [RCLike 𝕜] : 𝕜 × 𝕜 →ₗ[𝕜] L4 𝕜 :=
  planeMap (fun i => 2 * (i : ℕ))

/-- `J_o`: the odd nodes `1, 3, 5`. -/
noncomputable def oddPlane (𝕜 : Type*) [RCLike 𝕜] : 𝕜 × 𝕜 →ₗ[𝕜] L4 𝕜 :=
  planeMap (fun i => 2 * (i : ℕ) + 1)

/-- The space `ℓ₄^{3^h}`, with coordinates indexed by words of length `h` over `Fin 3`. -/
abbrev L4Pow (𝕜 : Type*) [RCLike 𝕜] (h : ℕ) := PiLp 4 (fun _ : Fin h → Fin 3 => 𝕜)

/-- The elementary tensor `f₁ ⊗ ⋯ ⊗ f_h ∈ ℓ₄^{3^h}`. -/
noncomputable def tensorPow {𝕜 : Type*} [RCLike 𝕜] {h : ℕ} (f : Fin h → L4 𝕜) : L4Pow 𝕜 h :=
  WithLp.toLp 4 (fun w => ∏ l, f l (w l))

/-- At the exceptional exponent `p = 4`, the binomially weighted planes
`J_e (s, t) = (c_j (s + j t))_{j = 0, 2, 4}` and `J_o (s, t) = (c_j (s + j t))_{j = 1, 3, 5}`,
`c_j = binom(5, j)^{1/4}`, of `ℓ₄³` over `ℝ` or `ℂ` are injective with isometric ranges, so
`u = J_o J_e⁻¹` is a linear isometry between two planes of `ℓ₄³`; yet every linear extension
`T : ℓ₄³ → ℓ₄³` of `u` has `‖T‖⁴ ≥ 68608 / 66929 > 1`. This is the base case `h = 1` of the
even-exponent obstruction to extending isometries between subspaces of `ℓ_p^n` with distortion
bounded independently of the dimension (Cabello Sánchez–Ferenczi–Randrianantoanina, Problem 5.1). -/
def QuarticPlaneIsometryExtensionObstruction : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜],
    Function.Injective (evenPlane 𝕜) ∧ Function.Injective (oddPlane 𝕜) ∧
    (∀ z : 𝕜 × 𝕜, ‖oddPlane 𝕜 z‖ = ‖evenPlane 𝕜 z‖) ∧
    (∀ T : L4 𝕜 →L[𝕜] L4 𝕜, (∀ z, T (evenPlane 𝕜 z) = oddPlane 𝕜 z) →
      (68608 / 66929 : ℝ) ≤ ‖T‖ ^ 4) ∧
    ¬ ∃ T : L4 𝕜 →L[𝕜] L4 𝕜, ‖T‖ ≤ 1 ∧ ∀ z, T (evenPlane 𝕜 z) = oddPlane 𝕜 z

/-- Tensor powers of the quartic example. Identify `ℓ₄^{3^h}` with `PiLp 4` over the words
`Fin h → Fin 3`, the elementary tensor of `f₁, …, f_h ∈ ℓ₄³` being `w ↦ ∏ l, f_l (w l)`. Every
linear `T : ℓ₄^{3^h} → ℓ₄^{3^h}` that sends `J_e z₁ ⊗ ⋯ ⊗ J_e z_h` to `J_o z₁ ⊗ ⋯ ⊗ J_o z_h` for
all `z₁, …, z_h ∈ 𝕜²` (that is, every extension of `u^{⊗h}`) has `‖T‖⁴ ≥ (68608 / 66929)^h`.
So the least norm of such an extension grows at least like the positive power
`(3^h)^{log(68608/66929) / (4 log 3)}` of the dimension. -/
def QuarticTensorPowerExtensionGrowth : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (h : ℕ) (T : L4Pow 𝕜 h →L[𝕜] L4Pow 𝕜 h),
    (∀ z : Fin h → 𝕜 × 𝕜,
      T (tensorPow fun l => evenPlane 𝕜 (z l)) = tensorPow fun l => oddPlane 𝕜 (z l)) →
    (68608 / 66929 : ℝ) ^ h ≤ ‖T‖ ^ 4

/-- Claim: base quartic extension obstruction in `ℓ₄³`. -/
def Claim.quarticPlaneIsometryExtensionObstruction : Prop :=
  QuarticPlaneIsometryExtensionObstruction

/-- Claim: tensor-power extension norm growth in `ℓ₄^{3^h}`. -/
def Claim.quarticTensorPowerExtensionGrowth : Prop :=
  QuarticTensorPowerExtensionGrowth

end TruthMines.Results.FiniteDimensionalRotationStability
