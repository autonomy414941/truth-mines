module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions and Claims for Finite-Dimensional Stability of Rotations

Formalizes **Problem 5.1** of F. Cabello Sánchez, V. Ferenczi, and B. Randrianantoanina,
*On Mazur rotations problem and its multidimensional versions* (*São Paulo J. Math. Sci.*, 2022,
arXiv:2012.08344v2, p. 46):

* Existing quartic obstruction claims (preserved unchanged):
  - `Claim.quarticPlaneIsometryExtensionObstruction`
  - `Claim.quarticTensorPowerExtensionGrowth`
* Theorem 1 (δ-transitivity):
  - `Claim.orbitDefect_banachMazur_bound`
  - `Claim.orbitDefect_banachMazur_sharp`
* Theorem 2 & Corollary (unit-vector transport, non-even subspace isometry extension in `ℓ_p^n`,
  and negative resolution of Problem 5.1 under δ-asymptotic transitivity):
  - `Claim.lpSpace_unitVector_transport`
  - `Claim.lpSpace_subspace_isometry_extension_nonEven`
  - `Claim.problem51_asymptotic_transitivity_counterexample`
-/

open scoped ENNReal

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

/-! ### Existing quartic definitions and claims (preserved unchanged) -/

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

/-! ### Shared definitions for Problem 5.1 (Cabello Sánchez–Ferenczi–Randrianantoanina) -/

/-- Finite-dimensional `ℓ_p^n` space over `𝕂` (`ℝ` or `ℂ`). -/
abbrev LpSpace (𝕂 : Type*) [RCLike 𝕂] (p : ℝ≥0∞) (n : ℕ) :=
  PiLp p (fun _ : Fin n => 𝕂)

/-- The Banach–Mazur distance `d_BM(X, Y) = inf { ‖T‖ ‖T⁻¹‖ | T : X ≃L[𝕂] Y }`. -/
noncomputable def banachMazurDist (𝕂 : Type*) [RCLike 𝕂] (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕂 Y] : ℝ :=
  sInf { d : ℝ | ∃ T : X ≃L[𝕂] Y, d = ‖(T : X →L[𝕂] Y)‖ * ‖(T.symm : Y →L[𝕂] X)‖ }

/-- Distance from `y` to the orbit of `x` under surjective linear isometries `X ≃ₗᵢ[𝕂] X`. -/
noncomputable def orbitGap (𝕂 : Type*) [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] (x y : X) : ℝ :=
  sInf { r : ℝ | ∃ U : X ≃ₗᵢ[𝕂] X, r = ‖U x - y‖ }

/-- The orbit defect `δ_X = sup_{x, y ∈ S_X} inf_{U ∈ G} ‖U x - y‖`. -/
noncomputable def orbitDefect (𝕂 : Type*) [RCLike 𝕂] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] : ℝ :=
  sSup { r : ℝ | ∃ x ∈ Metric.sphere (0 : X) 1, ∃ y ∈ Metric.sphere (0 : X) 1,
    r = orbitGap 𝕂 x y }

/-- A normed space `X` is `δ`-asymptotically transitive if any two unit vectors are sent to
each other by an automorphism `T : X ≃L[𝕂] X` with `max ‖T‖ ‖T⁻¹‖ ≤ 1 + δ`. -/
def IsAsymptoticallyTransitive (𝕂 : Type*) [RCLike 𝕂] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] (δ : ℝ) : Prop :=
  ∀ x ∈ Metric.sphere (0 : X) 1, ∀ y ∈ Metric.sphere (0 : X) 1,
    ∃ T : X ≃L[𝕂] X, T x = y ∧
      max ‖(T : X →L[𝕂] X)‖ ‖(T.symm : X →L[𝕂] X)‖ ≤ 1 + δ

/-- Existence of a norm-one continuous linear projection onto a hyperplane (codimension-one
subspace) of `X`. -/
def HasNormOneHyperplaneProjection (𝕂 : Type*) [RCLike 𝕂] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] : Prop :=
  ∃ (H : Submodule 𝕂 X) (P : X →L[𝕂] X),
    Module.finrank 𝕂 (X ⧸ H) = 1 ∧
    P.comp P = P ∧
    LinearMap.range P.toLinearMap = H ∧
    ‖P‖ = 1

/-- Every linear isometry between subspaces of `X` extends to an automorphism of `X` with
both forward and inverse operator norms at most `C`. -/
def HasSubspaceIsometryExtensionBound (𝕂 : Type*) [RCLike 𝕂] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] (C : ℝ) : Prop :=
  ∀ (E F : Submodule 𝕂 X) (u : E ≃ₗᵢ[𝕂] F),
    ∃ T : X ≃L[𝕂] X,
      (∀ x : E, T (x : X) = (u x : X)) ∧
      max ‖(T : X →L[𝕂] X)‖ ‖(T.symm : X →L[𝕂] X)‖ ≤ C

/-- The interpolation distance parameter `r(p) = |1 - 2/p|` for `1 ≤ p < ∞`, and `1` for
`p = ∞`. -/
noncomputable def lpExponentGap (p : ℝ≥0∞) : ℝ :=
  if p = ∞ then 1 else |1 - 2 / p.toReal|

/-! ### Headline claims resolving Problem 5.1 -/

/-- Claim (Theorem 1, upper bound): for every nonzero finite-dimensional normed space `X` over
`𝕂 ∈ {ℝ, ℂ}` with orbit defect `δ_X < 1`, `d_BM(X, ℓ_2^n) ≤ (1 - δ_X^2)^(-1/2)`. -/
def Claim.orbitDefect_banachMazur_bound : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    [FiniteDimensional 𝕂 X] [Nontrivial X],
    orbitDefect 𝕂 X < 1 →
    banachMazurDist 𝕂 X (EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X))) ≤
      (1 - (orbitDefect 𝕂 X) ^ 2) ^ (-(1 / 2 : ℝ))

/-- Claim (Theorem 1, sharpness and cutoff `δ < 1`):
1. Regular `(4j + 2)`-gon real normed planes (`j ≥ 1`) achieve exact equality
   `d_BM(X, ℓ_2^2) = (1 - δ_X^2)^(-1/2)` with positive defects `δ_X = sin(π / (4j + 2)) → 0`.
2. Real `ℓ_∞^n` (`n ≥ 1`) satisfies `δ_{ℓ_∞^n} ≤ 1` while `d_BM(ℓ_∞^n, ℓ_2^n) = √n`, showing
   that the cutoff `δ < 1` is sharp for any dimension-independent bound. -/
def Claim.orbitDefect_banachMazur_sharp : Prop :=
  (∀ j : ℕ, 1 ≤ j →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : FiniteDimensional ℝ X) (_ : Nontrivial X),
      Module.finrank ℝ X = 2 ∧
      orbitDefect ℝ X = Real.sin (Real.pi / (4 * j + 2 : ℝ)) ∧
      0 < orbitDefect ℝ X ∧ orbitDefect ℝ X < 1 ∧
      banachMazurDist ℝ X (EuclideanSpace ℝ (Fin 2)) =
        (1 - (orbitDefect ℝ X) ^ 2) ^ (-(1 / 2 : ℝ))) ∧
  (∀ n : ℕ, 1 ≤ n →
    orbitDefect ℝ (LpSpace ℝ ∞ n) ≤ 1 ∧
    banachMazurDist ℝ (LpSpace ℝ ∞ n) (EuclideanSpace ℝ (Fin n)) = Real.sqrt n)

/-- Claim (Theorem 2, unit-vector transport): for every `1 ≤ p < ∞` and any two unit vectors
`x, y ∈ ℓ_p^n` over `𝕂 ∈ {ℝ, ℂ}`, there is an automorphism `T` with `T x = y` and
`max ‖T‖ ‖T⁻¹‖ ≤ 18^|1 - 2/p|` (in particular `1` for `p = 2`). -/
def Claim.lpSpace_unitVector_transport : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ (n : ℕ) (x y : LpSpace 𝕂 p n),
      x ∈ Metric.sphere (0 : LpSpace 𝕂 p n) 1 →
      y ∈ Metric.sphere (0 : LpSpace 𝕂 p n) 1 →
      ∃ T : LpSpace 𝕂 p n ≃L[𝕂] LpSpace 𝕂 p n,
        T x = y ∧
        max ‖(T : LpSpace 𝕂 p n →L[𝕂] LpSpace 𝕂 p n)‖
            ‖(T.symm : LpSpace 𝕂 p n →L[𝕂] LpSpace 𝕂 p n)‖ ≤
          (18 : ℝ) ^ (lpExponentGap p)

/-- Claim (Theorem 2, subspace isometry extension off even integers `≥ 4`): for every
`1 ≤ p < ∞` not an even integer `≥ 4` (including `p = 2` with bound `1`), every linear isometry
between subspaces of `ℓ_p^n` over `𝕂 ∈ {ℝ, ℂ}` extends to an automorphism `T` with
`max ‖T‖ ‖T⁻¹‖ ≤ 18^|1 - 2/p|`. -/
def Claim.lpSpace_subspace_isometry_extension_nonEven : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    (∀ k : ℕ, 2 ≤ k → p ≠ ((2 * k : ℕ) : ℝ≥0∞)) →
    ∀ n : ℕ,
      HasSubspaceIsometryExtensionBound 𝕂 (LpSpace 𝕂 p n) ((18 : ℝ) ^ (lpExponentGap p))

/-- Claim (Corollary, negative answer to Problem 5.1 under δ-asymptotic transitivity):
for every `δ > 0` and `M : ℝ`, over both `ℝ` and `ℂ`, there exists a nonzero finite-dimensional
normed space `X` that is `δ`-asymptotically transitive, admits a norm-1 hyperplane projection,
and satisfies `(1 + δ)`-extension of all linear isometries between subspaces of every dimension,
yet `d_BM(X, ℓ_2^{dim X}) > M`. -/
def Claim.problem51_asymptotic_transitivity_counterexample : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (δ M : ℝ), 0 < δ →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕂 X)
      (_ : FiniteDimensional 𝕂 X) (_ : Nontrivial X),
      IsAsymptoticallyTransitive 𝕂 X δ ∧
      HasNormOneHyperplaneProjection 𝕂 X ∧
      HasSubspaceIsometryExtensionBound 𝕂 X (1 + δ) ∧
      M < banachMazurDist 𝕂 X (EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X)))

end TruthMines.Results.FiniteDimensionalRotationStability
