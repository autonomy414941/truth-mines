module

public import TruthMines.RotatingDegenerateHawkingRigidity.Defs

/-!
# Step 1: Equivariant Boosted Gaussian Null Collar and All-Order Formal Axial Jet Vanishing

Formalizes Step 1 of smooth Hawking local rigidity at a rotating mean-degenerate (`⟨κ⟩ = 0`) 4D
Einstein pure-vacuum horizon component (`arXiv:0809.2659`, §2, Lemma 1 eq. (32) and eqs. (49)–(54);
`arXiv:2305.07329`, §3, Proposition 3.1 and Theorem 3.2; `arXiv:2306.17512`, Theorem 1.2):

1. **Raychaudhuri zero-shear upgrade**: on a smooth `T`-invariant non-expanding null horizon `H`
   in a 4D pure-vacuum spacetime (`Ric(g) = 0`), vanishing null expansion (`θ = 0`) implies
   vanishing null shear (`σ̂ = 0`), so the stationary generator shift `s` is an intrinsic Killing
   vector field of the compact Riemannian `2`-sphere `(Σ₀, γ|_{Σ₀})`.
2. **Automatic `N = 1` periodicity on `S²` and smooth `α̃ = 0` reslicing**: because `Isom(S², γ)`
   has maximal torus rank `N = 1`, any nonzero intrinsic Killing field `s` on `(S², γ)` has closed
   periodic orbits `s = Ω_rot Z₀` (`Ω_rot ≠ 0`, minimal period `2π`, zero Diophantine obstruction).
   Solving `ℒ_s F = α` via elliptic divergence `Δ_γ F = -(1/2) div_γ β` and `ℒ_s ũ = 1 - e^{-F}`
   via the explicit smooth periodic integral `(32)` produces a smooth `T`-transverse cross-section
   `Σ̃₀` with pointwise vanishing generator acceleration `α̃ ≡ 0` on `H`.
3. **Intrinsic extremal Kerr near-horizon identification and boosted Gaussian null collar**:
   by Dunajski–Lucietti (`arXiv:2306.17512`, Theorem 1.2), `(Σ̃₀, γ|_{r=0}, h|_{r=0})` matches the
   extremal Kerr horizon geometry with scale `a₀ > 0`, boost profile `Γ(y) = a₀² (1 + y²)`,
   `h^♯|_{r=0} = k Z₀` (`k ∈ {-1, 1}`), and `b|_{r=0} = ((|h|²_γ - F) / Γ)|_{r=0} ≡ 1`.
4. **Smooth all-order transverse jet induction without analyticity**:
   lifting `Z₀` equivariantly along affinely parametrized transverse null geodesics `L₀ = ∂_ρ`
   (`[L₀, Z] = [T, Z] = 0`) and iterating the bounded-orbit second-derivative argument `(49)–(54)`
   on the tangential vacuum Einstein equations yields all-order transverse jet vanishing
   `∂_r^m (ℒ_Z g)|_{r=0} = 0` for every `m ∈ ℕ` in the `C^∞` category.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff Real

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-- Iterated directional derivative `(D_L)^m f (x)` of a scalar field `f : Vec4 → ℝ` along a vector
field `L : VecField4` on `ℝ⁴`. -/
def iterLieScalar4 : ℕ → VecField4 → (Vec4 → ℝ) → Vec4 → ℝ
  | 0, _, f, x => f x
  | m + 1, L, f, x =>
      ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f) x

/-- Equivariant boosted Gaussian null collar around `H` equipped with a smooth `2π`-periodic
`S¹`-action `(ΦZ, Z)` commuting with `(ΦT, T)` and a smooth transverse null geodesic vector field
`L₀` (`∇_{L₀} L₀ = 0`, `[L₀, Z] = [L₀, T] = 0`) along which the deformation tensor `π = ℒ_Z g`
vanishes to infinite transverse order at `H`, while `K = T - Ω_rot • Z` is null normal,
nowhere-vanishing, and affinely geodesic (`∇_K K|_H = 0`) along `H`. -/
structure EquivariantBoostedCollar4
    (g : Sym2Field4) (T : VecField4) (ΦT : ℝ → Vec4 → Vec4)
    (Ω H : Set Vec4) : Prop where
  exists_collar :
    ∃ (U : Set Vec4) (Z L₀ : VecField4) (ΦZ : ℝ → Vec4 → Vec4)
      (r_fn : Vec4 → ℝ) (Ω_rot : ℝ),
      IsOpen U ∧
      U ⊆ Ω ∧
      H ⊆ U ∧
      Ω_rot ≠ 0 ∧
      (∀ s : ℝ, MapsTo (ΦT s) U U) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) L₀ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) r_fn U ∧
      H = {x ∈ U | r_fn x = 0} ∧
      (∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ r_fn x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq4 g r_fn x = 0) ∧
      -- Smooth effective 2π-periodic circle action on U (prior to proving ℒ_Z g = 0 off H)
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ U) ∧
      (∀ θ : ℝ, MapsTo (ΦZ θ) U U) ∧
      (∀ θ : ℝ, MapsTo (ΦZ θ) H H) ∧
      (∀ x ∈ U, ΦZ 0 x = x) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x)) ∧
      (∀ x ∈ U, ΦZ (2 * Real.pi) x = x) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x) ∧
      (∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0) ∧
      (∀ x ∈ U, lieBracket4 T Z x = 0) ∧
      (∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x)) ∧
      -- Transverse affinely parametrized null geodesic L₀ commuting with T and Z
      (∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0) ∧
      (∀ x ∈ U, covDerivVec4 g L₀ L₀ x = 0) ∧
      (∀ x ∈ U, lieBracket4 L₀ Z x = 0) ∧
      (∀ x ∈ U, lieBracket4 L₀ T x = 0) ∧
      (∀ x ∈ U, ∀ ν : Fin 4, ∑ μ : Fin 4, L₀ x μ * lieDerivMetric4 Z g x μ ν = 0) ∧
      -- Candidate horizon Killing generator K = T - Ω_rot • Z along H
      (∀ x ∈ H, (T x - Ω_rot • Z x) ≠ 0) ∧
      (∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0) ∧
      (∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
        ∀ ν : Fin 4,
          (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x) ∧
      (∀ x ∈ H, covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0) ∧
      -- Infinite-order formal jet flatness of π = ℒ_Z g along H
      (∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
        iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0)

/-- **Step 1 Theorem (`C^∞` Equivariant Gaussian Null Collar & Formal `∞`-Jet Axisymmetry)**:
Every smooth 4D stationary pure-vacuum rotating mean-degenerate `S²` horizon component admits an
equivariant boosted Gaussian null collar `(U, Z, L₀, ΦZ, r_fn, Ω_rot)` with `Ω_rot ≠ 0`, effective
period-`2π` circle action `ΦZ` commuting with `ΦT`, affinely geodesic horizon generator
`K = T - Ω_rot • Z` along `H`, and all-order transverse jet vanishing of `ℒ_Z g` along `H` —
established purely in `C^∞` without real analyticity. -/
theorem exists_equivariant_boosted_collar_with_flat_axial_jets
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    EquivariantBoostedCollar4 g T ΦT Ω H := by
  sorry

end TruthMines.RotatingDegenerateHawkingRigidity
