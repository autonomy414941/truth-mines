module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Statements for 3D Navier–Stokes Critical Lei–Lin Bilinear Constants and Global Regularity Radius

Defines the 3D Euclidean and periodic Fourier velocity spaces (`Vec3R`, `Vec3C`, `Wavevector`,
`TorusVelocity`, `R3FourierVelocity`), Leray projection (`lerayProject`), solenoidal dual tensor
(`solenoidalDualTensor`), critical Lei–Lin norms and convective nonlinearities on `𝕋³` and `ℝ³`,
the orthogonal two-arc lacunary constant (`twoArcLacunaryConstant`), Duhamel mild solutions
(`IsTorusNavierStokesMildSolution`), and the critical regularity radii (`zhangLiuRadius`,
`solenoidalDualityRadius`), together with the two settled headline claims:

* `Claim.navierStokesLeiLinBilinearBoundsResolution`
* `Claim.torusNavierStokesExpandedLeiLinGlobalRegularityRadius`
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.Results.NavierStokesLeiLinRadius

/-! ## Physical 3D Vectors, Leray Projection, and Solenoidal Dual Tensor -/

/-- Three-dimensional real frequency / wavevector `ξ ∈ ℝ³`. -/
abbrev Vec3R : Type := Fin 3 → ℝ

/-- Three-dimensional complex velocity Fourier amplitude `a ∈ ℂ³`. -/
abbrev Vec3C : Type := Fin 3 → ℂ

/-- Three-dimensional integer lattice wavevector `k ∈ ℤ³` on `𝕋³ = (ℝ / 2πℤ)³`. -/
abbrev Wavevector : Type := Fin 3 → ℤ

/-- Embedding of an integer lattice wavevector `k ∈ ℤ³` into `ℝ³`. -/
def intToRealVec (k : Wavevector) : Vec3R := fun i => (k i : ℝ)

/-- Euclidean inner product on `ℝ³`. -/
def vecDot (u v : Vec3R) : ℝ := ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm `|ξ|²` on `ℝ³`. -/
def vecNormSq (ξ : Vec3R) : ℝ := vecDot ξ ξ

/-- Euclidean norm `|ξ|` on `ℝ³`. -/
noncomputable def vecNorm (ξ : Vec3R) : ℝ := Real.sqrt (vecNormSq ξ)

/-- Squared Hermitian Euclidean norm `‖a‖₂² = ∑_{i=0}^2 |a_i|²` on `ℂ³`. -/
def cVecNormSq (a : Vec3C) : ℝ := ∑ i : Fin 3, Complex.normSq (a i)

/-- Hermitian Euclidean norm `‖a‖₂` on `ℂ³`. -/
noncomputable def cVecNorm (a : Vec3C) : ℝ := Real.sqrt (cVecNormSq a)

/-- Bilinear pairing `ξ · a = ∑_{i=0}^2 ξ_i a_i ∈ ℂ` for `ξ ∈ ℝ³` and `a ∈ ℂ³`
(the Fourier divergence symbol). -/
def realComplexDot (ξ : Vec3R) (a : Vec3C) : ℂ := ∑ i : Fin 3, (ξ i : ℂ) * a i

/-- Componentwise complex conjugation `ā ∈ ℂ³`. -/
def conjVec (a : Vec3C) : Vec3C := fun i => starRingEnd ℂ (a i)

/-- Physical Fourier Leray projection `ℙ_ξ(v) = v - ((ξ · v) / |ξ|²) ξ` (`0` at `ξ = 0`). -/
noncomputable def lerayProject (ξ : Vec3R) (v : Vec3C) : Vec3C :=
  if vecNormSq ξ = 0 then 0
  else
    let coeff : ℂ := realComplexDot ξ v / (vecNormSq ξ : ℂ)
    fun j => v j - coeff * (ξ j : ℂ)

/-- Traceless symmetric `3 × 3` solenoidal polarization-direction dual tensor formed from the
rank-1 outer products of `p̂` and `â`:
`M(p, a)_{i,j} = (9 / 70)(p̂_i p̂_j - δ_{ij} / 3) - (29 / 100)(Re(â_i â̄_j) - δ_{ij} / 3)`
(`0` when `|p| = 0` or `‖a‖₂ = 0`). -/
noncomputable def solenoidalDualTensor (p : Vec3R) (a : Vec3C) (i j : Fin 3) : ℝ :=
  if vecNorm p = 0 ∨ cVecNorm a = 0 then 0
  else
    let ph_i := p i / vecNorm p
    let ph_j := p j / vecNorm p
    let ah_i := a i / (cVecNorm a : ℂ)
    let ah_j := a j / (cVecNorm a : ℂ)
    let delta : ℝ := if i = j then 1 else 0
    (9 / 70 : ℝ) * (ph_i * ph_j - delta / 3) -
      (29 / 100 : ℝ) * ((ah_i * starRingEnd ℂ ah_j).re - delta / 3)

/-! ## Periodic `𝕋³` and Whole-Space `ℝ³` Velocity Fields and Nonlinearities -/

/-- Three-dimensional periodic Fourier velocity field `(û_k)_{k ∈ ℤ³}` on `𝕋³ = (ℝ / 2πℤ)³`. -/
abbrev TorusVelocity : Type := Wavevector → Vec3C

/-- Zero spatial mean `û_0 = 0` on `𝕋³`. -/
def IsMeanZero (u : TorusVelocity) : Prop := u 0 = 0

/-- Exact Fourier incompressibility `k · û_k = 0` for all `k ∈ ℤ³`. -/
def IsTorusDivergenceFree (u : TorusVelocity) : Prop :=
  ∀ k : Wavevector, realComplexDot (intToRealVec k) (u k) = 0

/-- Hermitian reality symmetry `û_{-k} = conj(û_k)` of a physical real-valued velocity field. -/
def IsTorusRealitySymmetric (u : TorusVelocity) : Prop :=
  ∀ k : Wavevector, u (-k) = conjVec (u k)

/-- Summability in the critical Lei–Lin space `𝒳⁻¹(𝕋³)`. -/
def TorusSummableXMinusOne (u : TorusVelocity) : Prop :=
  Summable fun k : Wavevector =>
    if k = 0 then (0 : ℝ) else cVecNorm (u k) / vecNorm (intToRealVec k)

/-- Summability in the Wiener Fourier-`L¹` algebra `𝒳⁰(𝕋³)`. -/
def TorusSummableXZero (u : TorusVelocity) : Prop :=
  Summable fun k : Wavevector => if k = 0 then (0 : ℝ) else cVecNorm (u k)

/-- Summability in the dissipative Lei–Lin space `𝒳¹(𝕋³)`. -/
def TorusSummableXOne (u : TorusVelocity) : Prop :=
  Summable fun k : Wavevector =>
    if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (u k)

/-- Critical Lei–Lin norm `‖u‖_{𝒳⁻¹(𝕋³)} = ∑_{k ∈ ℤ³ \ {0}} |k|⁻¹ ‖û_k‖₂`. -/
noncomputable def torusXMinusOneNorm (u : TorusVelocity) : ℝ :=
  ∑' k : Wavevector, if k = 0 then (0 : ℝ) else cVecNorm (u k) / vecNorm (intToRealVec k)

/-- Wiener algebra norm `‖u‖_{𝒳⁰(𝕋³)} = ∑_{k ∈ ℤ³ \ {0}} ‖û_k‖₂`. -/
noncomputable def torusXZeroNorm (u : TorusVelocity) : ℝ :=
  ∑' k : Wavevector, if k = 0 then (0 : ℝ) else cVecNorm (u k)

/-- Dissipative Lei–Lin norm `‖u‖_{𝒳¹(𝕋³)} = ∑_{k ∈ ℤ³ \ {0}} |k| ‖û_k‖₂`. -/
noncomputable def torusXOneNorm (u : TorusVelocity) : ℝ :=
  ∑' k : Wavevector, if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (u k)

/-- Physical 3D periodic Navier–Stokes Leray convective bilinear operator
`ℬ(u, v)_k = -i ℙ_k ∑_{p ∈ ℤ³} ((k - p) · û_p) v̂_{k - p}` (`0` at `k = 0`). -/
noncomputable def torusConvectiveBilinear (u v : TorusVelocity) (k : Wavevector) : Vec3C :=
  if k = 0 then 0
  else fun j =>
    (-Complex.I) * lerayProject (intToRealVec k)
      (fun m => ∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m) j

/-- Physical 3D periodic Navier–Stokes convective nonlinearity
`𝒩_{𝕋³}(u) = -ℙ[(u · ∇) u] = -ℙ div(u ⊗ u)`. -/
noncomputable def torusConvectiveNonlinearity (u : TorusVelocity) : TorusVelocity :=
  torusConvectiveBilinear u u

/-- Three-dimensional continuous-frequency Fourier velocity field `û : ℝ³ → ℂ³` on `ℝ³`. -/
abbrev R3FourierVelocity : Type := Vec3R → Vec3C

/-- Pointwise Fourier incompressibility `ξ · û(ξ) = 0` for all `ξ ∈ ℝ³`. -/
def IsR3DivergenceFree (u : R3FourierVelocity) : Prop :=
  ∀ ξ : Vec3R, realComplexDot ξ (u ξ) = 0

/-- Pointwise Hermitian reality symmetry `û(-ξ) = conj(û(ξ))` for all `ξ ∈ ℝ³`. -/
def IsR3RealitySymmetric (u : R3FourierVelocity) : Prop :=
  ∀ ξ : Vec3R, u (-ξ) = conjVec (u ξ)

/-- Critical Lei–Lin norm `‖u‖_{𝒳⁻¹(ℝ³)} = ∫_{ℝ³} |ξ|⁻¹ ‖û(ξ)‖₂ dξ` on `ℝ³`. -/
noncomputable def r3XMinusOneNorm (u : R3FourierVelocity) : ℝ :=
  ∫ ξ : Vec3R, cVecNorm (u ξ) / vecNorm ξ

/-- Dissipative Lei–Lin norm `‖u‖_{𝒳¹(ℝ³)} = ∫_{ℝ³} |ξ| ‖û(ξ)‖₂ dξ` on `ℝ³`. -/
noncomputable def r3XOneNorm (u : R3FourierVelocity) : ℝ :=
  ∫ ξ : Vec3R, vecNorm ξ * cVecNorm (u ξ)

/-- Physical 3D whole-space Navier–Stokes Fourier convective nonlinearity
`𝒩_{ℝ³}(û)(ξ) = -i ℙ_ξ ∫_{ℝ³} ((ξ - η) · û(η)) û(ξ - η) dη` (`0` at `ξ = 0`). -/
noncomputable def r3ConvectiveNonlinearity (u : R3FourierVelocity) (ξ : Vec3R) : Vec3C :=
  if vecNorm ξ = 0 then 0
  else fun j =>
    (-Complex.I) * lerayProject ξ
      (fun m => ∫ η : Vec3R, realComplexDot (ξ - η) (u η) * u (ξ - η) m) j

/-- Asymptotic critical Lei–Lin bilinear lower-bound constant
`3 / 25 + 18 / (25 √13) ≈ 0.3196920706` achieved by the collision-free orthogonal two-arc
lacunary family on `𝕋³`. -/
noncomputable def twoArcLacunaryConstant : ℝ :=
  3 / 25 + 18 / (25 * Real.sqrt 13)

/-! ## Global Mild Solution Predicate and Critical Regularity Radii on `𝕋³` -/

/-- Continuity of a time-dependent periodic velocity field `u : ℝ → TorusVelocity` on `S ⊆ ℝ`
with respect to the Wiener Fourier-`L¹` metric `‖u(t') - u(t)‖_{𝒳⁰(𝕋³)}`. -/
def IsContinuousInXZeroOn (S : Set ℝ) (u : ℝ → TorusVelocity) : Prop :=
  ∀ t ∈ S, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t' ∈ S, |t' - t| < δ → torusXZeroNorm (u t' - u t) < ε

/-- Continuity of a time-dependent periodic velocity field `u : ℝ → TorusVelocity` on `S ⊆ ℝ`
with respect to the dissipative Lei–Lin metric `‖u(t') - u(t)‖_{𝒳¹(𝕋³)}`. -/
def IsContinuousInXOneOn (S : Set ℝ) (u : ℝ → TorusVelocity) : Prop :=
  ∀ t ∈ S, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t' ∈ S, |t' - t| < δ → torusXOneNorm (u t' - u t) < ε

/-- Global-in-time infinite-dimensional Duhamel mild solution of the 3D incompressible periodic
Navier–Stokes equations on `[0, ∞) × 𝕋³` in `C([0, ∞); 𝒳⁰(𝕋³))`. -/
def IsTorusNavierStokesMildSolution (μ : ℝ) (u₀ : TorusVelocity)
    (u : ℝ → TorusVelocity) : Prop :=
  u 0 = u₀ ∧
  (∀ t : ℝ, 0 ≤ t →
    IsMeanZero (u t) ∧
    IsTorusDivergenceFree (u t) ∧
    IsTorusRealitySymmetric (u t) ∧
    TorusSummableXZero (u t)) ∧
  IsContinuousInXZeroOn (Ici (0 : ℝ)) u ∧
  ∀ t : ℝ, 0 ≤ t → ∀ k : Wavevector, ∀ j : Fin 3,
    u t k j =
      ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ) * u₀ k j +
        ∫ s in (0 : ℝ)..t,
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (u s) k j

/-- Unit-normalized critical Lei–Lin threshold `(3 √3 / 2) μ ≈ 2.5980762 μ`. -/
noncomputable def zhangLiuRadius (μ : ℝ) : ℝ :=
  (3 * Real.sqrt 3 / 2) * μ

/-- Expanded critical Lei–Lin global regularity threshold `(32 / 11) μ ≈ 2.9090909 μ`. -/
noncomputable def solenoidalDualityRadius (μ : ℝ) : ℝ :=
  (32 / 11 : ℝ) * μ

/-! ## Settled Headline Claims -/

/-- **Negative Answer to the `2 / (3 √3)` Integrated Lei–Lin Ratio Question on `ℝ³` and `𝕋³`
with Two-Sided Bounds on `C_opt(𝕋³)`** (`arXiv:2612.05338v1`, §2 Remark after Proposition 4 & §3
Conclusion). -/
def Claim.navierStokesLeiLinBilinearBoundsResolution : Prop :=
  ((11 : ℝ) / 32 < 2 / (3 * Real.sqrt 3)) ∧
  ((31969 : ℝ) / 100000 < twoArcLacunaryConstant ∧
    twoArcLacunaryConstant < (11 : ℝ) / 32) ∧
  (∀ u : TorusVelocity,
    IsMeanZero u → IsTorusDivergenceFree u → IsTorusRealitySymmetric u →
    TorusSummableXOne u →
      TorusSummableXMinusOne (torusConvectiveNonlinearity u) ∧
      torusXMinusOneNorm (torusConvectiveNonlinearity u) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (∑' p : Wavevector,
            if p = 0 then (0 : ℝ)
            else solenoidalDualTensor (intToRealVec p) (u p) i j * cVecNorm (u p)) ^ 2 ≤
        (11 / 32 : ℝ) * torusXMinusOneNorm u * torusXOneNorm u) ∧
  (∀ u : R3FourierVelocity,
    AEStronglyMeasurable u volume →
    IsR3DivergenceFree u → IsR3RealitySymmetric u →
    Integrable (fun ξ : Vec3R => cVecNorm (u ξ) / vecNorm ξ) volume →
    Integrable (fun ξ : Vec3R => vecNorm ξ * cVecNorm (u ξ)) volume →
      AEStronglyMeasurable (r3ConvectiveNonlinearity u) volume ∧
      Integrable (fun ξ : Vec3R => cVecNorm (r3ConvectiveNonlinearity u ξ) / vecNorm ξ) volume ∧
      r3XMinusOneNorm (r3ConvectiveNonlinearity u) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (∫ ξ : Vec3R, solenoidalDualTensor ξ (u ξ) i j * cVecNorm (u ξ)) ^ 2 ≤
        (11 / 32 : ℝ) * r3XMinusOneNorm u * r3XOneNorm u) ∧
  (∀ ε : ℝ, 0 < ε →
    ∃ u : TorusVelocity,
      IsMeanZero u ∧ IsTorusDivergenceFree u ∧ IsTorusRealitySymmetric u ∧
      TorusSummableXOne u ∧
      0 < torusXMinusOneNorm u ∧ 0 < torusXOneNorm u ∧
      (twoArcLacunaryConstant - ε) * torusXMinusOneNorm u * torusXOneNorm u ≤
        torusXMinusOneNorm (torusConvectiveNonlinearity u))

/-- **Global Mild Regularity and `𝒳¹(𝕋³)` Persistence Below `R_μ = (32 / 11) μ` for `𝒳¹(𝕋³)` Data
of 3D Periodic Incompressible Navier–Stokes**. -/
def Claim.torusNavierStokesExpandedLeiLinGlobalRegularityRadius : Prop :=
  (∀ μ : ℝ, 0 < μ → zhangLiuRadius μ < solenoidalDualityRadius μ) ∧
  (∀ μ : ℝ, 0 < μ →
    ∀ u₀ : TorusVelocity,
      IsMeanZero u₀ → IsTorusDivergenceFree u₀ → IsTorusRealitySymmetric u₀ →
      TorusSummableXOne u₀ →
      torusXMinusOneNorm u₀ < solenoidalDualityRadius μ →
        ∃ u : ℝ → TorusVelocity,
          IsTorusNavierStokesMildSolution μ u₀ u ∧
          (∀ t : ℝ, 0 ≤ t → TorusSummableXOne (u t)) ∧
          IsContinuousInXOneOn (Ici (0 : ℝ)) u ∧
          (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
            torusXMinusOneNorm (u t₂) +
              (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) *
                ∫ s in t₁..t₂, torusXOneNorm (u s) ≤
            torusXMinusOneNorm (u t₁)) ∧
          (∀ T : ℝ, 0 ≤ T →
            ∫ s in (0 : ℝ)..T, torusXOneNorm (u s) ≤
              torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀)) ∧
          (∀ t : ℝ, 0 ≤ t →
            torusXZeroNorm (u t) ≤
              torusXZeroNorm u₀ *
                Real.exp (2 * (torusXMinusOneNorm u₀ /
                  (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀)))) ∧
          (∀ v : ℝ → TorusVelocity, IsTorusNavierStokesMildSolution μ u₀ v →
            ∀ t : ℝ, 0 ≤ t → v t = u t)) ∧
  (∀ μ : ℝ, 0 < μ →
    ∃ u₀ : TorusVelocity,
      IsMeanZero u₀ ∧ IsTorusDivergenceFree u₀ ∧ IsTorusRealitySymmetric u₀ ∧
      TorusSummableXOne u₀ ∧
      torusXMinusOneNorm u₀ = (14 / 5 : ℝ) * μ ∧
      zhangLiuRadius μ < torusXMinusOneNorm u₀ ∧
      torusXMinusOneNorm u₀ < solenoidalDualityRadius μ ∧
      torusConvectiveNonlinearity u₀ ![1, 1, 0] 2 =
        -Complex.I * (((7 / 10 : ℝ) * μ : ℝ) : ℂ) ^ 2 ∧
      torusConvectiveNonlinearity u₀ ≠ 0 ∧
      ∃ u : ℝ → TorusVelocity,
        IsTorusNavierStokesMildSolution μ u₀ u ∧
        IsContinuousInXOneOn (Ici (0 : ℝ)) u ∧
        (∀ v : ℝ → TorusVelocity, IsTorusNavierStokesMildSolution μ u₀ v →
          ∀ t : ℝ, 0 ≤ t → v t = u t))

end TruthMines.Results.NavierStokesLeiLinRadius
