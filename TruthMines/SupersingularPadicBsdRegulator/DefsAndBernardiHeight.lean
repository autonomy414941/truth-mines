module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.InfinityChart
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.FormalHol
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
public import TruthMines.SprungChromaticConjectures.EllipticCurveAndHasse
public import TruthMines.SupersingularPadicBsdRegulator.BorderedDeterminantAndStrictRegulator
public import TruthMines.SupersingularPadicBsdRegulator.UnramifiedCmGaussManinTransport

/-!
# Global Minimal Models, Elliptic Formal Logarithms, Bernardi's `p`-adic `σ`-Height, and Supersingular `p`-adic BSD Regulators

Constructs the canonical arithmetic `p`-adic height and regulator invariants of an arbitrary
elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) at any odd prime `p ≥ 3` of good
reduction, and establishes the algebraic reductions from joint `cpAlg p`-algebraic independence of
the upper-triangular Bernardi `σ`-height matrix entries and elliptic formal logarithms to all four
supersingular `p`-adic Birch–Swinnerton-Dyer regulator nonvanishing and transcendence theorems:

1. **Global Minimal `ℤ`-Integral Weierstrass Model (`globalMinimalModel W`)**:
   Every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) admits a `ℤ`-integral
   Weierstrass model `globalMinimalModel W = globalMinimalChange W • W` minimizing `|Δ| ∈ ℕ_{>0}`
   among all `ℤ`-integral models, which is simultaneously `ℤ_[ℓ]`-minimal at every prime `ℓ` and
   has unit `p`-adic discriminant `‖Δ‖_p = 1` at every prime `p` of good reduction.
2. **Formal Infinity-Chart Series, Elliptic Formal Logarithm, and Bernardi `log(σ(T)/T)` Series**:
   Constructs the formal infinity-chart expansion `w(T) = T³ u(T)`, invariant differential density
   `ψ(T) = fwJacobian(T, w(T))⁻¹`, formal elliptic logarithm `formalEllLogSeries`, and Bernardi's
   two-integral formal `σ`-logarithm series `bernardiLogSigmaOverTSeries`, proving `p`-adic
   convergence across the open unit disk `‖t‖ < 1` for every odd prime `p ≥ 3`.
3. **Elliptic Formal Logarithm and Bernardi's Global `p`-adic `σ`-Height on `W(ℚ)`**:
   Constructs the global formal-kernel subgroup `inGlobalFormalKernel`, the `ℤ`-linear elliptic
   formal logarithm `ellFormalLog W p : W.toAffine.Point →+ ℚ_[p]`, Bernardi's canonical global
   quadratic `p`-adic `σ`-height `bernardiSigmaHeight W p : W.toAffine.Point → ℚ_[p]`, and its
   symmetric bilinear pairing `bernardiSigmaPairing W p`.
4. **Perrin-Riou, Bernardi, Strict (Fine), and Sprung Tandem Regulators**:
   Defines `bernardiHeightMatrix`, `bernardiRegulator`, `padicSplittingHeightMatrix`,
   `perrinRiouRegulator`, `strictPadicRegulator`, `strictSubgroupGramDeterminant`, and
   `sprungTandemRegulator`, proving Perrin-Riou's symplectic determinant identity, the unimodular
   bordered-determinant factorization of the strict regulator, Eisenstein nondegeneracy of
   Sprung's `(♯, ♭)` crystalline Frobenius basis for all odd supersingular primes `p ≥ 3`
   (including `p = 3, a₃ ∈ {0, ±3}`), and the unconditional deduction of all four regulator
   nonvanishing and transcendence theorems from joint `(F_{ij}, q_i)` algebraic independence.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial PowerSeries WeierstrassCurve WeierstrassCurve.Affine Filter
open scoped BigOperators Topology Classical

namespace TruthMines.SupersingularPadicBsdRegulator

open TruthMines.Core.NumberTheory.EllipticArithmetic
  (variableChangePointEquiv baseChangePointHom)
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
  (NormIntegral fw fwLin fwQuad fwJacobian formalDiscW formalDiscW_spec
   nativeReducesInfinity nativeZ nativeW nativeChart_small_fixed)
open TruthMines.Core.NumberTheory.Transcendence.Curves.FormalHol (prim coeff_succ_prim constantCoeff_prim)
open TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms (cpAlg)
open TruthMines.SprungChromaticConjectures
  (apTrace HasGoodReductionAt HasGoodSupersingularReductionAt)

/-! ## Section 1: Global Minimal `ℤ`-Integral Weierstrass Model Over `ℚ` -/

section GlobalMinimalWeierstrassModel

/-- Clearing denominators of `W : WeierstrassCurve ℚ` via `u = (d)⁻¹` where `d` is the product of
the five coefficient denominators produces a `ℤ`-integral Weierstrass model `C • W`. -/
theorem exists_isIntegral_int (W : WeierstrassCurve ℚ) :
    ∃ C : VariableChange ℚ, WeierstrassCurve.IsIntegral ℤ (C • W) := by
  let d : ℕ := W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den
  have hd_pos : 0 < d := by
    dsimp [d]
    positivity
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let C : VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero hd_ne), 0, 0, 0⟩
  refine ⟨C, ?_⟩
  have hdvd :
      W.a₁.den ∣ d ∧ W.a₂.den ∣ d ∧ W.a₃.den ∣ d ∧ W.a₄.den ∣ d ∧ W.a₆.den ∣ d := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den, by dsimp [d]; ring⟩
    · exact ⟨W.a₁.den * W.a₃.den * W.a₄.den * W.a₆.den, by dsimp [d]; ring⟩
    · exact ⟨W.a₁.den * W.a₂.den * W.a₄.den * W.a₆.den, by dsimp [d]; ring⟩
    · exact ⟨W.a₁.den * W.a₂.den * W.a₃.den * W.a₆.den, by dsimp [d]; ring⟩
    · exact ⟨W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den, by dsimp [d]; ring⟩
  have hpow_int : ∀ (q : ℚ) (k : ℕ), 1 ≤ k → q.den ∣ d →
      ∃ z : ℤ, (z : ℚ) = (d : ℚ) ^ k * q := by
    intro q k hk ⟨m, hm⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine ⟨(d : ℤ) ^ j * (m : ℤ) * q.num, ?_⟩
    have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hq_mul : (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) = (q.num : ℚ) :=
      mul_div_cancel₀ _ hq_den
    calc (((d : ℤ) ^ j * (m : ℤ) * q.num : ℤ) : ℚ)
        = (d : ℚ) ^ j * ((q.den : ℚ) * (m : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
            push_cast
            linear_combination -((d : ℚ) ^ j * (m : ℚ)) * hq_mul
      _ = (d : ℚ) ^ (j + 1) * q := by
            rw [Rat.num_div_den, pow_succ]
            have hdm : (d : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
            linear_combination -((d : ℚ) ^ j * q) * hdm
  obtain ⟨z₁, hz₁⟩ := hpow_int W.a₁ 1 (by omega) hdvd.1
  obtain ⟨z₂, hz₂⟩ := hpow_int W.a₂ 2 (by omega) hdvd.2.1
  obtain ⟨z₃, hz₃⟩ := hpow_int W.a₃ 3 (by omega) hdvd.2.2.1
  obtain ⟨z₄, hz₄⟩ := hpow_int W.a₄ 4 (by omega) hdvd.2.2.2.1
  obtain ⟨z₆, hz₆⟩ := hpow_int W.a₆ 6 (by omega) hdvd.2.2.2.2
  apply WeierstrassCurve.isIntegral_of_exists_lift ℤ
  · refine ⟨z₁, ?_⟩; simpa [C, WeierstrassCurve.variableChange_def] using hz₁
  · refine ⟨z₂, ?_⟩; simpa [C, WeierstrassCurve.variableChange_def] using hz₂
  · refine ⟨z₃, ?_⟩; simpa [C, WeierstrassCurve.variableChange_def] using hz₃
  · refine ⟨z₄, ?_⟩; simpa [C, WeierstrassCurve.variableChange_def] using hz₄
  · refine ⟨z₆, ?_⟩; simpa [C, WeierstrassCurve.variableChange_def] using hz₆

lemma exists_globalIntegralDiscNat (W : WeierstrassCurve ℚ) :
    ∃ n : ℕ, ∃ C : VariableChange ℚ,
      WeierstrassCurve.IsIntegral ℤ (C • W) ∧ ((C • W).Δ).num.natAbs = n := by
  obtain ⟨C, hC⟩ := exists_isIntegral_int W
  exact ⟨((C • W).Δ).num.natAbs, C, hC, rfl⟩

/-- Minimal `|Δ| ∈ ℕ` among all `ℤ`-integral Weierstrass models of `W : WeierstrassCurve ℚ`. -/
def minGlobalDiscNat (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.find (exists_globalIntegralDiscNat W)

/-- Canonical `VariableChange ℚ` transforming `W` to a global minimal `ℤ`-integral Weierstrass
model minimizing `|Δ|`. -/
def globalMinimalChange (W : WeierstrassCurve ℚ) : VariableChange ℚ :=
  (Nat.find_spec (exists_globalIntegralDiscNat W)).choose

/-- Global minimal `ℤ`-integral Weierstrass model `globalMinimalChange W • W` over `ℚ`. -/
def globalMinimalModel (W : WeierstrassCurve ℚ) : WeierstrassCurve ℚ :=
  globalMinimalChange W • W

/-- Explicit `WeierstrassCurve ℤ` lifting `globalMinimalModel W`. -/
def globalMinimalIntModel (W : WeierstrassCurve ℚ) : WeierstrassCurve ℤ :=
  haveI : WeierstrassCurve.IsIntegral ℤ (globalMinimalModel W) :=
    (Nat.find_spec (exists_globalIntegralDiscNat W)).choose_spec.1
  (globalMinimalModel W).integralModel ℤ

instance globalMinimalModel_isIntegral_int (W : WeierstrassCurve ℚ) :
    WeierstrassCurve.IsIntegral ℤ (globalMinimalModel W) :=
  (Nat.find_spec (exists_globalIntegralDiscNat W)).choose_spec.1

instance globalMinimalModel_isElliptic (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (globalMinimalModel W).IsElliptic := by
  unfold globalMinimalModel
  infer_instance

lemma globalMinimalIntModel_baseChange (W : WeierstrassCurve ℚ) :
    (globalMinimalIntModel W).baseChange ℚ = globalMinimalModel W :=
  WeierstrassCurve.baseChange_integralModel_eq ℤ (globalMinimalModel W)

lemma globalMinimalModel_disc_natAbs (W : WeierstrassCurve ℚ) :
    ((globalMinimalModel W).Δ).num.natAbs = minGlobalDiscNat W :=
  (Nat.find_spec (exists_globalIntegralDiscNat W)).choose_spec.2

lemma globalMinimalIntModel_disc_eq (W : WeierstrassCurve ℚ) :
    ((globalMinimalIntModel W).Δ : ℚ) = (globalMinimalModel W).Δ :=
  WeierstrassCurve.integralModel_Δ_eq ℤ (globalMinimalModel W)

lemma minGlobalDiscNat_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < minGlobalDiscNat W := by
  rw [← globalMinimalModel_disc_natAbs W]
  have hΔ_ne : (globalMinimalModel W).Δ ≠ 0 := (globalMinimalModel W).isUnit_Δ.ne_zero
  exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hΔ_ne)

/-- Group isomorphism `W(ℚ) ≃+ (globalMinimalModel W)(ℚ)`. -/
def pointToGlobalMinimal (W : WeierstrassCurve ℚ) :
    W.toAffine.Point ≃+ (globalMinimalModel W).toAffine.Point :=
  (variableChangePointEquiv (globalMinimalChange W) W).symm

/-- Every `ℤ`-integral Weierstrass model over `ℚ` becomes `NormIntegral` upon base change to
`ℚ_[p]` for every prime `p`. -/
lemma normIntegral_baseChange_padic_of_isIntegral_int
    (W₀ : WeierstrassCurve ℚ) [WeierstrassCurve.IsIntegral ℤ W₀]
    (p : ℕ) [Fact p.Prime] :
    NormIntegral (W₀.baseChange ℚ_[p]) := by
  let W_Z := W₀.integralModel ℤ
  have hbase : W_Z.baseChange ℚ = W₀ := WeierstrassCurve.baseChange_integralModel_eq ℤ W₀
  constructor <;> {
    rw [← hbase]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
    simpa using IsUltrametricDist.norm_intCast_le_one ℚ_[p] _
  }

lemma globalMinimalModel_normIntegral_padic (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    NormIntegral ((globalMinimalModel W).baseChange ℚ_[p]) :=
  normIntegral_baseChange_padic_of_isIntegral_int (globalMinimalModel W) p

end GlobalMinimalWeierstrassModel

/-! ## Section 2: Formal Infinity-Chart Series, Elliptic Formal Logarithm, and Bernardi `σ`-Series -/

section FormalInfinitySeries

/-- Fixed-point operator `u ↦ 1 + (a₁ X + a₂ X²) u + (a₃ X³ + a₄ X⁴) u² + a₆ X⁶ u³` on `R⟦X⟧`
for `w(X) = X³ u(X)` in the projective infinity chart `t = -x/y, w = -1/y`. -/
def formalUnitUStep {R : Type*} [CommRing R] (V : WeierstrassCurve R) (u : R⟦X⟧) : R⟦X⟧ :=
  1 + (PowerSeries.C V.a₁ * PowerSeries.X + PowerSeries.C V.a₂ * PowerSeries.X ^ 2) * u +
    (PowerSeries.C V.a₃ * PowerSeries.X ^ 3 + PowerSeries.C V.a₄ * PowerSeries.X ^ 4) * u ^ 2 +
    PowerSeries.C V.a₆ * PowerSeries.X ^ 6 * u ^ 3

/-- `n`-th Picard iterate for `formalUnitU` over any commutative ring `R`. -/
def formalUnitUIter {R : Type*} [CommRing R] (V : WeierstrassCurve R) : ℕ → R⟦X⟧
  | 0 => 1
  | n + 1 => formalUnitUStep V (formalUnitUIter V n)

/-- Diagonal coefficient stabilization gives the formal unit series `u(X) ∈ 1 + X R⟦X⟧`
satisfying `w(X) = X³ u(X)` in `R⟦X⟧`. -/
def formalUnitU {R : Type*} [CommRing R] (V : WeierstrassCurve R) : R⟦X⟧ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (formalUnitUIter V n)

/-- Formal `w`-coordinate series `w(X) = X³ u(X) ∈ R⟦X⟧` in the infinity chart. -/
def formalWSeries {R : Type*} [CommRing R] (V : WeierstrassCurve R) : R⟦X⟧ :=
  PowerSeries.X ^ 3 * formalUnitU V

/-- Formal Jacobian series `φ(X) = fwJacobian(X, w(X)) ∈ 1 + X R⟦X⟧`. -/
def formalPhiSeries {R : Type*} [CommRing R] (V : WeierstrassCurve R) : R⟦X⟧ :=
  1 - ((PowerSeries.C V.a₁ * PowerSeries.X + PowerSeries.C V.a₂ * PowerSeries.X ^ 2) +
    PowerSeries.C (2 : R) *
      (PowerSeries.C V.a₃ + PowerSeries.C V.a₄ * PowerSeries.X) * formalWSeries V +
    PowerSeries.C (3 : R) * PowerSeries.C V.a₆ * (formalWSeries V) ^ 2)

private lemma coeff_mul_congr_of_lt {R : Type*} [CommRing R] {f₁ f₂ g₁ g₂ : R⟦X⟧} {k : ℕ}
    (hf : ∀ i ≤ k, PowerSeries.coeff i f₁ = PowerSeries.coeff i f₂)
    (hg : ∀ i ≤ k, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    ∀ i ≤ k, PowerSeries.coeff i (f₁ * g₁) = PowerSeries.coeff i (f₂ * g₂) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  have hp : pq.1 ≤ i := (Nat.le_add_right pq.1 pq.2).trans (Finset.mem_antidiagonal.mp hpq).le
  have hq : pq.2 ≤ i := (Nat.le_add_left pq.2 pq.1).trans (Finset.mem_antidiagonal.mp hpq).le
  rw [hf pq.1 (hp.trans hi), hg pq.2 (hq.trans hi)]

private lemma coeff_X_pow_mul_congr {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d)
    {u₁ u₂ : R⟦X⟧} {n : ℕ}
    (hu : ∀ i < n, PowerSeries.coeff i u₁ = PowerSeries.coeff i u₂) :
    PowerSeries.coeff n (PowerSeries.X ^ d * u₁) =
      PowerSeries.coeff n (PowerSeries.X ^ d * u₂) := by
  by_cases hdn : d ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdn
    rw [add_comm d m, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul]
    exact hu m (by omega)
  · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    simp [hdn]

lemma formalUnitUStep_coeff_congr {R : Type*} [CommRing R] (V : WeierstrassCurve R)
    {u₁ u₂ : R⟦X⟧} {n : ℕ}
    (hu : ∀ i < n, PowerSeries.coeff i u₁ = PowerSeries.coeff i u₂) :
    PowerSeries.coeff n (formalUnitUStep V u₁) = PowerSeries.coeff n (formalUnitUStep V u₂) := by
  rcases n with _ | m
  · simp [formalUnitUStep]
  · have hu_le : ∀ i ≤ m, PowerSeries.coeff i u₁ = PowerSeries.coeff i u₂ :=
      fun i hi => hu i (Nat.lt_succ_of_le hi)
    have hu2_le : ∀ i ≤ m, PowerSeries.coeff i (u₁ ^ 2) = PowerSeries.coeff i (u₂ ^ 2) := by
      simpa only [sq] using coeff_mul_congr_of_lt hu_le hu_le
    have hu3_le : ∀ i ≤ m, PowerSeries.coeff i (u₁ ^ 3) = PowerSeries.coeff i (u₂ ^ 3) := by
      simpa only [pow_succ, sq] using coeff_mul_congr_of_lt hu2_le hu_le
    have hu2 : ∀ i < m + 1, PowerSeries.coeff i (u₁ ^ 2) = PowerSeries.coeff i (u₂ ^ 2) :=
      fun i hi => hu2_le i (Nat.le_of_lt_succ hi)
    have hu3 : ∀ i < m + 1, PowerSeries.coeff i (u₁ ^ 3) = PowerSeries.coeff i (u₂ ^ 3) :=
      fun i hi => hu3_le i (Nat.le_of_lt_succ hi)
    have h1 : PowerSeries.coeff (m + 1) (PowerSeries.X ^ 1 * u₁) =
        PowerSeries.coeff (m + 1) (PowerSeries.X ^ 1 * u₂) :=
      coeff_X_pow_mul_congr 1 le_rfl hu
    have h2 : PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 * u₁) =
        PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 * u₂) :=
      coeff_X_pow_mul_congr 2 (by omega) hu
    have h3 : PowerSeries.coeff (m + 1) (PowerSeries.X ^ 3 * u₁ ^ 2) =
        PowerSeries.coeff (m + 1) (PowerSeries.X ^ 3 * u₂ ^ 2) :=
      coeff_X_pow_mul_congr 3 (by omega) hu2
    have h4 : PowerSeries.coeff (m + 1) (PowerSeries.X ^ 4 * u₁ ^ 2) =
        PowerSeries.coeff (m + 1) (PowerSeries.X ^ 4 * u₂ ^ 2) :=
      coeff_X_pow_mul_congr 4 (by omega) hu2
    have h6 : PowerSeries.coeff (m + 1) (PowerSeries.X ^ 6 * u₁ ^ 3) =
        PowerSeries.coeff (m + 1) (PowerSeries.X ^ 6 * u₂ ^ 3) :=
      coeff_X_pow_mul_congr 6 (by omega) hu3
    unfold formalUnitUStep
    have hexp : ∀ u : R⟦X⟧,
        1 + (PowerSeries.C V.a₁ * PowerSeries.X + PowerSeries.C V.a₂ * PowerSeries.X ^ 2) * u +
          (PowerSeries.C V.a₃ * PowerSeries.X ^ 3 +
            PowerSeries.C V.a₄ * PowerSeries.X ^ 4) * u ^ 2 +
          PowerSeries.C V.a₆ * PowerSeries.X ^ 6 * u ^ 3 =
        1 + PowerSeries.C V.a₁ * (PowerSeries.X ^ 1 * u) +
          PowerSeries.C V.a₂ * (PowerSeries.X ^ 2 * u) +
          PowerSeries.C V.a₃ * (PowerSeries.X ^ 3 * u ^ 2) +
          PowerSeries.C V.a₄ * (PowerSeries.X ^ 4 * u ^ 2) +
          PowerSeries.C V.a₆ * (PowerSeries.X ^ 6 * u ^ 3) := fun u => by ring
    rw [hexp u₁, hexp u₂]
    simp only [map_add, PowerSeries.coeff_C_mul, h1, h2, h3, h4, h6]

lemma coeff_formalUnitUIter_eq {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    ∀ (n k : ℕ), n ≤ k →
      PowerSeries.coeff n (formalUnitUIter V k) = PowerSeries.coeff n (formalUnitUIter V n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hnk
    rcases Nat.exists_eq_add_of_le hnk with ⟨d, rfl⟩
    clear hnk
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Nat.add_succ]
      rcases n with _ | m
      · simp [formalUnitUIter, formalUnitUStep]
      · rw [formalUnitUIter]
        have hstep :=
          formalUnitUStep_coeff_congr V
            (u₁ := formalUnitUIter V (m + 1 + d)) (u₂ := formalUnitUIter V m) (n := m + 1)
            (fun i hi => by
              have hi_le1 : i ≤ m + 1 + d := by omega
              have hi_le2 : i ≤ m := by omega
              rw [ih i hi (m + 1 + d) hi_le1, ih i hi m hi_le2])
        rw [hstep]
        rfl

lemma formalUnitU_fixed {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    formalUnitU V = formalUnitUStep V (formalUnitU V) := by
  ext n
  unfold formalUnitU
  rw [PowerSeries.coeff_mk]
  rcases n with _ | m
  · simp [formalUnitUIter, formalUnitUStep]
  · rw [formalUnitUIter]
    exact (formalUnitUStep_coeff_congr V (fun i hi => by
      rw [PowerSeries.coeff_mk]
      exact (coeff_formalUnitUIter_eq V i m (by omega)).symm)).symm

@[simp] lemma constantCoeff_formalUnitU {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    PowerSeries.constantCoeff (formalUnitU V) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold formalUnitU
  rw [PowerSeries.coeff_mk]
  simp [formalUnitUIter]

@[simp] lemma coeff_one_formalUnitU {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    PowerSeries.coeff 1 (formalUnitU V) = V.a₁ := by
  rw [formalUnitU_fixed V]
  have hexp :
      formalUnitUStep V (formalUnitU V) =
        1 + PowerSeries.C V.a₁ * (PowerSeries.X ^ 1 * formalUnitU V) +
          PowerSeries.X ^ 2 * (PowerSeries.C V.a₂ * formalUnitU V +
            (PowerSeries.C V.a₃ * PowerSeries.X + PowerSeries.C V.a₄ * PowerSeries.X ^ 2) *
              (formalUnitU V) ^ 2 +
            PowerSeries.C V.a₆ * PowerSeries.X ^ 4 * (formalUnitU V) ^ 3) := by
    unfold formalUnitUStep; ring
  rw [hexp]
  simp [PowerSeries.coeff_X_pow_mul']

lemma formalWSeries_fixed {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    formalWSeries V =
      PowerSeries.X ^ 3 +
        (PowerSeries.C V.a₁ * PowerSeries.X + PowerSeries.C V.a₂ * PowerSeries.X ^ 2) *
          formalWSeries V +
        (PowerSeries.C V.a₃ + PowerSeries.C V.a₄ * PowerSeries.X) * (formalWSeries V) ^ 2 +
        PowerSeries.C V.a₆ * (formalWSeries V) ^ 3 := by
  unfold formalWSeries
  conv_lhs => rw [formalUnitU_fixed V]
  unfold formalUnitUStep
  ring

@[simp] lemma constantCoeff_formalPhiSeries {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    PowerSeries.constantCoeff (formalPhiSeries V) = 1 := by
  simp [formalPhiSeries, formalWSeries]

@[simp] lemma coeff_one_formalPhiSeries {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    PowerSeries.coeff 1 (formalPhiSeries V) = -V.a₁ := by
  have hexp :
      formalPhiSeries V =
        1 - PowerSeries.C V.a₁ * (PowerSeries.X ^ 1 * 1) -
          PowerSeries.X ^ 2 * (PowerSeries.C V.a₂ +
            PowerSeries.C (2 : R) * (PowerSeries.C V.a₃ + PowerSeries.C V.a₄ * PowerSeries.X) *
              PowerSeries.X * formalUnitU V +
            PowerSeries.C (3 : R) * PowerSeries.C V.a₆ * PowerSeries.X ^ 4 *
              (formalUnitU V) ^ 2) := by
    unfold formalPhiSeries formalWSeries; ring
  rw [hexp]
  simp [PowerSeries.coeff_X_pow_mul']

/-- Formal unit inverse `u(X)⁻¹ ∈ 1 + X R⟦X⟧` over any commutative ring `R`. -/
def formalInvUnitU {R : Type*} [CommRing R] (V : WeierstrassCurve R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (formalUnitU V) 1

/-- Formal invariant differential density `ψ(X) = φ(X)⁻¹ ∈ 1 + X R⟦X⟧` over any `CommRing R`. -/
def formalPsiSeries {R : Type*} [CommRing R] (V : WeierstrassCurve R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (formalPhiSeries V) 1

lemma formalUnitU_mul_inv {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    formalUnitU V * formalInvUnitU V = 1 :=
  PowerSeries.mul_invOfUnit (formalUnitU V) 1 (constantCoeff_formalUnitU V)

lemma formalPhiSeries_mul_psi {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    formalPhiSeries V * formalPsiSeries V = 1 :=
  PowerSeries.mul_invOfUnit (formalPhiSeries V) 1 (constantCoeff_formalPhiSeries V)

@[simp] lemma constantCoeff_formalInvUnitU {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    PowerSeries.constantCoeff (formalInvUnitU V) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (formalUnitU_mul_inv V)
  simpa [constantCoeff_formalUnitU] using h

@[simp] lemma coeff_one_formalInvUnitU {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    PowerSeries.coeff 1 (formalInvUnitU V) = -V.a₁ := by
  have h := congrArg (PowerSeries.coeff 1) (formalUnitU_mul_inv V)
  rw [PowerSeries.coeff_mul] at h
  have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hant] at h
  simp only [Finset.sum_insert, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, one_ne_zero,
    and_self, not_false_eq_true, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_formalUnitU, constantCoeff_formalInvUnitU, coeff_one_formalUnitU,
    PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at h
  linear_combination h

/-- Integral numerator series `N(X) = u(X)⁻¹ - φ(X)² + X φ(X) φ'(X) ∈ X² R⟦X⟧` in Bernardi's
two-integral `log(σ(X)/X)` formula. -/
def formalBernardiNumer {R : Type*} [CommRing R] (V : WeierstrassCurve R) : R⟦X⟧ :=
  formalInvUnitU V - (formalPhiSeries V) ^ 2 +
    PowerSeries.X * formalPhiSeries V * PowerSeries.derivative (formalPhiSeries V)

@[simp] lemma coeff_zero_formalBernardiNumer {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    PowerSeries.coeff 0 (formalBernardiNumer V) = 0 := by
  simp [formalBernardiNumer, sq]

@[simp] lemma coeff_one_formalBernardiNumer {R : Type*} [CommRing R] (V : WeierstrassCurve R) :
    PowerSeries.coeff 1 (formalBernardiNumer V) = 0 := by
  unfold formalBernardiNumer
  have hphi2 :
      PowerSeries.coeff 1 ((formalPhiSeries V) ^ 2) = -2 * V.a₁ := by
    rw [sq, PowerSeries.coeff_mul]
    have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hant]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, coeff_one_formalPhiSeries]
    ring
  have hder :
      PowerSeries.coeff 1
          (PowerSeries.X * formalPhiSeries V * PowerSeries.derivative (formalPhiSeries V)) =
        -V.a₁ := by
    have hassoc :
        PowerSeries.X * formalPhiSeries V * PowerSeries.derivative (formalPhiSeries V) =
          PowerSeries.X ^ 1 * (formalPhiSeries V * PowerSeries.derivative (formalPhiSeries V)) := by
      ring
    rw [hassoc, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, constantCoeff_formalPhiSeries, one_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
      coeff_one_formalPhiSeries]
    ring
  simp only [map_add, map_sub, coeff_one_formalInvUnitU, hphi2, hder]
  ring

/-- Formal elliptic logarithm series `z_V(X) = ∫₀^X ψ(s) ds ∈ X K⟦X⟧` over a field `K`. -/
def formalEllLogSeries {K : Type*} [Field K] (V : WeierstrassCurve K) : K⟦X⟧ :=
  prim (formalPsiSeries V)

/-- Regularized curvature series `R_V(X) = N(X)/X² + b₂/12 ∈ K⟦X⟧`. -/
def formalBernardiR {K : Type*} [Field K] (V : WeierstrassCurve K) : K⟦X⟧ :=
  PowerSeries.mk (fun k => PowerSeries.coeff (k + 2) (formalBernardiNumer V)) +
    PowerSeries.C (V.b₂ / 12)

/-- First primitive `G_V(X) = a₁/2 - ∫₀^X ψ(s) R_V(s) ds ∈ K⟦X⟧`. -/
def formalBernardiG {K : Type*} [Field K] (V : WeierstrassCurve K) : K⟦X⟧ :=
  PowerSeries.C (V.a₁ / 2) - prim (formalPsiSeries V * formalBernardiR V)

/-- Bernardi's formal `log(σ_V(X)/X)` series `L_V(X) = ∫₀^X ψ(s) G_V(s) ds ∈ X K⟦X⟧`. -/
def bernardiLogSigmaOverTSeries {K : Type*} [Field K] (V : WeierstrassCurve K) : K⟦X⟧ :=
  prim (formalPsiSeries V * formalBernardiG V)

/-- Analytic evaluation `z_V(t) = ∑_{k=0}^∞ coeff_k(z_V) t^k` on the infinity chart `‖t‖ < 1`. -/
def evalFormalEllLog {K : Type*} [NormedField K] (V : WeierstrassCurve K) (t : K) : K :=
  ∑' k : ℕ, PowerSeries.coeff k (formalEllLogSeries V) * t ^ k

/-- Analytic evaluation `L_V(t) = ∑_{k=0}^∞ coeff_k(L_V) t^k` of Bernardi's `log(σ_V(t)/t)`. -/
def evalBernardiLogSigmaOverT {K : Type*} [NormedField K] (V : WeierstrassCurve K) (t : K) : K :=
  ∑' k : ℕ, PowerSeries.coeff k (bernardiLogSigmaOverTSeries V) * t ^ k

section UltrametricConvergence

private lemma ultra_add_le {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {x y : K} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x + y‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

private lemma ultra_mul_le_one {K : Type*} [SeminormedRing K] {x y : K}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le x y).trans ((mul_le_of_le_one_left (norm_nonneg y) hx).trans hy)

private lemma ultra_norm_sum_le {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {ι : Type*} (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simpa using hB
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact ultra_add_le (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma norm_coeff_mul_le_of_le {K : Type*} [NormedRing K] [IsUltrametricDist K]
    {f g : K⟦X⟧} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {n : ℕ}
    (hf : ∀ i ≤ n, ‖PowerSeries.coeff i f‖ ≤ A)
    (hg : ∀ j ≤ n, ‖PowerSeries.coeff j g‖ ≤ B) :
    ‖PowerSeries.coeff n (f * g)‖ ≤ A * B := by
  rw [PowerSeries.coeff_mul]
  refine ultra_norm_sum_le _ _ (mul_nonneg hA hB) fun pq hpq => ?_
  have hp : pq.1 ≤ n := (Nat.le_add_right pq.1 pq.2).trans (Finset.mem_antidiagonal.mp hpq).le
  have hq : pq.2 ≤ n := (Nat.le_add_left pq.2 pq.1).trans (Finset.mem_antidiagonal.mp hpq).le
  exact (norm_mul_le _ _).trans (mul_le_mul (hf pq.1 hp) (hg pq.2 hq) (norm_nonneg _) hA)

lemma norm_coeff_formalUnitU_le_one {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (V : WeierstrassCurve K) (hV : NormIntegral V) (n : ℕ) :
    ‖PowerSeries.coeff n (formalUnitU V)‖ ≤ 1 := by
  have hiter : ∀ m k : ℕ, ‖PowerSeries.coeff k (formalUnitUIter V m)‖ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro k
      by_cases hk : k = 0 <;> simp [formalUnitUIter, PowerSeries.coeff_one, hk]
    | succ m ih =>
      intro k
      rw [formalUnitUIter]
      have hu2 : ∀ j ≤ k, ‖PowerSeries.coeff j ((formalUnitUIter V m) ^ 2)‖ ≤ 1 := by
        intro j _
        simpa [sq] using norm_coeff_mul_le_of_le zero_le_one zero_le_one
          (fun i _ => ih i) (fun i _ => ih i)
      have hu3 : ∀ j ≤ k, ‖PowerSeries.coeff j ((formalUnitUIter V m) ^ 3)‖ ≤ 1 := by
        intro j hj
        simpa [pow_succ, sq] using norm_coeff_mul_le_of_le zero_le_one zero_le_one
          (fun i hi => hu2 i (hi.trans hj)) (fun i _ => ih i)
      have hXpow : ∀ (d : ℕ) (g : K⟦X⟧), (∀ j ≤ k, ‖PowerSeries.coeff j g‖ ≤ 1) →
          ‖PowerSeries.coeff k (PowerSeries.X ^ d * g)‖ ≤ 1 := by
        intro d g hg
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs
        · exact hg (k - d) (Nat.sub_le k d)
        · simp
      have hexp :
          formalUnitUStep V (formalUnitUIter V m) =
            1 + PowerSeries.C V.a₁ * (PowerSeries.X ^ 1 * formalUnitUIter V m) +
              PowerSeries.C V.a₂ * (PowerSeries.X ^ 2 * formalUnitUIter V m) +
              PowerSeries.C V.a₃ * (PowerSeries.X ^ 3 * (formalUnitUIter V m) ^ 2) +
              PowerSeries.C V.a₄ * (PowerSeries.X ^ 4 * (formalUnitUIter V m) ^ 2) +
              PowerSeries.C V.a₆ * (PowerSeries.X ^ 6 * (formalUnitUIter V m) ^ 3) := by
        unfold formalUnitUStep; ring
      rw [hexp]
      simp only [map_add, PowerSeries.coeff_C_mul]
      have h0 : ‖PowerSeries.coeff k (1 : K⟦X⟧)‖ ≤ 1 := by
        by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one, hk]
      exact ultra_add_le (ultra_add_le (ultra_add_le (ultra_add_le (ultra_add_le h0
        (ultra_mul_le_one hV.norm_a₁ (hXpow 1 _ fun j _ => ih j)))
        (ultra_mul_le_one hV.norm_a₂ (hXpow 2 _ fun j _ => ih j)))
        (ultra_mul_le_one hV.norm_a₃ (hXpow 3 _ hu2)))
        (ultra_mul_le_one hV.norm_a₄ (hXpow 4 _ hu2)))
        (ultra_mul_le_one hV.norm_a₆ (hXpow 6 _ hu3))
  unfold formalUnitU
  rw [PowerSeries.coeff_mk]
  exact hiter n n

private lemma norm_coeff_invOfUnit_one_le_one {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] {f : K⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 1)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) :
    ∀ n, ‖PowerSeries.coeff n (PowerSeries.invOfUnit f 1)‖ ≤ 1 := by
  have hmul : f * PowerSeries.invOfUnit f 1 = 1 := PowerSeries.mul_invOfUnit f 1 hf0
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · have h0 := congrArg PowerSeries.constantCoeff hmul
      rw [map_mul, hf0, one_mul, map_one] at h0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, h0, norm_one]
    · have hm := congrArg (PowerSeries.coeff (m + 1)) hmul
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h => (Nat.succ_ne_zero m h).elim] at hm
      have hmem0 : ((0, m + 1) : ℕ × ℕ) ∈ Finset.antidiagonal (m + 1) :=
        Finset.mem_antidiagonal.mpr (Nat.zero_add (m + 1))
      have hsplit := Finset.add_sum_erase (Finset.antidiagonal (m + 1))
        (fun pq => PowerSeries.coeff pq.1 f * PowerSeries.coeff pq.2 (PowerSeries.invOfUnit f 1))
        hmem0
      rw [← hsplit] at hm
      have hlead :
          PowerSeries.coeff 0 f * PowerSeries.coeff (m + 1) (PowerSeries.invOfUnit f 1) =
            PowerSeries.coeff (m + 1) (PowerSeries.invOfUnit f 1) := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, one_mul]
      rw [hlead] at hm
      have heq :
          PowerSeries.coeff (m + 1) (PowerSeries.invOfUnit f 1) =
            -(∑ pq ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
              PowerSeries.coeff pq.1 f * PowerSeries.coeff pq.2 (PowerSeries.invOfUnit f 1)) :=
        eq_neg_of_add_eq_zero_left hm
      rw [heq, norm_neg]
      refine ultra_norm_sum_le _ _ zero_le_one fun pq hpq => ?_
      have hne : pq ≠ (0, m + 1) := Finset.ne_of_mem_erase hpq
      have hsum : pq.1 + pq.2 = m + 1 := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hpq)
      have hpq2_lt : pq.2 < m + 1 := by
        by_contra! hge
        have hp1 : pq.1 = 0 := by omega
        have hp2 : pq.2 = m + 1 := by omega
        exact hne (Prod.ext hp1 hp2)
      exact ultra_mul_le_one (hf pq.1) (ih pq.2 hpq2_lt)

lemma norm_coeff_formalInvUnitU_le_one {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (V : WeierstrassCurve K) (hV : NormIntegral V) :
    ∀ n, ‖PowerSeries.coeff n (formalInvUnitU V)‖ ≤ 1 :=
  norm_coeff_invOfUnit_one_le_one (constantCoeff_formalUnitU V)
    (norm_coeff_formalUnitU_le_one V hV)

lemma norm_coeff_formalPsiSeries_le_one {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (V : WeierstrassCurve K) (hV : NormIntegral V) :
    ∀ n, ‖PowerSeries.coeff n (formalPhiSeries V)‖ ≤ 1 ∧
         ‖PowerSeries.coeff n (formalPsiSeries V)‖ ≤ 1 := by
  have hw : ∀ n, ‖PowerSeries.coeff n (formalWSeries V)‖ ≤ 1 := by
    intro n
    unfold formalWSeries
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact norm_coeff_formalUnitU_le_one V hV _
    · simp
  have hw2 : ∀ n, ‖PowerSeries.coeff n ((formalWSeries V) ^ 2)‖ ≤ 1 := fun n => by
    simpa [sq] using norm_coeff_mul_le_of_le zero_le_one zero_le_one
      (fun i _ => hw i) (fun i _ => hw i)
  have hphi : ∀ n, ‖PowerSeries.coeff n (formalPhiSeries V)‖ ≤ 1 := by
    intro n
    have hexp :
        formalPhiSeries V =
          1 - PowerSeries.C V.a₁ * (PowerSeries.X ^ 1 * 1) -
            PowerSeries.C V.a₂ * (PowerSeries.X ^ 2 * 1) -
            PowerSeries.C (2 * V.a₃) * formalWSeries V -
            PowerSeries.C (2 * V.a₄) * (PowerSeries.X ^ 1 * formalWSeries V) -
            PowerSeries.C (3 * V.a₆) * (formalWSeries V) ^ 2 := by
      unfold formalPhiSeries
      simp only [map_mul, map_ofNat]
      ring
    rw [hexp]
    simp only [sub_eq_add_neg, map_add, map_neg, PowerSeries.coeff_C_mul]
    have h0 : ‖PowerSeries.coeff n (1 : K⟦X⟧)‖ ≤ 1 := by
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
    have hX1 : ‖PowerSeries.coeff n (PowerSeries.X ^ 1 * (1 : K⟦X⟧))‖ ≤ 1 := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs
      · by_cases hn : n - 1 = 0 <;> simp [PowerSeries.coeff_one, hn]
      · simp
    have hX2 : ‖PowerSeries.coeff n (PowerSeries.X ^ 2 * (1 : K⟦X⟧))‖ ≤ 1 := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs
      · by_cases hn : n - 2 = 0 <;> simp [PowerSeries.coeff_one, hn]
      · simp
    have hXw : ‖PowerSeries.coeff n (PowerSeries.X ^ 1 * formalWSeries V)‖ ≤ 1 := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs
      · exact hw _
      · simp
    have h2 : ‖(2 : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K 2
    have h3 : ‖(3 : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K 3
    have hneg : ∀ x : K, ‖x‖ ≤ 1 → ‖-x‖ ≤ 1 := fun x hx => (norm_neg x).trans_le hx
    exact ultra_add_le (ultra_add_le (ultra_add_le (ultra_add_le (ultra_add_le h0
      (hneg _ (ultra_mul_le_one hV.norm_a₁ hX1)))
      (hneg _ (ultra_mul_le_one hV.norm_a₂ hX2)))
      (hneg _ (ultra_mul_le_one (ultra_mul_le_one h2 hV.norm_a₃) (hw n))))
      (hneg _ (ultra_mul_le_one (ultra_mul_le_one h2 hV.norm_a₄) hXw)))
      (hneg _ (ultra_mul_le_one (ultra_mul_le_one h3 hV.norm_a₆) (hw2 n)))
  have hpsi := norm_coeff_invOfUnit_one_le_one (constantCoeff_formalPhiSeries V) hphi
  exact fun n => ⟨hphi n, hpsi n⟩

attribute [irreducible] formalUnitU formalInvUnitU formalPhiSeries formalPsiSeries

/-- Abstract ultrametric convergence of `formalEllLogSeries` on `‖t‖ < 1` (avoiding unfolding concrete
`ℚ_[p]` or `ℂ_[p]` completions inside `Summable`). -/
theorem summable_formalEllLogSeries_of_ultrametric {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (hinv : ∀ m : ℕ, 1 ≤ m → ‖((m : K))⁻¹‖ ≤ (m : ℝ))
    (V : WeierstrassCurve K) (hV : NormIntegral V) {t : K} (ht : ‖t‖ < 1) :
    Summable (fun k : ℕ => PowerSeries.coeff k (formalEllLogSeries V) * t ^ k) := by
  have hdom : Summable (fun k : ℕ => (k : ℝ) ^ 1 * ‖t‖ ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg (norm_nonneg t)])
  refine Summable.of_norm_bounded hdom fun k => ?_
  rcases k with _ | m
  · rw [formalEllLogSeries, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_prim,
      zero_mul, norm_zero]
    positivity
  · rw [formalEllLogSeries, coeff_succ_prim, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, pow_one]
    have hpsi : ‖PowerSeries.coeff m (formalPsiSeries V)‖ ≤ 1 :=
      (norm_coeff_formalPsiSeries_le_one V hV m).2
    have hm1 : ‖(((m : K) + 1))⁻¹‖ ≤ ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hinv (m + 1) (by omega)
    calc ‖PowerSeries.coeff m (formalPsiSeries V)‖ * ‖((m : K) + 1)⁻¹‖ * ‖t‖ ^ (m + 1)
        ≤ 1 * ((m + 1 : ℕ) : ℝ) * ‖t‖ ^ (m + 1) := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * ‖t‖ ^ (m + 1) := by ring

private lemma norm_coeff_formalBernardiNumer_le_one {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (V : WeierstrassCurve K) (hV : NormIntegral V) (n : ℕ) :
    ‖PowerSeries.coeff n (formalBernardiNumer V)‖ ≤ 1 := by
  have hu_inv := norm_coeff_formalInvUnitU_le_one V hV
  have hphi_psi := norm_coeff_formalPsiSeries_le_one V hV
  unfold formalBernardiNumer
  have hphi2 : ‖PowerSeries.coeff n ((formalPhiSeries V) ^ 2)‖ ≤ 1 := by
    simpa [sq] using norm_coeff_mul_le_of_le zero_le_one zero_le_one
      (fun i _ => (hphi_psi i).1) (fun i _ => (hphi_psi i).1)
  have hdphi : ∀ j, ‖PowerSeries.coeff j (PowerSeries.derivative (formalPhiSeries V))‖ ≤ 1 := by
    intro j
    rw [PowerSeries.coeff_derivative]
    have hnat : ‖((j : K) + 1)‖ ≤ 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using IsUltrametricDist.norm_natCast_le_one K (j + 1)
    exact ultra_mul_le_one (hphi_psi (j + 1)).1 hnat
  have hXphid :
      ‖PowerSeries.coeff n
        (PowerSeries.X * formalPhiSeries V * PowerSeries.derivative (formalPhiSeries V))‖ ≤ 1 := by
    have hassoc :
        PowerSeries.X * formalPhiSeries V * PowerSeries.derivative (formalPhiSeries V) =
          PowerSeries.X ^ 1 *
            (formalPhiSeries V * PowerSeries.derivative (formalPhiSeries V)) := by ring
    rw [hassoc, PowerSeries.coeff_X_pow_mul']
    split_ifs
    · simpa only [one_mul] using norm_coeff_mul_le_of_le zero_le_one zero_le_one
        (fun i _ => (hphi_psi i).1) (fun j _ => hdphi j)
    · simp
  rw [sub_eq_add_neg, map_add, map_add, map_neg]
  exact ultra_add_le (ultra_add_le (hu_inv n) ((norm_neg _).trans_le hphi2)) hXphid

private lemma norm_coeff_formalBernardiR_le_three {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (hinv3 : ‖((3 : K))⁻¹‖ ≤ 3) (hnorm2 : ‖(2 : K)‖ = 1)
    (V : WeierstrassCurve K) (hV : NormIntegral V) (n : ℕ) :
    ‖PowerSeries.coeff n (formalBernardiR V)‖ ≤ 3 := by
  have hnorm12_inv : ‖((12 : K))⁻¹‖ ≤ 3 := by
    have h12 : (12 : K) = (2 : K) * (2 : K) * (3 : K) := by ring
    rw [h12, norm_inv, norm_mul, norm_mul, hnorm2, one_mul, one_mul, ← norm_inv]
    exact hinv3
  have hb2 : ‖V.b₂‖ ≤ 1 := by
    unfold WeierstrassCurve.b₂
    have h4 : ‖(4 : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K 4
    exact ultra_add_le ((norm_pow _ 2).trans_le (pow_le_one₀ (norm_nonneg _) hV.norm_a₁))
      (ultra_mul_le_one h4 hV.norm_a₂)
  unfold formalBernardiR
  rw [map_add, PowerSeries.coeff_mk]
  refine ultra_add_le ((norm_coeff_formalBernardiNumer_le_one V hV (n + 2)).trans (by norm_num)) ?_
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      div_eq_mul_inv, norm_mul]
    exact (mul_le_mul hb2 hnorm12_inv (norm_nonneg _) zero_le_one).trans (by norm_num)
  · rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h => (Nat.succ_ne_zero m h).elim, norm_zero]; norm_num

private lemma norm_coeff_formalBernardiG_le {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (hinv : ∀ m : ℕ, 1 ≤ m → ‖((m : K))⁻¹‖ ≤ (m : ℝ)) (hnorm2 : ‖(2 : K)‖ = 1)
    (V : WeierstrassCurve K) (hV : NormIntegral V) (n : ℕ) :
    ‖PowerSeries.coeff n (formalBernardiG V)‖ ≤ 3 * ((n : ℝ) + 1) := by
  have hphi_psi := norm_coeff_formalPsiSeries_le_one V hV
  have hpsiR : ∀ k, ‖PowerSeries.coeff k (formalPsiSeries V * formalBernardiR V)‖ ≤ 3 := fun k => by
    simpa only [one_mul] using norm_coeff_mul_le_of_le zero_le_one (by norm_num : (0 : ℝ) ≤ 3)
      (fun i _ => (hphi_psi i).2)
      (fun j _ => norm_coeff_formalBernardiR_le_three (hinv 3 (by omega)) hnorm2 V hV j)
  unfold formalBernardiG
  rw [sub_eq_add_neg, map_add, map_neg]
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      constantCoeff_prim, neg_zero, add_zero, Nat.cast_zero, zero_add, mul_one,
      div_eq_mul_inv, norm_mul, norm_inv, hnorm2, inv_one, mul_one]
    exact hV.norm_a₁.trans (by norm_num)
  · rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h => (Nat.succ_ne_zero m h).elim, zero_add, norm_neg,
      coeff_succ_prim, div_eq_mul_inv, norm_mul]
    have hm1 : ‖(((m : K) + 1))⁻¹‖ ≤ ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hinv (m + 1) (by omega)
    calc ‖PowerSeries.coeff m (formalPsiSeries V * formalBernardiR V)‖ * ‖((m : K) + 1)⁻¹‖
        ≤ 3 * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul (hpsiR m) hm1 (norm_nonneg _) (by norm_num)
      _ ≤ 3 * (((m + 1 : ℕ) : ℝ) + 1) := by linarith

attribute [irreducible] formalBernardiNumer formalBernardiR formalBernardiG

/-- Abstract ultrametric convergence of `bernardiLogSigmaOverTSeries` on `‖t‖ < 1`. -/
theorem summable_bernardiLogSigmaOverTSeries_of_ultrametric {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (hinv : ∀ m : ℕ, 1 ≤ m → ‖((m : K))⁻¹‖ ≤ (m : ℝ))
    (hnorm2 : ‖(2 : K)‖ = 1)
    (V : WeierstrassCurve K) (hV : NormIntegral V) {t : K} (ht : ‖t‖ < 1) :
    Summable (fun k : ℕ => PowerSeries.coeff k (bernardiLogSigmaOverTSeries V) * t ^ k) := by
  have hphi_psi := norm_coeff_formalPsiSeries_le_one V hV
  have hpsiG : ∀ n,
      ‖PowerSeries.coeff n (formalPsiSeries V * formalBernardiG V)‖ ≤ 3 * ((n : ℝ) + 1) := by
    intro n
    simpa only [one_mul] using
      norm_coeff_mul_le_of_le zero_le_one (by positivity : 0 ≤ 3 * ((n : ℝ) + 1))
        (fun i _ => (hphi_psi i).2)
        (fun j hj => (norm_coeff_formalBernardiG_le hinv hnorm2 V hV j).trans (by
          have hjr : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
          linarith))
  have hbase : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖t‖ ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg (norm_nonneg t)])
  have hdom : Summable (fun k : ℕ => (3 : ℝ) * ((k : ℝ) ^ 2 * ‖t‖ ^ k)) :=
    hbase.mul_left (3 : ℝ)
  refine Summable.of_norm_bounded (g := fun k : ℕ => (3 : ℝ) * ((k : ℝ) ^ 2 * ‖t‖ ^ k)) hdom
    fun k => ?_
  rcases k with _ | m
  · rw [bernardiLogSigmaOverTSeries, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_prim,
      zero_mul, norm_zero]
    positivity
  · rw [bernardiLogSigmaOverTSeries, coeff_succ_prim, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    have hm1 : ‖(((m : K) + 1))⁻¹‖ ≤ ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hinv (m + 1) (by omega)
    have hmul1 :
        ‖PowerSeries.coeff m (formalPsiSeries V * formalBernardiG V)‖ * ‖((m : K) + 1)⁻¹‖ ≤
          (3 * ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul (hpsiG m) hm1 (norm_nonneg _) (by positivity)
    have hmul2 :
        ‖PowerSeries.coeff m (formalPsiSeries V * formalBernardiG V)‖ *
            ‖((m : K) + 1)⁻¹‖ * ‖t‖ ^ (m + 1) ≤
          (3 * ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) * ‖t‖ ^ (m + 1) :=
      mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (norm_nonneg t) _)
    refine hmul2.trans_eq ?_
    push_cast
    ring

lemma padic_inv_natCast_norm_le {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    ‖(((m : ℕ) : ℚ_[p]))⁻¹‖ ≤ (m : ℝ) := by
  have hm_ne : ((m : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hm_ne, ← zpow_neg, neg_neg]
  have hval : ((m : ℕ) : ℚ_[p]).valuation = (padicValNat p m : ℤ) := by
    simp [Padic.valuation_natCast]
  rw [hval, zpow_natCast, ← Nat.cast_pow]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)

theorem summable_formalEllLogSeries_padic {p : ℕ} [Fact p.Prime]
    (V : WeierstrassCurve ℚ_[p]) (hV : NormIntegral V) {t : ℚ_[p]} (ht : ‖t‖ < 1) :
    Summable (fun k : ℕ => PowerSeries.coeff k (formalEllLogSeries V) * t ^ k) :=
  summable_formalEllLogSeries_of_ultrametric (fun _ hm => padic_inv_natCast_norm_le hm) V hV ht

theorem summable_bernardiLogSigmaOverTSeries_padic {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (V : WeierstrassCurve ℚ_[p]) (hV : NormIntegral V) {t : ℚ_[p]} (ht : ‖t‖ < 1) :
    Summable (fun k : ℕ => PowerSeries.coeff k (bernardiLogSigmaOverTSeries V) * t ^ k) := by
  have hp_ne2 : p ≠ 2 := by omega
  have hnorm2 : ‖(2 : ℚ_[p])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr (hp.out.coprime_iff_not_dvd.mpr
      fun hd => hp_ne2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.out.two_le))
  exact summable_bernardiLogSigmaOverTSeries_of_ultrametric
    (fun _ hm => padic_inv_natCast_norm_le hm) hnorm2 V hV ht

end UltrametricConvergence

end FormalInfinitySeries

/-! ## Section 3: Global Formal-Kernel Subgroup, Elliptic Formal Logarithm, and Bernardi `σ`-Height -/

section GlobalFormalKernelAndBernardiHeight

/-- Local formal-group kernel predicate on a `ℚ`-Weierstrass curve at prime `ℓ`: `Q = 0` or
`1 < ‖(x : ℚ_[ℓ])‖`. -/
def inLocalFormalKernel {W₀ : WeierstrassCurve ℚ} (ℓ : ℕ) [Fact ℓ.Prime] :
    W₀.toAffine.Point → Prop
  | 0 => True
  | .some x _ _ => 1 < ‖(x : ℚ_[ℓ])‖

/-- Finite set of primes dividing `2 · p · |Δ(globalMinimalModel W)|` at which formal-kernel
membership guarantees zero bad-prime Tamagawa cancellation and `p`-adic power-series convergence. -/
def formalKernelPrimeSet (W : WeierstrassCurve ℚ) (p : ℕ) : Finset ℕ :=
  (2 * p * minGlobalDiscNat W).primeFactors

/-- Global formal-kernel predicate on `(globalMinimalModel W)(ℚ)`: `Q` lies in the local formal
kernel at every prime `ℓ ∈ formalKernelPrimeSet W p`. -/
def inGlobalFormalKernel (W : WeierstrassCurve ℚ) (p : ℕ)
    (Q : (globalMinimalModel W).toAffine.Point) : Prop :=
  ∀ ℓ ∈ formalKernelPrimeSet W p, ∀ [Fact ℓ.Prime], inLocalFormalKernel ℓ Q

@[simp] lemma inGlobalFormalKernel_zero (W : WeierstrassCurve ℚ) (p : ℕ) :
    inGlobalFormalKernel W p 0 := by
  intro ℓ _ _
  trivial

/-- Elliptic formal logarithm evaluated directly on a point `Q` in the `p`-adic formal kernel of
`globalMinimalModel W`. -/
def kernelEllFormalLog (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (Q : (globalMinimalModel W).toAffine.Point) : ℚ_[p] :=
  let W_p := (globalMinimalModel W).baseChange ℚ_[p]
  let Q_p := baseChangePointHom ℚ_[p] (globalMinimalModel W) Q
  evalFormalEllLog W_p (nativeZ W_p Q_p)

/-- Bernardi's `p`-adic `σ`-height `log_p(e(Q)² / σ_{W_min}(t(Q))²)` evaluated directly on a point
`Q` in the global formal kernel of `globalMinimalModel W` (where `x.den = e(Q)²`). -/
def kernelBernardiHeight (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    (globalMinimalModel W).toAffine.Point → ℚ_[p]
  | 0 => 0
  | .some x y hns =>
      let W_p := (globalMinimalModel W).baseChange ℚ_[p]
      let Q_p := baseChangePointHom ℚ_[p] (globalMinimalModel W) (.some x y hns)
      let t_Q := nativeZ W_p Q_p
      Padic.log ((x.den : ℚ_[p]) / (t_Q ^ 2)) - 2 * evalBernardiLogSigmaOverT W_p t_Q

@[simp] lemma kernelEllFormalLog_zero (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    kernelEllFormalLog W p 0 = 0 := by
  dsimp [kernelEllFormalLog, evalFormalEllLog]
  have h0 : nativeZ ((globalMinimalModel W).baseChange ℚ_[p])
      (baseChangePointHom ℚ_[p] (globalMinimalModel W) 0) = 0 := by
    rw [map_zero]; rfl
  rw [h0]
  have hfun :
      ∀ k : ℕ,
        PowerSeries.coeff k (formalEllLogSeries ((globalMinimalModel W).baseChange ℚ_[p])) *
          (0 : ℚ_[p]) ^ k = 0 := by
    intro k
    rcases k with _ | m
    · rw [formalEllLogSeries, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_prim, zero_mul]
    · rw [zero_pow (Nat.succ_ne_zero m), mul_zero]
  simp only [hfun, tsum_zero]

/-- Every rational point `P ∈ W(ℚ)` on an elliptic curve `W / ℚ` has a positive integer multiple
landing in `inGlobalFormalKernel W p` on `globalMinimalModel W`. -/
theorem exists_globalFormalKernel_multiple
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P : W.toAffine.Point) :
    ∃ M : ℕ, 0 < M ∧ inGlobalFormalKernel W p (M • pointToGlobalMinimal W P) := by
  sorry

/-- Smallest positive integer `M ≥ 1` sending `pointToGlobalMinimal W P` into
`inGlobalFormalKernel W p`. -/
def formalKernelMultiple (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P : W.toAffine.Point) : ℕ :=
  Nat.find (exists_globalFormalKernel_multiple W p P)

lemma formalKernelMultiple_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P : W.toAffine.Point) : 0 < formalKernelMultiple W p P :=
  (Nat.find_spec (exists_globalFormalKernel_multiple W p P)).1

lemma formalKernelMultiple_spec (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P : W.toAffine.Point) :
    inGlobalFormalKernel W p ((formalKernelMultiple W p P) • pointToGlobalMinimal W P) :=
  (Nat.find_spec (exists_globalFormalKernel_multiple W p P)).2

/-- Underlying map of the global `p`-adic elliptic formal logarithm `log_{ω_{W_min}} : W(ℚ) → ℚ_[p]`. -/
def ellFormalLogFun (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P : W.toAffine.Point) : ℚ_[p] :=
  let M := formalKernelMultiple W p P
  ((M : ℚ_[p]))⁻¹ * kernelEllFormalLog W p (M • pointToGlobalMinimal W P)

lemma ellFormalLogFun_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    ellFormalLogFun W p 0 = 0 := by
  dsimp [ellFormalLogFun]
  rw [map_zero, nsmul_zero, kernelEllFormalLog_zero, mul_zero]

lemma ellFormalLogFun_add (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P Q : W.toAffine.Point) :
    ellFormalLogFun W p (P + Q) = ellFormalLogFun W p P + ellFormalLogFun W p Q := by
  sorry

/-- Canonical `ℤ`-linear elliptic formal logarithm `log_{ω_{W_min}} : W(ℚ) →+ ℚ_[p]` normalized with
respect to the global minimal Néron differential `ω_{W_min}`. -/
def ellFormalLog (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    W.toAffine.Point →+ ℚ_[p] where
  toFun := ellFormalLogFun W p
  map_zero' := ellFormalLogFun_zero W p
  map_add' := ellFormalLogFun_add W p

/-- At any odd prime `p ≥ 3` of good reduction, `ellFormalLog W p P = 0` if and only if `P` is a
torsion point (`IsOfFinAddOrder P`). -/
theorem ellFormalLog_eq_zero_iff_isOfFinAddOrder
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hgood : HasGoodReductionAt W p) (P : W.toAffine.Point) :
    ellFormalLog W p P = 0 ↔ IsOfFinAddOrder P := by
  sorry

/-- Every nonzero rational point `P ≠ 0` whose image on `globalMinimalModel W` lies in the `p`-adic
local formal kernel (`1 < ‖(x_min : ℚ_[p])‖`, `p ≥ 3`) has nonzero `p`-adic elliptic formal
logarithm `ellFormalLog W p P ≠ 0`. -/
theorem ellFormalLog_ne_zero_of_inLocalFormalKernel
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {P : W.toAffine.Point} (hne : P ≠ 0)
    (hk : inLocalFormalKernel p (pointToGlobalMinimal W P)) :
    ellFormalLog W p P ≠ 0 := by
  sorry

/-- If `W_Z : WeierstrassCurve ℤ` satisfies `W_Z.Δ.natAbs < 2 ^ 12` (so `W_Z.baseChange ℚ` is
already globally minimal up to `u = ±1` and integral `r ∈ ℤ`) and `1 < ‖(x : ℚ_[p])‖` (`p ≥ 3`),
then `ellFormalLog (W_Z.baseChange ℚ) p (Point.some x y hns) ≠ 0`. -/
theorem ellFormalLog_ne_zero_of_small_intDisc_and_norm_gt_one
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (W_Z : WeierstrassCurve ℤ) (hbc : W_Z.baseChange ℚ = W)
    (hΔ_lt : W_Z.Δ.natAbs < 2 ^ 12)
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {x y : ℚ} (hns : W.toAffine.Nonsingular x y)
    (hx : 1 < ‖(x : ℚ_[p])‖) :
    ellFormalLog W p (Point.some x y hns) ≠ 0 := by
  sorry

/-- Bernardi's canonical global quadratic `p`-adic `σ`-height `h_{p, σ}(W, P) ∈ ℚ_[p]`
(D. Bernardi, *Invent. Math.* **65** (1981), 235–247), normalized on `globalMinimalModel W`. -/
def bernardiSigmaHeight (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P : W.toAffine.Point) : ℚ_[p] :=
  let M := formalKernelMultiple W p P
  (((M : ℚ_[p]) ^ 2))⁻¹ * kernelBernardiHeight W p (M • pointToGlobalMinimal W P)

@[simp] lemma bernardiSigmaHeight_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    bernardiSigmaHeight W p 0 = 0 := by
  dsimp [bernardiSigmaHeight]
  rw [map_zero, nsmul_zero]
  simp [kernelBernardiHeight]

/-- Exact parallelogram law for Bernardi's canonical global `p`-adic `σ`-height at any odd prime
`p ≥ 3` of good reduction. -/
theorem bernardiSigmaHeight_parallelogram
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hgood : HasGoodReductionAt W p) (P Q : W.toAffine.Point) :
    bernardiSigmaHeight W p (P + Q) + bernardiSigmaHeight W p (P - Q) =
      2 * (bernardiSigmaHeight W p P + bernardiSigmaHeight W p Q) := by
  sorry

/-- Bernardi's canonical symmetric `p`-adic `σ`-height pairing
`⟨P, Q⟩_{p, σ} = (1/2) (h_{p, σ}(P + Q) - h_{p, σ}(P) - h_{p, σ}(Q))` on `W(ℚ)`, satisfying
`⟨P, P⟩_{p, σ} = h_{p, σ}(P)`. -/
def bernardiSigmaPairing (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P Q : W.toAffine.Point) : ℚ_[p] :=
  (2 : ℚ_[p])⁻¹ *
    (bernardiSigmaHeight W p (P + Q) - bernardiSigmaHeight W p P - bernardiSigmaHeight W p Q)

theorem bernardiSigmaPairing_comm
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (P Q : W.toAffine.Point) :
    bernardiSigmaPairing W p P Q = bernardiSigmaPairing W p Q P := by
  unfold bernardiSigmaPairing
  rw [add_comm P Q]
  ring

end GlobalFormalKernelAndBernardiHeight

/-! ## Section 4: Supersingular `p`-adic BSD Regulators and Algebraic Equivalences (`0 sorry`) -/

section PadicBsdRegulatorsAndEquivalences

/-- Vector of elliptic formal logarithms `(log_{ω}(P_1), …, log_{ω}(P_r)) ∈ ℚ_[p]^r`. -/
def ellFormalLogVec (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {r : ℕ} (P : Fin r → W.toAffine.Point) : Fin r → ℚ_[p] :=
  fun i => ellFormalLog W p (P i)

/-- If `P : Fin r → W.toAffine.Point` (`1 ≤ r`) is `ℤ`-linearly independent and `p ≥ 3` is a prime
of good reduction, then `ellFormalLogVec W p P ≠ 0`. -/
theorem ellFormalLogVec_ne_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hgood : HasGoodReductionAt W p) {r : ℕ} (hr : 1 ≤ r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    ellFormalLogVec W p P ≠ 0 := by
  intro hzero
  let i₀ : Fin r := ⟨0, by omega⟩
  have hlog0 : ellFormalLog W p (P i₀) = 0 := congrFun hzero i₀
  have hfin : IsOfFinAddOrder (P i₀) :=
    (ellFormalLog_eq_zero_iff_isOfFinAddOrder W p hp3 hgood (P i₀)).mp hlog0
  obtain ⟨n, hn_pos, hn_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  have hli := Fintype.linearIndependent_iff.mp hP
    (fun i => if i = i₀ then (n : ℤ) else 0)
    (by
      rw [Finset.sum_eq_single i₀]
      · simp [natCast_zsmul, hn_zero]
      · intro j _ hji₀; simp [hji₀]
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim)
    i₀
  simp only [↓reduceIte, Int.natCast_eq_zero] at hli
  omega

/-- Bernardi's `r × r` symmetric `p`-adic `σ`-height Gram matrix
`F_{ij} = ⟨P_i, P_j⟩_{p, σ} ∈ M_r(ℚ_[p])`. -/
def bernardiHeightMatrix (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {r : ℕ} (P : Fin r → W.toAffine.Point) : Matrix (Fin r) (Fin r) ℚ_[p] :=
  Matrix.of fun i j => bernardiSigmaPairing W p (P i) (P j)

theorem bernardiHeightMatrix_isSymm
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {r : ℕ} (P : Fin r → W.toAffine.Point) :
    (bernardiHeightMatrix W p P).IsSymm := by
  ext i j
  dsimp [bernardiHeightMatrix]
  exact bernardiSigmaPairing_comm W p (P j) (P i)

/-- Bernardi's canonical `p`-adic `σ`-regulator `Reg_{p, σ}(W, P) = det (⟨P_i, P_j⟩_{p, σ}) ∈ ℚ_[p]`. -/
def bernardiRegulator (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {r : ℕ} (P : Fin r → W.toAffine.Point) : ℚ_[p] :=
  (bernardiHeightMatrix W p P).det

/-- Two-dimensional crystalline Dieudonné / de Rham module `D_cris(V_p W) ≅ ℚ_[p]²` in the
canonical Bernardi basis `(ω_Ber, η_Ber)`. -/
abbrev DieudonneSpace (p : ℕ) [Fact p.Prime] := Fin 2 → ℚ_[p]

/-- Canonical de Rham symplectic pairing `[u, v]_dR = u₀ v₁ - u₁ v₀` on `DieudonneSpace p`
(`ω_Ber = ![1, 0], η_Ber = ![0, 1]`, `[ω_Ber, η_Ber]_dR = 1`). -/
def deRhamSymplectic {p : ℕ} [Fact p.Prime] (u v : DieudonneSpace p) : ℚ_[p] :=
  u 0 * v 1 - u 1 * v 0

/-- General `D_cris`-splitting `p`-adic height matrix associated to `ν = ν₀ ω_Ber + ν₁ η_Ber`:
`H_{p, ν}(P)_{ij} = ν₁ ⟨P_i, P_j⟩_{p, σ} - ν₀ log_ω(P_i) log_ω(P_j)`. -/
def padicSplittingHeightMatrix (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (ν : DieudonneSpace p) {r : ℕ} (P : Fin r → W.toAffine.Point) :
    Matrix (Fin r) (Fin r) ℚ_[p] :=
  ν 1 • bernardiHeightMatrix W p P -
    ν 0 • Matrix.vecMulVec (ellFormalLogVec W p P) (ellFormalLogVec W p P)

/-- **Perrin-Riou's `D_cris(V_p W)`-Valued `p`-adic Regulator**
(B. Perrin-Riou, *Ann. Inst. Fourier* **43** (1993), §3.3; D. Bernardi & B. Perrin-Riou,
*C. R. Acad. Sci. Paris* **317** (1993), 227–232; F. Castella, `arXiv:2502.19618v2`, §2.3):
`Reg_p^BPR(W, P) = det(F) ω_Ber + (qᵀ adj(F) q) η_Ber ∈ DieudonneSpace p`. -/
def perrinRiouRegulator (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {r : ℕ} (P : Fin r → W.toAffine.Point) : DieudonneSpace p :=
  ![bernardiRegulator W p P,
    (ellFormalLogVec W p P) ⬝ᵥ
      ((bernardiHeightMatrix W p P).adjugate *ᵥ ellFormalLogVec W p P)]

/-- **Perrin-Riou's Defining Symplectic Determinant Identity (`0 sorry`)**:
For every `r ≥ 1` and every `ν = ![ν₀, ν₁] ∈ DieudonneSpace p`,
`det(padicSplittingHeightMatrix W p ν P) = ν₁ ^ (r - 1) * [perrinRiouRegulator W p P, ν]_dR`. -/
theorem perrinRiou_symplectic_det_identity
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {r : ℕ} (hr : 1 ≤ r) (ν : DieudonneSpace p) (P : Fin r → W.toAffine.Point) :
    (padicSplittingHeightMatrix W p ν P).det =
      ν 1 ^ (r - 1) * deRhamSymplectic (perrinRiouRegulator W p P) ν := by
  unfold padicSplittingHeightMatrix perrinRiouRegulator deRhamSymplectic bernardiRegulator
  rw [det_linear_comb_sub_vecMulVec (bernardiHeightMatrix W p P)
    (ellFormalLogVec W p P) (ν 1) (ν 0)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

/-- **Perrin-Riou / Wuthrich / Castella Canonical Strict (Fine) `p`-adic BSD Regulator**
(`Reg_p^str(W, P) = qᵀ adj(F) q ∈ ℚ_[p]`; cf. B. Perrin-Riou, *Invent. Math.* **115** (1994);
C. Wuthrich, *J. Algebraic Geom.* **16** (2007), 201–228; F. Castella, `arXiv:2502.19618v2`,
Definition 2.3.2 & Theorem 2.4.1 / Theorem A). -/
def strictPadicRegulator (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {r : ℕ} (P : Fin r → W.toAffine.Point) : ℚ_[p] :=
  (ellFormalLogVec W p P) ⬝ᵥ
    ((bernardiHeightMatrix W p P).adjugate *ᵥ ellFormalLogVec W p P)

/-- **Unimodular Strict-Subgroup Gram Determinant Factorization & Splitting Invariance (`0 sorry`)**:
Whenever `ellFormalLogVec W p P ≠ 0` (`r = m + 1 ≥ 1`), there exist a pivot index
`i₀ : Fin (m + 1)` (`ellFormalLog W p (P i₀) ≠ 0`, maximal `p`-adic norm) and a unimodular basis
matrix `V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p]` (`V.det = 1 ∨ V.det = -1`) whose first `m`
columns form a `ℤ_[p]`-basis of `ker(log_ω : ℤ_[p]^{m+1} → ℚ_[p])` such that for **every**
normalized splitting `ν = ![ν₀, 1]`, the `m × m` strict-kernel height Gram determinant
`det ((Vᵀ H_{p, ν}(P) V)_{1 ≤ a, b ≤ m})` is independent of `ν₀` and satisfies
`det ((Vᵀ H_{p, ν}(P) V)_{1 ≤ a, b ≤ m}) * (ellFormalLog W p (P i₀))² = strictPadicRegulator W p P`. -/
theorem exists_strictSubgroupGram_factorization
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {m : ℕ} (P : Fin (m + 1) → W.toAffine.Point)
    (hq : ellFormalLogVec W p P ≠ 0) :
    ∃ (i₀ : Fin (m + 1)) (V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p]),
      ellFormalLog W p (P i₀) ≠ 0 ∧
      (V.det = 1 ∨ V.det = -1) ∧
      (∀ x : Fin (m + 1) → ℤ_[p],
        (∑ i : Fin (m + 1), ellFormalLog W p (P i) * (x i : ℚ_[p])) = 0 ↔
          ∃ y : Fin m → ℤ_[p], ∀ i, x i = ∑ j : Fin m, V i j.castSucc * y j) ∧
      ∀ ν₀ : ℚ_[p],
        let V_Q := V.map (algebraMap ℤ_[p] ℚ_[p])
        let H_ν := padicSplittingHeightMatrix W p ![ν₀, 1] P
        ((V_Q.transpose * H_ν * V_Q).submatrix Fin.castSucc Fin.castSucc).det *
            (ellFormalLog W p (P i₀)) ^ 2 =
          strictPadicRegulator W p P := by
  obtain ⟨i₀, V, hqi₀, _, hV_det, ⟨hker, hlast⟩, hspan⟩ :=
    exists_unimodular_padic_strictBasis (p := p) (ellFormalLogVec W p P) hq
  refine ⟨i₀, V, hqi₀, hV_det, hspan, fun ν₀ => ?_⟩
  dsimp only
  let V_Q := V.map (algebraMap ℤ_[p] ℚ_[p])
  let F := bernardiHeightMatrix W p P
  let q := ellFormalLogVec W p P
  have hsub_eq :
      (V_Q.transpose * padicSplittingHeightMatrix W p ![ν₀, 1] P * V_Q).submatrix
          Fin.castSucc Fin.castSucc =
        (V_Q.transpose * F * V_Q).submatrix Fin.castSucc Fin.castSucc := by
    ext a b
    change (V_Q.transpose * (1 • F - ν₀ • Matrix.vecMulVec q q) * V_Q) a.castSucc b.castSucc =
      (V_Q.transpose * F * V_Q) a.castSucc b.castSucc
    rw [one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    have hvanish :
        (V_Q.transpose * (ν₀ • Matrix.vecMulVec q q) * V_Q) a.castSucc b.castSucc =
          ν₀ * (q ⬝ᵥ (fun i => V_Q i a.castSucc)) * (q ⬝ᵥ (fun j => V_Q j b.castSucc)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hvanish, hker a, mul_zero, zero_mul, sub_zero]
  change ((V_Q.transpose * padicSplittingHeightMatrix W p ![ν₀, 1] P * V_Q).submatrix
      Fin.castSucc Fin.castSucc).det * (q i₀) ^ 2 = strictPadicRegulator W p P
  rw [hsub_eq]
  have hV_Q_det_sq : V_Q.det ^ 2 = 1 := by
    have hmap : V_Q.det = (V.det : ℚ_[p]) := (RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) V).symm
    rw [hmap]
    rcases hV_det with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hmain :=
    strictMinor_mul_sq_eq_det_sq_mul_quadAdjugate F V_Q q (q i₀) hker hlast
  rw [hV_Q_det_sq, one_mul, mul_comm ((q i₀) ^ 2)] at hmain
  exact hmain

/-- Crystalline Frobenius characteristic equation `φ² - (a_p / p) φ + p⁻¹ I₂ = 0` on
`DieudonneSpace p` (represented as `2 × 2` matrices acting on `DieudonneSpace p`). -/
def IsSupersingularCrystallineFrobenius
    (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (φ : Matrix (Fin 2) (Fin 2) ℚ_[p]) : Prop :=
  φ ^ 2 - ((apTrace W p : ℚ_[p]) / (p : ℚ_[p])) • φ +
    ((p : ℚ_[p])⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) = 0

/-- Canonical companion crystalline Frobenius matrix `![![0, -p⁻¹], ![1, a_p / p]]`. -/
def canonicalSupersingularFrobenius
    (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  Matrix.of ![![0, -((p : ℚ_[p])⁻¹)], ![(1 : ℚ_[p]), (apTrace W p : ℚ_[p]) / (p : ℚ_[p])]]

theorem canonicalSupersingularFrobenius_spec
    (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    IsSupersingularCrystallineFrobenius W p (canonicalSupersingularFrobenius W p) := by
  unfold IsSupersingularCrystallineFrobenius canonicalSupersingularFrobenius
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp; try ring)

/-- **Eisenstein Irreducibility / Off-Diagonal Nondegeneracy of Supersingular Frobenius (`0 sorry`)**:
For every prime `p` with `HasGoodSupersingularReductionAt W p` (`p ∣ a_p(W)`, covering both
`a_p = 0` and `p = 3, a₃ ∈ {0, ±3}`) and every operator `φ` satisfying
`IsSupersingularCrystallineFrobenius W p φ`, we have `φ 1 0 ≠ 0` (i.e. `φ(ω_Ber) ∉ ℚ_[p] ω_Ber`). -/
theorem supersingular_frob_offDiag_ne_zero
    (W : WeierstrassCurve ℚ) (p : ℕ) [hp : Fact p.Prime]
    (hss : HasGoodSupersingularReductionAt W p)
    {φ : Matrix (Fin 2) (Fin 2) ℚ_[p]}
    (hφ : IsSupersingularCrystallineFrobenius W p φ) :
    φ 1 0 ≠ 0 := by
  intro h10
  have h00_eq := congrFun (congrFun hφ 0) 0
  rw [sq] at h00_eq
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, h10, mul_zero, add_zero, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, mul_one, Matrix.zero_apply] at h00_eq
  -- Set `λ = p * φ 0 0 ∈ ℚ_[p]`; then `λ² - a_p λ + p = 0`.
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let lam : ℚ_[p] := (p : ℚ_[p]) * φ 0 0
  have hlam_eq : lam ^ 2 - (apTrace W p : ℚ_[p]) * lam + (p : ℚ_[p]) = 0 := by
    dsimp [lam]
    have hmul := congrArg ((p : ℚ_[p]) ^ 2 * ·) h00_eq
    simp only [mul_zero] at hmul
    field_simp [hp_ne] at hmul
    linear_combination hmul
  -- Valuation contradiction: `v_p(lam²) = 2 v_p(lam)` is even, whereas if `v_p(lam) ≤ 0` then
  -- `‖lam²‖ > max(‖a_p lam‖, ‖p‖)`, and if `v_p(lam) ≥ 1` then `‖p‖ = p⁻¹ > max(‖lam²‖, ‖a_p lam‖)`.
  rcases hss.2 with ⟨k, hk⟩
  have hap_norm : ‖(apTrace W p : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [hk, Int.cast_mul, Int.cast_natCast, norm_mul, Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one ℚ_[p] k)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  by_cases hlam_le : ‖lam‖ ≤ (p : ℝ)⁻¹
  · -- Then `‖lam² - a_p lam‖ ≤ p⁻² < p⁻¹ = ‖p‖`
    have h1 : ‖lam ^ 2‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
      rw [norm_pow, sq]; exact mul_le_mul hlam_le hlam_le (norm_nonneg _) hpinv_pos.le
    have h2 : ‖-(apTrace W p : ℚ_[p]) * lam‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
      rw [norm_mul, norm_neg]; exact mul_le_mul hap_norm hlam_le (norm_nonneg _) hpinv_pos.le
    have hsum_le : ‖lam ^ 2 - (apTrace W p : ℚ_[p]) * lam‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, ← neg_mul]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
    have heq_neg : (p : ℚ_[p]) = -(lam ^ 2 - (apTrace W p : ℚ_[p]) * lam) := by
      linear_combination hlam_eq
    have hp_norm := congrArg norm heq_neg
    rw [Padic.norm_p, norm_neg] at hp_norm
    have hlt : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ < (p : ℝ)⁻¹ :=
      mul_lt_of_lt_one_right hpinv_pos hpinv_lt1
    linarith
  · push Not at hlam_le
    -- Since `lam ∈ ℚ_[p]` has value group `p^ℤ` and `‖lam‖ > p⁻¹`, we must have `‖lam‖ ≥ 1`!
    have hlam_ne : lam ≠ 0 := fun h0 => by simp [h0] at hlam_le; linarith
    have hlam_ge1 : (1 : ℝ) ≤ ‖lam‖ := by
      rw [Padic.norm_eq_zpow_neg_valuation hlam_ne] at hlam_le ⊢
      have hv_lt1 : -lam.valuation > -1 := by
        by_contra! hle
        have hpow : (p : ℝ) ^ (-lam.valuation) ≤ (p : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ hp_gt1.le hle
        rw [zpow_neg_one] at hpow
        linarith
      have hv_nonneg : (0 : ℤ) ≤ -lam.valuation := by omega
      simpa using zpow_le_zpow_right₀ hp_gt1.le hv_nonneg
    have hlam_pos : 0 < ‖lam‖ := zero_lt_one.trans_le hlam_ge1
    have hap_lt : ‖(apTrace W p : ℚ_[p]) * lam‖ < ‖lam ^ 2‖ := by
      rw [norm_mul, norm_pow, sq]
      have hlt1 : ‖(apTrace W p : ℚ_[p])‖ < ‖lam‖ :=
        hap_norm.trans_lt (hpinv_lt1.trans_le hlam_ge1)
      exact mul_lt_mul_of_pos_right hlt1 hlam_pos
    have hp_lt : ‖(p : ℚ_[p])‖ < ‖lam ^ 2‖ := by
      rw [Padic.norm_p, norm_pow, sq]
      calc (p : ℝ)⁻¹ < 1 := hpinv_lt1
        _ = 1 * 1 := by ring
        _ ≤ ‖lam‖ * ‖lam‖ := mul_le_mul hlam_ge1 hlam_ge1 zero_le_one hlam_pos.le
    have hother : ‖(apTrace W p : ℚ_[p]) * lam - (p : ℚ_[p])‖ < ‖lam ^ 2‖ := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hap_lt ((norm_neg _).trans_lt hp_lt))
    have heq : lam ^ 2 = (apTrace W p : ℚ_[p]) * lam - (p : ℚ_[p]) := by
      linear_combination hlam_eq
    have hnorm_eq := congrArg norm heq
    linarith

/-- **Sprung's Tandem (`♯ / ♭`) Regulator Pair** (`Reg_p^♮(W, P) = (Reg_p^♯, Reg_p^♭) ∈ ℚ_[p]²`,
F. Sprung, *Compos. Math.* **153** (2017), `arXiv:1512.09362v1`, Definition 2.4 & Theorem 1.5),
expressing `perrinRiouRegulator W p P` in Sprung's chromatic Frobenius basis
`N^♯ = a_p ω_Ber - p φ(ω_Ber)` and `N^♭ = ω_Ber` (so `u = Reg_p^♯ N^♯ + Reg_p^♭ N^♭`). -/
def sprungTandemRegulator
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (φ : Matrix (Fin 2) (Fin 2) ℚ_[p]) {r : ℕ} (P : Fin r → W.toAffine.Point) :
    Fin 2 → ℚ_[p] :=
  let u := perrinRiouRegulator W p P
  let regSharp := -(u 1) / ((p : ℚ_[p]) * φ 1 0)
  let regFlat := u 0 - regSharp * ((apTrace W p : ℚ_[p]) - (p : ℚ_[p]) * φ 0 0)
  ![regSharp, regFlat]

/-- Exact basis reconstruction identity `Reg_p^BPR = Reg_p^♯ · N^♯ + Reg_p^♭ · N^♭` and equivalence
`sprungTandemRegulator W p φ P ≠ 0 ↔ perrinRiouRegulator W p P ≠ 0` (`0 sorry`). -/
theorem sprungTandemRegulator_basis_and_ne_zero_iff
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [hp : Fact p.Prime]
    (hss : HasGoodSupersingularReductionAt W p)
    {φ : Matrix (Fin 2) (Fin 2) ℚ_[p]}
    (hφ : IsSupersingularCrystallineFrobenius W p φ)
    {r : ℕ} (P : Fin r → W.toAffine.Point) :
    let N_sharp : DieudonneSpace p :=
      ![(apTrace W p : ℚ_[p]) - (p : ℚ_[p]) * φ 0 0, -((p : ℚ_[p]) * φ 1 0)]
    let N_flat : DieudonneSpace p := ![1, 0]
    let s := sprungTandemRegulator W p φ P
    perrinRiouRegulator W p P = s 0 • N_sharp + s 1 • N_flat ∧
    (s ≠ 0 ↔ perrinRiouRegulator W p P ≠ 0) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h10_ne : φ 1 0 ≠ 0 := supersingular_frob_offDiag_ne_zero W p hss hφ
  have hden_ne : (p : ℚ_[p]) * φ 1 0 ≠ 0 := mul_ne_zero hp_ne h10_ne
  have hrecon :
      perrinRiouRegulator W p P =
        (sprungTandemRegulator W p φ P 0) •
          (![(apTrace W p : ℚ_[p]) - (p : ℚ_[p]) * φ 0 0, -((p : ℚ_[p]) * φ 1 0)] :
            DieudonneSpace p) +
        (sprungTandemRegulator W p φ P 1) • (![1, 0] : DieudonneSpace p) := by
    ext k
    fin_cases k
    · simp [sprungTandemRegulator]
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_zero, add_zero, sprungTandemRegulator]
      field_simp [hden_ne]
  refine ⟨hrecon, ?_⟩
  constructor
  · intro hs hpr0
    apply hs
    ext k
    fin_cases k <;> simp [sprungTandemRegulator, hpr0]
  · intro hpr hs0
    apply hpr
    rw [hrecon, hs0]
    simp

/-- Helper: scalar restriction of `AlgebraicIndependent` and `Transcendental` from `(cpAlg p)` on
`ℂ_[p]` down to `ℚ` directly on `ℚ_[p]`. -/
lemma algebraicIndependent_rat_padic_of_cpAlg
    {p : ℕ} [Fact p.Prime] {ι : Type*} (v : ι → ℚ_[p])
    (h : AlgebraicIndependent (cpAlg p) (fun i => algebraMap ℚ_[p] ℂ_[p] (v i))) :
    AlgebraicIndependent ℚ v ∧ ∀ i, Transcendental ℚ (v i) ∧ v i ≠ 0 := by
  have hQ_cp : AlgebraicIndependent ℚ (fun i => algebraMap ℚ_[p] ℂ_[p] (v i)) :=
    h.restrictScalars (algebraMap ℚ (cpAlg p)).injective
  have hai_Q : AlgebraicIndependent ℚ v := by
    rw [algebraicIndependent_iff] at hQ_cp ⊢
    intro G hG
    apply hQ_cp G
    have heval :
        MvPolynomial.aeval (fun i => algebraMap ℚ_[p] ℂ_[p] (v i)) G =
          algebraMap ℚ_[p] ℂ_[p] (MvPolynomial.aeval v G) := by
      let φ : ℚ_[p] →ₐ[ℚ] ℂ_[p] := IsScalarTower.toAlgHom ℚ ℚ_[p] ℂ_[p]
      change MvPolynomial.aeval (fun i => φ (v i)) G = φ (MvPolynomial.aeval v G)
      exact (MvPolynomial.comp_aeval_apply v φ G).symm
    rw [heval, hG, map_zero]
  refine ⟨hai_Q, fun i => ?_⟩
  have htrans : Transcendental ℚ (v i) := by
    intro ⟨Q, hQ_ne, hQ_eval⟩
    let F : MvPolynomial ι ℚ := Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) Q
    have hF_eval : MvPolynomial.aeval v F = 0 := by
      dsimp [F]
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, hQ_eval]
    have hF0 : F = 0 := (algebraicIndependent_iff.mp hai_Q) F hF_eval
    have hback :
        MvPolynomial.aeval (fun _ : ι => (Polynomial.X : ℚ[X])) F = Q := by
      dsimp [F]
      have hcomp :
          (MvPolynomial.aeval (fun _ : ι => (Polynomial.X : ℚ[X]))).comp
            (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ)) =
          AlgHom.id ℚ ℚ[X] := by
        ext; simp
      exact DFunLike.congr_fun hcomp Q
    rw [hF0, map_zero] at hback
    exact hQ_ne hback.symm
  have hne : v i ≠ 0 := by
    intro hv0
    rw [hv0] at htrans
    exact htrans isAlgebraic_zero
  exact ⟨htrans, hne⟩

/-- **Master Algebraic Deduction of All Supersingular `p`-adic BSD Regulator Theorems (`0 sorry`)**:
Given joint `(cpAlg p)`-algebraic independence of the upper-triangular Bernardi height entries
`F_{ij}` (`i ≤ j`) and formal logarithms `q_i`, all four regulator conjectures follow
unconditionally over both `cpAlg p` (`ℚ̄ ⊂ ℂ_[p]`) and `ℚ` (natively in `ℚ_[p]`). -/
theorem supersingular_regulators_of_entry_independence
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hss : HasGoodSupersingularReductionAt W p)
    {r : ℕ} (hr : 1 ≤ r) (P : Fin r → W.toAffine.Point)
    (hai : AlgebraicIndependent (cpAlg p)
      (symAndVecEntries
        ((bernardiHeightMatrix W p P).map (algebraMap ℚ_[p] ℂ_[p]))
        (fun i => algebraMap ℚ_[p] ℂ_[p] (ellFormalLogVec W p P i)))) :
    AlgebraicIndependent (cpAlg p)
      ![algebraMap ℚ_[p] ℂ_[p] (bernardiRegulator W p P),
        algebraMap ℚ_[p] ℂ_[p] (strictPadicRegulator W p P)] ∧
    AlgebraicIndependent ℚ ![bernardiRegulator W p P, strictPadicRegulator W p P] ∧
    perrinRiouRegulator W p P ≠ 0 ∧
    Transcendental ℚ (bernardiRegulator W p P) ∧
    bernardiRegulator W p P ≠ 0 ∧
    Transcendental ℚ (strictPadicRegulator W p P) ∧
    strictPadicRegulator W p P ≠ 0 ∧
    ∀ (φ : Matrix (Fin 2) (Fin 2) ℚ_[p]),
      IsSupersingularCrystallineFrobenius W p φ →
        sprungTandemRegulator W p φ P ≠ 0 := by
  let ι := algebraMap ℚ_[p] ℂ_[p]
  let F := bernardiHeightMatrix W p P
  let q := ellFormalLogVec W p P
  have hF_symm : (F.map ι).IsSymm := (bernardiHeightMatrix_isSymm W p P).map ι
  have hpair_cp_raw :=
    algebraicIndependent_det_and_quadAdjugate hr hF_symm hai
  have hdet_map : (F.map ι).det = ι (bernardiRegulator W p P) :=
    (RingHom.map_det ι F).symm
  have hstr_map :
      (fun i => ι (q i)) ⬝ᵥ ((F.map ι).adjugate *ᵥ (fun i => ι (q i))) =
        ι (strictPadicRegulator W p P) := by
    unfold strictPadicRegulator
    have hadj : (F.map ι).adjugate = F.adjugate.map ι :=
      (RingHom.map_adjugate ι F).symm
    rw [hadj]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, map_sum, map_mul]
    rfl
  have hvec_eq :
      ![(F.map ι).det, (fun i => ι (q i)) ⬝ᵥ ((F.map ι).adjugate *ᵥ (fun i => ι (q i)))] =
        fun k : Fin 2 => ι (![bernardiRegulator W p P, strictPadicRegulator W p P] k) := by
    ext k; fin_cases k
    · exact hdet_map
    · exact hstr_map
  have hpair_cp :
      AlgebraicIndependent (cpAlg p)
        ![ι (bernardiRegulator W p P), ι (strictPadicRegulator W p P)] := by
    have : ![ι (bernardiRegulator W p P), ι (strictPadicRegulator W p P)] =
        ![(F.map ι).det, (fun i => ι (q i)) ⬝ᵥ ((F.map ι).adjugate *ᵥ (fun i => ι (q i)))] := by
      ext k; fin_cases k
      · exact hdet_map.symm
      · exact hstr_map.symm
    rw [this]
    exact hpair_cp_raw
  have hpair_cp_fn :
      AlgebraicIndependent (cpAlg p)
        (fun k : Fin 2 => ι (![bernardiRegulator W p P, strictPadicRegulator W p P] k)) := by
    convert hpair_cp using 1
    ext k; fin_cases k <;> rfl
  obtain ⟨hai_Q, hcomp⟩ :=
    algebraicIndependent_rat_padic_of_cpAlg
      ![bernardiRegulator W p P, strictPadicRegulator W p P] hpair_cp_fn
  have h0 := hcomp 0
  have h1 := hcomp 1
  simp only [Matrix.cons_val_zero] at h0
  simp only [Matrix.cons_val_one] at h1
  have hpr_ne : perrinRiouRegulator W p P ≠ 0 := by
    intro h0_pr
    exact h0.2 (by simpa [perrinRiouRegulator] using congrFun h0_pr 0)
  refine ⟨hpair_cp, hai_Q, hpr_ne, h0.1, h0.2, h1.1, h1.2, fun φ hφ => ?_⟩
  exact (sprungTandemRegulator_basis_and_ne_zero_iff W p hss hφ P).2.mpr hpr_ne

end PadicBsdRegulatorsAndEquivalences

end TruthMines.SupersingularPadicBsdRegulator

end
