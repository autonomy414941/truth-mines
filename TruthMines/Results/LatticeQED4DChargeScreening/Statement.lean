module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Non-Perturbative Charge Screening and Strong-Bare-Charge Photon Decoupling in 4D Wilson-Fermion Lattice QED

Formal statements for four-dimensional non-compact Wilson-fermion lattice Quantum Electrodynamics
on periodic four-tori `Λ = ∏_{μ=0}^3 (ℤ / L_μ ℤ)` (`L_μ ≥ 2`), advancing Martin Lüscher,
*Charge screening and an upper bound on the renormalized charge in lattice QED*,
Nucl. Phys. B **341** (1990), 341–357 (`DESY 90-005`), and Open Quantum Problems `OQP QF3`:

1. `Claim.unconditional_charge_screening_and_gauge_invariance`: For every 4D periodic torus
   (`∀ μ, 2 ≤ L μ`), every Dirac flavor count `Nf ≥ 1` (including single-flavor `Nf = 1` electron
   QED), every Wilson hopping parameter `0 < κ < 1 / 8` (all positive bare fermion masses
   `m₀ > 0`), every bare electric charge `e₀ > 0`, every bare covariant gauge-fixing parameter
   `ξ₀ > 0`, and every non-zero spatial lattice momentum (`0 < spatialMomentumSq L k`):
   - the Wilson-Dirac determinant is real and uniformly bounded below by `(1 - 8 * κ) ^ (4 * |Λ|)`,
     and the 4D non-compact lattice QED partition function is strictly positive;
   - the static electric-flux charge renormalization factor `chargeRenormZ3` is independent of the
     gauge-fixing parameter `ξ₀ > 0` and equals `1` in the free Maxwell theory (`κ = 0`);
   - strict non-perturbative charge screening `0 < chargeRenormZ3 L Nf κ e₀ ξ₀ k < 1` and
     `0 < runningEffectiveChargeSq L Nf κ e₀ ξ₀ k < e₀ ^ 2` hold unconditionally, removing
     Lüscher's infinite-volume existence, clustering, and zero-momentum photon-pole regularity
     assumptions.
2. `Claim.strong_bare_charge_photon_decoupling`: For every 4D periodic torus (`∀ μ, 2 ≤ L μ`),
   every `Nf ≥ 1`, every `0 < κ < 1 / 8`, and every `ξ₀ > 0`, as `e₀ → +∞` every plaquette
   field-strength two-point function converges super-exponentially (`O(exp(-e₀² / 16))`) to the
   free 4D Maxwell two-point function (proving Lüscher 1990 §4.3 Eq. (4.8) non-perturbatively
   beyond the formal hopping-parameter expansion), so `chargeRenormZ3 → 1` and
   `runningEffectiveChargeSq → +∞` for every non-zero spatial momentum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.LatticeQED4DChargeScreening

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Real non-compact `U(1)` gauge potential `A(x, μ) ∈ ℝ` on the 4D periodic torus `Site4D L`
(Lüscher 1990, Section 2.1). -/
abbrev NoncompactGaugeConfig (L : Fin 4 → ℕ) := Link4D L → ℝ

/-- Unit backward lattice shift `x - e_μ` in spacetime direction `μ ∈ Fin 4`. -/
def unshiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ - 1)

/-- Forward lattice difference `∂_μ f(x) = f(x + e_μ) - f(x)` (Lüscher 1990, Eq. (2.2)). -/
def fwdDiff {L : Fin 4 → ℕ} (μ : Fin 4) (f : Site4D L → ℝ) (x : Site4D L) : ℝ :=
  f (shiftSite x μ) - f x

/-- Backward lattice difference `∂_μ^* f(x) = f(x) - f(x - e_μ)` (Lüscher 1990, Section 2.1). -/
def bwdDiff {L : Fin 4 → ℕ} (μ : Fin 4) (f : Site4D L → ℝ) (x : Site4D L) : ℝ :=
  f x - f (unshiftSite x μ)

/-- Non-compact lattice electromagnetic field-strength tensor
`F_{μν}(x) = ∂_μ A_ν(x) - ∂_ν A_μ(x)` (Lüscher 1990, Eq. (2.1)). -/
def fieldStrength {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (μ ν : Fin 4) (x : Site4D L) : ℝ :=
  fwdDiff μ (fun y => A (y, ν)) x - fwdDiff ν (fun y => A (y, μ)) x

/-- Lattice divergence `∂_μ^* A_μ(x)` entering covariant gauge fixing (Lüscher 1990, Eq. (2.5)). -/
def gaugeDivergence {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (x : Site4D L) : ℝ :=
  ∑ μ : Fin 4, bwdDiff μ (fun y => A (y, μ)) x

/-- Non-compact 4D Maxwell gauge action `(1 / 4) ∑_{x, μ, ν} F_{μν}(x)²`
(Lüscher 1990, Eq. (2.4)). -/
def maxwellAction {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4, (fieldStrength A μ ν x) ^ 2

/-- Covariant gauge-fixing action `(ξ₀ / 2) ∑_x (∂_μ^* A_μ(x))²` (Lüscher 1990, Eq. (2.5)). -/
def gaugeFixingAction {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (ξ₀ : ℝ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (ξ₀ / 2 : ℝ) * ∑ x : Site4D L, (gaugeDivergence A x) ^ 2

/-- Fundamental torus zero-mode domain fixing the four harmonic constant modes modulo large
periodic `U(1)` gauge transformations `A_μ ↦ A_μ + 2π m_μ / (e₀ L_μ)` while leaving all non-zero
Fourier modes unrestricted on `ℝ`. -/
def zeroModeDomain (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (e₀ : ℝ) :
    Set (NoncompactGaugeConfig L) :=
  { A | ∀ μ : Fin 4,
      (∑ x : Site4D L, A (x, μ)) / (Fintype.card (Site4D L) : ℝ) ∈
        Set.Ico (0 : ℝ) (2 * Real.pi / (e₀ * (L μ : ℝ))) }

/-- Standard `4 × 4` Hermitian Euclidean Dirac matrices `γ_0, γ_1, γ_2, γ_3` satisfying
`γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν} I_4` and `γ_μ^† = γ_μ` (Lüscher 1990, Eq. (2.8)). -/
def euclideanGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![1, 0, 0, 0;
            0, 1, 0, 0;
            0, 0, -1, 0;
            0, 0, 0, -1]
  | 1 => !![0, 0, 0, 1;
            0, 0, 1, 0;
            0, 1, 0, 0;
            1, 0, 0, 0]
  | 2 => !![0, 0, 0, -Complex.I;
            0, 0, Complex.I, 0;
            0, -Complex.I, 0, 0;
            Complex.I, 0, 0, 0]
  | 3 => !![0, 0, 1, 0;
            0, 0, 0, -1;
            1, 0, 0, 0;
            0, -1, 0, 0]

/-- Antiperiodic temporal boundary sign (`-1` on temporal links wrapping from `x_0 = L_0 - 1` to
`0`, `+1` on all other links) required for fermionic reflection positivity on a finite torus. -/
def antiperiodicSign {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℂ :=
  if μ = 0 ∧ (x 0).val + 1 = L 0 then (-1 : ℂ) else (1 : ℂ)

/-- Compact `U(1)` parallel-transport link phase `U(x, μ) = exp(i e₀ A_μ(x))`
(Lüscher 1990, Eq. (2.9)). -/
def linkU1 (e₀ : ℝ) {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) : ℂ :=
  Complex.exp (((e₀ * A (x, μ) : ℝ) : ℂ) * Complex.I)

/-- Four-dimensional Wilson-Dirac fermion matrix `D_W(A)` on `Site4D L × Fin 4` with hopping
parameter `κ`, bare charge `e₀`, and antiperiodic temporal boundary conditions
(Lüscher 1990, Eq. (2.7)). -/
def wilsonDiracMatrix (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (κ e₀ : ℝ)
    (A : NoncompactGaugeConfig L) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  fun p q =>
    (if p = q then (1 : ℂ) else 0) -
    (κ : ℂ) * ∑ μ : Fin 4,
      ((if q.1 = shiftSite p.1 μ then
          antiperiodicSign p.1 μ * linkU1 e₀ A p.1 μ *
            ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) p.2 q.2
        else 0) +
       (if p.1 = shiftSite q.1 μ then
          antiperiodicSign q.1 μ * star (linkU1 e₀ A q.1 μ) *
            ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) p.2 q.2
        else 0))

/-- Effective real Boltzmann density `exp(-(S_G + S_GF)) * Re(det D_W(A)^{Nf})` after integrating
out `Nf` degenerate four-component Wilson-Dirac fermion flavors. -/
def qedBoltzmannWeight (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  Real.exp (-(maxwellAction A + gaugeFixingAction ξ₀ A)) *
    (((wilsonDiracMatrix L κ e₀ A).det ^ Nf).re)

/-- Partition function of 4D non-compact Wilson-fermion lattice QED on `Site4D L`. -/
def qedPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (κ e₀ ξ₀ : ℝ) : ℝ :=
  ∫ A in zeroModeDomain L e₀, qedBoltzmannWeight L Nf κ e₀ ξ₀ A

/-- Normalized Euclidean expectation `<O>` in 4D non-compact Wilson-fermion lattice QED. -/
def qedExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  (∫ A in zeroModeDomain L e₀, qedBoltzmannWeight L Nf κ e₀ ξ₀ A * O A) /
    qedPartitionFunction L Nf κ e₀ ξ₀

/-- Free 4D non-compact Maxwell expectation (`Nf = 0, κ = 0`). -/
def freeMaxwellExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  qedExpectation L 0 0 1 1 O

/-- Spatial Fourier character `exp(-2π i ∑_{j=1}^3 k_j x_j / L_j)` at `k_0 = 0`. -/
def spatialPhase {L : Fin 4 → ℕ} (k : Fin 3 → ℤ) (x : Site4D L) : ℂ :=
  Complex.exp
    (-((2 * Real.pi * ∑ j : Fin 3, ((k j : ℝ) * ((x j.succ).val : ℝ)) / (L j.succ : ℝ) : ℝ) : ℂ) *
      Complex.I)

/-- Squared lattice spatial momentum `k̂² = ∑_{j=1}^3 4 sin²(π k_j / L_j)` (Lüscher 1990, Eq. (3.5)). -/
def spatialMomentumSq (L : Fin 4 → ℕ) (k : Fin 3 → ℤ) : ℝ :=
  ∑ j : Fin 3, 4 * (Real.sin (Real.pi * (k j : ℝ) / (L j.succ : ℝ))) ^ 2

/-- Gauge-invariant static electric-field Fourier intensity
`|Λ|⁻¹ ∑_{j=1}^3 |∑_x F_{0,j}(x) e^{-i k·x}|²` normalized to `1` in the free Maxwell theory. -/
def electricFourierModeSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (k : Fin 3 → ℤ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / (Fintype.card (Site4D L) : ℝ)) *
    ∑ j : Fin 3,
      ‖∑ x : Site4D L, ((fieldStrength A 0 j.succ x : ℝ) : ℂ) * spatialPhase k x‖ ^ 2

/-- Finite-volume, finite-momentum charge renormalization factor `Z_3(L, Nf, κ, e₀, ξ₀; k)`
(reducing to Lüscher 1990 Eq. (3.12) `lim_{k → 0} k̂² D_{00}(0, k)` in infinite volume). -/
def chargeRenormZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) : ℝ :=
  qedExpectation L Nf κ e₀ ξ₀ (electricFourierModeSq k)

/-- Running effective squared electric charge `e_eff²(k) = e₀² Z_3(k)` (Lüscher 1990, Eq. (1.1)). -/
def runningEffectiveChargeSq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) : ℝ :=
  e₀ ^ 2 * chargeRenormZ3 L Nf κ e₀ ξ₀ k

/-- Unconditional all-coupling non-perturbative charge screening, partition-function positivity,
and gauge-parameter independence for 4D non-compact Wilson-fermion lattice QED across every
periodic 4D torus (`∀ μ, 2 ≤ L μ`), flavor count `Nf ≥ 1`, positive-bare-mass hopping parameter
`0 < κ < 1 / 8`, bare charge `e₀ > 0`, gauge parameter `ξ₀ > 0`, and non-zero spatial momentum. -/
def Claim.unconditional_charge_screening_and_gauge_invariance : Prop :=
  ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    (∀ μ : Fin 4, 2 ≤ L μ) →
    ∀ (Nf : ℕ), 1 ≤ Nf →
    ∀ (κ : ℝ), 0 < κ → κ < (1 / 8 : ℝ) →
    ∀ (e₀ : ℝ), 0 < e₀ →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ →
    (∀ A : NoncompactGaugeConfig L,
      ((wilsonDiracMatrix L κ e₀ A).det).im = 0 ∧
      (1 - 8 * κ) ^ (4 * Fintype.card (Site4D L)) ≤ ((wilsonDiracMatrix L κ e₀ A).det).re) ∧
    0 < qedPartitionFunction L Nf κ e₀ ξ₀ ∧
    ∀ (k : Fin 3 → ℤ), 0 < spatialMomentumSq L k →
      chargeRenormZ3 L Nf 0 e₀ ξ₀ k = 1 ∧
      chargeRenormZ3 L Nf κ e₀ ξ₀ k = chargeRenormZ3 L Nf κ e₀ 1 k ∧
      0 < chargeRenormZ3 L Nf κ e₀ ξ₀ k ∧
      chargeRenormZ3 L Nf κ e₀ ξ₀ k < 1 ∧
      0 < runningEffectiveChargeSq L Nf κ e₀ ξ₀ k ∧
      runningEffectiveChargeSq L Nf κ e₀ ξ₀ k < e₀ ^ 2

/-- Non-perturbative strong-bare-charge (`e₀ → +∞`) photon decoupling and running effective-charge
divergence in 4D non-compact Wilson-fermion lattice QED, establishing Lüscher (1990) Section 4.3
Eq. (4.8) with super-exponential Gaussian rate `O(exp(-e₀² / 16))` beyond the formal
hopping-parameter expansion. -/
def Claim.strong_bare_charge_photon_decoupling : Prop :=
  ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    (∀ μ : Fin 4, 2 ≤ L μ) →
    ∀ (Nf : ℕ), 1 ≤ Nf →
    ∀ (κ : ℝ), 0 < κ → κ < (1 / 8 : ℝ) →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ →
    (∀ (x y : Site4D L) (μ ν ρ σ : Fin 4),
      ∃ C : ℝ, 0 < C ∧ ∀ (e₀ : ℝ), 1 ≤ e₀ →
        |qedExpectation L Nf κ e₀ ξ₀ (fun A => fieldStrength A μ ν x * fieldStrength A ρ σ y) -
          freeMaxwellExpectation L (fun A => fieldStrength A μ ν x * fieldStrength A ρ σ y)| ≤
          C * Real.exp (-(e₀ ^ 2) / 16)) ∧
    ∀ (k : Fin 3 → ℤ), 0 < spatialMomentumSq L k →
      Tendsto (fun e₀ : ℝ => chargeRenormZ3 L Nf κ e₀ ξ₀ k) atTop (𝓝 1) ∧
      Tendsto (fun e₀ : ℝ => runningEffectiveChargeSq L Nf κ e₀ ξ₀ k) atTop atTop

end TruthMines.Results.LatticeQED4DChargeScreening
