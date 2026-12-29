module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Assumption-Free All-Coupling Chiral-Critical Hankel Reflection Positivity, Universal Charge Screening, and Infinite-Volume Källén–Lehmann Spectral Representation in 4D Lattice QED

Formal statements for four-dimensional non-compact Abelian lattice Quantum Electrodynamics across
the **unrestricted** chiral-critical bare parameter domains of both canonical fermion regularizations
— `2 Nf`-flavor Wilson-Dirac QED for all `(κ, e₀) ∈ ℝ × (0, ∞)` (including the entire chiral
critical curve `κ = κ_c(e₀) ∈ [1 / 8, 1 / 4]`, above the single-step positive transfer-matrix
threshold `|κ| < 1 / 6` of Lüscher 1977) and `Nf`-species Kogut–Susskind staggered QED for all
`(m₀, e₀) ∈ [0, ∞) × (0, ∞)` (explicitly including the exact massless chiral limit `m₀ = 0` and
single species `Nf = 1`) — advancing Open Quantum Problems `OQP QF3` and removing the three unproved
infinite-volume, clustering, and zero-momentum photon-pole remainder hypotheses of Martin Lüscher,
*Charge screening and an upper bound on the renormalized charge in lattice QED*,
Nucl. Phys. B **341** (1990), 341–357 (`DESY 90-005`, Sections 2–3, Eqs. (2.19)–(2.22) and
(3.11)–(3.21)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.AllCouplingChiralCriticalQED4DScreening

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Real non-compact `U(1)` gauge potential `A(x, μ) ∈ ℝ` on the 4D periodic torus `Site4D L`
(Lüscher 1990, Section 2.1). -/
abbrev NoncompactGaugeConfig (L : Fin 4 → ℕ) := Link4D L → ℝ

/-- Three-dimensional spatial slice volume `|Λ_sp| = L_1 L_2 L_3`. -/
def spatialVolume (L : Fin 4 → ℕ) : ℕ :=
  ∏ j : Fin 3, L j.succ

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

/-- Antiperiodic temporal boundary sign (`-1` on temporal links wrapping from `x_0 = L_0 - 1` to
`0`, `+1` on all other links) required for fermionic reflection positivity on a finite torus. -/
def antiperiodicSign {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℂ :=
  if μ = 0 ∧ (x 0).val + 1 = L 0 then (-1 : ℂ) else (1 : ℂ)

/-- Compact `U(1)` parallel-transport link phase `U(x, μ) = exp(i e₀ A_μ(x))`
(Lüscher 1990, Eq. (2.9)). -/
def linkU1 (e₀ : ℝ) {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) : ℂ :=
  Complex.exp (((e₀ * A (x, μ) : ℝ) : ℂ) * Complex.I)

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

/-- Four-dimensional Wilson-Dirac fermion matrix `D_W(A)` on `Site4D L × Fin 4` with arbitrary real
hopping parameter `κ ∈ ℝ`, bare charge `e₀`, and antiperiodic temporal boundary conditions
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

/-- Effective real Boltzmann density `exp(-(S_G + S_GF)) * Re(det D_W(A)^{n_f})` of `n_f`-flavor
non-compact Wilson-fermion lattice QED (Lüscher 1990, Eq. (2.4)). For even `n_f = 2 * Nf`,
`γ_5`-Hermiticity implies `(det D_W(A)).im = 0` and `(det D_W(A)^{2 Nf}).re ≥ 0` for all `κ ∈ ℝ`. -/
def wilsonBoltzmannWeight (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  Real.exp (-(maxwellAction A + gaugeFixingAction ξ₀ A)) *
    (((wilsonDiracMatrix L κ e₀ A).det ^ nf).re)

/-- Partition function of `n_f`-flavor non-compact Wilson-fermion lattice QED on `Site4D L`. -/
def wilsonPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ) : ℝ :=
  ∫ A in zeroModeDomain L e₀, wilsonBoltzmannWeight L nf κ e₀ ξ₀ A

/-- Normalized Euclidean expectation `<O>` in `n_f`-flavor non-compact Wilson lattice QED. -/
def wilsonExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  (∫ A in zeroModeDomain L e₀, wilsonBoltzmannWeight L nf κ e₀ ξ₀ A * O A) /
    wilsonPartitionFunction L nf κ e₀ ξ₀

/-- Kogut–Susskind staggered Dirac sign `η_μ(x) = (-1)^{∑_{ν < μ} x_ν}`
(Salmhofer–Seiler 1991, Section 2; Schierholz `DESY 90-118`, Section 2, Eq. (2.2)). -/
def staggeredEta {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℝ :=
  (-1 : ℝ) ^ (∑ ν ∈ Finset.univ.filter (· < μ), (x ν).val)

/-- Four-dimensional Kogut–Susskind staggered fermion matrix `D_stag(A) + m₀ I` on `Site4D L` with
bare fermion mass `m₀ ≥ 0` (including the exact massless chiral limit `m₀ = 0`), bare charge `e₀`,
and antiperiodic temporal / periodic spatial boundary conditions (Salmhofer–Seiler 1991, Section 2;
Schierholz `DESY 90-118`, Section 2, Eqs. (2.2)–(2.3)). -/
def staggeredDiracMatrix (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (m₀ e₀ : ℝ)
    (A : NoncompactGaugeConfig L) :
    Matrix (Site4D L) (Site4D L) ℂ :=
  fun x y =>
    (if x = y then (m₀ : ℂ) else 0) +
    ((1 / 2 : ℝ) : ℂ) * ∑ μ : Fin 4, ((staggeredEta x μ : ℝ) : ℂ) *
      ((if y = shiftSite x μ then
          antiperiodicSign x μ * linkU1 e₀ A x μ
        else 0) -
       (if x = shiftSite y μ then
          antiperiodicSign y μ * star (linkU1 e₀ A y μ)
        else 0))

/-- Effective real Boltzmann density `exp(-(S_G + S_GF)) * Re(det(D_stag(A) + m₀ I)^{Nf})` of
`Nf`-species non-compact staggered lattice QED. On any even-cardinality 4-torus, skew-Hermiticity
of `D_stag(A)` implies `det(D_stag(A) + m₀ I) ∈ [0, ∞)` for every `m₀ ≥ 0` (including `m₀ = 0`). -/
def staggeredBoltzmannWeight (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  Real.exp (-(maxwellAction A + gaugeFixingAction ξ₀ A)) *
    (((staggeredDiracMatrix L m₀ e₀ A).det ^ Nf).re)

/-- Partition function of `Nf`-species non-compact staggered lattice QED on `Site4D L`. -/
def staggeredPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ) : ℝ :=
  ∫ A in zeroModeDomain L e₀, staggeredBoltzmannWeight L Nf m₀ e₀ ξ₀ A

/-- Normalized Euclidean expectation `<O>` in `Nf`-species non-compact staggered lattice QED. -/
def staggeredExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  (∫ A in zeroModeDomain L e₀, staggeredBoltzmannWeight L Nf m₀ e₀ ξ₀ A * O A) /
    staggeredPartitionFunction L Nf m₀ e₀ ξ₀

/-- Spatial Fourier character `exp(-2π i ∑_{j=1}^3 k_j x_j / L_j)` at `k_0 = 0`. -/
def spatialPhase {L : Fin 4 → ℕ} (k : Fin 3 → ℤ) (x : Site4D L) : ℂ :=
  Complex.exp
    (-((2 * Real.pi * ∑ j : Fin 3, ((k j : ℝ) * ((x j.succ).val : ℝ)) / (L j.succ : ℝ) : ℝ) : ℂ) *
      Complex.I)

/-- Squared lattice spatial momentum `k̂² = ∑_{j=1}^3 4 sin²(π k_j / L_j)`. -/
def spatialMomentumSq (L : Fin 4 → ℕ) (k : Fin 3 → ℤ) : ℝ :=
  ∑ j : Fin 3, 4 * (Real.sin (Real.pi * (k j : ℝ) / (L j.succ : ℝ))) ^ 2

/-- Lattice Gauss-law spatial electric divergence `(div_sp E)(x) = ∑_{j=1}^3 ∂_j^* F_{0j}(x)`. -/
def spatialElectricDiv {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (x : Site4D L) : ℝ :=
  ∑ j : Fin 3, bwdDiff j.succ (fun y => fieldStrength A 0 j.succ y) x

/-- Gauge-invariant normalized longitudinal-electric / Gauss-law spatial Fourier mode on Euclidean
time slice `t ∈ Fin (L 0)`, normalized to unit free-Maxwell variance for every `0 < k̂²` (uniformly
across both Nyquist and non-Nyquist spatial momenta). -/
def gaussElectricSliceMode {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (k : Fin 3 → ℤ)
    (t : Fin (L 0)) (A : NoncompactGaugeConfig L) : ℂ :=
  ((1 / Real.sqrt (spatialMomentumSq L k * (spatialVolume L : ℝ)) : ℝ) : ℂ) *
    ∑ x ∈ Finset.univ.filter (fun x : Site4D L => x 0 = t),
      ((spatialElectricDiv A x : ℝ) : ℂ) * spatialPhase k x

/-- Time-translation-averaged longitudinal-electric slice product at Euclidean temporal separation
`τ ∈ ℕ` (modulo `L 0`). -/
def electricSlicePair {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (k : Fin 3 → ℤ) (τ : ℕ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / (L 0 : ℝ)) *
    ∑ t : Fin (L 0),
      (star (gaussElectricSliceMode k t A) *
        gaussElectricSliceMode k (t + Fin.ofNat (L 0) τ) A).re

/-- Gauge-invariant static (`p₀ = 0`) electric-field Fourier intensity
`(1 / |Λ|) ∑_{j=1}^3 |F̂_{0j}(0, k)|²`, equal pointwise to
`(1 / L_0) ‖∑_t gaussElectricSliceMode k t A‖²` whenever `0 < k̂²`. -/
def electricFourierModeSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (k : Fin 3 → ℤ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / (Fintype.card (Site4D L) : ℝ)) *
    ∑ j : Fin 3,
      ‖∑ x : Site4D L, ((fieldStrength A 0 j.succ x : ℝ) : ℂ) * spatialPhase k x‖ ^ 2

/-- Gauge-invariant temporal-Nyquist (`p₀ = π`) longitudinal-electric Fourier intensity on an
even-time torus. -/
def nyquistElectricFourierModeSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (k : Fin 3 → ℤ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / (L 0 : ℝ)) *
    ‖∑ t : Fin (L 0), ((-1 : ℂ) ^ t.val) * gaussElectricSliceMode k t A‖ ^ 2

/-- Temporal longitudinal-electric two-point correlator `G_E(τ)` in `n_f`-flavor Wilson lattice QED. -/
def wilsonElectricCorrelator (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) (τ : ℕ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ (electricSlicePair k τ)

/-- Static (`p₀ = 0`) electric-flux renormalization factor `Z_3 = k̂² D_{00}^{(L)}(0, k)` in
`n_f`-flavor Wilson lattice QED (Lüscher 1990, Section 3, Eqs. (3.11)–(3.12)). -/
def wilsonChargeRenormZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ (electricFourierModeSq k)

/-- Temporal-Nyquist (`p₀ = π`) longitudinal-electric response `Z_3^{(π)}` in `n_f`-flavor Wilson
lattice QED. -/
def wilsonNyquistChargeRenormZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ (nyquistElectricFourierModeSq k)

/-- Temporal longitudinal-electric two-point correlator `G_E^stag(τ)` in `Nf`-species staggered
lattice QED. -/
def staggeredElectricCorrelator (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) (τ : ℕ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ (electricSlicePair k τ)

/-- Static (`p₀ = 0`) electric-flux renormalization factor `Z_3^stag` in `Nf`-species staggered
lattice QED. -/
def staggeredChargeRenormZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ (electricFourierModeSq k)

/-- Temporal-Nyquist (`p₀ = π`) longitudinal-electric response `Z_3^{stag,(π)}` in `Nf`-species
staggered lattice QED. -/
def staggeredNyquistChargeRenormZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ (nyquistElectricFourierModeSq k)

/-- Infinite-time Matsubara running longitudinal-electric renormalization function
`Z_3^∞(p₀) = G_inf(0) + 2 ∑_{m=0}^∞ cos(p₀ (m + 1)) G_inf(m + 1)` at temporal frequency `p₀ ∈ ℝ`. -/
def infiniteVolumeMatsubaraZ3 (G_inf : ℕ → ℝ) (p₀ : ℝ) : ℝ :=
  G_inf 0 + 2 * ∑' m : ℕ, Real.cos (p₀ * ((m + 1 : ℕ) : ℝ)) * G_inf (m + 1)

/-- Discrete-time Källén–Lehmann / Poisson charge-screening kernel
`(1 - λ²) / (1 - 2 λ cos p₀ + λ²)` on `λ ∈ (-1, 1)` at Matsubara frequency `p₀ ∈ ℝ`. -/
def poissonScreeningKernel (p₀ lam : ℝ) : ℝ :=
  (1 - lam ^ 2) / (1 - 2 * lam * Real.cos p₀ + lam ^ 2)

/-- Subsequential infinite-time / thermodynamic Källén–Lehmann spectral representation, uniform
`ℓ¹` temporal summability, universal Matsubara charge screening `Z_3^∞(p₀) ≤ 1`, and folded UV-IR
running-charge monotonicity on `[0, π / 2]` for a sequence of finite-torus temporal electric
correlators `G_seq n τ`. Every Bochner integral is paired with its explicit `Integrable`
certificate to preclude junk-zero degeneracy. -/
def IsInfiniteVolumeElectricSpectralLimit (G_seq : ℕ → ℕ → ℝ) : Prop :=
  ∃ (φ : ℕ → ℕ) (G_inf : ℕ → ℝ) (μ : Measure ℝ),
    StrictMono φ ∧
    μ (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 ∧
    μ Set.univ ≤ 1 ∧
    (∀ τ : ℕ, Tendsto (fun n => G_seq (φ n) τ) atTop (𝓝 (G_inf τ))) ∧
    (∀ τ : ℕ,
      Integrable (fun lam : ℝ => lam ^ τ) μ ∧
      G_inf τ = (if τ = 0 then 1 else 0) - ∫ lam : ℝ, lam ^ τ ∂μ) ∧
    Integrable (fun lam : ℝ => (1 + |lam|) / (1 - |lam|)) μ ∧
    (∫ lam : ℝ, ((1 + |lam|) / (1 - |lam|)) ∂μ) ≤ 2 ∧
    Integrable (fun lam : ℝ => 1 / (1 - lam ^ 2)) μ ∧
    (∫ lam : ℝ, (1 / (1 - lam ^ 2)) ∂μ) ≤ 1 ∧
    Integrable (fun lam : ℝ => (1 + lam) / (1 - lam)) μ ∧
    (∫ lam : ℝ, ((1 + lam) / (1 - lam)) ∂μ) ≤ 1 ∧
    Integrable (fun lam : ℝ => (1 - lam) / (1 + lam)) μ ∧
    (∫ lam : ℝ, ((1 - lam) / (1 + lam)) ∂μ) ≤ 1 ∧
    Summable (fun m : ℕ => |G_inf (m + 1)|) ∧
    (∑' m : ℕ, |G_inf (m + 1)|) ≤ 2 ∧
    (∀ p₀ : ℝ,
      Integrable (poissonScreeningKernel p₀) μ ∧
      infiniteVolumeMatsubaraZ3 G_inf p₀ =
        1 - ∫ lam : ℝ, poissonScreeningKernel p₀ lam ∂μ ∧
      infiniteVolumeMatsubaraZ3 G_inf p₀ ≤ 1) ∧
    0 ≤ infiniteVolumeMatsubaraZ3 G_inf 0 ∧
    0 ≤ infiniteVolumeMatsubaraZ3 G_inf Real.pi ∧
    0 ≤ infiniteVolumeMatsubaraZ3 G_inf (Real.pi / 2) ∧
    (∀ p₀ q₀ : ℝ, 0 ≤ p₀ → p₀ ≤ q₀ → q₀ ≤ Real.pi / 2 →
      (infiniteVolumeMatsubaraZ3 G_inf 0 + infiniteVolumeMatsubaraZ3 G_inf Real.pi) / 2 ≤
        (infiniteVolumeMatsubaraZ3 G_inf p₀ +
          infiniteVolumeMatsubaraZ3 G_inf (Real.pi - p₀)) / 2 ∧
      (infiniteVolumeMatsubaraZ3 G_inf p₀ +
        infiniteVolumeMatsubaraZ3 G_inf (Real.pi - p₀)) / 2 ≤
        (infiniteVolumeMatsubaraZ3 G_inf q₀ +
          infiniteVolumeMatsubaraZ3 G_inf (Real.pi - q₀)) / 2 ∧
      (infiniteVolumeMatsubaraZ3 G_inf q₀ +
        infiniteVolumeMatsubaraZ3 G_inf (Real.pi - q₀)) / 2 ≤
        infiniteVolumeMatsubaraZ3 G_inf (Real.pi / 2))

/-- Assumption-free all-coupling (`∀ e₀ > 0`) and all-hopping (`∀ κ ∈ ℝ`, covering the entire
chiral critical curve `κ = κ_c(e₀) ∈ [1/8, 1/4]` and supercritical regime) Hankel reflection
positivity, universal static and Nyquist charge screening, uniform `ℓ¹` temporal screening bound,
and infinite-volume Källén–Lehmann spectral representation for `2 Nf`-flavor 4D non-compact Wilson
lattice QED (removing all infinite-volume, clustering, and photon-pole remainder hypotheses of
Lüscher 1990). -/
def Claim.wilson_all_coupling_chiral_critical_hankel_and_spectral_screening : Prop :=
  (∀ (K : ℕ), 1 ≤ K →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      L 0 = 4 * K →
      (∀ j : Fin 3, 2 ≤ L j.succ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (κ e₀ ξ₀ : ℝ), 0 < e₀ → 0 < ξ₀ →
      ∀ (k : Fin 3 → ℤ), 0 < spatialMomentumSq L k →
        0 < wilsonPartitionFunction L (2 * Nf) κ e₀ ξ₀ ∧
        (∀ ξ₁ : ℝ, 0 < ξ₁ → ∀ τ : ℕ,
          wilsonElectricCorrelator L (2 * Nf) κ e₀ ξ₀ k τ =
            wilsonElectricCorrelator L (2 * Nf) κ e₀ ξ₁ k τ) ∧
        (∀ c : Fin (2 * K) → ℝ,
          0 ≤ ∑ s : Fin (2 * K), ∑ t : Fin (2 * K),
            c s * c t *
              ((if s.val + t.val = 0 then (1 : ℝ) else 0) -
                wilsonElectricCorrelator L (2 * Nf) κ e₀ ξ₀ k (s.val + t.val))) ∧
        0 < wilsonChargeRenormZ3 L (2 * Nf) κ e₀ ξ₀ k ∧
        wilsonChargeRenormZ3 L (2 * Nf) κ e₀ ξ₀ k ≤ 1 ∧
        0 < wilsonNyquistChargeRenormZ3 L (2 * Nf) κ e₀ ξ₀ k ∧
        wilsonNyquistChargeRenormZ3 L (2 * Nf) κ e₀ ξ₀ k ≤ 1 ∧
        (1 - wilsonElectricCorrelator L (2 * Nf) κ e₀ ξ₀ k 0) +
          (∑ m ∈ Finset.Ico 1 (2 * K),
            (-wilsonElectricCorrelator L (2 * Nf) κ e₀ ξ₀ k (2 * m))) < 1 ∧
        (∑ τ ∈ Finset.Ico 1 (4 * K),
          |wilsonElectricCorrelator L (2 * Nf) κ e₀ ξ₀ k τ|) < 2) ∧
  (∀ (Nf : ℕ), 1 ≤ Nf →
    ∀ (K : ℕ → ℕ) (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)],
      Tendsto K atTop atTop →
      (∀ n : ℕ, 1 ≤ K n ∧ L n 0 = 4 * K n ∧ ∀ j : Fin 3, 2 ≤ L n j.succ) →
      ∀ (κ e₀ ξ₀ : ℕ → ℝ) (k : ℕ → Fin 3 → ℤ),
        (∀ n : ℕ, 0 < e₀ n ∧ 0 < ξ₀ n ∧ 0 < spatialMomentumSq (L n) (k n)) →
        IsInfiniteVolumeElectricSpectralLimit
          (fun n τ => wilsonElectricCorrelator (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n) (k n) τ))

/-- Assumption-free all-coupling (`∀ e₀ > 0`) and all-nonnegative-mass (`∀ m₀ ≥ 0`, explicitly
including the exact massless chiral limit `m₀ = 0` and single staggered species `Nf = 1`) Hankel
reflection positivity, universal static and Nyquist charge screening, uniform `ℓ¹` temporal
screening bound, and infinite-volume Källén–Lehmann spectral representation for `Nf`-species 4D
non-compact Kogut–Susskind staggered lattice QED. -/
def Claim.staggered_chiral_limit_and_all_mass_hankel_and_spectral_screening : Prop :=
  (∀ (K : ℕ), 1 ≤ K →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      L 0 = 4 * K →
      (∀ j : Fin 3, 2 ≤ L j.succ ∧ Even (L j.succ)) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (m₀ e₀ ξ₀ : ℝ), 0 ≤ m₀ → 0 < e₀ → 0 < ξ₀ →
      ∀ (k : Fin 3 → ℤ), 0 < spatialMomentumSq L k →
        0 < staggeredPartitionFunction L Nf m₀ e₀ ξ₀ ∧
        (∀ ξ₁ : ℝ, 0 < ξ₁ → ∀ τ : ℕ,
          staggeredElectricCorrelator L Nf m₀ e₀ ξ₀ k τ =
            staggeredElectricCorrelator L Nf m₀ e₀ ξ₁ k τ) ∧
        (∀ c : Fin (2 * K) → ℝ,
          0 ≤ ∑ s : Fin (2 * K), ∑ t : Fin (2 * K),
            c s * c t *
              ((if s.val + t.val = 0 then (1 : ℝ) else 0) -
                staggeredElectricCorrelator L Nf m₀ e₀ ξ₀ k (s.val + t.val))) ∧
        0 < staggeredChargeRenormZ3 L Nf m₀ e₀ ξ₀ k ∧
        staggeredChargeRenormZ3 L Nf m₀ e₀ ξ₀ k ≤ 1 ∧
        0 < staggeredNyquistChargeRenormZ3 L Nf m₀ e₀ ξ₀ k ∧
        staggeredNyquistChargeRenormZ3 L Nf m₀ e₀ ξ₀ k ≤ 1 ∧
        (1 - staggeredElectricCorrelator L Nf m₀ e₀ ξ₀ k 0) +
          (∑ m ∈ Finset.Ico 1 (2 * K),
            (-staggeredElectricCorrelator L Nf m₀ e₀ ξ₀ k (2 * m))) < 1 ∧
        (∑ τ ∈ Finset.Ico 1 (4 * K),
          |staggeredElectricCorrelator L Nf m₀ e₀ ξ₀ k τ|) < 2) ∧
  (∀ (Nf : ℕ), 1 ≤ Nf →
    ∀ (K : ℕ → ℕ) (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)],
      Tendsto K atTop atTop →
      (∀ n : ℕ, 1 ≤ K n ∧ L n 0 = 4 * K n ∧
        ∀ j : Fin 3, 2 ≤ L n j.succ ∧ Even (L n j.succ)) →
      ∀ (m₀ e₀ ξ₀ : ℕ → ℝ) (k : ℕ → Fin 3 → ℤ),
        (∀ n : ℕ, 0 ≤ m₀ n ∧ 0 < e₀ n ∧ 0 < ξ₀ n ∧ 0 < spatialMomentumSq (L n) (k n)) →
        IsInfiniteVolumeElectricSpectralLimit
          (fun n τ => staggeredElectricCorrelator (L n) Nf (m₀ n) (e₀ n) (ξ₀ n) (k n) τ))

end TruthMines.Results.AllCouplingChiralCriticalQED4DScreening
