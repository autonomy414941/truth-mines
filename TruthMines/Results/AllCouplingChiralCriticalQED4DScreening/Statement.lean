module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Assumption-Free All-Axis Chiral-Critical Hankel Reflection Positivity, Electric and Diamagnetic Flux Screening, and Subsequential Källén–Lehmann Spectral Representation in 4D Lattice QED

Formal statements for four-dimensional non-compact Abelian lattice Quantum Electrodynamics on
finite periodic four-tori `Site4D L` across the **unrestricted** chiral-critical bare parameter
domains of both canonical fermion regularizations — `2 Nf`-flavor Wilson-Dirac QED for all
`(κ, e₀) ∈ ℝ × (0, ∞)` (including the entire chiral critical curve `κ = κ_c(e₀) ∈ [1 / 8, 1 / 4]`)
and `Nf`-species Kogut–Susskind staggered QED for all `(m₀, e₀) ∈ [0, ∞) × (0, ∞)` (explicitly
including the exact massless chiral limit `m₀ = 0` and single species `Nf = 1`) — advancing
Martin Lüscher, *Charge screening and an upper bound on the renormalized charge in lattice QED*,
Nucl. Phys. B **341** (1990), 341–357 (`DESY 90-005`, Sections 2–3, Eqs. (2.19), (3.9)–(3.21), and
p. 348), K. Osterwalder and E. Seiler, Ann. Phys. **110** (1978), 440–471, P. Menotti and
A. Pelissetto, Commun. Math. Phys. **113** (1987), 369–373, and Open Quantum Problems `OQP QF3`:

1. **All-axis finite-torus Hankel reflection positivity, electric charge screening, and anisotropic
   finite-temperature magnetic diamagnetism (`α ∈ Fin 4` with `L α = 4 * K`):** Removing Lüscher's
   infinite-volume measure, `<∂^* A(x) O>` clustering, and p. 348 compact-radius-`N` zero-mode
   approximation hypotheses directly on `zeroModeDomain L e₀`—and transferring temporal fermion
   antiperiodicity to any spacetime axis `α ∈ Fin 4` via half-period harmonic zero-mode shifts even
   on anisotropic or odd-time tori where `O(4)` rotation symmetry is broken—every axis `α` with
   `L α = 4 * K` (`K ≥ 1`) has a positive-semidefinite `2K × 2K` Hankel flux-screening matrix
   `H_{s,t} = δ_{s+t, 0} - G_α(s + t)`, strict positivity and universal static (`p_α = 0`) and
   Nyquist (`p_α = π`) screening `0 < Z_3^{(α)} ≤ 1` and `0 < Z_3^{(α,π)} ≤ 1` (covering both
   longitudinal electric charge screening at `α = 0` and static spatial magnetic diamagnetic
   susceptibility at `α ∈ {1, 2, 3}`, `k_0 = 0` at every finite temperature), and uniform `ℓ¹`
   decay `∑_{τ=1}^{4K-1} |G_α(τ)| < 2`.
2. **Subsequential infinite-axis Källén–Lehmann spectral representation, Fatou mass-escape bounds,
   and folded running-charge monotonicity (`K_n → ∞`):** Every sequence of finite-torus axis-`α`
   flux correlators along `L_α^{(n)} = 4 K_n → ∞` admits a pointwise convergent subsequence `G_inf`
   represented by a finite positive Borel spectral measure `μ` on `(-1, 1)` with certified
   Bochner-integrable `(1 + |λ|) / (1 - |λ|)` envelope, tight one-sided `ℓ¹` sum
   `∑_{m=0}^∞ |G_inf(m + 1)| ≤ 1`, explicit Fatou upper bounds `limsup_n Z_3^{(α, φ_n)} ≤
   Z_3^∞(0) ≤ 1` and `limsup_n Z_3^{(α,π, φ_n)} ≤ Z_3^∞(π) ≤ 1` (accounting transparently for any
   spectral mass escaping to `λ → ±1` rather than claiming Lüscher's zero-momentum residue
   `R_{μν}(0) = 0`), convex-envelope positivity `0 ≤ ((1 + cos p)/2) Z_3^∞(0) +
   ((1 - cos p)/2) Z_3^∞(π) ≤ Z_3^∞(p) ≤ 1` for **all** `p ∈ ℝ`, and folded UV-IR monotonicity on
   `[0, π / 2]`.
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

/-- Three-dimensional hyperplane volume `∏_{ν ≠ α} L_ν` transverse to spacetime axis `α ∈ Fin 4`. -/
def axisTransverseVolume (L : Fin 4 → ℕ) (α : Fin 4) : ℕ :=
  ∏ ν ∈ Finset.univ.filter (· ≠ α), L ν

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

/-- Standard antiperiodic temporal fermion boundary sign (`-1` on temporal links wrapping from
`x_0 = L_0 - 1` to `0`, `+1` on all other links; Lüscher 1990, Section 2.1; Schierholz
`DESY 90-118`, `https://www-library.desy.de/preparch/desy/scan/1990/desy90-118.kek.pdf`,
Section 2, Eq. (2.3)). On `zeroModeDomain L e₀`, half-period harmonic zero-mode shifts transfer
this antiperiodic twist between `μ = 0` and any axis `α ∈ Fin 4`. -/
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
hopping parameter `κ ∈ ℝ`, bare charge `e₀`, and antiperiodic temporal / periodic spatial fermion
boundary conditions (Lüscher 1990, Eq. (2.7)). -/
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
`γ_5`-Hermiticity (`γ_5 D_W(A) γ_5 = D_W(A)^†`, `det γ_5 = 1`) implies `(det D_W(A)).im = 0` and
`(det D_W(A)^{2 Nf}).re ≥ 0` for all `κ ∈ ℝ`. -/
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
(Salmhofer–Seiler, Commun. Math. Phys. **139** (1991), 395–431, Section 2; Schierholz
`DESY 90-118`, `https://www-library.desy.de/preparch/desy/scan/1990/desy90-118.kek.pdf`, Section 2,
Eq. (2.2)). -/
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
`Nf`-species non-compact staggered lattice QED. When every axis length `L μ` is even, the
bipartite parity involution `ε(x) = (-1)^{x_0 + x_1 + x_2 + x_3}` satisfies
`ε D_stag(A) ε = -D_stag(A) = D_stag(A)^†`, pairing opposite non-zero imaginary eigenvalues `±i λ`
with equal multiplicity so `det(D_stag(A) + m₀ I) ∈ [0, ∞)` for every `m₀ ≥ 0` (including `m₀ = 0`). -/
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

/-- Fourier character `exp(-2π i ∑_{ν ≠ α} k_ν x_ν / L_ν)` on the 3D hyperplane transverse to
spacetime axis `α ∈ Fin 4` (`k_α = 0`). -/
def axisPhase {L : Fin 4 → ℕ} (α : Fin 4) (k : Fin 4 → ℤ) (x : Site4D L) : ℂ :=
  Complex.exp
    (-((2 * Real.pi *
        ∑ ν ∈ Finset.univ.filter (· ≠ α),
          ((k ν : ℝ) * ((x ν).val : ℝ)) / (L ν : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Squared lattice momentum `k̂_{⊥α}² = ∑_{ν ≠ α} 4 sin²(π k_ν / L_ν)` transverse to axis `α`. -/
def axisMomentumSq (L : Fin 4 → ℕ) (α : Fin 4) (k : Fin 4 → ℤ) : ℝ :=
  ∑ ν ∈ Finset.univ.filter (· ≠ α),
    4 * (Real.sin (Real.pi * (k ν : ℝ) / (L ν : ℝ))) ^ 2

/-- Lattice Gauss / Ampère–Maxwell divergence `∑_{ν ≠ α} ∂_ν^* F_{αν}(x)` along the 3D hyperplane
transverse to axis `α ∈ Fin 4` (for `α = 0`, the spatial Gauss-law divergence `div_sp E(x)`; for
`α ∈ {1, 2, 3}`, the spatial magnetic / Ampère–Maxwell flux divergence). -/
def axisFluxDiv {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (α : Fin 4) (x : Site4D L) : ℝ :=
  ∑ ν ∈ Finset.univ.filter (· ≠ α), bwdDiff ν (fun y => fieldStrength A α ν y) x

/-- Gauge-invariant normalized flux Fourier mode on slice `x_α = t` (`t ∈ Fin (L α)`), normalized
to unit free-Maxwell variance for every `0 < k̂_{⊥α}²` across both Nyquist and non-Nyquist `k`. -/
def axisFluxSliceMode {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (α : Fin 4) (k : Fin 4 → ℤ)
    (t : Fin (L α)) (A : NoncompactGaugeConfig L) : ℂ :=
  ((1 / Real.sqrt (axisMomentumSq L α k * (axisTransverseVolume L α : ℝ)) : ℝ) : ℂ) *
    ∑ x ∈ Finset.univ.filter (fun x : Site4D L => x α = t),
      ((axisFluxDiv A α x : ℝ) : ℂ) * axisPhase α k x

/-- Translation-averaged axis-`α` flux slice product at separation `τ ∈ ℕ` (modulo `L α`). -/
def axisFluxSlicePair {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (α : Fin 4) (k : Fin 4 → ℤ) (τ : ℕ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / (L α : ℝ)) *
    ∑ t : Fin (L α),
      (star (axisFluxSliceMode α k t A) *
        axisFluxSliceMode α k (t + Fin.ofNat (L α) τ) A).re

/-- Gauge-invariant axis-`α` static (`p_α = 0`) field-strength Fourier intensity
`(1 / |Λ|) ∑_{ν ≠ α} |F̂_{αν}(p_α = 0, k)|²`, equal pointwise to
`(1 / L_α) ‖∑_t axisFluxSliceMode α k t A‖²` whenever `0 < k̂_{⊥α}²`. At `α = 0`, this is the
finite-volume fixed-momentum electric screening factor `k̂² D_{00}^{(L)}(0, k)`; at `α ∈ {1, 2, 3}`
with `k 0 = 0`, it is the finite-temperature static spatial magnetic susceptibility factor. -/
def axisStaticFluxModeSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (α : Fin 4) (k : Fin 4 → ℤ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / (Fintype.card (Site4D L) : ℝ)) *
    ∑ ν ∈ Finset.univ.filter (· ≠ α),
      ‖∑ x : Site4D L, ((fieldStrength A α ν x : ℝ) : ℂ) * axisPhase α k x‖ ^ 2

/-- Gauge-invariant axis-`α` Nyquist (`p_α = π`) longitudinal-flux Fourier intensity on an
even-`L_α` torus. -/
def axisNyquistFluxModeSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (α : Fin 4) (k : Fin 4 → ℤ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / (L α : ℝ)) *
    ‖∑ t : Fin (L α), ((-1 : ℂ) ^ t.val) * axisFluxSliceMode α k t A‖ ^ 2

/-- Axis-`α` flux two-point correlator `G_α(τ)` in `n_f`-flavor Wilson lattice QED. -/
def wilsonAxisFluxCorrelator (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (α : Fin 4) (k : Fin 4 → ℤ) (τ : ℕ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ (axisFluxSlicePair α k τ)

/-- Finite-volume fixed-momentum axis-`α` static (`p_α = 0`) flux screening response
`Z_3^{(α)} = k̂_{⊥α}² D_{αα}^{(L)}(p_α = 0, k)` in `n_f`-flavor Wilson lattice QED (for `α = 0`, the
static electric response; cf. Lüscher 1990, Section 3, Eqs. (3.11)–(3.12) prior to `k → 0`). -/
def wilsonAxisStaticFluxZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (α : Fin 4) (k : Fin 4 → ℤ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ (axisStaticFluxModeSq α k)

/-- Finite-volume axis-`α` Nyquist (`p_α = π`) flux screening response `Z_3^{(α,π)}` in
`n_f`-flavor Wilson lattice QED. -/
def wilsonAxisNyquistFluxZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (α : Fin 4) (k : Fin 4 → ℤ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ (axisNyquistFluxModeSq α k)

/-- Axis-`α` flux two-point correlator `G_α^stag(τ)` in `Nf`-species staggered lattice QED. -/
def staggeredAxisFluxCorrelator (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (α : Fin 4) (k : Fin 4 → ℤ) (τ : ℕ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ (axisFluxSlicePair α k τ)

/-- Finite-volume fixed-momentum axis-`α` static (`p_α = 0`) flux screening response
`Z_3^{stag,(α)}` in `Nf`-species staggered lattice QED. -/
def staggeredAxisStaticFluxZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (α : Fin 4) (k : Fin 4 → ℤ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ (axisStaticFluxModeSq α k)

/-- Finite-volume axis-`α` Nyquist (`p_α = π`) flux screening response `Z_3^{stag,(α,π)}` in
`Nf`-species staggered lattice QED. -/
def staggeredAxisNyquistFluxZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (α : Fin 4) (k : Fin 4 → ℤ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ (axisNyquistFluxModeSq α k)

/-- Infinite-axis Matsubara running flux renormalization function
`Z_3^∞(p) = G_inf(0) + 2 ∑_{m=0}^∞ cos(p (m + 1)) G_inf(m + 1)` at frequency `p ∈ ℝ`. -/
def infiniteAxisMatsubaraZ3 (G_inf : ℕ → ℝ) (p : ℝ) : ℝ :=
  G_inf 0 + 2 * ∑' m : ℕ, Real.cos (p * ((m + 1 : ℕ) : ℝ)) * G_inf (m + 1)

/-- Discrete Källén–Lehmann / Poisson screening kernel `(1 - λ²) / (1 - 2 λ cos p + λ²)` on
`λ ∈ (-1, 1)` at frequency `p ∈ ℝ`. -/
def poissonScreeningKernel (p lam : ℝ) : ℝ :=
  (1 - lam ^ 2) / (1 - 2 * lam * Real.cos p + lam ^ 2)

/-- Subsequential infinite-axis (`K_n → ∞`) Källén–Lehmann spectral representation, tight one-sided
`ℓ¹` summability `≤ 1`, explicit Fatou mass-escape upper bounds linking finite-torus `Z_3` and
`Z_3^{(π)}` along the subsequence to `Z_3^∞(0)` and `Z_3^∞(π)`, universal convex-envelope Matsubara
positivity `0 ≤ ((1 + cos p)/2) Z_3^∞(0) + ((1 - cos p)/2) Z_3^∞(π) ≤ Z_3^∞(p) ≤ 1` for all
`p ∈ ℝ`, and folded UV-IR monotonicity on `[0, π / 2]`. Every Bochner integral is paired with its
explicit `Integrable` certificate to preclude junk-zero degeneracy. -/
def IsInfiniteAxisFluxSpectralLimit (G_seq : ℕ → ℕ → ℝ) (Z3_seq Z3_pi_seq : ℕ → ℝ) : Prop :=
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
    Integrable (fun lam : ℝ => |lam| / (1 - |lam|)) μ ∧
    (∫ lam : ℝ, (|lam| / (1 - |lam|)) ∂μ) ≤ 1 ∧
    Integrable (fun lam : ℝ => 1 / (1 - lam ^ 2)) μ ∧
    (∫ lam : ℝ, (1 / (1 - lam ^ 2)) ∂μ) ≤ 1 ∧
    Integrable (fun lam : ℝ => (1 + lam) / (1 - lam)) μ ∧
    (∫ lam : ℝ, ((1 + lam) / (1 - lam)) ∂μ) ≤ 1 ∧
    Integrable (fun lam : ℝ => (1 - lam) / (1 + lam)) μ ∧
    (∫ lam : ℝ, ((1 - lam) / (1 + lam)) ∂μ) ≤ 1 ∧
    Summable (fun m : ℕ => |G_inf (m + 1)|) ∧
    (∑' m : ℕ, |G_inf (m + 1)|) ≤ 1 ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, Z3_seq (φ n) ≤ infiniteAxisMatsubaraZ3 G_inf 0 + ε) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, Z3_pi_seq (φ n) ≤ infiniteAxisMatsubaraZ3 G_inf Real.pi + ε) ∧
    0 ≤ infiniteAxisMatsubaraZ3 G_inf 0 ∧
    0 ≤ infiniteAxisMatsubaraZ3 G_inf Real.pi ∧
    (∀ p : ℝ,
      Integrable (poissonScreeningKernel p) μ ∧
      infiniteAxisMatsubaraZ3 G_inf p =
        1 - ∫ lam : ℝ, poissonScreeningKernel p lam ∂μ ∧
      0 ≤ infiniteAxisMatsubaraZ3 G_inf p ∧
      ((1 + Real.cos p) / 2) * infiniteAxisMatsubaraZ3 G_inf 0 +
          ((1 - Real.cos p) / 2) * infiniteAxisMatsubaraZ3 G_inf Real.pi ≤
        infiniteAxisMatsubaraZ3 G_inf p ∧
      infiniteAxisMatsubaraZ3 G_inf p ≤ 1) ∧
    (∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ Real.pi / 2 →
      (infiniteAxisMatsubaraZ3 G_inf 0 + infiniteAxisMatsubaraZ3 G_inf Real.pi) / 2 ≤
        (infiniteAxisMatsubaraZ3 G_inf p +
          infiniteAxisMatsubaraZ3 G_inf (Real.pi - p)) / 2 ∧
      (infiniteAxisMatsubaraZ3 G_inf p +
        infiniteAxisMatsubaraZ3 G_inf (Real.pi - p)) / 2 ≤
        (infiniteAxisMatsubaraZ3 G_inf q +
          infiniteAxisMatsubaraZ3 G_inf (Real.pi - q)) / 2 ∧
      (infiniteAxisMatsubaraZ3 G_inf q +
        infiniteAxisMatsubaraZ3 G_inf (Real.pi - q)) / 2 ≤
        infiniteAxisMatsubaraZ3 G_inf (Real.pi / 2))

/-- Assumption-free all-axis (`∀ α ∈ Fin 4` with `L α = 4 * K`, including spatial magnetic axes on
anisotropic or odd-time tori), all-coupling (`∀ e₀ > 0`), and all-hopping (`∀ κ ∈ ℝ`, covering the
entire chiral critical curve `κ = κ_c(e₀) ∈ [1/8, 1/4]` and supercritical regime) Hankel reflection
positivity, universal static and Nyquist electric and diamagnetic flux screening, uniform `ℓ¹`
decay, and subsequential infinite-axis Källén–Lehmann spectral representation with Fatou
mass-escape bounds for `2 Nf`-flavor 4D non-compact Wilson lattice QED. -/
def Claim.wilson_all_axis_chiral_critical_hankel_and_spectral_screening : Prop :=
  (∀ (α : Fin 4) (K : ℕ), 1 ≤ K →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      L α = 4 * K →
      (∀ μ : Fin 4, 2 ≤ L μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (κ e₀ ξ₀ : ℝ), 0 < e₀ → 0 < ξ₀ →
      ∀ (k : Fin 4 → ℤ), 0 < axisMomentumSq L α k →
        0 < wilsonPartitionFunction L (2 * Nf) κ e₀ ξ₀ ∧
        (∀ ξ₁ : ℝ, 0 < ξ₁ → ∀ τ : ℕ,
          wilsonAxisFluxCorrelator L (2 * Nf) κ e₀ ξ₀ α k τ =
            wilsonAxisFluxCorrelator L (2 * Nf) κ e₀ ξ₁ α k τ) ∧
        (∀ c : Fin (2 * K) → ℝ,
          0 ≤ ∑ s : Fin (2 * K), ∑ t : Fin (2 * K),
            c s * c t *
              ((if s.val + t.val = 0 then (1 : ℝ) else 0) -
                wilsonAxisFluxCorrelator L (2 * Nf) κ e₀ ξ₀ α k (s.val + t.val))) ∧
        0 < wilsonAxisStaticFluxZ3 L (2 * Nf) κ e₀ ξ₀ α k ∧
        wilsonAxisStaticFluxZ3 L (2 * Nf) κ e₀ ξ₀ α k ≤ 1 ∧
        0 < wilsonAxisNyquistFluxZ3 L (2 * Nf) κ e₀ ξ₀ α k ∧
        wilsonAxisNyquistFluxZ3 L (2 * Nf) κ e₀ ξ₀ α k ≤ 1 ∧
        (1 - wilsonAxisFluxCorrelator L (2 * Nf) κ e₀ ξ₀ α k 0) +
          (∑ m ∈ Finset.Ico 1 (2 * K),
            (-wilsonAxisFluxCorrelator L (2 * Nf) κ e₀ ξ₀ α k (2 * m))) < 1 ∧
        (∑ τ ∈ Finset.Ico 1 (4 * K),
          |wilsonAxisFluxCorrelator L (2 * Nf) κ e₀ ξ₀ α k τ|) < 2) ∧
  (∀ (α : Fin 4) (Nf : ℕ), 1 ≤ Nf →
    ∀ (K : ℕ → ℕ) (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)],
      Tendsto K atTop atTop →
      (∀ n : ℕ, 1 ≤ K n ∧ L n α = 4 * K n ∧ ∀ μ : Fin 4, 2 ≤ L n μ) →
      ∀ (κ e₀ ξ₀ : ℕ → ℝ) (k : ℕ → Fin 4 → ℤ),
        (∀ n : ℕ, 0 < e₀ n ∧ 0 < ξ₀ n ∧ 0 < axisMomentumSq (L n) α (k n)) →
        IsInfiniteAxisFluxSpectralLimit
          (fun n τ => wilsonAxisFluxCorrelator (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n) α (k n) τ)
          (fun n => wilsonAxisStaticFluxZ3 (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n) α (k n))
          (fun n => wilsonAxisNyquistFluxZ3 (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n) α (k n)))

/-- Assumption-free all-axis (`∀ α ∈ Fin 4` with `L α = 4 * K`), all-coupling (`∀ e₀ > 0`), and
all-nonnegative-mass (`∀ m₀ ≥ 0`, explicitly including the exact massless chiral limit `m₀ = 0` and
single staggered species `Nf = 1`) Hankel reflection positivity, universal static and Nyquist
electric and diamagnetic flux screening, uniform `ℓ¹` decay, and subsequential infinite-axis
Källén–Lehmann spectral representation with Fatou mass-escape bounds for `Nf`-species 4D
non-compact Kogut–Susskind staggered lattice QED. -/
def Claim.staggered_chiral_limit_and_all_mass_all_axis_hankel_and_spectral_screening : Prop :=
  (∀ (α : Fin 4) (K : ℕ), 1 ≤ K →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      L α = 4 * K →
      (∀ μ : Fin 4, 2 ≤ L μ ∧ Even (L μ)) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (m₀ e₀ ξ₀ : ℝ), 0 ≤ m₀ → 0 < e₀ → 0 < ξ₀ →
      ∀ (k : Fin 4 → ℤ), 0 < axisMomentumSq L α k →
        0 < staggeredPartitionFunction L Nf m₀ e₀ ξ₀ ∧
        (∀ ξ₁ : ℝ, 0 < ξ₁ → ∀ τ : ℕ,
          staggeredAxisFluxCorrelator L Nf m₀ e₀ ξ₀ α k τ =
            staggeredAxisFluxCorrelator L Nf m₀ e₀ ξ₁ α k τ) ∧
        (∀ c : Fin (2 * K) → ℝ,
          0 ≤ ∑ s : Fin (2 * K), ∑ t : Fin (2 * K),
            c s * c t *
              ((if s.val + t.val = 0 then (1 : ℝ) else 0) -
                staggeredAxisFluxCorrelator L Nf m₀ e₀ ξ₀ α k (s.val + t.val))) ∧
        0 < staggeredAxisStaticFluxZ3 L Nf m₀ e₀ ξ₀ α k ∧
        staggeredAxisStaticFluxZ3 L Nf m₀ e₀ ξ₀ α k ≤ 1 ∧
        0 < staggeredAxisNyquistFluxZ3 L Nf m₀ e₀ ξ₀ α k ∧
        staggeredAxisNyquistFluxZ3 L Nf m₀ e₀ ξ₀ α k ≤ 1 ∧
        (1 - staggeredAxisFluxCorrelator L Nf m₀ e₀ ξ₀ α k 0) +
          (∑ m ∈ Finset.Ico 1 (2 * K),
            (-staggeredAxisFluxCorrelator L Nf m₀ e₀ ξ₀ α k (2 * m))) < 1 ∧
        (∑ τ ∈ Finset.Ico 1 (4 * K),
          |staggeredAxisFluxCorrelator L Nf m₀ e₀ ξ₀ α k τ|) < 2) ∧
  (∀ (α : Fin 4) (Nf : ℕ), 1 ≤ Nf →
    ∀ (K : ℕ → ℕ) (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)],
      Tendsto K atTop atTop →
      (∀ n : ℕ, 1 ≤ K n ∧ L n α = 4 * K n ∧
        ∀ μ : Fin 4, 2 ≤ L n μ ∧ Even (L n μ)) →
      ∀ (m₀ e₀ ξ₀ : ℕ → ℝ) (k : ℕ → Fin 4 → ℤ),
        (∀ n : ℕ, 0 ≤ m₀ n ∧ 0 < e₀ n ∧ 0 < ξ₀ n ∧ 0 < axisMomentumSq (L n) α (k n)) →
        IsInfiniteAxisFluxSpectralLimit
          (fun n τ => staggeredAxisFluxCorrelator (L n) Nf (m₀ n) (e₀ n) (ξ₀ n) α (k n) τ)
          (fun n => staggeredAxisStaticFluxZ3 (L n) Nf (m₀ n) (e₀ n) (ξ₀ n) α (k n))
          (fun n => staggeredAxisNyquistFluxZ3 (L n) Nf (m₀ n) (e₀ n) (ξ₀ n) α (k n)))

end TruthMines.Results.AllCouplingChiralCriticalQED4DScreening
