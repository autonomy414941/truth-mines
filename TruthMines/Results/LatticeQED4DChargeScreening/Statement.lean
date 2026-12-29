module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Volume-Uniform Strong-Bare-Charge Photon Decoupling and Static Screening Asymptotics in 4D Wilson-Fermion Lattice QED

Formal statements for four-dimensional non-compact Wilson-fermion lattice Quantum Electrodynamics
in the convergent heavy-fermion hopping regime (`0 < κ ≤ κ₀ < 1 / 8`) on periodic four-tori
`Λ = ∏_{μ=0}^3 (ℤ / L_μ ℤ)`, advancing Martin Lüscher,
*Charge screening and an upper bound on the renormalized charge in lattice QED*,
Nucl. Phys. B **341** (1990), 341–357 (`DESY 90-005`, Sections 3 and 4.3, Eqs. (2.21)–(2.22),
(3.12), and (4.8)), and Stephen W. de Souza and Richard D. Kenway,
*Non-compact lattice QED at large fermion mass*, Nucl. Phys. B **354** (1991), 39–56:

1. `Claim.volume_uniform_strong_bare_charge_decoupling`: For every Dirac flavor count `Nf ≥ 1`,
   there exists a non-perturbative convergent hopping threshold `0 < κ₀ < 1 / 8` such that for
   every aspect-ratio bound `ρ ≥ 1` and every `0 < κ ≤ κ₀`, there exist volume-independent
   constants `e_star ≥ 1` and `C > 0` for which across **every** bounded-aspect-ratio periodic 4D
   torus (`6 ≤ L μ`, `L μ ≤ ρ * L ν`), every bare charge `e₀ ≥ e_star`, and every covariant
   gauge-fixing parameter `ξ₀ > 0`:
   - every plaquette field-strength two-point function `<F_{μν}(x) F_{αβ}(y)>` differs from its
     free 4D Maxwell value by at most `C * exp(-e₀² / 32)` **uniformly in the torus periods `L`
     and spacetime points `x, y`** (constraining every thermodynamic accumulation point as
     `L → ∞` before `e₀ → +∞`, cf. Lüscher 1990 §4.3 Eq. (4.8));
   - for every non-zero spatial lattice momentum `k`, the finite-volume static electric-flux
     response satisfies `|chargeRenormZ3 L Nf κ e₀ ξ₀ k - 1| ≤ C * exp(-e₀² / 32)` uniformly in
     `L` and `k`.
2. `Claim.volume_and_momentum_uniform_charge_screening_asymptotics`: For every `Nf ≥ 1` and every
   bare electric charge `e₀ > 0`, there exist volume- and momentum-independent constants
   `0 < κ_star < 1 / 8` and `C₂ > 0` such that across **all** isotropic hypercubic 4D periodic
   tori `L = (ℓ, ℓ, ℓ, ℓ)` (`ℓ ≥ 6`), every `0 < κ ≤ κ_star`, every `ξ₀ > 0`, and every non-zero
   spatial momentum `k`:
   - the static screening deviation `1 - chargeRenormZ3` equals the compact-phase-damped
     one-plaquette vacuum polarization `16 Nf κ⁴ e₀² exp(-(1/4)(1 - ℓ⁻⁴) e₀²)` up to `C₂ κ⁶`
     uniformly in `ℓ`, `κ ∈ (0, κ_star]`, `ξ₀`, and `k`;
   - a strictly positive volume- and momentum-uniform static screening gap
     `0 < chargeRenormZ3 ≤ 1 - 8 Nf κ⁴ e₀² exp(-e₀² / 4) < 1` holds unconditionally, constraining
     every subsequential infinite-volume (`ℓ → ∞`) and zero-momentum (`|k| ~ 2π / ℓ → 0`) limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.LatticeQED4DChargeScreening

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Isotropic hypercubic 4D periodic torus `(ℓ, ℓ, ℓ, ℓ)`. -/
abbrev hypercubicTorus (ℓ : ℕ) : Fin 4 → ℕ := fun _ => ℓ

instance instNeZeroHypercubicTorus {ℓ : ℕ} [NeZero ℓ] :
    ∀ μ : Fin 4, NeZero (hypercubicTorus ℓ μ) :=
  fun _ => inferInstance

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

/-- Finite-volume static electric-flux response `Z_3(L, Nf, κ, e₀, ξ₀; k)` at spatial momentum `k`
on the periodic torus `Site4D L` (the finite-volume, finite-momentum counterpart of Lüscher 1990,
Eqs. (2.21)–(2.22) and (3.12) `lim_{k → 0} k̂² D_{00}(0, k)`). -/
def chargeRenormZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) : ℝ :=
  qedExpectation L Nf κ e₀ ξ₀ (electricFourierModeSq k)

/-- Volume-uniform non-perturbative strong-bare-charge (`e₀ → +∞`) photon decoupling in the
convergent heavy-fermion hopping regime (`0 < κ ≤ κ₀ < 1 / 8`) of 4D non-compact Wilson-fermion
lattice QED across all bounded-aspect-ratio periodic four-tori (`6 ≤ L μ`, `L μ ≤ ρ * L ν`),
advancing Martin Lüscher (*Nucl. Phys. B* **341**, 1990, Section 4.3, Eq. (4.8)) beyond formal
hopping perturbation theory with volume-independent Gaussian rate `O(exp(-e₀² / 32))`, and
establishing volume- and momentum-uniform convergence of the static electric-flux response
`chargeRenormZ3 → 1` at strong bare charge. -/
def Claim.volume_uniform_strong_bare_charge_decoupling : Prop :=
  ∀ (Nf : ℕ), 1 ≤ Nf →
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < (1 / 8 : ℝ) ∧
  ∀ (ρ : ℕ), 1 ≤ ρ →
  ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
  ∃ e_star : ℝ, 1 ≤ e_star ∧
  ∃ C : ℝ, 0 < C ∧
  ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    (∀ μ : Fin 4, 6 ≤ L μ) →
    (∀ μ ν : Fin 4, L μ ≤ ρ * L ν) →
    ∀ (e₀ : ℝ), e_star ≤ e₀ →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ →
    (∀ (x y : Site4D L) (μ ν α β : Fin 4),
      |qedExpectation L Nf κ e₀ ξ₀ (fun A => fieldStrength A μ ν x * fieldStrength A α β y) -
        freeMaxwellExpectation L (fun A => fieldStrength A μ ν x * fieldStrength A α β y)| ≤
        C * Real.exp (-(e₀ ^ 2) / 32)) ∧
    (∀ (k : Fin 3 → ℤ), 0 < spatialMomentumSq L k →
      |chargeRenormZ3 L Nf κ e₀ ξ₀ k - 1| ≤ C * Real.exp (-(e₀ ^ 2) / 32))

/-- Volume- and momentum-uniform non-perturbative static charge-screening asymptotics and strict
screening gap in the convergent heavy-fermion hopping regime (`0 < κ ≤ κ_star < 1 / 8`) of 4D
non-compact Wilson-fermion lattice QED across all isotropic hypercubic periodic four-tori
`L = (ℓ, ℓ, ℓ, ℓ)` (`ℓ ≥ 6`), advancing Martin Lüscher (*Nucl. Phys. B* **341**, 1990, Section 3,
Eqs. (2.21)–(2.22) and (3.12)) and Stephen W. de Souza and Richard D. Kenway (*Nucl. Phys. B*
**354**, 1991, 39–56): `1 - chargeRenormZ3` equals the compact-phase-damped one-plaquette vacuum
polarization `16 Nf κ⁴ e₀² exp(-(1/4)(1 - ℓ⁻⁴) e₀²)` up to `C₂ κ⁶` uniformly in `ℓ ≥ 6`,
`κ ∈ (0, κ_star]`, `ξ₀ > 0`, and non-zero spatial momentum `k`, yielding a strictly positive
static screening gap `0 < chargeRenormZ3 ≤ 1 - 8 Nf κ⁴ e₀² exp(-e₀² / 4) < 1` constraining every
subsequential infinite-volume (`ℓ → ∞`) and zero-momentum (`|k| ~ 2π / ℓ → 0`) limit. -/
def Claim.volume_and_momentum_uniform_charge_screening_asymptotics : Prop :=
  ∀ (Nf : ℕ), 1 ≤ Nf →
  ∀ (e₀ : ℝ), 0 < e₀ →
  ∃ κ_star : ℝ, 0 < κ_star ∧ κ_star < (1 / 8 : ℝ) ∧
  ∃ C₂ : ℝ, 0 < C₂ ∧
  ∀ (κ : ℝ), 0 < κ → κ ≤ κ_star →
  ∀ (ℓ : ℕ) [NeZero ℓ], 6 ≤ ℓ →
  ∀ (ξ₀ : ℝ), 0 < ξ₀ →
  ∀ (k : Fin 3 → ℤ), 0 < spatialMomentumSq (hypercubicTorus ℓ) k →
    |(1 - chargeRenormZ3 (hypercubicTorus ℓ) Nf κ e₀ ξ₀ k) -
      16 * (Nf : ℝ) * κ ^ 4 * e₀ ^ 2 *
        Real.exp (-(1 / 4 : ℝ) * (1 - 1 / ((ℓ : ℝ) ^ 4)) * e₀ ^ 2)| ≤
      C₂ * κ ^ 6 ∧
    0 < chargeRenormZ3 (hypercubicTorus ℓ) Nf κ e₀ ξ₀ k ∧
    chargeRenormZ3 (hypercubicTorus ℓ) Nf κ e₀ ξ₀ k ≤
      1 - 8 * (Nf : ℝ) * κ ^ 4 * e₀ ^ 2 * Real.exp (-(e₀ ^ 2) / 4)

end TruthMines.Results.LatticeQED4DChargeScreening
