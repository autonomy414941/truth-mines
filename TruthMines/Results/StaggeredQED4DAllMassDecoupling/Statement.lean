module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# All-Positive-Mass Volume-Uniform Strong-Bare-Charge Decoupling in 4D Non-Compact Staggered Lattice QED

Formal statement for four-dimensional non-compact Kogut–Susskind staggered-fermion lattice Quantum
Electrodynamics (describing four degenerate continuum Dirac fermion flavors) on bounded-aspect-ratio
even periodic four-tori `Λ = ∏_{μ=0}^3 (ℤ / L_μ ℤ)` (`6 ≤ L_μ`, `Even (L_μ)`, `L_μ ≤ ρ * L_ν`)
with periodic gauge boundary conditions and antiperiodic temporal / periodic spatial fermion
boundary conditions, advancing:

- **Martin Lüscher**, *Charge screening and an upper bound on the renormalized charge in lattice
  QED*, Nucl. Phys. B **341** (1990), 341–357 (`DESY 90-005`), Section 4.3, Eq. (4.8), p. 354
  (which argued only order-by-order in the formal hopping-parameter expansion that
  `lim_{e₀ → ∞} <F_{μν}(x) F_{ρσ}(y)> = <F_{μν}(x) F_{ρσ}(y)>_{κ = 0}`, alongside the
  staggered-fermion strong-coupling discussion on p. 354);
- **Manfred Salmhofer and Erhard Seiler**, *Proof of chiral symmetry breaking in strongly coupled
  lattice gauge theory*, Commun. Math. Phys. **139** (1991), 395–431, Section 2 (which treated the
  `β = 1 / e₀² = 0` compact-`U(1)` Haar monomer-dimer limit without a dynamical non-compact
  massless Maxwell photon);
- **Stephen W. de Souza and Richard D. Kenway**, *Non-compact lattice QED at large fermion mass*,
  Nucl. Phys. B **354** (1991), 39–56 (formal large-mass `1 / m₀` expansion);
- **Gerrit Schierholz**, *Towards a dynamical solution of the strong CP problem / Lattice QED with
  staggered fermions*, Nucl. Phys. B (Proc. Suppl.) **20** (1991), 623–626 (`DESY 90-118`),
  Section 2, Eqs. (2.1)–(2.3) (4D non-compact staggered lattice QED action and boundary
  conditions).

Headline claim (`Claim.all_positive_mass_volume_uniform_strong_charge_decoupling`):
Eliminating the heavy-mass / small-hopping threshold (`m₀ ≫ 1`) required by `1 / m₀` hopping and
cluster expansions, for **every** fixed positive bare fermion mass `m₀ > 0` (arbitrarily small) and
**every** aspect-ratio bound `ρ ≥ 1`, there exist volume- and momentum-independent constants
`e_star ≥ 1` and `C > 0` (with `e_star` depending on `(m₀, ρ)` and growing as `m₀ → 0⁺`) such that
across **every** even periodic 4D torus with `6 ≤ L μ` and `L μ ≤ ρ * L ν`, every bare charge
`e₀ ≥ e_star`, and every covariant gauge-fixing parameter `ξ₀ > 0`:
1. every plaquette field-strength two-point function `<F_{μν}(x) F_{αβ}(y)>` differs from its free
   4D Maxwell expectation by at most `C * exp(-e₀² / 32)` uniformly in `L` and `x, y`;
2. for every non-zero spatial lattice momentum `k`, the finite-volume static electric-flux response
   `staggeredChargeRenormZ3 L m₀ e₀ ξ₀ k` (matching `k̂² D_{00}^{(L)}(0, k)`, cf. Lüscher 1990,
   Eqs. (3.11)–(3.12), with bounded aspect ratio `L_μ ≤ ρ L_ν` suppressing finite-temperature
   temporal Polyakov-loop Debye screening as `k̂ → 0`) differs from `1` by at most
   `C * exp(-e₀² / 32)` uniformly in `L` and `k`;
3. for every lattice site `x`, the dynamical staggered chiral condensate
   `<Re((D_stag(A) + m₀ I)⁻¹_{x,x})>` differs from Salmhofer–Seiler's infinite-bare-coupling
   (`β = 0`) compact-`U(1)` Haar staggered chiral condensate by at most `C * exp(-e₀² / 32)`
   uniformly in `L` and `x`;
4. for all lattice sites `x, y, z` and indices `μ, ν, α, β`, the joint gauge–fermion expectation
   `<F_{μν}(x) F_{αβ}(y) Re((D_stag(A) + m₀ I)⁻¹_{z,z})>` factorizes into the product of the free
   4D Maxwell field-strength correlator and the `β = 0` Haar staggered chiral condensate within
   `C * exp(-e₀² / 32)` uniformly in `L` and `x, y, z`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.StaggeredQED4DAllMassDecoupling

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Real non-compact `U(1)` gauge potential `A(x, μ) ∈ ℝ` on the 4D periodic torus `Site4D L`
(Lüscher 1990, Section 2.1). -/
abbrev NoncompactGaugeConfig (L : Fin 4 → ℕ) := Link4D L → ℝ

/-- Unit backward lattice shift `x - e_μ` in spacetime direction `μ ∈ Fin 4`. -/
def unshiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ - 1)

/-- Forward lattice difference `∂_μ f(x) = f(x + e_μ) - f(x)`. -/
def fwdDiff {L : Fin 4 → ℕ} (μ : Fin 4) (f : Site4D L → ℝ) (x : Site4D L) : ℝ :=
  f (shiftSite x μ) - f x

/-- Backward lattice difference `∂_μ^* f(x) = f(x) - f(x - e_μ)`. -/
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
(Lüscher 1990, Eq. (2.4); Schierholz `DESY 90-118`, Section 2, Eq. (2.1), in canonical rescaled
continuum-normalized units `A_μ`). -/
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

/-- Kogut–Susskind staggered Dirac sign `η_μ(x) = (-1)^{∑_{ν < μ} x_ν}`
(Salmhofer–Seiler 1991, Section 2; Schierholz `DESY 90-118`, Section 2, Eq. (2.2)). -/
def staggeredEta {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℝ :=
  (-1 : ℝ) ^ (∑ ν ∈ Finset.univ.filter (· < μ), (x ν).val)

/-- Antiperiodic temporal boundary sign (`-1` on temporal links wrapping from `x_0 = L_0 - 1` to
`0`, `+1` on all other links; Schierholz `DESY 90-118`, Section 2, Eq. (2.3)). -/
def antiperiodicSign {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℂ :=
  if μ = 0 ∧ (x 0).val + 1 = L 0 then (-1 : ℂ) else (1 : ℂ)

/-- Compact `U(1)` parallel-transport link phase `U(x, μ) = exp(i e₀ A_μ(x))`. -/
def linkU1 (e₀ : ℝ) {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) : ℂ :=
  Complex.exp (((e₀ * A (x, μ) : ℝ) : ℂ) * Complex.I)

/-- Four-dimensional Kogut–Susskind staggered fermion matrix `D_stag(A) + m₀ I` on `Site4D L`
with bare fermion mass `m₀`, bare charge `e₀`, and antiperiodic temporal / periodic spatial
fermion boundary conditions (Salmhofer–Seiler 1991, Section 2; Schierholz `DESY 90-118`,
Section 2, Eqs. (2.2)–(2.3)). -/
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

/-- Effective real Boltzmann density `exp(-(S_G + S_GF)) * Re(det(D_stag(A) + m₀ I))` of 4D
non-compact staggered lattice QED after integrating out one staggered fermion field (four
degenerate continuum Dirac flavors). -/
def staggeredBoltzmannWeight (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (m₀ e₀ ξ₀ : ℝ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  Real.exp (-(maxwellAction A + gaugeFixingAction ξ₀ A)) *
    ((staggeredDiracMatrix L m₀ e₀ A).det).re

/-- Partition function of 4D non-compact staggered lattice QED on `Site4D L`. -/
def staggeredPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (m₀ e₀ ξ₀ : ℝ) : ℝ :=
  ∫ A in zeroModeDomain L e₀, staggeredBoltzmannWeight L m₀ e₀ ξ₀ A

/-- Normalized Euclidean expectation `<O>` in 4D non-compact staggered lattice QED. -/
def staggeredExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (m₀ e₀ ξ₀ : ℝ)
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  (∫ A in zeroModeDomain L e₀, staggeredBoltzmannWeight L m₀ e₀ ξ₀ A * O A) /
    staggeredPartitionFunction L m₀ e₀ ξ₀

/-- Free 4D non-compact Maxwell Boltzmann density `exp(-(S_G + S_GF))` at `ξ₀ = 1`. -/
def freeMaxwellWeight (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (A : NoncompactGaugeConfig L) : ℝ :=
  Real.exp (-(maxwellAction A + gaugeFixingAction 1 A))

/-- Free 4D non-compact Maxwell expectation on `zeroModeDomain L 1`. -/
def freeMaxwellExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  (∫ A in zeroModeDomain L 1, freeMaxwellWeight L A * O A) /
    (∫ A in zeroModeDomain L 1, freeMaxwellWeight L A)

/-- Local staggered scalar density `<χ̄(x) χ(x)>_A = Re((D_stag(A) + m₀ I)⁻¹_{x,x})` entering the
chiral condensate. -/
def localStaggeredCondensate {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (m₀ e₀ : ℝ)
    (x : Site4D L) (A : NoncompactGaugeConfig L) : ℝ :=
  (((staggeredDiracMatrix L m₀ e₀ A)⁻¹ x x).re)

/-- Compact `U(1)` Haar link domain `[0, 2π)^(Link4D L)` for the infinite-bare-coupling
(`β = 1 / e₀² = 0`) pure gauge-link average of Salmhofer and Seiler (*Commun. Math. Phys.*
**139**, 1991, Section 2). -/
def haarLinkDomain (L : Fin 4 → ℕ) : Set (NoncompactGaugeConfig L) :=
  { θ | ∀ ℓ : Link4D L, θ ℓ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) }

/-- Infinite-bare-coupling (`e₀ = ∞`, `β = 0`) dynamical staggered chiral condensate under the
compact `U(1)` Haar link measure (Salmhofer–Seiler 1991, Section 2). -/
def strongCouplingHaarChiralCondensate (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (m₀ : ℝ) (x : Site4D L) : ℝ :=
  (∫ θ in haarLinkDomain L,
      ((staggeredDiracMatrix L m₀ 1 θ).det).re * localStaggeredCondensate m₀ 1 x θ) /
    (∫ θ in haarLinkDomain L, ((staggeredDiracMatrix L m₀ 1 θ).det).re)

/-- Spatial Fourier character `exp(-2π i ∑_{j=1}^3 k_j x_j / L_j)` at `k_0 = 0`. -/
def spatialPhase {L : Fin 4 → ℕ} (k : Fin 3 → ℤ) (x : Site4D L) : ℂ :=
  Complex.exp
    (-((2 * Real.pi * ∑ j : Fin 3, ((k j : ℝ) * ((x j.succ).val : ℝ)) / (L j.succ : ℝ) : ℝ) : ℂ) *
      Complex.I)

/-- Squared lattice spatial momentum `k̂² = ∑_{j=1}^3 4 sin²(π k_j / L_j)`. -/
def spatialMomentumSq (L : Fin 4 → ℕ) (k : Fin 3 → ℤ) : ℝ :=
  ∑ j : Fin 3, 4 * (Real.sin (Real.pi * (k j : ℝ) / (L j.succ : ℝ))) ^ 2

/-- Gauge-invariant static electric-field Fourier intensity `(1 / |Λ|) ∑_{j=1}^3 |F̂_{0j}(0, k)|²`,
matching `k̂² |Â_0(0, k)|² / |Λ|` at `k_0 = 0` and normalized to `1` in free Maxwell theory for
every `0 < k̂²`. -/
def electricFourierModeSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (k : Fin 3 → ℤ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  (1 / (Fintype.card (Site4D L) : ℝ)) *
    ∑ j : Fin 3,
      ‖∑ x : Site4D L, ((fieldStrength A 0 j.succ x : ℝ) : ℂ) * spatialPhase k x‖ ^ 2

/-- Finite-volume static electric-flux response `Z_3^stag(L, m₀, e₀, ξ₀; k) = k̂² D_{00}^{(L)}(0, k)`
(cf. Lüscher 1990, Section 3, Eqs. (3.11)–(3.12)) in 4D non-compact staggered lattice QED. -/
def staggeredChargeRenormZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (m₀ e₀ ξ₀ : ℝ)
    (k : Fin 3 → ℤ) : ℝ :=
  staggeredExpectation L m₀ e₀ ξ₀ (electricFourierModeSq k)

/-- All-positive-mass (`∀ m₀ > 0`, with no large-mass or small-hopping restriction) volume- and
momentum-uniform non-perturbative strong-bare-charge (`e₀ → +∞`) decoupling and joint
gauge–fermion sector factorization of 4D non-compact staggered lattice QED across all
bounded-aspect-ratio even periodic four-tori (`6 ≤ L μ`, `Even (L μ)`, `L μ ≤ ρ * L ν`). -/
def Claim.all_positive_mass_volume_uniform_strong_charge_decoupling : Prop :=
  ∀ (m₀ : ℝ), 0 < m₀ →
  ∀ (ρ : ℕ), 1 ≤ ρ →
  ∃ e_star : ℝ, 1 ≤ e_star ∧
  ∃ C : ℝ, 0 < C ∧
  ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    (∀ μ : Fin 4, 6 ≤ L μ) →
    (∀ μ : Fin 4, Even (L μ)) →
    (∀ μ ν : Fin 4, L μ ≤ ρ * L ν) →
    ∀ (e₀ : ℝ), e_star ≤ e₀ →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ →
    (∀ (x y : Site4D L) (μ ν α β : Fin 4),
      |staggeredExpectation L m₀ e₀ ξ₀ (fun A => fieldStrength A μ ν x * fieldStrength A α β y) -
        freeMaxwellExpectation L (fun A => fieldStrength A μ ν x * fieldStrength A α β y)| ≤
        C * Real.exp (-(e₀ ^ 2) / 32)) ∧
    (∀ (k : Fin 3 → ℤ), 0 < spatialMomentumSq L k →
      |staggeredChargeRenormZ3 L m₀ e₀ ξ₀ k - 1| ≤ C * Real.exp (-(e₀ ^ 2) / 32)) ∧
    (∀ (x : Site4D L),
      |staggeredExpectation L m₀ e₀ ξ₀ (localStaggeredCondensate m₀ e₀ x) -
        strongCouplingHaarChiralCondensate L m₀ x| ≤
        C * Real.exp (-(e₀ ^ 2) / 32)) ∧
    (∀ (x y z : Site4D L) (μ ν α β : Fin 4),
      |staggeredExpectation L m₀ e₀ ξ₀
          (fun A => fieldStrength A μ ν x * fieldStrength A α β y * localStaggeredCondensate m₀ e₀ z A) -
        freeMaxwellExpectation L (fun A => fieldStrength A μ ν x * fieldStrength A α β y) *
          strongCouplingHaarChiralCondensate L m₀ z| ≤
        C * Real.exp (-(e₀ ^ 2) / 32))

end TruthMines.Results.StaggeredQED4DAllMassDecoupling
