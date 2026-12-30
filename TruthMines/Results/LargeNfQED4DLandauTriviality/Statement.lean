module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Pointwise 4D Lieb Determinant Maximization and Non-Perturbative Large-`Nf` Continuum Landau-Pole Quantum Triviality in Chiral-Critical Lattice QED₄

Formal statements for four-dimensional non-compact Abelian Kogut–Susskind staggered lattice Quantum
Electrodynamics on periodic four-tori `Site4D L` (`L μ = 4 * K μ`, `K μ ≥ 1`) across all bare
fermion masses `m₀ ≥ 0` (explicitly including the exact massless chiral limit `m₀ = 0`), resolving
the non-perturbative `'t Hooft` large-flavor functional-integral convergence problem (`e₀ = g₀ / √Nf`,
`Nf → ∞` at fixed bare coupling `g₀ > 0`) left open at the level of formal `1 / n_f` Feynman series
in M. Lüscher, *Charge screening and an upper bound on the renormalized charge in lattice QED*,
Nucl. Phys. B **341** (1990), 341–357 (`DESY 90-005`, Section 4), extending E. H. Lieb, *Flux phase
of the half-filled band*, Phys. Rev. Lett. **73** (1994), 2158–2161 to four-dimensional staggered
Dirac determinants with strict gauge-orbit uniqueness, and establishing unconditional ultraviolet
cutoff-removal quantum triviality (bare-coupling-uniform Moscow-zero Landau-pole ceiling and
`SO(4)`-isotropic logarithmic charge decay) along all chiral scaling trajectories
`m₀(a_n) / a_n → m_phys ≥ 0` (including `m_phys = 0`) toward Open Quantum Problems `OQP QF3`:

1. **Pointwise 4D Lieb flux-phase determinant maximization and strict gauge-orbit uniqueness without
   Polyakov zero-mode integration (`∀ L_μ = 4 K_μ ≥ 4`, `∀ m₀ ≥ 0`, `∀ e₀ > 0`):** Every staggered
   Dirac determinant `det(D_stag(A) + m₀ I)` is real, nonnegative, and bounded pointwise above by
   its strictly positive value at the all-four-axis antiperiodic flat connection
   `allAxisAntiperiodicConfig L e₀`, with equality **if and only if** `A` lies in the `U(1)` gauge
   orbit `IsAllAxisAntiperiodicFlatOrbit L e₀ A` (every elementary plaquette holonomy equals `+1`
   and every coordinate Polyakov loop around each of the four torus axes equals `-1`).
2. **Exact non-perturbative large-`Nf` functional-integral convergence across all `m₀ ≥ 0`
   (including `m₀ = 0`):** Under `'t Hooft` scaling `e₀ = g₀ / √Nf` (`g₀ > 0`, `ξ₀ > 0`), the
   dynamical zero-mode and non-compact Maxwell functional integral concentrates around the unique
   gapped all-axis antiperiodic saddle `allAxisAntiperiodicConfig L e₀`: every `6|Λ|`-dimensional
   field-strength Laplace generating functional `E_{QED}[exp⟨f, F⟩]`, characteristic functional
   `E_{QED}[cos⟨f, F⟩]`, quadratic variance `E_{QED}[⟨f, F⟩²]`, and full-Brillouin-zone photon
   renormalization factor `staggeredRenormalizedTHooftChargeSq L Nf m₀ g₀ ξ₀ α q` converges as
   `Nf → ∞` (independently of `ξ₀ > 0`) to the exact 1-loop-dressed Gaussian Maxwell law governed
   by `staggeredOneLoopMatrix K L m₀ q` (which is positive semidefinite and satisfies the exact
   lattice Ward–Takahashi transversality identity `Π(q) q̂ = 0`).
3. **Unconditional continuum ultraviolet-cutoff-removal Landau-pole quantum triviality (Moscow zero)
   and `SO(4)`-isotropic logarithmic charge asymptotics (`a_n → 0⁺`, `a_n L_μ(n) → +∞`,
   `m₀(n) / a_n → m_phys ≥ 0` including `m_phys = 0`):** For every physical 4-momentum `p ∈ ℝ⁴`
   with `p_{⊥α} ≠ 0` tracked by lattice modes `2π q_μ(n) / (a_n L_μ(n)) → p_μ`, the large-`Nf`
   renormalized `'t Hooft` charge obeys the bare-coupling-, mass-, and orientation-independent
   `SO(4)`-isotropic asymptotic law `log(1 / a_n) · g_R²(p; a_n) → 3 π² / 2`, satisfies the
   **bare-coupling-uniform Moscow-zero ceiling** `0 < g_R²(p; a_n) ≤ (3 π² / 2 + ε) / log(1 / a_n)`
   simultaneously for **all** `g₀ ∈ (0, ∞)`, and along arbitrary bare-coupling and gauge-fixing
   trajectories `(g₀ n, ξ₀ n) ∈ (0, ∞)²` admits finite-flavor thresholds `Nf_min n` above which the
   full finite-`Nf` non-perturbative path-integral renormalized charge
   `staggeredRenormalizedTHooftChargeSq (L n) (Nf n) (m₀ n) (g₀ n) (ξ₀ n) α (q n)` satisfies the
   same Moscow-zero ceiling and vanishes as `n → ∞`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.LargeNfQED4DLandauTriviality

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

/-- Arbitrary finite-torus linear pairing `⟨f, F⟩ = ∑_{x, μ, ν} f(x, μ, ν) F_{μν}(x)` of the
electromagnetic field-strength tensor against a real tensor test field. -/
def fieldStrengthPairing {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (f : Site4D L → Fin 4 → Fin 4 → ℝ) (A : NoncompactGaugeConfig L) : ℝ :=
  ∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4, f x μ ν * fieldStrength A μ ν x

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

/-- Free Maxwell Gaussian Boltzmann density `exp(-(S_G + S_GF))` on `Site4D L`. -/
def freeMaxwellBoltzmannWeight (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (ξ₀ : ℝ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  Real.exp (-(maxwellAction A + gaugeFixingAction ξ₀ A))

/-- Free Maxwell reference partition function on `zeroModeDomain L e₀`. -/
def freeMaxwellPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (e₀ ξ₀ : ℝ) : ℝ :=
  ∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ₀ A

/-- Normalized Euclidean expectation `<O>_free` under the free 4D lattice Maxwell measure. -/
def freeMaxwellExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (e₀ ξ₀ : ℝ)
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ₀ A * O A) /
    freeMaxwellPartitionFunction L e₀ ξ₀

/-- Standard antiperiodic temporal fermion boundary sign (`-1` on temporal links wrapping from
`x_0 = L_0 - 1` to `0`, `+1` on all other links; Lüscher 1990, Section 2.1). -/
def antiperiodicSign {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℂ :=
  if μ = 0 ∧ (x 0).val + 1 = L 0 then (-1 : ℂ) else (1 : ℂ)

/-- Compact `U(1)` parallel-transport link phase `U(x, μ) = exp(i e₀ A_μ(x))`
(Lüscher 1990, Eq. (2.9)). -/
def linkU1 (e₀ : ℝ) {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) : ℂ :=
  Complex.exp (((e₀ * A (x, μ) : ℝ) : ℂ) * Complex.I)

/-- Kogut–Susskind staggered Dirac sign `η_μ(x) = (-1)^{∑_{ν < μ} x_ν}`
(Salmhofer–Seiler, Commun. Math. Phys. **139** (1991), 395–431, Section 2). -/
def staggeredEta {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℝ :=
  (-1 : ℝ) ^ (∑ ν ∈ Finset.univ.filter (· < μ), (x ν).val)

/-- Four-dimensional Kogut–Susskind staggered fermion matrix `D_stag(A) + m₀ I` on `Site4D L` with
bare fermion mass `m₀ ≥ 0` (including the exact massless chiral limit `m₀ = 0`), bare charge `e₀`,
and antiperiodic temporal / periodic spatial boundary conditions. -/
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
`Nf`-species non-compact staggered lattice QED. -/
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

/-- All-four-axis antiperiodic flat reference gauge configuration on `Site4D L` (`0` along axis `0`,
where `antiperiodicSign` already supplies `-1`, and `π / (e₀ L_μ)` along spatial axes `μ ≠ 0`). -/
def allAxisAntiperiodicConfig (L : Fin 4 → ℕ) (e₀ : ℝ) : NoncompactGaugeConfig L :=
  fun p => if p.2 = 0 then 0 else Real.pi / (e₀ * (L p.2 : ℝ))

/-- Directed 1D Polyakov holonomy product `∏_{t=0}^{L_μ - 1} bc_μ(x_t) U_μ(x_t)` around coordinate
axis `μ ∈ Fin 4` through base site `x : Site4D L`. -/
def coordinatePolyakovLoop (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (e₀ : ℝ)
    (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) : ℂ :=
  ∏ t : Fin (L μ),
    let xt : Site4D L := Function.update x μ (t.val : ZMod (L μ))
    antiperiodicSign xt μ * linkU1 e₀ A xt μ

/-- Gauge-invariant `U(1)` orbit of the all-four-axis antiperiodic flat connection: every elementary
plaquette has unit compact holonomy `exp(i e₀ F_{μν}(x)) = 1` and every coordinate 1D Polyakov loop
around each of the four torus axes equals `-1`. -/
def IsAllAxisAntiperiodicFlatOrbit (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (e₀ : ℝ)
    (A : NoncompactGaugeConfig L) : Prop :=
  (∀ (x : Site4D L) (μ ν : Fin 4),
    Complex.exp (((e₀ * fieldStrength A μ ν x : ℝ) : ℂ) * Complex.I) = 1) ∧
  (∀ (x : Site4D L) (μ : Fin 4),
    coordinatePolyakovLoop L e₀ A x μ = (-1 : ℂ))

/-- Full 4D Fourier character `exp(-2π i ∑_{μ : Fin 4} q_μ x_μ / L_μ)` on `Site4D L`. -/
def fullMomentumPhase {L : Fin 4 → ℕ} (q : Fin 4 → ℤ) (x : Site4D L) : ℂ :=
  Complex.exp
    (-((2 * Real.pi *
        ∑ μ : Fin 4, ((q μ : ℝ) * ((x μ).val : ℝ)) / (L μ : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Centered lattice momentum vector `q̂_μ = 2 sin(π q_μ / L_μ)` in `ℝ⁴`. -/
def centeredLatticeMomentum (L : Fin 4 → ℕ) (q : Fin 4 → ℤ) : Fin 4 → ℝ :=
  fun μ => 2 * Real.sin (Real.pi * (q μ : ℝ) / (L μ : ℝ))

/-- Full squared lattice 4-momentum `|q̂|² = ∑_{μ : Fin 4} 4 sin²(π q_μ / L_μ)`. -/
def fullMomentumSq (L : Fin 4 → ℕ) (q : Fin 4 → ℤ) : ℝ :=
  ∑ μ : Fin 4, (centeredLatticeMomentum L q μ) ^ 2

/-- Squared lattice momentum `q̂_{⊥α}² = ∑_{ν ≠ α} 4 sin²(π q_ν / L_ν)` transverse to axis `α`. -/
def axisMomentumSq (L : Fin 4 → ℕ) (α : Fin 4) (q : Fin 4 → ℤ) : ℝ :=
  ∑ ν ∈ Finset.univ.filter (· ≠ α), (centeredLatticeMomentum L q ν) ^ 2

/-- Lattice Gauss / Ampère–Maxwell divergence `∑_{ν ≠ α} ∂_ν^* F_{αν}(x)` along the 3D hyperplane
transverse to axis `α ∈ Fin 4`. -/
def axisFluxDiv {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (α : Fin 4) (x : Site4D L) : ℝ :=
  ∑ ν ∈ Finset.univ.filter (· ≠ α), bwdDiff ν (fun y => fieldStrength A α ν y) x

/-- Full 4D Brillouin-zone axis-longitudinal photon flux mode `Ê_∥^{(α)}(q)` at 4-momentum
`q : Fin 4 → ℤ`, normalized to unit free-Maxwell variance whenever `0 < axisMomentumSq L α q`
(Lüscher 1990, Eqs. (3.11)–(3.21)). -/
def fullMomentumAxisFluxMode {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (α : Fin 4) (q : Fin 4 → ℤ)
    (A : NoncompactGaugeConfig L) : ℂ :=
  ((1 / Real.sqrt (axisMomentumSq L α q * (Fintype.card (Site4D L) : ℝ)) : ℝ) : ℂ) *
    ∑ x : Site4D L, ((axisFluxDiv A α x : ℝ) : ℂ) * fullMomentumPhase q x

/-- Non-perturbative photon wave-function renormalization factor
`Z_3^{(α)}(q) = E_{QED,L}[|Ê_∥^{(α)}(q)|²]` in `Nf`-species non-compact staggered lattice QED. -/
def staggeredFullMomentumAxisZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (α : Fin 4) (q : Fin 4 → ℤ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => Complex.normSq (fullMomentumAxisFluxMode α q A))

/-- Non-perturbative `'t Hooft`-rescaled renormalized electromagnetic charge squared
`g_R²(q) = Nf e₀² Z_3^{(α)}(q) = g₀² Z_3^{(α)}(q; e₀ = g₀ / √Nf)` evaluated directly from the full
non-compact staggered lattice QED functional integral (Lüscher 1990, Section 4). -/
def staggeredRenormalizedTHooftChargeSq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (Nf : ℕ) (m₀ g₀ ξ₀ : ℝ) (α : Fin 4) (q : Fin 4 → ℤ) : ℝ :=
  g₀ ^ 2 * staggeredFullMomentumAxisZ3 L Nf m₀ (g₀ / Real.sqrt (Nf : ℝ)) ξ₀ α q

/-- Half-Brillouin antiperiodic staggered Bloch grid `∏_{μ=0}^3 Fin (2 K_μ)` on a `2⁴`-blocked
periodic four-torus `L_μ = 4 K_μ`. -/
abbrev StaggeredHalfBrillouin (K : Fin 4 → ℕ) := (μ : Fin 4) → Fin (2 * K μ)

/-- All-axis antiperiodic Bloch angle `2π (j_μ + 1 / 2) / L_μ` on `StaggeredHalfBrillouin K`. -/
def halfBrillouinAngle (K L : Fin 4 → ℕ) (j : StaggeredHalfBrillouin K) (μ : Fin 4) : ℝ :=
  2 * Real.pi * (((j μ).val : ℝ) + 1 / 2) / (L μ : ℝ)

/-- Lattice 4-momentum angle `2π q_μ / L_μ`. -/
def latticeMomentumAngle (L : Fin 4 → ℕ) (q : Fin 4 → ℤ) (μ : Fin 4) : ℝ :=
  2 * Real.pi * (q μ : ℝ) / (L μ : ℝ)

/-- Exact `4 × 4` symmetric real one-loop staggered vacuum-polarization matrix `Π_{AP,L}(q; m₀)` in
the centered 1-form basis at the spontaneous all-four-axis antiperiodic saddle
`allAxisAntiperiodicConfig L e₀`, valid across all `m₀ ≥ 0` (including `m₀ = 0`). -/
def staggeredOneLoopMatrix (K L : Fin 4 → ℕ) (m₀ : ℝ) (q : Fin 4 → ℤ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν =>
    ((Fintype.card (StaggeredHalfBrillouin K) : ℝ)⁻¹) *
      ∑ j : StaggeredHalfBrillouin K,
        let s : Fin 4 → ℝ := fun ρ => Real.sin (halfBrillouinAngle K L j ρ)
        let sp : Fin 4 → ℝ := fun ρ =>
          Real.sin (halfBrillouinAngle K L j ρ + latticeMomentumAngle L q ρ)
        let cm : Fin 4 → ℝ := fun ρ =>
          Real.cos (halfBrillouinAngle K L j ρ + (1 / 2 : ℝ) * latticeMomentumAngle L q ρ)
        let D : ℝ := m₀ ^ 2 + ∑ ρ : Fin 4, (s ρ) ^ 2
        let Dp : ℝ := m₀ ^ 2 + ∑ ρ : Fin 4, (sp ρ) ^ 2
        let sds : ℝ := ∑ ρ : Fin 4, s ρ * sp ρ
        if μ = ν then
          cm μ * cm ν * (-m₀ ^ 2 + 2 * s μ * sp μ - sds) / (D * Dp) + (s μ) ^ 2 / D
        else
          cm μ * cm ν * (s μ * sp ν + s ν * sp μ) / (D * Dp)

/-- Exact `4 × 4` dressed large-`Nf` inverse photon propagator matrix
`|q̂|² I_4 + g₀² Π_{AP,L}(q; m₀)` at 4-momentum `q`. -/
def staggeredDressedPhotonMatrix (K L : Fin 4 → ℕ) (m₀ g₀ : ℝ) (q : Fin 4 → ℤ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fullMomentumSq L q • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
    (g₀ ^ 2) • staggeredOneLoopMatrix K L m₀ q

/-- Centered transverse 4-vector `u_{α,q}` (`u_α = -q̂_{⊥α}²`, `u_ν = q̂_α q̂_ν` for `ν ≠ α`)
representing `axisFluxDiv` in Fourier space (`u_{α,q} ⬝ᵥ q̂ = 0`). -/
def axisTransverseVec (L : Fin 4 → ℕ) (α : Fin 4) (q : Fin 4 → ℤ) : Fin 4 → ℝ :=
  fun μ =>
    if μ = α then -axisMomentumSq L α q
    else centeredLatticeMomentum L q α * centeredLatticeMomentum L q μ

/-- Exact large-`Nf` limit `Z_{3,∞}^{(α)}(q; L, m₀, g₀)` of the non-perturbative photon
renormalization factor `staggeredFullMomentumAxisZ3 L Nf m₀ (g₀ / √Nf) ξ₀ α q`. -/
def staggeredLargeNfLimitZ3 (K L : Fin 4 → ℕ) (m₀ g₀ : ℝ) (α : Fin 4) (q : Fin 4 → ℤ) : ℝ :=
  (axisTransverseVec L α q ⬝ᵥ
    ((staggeredDressedPhotonMatrix K L m₀ g₀ q)⁻¹ *ᵥ axisTransverseVec L α q)) /
    axisMomentumSq L α q

/-- Adjoint 1-form lattice current `J_f(x, ρ) = ∑_μ ∂_μ^* (f(·, ρ, μ) - f(·, μ, ρ))(x)` satisfying
`⟨f, F(A)⟩ = ∑_{x, ρ} J_f(x, ρ) A(x, ρ)`. -/
def fieldStrengthSourceCurrent {L : Fin 4 → ℕ}
    (f : Site4D L → Fin 4 → Fin 4 → ℝ) (x : Site4D L) (ρ : Fin 4) : ℝ :=
  ∑ μ : Fin 4, bwdDiff μ (fun y => f y ρ μ - f y μ ρ) x

/-- Centered cosine Fourier vector of `fieldStrengthSourceCurrent f` at dual torus mode `q`. -/
def centeredFourierCosVec {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (f : Site4D L → Fin 4 → Fin 4 → ℝ) (q : Site4D L) : Fin 4 → ℝ :=
  let qz : Fin 4 → ℤ := fun μ => ((q μ).val : ℤ)
  fun ρ =>
    ((1 / Real.sqrt (Fintype.card (Site4D L) : ℝ)) : ℝ) *
      ∑ x : Site4D L,
        fieldStrengthSourceCurrent f x ρ *
          Real.cos
            ((∑ μ : Fin 4, latticeMomentumAngle L qz μ * ((x μ).val : ℝ)) +
              (1 / 2 : ℝ) * latticeMomentumAngle L qz ρ)

/-- Centered sine Fourier vector of `fieldStrengthSourceCurrent f` at dual torus mode `q`. -/
def centeredFourierSinVec {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (f : Site4D L → Fin 4 → Fin 4 → ℝ) (q : Site4D L) : Fin 4 → ℝ :=
  let qz : Fin 4 → ℤ := fun μ => ((q μ).val : ℤ)
  fun ρ =>
    ((1 / Real.sqrt (Fintype.card (Site4D L) : ℝ)) : ℝ) *
      ∑ x : Site4D L,
        fieldStrengthSourceCurrent f x ρ *
          Real.sin
            ((∑ μ : Fin 4, latticeMomentumAngle L qz μ * ((x μ).val : ℝ)) +
              (1 / 2 : ℝ) * latticeMomentumAngle L qz ρ)

/-- Exact dressed large-`Nf` quadratic variance functional `Q_{dressed,L}(m₀, g₀; f)` governing the
limiting `6|Λ|`-dimensional Gaussian field-strength law of non-compact staggered lattice QED. -/
def staggeredDressedMaxwellQuadraticForm (K L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (m₀ g₀ : ℝ) (f : Site4D L → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ q : Site4D L,
    let qz : Fin 4 → ℤ := fun μ => ((q μ).val : ℤ)
    if 0 < fullMomentumSq L qz then
      let M_inv := (staggeredDressedPhotonMatrix K L m₀ g₀ qz)⁻¹
      let uc := centeredFourierCosVec f q
      let us := centeredFourierSinVec f q
      uc ⬝ᵥ (M_inv *ᵥ uc) + us ⬝ᵥ (M_inv *ᵥ us)
    else 0

/-- Pointwise four-dimensional Lieb flux-phase determinant maximization with strict gauge-orbit
uniqueness (`∀ m₀ ≥ 0`, including `m₀ = 0`, without Polyakov zero-mode averaging), exact
non-perturbative `'t Hooft` large-`Nf` functional-integral convergence (`e₀ = g₀ / √Nf`, `Nf → ∞`)
of all field-strength generating functionals and photon renormalization factors, and unconditional
continuum ultraviolet-cutoff-removal Landau-pole quantum triviality (`a_n → 0⁺`, `a_n L_μ(n) → +∞`,
`m₀(n) / a_n → m_phys ≥ 0` including `m_phys = 0`) with `SO(4)`-isotropic asymptotic decay rate
`3 π² / (2 log(1 / a_n))` and bare-coupling-uniform Moscow-zero ceiling across all `g₀ ∈ (0, ∞)`. -/
def Claim.staggered_large_nf_continuum_landau_pole_triviality : Prop :=
  (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (m₀ e₀ : ℝ), 0 ≤ m₀ → 0 < e₀ →
        0 < ((staggeredDiracMatrix L m₀ e₀ (allAxisAntiperiodicConfig L e₀)).det).re ∧
        ∀ A : NoncompactGaugeConfig L,
          0 ≤ ((staggeredDiracMatrix L m₀ e₀ A).det).re ∧
          ((staggeredDiracMatrix L m₀ e₀ A).det).im = 0 ∧
          ((staggeredDiracMatrix L m₀ e₀ A).det).re ≤
            ((staggeredDiracMatrix L m₀ e₀ (allAxisAntiperiodicConfig L e₀)).det).re ∧
          (((staggeredDiracMatrix L m₀ e₀ A).det).re =
              ((staggeredDiracMatrix L m₀ e₀ (allAxisAntiperiodicConfig L e₀)).det).re ↔
            IsAllAxisAntiperiodicFlatOrbit L e₀ A)) ∧
  (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (m₀ g₀ ξ₀ : ℝ), 0 ≤ m₀ → 0 < g₀ → 0 < ξ₀ →
        (∀ Nf : ℕ, 1 ≤ Nf →
          0 < freeMaxwellPartitionFunction L (g₀ / Real.sqrt (Nf : ℝ)) ξ₀ ∧
          0 < staggeredPartitionFunction L Nf m₀ (g₀ / Real.sqrt (Nf : ℝ)) ξ₀) ∧
        (∀ q : Fin 4 → ℤ,
          (∀ v : Fin 4 → ℝ, 0 ≤ v ⬝ᵥ (staggeredOneLoopMatrix K L m₀ q *ᵥ v)) ∧
          staggeredOneLoopMatrix K L m₀ q *ᵥ centeredLatticeMomentum L q = 0) ∧
        (∀ (α : Fin 4) (q : Fin 4 → ℤ), 0 < axisMomentumSq L α q →
          0 < staggeredLargeNfLimitZ3 K L m₀ g₀ α q ∧
          staggeredLargeNfLimitZ3 K L m₀ g₀ α q ≤ 1 ∧
          Tendsto
            (fun Nf : ℕ => staggeredRenormalizedTHooftChargeSq L Nf m₀ g₀ ξ₀ α q)
            atTop
            (𝓝 (g₀ ^ 2 * staggeredLargeNfLimitZ3 K L m₀ g₀ α q))) ∧
        (∀ f : Site4D L → Fin 4 → Fin 4 → ℝ,
          0 ≤ staggeredDressedMaxwellQuadraticForm K L m₀ g₀ f ∧
          staggeredDressedMaxwellQuadraticForm K L m₀ g₀ f ≤
            freeMaxwellExpectation L g₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) ∧
          Tendsto
            (fun Nf : ℕ =>
              staggeredExpectation L Nf m₀ (g₀ / Real.sqrt (Nf : ℝ)) ξ₀
                (fun A => (fieldStrengthPairing f A) ^ 2))
            atTop
            (𝓝 (staggeredDressedMaxwellQuadraticForm K L m₀ g₀ f)) ∧
          Tendsto
            (fun Nf : ℕ =>
              staggeredExpectation L Nf m₀ (g₀ / Real.sqrt (Nf : ℝ)) ξ₀
                (fun A => Real.cos (fieldStrengthPairing f A)))
            atTop
            (𝓝 (Real.exp (-(1 / 2 : ℝ) * staggeredDressedMaxwellQuadraticForm K L m₀ g₀ f))) ∧
          Tendsto
            (fun Nf : ℕ =>
              staggeredExpectation L Nf m₀ (g₀ / Real.sqrt (Nf : ℝ)) ξ₀
                (fun A => Real.exp (fieldStrengthPairing f A)))
            atTop
            (𝓝 (Real.exp ((1 / 2 : ℝ) * staggeredDressedMaxwellQuadraticForm K L m₀ g₀ f))))) ∧
  (∀ (a : ℕ → ℝ) (K : ℕ → Fin 4 → ℕ) (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)],
    (∀ n : ℕ, 0 < a n) →
    Tendsto a atTop (𝓝 0) →
    (∀ n : ℕ, ∀ μ : Fin 4, 1 ≤ K n μ ∧ L n μ = 4 * K n μ) →
    (∀ μ : Fin 4, Tendsto (fun n => a n * (L n μ : ℝ)) atTop atTop) →
    ∀ (m_phys : ℝ) (m₀ : ℕ → ℝ),
      0 ≤ m_phys →
      (∀ n : ℕ, 0 ≤ m₀ n) →
      Tendsto (fun n => m₀ n / a n) atTop (𝓝 m_phys) →
      ∀ (α : Fin 4) (p : Fin 4 → ℝ) (q : ℕ → Fin 4 → ℤ),
        0 < ∑ ν ∈ Finset.univ.filter (· ≠ α), (p ν) ^ 2 →
        (∀ μ : Fin 4,
          Tendsto (fun n => (2 * Real.pi * (q n μ : ℝ)) / (a n * (L n μ : ℝ))) atTop (𝓝 (p μ))) →
        (∀ g₀ : ℝ, 0 < g₀ →
          Tendsto
            (fun n =>
              Real.log (1 / a n) *
                (g₀ ^ 2 * staggeredLargeNfLimitZ3 (K n) (L n) (m₀ n) g₀ α (q n)))
            atTop
            (𝓝 ((3 * Real.pi ^ 2) / 2))) ∧
        (∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop,
            0 < a n ∧ a n < 1 ∧ 0 < axisMomentumSq (L n) α (q n) ∧
            ∀ g₀ : ℝ, 0 < g₀ →
              0 < g₀ ^ 2 * staggeredLargeNfLimitZ3 (K n) (L n) (m₀ n) g₀ α (q n) ∧
              g₀ ^ 2 * staggeredLargeNfLimitZ3 (K n) (L n) (m₀ n) g₀ α (q n) ≤
                ((3 * Real.pi ^ 2) / 2 + ε) / Real.log (1 / a n)) ∧
        (∀ (g₀ ξ₀ : ℕ → ℝ),
          (∀ n : ℕ, 0 < g₀ n ∧ 0 < ξ₀ n) →
          ∃ Nf_min : ℕ → ℕ,
            (∀ n : ℕ, 1 ≤ Nf_min n) ∧
            (∀ Nf : ℕ → ℕ, (∀ n : ℕ, Nf_min n ≤ Nf n) →
              Tendsto
                (fun n =>
                  staggeredRenormalizedTHooftChargeSq (L n) (Nf n) (m₀ n) (g₀ n) (ξ₀ n) α (q n))
                atTop
                (𝓝 0)) ∧
            (∀ ε : ℝ, 0 < ε →
              ∀ᶠ n in atTop,
                ∀ Nf : ℕ, Nf_min n ≤ Nf →
                  0 < staggeredRenormalizedTHooftChargeSq (L n) Nf (m₀ n) (g₀ n) (ξ₀ n) α (q n) ∧
                  staggeredRenormalizedTHooftChargeSq (L n) Nf (m₀ n) (g₀ n) (ξ₀ n) α (q n) ≤
                    ((3 * Real.pi ^ 2) / 2 + ε) / Real.log (1 / a n))))

end TruthMines.Results.LargeNfQED4DLandauTriviality

end
