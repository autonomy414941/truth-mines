module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Chiral-Critical External-Field Gaussian Domination, Sharp Factor-`1` Field-Strength Covariance Domination, All-Coupling Rescaled-Maxwell Non-Degeneracy, and Sub-Gaussian `ℤ⁴` Osterwalder–Schrader Plaquette Measures in Lattice QED₄

Formal statements for four-dimensional non-compact Abelian lattice Quantum Electrodynamics on
periodic four-tori `Site4D L` (`L μ = 4 * K μ`, `K μ ≥ 1`) and for subsequential
fixed-lattice-spacing field-strength Borel probability measures on `SiteZ4 = ℤ⁴` across the
**unrestricted** chiral-critical bare parameter domains of both canonical fermion regularizations —
`2 Nf`-flavor Wilson-Dirac QED for all `(κ, e₀) ∈ ℝ × (0, ∞)` (covering the entire chiral critical
curve `κ = κ_c(e₀) ∈ [1 / 8, 1 / 4]` and supercritical region) and `Nf`-species Kogut–Susskind
staggered QED for all `(m₀, e₀) ∈ [0, ∞) × (0, ∞)` (explicitly including the exact massless chiral
limit `m₀ = 0` and single species `Nf = 1`) — advancing M. Lüscher, *Charge screening and an upper
bound on the renormalized charge in lattice QED*, Nucl. Phys. B **341** (1990), 341–357
(`DESY 90-005`), K. Osterwalder and E. Seiler, Ann. Phys. **110** (1978), 440–471, D. Brydges,
J. Fröhlich, and E. Seiler, Ann. Phys. **121** (1979), 227–284 and Nucl. Phys. B **152** (1979),
521–532, D. Weingarten, Ann. Phys. **126** (1980), 154–175, E. Seiler, *Gauge Theories as a Problem
of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics **159**
(1982), M. Salmhofer and E. Seiler, Commun. Math. Phys. **139** (1991), 395–431, and Open Quantum
Problems `OQP QF3`:

1. **External-field partition Gaussian domination, Polyakov-averaged diamagnetic inequality,
   explicit Haar/Hadamard partition bounds, rescaled-Maxwell monotonicity and all-coupling
   non-degeneracy, sub-Gaussian free-Maxwell Laplace generating-functional domination, and sharp
   factor-`1` global `6|Λ|`-dimensional plaquette covariance domination (`L μ = 4 * K μ`,
   `K μ ≥ 1`):** Without infinite-volume measure, `<∂^* A(x) O>` clustering, or compact-radius-`N`
   zero-mode hypotheses, four-axis link-reflection Cauchy–Schwarz on boundary-gauge-shifted
   external link fields combined with zero-counting maximizer elimination on `zeroModeDomain L e₀`
   establishes external-field partition domination `Z_{QED,L}(h) ≤ Z_{QED,L}(0)` and the
   Polyakov-averaged diamagnetic inequality `W_{zm,L}(h) ≤ W_{zm,L}(0)` for every background gauge
   field `h`; bare-charge partition-ratio monotonicity
   `0 < Z_{Haar,L} ≤ R_L(e₂) ≤ R_L(e₁) ≤ W_{zm,L}(0)` with explicit top-winding/Rossi–Wolff Haar
   lower bounds and Hadamard upper bounds; rescaled-Maxwell monotonicity
   `e₁² Z̄_{3,L}(e₁) ≤ e₂² Z̄_{3,L}(e₂)` (`0 < e₁ ≤ e₂`) and **all-coupling (`∀ e₀ ∈ (0, ∞)`),
   all-mass/hopping (`∀ κ ∈ ℝ`, `∀ m₀ ≥ 0`) volume-uniform non-degeneracy**
   `exp(-1 - C_{F,L}) ≤ Z̄_{3,L}(e₀) ≤ 1` on the Brillouin-zone-averaged Maxwell energy ratio;
   exact sub-Gaussian free-Maxwell Laplace generating-functional domination
   `E_{QED,L}[exp⟨f, F⟩] ≤ exp((1 / 2) E_{free,L}[⟨f, F⟩²]) = E_{free,L}[exp⟨f, F⟩]`; **sharp
   factor-`1` global field-strength covariance domination**
   `E_{QED,L}[⟨f, F⟩²] ≤ E_{free,L}[⟨f, F⟩²]` across all 4-momenta and all transverse polarizations
   (with strict positivity whenever `0 < E_{free,L}[⟨f, F⟩²]`, implying
   `0 < E_{QED,L}[|Ê_∥^{(α)}(q)|²] ≤ 1` for all `q_{⊥α} ≢ 0`); discrete-Gaussian periodic-fiber
   single-plaquette lower bounds `plaquetteVarianceLowerBound e₀`, full hypercubic `S₄`
   axis-permutation symmetry and exact single-plaquette variance identity
   `E_{QED,L}[F_{μν}(x)²] = (1 / 2)(1 - 1 / |Λ|) Z̄_{3,L}(e₀)` on isotropic tori; and finite-torus
   non-linear four-axis Osterwalder–Schrader link-reflection positivity.
2. **Subsequential fixed-spacing 4D infinite-volume (`L_0, L_1, L_2, L_3 → ∞`) sub-Gaussian
   Osterwalder–Schrader Borel probability measures and momentum-space Fejér spectral domination on
   `ℤ⁴`:** Prokhorov tightness and uniform exponential integrability extract translation- and
   4-axis reflection-invariant Borel probability measures `μ_inf` on
   `PlaquetteConfigZ4 = (ℤ⁴ → Fin 4 → Fin 4 → ℝ)` (enjoying full hypercubic `S₄` axis-permutation
   invariance on isotropic torus sequences) with convergence of all `m`-point polynomial plaquette
   Schwinger functions (`∀ m : ℕ`) and Laplace generating functionals, sub-Gaussian free-Maxwell
   domination `∫ exp⟨c, F⟩ ∂μ_inf ≤ exp((1 / 2) Q_{free,ℤ⁴}(c))`, almost-sure antisymmetry and
   exact lattice Bianchi identities, **unconditional all-coupling (`∀ e_{0,n} ∈ (0, ∞)`, including
   `e_{0,n} → 0⁺` and `e_{0,n} → +∞`) and all-parameter (`∀ κ_n ∈ ℝ`, `∀ m_{0,n} ≥ 0`) total and
   isotropic single-plaquette variance lower bounds**, sharp factor-`1` covariance domination
   `≤ Q_{free,ℤ⁴}(c)` (`|S^∞| ≤ 1 / 2`, `ℓ²(ℤ⁴)` single-plane norm `≤ 1`, exact factor-`1 / 2`
   box-average variance decay `≤ (1 / 2)(2R + 1)⁻⁴`, **unconditional `ℤ⁴` Fejér momentum-space
   spectral domination** `0 ≤ Ŝ^∞_R(q; ω) ≤ ⟨ω, P_Max(q) ω⟩ + o_R(1)` at each fixed nonzero lattice
   4-momentum `0 < |q̂|²`, and — across the subcritical massive Wilson domain `|κ_n| ≤ κ_max < 1 / 8`
   and all positive-mass staggered domains `0 < m_min ≤ m_{0,n}` on arbitrary anisotropic tori —
   **global two-sided `ℤ⁴` free-Maxwell covariance comparison, fixed-nonzero-momentum Fejér
   lower bounds, and quantitative Dyson–Schwinger–Stein Fourier/Laplace generating-functional
   Gaussian proximity bounds** (`HasTwoSidedInfraredPlaquetteEquivalence S_inf (1 + c_F e_max²)⁻¹`
   with Frobenius–Parseval constants `c_W = O(κ_max² (1 - 8 κ_max)⁻⁴)` and
   `c_stag = 24 (m_min + 8)² m_min⁻⁴ Nf = O(m_min⁻²)` as `m_min → +∞`, yielding a momentum-uniform
   lower bound on the iterated infrared `liminf` without assuming a scalar photon-pole residue limit
   and forcing exact Gaussian free-Maxwell generating functionals across weak-charge `e_{0,n} → 0⁺`
   and Appelquist–Carazzone heavy-fermion `κ_n → 0` / `m_{0,n} → +∞` limits), and full non-linear
   four-axis Osterwalder–Schrader link-reflection positivity on `ℤ⁴`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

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
`x_0 = L_0 - 1` to `0`, `+1` on all other links; Lüscher 1990, Section 2.1; Schierholz
`DESY 90-118`, Section 2, Eq. (2.3)). -/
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
non-compact Wilson-fermion lattice QED (Lüscher 1990, Eq. (2.4)). -/
def wilsonBoltzmannWeight (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  Real.exp (-(maxwellAction A + gaugeFixingAction ξ₀ A)) *
    (((wilsonDiracMatrix L κ e₀ A).det ^ nf).re)

/-- Partition function of `n_f`-flavor non-compact Wilson-fermion lattice QED on `Site4D L`. -/
def wilsonPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ) : ℝ :=
  ∫ A in zeroModeDomain L e₀, wilsonBoltzmannWeight L nf κ e₀ ξ₀ A

/-- External-field-shifted Wilson QED partition function coupling fermions to `A + h` while keeping
the dynamical Maxwell-Gaussian measure centered at `A = 0`. -/
def wilsonShiftedPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (h : NoncompactGaugeConfig L) : ℝ :=
  ∫ A in zeroModeDomain L e₀,
    freeMaxwellBoltzmannWeight L ξ₀ A *
      (((wilsonDiracMatrix L κ e₀ (fun e => A e + h e)).det ^ nf).re)

/-- Normalized fermionic effective partition ratio `Z_{QED,L} / Z_{free,L}` for Wilson lattice QED. -/
def wilsonPartitionRatio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ) : ℝ :=
  wilsonPartitionFunction L nf κ e₀ ξ₀ / freeMaxwellPartitionFunction L e₀ ξ₀

/-- Zero-coupling (`e₀ → 0⁺`) flat harmonic-holonomy average of `Re(det D_W^{n_f})` over `[0, 2π)^4`. -/
def wilsonZeroModeAverage (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ : ℝ) : ℝ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) *
    ∫ φ in Set.pi Set.univ (fun _ : Fin 4 => Set.Ico (0 : ℝ) (2 * Real.pi)),
      (((wilsonDiracMatrix L κ 1 (fun p => φ p.2 / (L p.2 : ℝ))).det ^ nf).re)

/-- Polyakov-zero-mode-averaged Wilson fermion determinant in an arbitrary inhomogeneous external
background gauge field `h : NoncompactGaugeConfig L`. -/
def wilsonShiftedZeroModeAverage (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ : ℝ)
    (h : NoncompactGaugeConfig L) : ℝ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) *
    ∫ φ in Set.pi Set.univ (fun _ : Fin 4 => Set.Ico (0 : ℝ) (2 * Real.pi)),
      (((wilsonDiracMatrix L κ 1 (fun p => h p + φ p.2 / (L p.2 : ℝ))).det ^ nf).re)

/-- Strong-coupling (`e₀ → +∞` / `β = 0`) independent compact `U(1)` link-Haar expectation of
`Re(det D_W^{n_f})` over `[0, 2π)^{Link4D L}`. -/
def wilsonCompactHaarPartition (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ : ℝ) : ℝ :=
  (((2 * Real.pi) ^ Fintype.card (Link4D L))⁻¹ : ℝ) *
    ∫ θ in Set.pi Set.univ (fun _ : Link4D L => Set.Ico (0 : ℝ) (2 * Real.pi)),
      (((wilsonDiracMatrix L κ 1 θ).det ^ nf).re)

/-- Normalized Euclidean expectation `<O>` in `n_f`-flavor non-compact Wilson lattice QED. -/
def wilsonExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  (∫ A in zeroModeDomain L e₀, wilsonBoltzmannWeight L nf κ e₀ ξ₀ A * O A) /
    wilsonPartitionFunction L nf κ e₀ ξ₀

/-- Brillouin-zone-averaged Maxwell energy ratio `Z̄_{3,L}(e₀) = E_{QED,L}[S_Max] / E_{free,L}[S_Max]`
in `n_f`-flavor non-compact Wilson lattice QED. -/
def wilsonMaxwellEnergyRatio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ maxwellAction / freeMaxwellExpectation L e₀ ξ₀ maxwellAction

/-- All-coupling (`∀ e₀ > 0`) and all-hopping (`∀ κ ∈ ℝ`) strictly positive lower bound on
`wilsonMaxwellEnergyRatio L (2 * Nf) κ e₀ ξ₀`, obtained via free-Maxwell MGF Jensen comparison
against the universal Hadamard-to-Haar ratio bound `(1 + 8|κ|)^{8 Nf |Λ|} / Z_{Haar,L} ≤ 18^{8 Nf |Λ|}`
(or via rescaled-Maxwell monotonicity `e₁² Z̄_{3,L}(e₁) ≤ e₂² Z̄_{3,L}(e₂)`). -/
def wilsonUniformMaxwellRatioLowerBound (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) : ℝ :=
  Real.exp
    (-1 - ((16 * Real.log 18) / 3 : ℝ) *
      ((Fintype.card (Site4D L) : ℝ) / ((Fintype.card (Site4D L) : ℝ) - 1)) * (Nf : ℝ))

/-- Infinite-volume (`|Λ| → ∞`) all-coupling (`∀ e_{0,n} > 0`) and all-hopping (`∀ κ_n ∈ ℝ`)
strictly positive lower bound on the `ℤ⁴` Maxwell energy ratio `(1 / 6) ∑_{μ,ν} S^∞_{μν,μν}(0)` for
`2 Nf`-flavor Wilson lattice QED. -/
def wilsonInfiniteVolumeMaxwellLowerBound (Nf : ℕ) : ℝ :=
  Real.exp (-1 - ((16 * Real.log 18) / 3 : ℝ) * (Nf : ℝ))

/-- Explicit closed-form massive vacuum-polarization upper constant
`c_W(Nf, κ_max) = O(κ_max² (1 - 8 κ_max)⁻⁴)` for `2 Nf`-flavor Wilson lattice QED in the
subcritical massive regime `0 ≤ κ_max < 1 / 8` (vanishing quadratically at `κ_max = 0`), obtained
via 4-line Pythagorean Combes–Thomas column-Frobenius Parseval and Bernoulli domination and
governing the global two-sided `ℤ⁴` plaquette covariance and generating-functional bounds. -/
def wilsonInfraredVacuumPolarizationConst (Nf : ℕ) (κ_max : ℝ) : ℝ :=
  (96 * (8 * κ_max) ^ 2 * (1 + 8 * κ_max) ^ 2 / (1 - 8 * κ_max) ^ 4) * (Nf : ℝ)

/-- Kogut–Susskind staggered Dirac sign `η_μ(x) = (-1)^{∑_{ν < μ} x_ν}`
(Salmhofer–Seiler, Commun. Math. Phys. **139** (1991), 395–431, Section 2; Schierholz
`DESY 90-118`, Section 2, Eq. (2.2)). -/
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
`Nf`-species non-compact staggered lattice QED. -/
def staggeredBoltzmannWeight (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (A : NoncompactGaugeConfig L) : ℝ :=
  Real.exp (-(maxwellAction A + gaugeFixingAction ξ₀ A)) *
    (((staggeredDiracMatrix L m₀ e₀ A).det ^ Nf).re)

/-- Partition function of `Nf`-species non-compact staggered lattice QED on `Site4D L`. -/
def staggeredPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ) : ℝ :=
  ∫ A in zeroModeDomain L e₀, staggeredBoltzmannWeight L Nf m₀ e₀ ξ₀ A

/-- External-field-shifted staggered QED partition function coupling fermions to `A + h` while
keeping the dynamical Maxwell-Gaussian measure centered at `A = 0`. -/
def staggeredShiftedPartitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (h : NoncompactGaugeConfig L) : ℝ :=
  ∫ A in zeroModeDomain L e₀,
    freeMaxwellBoltzmannWeight L ξ₀ A *
      (((staggeredDiracMatrix L m₀ e₀ (fun e => A e + h e)).det ^ Nf).re)

/-- Normalized fermionic effective partition ratio `Z_{QED,L} / Z_{free,L}` for staggered lattice QED. -/
def staggeredPartitionRatio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ) : ℝ :=
  staggeredPartitionFunction L Nf m₀ e₀ ξ₀ / freeMaxwellPartitionFunction L e₀ ξ₀

/-- Zero-coupling (`e₀ → 0⁺`) flat harmonic-holonomy average of `Re(det(D_stag + m₀ I)^{Nf})`
over `[0, 2π)^4`. -/
def staggeredZeroModeAverage (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ : ℝ) : ℝ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) *
    ∫ φ in Set.pi Set.univ (fun _ : Fin 4 => Set.Ico (0 : ℝ) (2 * Real.pi)),
      (((staggeredDiracMatrix L m₀ 1 (fun p => φ p.2 / (L p.2 : ℝ))).det ^ Nf).re)

/-- Polyakov-zero-mode-averaged staggered fermion determinant in an arbitrary inhomogeneous external
background gauge field `h : NoncompactGaugeConfig L`. -/
def staggeredShiftedZeroModeAverage (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ : ℝ)
    (h : NoncompactGaugeConfig L) : ℝ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) *
    ∫ φ in Set.pi Set.univ (fun _ : Fin 4 => Set.Ico (0 : ℝ) (2 * Real.pi)),
      (((staggeredDiracMatrix L m₀ 1 (fun p => h p + φ p.2 / (L p.2 : ℝ))).det ^ Nf).re)

/-- Strong-coupling (`e₀ → +∞` / `β = 0`) independent compact `U(1)` link-Haar monomer-dimer
partition expectation of `Re(det(D_stag + m₀ I)^{Nf})` over `[0, 2π)^{Link4D L}`
(Salmhofer–Seiler 1991, Section 2). -/
def staggeredCompactHaarPartition (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ : ℝ) : ℝ :=
  (((2 * Real.pi) ^ Fintype.card (Link4D L))⁻¹ : ℝ) *
    ∫ θ in Set.pi Set.univ (fun _ : Link4D L => Set.Ico (0 : ℝ) (2 * Real.pi)),
      (((staggeredDiracMatrix L m₀ 1 θ).det ^ Nf).re)

/-- Normalized Euclidean expectation `<O>` in `Nf`-species non-compact staggered lattice QED. -/
def staggeredExpectation (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (O : NoncompactGaugeConfig L → ℝ) : ℝ :=
  (∫ A in zeroModeDomain L e₀, staggeredBoltzmannWeight L Nf m₀ e₀ ξ₀ A * O A) /
    staggeredPartitionFunction L Nf m₀ e₀ ξ₀

/-- Brillouin-zone-averaged Maxwell energy ratio `Z̄_{3,L}(e₀) = E_{QED,L}[S_Max] / E_{free,L}[S_Max]`
in `Nf`-species non-compact staggered lattice QED. -/
def staggeredMaxwellEnergyRatio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ maxwellAction / freeMaxwellExpectation L e₀ ξ₀ maxwellAction

/-- All-coupling (`∀ e₀ > 0`) and all-nonnegative-mass (`∀ m₀ ≥ 0`, including `m₀ = 0`, `Nf = 1`)
strictly positive lower bound on `staggeredMaxwellEnergyRatio L Nf m₀ e₀ ξ₀`, obtained via
free-Maxwell MGF Jensen comparison against the Rossi–Wolff / Hadamard ratio bound
`(m₀² + 4)^{Nf (|Λ| / 2)} / Z_{Haar,L} ≤ 4^{Nf |Λ|}` (or via rescaled-Maxwell monotonicity
`e₁² Z̄_{3,L}(e₁) ≤ e₂² Z̄_{3,L}(e₂)`). -/
def staggeredUniformMaxwellRatioLowerBound (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) : ℝ :=
  Real.exp
    (-1 - ((4 * Real.log 2) / 3 : ℝ) *
      ((Fintype.card (Site4D L) : ℝ) / ((Fintype.card (Site4D L) : ℝ) - 1)) * (Nf : ℝ))

/-- Infinite-volume (`|Λ| → ∞`) all-coupling (`∀ e_{0,n} > 0`) and all-nonnegative-mass
(`∀ m_{0,n} ≥ 0`, including `m_{0,n} = 0`) strictly positive lower bound on the `ℤ⁴` Maxwell energy
ratio `(1 / 6) ∑_{μ,ν} S^∞_{μν,μν}(0)` for `Nf`-species staggered lattice QED. -/
def staggeredInfiniteVolumeMaxwellLowerBound (Nf : ℕ) : ℝ :=
  Real.exp (-1 - ((4 * Real.log 2) / 3 : ℝ) * (Nf : ℝ))

/-- Explicit closed-form massive vacuum-polarization upper constant
`c_stag(Nf, m_min) = 24 (m_min + 8)² m_min⁻⁴ Nf` for `Nf`-species staggered lattice QED
(`m_min > 0`, scaling as `O(m_min⁻⁴)` for small mass and vanishing as `O(m_min⁻²) → 0` in the
Appelquist–Carazzone heavy-fermion limit `m_min → +∞`), obtained from periodic-tent Combes–Thomas
column-Frobenius Parseval and Bernoulli domination and governing the global two-sided `ℤ⁴`
plaquette covariance and generating-functional bounds. -/
def staggeredInfraredVacuumPolarizationConst (Nf : ℕ) (m_min : ℝ) : ℝ :=
  (24 * (m_min + 8) ^ 2 / m_min ^ 4) * (Nf : ℝ)

/-- Full 4D Fourier character `exp(-2π i ∑_{μ : Fin 4} q_μ x_μ / L_μ)` on `Site4D L`. -/
def fullMomentumPhase {L : Fin 4 → ℕ} (q : Fin 4 → ℤ) (x : Site4D L) : ℂ :=
  Complex.exp
    (-((2 * Real.pi *
        ∑ μ : Fin 4, ((q μ : ℝ) * ((x μ).val : ℝ)) / (L μ : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Squared lattice momentum `k̂_{⊥α}² = ∑_{ν ≠ α} 4 sin²(π k_ν / L_ν)` transverse to axis `α`. -/
def axisMomentumSq (L : Fin 4 → ℕ) (α : Fin 4) (k : Fin 4 → ℤ) : ℝ :=
  ∑ ν ∈ Finset.univ.filter (· ≠ α),
    4 * (Real.sin (Real.pi * (k ν : ℝ) / (L ν : ℝ))) ^ 2

/-- Lattice Gauss / Ampère–Maxwell divergence `∑_{ν ≠ α} ∂_ν^* F_{αν}(x)` along the 3D hyperplane
transverse to axis `α ∈ Fin 4`. -/
def axisFluxDiv {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) (α : Fin 4) (x : Site4D L) : ℝ :=
  ∑ ν ∈ Finset.univ.filter (· ≠ α), bwdDiff ν (fun y => fieldStrength A α ν y) x

/-- Full 4D Brillouin-zone axis-longitudinal photon flux mode `Ê_∥^{(α)}(q)` at arbitrary
4-momentum `q : Fin 4 → ℤ` (including static `q α = 0`, Nyquist `2 q α = L α`, and off-axis
modes), normalized to unit free-Maxwell variance whenever `0 < axisMomentumSq L α q`. -/
def fullMomentumAxisFluxMode {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (α : Fin 4) (q : Fin 4 → ℤ)
    (A : NoncompactGaugeConfig L) : ℂ :=
  ((1 / Real.sqrt (axisMomentumSq L α q * (Fintype.card (Site4D L) : ℝ)) : ℝ) : ℂ) *
    ∑ x : Site4D L, ((axisFluxDiv A α x : ℝ) : ℂ) * fullMomentumPhase q x

/-- Full 4-momentum axis-`α` photon screening factor `E_{QED,L}[|Ê_∥^{(α)}(q)|²]` in Wilson QED
(specializing at `q α = 0` to static screening `Z_3^{(α)}` of Lüscher 1990, Eqs. (3.11)–(3.21)). -/
def wilsonFullMomentumAxisZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ)
    (α : Fin 4) (q : Fin 4 → ℤ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ (fun A => Complex.normSq (fullMomentumAxisFluxMode α q A))

/-- Full 4-momentum axis-`α` photon screening factor `E_{QED,L}[|Ê_∥^{(α)}(q)|²]` in staggered QED. -/
def staggeredFullMomentumAxisZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ)
    (α : Fin 4) (q : Fin 4 → ℤ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => Complex.normSq (fullMomentumAxisFluxMode α q A))

/-- Volume-, hopping-, mass-, and flavor-independent strictly positive lower bound on every
single-plaquette field-strength variance `E_{QED,L}[F_{μν}(x)²]` (`μ ≠ ν`, `L_μ ≥ 4`), obtained by
conditioning along the periodic zero-divergence 4-link plaquette loop fiber of period `8π / e₀`. -/
def plaquetteVarianceLowerBound (e_min : ℝ) : ℝ :=
  (1 / 36 : ℝ) * Real.exp (-17 * (max (2 : ℝ) (8 * Real.pi / e_min)) ^ 2)

/-- Canonical projection `ℤ⁴ → Site4D L` onto the finite 4D periodic torus. -/
def torusSiteOfZ4 (L : Fin 4 → ℕ) (x : SiteZ4) : Site4D L :=
  fun μ => (x μ : ZMod (L μ))

/-- Backward unit lattice shift `x - e_μ` on `ℤ⁴`. -/
def unshiftSiteZ4 (x : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  Function.update x μ (x μ - 1)

/-- Forward lattice difference `∂_μ g(x) = g(x + e_μ) - g(x)` on `ℤ⁴`. -/
def fwdDiffZ4 (μ : Fin 4) (g : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  g (shiftSiteZ4 x μ) - g x

/-- Link-reflection site involution `x_α ↦ 1 - x_α` across the midplane `x_α = 1 / 2` on `ℤ⁴`. -/
def linkReflectSiteZ4 (α : Fin 4) (x : SiteZ4) : SiteZ4 :=
  Function.update x α (1 - x α)

/-- Reflected base site of an oriented plaquette `(x, μ, ν)` across the link midplane `x_α = 1 / 2`
on `ℤ⁴`: `(1 - x_α) - 1 = -x_α` when `α ∈ {μ, ν}` and `1 - x_α` when `α ∉ {μ, ν}`. -/
def reflectedPlaquetteSiteZ4 (α μ ν : Fin 4) (x : SiteZ4) : SiteZ4 :=
  if α = μ ∨ α = ν then unshiftSiteZ4 (linkReflectSiteZ4 α x) α else linkReflectSiteZ4 α x

/-- Link-reflection sign of `F_{μν}` across the midplane `x_α = 1 / 2` (`-1` for electric-like
plaquettes with `α ∈ {μ, ν}`, `+1` for magnetic-like plaquettes with `α ∉ {μ, ν}`). -/
def reflectedPlaquetteSign (α μ ν : Fin 4) : ℝ :=
  if α = μ ∨ α = ν then -1 else 1

/-- Infinite-volume electromagnetic field-strength sample space `ℤ⁴ → Fin 4 → Fin 4 → ℝ` equipped
with its product Polish/Borel measurable structure. -/
abbrev PlaquetteConfigZ4 := SiteZ4 → Fin 4 → Fin 4 → ℝ

/-- Canonical periodic lift of a finite-torus gauge configuration `A : NoncompactGaugeConfig L` to
an infinite-volume field-strength configuration on `ℤ⁴`. -/
def torusPlaquetteConfigZ4 {L : Fin 4 → ℕ} (A : NoncompactGaugeConfig L) : PlaquetteConfigZ4 :=
  fun x μ ν => fieldStrength A μ ν (torusSiteOfZ4 L x)

/-- Spacetime lattice translation `(T_a F)(x, μ, ν) = F(x + a, μ, ν)` on `PlaquetteConfigZ4`. -/
def translatePlaquetteConfigZ4 (a : SiteZ4) (F : PlaquetteConfigZ4) : PlaquetteConfigZ4 :=
  fun x μ ν => F (x + a) μ ν

/-- Link-reflection involution `(Θ_α F)(x, μ, ν)` across the midplane `x_α = 1 / 2` on
`PlaquetteConfigZ4`. -/
def reflectPlaquetteConfigZ4 (α : Fin 4) (F : PlaquetteConfigZ4) : PlaquetteConfigZ4 :=
  fun x μ ν => reflectedPlaquetteSign α μ ν * F (reflectedPlaquetteSiteZ4 α μ ν x) μ ν

/-- Four-dimensional hypercubic axis-permutation action `(σ · F)(x, μ, ν) = F(x ∘ σ⁻¹, σ μ, σ ν)`
on `PlaquetteConfigZ4`, matching `pullSpacetimePerm` in
`TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction`. -/
def permPlaquetteConfigZ4 (σ : Equiv.Perm (Fin 4)) (F : PlaquetteConfigZ4) : PlaquetteConfigZ4 :=
  fun x μ ν => F (fun γ => x (σ.symm γ)) (σ μ) (σ ν)

/-- Finitely supported linear pairing `⟨c, F⟩ = ∑_{x ∈ supp} ∑_{μ,ν} c(x, μ, ν) F_{μν}(x)` on
`PlaquetteConfigZ4`. -/
def plaquettePairingZ4 (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ)
    (F : PlaquetteConfigZ4) : ℝ :=
  ∑ x ∈ supp, ∑ μ : Fin 4, ∑ ν : Fin 4, c x μ ν * F x μ ν

/-- Bounded continuous complex cylinder observable on `PlaquetteConfigZ4` supported strictly in the
positive half-space `{ x ∈ ℤ⁴ : 1 ≤ x_α }` relative to the link midplane `x_α = 1 / 2`. -/
def IsPositiveHalfCylinderZ4 (α : Fin 4) (supp : Finset SiteZ4)
    (Φ : PlaquetteConfigZ4 → ℂ) : Prop :=
  (∀ x ∈ supp, (1 : ℤ) ≤ x α) ∧
  Continuous Φ ∧
  (∃ B : ℝ, ∀ F : PlaquetteConfigZ4, ‖Φ F‖ ≤ B) ∧
  (∀ F₁ F₂ : PlaquetteConfigZ4,
    (∀ x ∈ supp, ∀ μ ν : Fin 4, F₁ x μ ν = F₂ x μ ν) → Φ F₁ = Φ F₂)

/-- Hypercubic box `[-R, R]⁴ ⊂ ℤ⁴` of side length `2 R + 1` and cardinality `(2 R + 1)⁴`. -/
def hypercubeBoxZ4 (R : ℕ) : Finset SiteZ4 :=
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ))

/-- Continuum 4D Brillouin zone `[-π, π]⁴ ⊂ ℝ⁴`. -/
def brillouinZone4D : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-Real.pi) Real.pi)

/-- Lattice momentum wavevector `q̂_μ = exp(i q_μ) - 1` at `q ∈ [-π, π]⁴`. -/
def brillouinWavehat (q : Fin 4 → ℝ) (μ : Fin 4) : ℂ :=
  Complex.exp (((q μ : ℝ) : ℂ) * Complex.I) - 1

/-- Continuum-momentum squared lattice Laplacian symbol `|q̂|² = ∑_{μ=0}^3 4 sin²(q_μ / 2)`. -/
def brillouinMomentumSq (q : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, 4 * (Real.sin (q μ / 2)) ^ 2

/-- Antisymmetrized Fourier transform `∑_{x ∈ supp} (c(x, μ, ν) - c(x, ν, μ)) exp(-i q · x)` of a
finitely supported plaquette test tensor on `ℤ⁴`. -/
def antisymPlaquetteFourierZ4 (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ)
    (q : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  ∑ x ∈ supp,
    (((c x μ ν - c x ν μ : ℝ) : ℂ) *
      Complex.exp (-((∑ γ : Fin 4, q γ * (x γ : ℝ) : ℝ) : ℂ) * Complex.I))

/-- Exact infinite-volume `ℤ⁴` free-Maxwell plaquette covariance quadratic form
`Q_{free,ℤ⁴}(supp, c) = (2π)⁻⁴ ∫_{[-π,π]⁴} |q̂|⁻² ∑_ν |∑_μ conj(q̂_μ) Z_{μν}(q)|² dq`. -/
def freeMaxwellZ4QuadraticForm (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) *
    ∫ q in brillouinZone4D,
      (1 / brillouinMomentumSq q) *
        ∑ ν : Fin 4,
          Complex.normSq
            (∑ μ : Fin 4, star (brillouinWavehat q μ) * antisymPlaquetteFourierZ4 supp c q μ ν)

/-- Pointwise 4D Brillouin-zone transverse free-Maxwell plaquette projection symbol
`⟨ω, P_Max(q) ω⟩ = |q̂|⁻² ∑_ν |∑_μ conj(q̂_μ) (ω_{μν} - ω_{νμ})|²` at lattice 4-momentum `q ∈ ℝ⁴`
for any real two-index polarization tensor `ω : Fin 4 → Fin 4 → ℝ`. -/
def freeMaxwellSymbolZ4 (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / brillouinMomentumSq q) *
    ∑ ν : Fin 4,
      Complex.normSq
        (∑ μ : Fin 4, star (brillouinWavehat q μ) * (((ω μ ν - ω ν μ : ℝ) : ℂ)))

/-- Infinite-volume `ℤ⁴` Fejér wavepacket momentum-space plaquette susceptibility
`(2R + 1)⁻⁴ ∑_{x,y ∈ [-R,R]⁴} ∑_{μ,ν,ρ,σ} ω_{μν} ω_{ρσ} cos(q · (x - y)) S(x - y)` at 4-momentum
`q ∈ ℝ⁴` and box radius `R : ℕ`. -/
def fejerMomentumPlaquetteZ4
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → SiteZ4 → ℝ)
    (R : ℕ) (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / ((2 * (R : ℝ) + 1) ^ 4)) *
    ∑ x ∈ hypercubeBoxZ4 R, ∑ y ∈ hypercubeBoxZ4 R,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        ω μ ν * ω ρ σ *
          Real.cos (∑ γ : Fin 4, q γ * ((x γ - y γ : ℤ) : ℝ)) *
          S μ ν ρ σ (x - y)

/-- Global two-sided infinite-volume `ℤ⁴` free-Maxwell plaquette covariance comparison and
fixed-nonzero-momentum Fejér lower bound with momentum-independent constant `z3_ir ∈ (0, 1]`:
- `z3_ir * Q_{free,ℤ⁴}(supp, c) ≤ Q_{QED}^∞(supp, c)` across all finite supports `supp ⊂ ℤ⁴` and
  all plaquette test tensors `c`;
- `z3_ir * ⟨ω, P_Max(q) ω⟩ - ε ≤ Ŝ^∞_R(q; ω)` eventually as `R → ∞` at each fixed nonzero lattice
  4-momentum `0 < brillouinMomentumSq q` and polarization tensor `ω` (where the threshold radius
  may depend on `(q, ω, ε)`, while the constant `z3_ir` is independent of `q`, bounding the
  iterated infrared `liminf` after `R → ∞` without assuming existence of a scalar `q → 0` residue). -/
def HasTwoSidedInfraredPlaquetteEquivalence
    (S_inf : Fin 4 → Fin 4 → Fin 4 → Fin 4 → SiteZ4 → ℝ) (z3_ir : ℝ) : Prop :=
  0 < z3_ir ∧
  z3_ir ≤ 1 ∧
  (∀ (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ),
    z3_ir * freeMaxwellZ4QuadraticForm supp c ≤
      ∑ x ∈ supp, ∑ y ∈ supp, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        c x μ ν * c y ρ σ * S_inf μ ν ρ σ (x - y)) ∧
  (∀ (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) (ε : ℝ),
    0 < brillouinMomentumSq q → 0 < ε →
    ∀ᶠ R in atTop,
      z3_ir * freeMaxwellSymbolZ4 q ω - ε ≤ fejerMomentumPlaquetteZ4 S_inf R q ω)

/-- Subsequential fixed-lattice-spacing four-dimensional infinite-volume (`L_0, L_1, L_2, L_3 → ∞`)
sub-Gaussian Osterwalder–Schrader Borel probability measure `μ_inf` on `PlaquetteConfigZ4` together
with its translation-invariant two-point Schwinger kernel `S_inf` satisfying:
- weak cylinder convergence, convergence of all `m`-point polynomial plaquette Schwinger functions
  (`∀ m : ℕ`), and convergence of all Laplace generating functionals;
- `ℤ⁴` spacetime translation invariance, 4-axis link-reflection invariance, and (on eventually
  isotropic torus sequences `∀ᶠ n in atTop, L_n(μ) = L_n(ν)`) full hypercubic `S₄` axis-permutation
  invariance of `μ_inf`;
- `μ_inf`-almost-sure antisymmetry and exact lattice Bianchi identities;
- sub-Gaussian free-Maxwell Laplace generating-functional domination
  `∫ exp⟨c, F⟩ ∂μ_inf ≤ exp((1 / 2) Q_{free,ℤ⁴}(supp, c))`;
- unconditional all-coupling (`∀ e_{0,n} ∈ (0, ∞)`, including `e_{0,n} → 0⁺` and `e_{0,n} → +∞`)
  and all-parameter total Maxwell energy non-degeneracy
  `3 * z3_min ≤ (1 / 2) ∑_{μ,ν} S_inf μ ν μ ν 0 ≤ 3` (and isotropic single-plaquette non-degeneracy
  `(1 / 2) * z3_min ≤ S_inf μ ν μ ν 0 ≤ 1 / 2` for every `μ ≠ ν`), together with anisotropic
  periodic-fiber lower bounds `plaquetteVarianceLowerBound e_min ≤ S_inf μ ν μ ν 0` whenever
  `∀ᶠ n in atTop, e_min ≤ e₀ n`;
- sharp factor-`1` global 4D Brillouin-zone free-Maxwell covariance domination
  `≤ freeMaxwellZ4QuadraticForm supp c`, `|S_inf| ≤ 1 / 2`, `ℓ²(ℤ⁴)` single-plane convolution norm
  `≤ 1`, exact factor-`1 / 2` box-average variance decay `≤ (1 / 2) * (2R + 1)⁻⁴`, unconditional
  `ℤ⁴` Fejér momentum-space spectral domination
  `0 ≤ fejerMomentumPlaquetteZ4 S_inf R q ω ≤ freeMaxwellSymbolZ4 q ω + o_R(1)` at each fixed
  nonzero lattice 4-momentum `0 < brillouinMomentumSq q`, and (unconditionally on arbitrary
  anisotropic torus sequences under massive subcritical/positive-mass hypotheses `z3_ir_valid`)
  **global two-sided `ℤ⁴` free-Maxwell covariance comparison, fixed-nonzero-momentum Fejér lower
  bounds, and quantitative Dyson–Schwinger–Stein characteristic & Laplace generating-functional
  Gaussian proximity bounds** (`HasTwoSidedInfraredPlaquetteEquivalence S_inf z3_ir`, forcing exact
  Gaussian free-Maxwell generating functionals across weak-charge `e_{0,n} → 0⁺` and
  Appelquist–Carazzone heavy-fermion `κ_n → 0` / `m_{0,n} → +∞` limits);
- full non-linear four-axis Osterwalder–Schrader link-reflection positivity on `ℤ⁴`. -/
def IsInfiniteVolumePlaquetteMeasureLimit (L : ℕ → Fin 4 → ℕ) (e₀ : ℕ → ℝ) (z3_min : ℝ)
    (z3_ir_valid : ℝ → Prop)
    (E_seq : ℕ → (PlaquetteConfigZ4 → ℝ) → ℝ) : Prop :=
  ∃ (φ : ℕ → ℕ) (μ_inf : Measure PlaquetteConfigZ4)
      (S_inf : Fin 4 → Fin 4 → Fin 4 → Fin 4 → SiteZ4 → ℝ),
    StrictMono φ ∧
    IsProbabilityMeasure μ_inf ∧
    (∀ (supp : Finset SiteZ4) (G : PlaquetteConfigZ4 → ℝ),
      Continuous G →
      (∃ B : ℝ, ∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
      (∀ F₁ F₂ : PlaquetteConfigZ4,
        (∀ x ∈ supp, ∀ μ ν : Fin 4, F₁ x μ ν = F₂ x μ ν) → G F₁ = G F₂) →
      Tendsto (fun j => E_seq (φ j) G) atTop (𝓝 (∫ F, G F ∂μ_inf))) ∧
    (∀ (m : ℕ) (pts : Fin m → SiteZ4 × Fin 4 × Fin 4),
      Integrable (fun F : PlaquetteConfigZ4 =>
        ∏ i : Fin m, F (pts i).1 (pts i).2.1 (pts i).2.2) μ_inf ∧
      Tendsto
        (fun j => E_seq (φ j) (fun F => ∏ i : Fin m, F (pts i).1 (pts i).2.1 (pts i).2.2))
        atTop
        (𝓝 (∫ F, (∏ i : Fin m, F (pts i).1 (pts i).2.1 (pts i).2.2) ∂μ_inf))) ∧
    (∀ a : SiteZ4, Measure.map (translatePlaquetteConfigZ4 a) μ_inf = μ_inf) ∧
    (∀ α : Fin 4, Measure.map (reflectPlaquetteConfigZ4 α) μ_inf = μ_inf) ∧
    ((∀ᶠ n in atTop, ∀ μ ν : Fin 4, L n μ = L n ν) →
      (∀ σ : Equiv.Perm (Fin 4), Measure.map (permPlaquetteConfigZ4 σ) μ_inf = μ_inf) ∧
      (∀ μ ν : Fin 4, μ ≠ ν →
        (1 / 2 : ℝ) * z3_min ≤ S_inf μ ν μ ν 0 ∧ S_inf μ ν μ ν 0 ≤ 1 / 2)) ∧
    (∀ (x : SiteZ4) (μ ν : Fin 4), ∀ᵐ F ∂μ_inf, F x ν μ = -F x μ ν) ∧
    (∀ (x : SiteZ4) (lam μ ν : Fin 4), ∀ᵐ F ∂μ_inf,
      fwdDiffZ4 lam (fun w => F w μ ν) x +
        fwdDiffZ4 μ (fun w => F w ν lam) x +
        fwdDiffZ4 ν (fun w => F w lam μ) x = 0) ∧
    (∀ (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ),
      Integrable (fun F : PlaquetteConfigZ4 => Real.exp (plaquettePairingZ4 supp c F)) μ_inf ∧
      Tendsto
        (fun j => E_seq (φ j) (fun F => Real.exp (plaquettePairingZ4 supp c F)))
        atTop
        (𝓝 (∫ F, Real.exp (plaquettePairingZ4 supp c F) ∂μ_inf)) ∧
      (∫ F, Real.exp (plaquettePairingZ4 supp c F) ∂μ_inf) ≤
        Real.exp ((1 / 2 : ℝ) * freeMaxwellZ4QuadraticForm supp c)) ∧
    (∀ (μ ν ρ σ : Fin 4) (x y : SiteZ4),
      (∫ F, F x μ ν * F y ρ σ ∂μ_inf) = S_inf μ ν ρ σ (x - y)) ∧
    (∀ (μ ν ρ σ : Fin 4) (z : SiteZ4), |S_inf μ ν ρ σ z| ≤ 1 / 2) ∧
    (0 < z3_min ∧
      3 * z3_min ≤ (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, S_inf μ ν μ ν 0 ∧
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, S_inf μ ν μ ν 0 ≤ 3) ∧
    (∀ (e_min : ℝ), 0 < e_min → (∀ᶠ n in atTop, e_min ≤ e₀ n) →
      ∀ (μ ν : Fin 4), μ ≠ ν →
        0 < plaquetteVarianceLowerBound e_min ∧
        plaquetteVarianceLowerBound e_min ≤ S_inf μ ν μ ν 0) ∧
    (∀ (μ ν ρ σ : Fin 4) (z : SiteZ4),
      S_inf ν μ ρ σ z = -S_inf μ ν ρ σ z ∧
      S_inf μ ν σ ρ z = -S_inf μ ν ρ σ z ∧
      S_inf ρ σ μ ν (-z) = S_inf μ ν ρ σ z) ∧
    (∀ (lam μ ν ρ σ : Fin 4) (z : SiteZ4),
      fwdDiffZ4 lam (fun w => S_inf μ ν ρ σ w) z +
        fwdDiffZ4 μ (fun w => S_inf ν lam ρ σ w) z +
        fwdDiffZ4 ν (fun w => S_inf lam μ ρ σ w) z = 0) ∧
    (∀ (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ),
      0 ≤ ∑ x ∈ supp, ∑ y ∈ supp, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            c x μ ν * c y ρ σ * S_inf μ ν ρ σ (x - y) ∧
      (∑ x ∈ supp, ∑ y ∈ supp, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          c x μ ν * c y ρ σ * S_inf μ ν ρ σ (x - y)) ≤
        freeMaxwellZ4QuadraticForm supp c) ∧
    (∀ (μ ν : Fin 4) (supp : Finset SiteZ4) (g : SiteZ4 → ℝ),
      0 ≤ ∑ x ∈ supp, ∑ y ∈ supp, g x * g y * S_inf μ ν μ ν (x - y) ∧
      (∑ x ∈ supp, ∑ y ∈ supp, g x * g y * S_inf μ ν μ ν (x - y)) ≤
        ∑ x ∈ supp, (g x) ^ 2) ∧
    (∀ (μ ν : Fin 4) (R : ℕ),
      0 ≤ (1 / ((2 * (R : ℝ) + 1) ^ 8)) *
            ∑ x ∈ hypercubeBoxZ4 R, ∑ y ∈ hypercubeBoxZ4 R, S_inf μ ν μ ν (x - y) ∧
      ((1 / ((2 * (R : ℝ) + 1) ^ 8)) *
          ∑ x ∈ hypercubeBoxZ4 R, ∑ y ∈ hypercubeBoxZ4 R, S_inf μ ν μ ν (x - y)) ≤
        (1 / 2 : ℝ) / ((2 * (R : ℝ) + 1) ^ 4)) ∧
    (∀ (R : ℕ) (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ),
      0 ≤ fejerMomentumPlaquetteZ4 S_inf R q ω) ∧
    (∀ (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) (ε : ℝ),
      0 < brillouinMomentumSq q → 0 < ε →
      ∀ᶠ R in atTop, fejerMomentumPlaquetteZ4 S_inf R q ω ≤ freeMaxwellSymbolZ4 q ω + ε) ∧
    (∀ z3_ir : ℝ, z3_ir_valid z3_ir →
      HasTwoSidedInfraredPlaquetteEquivalence S_inf z3_ir ∧
      ∀ (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ),
        |(∫ F, Real.cos (plaquettePairingZ4 supp c F) ∂μ_inf) -
            Real.exp (-(1 / 2 : ℝ) * freeMaxwellZ4QuadraticForm supp c)| ≤
          Real.sqrt (((1 - z3_ir) / z3_ir) * freeMaxwellZ4QuadraticForm supp c) ∧
        Real.exp ((1 / 2 : ℝ) * freeMaxwellZ4QuadraticForm supp c) -
            Real.exp (freeMaxwellZ4QuadraticForm supp c) *
              Real.sqrt (((1 - z3_ir) / z3_ir) * freeMaxwellZ4QuadraticForm supp c) ≤
          ∫ F, Real.exp (plaquettePairingZ4 supp c F) ∂μ_inf) ∧
    (∀ (α : Fin 4) (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ),
      IsPositiveHalfCylinderZ4 α supp Φ →
      0 ≤ (∫ F, (star (Φ (reflectPlaquetteConfigZ4 α F)) * Φ F).re ∂μ_inf) ∧
      (∫ F, (star (Φ (reflectPlaquetteConfigZ4 α F)) * Φ F).im ∂μ_inf) = 0)

/-- Assumption-free all-coupling (`∀ e₀ > 0`) and all-hopping (`∀ κ ∈ ℝ`, covering the entire chiral
critical curve `κ = κ_c(e₀) ∈ [1 / 8, 1 / 4]` and supercritical regime) external-field partition
Gaussian domination, Polyakov-averaged diamagnetic inequality, bare-charge partition-ratio
monotonicity with explicit top-winding/Neumann Haar lower bounds and Hadamard upper bounds,
rescaled-Maxwell monotonicity and all-coupling Maxwell-energy non-degeneracy, exact sub-Gaussian
free-Maxwell Laplace generating-functional domination, **sharp factor-`1` global `6|Λ|`-dimensional
field-strength covariance domination** (`Cov_{QED,L}(F) ⪯ Cov_{free,L}(F)`), uniform
single-plaquette variance lower bounds, isotropic hypercubic `S₄` symmetry, finite-torus non-linear
four-axis Osterwalder–Schrader link-reflection positivity, and subsequential fixed-spacing 4D
infinite-volume (`ℤ⁴`) sub-Gaussian Osterwalder–Schrader Borel probability measures and Fejér
momentum-space spectral domination for `2 Nf`-flavor non-compact Wilson lattice QED. -/
def Claim.wilson_chiral_critical_global_screening_and_infinite_volume : Prop :=
  (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (κ e₀ ξ₀ : ℝ), 0 < e₀ → 0 < ξ₀ →
        0 < freeMaxwellPartitionFunction L e₀ ξ₀ ∧
        0 < wilsonPartitionFunction L (2 * Nf) κ e₀ ξ₀ ∧
        (∀ ξ₁ : ℝ, 0 < ξ₁ →
          wilsonPartitionRatio L (2 * Nf) κ e₀ ξ₀ =
            wilsonPartitionRatio L (2 * Nf) κ e₀ ξ₁ ∧
          ∀ (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A)) =
              wilsonExpectation L (2 * Nf) κ e₀ ξ₁ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
        (∀ h : NoncompactGaugeConfig L,
          wilsonShiftedPartitionFunction L (2 * Nf) κ e₀ ξ₀ h ≤
            wilsonPartitionFunction L (2 * Nf) κ e₀ ξ₀ ∧
          wilsonShiftedZeroModeAverage L (2 * Nf) κ h ≤
            wilsonZeroModeAverage L (2 * Nf) κ) ∧
        ((16 * κ ^ 8) ^ (Nf * Fintype.card (Site4D L)) ≤
            wilsonCompactHaarPartition L (2 * Nf) κ ∧
          (|κ| < 1 / 8 →
            ((1 - 8 * |κ|) ^ 2) ^ (4 * Nf * Fintype.card (Site4D L)) ≤
              wilsonCompactHaarPartition L (2 * Nf) κ) ∧
          wilsonZeroModeAverage L (2 * Nf) κ ≤
            (1 + 8 * |κ|) ^ (8 * Nf * Fintype.card (Site4D L))) ∧
        (∀ (e₁ e₂ : ℝ), 0 < e₁ → e₁ ≤ e₂ →
          0 < wilsonCompactHaarPartition L (2 * Nf) κ ∧
          wilsonCompactHaarPartition L (2 * Nf) κ ≤
            wilsonPartitionRatio L (2 * Nf) κ e₂ ξ₀ ∧
          wilsonPartitionRatio L (2 * Nf) κ e₂ ξ₀ ≤
            wilsonPartitionRatio L (2 * Nf) κ e₁ ξ₀ ∧
          wilsonPartitionRatio L (2 * Nf) κ e₁ ξ₀ ≤
            wilsonZeroModeAverage L (2 * Nf) κ ∧
          e₁ ^ 2 * wilsonMaxwellEnergyRatio L (2 * Nf) κ e₁ ξ₀ ≤
            e₂ ^ 2 * wilsonMaxwellEnergyRatio L (2 * Nf) κ e₂ ξ₀) ∧
        (0 < wilsonUniformMaxwellRatioLowerBound L Nf ∧
          wilsonUniformMaxwellRatioLowerBound L Nf ≤
            wilsonMaxwellEnergyRatio L (2 * Nf) κ e₀ ξ₀ ∧
          wilsonMaxwellEnergyRatio L (2 * Nf) κ e₀ ξ₀ ≤ 1) ∧
        (∀ (f : Site4D L → Fin 4 → Fin 4 → ℝ),
          wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => Real.exp (fieldStrengthPairing f A)) ≤
            Real.exp
              ((1 / 2 : ℝ) *
                freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
          freeMaxwellExpectation L e₀ ξ₀ (fun A => Real.exp (fieldStrengthPairing f A)) =
            Real.exp
              ((1 / 2 : ℝ) *
                freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2))) ∧
        (∀ (f : Site4D L → Fin 4 → Fin 4 → ℝ),
          (0 < freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) →
            0 < wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
          wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) ≤
            freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
        (∀ (α : Fin 4) (q : Fin 4 → ℤ), 0 < axisMomentumSq L α q →
          0 < wilsonFullMomentumAxisZ3 L (2 * Nf) κ e₀ ξ₀ α q ∧
          wilsonFullMomentumAxisZ3 L (2 * Nf) κ e₀ ξ₀ α q ≤ 1) ∧
        (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
          0 < plaquetteVarianceLowerBound e₀ ∧
          plaquetteVarianceLowerBound e₀ ≤
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) ∧
          wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) ≤
            freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2)) ∧
        ((∀ μ ν : Fin 4, L μ = L ν) →
          (∀ (σ : Equiv.Perm (Fin 4)) (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀
                (fun A => G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A))) =
              wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
          (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) =
              (1 / 2 : ℝ) * (1 - 1 / (Fintype.card (Site4D L) : ℝ)) *
                wilsonMaxwellEnergyRatio L (2 * Nf) κ e₀ ξ₀)) ∧
        (∀ (α : Fin 4) (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ),
          IsPositiveHalfCylinderZ4 α supp Φ →
          (∀ x ∈ supp, x α < (2 * K α : ℤ)) →
          0 ≤ wilsonExpectation L (2 * Nf) κ e₀ ξ₀
                (fun A =>
                  (star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A))) *
                    Φ (torusPlaquetteConfigZ4 A)).re) ∧
          wilsonExpectation L (2 * Nf) κ e₀ ξ₀
            (fun A =>
              (star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A))) *
                Φ (torusPlaquetteConfigZ4 A)).im) = 0)) ∧
  (∀ (Nf : ℕ), 1 ≤ Nf →
    ∀ (K : ℕ → Fin 4 → ℕ) (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)],
      (∀ μ : Fin 4, Tendsto (fun n => K n μ) atTop atTop) →
      (∀ n : ℕ, ∀ μ : Fin 4, 1 ≤ K n μ ∧ L n μ = 4 * K n μ) →
      ∀ (κ e₀ ξ₀ : ℕ → ℝ),
        (∀ n : ℕ, 0 < e₀ n ∧ 0 < ξ₀ n) →
        IsInfiniteVolumePlaquetteMeasureLimit L e₀
          (wilsonInfiniteVolumeMaxwellLowerBound Nf)
          (fun z3_ir =>
            ∃ (κ_max e_max : ℝ), 0 ≤ κ_max ∧ κ_max < 1 / 8 ∧ 0 < e_max ∧
              (∀ᶠ n in atTop, |κ n| ≤ κ_max ∧ e₀ n ≤ e_max) ∧
              z3_ir = 1 / (1 + wilsonInfraredVacuumPolarizationConst Nf κ_max * e_max ^ 2))
          (fun n G =>
            wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
              (fun A => G (torusPlaquetteConfigZ4 A))))

/-- Assumption-free all-coupling (`∀ e₀ > 0`) and all-nonnegative-mass (`∀ m₀ ≥ 0`, explicitly
including the exact massless chiral limit `m₀ = 0` and single staggered species `Nf = 1`)
external-field partition Gaussian domination, Polyakov-averaged diamagnetic inequality, bare-charge
partition-ratio monotonicity with explicit Rossi–Wolff monomer-dimer Haar lower bounds and Hadamard
upper bounds, rescaled-Maxwell monotonicity and all-coupling Maxwell-energy non-degeneracy, exact
sub-Gaussian free-Maxwell Laplace generating-functional domination, **sharp factor-`1` global
`6|Λ|`-dimensional field-strength covariance domination** (`Cov_{QED,L}(F) ⪯ Cov_{free,L}(F)`),
uniform single-plaquette variance lower bounds, isotropic hypercubic `S₄` symmetry, finite-torus
non-linear four-axis Osterwalder–Schrader link-reflection positivity, and subsequential
fixed-spacing 4D infinite-volume (`ℤ⁴`) sub-Gaussian Osterwalder–Schrader Borel probability
measures and Fejér momentum-space spectral domination for `Nf`-species non-compact Kogut–Susskind
staggered lattice QED. -/
def Claim.staggered_chiral_limit_global_screening_and_infinite_volume : Prop :=
  (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (m₀ e₀ ξ₀ : ℝ), 0 ≤ m₀ → 0 < e₀ → 0 < ξ₀ →
        0 < freeMaxwellPartitionFunction L e₀ ξ₀ ∧
        0 < staggeredPartitionFunction L Nf m₀ e₀ ξ₀ ∧
        (∀ ξ₁ : ℝ, 0 < ξ₁ →
          staggeredPartitionRatio L Nf m₀ e₀ ξ₀ =
            staggeredPartitionRatio L Nf m₀ e₀ ξ₁ ∧
          ∀ (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A)) =
              staggeredExpectation L Nf m₀ e₀ ξ₁ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
        (∀ h : NoncompactGaugeConfig L,
          staggeredShiftedPartitionFunction L Nf m₀ e₀ ξ₀ h ≤
            staggeredPartitionFunction L Nf m₀ e₀ ξ₀ ∧
          staggeredShiftedZeroModeAverage L Nf m₀ h ≤
            staggeredZeroModeAverage L Nf m₀) ∧
        ((m₀ ^ 2 + 1 / 4) ^ (Nf * (Fintype.card (Site4D L) / 2)) ≤
            staggeredCompactHaarPartition L Nf m₀ ∧
          staggeredZeroModeAverage L Nf m₀ ≤
            (m₀ ^ 2 + 4) ^ (Nf * (Fintype.card (Site4D L) / 2))) ∧
        (∀ (e₁ e₂ : ℝ), 0 < e₁ → e₁ ≤ e₂ →
          0 < staggeredCompactHaarPartition L Nf m₀ ∧
          staggeredCompactHaarPartition L Nf m₀ ≤
            staggeredPartitionRatio L Nf m₀ e₂ ξ₀ ∧
          staggeredPartitionRatio L Nf m₀ e₂ ξ₀ ≤
            staggeredPartitionRatio L Nf m₀ e₁ ξ₀ ∧
          staggeredPartitionRatio L Nf m₀ e₁ ξ₀ ≤
            staggeredZeroModeAverage L Nf m₀ ∧
          e₁ ^ 2 * staggeredMaxwellEnergyRatio L Nf m₀ e₁ ξ₀ ≤
            e₂ ^ 2 * staggeredMaxwellEnergyRatio L Nf m₀ e₂ ξ₀) ∧
        (0 < staggeredUniformMaxwellRatioLowerBound L Nf ∧
          staggeredUniformMaxwellRatioLowerBound L Nf ≤
            staggeredMaxwellEnergyRatio L Nf m₀ e₀ ξ₀ ∧
          staggeredMaxwellEnergyRatio L Nf m₀ e₀ ξ₀ ≤ 1) ∧
        (∀ (f : Site4D L → Fin 4 → Fin 4 → ℝ),
          staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => Real.exp (fieldStrengthPairing f A)) ≤
            Real.exp
              ((1 / 2 : ℝ) *
                freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
          freeMaxwellExpectation L e₀ ξ₀ (fun A => Real.exp (fieldStrengthPairing f A)) =
            Real.exp
              ((1 / 2 : ℝ) *
                freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2))) ∧
        (∀ (f : Site4D L → Fin 4 → Fin 4 → ℝ),
          (0 < freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) →
            0 < staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
          staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) ≤
            freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
        (∀ (α : Fin 4) (q : Fin 4 → ℤ), 0 < axisMomentumSq L α q →
          0 < staggeredFullMomentumAxisZ3 L Nf m₀ e₀ ξ₀ α q ∧
          staggeredFullMomentumAxisZ3 L Nf m₀ e₀ ξ₀ α q ≤ 1) ∧
        (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
          0 < plaquetteVarianceLowerBound e₀ ∧
          plaquetteVarianceLowerBound e₀ ≤
            staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) ∧
          staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) ≤
            freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2)) ∧
        ((∀ μ ν : Fin 4, L μ = L ν) →
          (∀ (σ : Equiv.Perm (Fin 4)) (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            staggeredExpectation L Nf m₀ e₀ ξ₀
                (fun A => G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A))) =
              staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
          (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
            staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) =
              (1 / 2 : ℝ) * (1 - 1 / (Fintype.card (Site4D L) : ℝ)) *
                staggeredMaxwellEnergyRatio L Nf m₀ e₀ ξ₀)) ∧
        (∀ (α : Fin 4) (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ),
          IsPositiveHalfCylinderZ4 α supp Φ →
          (∀ x ∈ supp, x α < (2 * K α : ℤ)) →
          0 ≤ staggeredExpectation L Nf m₀ e₀ ξ₀
                (fun A =>
                  (star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A))) *
                    Φ (torusPlaquetteConfigZ4 A)).re) ∧
          staggeredExpectation L Nf m₀ e₀ ξ₀
            (fun A =>
              (star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A))) *
                Φ (torusPlaquetteConfigZ4 A)).im) = 0)) ∧
  (∀ (Nf : ℕ), 1 ≤ Nf →
    ∀ (K : ℕ → Fin 4 → ℕ) (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)],
      (∀ μ : Fin 4, Tendsto (fun n => K n μ) atTop atTop) →
      (∀ n : ℕ, ∀ μ : Fin 4, 1 ≤ K n μ ∧ L n μ = 4 * K n μ) →
      ∀ (m₀ e₀ ξ₀ : ℕ → ℝ),
        (∀ n : ℕ, 0 ≤ m₀ n ∧ 0 < e₀ n ∧ 0 < ξ₀ n) →
        IsInfiniteVolumePlaquetteMeasureLimit L e₀
          (staggeredInfiniteVolumeMaxwellLowerBound Nf)
          (fun z3_ir =>
            ∃ (m_min e_max : ℝ), 0 < m_min ∧ 0 < e_max ∧
              (∀ᶠ n in atTop, m_min ≤ m₀ n ∧ e₀ n ≤ e_max) ∧
              z3_ir = 1 / (1 + staggeredInfraredVacuumPolarizationConst Nf m_min * e_max ^ 2))
          (fun n G =>
            staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
              (fun A => G (torusPlaquetteConfigZ4 A))))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening

end
