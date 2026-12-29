module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Continuum `ℝ⁴` Ultraviolet-Cutoff-Removal Osterwalder–Schrader Schwinger Functionals, Asymptotic-Freedom UV Triviality, and Chiral-Critical Landau-Pole Screening Obstructions in QED₄

Formal statements for simultaneous thermodynamic and ultraviolet cutoff removal (`a_n → 0⁺`,
`a_n L_{n,μ} → +∞`, `L_{n,μ} = 4 * K_{n,μ} ≥ 4`) of four-dimensional non-compact Abelian lattice
Quantum Electrodynamics onto four-dimensional Euclidean spacetime `ℝ⁴` across the **unrestricted**
chiral-critical bare renormalization trajectories of both canonical fermion regularizations —
`2 Nf`-flavor Wilson-Dirac QED for arbitrary `(κ_n, e_{0,n}) ∈ ℝ × (0, ∞)` (including the entire
chiral critical curve `κ_n = κ_c(e_{0,n}) ∈ [1 / 8, 1 / 4]`) and `Nf`-species Kogut–Susskind
staggered QED for arbitrary `(m_{0,n}, e_{0,n}) ∈ [0, ∞) × (0, ∞)` (explicitly including the exact
massless chiral limit `m_{0,n} = 0`, single species `Nf = 1`, and physical-mass trajectories
`m_{0,n} = M_phys a_n → 0⁺`) — directly addressing Open Quantum Problems `OQP QF3`
(*Non-perturbative construction or ultraviolet-cutoff-removal triviality / Landau pole problem of
four-dimensional continuum Quantum Electrodynamics*) and advancing M. Lüscher, Nucl. Phys. B **341**
(1990), 341–357 (`DESY 90-005`), K. Osterwalder and R. Schrader, Commun. Math. Phys. **31** (1973),
83–112 and **42** (1975), 281–305, K. Osterwalder and E. Seiler, Ann. Phys. **110** (1978), 440–471,
D. Brydges, J. Fröhlich, and E. Seiler, Ann. Phys. **121** (1979), 227–284 and Nucl. Phys. B **152**
(1979), 521–532, D. Weingarten, Ann. Phys. **126** (1980), 154–175, E. Seiler, Lecture Notes in
Physics **159** (1982), M. Salmhofer and E. Seiler, Commun. Math. Phys. **139** (1991), 395–431, and
M. Göckeler et al., Phys. Rev. Lett. **80** (1998), 4119–4122:

1. **Unconditional continuum `ℝ⁴` ultraviolet-cutoff-removal Osterwalder–Schrader electromagnetic
   Schwinger distributions (`a_n → 0⁺`, `a_n L_{n,μ} → +∞`):** Under canonical 4D continuum
   engineering scaling `Φ_n(φ)(A) = ∑_{x ∈ [-2 K_n, 2 K_n)⁴} ∑_{μ,ν} a_n² φ(a_n x, μ, ν) F_{μν}(x)`,
   all powers of the ultraviolet lattice spacing `a_n` cancel identically in the free-Maxwell
   variance bound. Along any bare renormalization trajectory, a single subsequence extracts a
   continuum Laplace generating functional `L_cont`, a positive-definite characteristic functional
   `χ_cont`, and all `m`-point continuum electromagnetic Schwinger distributions `S_cont m` (`∀ m`)
   on `C_c^∞(ℝ⁴; Λ² ℝ⁴)` satisfying:
   - **OS0 (Sub-Gaussian free-Maxwell analyticity & `L²(ℝ⁴)` temperedness):**
     `L_cont φ ≤ exp((1 / 2) Q_{Max,ℝ⁴}(φ))`, sharp factor-`1` continuum covariance domination
     `0 ≤ S_cont 2 ![φ, φ] ≤ Q_{Max,ℝ⁴}(φ) ≤ (1 / 2) ∫_{ℝ⁴} ∑_{μ,ν} (φ_{μν}(x) - φ_{νμ}(x))² dx`,
     factorial moment bounds `S_cont (2k) (fun _ => φ) ≤ (2k)! (e Q_{Max,ℝ⁴}(φ) / (2k))^k`, and
     charge-conjugation odd-point vanishing `S_cont (2k + 1) φ = 0`;
   - **OS1 & OS3 (Full continuum `ℝ⁴` translation invariance `∀ v ∈ ℝ⁴`, hypercubic hyperplane
     reflection & axis-permutation invariance, and `S_m` permutation symmetry)**;
   - **OS2 (Continuum Osterwalder–Schrader reflection positivity across every real coordinate
     hyperplane `{x_α = c}`, `∀ α ∈ Fin 4`, `∀ c ∈ ℝ`)**;
   - **Exact distributional continuum homogeneous Maxwell / Bianchi equation `dF = 0` on `ℝ⁴`**.
2. **Non-perturbative UV renormalized-charge dichotomy (asymptotic-freedom triviality vs.
   strong-coupling chiral-critical Landau-pole screening obstruction):**
   - **Asymptotic-freedom UV triviality (`e_{0,n} → 0⁺`):** Along any ultraviolet trajectory with
     `e_{0,n} → 0` (regardless of chiral-critical tuning of `κ_n` or `m_{0,n}`), the
     renormalization-group-invariant physical Aharonov–Bohm curvature `e_{0,n} Φ_n(φ)`
     (`= e_R Φ_ren(φ)`) converges to zero across all Laplace, Fourier, and polynomial moments,
     excluding any non-trivial asymptotically free UV limit `e_{0,n} → 0` in 4D Abelian QED₄.
   - **Volume-uniform chiral-critical logarithmic bare-charge screening sum rule (`e₀ → +∞`):**
     Combining bare-charge rescaling with top-winding Fourier character lower bounds on `Z_{Haar,L}`
     and Hadamard upper bounds on `W_{zm,L}(0)` proves the exact identity and volume-uniform upper
     bound
     `∫_{e₁}^{e₂} (1 - Z̄_{3,L}(e₀)) (2 / e₀) de₀ = (2 / (3(|Λ| - 1))) ln(R_L(e₁) / R_L(e₂)) ≤ C`,
     with `C = (2 Nf |Λ| / (3(|Λ| - 1))) ln((1 + 16 κ²)⁴ / (16 κ⁸))` for `2 Nf`-flavor Wilson QED
     (`∀ κ ≠ 0`, covering `κ = κ_c(e₀) ∈ [1 / 8, 1 / 4]`) and
     `C = (Nf |Λ| / (3(|Λ| - 1))) ln(4(m₀² + 2))` for `Nf`-species staggered QED (`∀ m₀ ≥ 0`,
     yielding `( |Λ| / (|Λ| - 1) ) Nf ln 2` at exact chiral criticality `m₀ = 0`). Consequently,
     even at exact chiral criticality `m₀ = 0` or `κ = κ_c`, `Z̄_{3,L}(e₀)` cannot decay as
     `O(e₀⁻²)` as `e₀ → +∞`: for every `M, E > 0`, there exists `e_* ≥ E` with
     `e_*² Z̄_{3,L}(e_*) > M`, ruling out bounded Brillouin-zone-averaged renormalized charge along
     perturbative Landau-pole bare-charge blowup `e₀ → +∞` (while leaving open whether an
     intermediate fixed point `e₀ ∈ (0, ∞)` with `SO(4)` rotational recovery yields `e_R > 0`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.ContinuumQED4DCutoffRemoval

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology ContDiff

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

/-- Normalized fermionic effective partition ratio `Z_{QED,L} / Z_{free,L}` for Wilson lattice QED. -/
def wilsonPartitionRatio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ) : ℝ :=
  wilsonPartitionFunction L nf κ e₀ ξ₀ / freeMaxwellPartitionFunction L e₀ ξ₀

/-- Zero-coupling (`e₀ → 0⁺`) flat harmonic-holonomy average of `Re(det D_W^{n_f})` over `[0, 2π)^4`. -/
def wilsonZeroModeAverage (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ : ℝ) : ℝ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) *
    ∫ φ in Set.pi Set.univ (fun _ : Fin 4 => Set.Ico (0 : ℝ) (2 * Real.pi)),
      (((wilsonDiracMatrix L κ 1 (fun p => φ p.2 / (L p.2 : ℝ))).det ^ nf).re)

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

/-- Brillouin-zone-averaged photon wave-function renormalization factor
`Z̄_{3,L}(e₀) = E_{QED,L}[S_Max] / E_{free,L}[S_Max]` in Wilson lattice QED. -/
def wilsonAverageZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (nf : ℕ) (κ e₀ ξ₀ : ℝ) : ℝ :=
  wilsonExpectation L nf κ e₀ ξ₀ maxwellAction /
    freeMaxwellExpectation L e₀ ξ₀ maxwellAction

/-- Kogut–Susskind staggered Dirac sign `η_μ(x) = (-1)^{∑_{ν < μ} x_ν}`
(Salmhofer–Seiler, Commun. Math. Phys. **139** (1991), 395–431, Section 2). -/
def staggeredEta {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℝ :=
  (-1 : ℝ) ^ (∑ ν ∈ Finset.univ.filter (· < μ), (x ν).val)

/-- Four-dimensional Kogut–Susskind staggered fermion matrix `D_stag(A) + m₀ I` on `Site4D L` with
bare fermion mass `m₀ ≥ 0` (including the exact massless chiral limit `m₀ = 0`), bare charge `e₀`,
and antiperiodic temporal / periodic spatial boundary conditions (Salmhofer–Seiler 1991, Section 2). -/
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

/-- Normalized fermionic effective partition ratio `Z_{QED,L} / Z_{free,L}` for staggered lattice QED. -/
def staggeredPartitionRatio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ) : ℝ :=
  staggeredPartitionFunction L Nf m₀ e₀ ξ₀ / freeMaxwellPartitionFunction L e₀ ξ₀

/-- Zero-coupling (`e₀ → 0⁺`) flat harmonic-holonomy average of `Re(det(D_stag + m₀ I)^{Nf})`
over `[0, 2π)^4`. -/
def staggeredZeroModeAverage (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ : ℝ) : ℝ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) *
    ∫ φ in Set.pi Set.univ (fun _ : Fin 4 => Set.Ico (0 : ℝ) (2 * Real.pi)),
      (((staggeredDiracMatrix L m₀ 1 (fun p => φ p.2 / (L p.2 : ℝ))).det ^ Nf).re)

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

/-- Brillouin-zone-averaged photon wave-function renormalization factor
`Z̄_{3,L}(e₀) = E_{QED,L}[S_Max] / E_{free,L}[S_Max]` in staggered lattice QED. -/
def staggeredAverageZ3 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (Nf : ℕ) (m₀ e₀ ξ₀ : ℝ) : ℝ :=
  staggeredExpectation L Nf m₀ e₀ ξ₀ maxwellAction /
    freeMaxwellExpectation L e₀ ξ₀ maxwellAction

/-- Canonical projection `ℤ⁴ → Site4D L` onto the finite 4D periodic torus. -/
def torusSiteOfZ4 (L : Fin 4 → ℕ) (x : SiteZ4) : Site4D L :=
  fun μ => (x μ : ZMod (L μ))

/-- Origin-centered fundamental 4D integer box `∏_{μ=0}^3 [-2 K_μ, 2 K_μ) ⊂ ℤ⁴` of a periodic torus
`L_μ = 4 K_μ`. -/
def centeredTorusBox (K : Fin 4 → ℕ) : Finset SiteZ4 :=
  Fintype.piFinset (fun μ : Fin 4 => Finset.Ico (-(2 * (K μ : ℤ))) (2 * (K μ : ℤ)))

/-- Four-dimensional continuum Euclidean spacetime `ℝ⁴`. -/
abbrev EuclidR4 := Fin 4 → ℝ

/-- Real rank-2 tensor test field `φ(x, μ, ν)` on continuum 4D Euclidean spacetime `ℝ⁴`. -/
abbrev TestTwoFormR4 := EuclidR4 → Fin 4 → Fin 4 → ℝ

/-- Smooth compactly supported real 2-form test field `φ ∈ C_c^∞(ℝ⁴; ℝ⁴ ⊗ ℝ⁴)`. -/
def IsSmoothCompactTwoFormR4 (φ : TestTwoFormR4) : Prop :=
  ∀ μ ν : Fin 4,
    ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x μ ν) ∧
    HasCompactSupport (fun x => φ x μ ν)

/-- Smooth compactly supported real scalar test function `ψ ∈ C_c^∞(ℝ⁴)`. -/
def IsSmoothCompactScalarR4 (ψ : EuclidR4 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ

/-- Canonically scaled 4D smeared lattice electromagnetic field strength
`Φ_{K,L,a}(φ)(A) = ∑_{x ∈ [-2K, 2K)⁴} ∑_{μ,ν} a⁴ φ(a x, μ, ν) (a⁻² F_{μν}(x))` at lattice spacing
`a > 0` (canonical engineering dimension `[F_{μν}] = (length)⁻²` in `d = 4`). -/
def continuumSmearedFieldStrength (K L : Fin 4 → ℕ) (a : ℝ) (φ : TestTwoFormR4)
    (A : NoncompactGaugeConfig L) : ℝ :=
  ∑ x ∈ centeredTorusBox K, ∑ μ : Fin 4, ∑ ν : Fin 4,
    a ^ 2 * φ (fun γ => a * (x γ : ℝ)) μ ν * fieldStrength A μ ν (torusSiteOfZ4 L x)

/-- Antisymmetrized continuum 4D Fourier transform
`∫_{ℝ⁴} (φ(x, μ, ν) - φ(x, ν, μ)) exp(-i p · x) d⁴x` on `ℝ⁴`. -/
def antisymTwoFormFourierR4 (φ : TestTwoFormR4) (p : EuclidR4) (μ ν : Fin 4) : ℂ :=
  ∫ x : EuclidR4,
    (((φ x μ ν - φ x ν μ : ℝ) : ℂ) *
      Complex.exp (-((∑ γ : Fin 4, p γ * x γ : ℝ) : ℂ) * Complex.I))

/-- Exact four-dimensional continuum free-Maxwell electromagnetic field-strength covariance
quadratic form `Q_{Max,ℝ⁴}(φ) = (2π)⁻⁴ ∫_{ℝ⁴} |p|⁻² ∑_ν |∑_μ p_μ φ̂_antisym(p, μ, ν)|² d⁴p`. -/
def continuumFreeMaxwellQuadraticForm (φ : TestTwoFormR4) : ℝ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) *
    ∫ p : EuclidR4,
      (1 / ∑ γ : Fin 4, (p γ) ^ 2) *
        ∑ ν : Fin 4,
          Complex.normSq
            (∑ μ : Fin 4, ((p μ : ℝ) : ℂ) * antisymTwoFormFourierR4 φ p μ ν)

/-- Continuum Euclidean spacetime translation `(τ_v φ)(x, μ, ν) = φ(x - v, μ, ν)` for `v ∈ ℝ⁴`. -/
def translateTwoFormR4 (v : EuclidR4) (φ : TestTwoFormR4) : TestTwoFormR4 :=
  fun x μ ν => φ (x - v) μ ν

/-- Euclidean coordinate hyperplane reflection `R_{α,c}(x) = (x_0, …, 2c - x_α, …, x_3)` across
`{x_α = c}` in `ℝ⁴`. -/
def reflectPointR4 (α : Fin 4) (c : ℝ) (x : EuclidR4) : EuclidR4 :=
  Function.update x α (2 * c - x α)

/-- Tensor pullback sign `(-1)^{1_{μ=α}} (-1)^{1_{ν=α}}` of `dx_μ ⊗ dx_ν` under reflection across
`{x_α = c}` (`-1` on electric-like components with `α ∈ {μ, ν}` and `μ ≠ ν`, `+1` on magnetic-like
components with `α ∉ {μ, ν}`). -/
def reflectedTwoFormSign (α μ ν : Fin 4) : ℝ :=
  (if μ = α then -1 else 1) * (if ν = α then -1 else 1)

/-- Continuum Euclidean reflection `(Θ_{α,c} φ)(x, μ, ν)` of a test 2-form across `{x_α = c}`. -/
def reflectTwoFormR4 (α : Fin 4) (c : ℝ) (φ : TestTwoFormR4) : TestTwoFormR4 :=
  fun x μ ν => reflectedTwoFormSign α μ ν * φ (reflectPointR4 α c x) μ ν

/-- Pushforward `(σ_* φ)(x, μ, ν) = φ(x ∘ σ, σ⁻¹ μ, σ⁻¹ ν)` of a test 2-form under an `S₄`
spacetime axis permutation `σ`. -/
def permTwoFormR4 (σ : Equiv.Perm (Fin 4)) (φ : TestTwoFormR4) : TestTwoFormR4 :=
  fun x μ ν => φ (fun γ => x (σ γ)) (σ.symm μ) (σ.symm ν)

/-- Smooth compactly supported test 2-form supported strictly inside the open positive half-space
`{x ∈ ℝ⁴ : c < x_α}` relative to the continuum hyperplane `{x_α = c}`. -/
def IsPositiveHalfTwoFormR4 (α : Fin 4) (c : ℝ) (φ : TestTwoFormR4) : Prop :=
  IsSmoothCompactTwoFormR4 φ ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclidR4, x α < c + δ → ∀ μ ν : Fin 4, φ x μ ν = 0

/-- Directional partial derivative `∂_γ ψ(x)` along coordinate axis `γ ∈ Fin 4` on `ℝ⁴`. -/
def partialDerivR4 (γ : Fin 4) (ψ : EuclidR4 → ℝ) (x : EuclidR4) : ℝ :=
  fderiv ℝ ψ x (Pi.single γ 1)

/-- Continuum exterior-derivative test 2-form pairing `F` against the distributional homogeneous
Maxwell / Bianchi operator `∂_λ F_{μν} + ∂_μ F_{νλ} + ∂_ν F_{λμ}` for `ψ ∈ C_c^∞(ℝ⁴)`. -/
def bianchiTestTwoFormR4 (lam μ ν : Fin 4) (ψ : EuclidR4 → ℝ) : TestTwoFormR4 :=
  fun x ρ σ =>
    (if ρ = μ ∧ σ = ν then partialDerivR4 lam ψ x else 0) +
    (if ρ = ν ∧ σ = lam then partialDerivR4 μ ψ x else 0) +
    (if ρ = lam ∧ σ = μ then partialDerivR4 ν ψ x else 0)

/-- Subsequential continuum `ℝ⁴` ultraviolet-cutoff-removal (`a_n → 0⁺`, `a_n L_{n,μ} → +∞`)
Osterwalder–Schrader electromagnetic Laplace generating functional `L_cont`, positive-definite
characteristic functional `χ_cont`, and `m`-point continuum Schwinger distributions `S_cont m`
(`∀ m : ℕ`) on `C_c^∞(ℝ⁴; Λ² ℝ⁴)` satisfying:
- simultaneous convergence of Laplace generating functionals, Fourier characteristic functionals,
  and all `m`-point polynomial Schwinger distributions along one common subsequence `φ_sub`;
- **OS0** sub-Gaussian continuum free-Maxwell analyticity
  `L_cont φ ≤ exp((1 / 2) Q_{Max,ℝ⁴}(φ))`, sharp factor-`1` continuum covariance domination
  `0 ≤ S_cont 2 ![φ, φ] ≤ Q_{Max,ℝ⁴}(φ) ≤ (1 / 2) ∫_{ℝ⁴} ∑_{μ,ν} (φ_{μν} - φ_{νμ})²`, factorial
  Schwinger growth `S_cont (2k) (fun _ => φ) ≤ (2k)! (e Q_{Max,ℝ⁴}(φ) / (2k))^k`, and odd-point
  charge-conjugation vanishing;
- **OS1 & OS3** full continuum `ℝ⁴` translation invariance (`∀ v ∈ ℝ⁴`), hypercubic hyperplane
  reflection & axis-permutation invariance, and `S_m` permutation symmetry;
- **OS2** continuum Osterwalder–Schrader reflection positivity across every real coordinate
  hyperplane `{x_α = c}` (`∀ α ∈ Fin 4`, `∀ c ∈ ℝ`);
- exact distributional continuum homogeneous Maxwell / Bianchi equation `dF = 0` on `ℝ⁴`. -/
def IsContinuumQED4DCutoffRemovalLimit
    (E_exp_seq E_cos_seq E_sin_seq : ℕ → TestTwoFormR4 → ℝ)
    (E_mom_seq : ℕ → (m : ℕ) → (Fin m → TestTwoFormR4) → ℝ) : Prop :=
  ∃ (φ_sub : ℕ → ℕ)
      (L_cont : TestTwoFormR4 → ℝ)
      (χ_cont : TestTwoFormR4 → ℂ)
      (S_cont : (m : ℕ) → (Fin m → TestTwoFormR4) → ℝ),
    StrictMono φ_sub ∧
    L_cont 0 = 1 ∧
    χ_cont 0 = 1 ∧
    (∀ φ : TestTwoFormR4, IsSmoothCompactTwoFormR4 φ →
      Tendsto (fun j => E_exp_seq (φ_sub j) φ) atTop (𝓝 (L_cont φ)) ∧
      Tendsto (fun j => E_cos_seq (φ_sub j) φ) atTop (𝓝 ((χ_cont φ).re)) ∧
      Tendsto (fun j => E_sin_seq (φ_sub j) φ) atTop (𝓝 ((χ_cont φ).im)) ∧
      1 ≤ L_cont φ ∧
      L_cont (-φ) = L_cont φ ∧
      χ_cont (-φ) = star (χ_cont φ) ∧
      ‖χ_cont φ‖ ≤ 1 ∧
      L_cont φ ≤ Real.exp ((1 / 2 : ℝ) * continuumFreeMaxwellQuadraticForm φ)) ∧
    (∀ (m : ℕ) (φ : Fin m → TestTwoFormR4),
      (∀ i : Fin m, IsSmoothCompactTwoFormR4 (φ i)) →
      Tendsto (fun j => E_mom_seq (φ_sub j) m φ) atTop (𝓝 (S_cont m φ))) ∧
    (∀ (r : ℕ) (z : Fin r → ℂ) (φ : Fin r → TestTwoFormR4),
      (∀ j : Fin r, IsSmoothCompactTwoFormR4 (φ j)) →
      0 ≤ (∑ j : Fin r, ∑ k : Fin r, star (z j) * z k * χ_cont (φ k - φ j)).re) ∧
    (∀ φ : TestTwoFormR4, IsSmoothCompactTwoFormR4 φ →
      0 ≤ S_cont 2 ![φ, φ] ∧
      S_cont 2 ![φ, φ] ≤ continuumFreeMaxwellQuadraticForm φ ∧
      continuumFreeMaxwellQuadraticForm φ ≤
        (1 / 2 : ℝ) * ∫ x : EuclidR4, ∑ μ : Fin 4, ∑ ν : Fin 4, (φ x μ ν - φ x ν μ) ^ 2) ∧
    (∀ (k : ℕ) (φ : TestTwoFormR4), 1 ≤ k → IsSmoothCompactTwoFormR4 φ →
      0 ≤ S_cont (2 * k) (fun _ => φ) ∧
      S_cont (2 * k) (fun _ => φ) ≤
        ((2 * k).factorial : ℝ) *
          (Real.exp 1 * continuumFreeMaxwellQuadraticForm φ / (2 * (k : ℝ))) ^ k) ∧
    (∀ (k : ℕ) (φ : Fin (2 * k + 1) → TestTwoFormR4),
      (∀ i : Fin (2 * k + 1), IsSmoothCompactTwoFormR4 (φ i)) →
      S_cont (2 * k + 1) φ = 0) ∧
    (∀ (v : EuclidR4) (φ : TestTwoFormR4), IsSmoothCompactTwoFormR4 φ →
      L_cont (translateTwoFormR4 v φ) = L_cont φ ∧
      χ_cont (translateTwoFormR4 v φ) = χ_cont φ) ∧
    (∀ (v : EuclidR4) (m : ℕ) (φ : Fin m → TestTwoFormR4),
      (∀ i : Fin m, IsSmoothCompactTwoFormR4 (φ i)) →
      S_cont m (fun i => translateTwoFormR4 v (φ i)) = S_cont m φ) ∧
    (∀ (α : Fin 4) (c : ℝ) (φ : TestTwoFormR4), IsSmoothCompactTwoFormR4 φ →
      L_cont (reflectTwoFormR4 α c φ) = L_cont φ ∧
      χ_cont (reflectTwoFormR4 α c φ) = χ_cont φ) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (φ : TestTwoFormR4), IsSmoothCompactTwoFormR4 φ →
      L_cont (permTwoFormR4 σ φ) = L_cont φ ∧
      χ_cont (permTwoFormR4 σ φ) = χ_cont φ) ∧
    (∀ (m : ℕ) (π : Equiv.Perm (Fin m)) (φ : Fin m → TestTwoFormR4),
      (∀ i : Fin m, IsSmoothCompactTwoFormR4 (φ i)) →
      S_cont m (fun i => φ (π i)) = S_cont m φ) ∧
    (∀ (α : Fin 4) (c : ℝ) (r : ℕ) (z : Fin r → ℂ) (φ : Fin r → TestTwoFormR4),
      (∀ j : Fin r, IsPositiveHalfTwoFormR4 α c (φ j)) →
      0 ≤ (∑ j : Fin r, ∑ k : Fin r,
            star (z j) * z k * ((L_cont (reflectTwoFormR4 α c (φ j) + φ k) : ℝ) : ℂ)).re ∧
      0 ≤ (∑ j : Fin r, ∑ k : Fin r,
            star (z j) * z k * χ_cont (φ k - reflectTwoFormR4 α c (φ j))).re) ∧
    (∀ (lam μ ν : Fin 4) (ψ : EuclidR4 → ℝ) (φ : TestTwoFormR4),
      IsSmoothCompactScalarR4 ψ → IsSmoothCompactTwoFormR4 φ →
      L_cont (bianchiTestTwoFormR4 lam μ ν ψ) = 1 ∧
      χ_cont (bianchiTestTwoFormR4 lam μ ν ψ) = 1 ∧
      S_cont 2 ![bianchiTestTwoFormR4 lam μ ν ψ, φ] = 0)

/-- Simultaneous thermodynamic and ultraviolet cutoff removal (`a_n → 0⁺`, `a_n L_{n,μ} → +∞`)
constructing continuum `ℝ⁴` Osterwalder–Schrader electromagnetic Schwinger distributions across
arbitrary bare renormalization trajectories `(κ_n, e_{0,n}) ∈ ℝ × (0, ∞)` (covering the entire
chiral critical curve `κ_n = κ_c(e_{0,n}) ∈ [1 / 8, 1 / 4]`), together with universal
asymptotic-freedom UV triviality of the RG-invariant curvature `e_{0,n} Φ_n(φ)` whenever
`e_{0,n} → 0` and the volume-uniform logarithmic bare-charge screening sum rule obstructing bounded
Brillouin-zone-averaged renormalized charge `e₀² Z̄_{3,L}(e₀)` along perturbative Landau-pole
bare-charge blowup `e₀ → +∞` for `2 Nf`-flavor non-compact Wilson lattice QED. -/
def Claim.wilson_continuum_cutoff_removal_and_landau_pole_obstruction : Prop :=
  (∀ (Nf : ℕ), 1 ≤ Nf →
    ∀ (K L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)] (a κ e₀ ξ₀ : ℕ → ℝ),
      (∀ n : ℕ, 0 < a n ∧ 0 < e₀ n ∧ 0 < ξ₀ n) →
      (∀ n : ℕ, ∀ μ : Fin 4, 1 ≤ K n μ ∧ L n μ = 4 * K n μ) →
      Tendsto a atTop (𝓝 0) →
      (∀ μ : Fin 4, Tendsto (fun n => a n * (L n μ : ℝ)) atTop atTop) →
      IsContinuumQED4DCutoffRemovalLimit
        (fun n φ =>
          wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
            (fun A => Real.exp (continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
        (fun n φ =>
          wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
            (fun A => Real.cos (continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
        (fun n φ =>
          wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
            (fun A => Real.sin (continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
        (fun n m φ =>
          wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
            (fun A => ∏ i : Fin m, continuumSmearedFieldStrength (K n) (L n) (a n) (φ i) A)) ∧
      (Tendsto e₀ atTop (𝓝 0) →
        ∀ φ : TestTwoFormR4, IsSmoothCompactTwoFormR4 φ →
          Tendsto
            (fun n =>
              wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
                (fun A => Real.exp (e₀ n * continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
            atTop (𝓝 1) ∧
          Tendsto
            (fun n =>
              wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
                (fun A => Real.cos (e₀ n * continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
            atTop (𝓝 1) ∧
          Tendsto
            (fun n =>
              wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
                (fun A => Real.sin (e₀ n * continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
            atTop (𝓝 0) ∧
          ∀ m : ℕ, 1 ≤ m →
            Tendsto
              (fun n =>
                wilsonExpectation (L n) (2 * Nf) (κ n) (e₀ n) (ξ₀ n)
                  (fun A => (e₀ n * continuumSmearedFieldStrength (K n) (L n) (a n) φ A) ^ m))
              atTop (𝓝 0))) ∧
  (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (κ ξ₀ : ℝ), κ ≠ 0 → 0 < ξ₀ →
        (16 * κ ^ 8) ^ (Nf * Fintype.card (Site4D L)) ≤
          wilsonCompactHaarPartition L (2 * Nf) κ ∧
        wilsonZeroModeAverage L (2 * Nf) κ ≤
          (1 + 16 * κ ^ 2) ^ (4 * Nf * Fintype.card (Site4D L)) ∧
        (∀ e₀ : ℝ, 0 < e₀ →
          0 < wilsonAverageZ3 L (2 * Nf) κ e₀ ξ₀ ∧
          wilsonAverageZ3 L (2 * Nf) κ e₀ ξ₀ ≤ 1) ∧
        (∀ (e₁ e₂ : ℝ), 0 < e₁ → e₁ < e₂ →
          (∫ e₀ in e₁..e₂,
            (1 - wilsonAverageZ3 L (2 * Nf) κ e₀ ξ₀) * (2 / e₀)) =
            (2 / (3 * ((Fintype.card (Site4D L) : ℝ) - 1))) *
              Real.log
                (wilsonPartitionRatio L (2 * Nf) κ e₁ ξ₀ /
                  wilsonPartitionRatio L (2 * Nf) κ e₂ ξ₀) ∧
          (∫ e₀ in e₁..e₂,
            (1 - wilsonAverageZ3 L (2 * Nf) κ e₀ ξ₀) * (2 / e₀)) ≤
            ((2 * (Nf : ℝ) * (Fintype.card (Site4D L) : ℝ)) /
              (3 * ((Fintype.card (Site4D L) : ℝ) - 1))) *
              Real.log (((1 + 16 * κ ^ 2) ^ 4) / (16 * κ ^ 8))) ∧
        (∀ (M E : ℝ), 0 < M → 0 < E →
          ∃ e_star : ℝ, E ≤ e_star ∧
            M < e_star ^ 2 * wilsonAverageZ3 L (2 * Nf) κ e_star ξ₀))

/-- Simultaneous thermodynamic and ultraviolet cutoff removal (`a_n → 0⁺`, `a_n L_{n,μ} → +∞`)
constructing continuum `ℝ⁴` Osterwalder–Schrader electromagnetic Schwinger distributions across
arbitrary bare renormalization trajectories `(m_{0,n}, e_{0,n}) ∈ [0, ∞) × (0, ∞)` (explicitly
including the exact massless chiral limit `m_{0,n} = 0`, single species `Nf = 1`, and physical-mass
trajectories `m_{0,n} = M_phys a_n → 0⁺`), together with universal asymptotic-freedom UV triviality
of the RG-invariant curvature `e_{0,n} Φ_n(φ)` whenever `e_{0,n} → 0` and the volume-uniform
chiral-critical logarithmic bare-charge screening sum rule obstructing bounded
Brillouin-zone-averaged renormalized charge `e₀² Z̄_{3,L}(e₀)` along perturbative Landau-pole
bare-charge blowup `e₀ → +∞` for `Nf`-species non-compact Kogut–Susskind staggered lattice QED. -/
def Claim.staggered_continuum_cutoff_removal_and_landau_pole_obstruction : Prop :=
  (∀ (Nf : ℕ), 1 ≤ Nf →
    ∀ (K L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)] (a m₀ e₀ ξ₀ : ℕ → ℝ),
      (∀ n : ℕ, 0 < a n ∧ 0 ≤ m₀ n ∧ 0 < e₀ n ∧ 0 < ξ₀ n) →
      (∀ n : ℕ, ∀ μ : Fin 4, 1 ≤ K n μ ∧ L n μ = 4 * K n μ) →
      Tendsto a atTop (𝓝 0) →
      (∀ μ : Fin 4, Tendsto (fun n => a n * (L n μ : ℝ)) atTop atTop) →
      IsContinuumQED4DCutoffRemovalLimit
        (fun n φ =>
          staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
            (fun A => Real.exp (continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
        (fun n φ =>
          staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
            (fun A => Real.cos (continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
        (fun n φ =>
          staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
            (fun A => Real.sin (continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
        (fun n m φ =>
          staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
            (fun A => ∏ i : Fin m, continuumSmearedFieldStrength (K n) (L n) (a n) (φ i) A)) ∧
      (Tendsto e₀ atTop (𝓝 0) →
        ∀ φ : TestTwoFormR4, IsSmoothCompactTwoFormR4 φ →
          Tendsto
            (fun n =>
              staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
                (fun A => Real.exp (e₀ n * continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
            atTop (𝓝 1) ∧
          Tendsto
            (fun n =>
              staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
                (fun A => Real.cos (e₀ n * continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
            atTop (𝓝 1) ∧
          Tendsto
            (fun n =>
              staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
                (fun A => Real.sin (e₀ n * continuumSmearedFieldStrength (K n) (L n) (a n) φ A)))
            atTop (𝓝 0) ∧
          ∀ m : ℕ, 1 ≤ m →
            Tendsto
              (fun n =>
                staggeredExpectation (L n) Nf (m₀ n) (e₀ n) (ξ₀ n)
                  (fun A => (e₀ n * continuumSmearedFieldStrength (K n) (L n) (a n) φ A) ^ m))
              atTop (𝓝 0))) ∧
  (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (m₀ ξ₀ : ℝ), 0 ≤ m₀ → 0 < ξ₀ →
        ((1 / 2 : ℝ)) ^ (Nf * Fintype.card (Site4D L)) ≤
          staggeredCompactHaarPartition L Nf m₀ ∧
        staggeredZeroModeAverage L Nf m₀ ≤
          (Real.sqrt (m₀ ^ 2 + 2)) ^ (Nf * Fintype.card (Site4D L)) ∧
        (∀ e₀ : ℝ, 0 < e₀ →
          0 < staggeredAverageZ3 L Nf m₀ e₀ ξ₀ ∧
          staggeredAverageZ3 L Nf m₀ e₀ ξ₀ ≤ 1) ∧
        (∀ (e₁ e₂ : ℝ), 0 < e₁ → e₁ < e₂ →
          (∫ e₀ in e₁..e₂,
            (1 - staggeredAverageZ3 L Nf m₀ e₀ ξ₀) * (2 / e₀)) =
            (2 / (3 * ((Fintype.card (Site4D L) : ℝ) - 1))) *
              Real.log
                (staggeredPartitionRatio L Nf m₀ e₁ ξ₀ /
                  staggeredPartitionRatio L Nf m₀ e₂ ξ₀) ∧
          (∫ e₀ in e₁..e₂,
            (1 - staggeredAverageZ3 L Nf m₀ e₀ ξ₀) * (2 / e₀)) ≤
            (((Nf : ℝ) * (Fintype.card (Site4D L) : ℝ)) /
              (3 * ((Fintype.card (Site4D L) : ℝ) - 1))) *
              Real.log (4 * (m₀ ^ 2 + 2))) ∧
        (∀ (M E : ℝ), 0 < M → 0 < E →
          ∃ e_star : ℝ, E ≤ e_star ∧
            M < e_star ^ 2 * staggeredAverageZ3 L Nf m₀ e_star ξ₀))

end TruthMines.Results.ContinuumQED4DCutoffRemoval

end
