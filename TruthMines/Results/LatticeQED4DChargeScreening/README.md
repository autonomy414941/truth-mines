# Non-Perturbative Charge Screening and Strong-Bare-Charge Photon Decoupling in 4D Wilson-Fermion Lattice QED

## Scope and Main Claims

This package (`TruthMines.Results.LatticeQED4DChargeScreening`) establishes unconditional,
non-perturbative charge screening across all bare couplings and super-exponential photon decoupling
in the strong-bare-charge (`e₀ → +∞`) limit for four-dimensional non-compact Wilson-fermion lattice
Quantum Electrodynamics on arbitrary periodic four-tori `Λ = ∏_{μ=0}^3 (ℤ / L_μ ℤ)` (`L_μ ≥ 2`),
directly advancing Martin Lüscher, *Charge screening and an upper bound on the renormalized charge
in lattice QED*, Nucl. Phys. B **341** (1990), 341–357 (`DESY 90-005`), and providing rigorous
non-perturbative structural bounds toward Open Quantum Problems `OQP QF3`.

For `L : Fin 4 → ℕ` with `∀ μ, 2 ≤ L μ`, `Nf ≥ 1` four-component Dirac fermion flavors (including
single-flavor `Nf = 1` electron QED), positive-bare-mass Wilson hopping parameter `0 < κ < 1 / 8`,
bare electric charge `e₀ > 0`, and covariant gauge-fixing parameter `ξ₀ > 0`, the formal statements
in [`Statement.lean`](Statement.lean) declare:

1. **Unconditional All-Coupling Non-Perturbative Charge Screening and Gauge Independence**
   (`Claim.unconditional_charge_screening_and_gauge_invariance`):
   - **Real strictly positive single-flavor determinant and partition function**: for every real
     gauge configuration `A`, `det D_W(A)` is real (`im = 0`) and satisfies
     `(1 - 8 κ)^{4 |Λ|} ≤ Re(det D_W(A))`, whence `0 < qedPartitionFunction L Nf κ e₀ ξ₀`;
   - **Exact free-field calibration and gauge-parameter independence**: for every non-zero spatial
     lattice momentum `k : Fin 3 → ℤ` (`0 < spatialMomentumSq L k`),
     `chargeRenormZ3 L Nf 0 e₀ ξ₀ k = 1` and
     `chargeRenormZ3 L Nf κ e₀ ξ₀ k = chargeRenormZ3 L Nf κ e₀ 1 k`;
   - **Strict non-perturbative charge screening**:
     `0 < chargeRenormZ3 L Nf κ e₀ ξ₀ k < 1` and
     `0 < runningEffectiveChargeSq L Nf κ e₀ ξ₀ k < e₀²`
     hold unconditionally on every periodic four-torus (`L_μ ≥ 2`, with no parity restriction on any
     spacetime axis) and at every non-zero spatial momentum, removing all three unproved hypotheses
     in Lüscher (1990) (existence of the infinite-volume QED measure, cluster decomposition, and
     continuity of the zero-momentum photon-pole remainder `R_{μν}(0) = 0`) and strengthening
     `0 ≤ Z_3 ≤ 1` to strict inequality `0 < Z_3 < 1`.
2. **Non-Perturbative Strong-Bare-Charge (`e₀ → +∞`) Photon Decoupling and Effective-Charge
   Divergence** (`Claim.strong_bare_charge_photon_decoupling`):
   - For every `x, y ∈ Site4D L` and `μ, ν, ρ, σ ∈ Fin 4`, there exists `C > 0` such that for all
     `e₀ ≥ 1`,
     `|<F_{μν}(x) F_{ρσ}(y)>_{e₀} - <F_{μν}(x) F_{ρσ}(y)>_{free}| ≤ C exp(-e₀² / 16)`,
     establishing Lüscher (1990) Section 4.3 Eq. (4.8) non-perturbatively beyond the formal
     hopping-parameter expansion;
   - For every non-zero spatial momentum `k` (`0 < spatialMomentumSq L k`),
     `lim_{e₀ → +∞} chargeRenormZ3 L Nf κ e₀ ξ₀ k = 1` and
     `lim_{e₀ → +∞} runningEffectiveChargeSq L Nf κ e₀ ξ₀ k = +∞`.

*(Full continuum ultraviolet-cutoff removal `a → 0` and infinite-volume all-coupling quantum
triviality `e_R → 0` in four dimensions remain open in `OQP QF3` and are not claimed here.)*

## Proof Architecture Blueprint

1. **`DiracPositivity.lean`**:
   - Proves Hermitian Clifford relations `γ_μ^† = γ_μ`, `{γ_μ, γ_ν} = 2 δ_{μν} I_4`, and
     `γ_5`-Hermiticity `Γ_5 D_W(A) Γ_5 = D_W(A)^†` (`Γ_5 = I_{|Λ|} ⊗ (γ_0 γ_1 γ_2 γ_3)`), implying
     `((wilsonDiracMatrix L κ e₀ A).det).im = 0`.
   - Decomposes each directional hopping block into `2 (P_μ^+ V_μ + P_μ^- V_μ^†)`, where
     `P_μ^± = (I_4 ± γ_μ) / 2` are complementary orthogonal projections commuting with unitary
     parallel transport `V_μ`, so `P_μ^+ V_μ + P_μ^- V_μ^†` is unitary of `ℓ²` operator norm `1`,
     yielding `‖D_W(A) - I‖ ≤ 8 κ < 1` and `(1 - 8 κ)^{4 |Λ|} ≤ Re(det D_W(A))` by continuity along
     `s ∈ [0, κ]`.
2. **`GaugeDecomposition.lean`**:
   - Orthogonal Hodge decomposition on the zero-mean subspace
     `𝒜_{⊥ 0} = (ker ∂^* ∩ 𝒜_{⊥ 0}) ⊕^⊥ Ran(d)` inside `zeroModeDomain L e₀`.
   - Strict positive-definiteness of `maxwellAction + gaugeFixingAction ξ₀` on `𝒜_{⊥ 0}` for every
     `ξ₀ > 0`, finiteness and strict positivity of `qedPartitionFunction`, and Fubini cancellation
     of the pure-gauge Gaussian factor `∫_{Ran(d)} exp(-(ξ₀ / 2) ‖∂^* u‖²) du` proving exact
     `ξ₀`-independence of all gauge-invariant expectations.
   - Exact 1D Gaussian integration-by-parts Schwinger–Dyson identity along the decoupled `k_0 = 0`,
     `k ≠ 0` temporal Fourier modes `cos(k·x) δ_{μ,0}` and `sin(k·x) δ_{μ,0}` at `ξ₀ = 1`, yielding
     `chargeRenormZ3 L Nf 0 e₀ ξ₀ k = 1` and expressing `1 - chargeRenormZ3 L Nf κ e₀ 1 k` via
     `-(∂_c² + ∂_s²) (det D_W(A))^{Nf}` integrated against `exp(-Q_1(A))`.
3. **`CompoundTransfer.lean`**:
   - First-quantized `4 |Λ_space| × 4 |Λ_space|` slice Schur factorization of `det D_W(A)` on
     `∏_{μ=0}^3 (ℤ / L_μ ℤ)` (`L_0 ≥ 2` arbitrary, even or odd):
     `det D_W(A) = (∏_{t=0}^{L_0 - 1} (2 κ)^{2 |Λ_space|} det B_t det U_{0,t}) det(I + ∏_{t=0}^{L_0 - 1} U_{4,t}^† K_t)`
     with `B_t = B_t^† ≥ (1 - 6 κ) I > (1 / 4) I`, `D_t^† = -D_t`, and strictly positive-definite
     slice matrix `K_t = H_t^† H_t > 0` (`det K_t = 1`).
   - Cauchy–Binet compound-matrix lift `𝒞(L)` on `Finset (Fin (4 |Λ_space|))` (`dim = 2^{4 |Λ_space|}`)
     and `Nf`-fold tensor product combined with 3D spatial Coulomb gauge Fubini reduction and exact
     Gaussian integration of `A_0^{⊥}`, expressing `F_ε(s) = ∫ exp(-Q_1(A)) W(A + s ε δ_{μ,0}) dA`
     as `C_FP · Tr((exp(-i s e₀ α_ε) 𝕋_0)^{L_0})` with positive-semidefinite integral kernel
     `𝕋_0 = ℝ^† ℝ ≥ 0` and diagonal Hermitian charge operator `α_ε`.
   - Cyclic Hilbert–Schmidt positivity `-F_ε''(0) = C_FP · (L_0 ‖α_ε 𝕋_0^{L_0/2}‖_HS² + 2 ∑_{j<k} ‖X_{k-j} α_ε X_{L_0-(k-j)}^†‖_HS²) > 0`
     witnessed strictly positive on a zero-total-charge dipole basis state `|I_*⟩`, proving
     `0 < chargeRenormZ3 L Nf κ e₀ ξ₀ k < 1`.
4. **`StrongBareCharge.lean` and `Solution.lean`**:
   - Finite trigonometric-polynomial expansion of `(det D_W(e^{i e₀ A}))^{Nf}` into integer link
     modes `n : Link4D L → ℤ`: local gauge invariance kills `∂^* n ≠ 0`, `zeroModeDomain` period
     integration kills non-zero torus winding `∑_x n(x, μ) ≠ 0`, `Ŵ(0) ≥ (1 - 8 κ)^{4 Nf |Λ|} > 0`,
     and every surviving `n ≠ 0` has `∑_{x,μ} n(x, μ)² ≥ 4` and
     `<n, (-Δ)^{-1} n> ≥ (1 / 16) ‖n‖_2² ≥ 1 / 4`, yielding the `O(exp(-e₀² / 16))` field-strength
     decoupling bound, `chargeRenormZ3 → 1`, and `runningEffectiveChargeSq → +∞`.

## Primary References

- M. Lüscher, *Construction of a selfadjoint, strictly positive transfer matrix for Euclidean
  lattice gauge theories*, Commun. Math. Phys. **54** (1977), 283–292.
- K. Osterwalder and E. Seiler, *Gauge field theories on the lattice*, Ann. Physics **110** (1978),
  440–471.
- M. Lüscher, *Charge screening and an upper bound on the renormalized charge in lattice QED*,
  Nucl. Phys. B **341** (1990), 341–357 (`DESY 90-005`).
- Open Quantum Problems, Problem `OQP QF3` (*Non-perturbative construction or triviality of
  four-dimensional continuum Quantum Electrodynamics*).
