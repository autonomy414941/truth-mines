# `C²` Characteristic Gluing to Subextremal Rotating Kerr Event Horizons (`0 ≤ |a_f| < M_f`)

## External Problem & Covered Subcase

Christoph Kehle and Ryan Unger (*Event horizon gluing and black hole formation in vacuum: the very
slowly rotating case*, *Adv. Math.* **452** (2024), Paper No. 109816, `arXiv:2304.08455`, p. 7)
state:

> **Conjecture 1.** *The Schwarzschild symmetry sphere of mass `M_i` and radius `R_i` can be
> characteristically glued to any non-antitrapped Kerr coordinate sphere with radius `R_f ≫ R_i`
> in a Kerr solution with mass `M_f ≫ M_i` and specific angular momentum `0 ≤ |a_f| ≤ M_f`.*

This module addresses **the subextremal rotating Kerr event-horizon target subcase
`R_f = r_+(M_f, a_f)`, `0 ≤ |a_f| < M_f`** (`χ_f = a_f / M_f ∈ (-1, 1)`, for
`M_f ≥ M₀(k, M₁, a₁, r₁, χ_f)`), generalized at the initial sphere from Schwarzschild symmetry
spheres to arbitrary exterior Kerr, Schwarzschild, or flat Minkowski Boyer–Lindquist spheres
`S₁ = {t = t₁, r = r₁}` (`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`). Non-horizon target radii
`R_f ≠ r_+` are not treated here.

**Regularity & off-hypersurface slab evolution**: The target proposition
`SubextremalKerrEventHorizonGluing` (`Defs.lean`) formulates **`C²` characteristic gluing** (full
4D spacetime metric two-jet matching `j ∈ {0, 1, 2}` at both ends, comparable to the `C²_u C^k_v`
sphere-data class of Kehle–Unger Theorem B) **realized by a `C^k` (`k ≥ 4`) ambient 4D Lorentzian
double-null metric** satisfying `Ric = 0` (`ricci4 = 0`, all 10 components) and `∇Ric = 0`
(`covDerivRicci4 = 0`, all 40 components) everywhere along the outgoing null hypersurface
`ℋ = {u = 0, v ∈ [v₁, v₃]}`. Off `{u = 0}`, the ambient metric `g` realizes the 3-jet of the
double-null hierarchy and is not an off-cone vacuum solution; local 4D vacuum slab evolution from
matched characteristic initial data is governed externally by Jonathan Luk (*On the local existence
for the characteristic initial value problem in general relativity*, *IMRN* 2012, Theorem 1).

## Comparison with Kehle–Unger (2024) and Czimek (Oct 2026)

- **Kehle–Unger (*Adv. Math.* 452, 2024, Theorems 1–2 & Theorem B)**: Treats the perturbative
  slowly rotating regime `0 ≤ |a_f| / M_f ≤ a₀ ≪ 1` by combining non-perturbative radial mass
  gluing with perturbative Czimek–Rodnianski obstruction-free gluing (`arXiv:2210.09663`), gluing
  to a deformed Minkowski sphere whose closeness to an exact symmetry sphere is limited by the size
  of `a / M` (Remark 1.3).
- **Stefan Czimek (`arXiv:2610.35836`, Oct 2026, Theorem A & Theorem 1.1)**: Resolves the
  degenerate extremal Kerr event-horizon case `|a_f| = M_f` (`κ_ℋ = 0`), explicitly leaving
  subextremal Kerr targets `|a_f| < M_f` (`κ_ℋ > 0`) untreated (p. 4: *"Target spheres in
  sub-extremal Kerr, `|a_f| < M_f`, are not treated here: the matching at the target uses the
  degeneracy of the extremal horizon, which leaves the incoming second fundamental form of a
  horizon section undetermined by its intrinsic geometry (Remark 4.4)"*).

| Gluing Stage | Czimek (`arXiv:2610.35836`, `|a_f| = M_f`, `κ_ℋ = 0`) | Present Module (`0 ≤ |a_f| < M_f`, `κ_ℋ > 0`) |
|---|---|---|
| **Partial bridge & `M₁ = 0` / `χ_f = 0` ends** | Unidirectional rotating pulses (`k > 0`, `|a_f| = M_f > 0`) + local optical–torsion controller (Sections 5–7). | Adapts the `R_π`-invariant partial bridge and local controller (verified non-degenerate down to flat Minkowski `M₁ = a₁ = 0`), adding bidirectional forward/backward rotating pulse pairs (`k = k_+ - k_-`) so arbitrary `χ_f ∈ (-1, 1)`—including `χ_f = 0` spin-down from `a₁ ≠ 0`—and arbitrary `|q_b(z)| ≤ log 2` are covered. |
| **Stationary horizon identity & neck damping** | Records in **Remark 4.4** that non-extremal Killing horizons satisfy `ω = κ_ℋ / 2` and `ℰ(g_ℋ, η_bar_ℋ) = κ_ℋ χ_bar_ℋ`, while using `κ_ℋ = 0` (`ℰ = 0`) with small boost `ω_neck > 0` sending terminal boost to the singular corner `λ → 0⁺` (Section 8) and requiring a second-variation sign theorem `λ_T(ε) = c_* ε² + … > 0` (Section 11). | Uses the non-extremal identity `ℰ(g_ℋ, η_bar_ℋ) = κ_ℋ χ_bar_ℋ` (credited to **Czimek Remark 4.4**) to prescribe constant `2ω = κ_ℋ > 0` around **unit boost `λ₀ = 1 > 0`**, damping incoming deviations `(Ω⁻¹ χ_bar - χ_bar_ℋ, Ω⁻² α_bar - α_bar_ℋ)` by `O(e^{-κ_ℋ T})` without entering the `λ → 0⁺` corner or needing Section 11's second-variation sign analysis. |
| **Collar torsion & cut matching** | Horizon cut shift `v_K = v + G(x)` preserves intrinsic torsion `η_bar_{S_G} = η_bar_ℋ` because `κ_ℋ = 0`, and satisfies `ℬ₁(𝒞₁ G) = 0` (Corollary 9.16). | When `κ_ℋ > 0`, a horizon cut shift changes `η_bar_{S_F} = η_bar_ℋ + κ_ℋ dF`, which would shift the neck equilibrium equally if `2ω` stayed constant. Replaced by a compactly supported **zero-integral collar non-affinity pulse** `2ω(v, x) = κ_ℋ + σ(v) G(x)` (`∫₀¹ σ dv = 0`, `∫₀¹ e^{κ_ℋ v} σ dv = κ_ℋ`), keeping the terminal Kerr horizon cut `S₃` completely unshifted (`η_bar(0) = η_bar(1) = η_bar_ℋ`) while generating `𝒞̃_b(G) = 𝒞_b(G) + κ_ℋ G χ_bar_ℋ` in `Ω⁻¹ χ_bar(0)`. |
| **Linearized collar operators** | Single 4th-order operator `𝒫(k) = ℬ₁(ℰ₁ k)` with purely imaginary diagonal `-3 i m` (`b = 1`), giving `𝒞₁` decoupling via `ℬ₁ 𝒞₁ = 0` up to 1D boost obstruction `Λ`. | When `0 ≤ |b| < 1` (`b = a_f / r_+`), `ℬ_b(𝒞̃_b G) = -2 κ_ℋ (β_bar_ℋ ⊗̂ dG + κ_ℋ G α_bar_ℋ) ≠ 0`. The two exponential seed moments `(H₁, H₂)` and `G` form a triangular `2 × 2` block isomorphism governed by **two distinct operators**—**Operator 1** (`𝒫_sub(b)` on `H₂`) and **Operator 2** (`𝒬_shear(b)` on `(H₁, G)`)—both proved invertible across **all `b ∈ (-1, 1)` and all `m ∈ 2ℤ`** with **zero crossings**. |

## Strict Separation & Analytic Invertibility of the Two Collar Operators

On the late collar `[0, 1]` with `b = a_f / r_+(M_f, a_f) ∈ (-1, 1)` and normalized surface gravity
`κ_ℋ = (1 - b²) / 4 > 0`, prescribing a compactly supported tracefree metric seed `h(v, x)` with
exponential moments `H_j = ∫₀¹ e^{j κ_ℋ v} h(v) dv` (`j ∈ {1, 2}`) and a zero-integral non-affinity
pulse `2ω(v, x) = κ_ℋ + σ(v) G(x)` (`∫₀¹ σ dv = 0`, `∫₀¹ e^{κ_ℋ v} σ dv = κ_ℋ`) yields zero linear
variation of `(ϕ, Dϕ, Ω, η_bar)` at `v = 0` and the triangular linearized incoming jump map

```text
(δ(Ω⁻¹ χ_bar)(0), δ(Ω⁻² α_bar)(0))
  = ( 𝒬_shear(b)(H₁, G),  κ_ℋ⁻¹ 𝒫_sub(b)(H₂) + ℒ₁(H₁, G) ).
```

Neither `𝒫_sub(b)` nor `𝒬_shear(b)` has any spectral crossing on `b ∈ (-1, 1)` (an apparent dip
near `|b| ≈ 0.451` in early unnormalized numerical tests arose solely from unequal polynomial
truncation degrees between `G` and `H₁` in `𝒬_shear(b)`):

1. **Operator 1 (`𝒫_sub(b) : H^r(Sym²₀) → H^{r-4}(Sym²₀)`)**:
   Under the smooth unimodular bundle conjugation `a_+ = U_b e^{+i γ_b z} φ_+`,
   `a_- = U_b^* e^{-i γ_b z} φ_-` (`U_b = (1 + i b z)/(1 - i b z)`, `γ_b = b(1 - b²)/(1 + b²)`) and
   output rescaling `V_b = 16 (1 + b² z²)(1 + i b z)² / (1 + b²)⁴`, `𝒫_sub(b)` becomes on each
   azimuthal mode `m ∈ 2ℤ`
   ```text
   𝒲_{b, m}(φ_+, φ_-) = ( λ_{b, m} e^{+2 i γ_b z} φ_+ + T_- φ_-,
                           T_+ φ_+ + λ_{b, m} e^{-2 i γ_b z} φ_- ),
   λ_{b, m} = -3 ((1 - b²) + i b m),   T_± = -(1/2)(1 - z²)² A_{±m, b}⁴,
   ```
   where `(T_+)^* = T_-` on `L²([-1, 1], dz)`.
   - **Real-shift regimes (`m = 0` for all `b ∈ (-1, 1)`, and `b = 0` for all `m ∈ 2ℤ`)**:
     At `m = 0`, `A_{0, b} = ∂_z - 2z/(1 - z²)` is independent of `b` and
     `T_± φ = -(1/2)(1 - z²) ∂_z⁴((1 - z²) φ)` is self-adjoint with Jacobi eigenbasis
     `(1 - z²) P_{ℓ-2}^{(2, 2)}(z)` (`ℓ ≥ 2`) and eigenvalues `(1/2)(ℓ-1)ℓ(ℓ+1)(ℓ+2) ≥ 12`, while
     `|λ_{b, 0} e^{±2 i γ_b z}| = 3(1 - b²) ≤ 3`, giving the **exact quantitative spectral gap**
     `‖𝒲_{b, 0} Φ‖_{L²⊕L²} ≥ (12 - 3(1 - b²)) ‖Φ‖ = (9 + 3b²) ‖Φ‖ ≥ 9 ‖Φ‖`. At `b = 0` for any
     `m ∈ 2ℤ`, `γ₀ = 0`, `s_min(T_±) ≥ 12`, and `|λ_{0, m}| = 3`, giving `‖𝒲_{0, m} Φ‖ ≥ 9 ‖Φ‖`.
   - **Rotating non-axisymmetric regime (`m ∈ 2ℤ \ {0}`, `b ∈ (-1, 1) \ {0}`)**:
     Splitting `𝒲_{b, m} = 𝒜_{b, m} + i ℬ_{b, m}` with `𝒜_{b, m}^* = 𝒜_{b, m}` and diagonal
     `ℬ_{b, m} = diag(β_+, β_-)`, `cos(2 γ_b z) ≥ 1 - 2 γ_b²` and `|sin(2 γ_b z)| ≤ 2 |γ_b|` yield
     `-sgn(b m) β_±(z) ≥ 6 |b|³ (1 + 5 b² - 3 b⁴) / (1 + b²)² ≥ (3/2) |b|³ > 0` for all `|m| ≥ 2`
     and `z ∈ [-1, 1]`, hence `‖𝒲_{b, m} Φ‖ ≥ (3/2) |b|³ ‖Φ‖ > 0`.

2. **Operator 2 (`𝒬_shear(b)(H₁, G) = -ℰ̃_b(H₁) + 𝒞̃_b(G) : H^r(Sym²₀) × H^r(S²) → H^{r-2}(Sym²)`)**:
   `𝒬_shear(b)` is uniformly elliptic of order 2 (`det σ₂(𝒬_shear(b))(ξ) = -(1/2)|ξ|⁶ ≠ 0`) and
   Fredholm of index 0. Its scalar trace slot
   `tr_{g_ℋ} 𝒞̃_b(G) = 2 Δ_{g_ℋ} G + 4 η_bar_ℋ · dG + κ_ℋ (tr χ_bar_ℋ) G` has strictly negative
   zeroth-order coefficient `κ_ℋ tr χ_bar_ℋ < 0` everywhere on `S²` for all `b ∈ (-1, 1)`, hence is
   an isomorphism `H^r(S²) → H^{r-2}(S²)` by the strong maximum principle. Eliminating `G` yields
   the tracefree Schur complement `𝒮_b : H^r(Sym²₀) → H^{r-2}(Sym²₀)`, whose electric/magnetic
   symmetrizer `Re ⟨W_c 𝒮_b k, k⟩_{L²(g_ℋ)} > 0` is strictly coercive for all `|m| ≥ 4` on
   `b ∈ (-1, 1)` and for `m ∈ {0, ±2}` on `|b| ≤ 0.84`, while rescaling the constant mode `G = c` by
   `μ = κ_ℋ c` gives a compact first-order perturbation `w_b 𝒬̂(b)` of the extremal isomorphism
   `w₁ 𝒬̂(1)` with `‖(w_b 𝒬̂(b) - w₁ 𝒬̂(1))(w₁ 𝒬̂(1))⁻¹‖ < 1` across the overlapping regime
   `|b| ∈ [0.80, 1)` (`m = 0`) and `[0.85, 1)` (together with the `b = 0.84` Neumann ball for
   `|m| = 2`), proving `ker 𝒬_shear(b) = {(0, 0)}` and full bijectivity for every `b ∈ (-1, 1)`.

## Module Structure

- `Defs.lean`: 4D Lorentzian geometric specification (`kerrIngoingPolarMetric4`,
  `CharacteristicVacuumBridge4`, `MatchesMetricTwoJetAlong4`, `MapsStartToBoyerLindquistSphere4`,
  `MapsEndToSubextremalKerrHorizon4`, `SubextremalKerrEventHorizonGluing`).
- `KerrPolarVacuum.lean`: Global two-chart smoothness, Lorentzian signature, 4D Einstein vacuum
  Ricci-flatness (`ricci4 = 0`), Minkowski/extremal specializations, and true 4D Levi-Civita
  horizon surface gravity (`∇_{ξ_ℋ} ξ_ℋ = κ_ℋ ξ_ℋ`) of `kerrIngoingPolarMetric4`.
- `DoubleNullBridge4.lean`: Finite-regularity (`C^k`, `k ≥ 4`) 4D double-null metric construction,
  degree-3 Taylor osculation transfer of the twice-contracted second Bianchi identity, Fréchet
  jet-vanishing lemmas, and reduction of all 50 equations (`ricci4 = 0` and `covDerivRicci4 = 0`
  along `{u = 0}`) to the tangential/transversal double-null constraint and incoming Bianchi
  hierarchy.
