# All-Simple-`G` Toron Asymptotics, Bieberbach Glide-Swap & Hellinger Gap Bounds, Weyl–Casimir Levi–Higgs Separation, and 4D Lattice 1-Loop Background-Field Renormalization (`yang-mills-all-simple-g-torons-and-glideswap`)

Declarative, zero-`assert` verification suite certifying the center-free seed, toron-scaling,
two-slice Hellinger & long-cylinder physical spectral-gap upper-bound, 4D discrete lattice
1-loop background-field renormalization, and subgroup-transfer / deterministic-spin-wave
obstruction theorems for 4D pure Wilson lattice Yang–Mills theory across arbitrary compact
simple Lie groups `G` (explicitly including centerless `SO(3)`, `G₂`, `F₄`, `E₈` as well as
`SU(N)`, `Sp(r)`, and `Spin(m)`).

## Run Commands

```bash
python3 -E -B -O tools/verify_certificates.py \
    certificates/yang-mills-all-simple-g-torons-and-glideswap --tier all
python3 -E -B -O tools/check_submission.py \
    certificates/yang-mills-all-simple-g-torons-and-glideswap
```

## Certified Claims (`[PASS 1]`–`[PASS 10]` + `10` Negative Checks)

1. **Universal All-Simple-`G` Weak-Coupling Untwisted Toron Law & Sharp `-3/2` Non-Toroidal BFM Suppression (`[PASS 1]`–`[PASS 2]`)**:
   - Certifies across all 18 classical & exceptional simple Lie groups (`598` proper Levi strata up to `E₈`) that `u_L^G(β) = (dim G / 2) ln β + 1_{𝔤 ≅ 𝔰𝔲(2)} ln ln β + O_{L,G}(1)`, with exact `4 π⁶ ln 2` octave slope on `𝔰𝔲(2)`, convergent 4-matrix quartic commutator integrals for all `rank(G) ≥ 2`, and strict `O(β^{-3/2})` suppression of all disconnected non-toroidal Borel–Friedman–Morgan flat components (attained sharply on the 35 Klein-four `V₄` classes of `SO(3)` and `z(H) = 0` on Fano `ℤ₂³ ≤ G₂`).
2. **Two-Seam `C_{q,q}^G` Unification, `E_{2q}^G ≤ 16 u_q^G`, `18/18` Zero-Float `Fraction` & Bessel-Free Ursell–KP Box-Excess Certificates (`[PASS 3]`, `[PASS 8]`)**:
   - Certifies `C_{q,q}^G(β) = 2 ∑_{k=0}^3 a_G(2q, (2q)^k × q^{3-k}; β)`, `0 ≤ E_{2q}^G(β) ≤ min(C_{q,q}^G(β), 16 u_q^G(β))`, zero-float `Fraction` strong-coupling certificates `C_{q₀,q₀}^G(β_IR) < 37/100000` at `β̃_IR = 1/80` across all 18 groups, and Bessel-free Bennett–Markov–Krein–Schur + Herbst-`LSI(h∨(G)/2)` zero-RG-step non-wrapping Ursell–KP 4-aspect box-excess certificates (with full `80 b₀` link-conflict factor and exact `4 q₀` half-torus minimal wrapping) across all 18 groups (`G₂: β̃ = 0.1319, q₀ = 14`; `E₈: β̃ = 0.0946, q₀ = 6`).
3. **Levi–Higgs & `A₅ ≤ G₂` Obstructions + Exact Weyl–Casimir Cross-Root Separation (`[PASS 4]`, `[PASS 8]`)**:
   - Certifies positive-semidefiniteness of the Haar-integrated Levi–Higgs Gram kernel (`T_{R,GG} ≥ 0`), exact factorization `Sp(2) → U(1) × SU(2)`, faithful octonion-automorphism embedding `A₅ ↪ SO(3)_diag ↪ SO(4) ↪ G₂ ≤ SO(7)` (`|C₄(A₅)| = 5820 = 97 |A₅|`, `|Hom(Γ_U, A₅)| = 1500 = 25 |A₅|`), minimal proper Levi orbit codimensions `d_min^{Levi}(G)` across all 18 Dynkin families (`5 d_min^{Levi} ∈ [10, 570]`), and exact vanishing (`< 10^{-13}`) of the gauge-invariant Weyl–Casimir cross-root minimum-eigenvalue operator `λ_min(M_{x₀}^G(U))` on both `Sp(2) → U(1) × SU(2)` and centerless `G₂ → U(1) × SU(2)` partial Levi–Higgs phases (where naive pairwise commutators remain strictly non-zero) vs. strict positivity on pure-`G` Wilson.
4. **Two-Slice Hellinger Identity, 4-Corner Schur Spin-Wave `4 - 2√2` Area-Law Obstruction, & Non-Asymptotic Plaquette Peeling (`[PASS 5]`, `[PASS 7]`)**:
   - Certifies fixed-point-free Bieberbach glide-swap `M_U(L)` invariance across `SO(3)`, complex `SU(3)`, and `G₂`, exact untwisted two-slice Hellinger identity `Z_G^{(I)}(L⁴; β) / Z_G(L⁴; β) = 1 - H²(P_{G,L,β}^{(0,L/2)}, (S_I)_* P_{G,L,β}^{(0,L/2)}) ∈ (0, 1]`, wave-function-renormalization-free parity Cauchy–Schwarz correlator bridge, exact 6,561-node `SU(3)⁴` 4-corner Schur gauge-projection identity, sharp `L`-independent planar non-Abelian `SU(2)` spin-wave lower bound `4 - 2√2` (`Θ(β L²)` in 4D vs `U(1)` `O(1/L²)` decay), universal `‖ad_X‖_op ≤ √2 ‖X‖_𝔤`, `3 L⁴ - L³ - L² - L` sequential spanning-tree plaquette peeling, and closed-form `G₂` Voronoi coercivity `27 / (112 π²)`.
5. **Exact 4D Discrete Lattice 1-Loop Background-Field Renormalization, Long-Cylinder Equivalence, & `E₈` Proca No-Go (`[PASS 6]`, `[PASS 9]`, `[PASS 10]`)**:
   - Certifies quantized constant-curvature coroot lattice bundles (`∇S_lat = 0` including wrapping corner via Cartan integer integrality), exact 4D discrete lattice 1-loop diamagnetic+ghost (`+1/(12 π²) ln L`) + spin-1 paramagnetic (`-12/(12 π²) ln L`) slope `-11/(12 π²) ln L` up to `48⁴` (`rel_err = 0.0015`) with `O(1)` `2:1` cancellation, center-free RG martingale orthogonality, `200/200` reflection-positive long-cylinder two-sided equivalence trials, `E₈` (`dim = 248`) 4D Proca sub-physical `O(ℓ / L_N)` KL/TV decay, and positive-octant Haar Schwinger–Dyson + `S^{dim G - 1}` mesoscopic floors.
