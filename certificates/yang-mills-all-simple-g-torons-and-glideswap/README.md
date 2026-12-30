# All-Simple-`G` Toron Asymptotics, Periodic-Purity `0⁺⁺` & Hellinger Gap Bounds, Conditional Star Weyl–Casimir Regeneration, Single-Link Kramers Dichotomy, and 4D Lattice 1-Loop Renormalization (`yang-mills-all-simple-g-torons-and-glideswap`)

Declarative, zero-`assert` verification suite certifying the center-free seed, toron-scaling,
zero-involution `0⁺⁺` periodic-purity & two-slice Hellinger physical spectral-gap sandwiches,
single-vertex star conditional Weyl–Casimir regeneration, single-link conditional Kramers/LSI
dichotomy, 4D discrete lattice 1-loop background-field renormalization, and subgroup-transfer /
spin-wave obstructions for 4D pure Wilson lattice Yang–Mills theory across arbitrary compact
simple Lie groups `G` (including centerless `SO(3)`, `G₂`, `F₄`, `E₈` and `SU(N)`, `Sp(r)`, `Spin(m)`).

## Run Commands

```bash
python3 -E -B -O tools/verify_certificates.py \
    certificates/yang-mills-all-simple-g-torons-and-glideswap --tier all
python3 -E -B -O tools/check_submission.py \
    certificates/yang-mills-all-simple-g-torons-and-glideswap
```

## Certified Claims (`[PASS 1]`–`[PASS 13]` + `13` Negative Checks)

1. **Universal All-Simple-`G` Weak-Coupling Untwisted Toron Law & Sharp `-3/2` Non-Toroidal BFM Suppression (`[PASS 1]`–`[PASS 2]`)**:
   - Certifies across all 18 classical & exceptional simple Lie groups (`598` proper Levi strata up to `E₈`) that `u_L^G(β) = (dim G / 2) ln β + 1_{𝔤 ≅ 𝔰𝔲(2)} ln ln β + O_{L,G}(1)`, with exact `4 π⁶ ln 2` Wishart slope on `𝔰𝔲(2)` and strict `O(β^{-3/2})` suppression of all non-toroidal BFM flat strata (`35` `V₄` classes of `SO(3)`, `z(H) = 0` on Fano `ℤ₂³ ≤ G₂`).
2. **Two-Seam `C_{q,q}^G` & Periodic-Purity `0⁺⁺` Unification + `18/18` Rational & Bessel-Free Ursell–KP Certificates (`[PASS 3]`, `[PASS 8]`, `[PASS 11]`)**:
   - Certifies `C_{q,q}^G(β) = 2 ∑_{k=0}^3 a_G(2q, (2q)^k × q^{3-k}; β)`, `0 ≤ E_{2q}^G(β) ≤ min(C_{q,q}^G(β), 16 u_q^G(β))`, zero-float `Fraction` (`β̃_IR = 1/80`) and Bessel-free Bennett–Markov–Krein–Schur + Herbst-`LSI(h∨/2)` (`80 b₀` conflict, `4 q₀` half-torus wrapping) certificates `C_{q₀,q₀}^G < 3.7×10^{-4}` across all 18 groups, AND proves `ln R_L^{-1} = 2 a_G(2L, L³) ≤ 2 u_L^G` together with the zero-involution, zero-center `0⁺⁺` connected-correlator bound `Cov_{4n×R}(O(0), O(2n)) ≤ Osc(O)² (S_{2n}/2 + S_{2n}²)` yielding simultaneous two-sided physical gap bounds (`600/600` spectral trials).
3. **Levi–Higgs, Pure-Link `R`-Mixture & `A₅ ≤ G₂` Obstructions + Conditional Star Weyl–Casimir Regeneration & Single-Link Kramers Dichotomy (`[PASS 4]`, `[PASS 8]`, `[PASS 12]`, `[PASS 13]`)**:
   - Certifies Levi–Higgs Gram PSD (`T_{R,GG} ≥ 0`), `Sp(2) → U(1) × SU(2)` decoupling, `A₅ ↪ G₂` (`1500 / 5820 = 25 / 97`), vanishing of `λ_min(M_{x₀}^G(U))` on `Sp(2)` & `G₂` partial Levi–Higgs phases, single-vertex 4-link star conditional Weyl–Casimir regeneration `β² E[λ_min(M_{x₀}^G) | U_∂ ⊂ SU(2)_α] > 0` (`294.8` on `Sp(2)`, `307.9` on `G₂` vs `0` on `R`-locked link mixtures), AND the single-link Kramers/LSI dichotomy (`SO(3)` SVD & quaternionic `Sp(r)` unimodality vs. exact closed-form `SU(N ≥ 3)` twin-center double-well barriers `6 cos(π/N)(cos(π/N) - (N-2)/N) β > 0`).
4. **Two-Slice Hellinger Identity, 4-Corner Schur Spin-Wave `4 - 2√2` Area-Law Obstruction, & `3 L⁴ - L³ - L² - L` Peeling (`[PASS 5]`, `[PASS 7]`)**:
   - Certifies Bieberbach glide-swap `M_U(L)` invariance (`SO(3), SU(3), G₂`), `Z_G^{(I)}/Z_G = 1 - H²(P^{(0,L/2)}, (S_I)_* P^{(0,L/2)})`, `6,561`-node `SU(3)⁴` 4-corner Schur identity, sharp all-`L` planar `SU(2)` spin-wave minimum `4 - 2√2`, `‖ad_X‖_op ≤ √2 ‖X‖_𝔤`, `3 L⁴ - L³ - L² - L` peeling, and `G₂` Voronoi coercivity `27 / (112 π²)`.
5. **4D Discrete Lattice 1-Loop Background-Field Slope `-11/(12 π²)`, Long-Cylinder Equivalence, & `E₈` Proca No-Go (`[PASS 6]`, `[PASS 9]`, `[PASS 10]`)**:
   - Certifies quantized constant-curvature coroot bundles, 4D lattice 1-loop slope `(-12 + 1)/(12 π²) ln L` up to `48⁴` (`rel_err = 0.0015`) with `O(1)` `2:1` cancellation, `200/200` RP long-cylinder equivalence trials, `E₈` Proca sub-physical `1/L_N` KL decay, and positive-octant Haar Schwinger–Dyson + `S^{dim G - 1}` mesoscopic floors.
