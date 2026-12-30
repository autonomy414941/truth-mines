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

## Certified Claims (`[PASS 1]`–`[PASS 15]` + `15` Negative Checks)

1. **Universal All-Simple-`G` Weak-Coupling Untwisted Toron Law & Sharp `-3/2` Non-Toroidal BFM Suppression (`[PASS 1]`–`[PASS 2]`)**:
   - Certifies across all 18 classical & exceptional simple Lie groups (`598` proper Levi strata up to `E₈`) that `u_L^G(β) = (dim G / 2) ln β + 1_{𝔤 ≅ 𝔰𝔲(2)} ln ln β + O_{L,G}(1)`, with exact `4 π⁶ ln 2` Wishart slope on `𝔰𝔲(2)` and strict `O(β^{-3/2})` suppression of all non-toroidal BFM flat strata (`35` `V₄` classes of `SO(3)`, `z(H) = 0` on Fano `ℤ₂³ ≤ G₂`).
2. **Two-Seam `C_{q,q}^G`, Periodic-Purity `0⁺⁺`, Diagonal-Root Excited-Trace Equivalence & Exact Coroot-Torus Weyl–Parseval Certificates up to `F₄` (`[PASS 3]`, `[PASS 8]`, `[PASS 11]`, `[PASS 15]`)**:
   - Certifies `C_{q,q}^G(β) = 2 ∑_{k=0}^3 a_G(2q, (2q)^k × q^{3-k}; β)`, `exp(a_G(2m, R)) = ∫ √p_{2m,R}^G(U, U) dU`, universal factor-2 excited-trace equivalence `∑_{k=0}^3 ln(1 + A_q^{(k)}) ≤ C_{q,q}^G ≤ 2 ∑_{k=0}^3 ln(1 + A_q^{(k)})`, zero-float `Fraction` (`β̃_IR = 1/80`), Bessel-free Bennett–Markov–Krein–Schur (`18/18` groups), AND exact periodic coroot-torus Weyl–Parseval next-irrep subtraction certificates (`G₂: β̃_box ≥ 0.2993`, `SO(7): ≥ 0.3191`, `F₄: ≥ 0.5258`, `42.1×` vs `1/80`), plus `ln R_L^{-1} ≤ 2 u_L^G` and `Cov_{4n×R}(O(0), O(2n)) ≤ Osc(O)² (S_{2n}/2 + S_{2n}²)` (`600/600` spectral trials).
3. **Levi–Higgs, Pure-Link `R`-Mixture & `A₅ ≤ G₂` Obstructions + Conditional Star Weyl–Casimir Regeneration & Single-Link Kramers Dichotomy (`[PASS 4]`, `[PASS 8]`, `[PASS 12]`, `[PASS 13]`)**:
   - Certifies Levi–Higgs Gram PSD (`T_{R,GG} ≥ 0`), `Sp(2) → U(1) × SU(2)` decoupling, `A₅ ↪ G₂` (`1500 / 5820 = 25 / 97`), vanishing of `λ_min(M_{x₀}^G(U))` on `Sp(2)` & `G₂` partial Levi–Higgs phases, single-vertex 4-link star conditional Weyl–Casimir regeneration `β² E[λ_min(M_{x₀}^G) | U_∂ ⊂ SU(2)_α] > 0` (`294.8` on `Sp(2)`, `307.9` on `G₂` vs `0` on `R`-locked link mixtures), AND the single-link Kramers/LSI dichotomy (`SO(3)` SVD & quaternionic `Sp(r)` unimodality vs. exact closed-form `SU(N ≥ 3)` twin-center double-well barriers `6 cos(π/N)(cos(π/N) - (N-2)/N) β > 0`).
4. **Center-Blind `0⁺⁺` Cubic-Quadratic Dual-Coxeter Identification & `L = 320` Pythagorean `SO(4)` Restoration (`[PASS 14]`)**:
   - Certifies `∑ f_{abc}² = 2 (dim G) h∨(G)` (`SU(2), SU(3), G₂`), Chevalley `C = +1` symmetry of `Q₃^G(x) = -∑ ⟨[F_{μν}, F_{νρ}], F_{ρμ}⟩_𝔤` vs. `F ↦ -F` Gaussian/generalized-free vanishing (`Cov_GF(Q₃^G, Q₂^G) ≡ 0`), continuum contact coefficient `9 / (2 π⁶)`, zero-separation Diagram II parity vanishing, 4D discrete lattice `0⁺⁺` operator-mixing-invariant two-distance Wronskian `W_{3,2}^G(2, 3) > 0` (`ΔR_{3,2}^G / (2 h∨ g₀²) ≈ +0.1283` on `16⁴`), and Schwinger proper-time Pythagorean `(5m,0,0,0)` vs `(3m,4m,0,0)` `O(m^{-2})` anisotropy decay (`0.1964 → 0.0035` up to `L = 320`, vs. `288/625` coarse hypercubic block retention).
5. **Two-Slice Hellinger Identity, 4-Corner Schur Spin-Wave `4 - 2√2` Area-Law Obstruction, `3 L⁴ - L³ - L² - L` Peeling, & 4D Lattice 1-Loop Slope `-11/(12 π²)` (`[PASS 5]`, `[PASS 6]`, `[PASS 7]`, `[PASS 9]`, `[PASS 10]`)**:
   - Certifies Bieberbach glide-swap `M_U(L)` invariance, `Z_G^{(I)}/Z_G = 1 - H²(P^{(0,L/2)}, (S_I)_* P^{(0,L/2)})`, `6,561`-node `SU(3)⁴` 4-corner Schur identity, sharp all-`L` planar `SU(2)` spin-wave minimum `4 - 2√2`, `3 L⁴ - L³ - L² - L` peeling, `G₂` Voronoi coercivity `27 / (112 π²)`, 4D discrete lattice 1-loop slope `(-12 + 1)/(12 π²) ln L` up to `48⁴` (`rel_err = 0.0015`), `200/200` RP long-cylinder equivalence trials, and `E₈` Proca sub-physical `1/L_N` KL decay.
