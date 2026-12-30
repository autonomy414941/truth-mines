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

## Certified Claims (`[PASS 1]`–`[PASS 19]` + `19` Negative Checks)

1. **Universal All-Simple-`G` Weak-Coupling Untwisted Toron Law, Sharp `-3/2` BFM Suppression, & Cohomology-Sharp `3 L⁴ - 3` Peeling / Mesoscopic Polynomial Exclusion (`[PASS 1]`, `[PASS 2]`, `[PASS 16]`)**:
   - Certifies across all 18 classical & exceptional simple Lie groups (`598` proper Levi strata up to `E₈`) that `u_L^G(β) = (dim G / 2) ln β + 1_{𝔤 ≅ 𝔰𝔲(2)} ln ln β + O_{L,G}(1)` (`4 π⁶ ln 2` Wishart slope on `𝔰𝔲(2)`, `-3/2` non-toroidal BFM gap), constructs the cohomology-sharp `3 L⁴ - 3 = rank(d₁)` triangular unit-Jacobian plaquette-peeling diffeomorphism (`45, 240, 765` on `L = 2, 3, 4` with exact `6 L²` `G₂` corner commutators `[W_μ, W_ν]`, yielding all-`L` `E[s_ρ(U_p)] ≤ C / β` and `γ_lat^G ≤ C max(L^{-1/2}, β^{-1/7})`), and proves `R_L ≤ (1 + x²)/(1 + x)²` (`L γ_lat^G > 7.899` whenever `u_L^G < 3.7×10^{-4}`, excluding `u_L^G < 3.7×10^{-4}` up to polynomial mesoscopic boxes `1 ≤ L ≤ β^{1/30}`).
2. **Two-Seam `C_{q,q}^G`, Periodic-Purity `0⁺⁺`, Diagonal-Root Excited-Trace Equivalence, Exact Coroot-Torus & Exceptional Zero-Float Racah–Speiser KP Certificates up to `E₈`, & 1-Plaquette Fisher-Zero Dichotomy (`[PASS 3]`, `[PASS 8]`, `[PASS 11]`, `[PASS 15]`, `[PASS 17]`, `[PASS 19]`)**:
   - Certifies `C_{q,q}^G(β) = 2 ∑_{k=0}^3 a_G(2q, (2q)^k × q^{3-k}; β)`, `exp(a_G(2m, R)) = ∫ √p_{2m,R}^G(U, U) dU`, `∑_{k=0}^3 ln(1 + A_q^{(k)}) ≤ C_{q,q}^G ≤ 2 ∑_{k=0}^3 ln(1 + A_q^{(k)})`, zero-float `Fraction` (`β̃_IR = 1/80`), Bessel-free Bennett–Schur (`18/18` groups), exact coroot-torus Weyl–Parseval KP bounds (`G₂: β̃_box ≥ 0.2993`, `SO(7): ≥ 0.3191`, `F₄: ≥ 0.5258`, `42.1×` vs `1/80`), zero-float Racah–Speiser + next-irrep Parseval KP certificates across `F₄`, `E₆(27)` (`β̃_box ≥ 0.5356`, `β ≥ 28.9`), `E₇(56)` (`β̃_box ≥ 0.4387`, `β ≥ 36.9`), and `E₈(248)` (`β̃_box ≥ 0.4336`, `β ≥ 53.8`, `5.4×` above `W₁` threshold `10.04`), `Cov_{4n×R}(O(0), O(2n)) ≤ Osc(O)² (S_{2n}/2 + S_{2n}²)` (`600/600` trials), AND the 1-plaquette complex Fisher-zero dichotomy (`|Z₁(β̃ + i ỹ)|/Z₁(β̃) ≥ cos(33/(8 π)) > 0.2549` on `|ỹ| ≤ 11/(24 π)` for `G₂` vs. exact Cauchy-winding-`+1` right-half-plane Fisher zeros `Re z̃₁ > 0` on `SU(3), Sp(2), G₂, SU(8)` pinching toward `β̃_GWW = 1`).
3. **Levi–Higgs, Pure-Link `R`-Mixture & `A₅ ≤ G₂` Obstructions + Conditional Star Weyl–Casimir Regeneration & Complete `Sp(n)` / `SO(3)` Degenerate-Staple Gap Resolution (`[PASS 4]`, `[PASS 8]`, `[PASS 12]`, `[PASS 13]`, `[PASS 18]`)**:
   - Certifies Levi–Higgs Gram PSD (`T_{R,GG} ≥ 0`), `Sp(2) → U(1) × SU(2)` decoupling, `A₅ ↪ G₂` (`1500 / 5820 = 25 / 97`), vanishing of `λ_min(M_{x₀}^G(U))` on `Sp(2)` & `G₂` partial Levi–Higgs phases, single-vertex 4-link star conditional Weyl–Casimir regeneration `β² E[λ_min(M_{x₀}^G) | U_∂ ⊂ SU(2)_α] > 0` (`294.8` on `Sp(2)`, `307.9` on `G₂` vs `0` on `R`-locked link mixtures), AND resolves the open degenerate-staple spectral-gap problem on `Sp(2)` / `Sp(n)` and `SO(3)`: warped-product `S³`-fibration + `vMF_{S³}` Riccati variance bound `< 3/2` and `RP³` Bingham reduction yield sharp global Killing infima `1/4` on `Sp(2)` (`3 / (4(n + 1))` on `Sp(n)`) and `1/2` on `SO(3)`, contrasting with `O(e^{-c β})` collapse on `SU(N ≥ 3)`, `Spin(m ≥ 5)`, and centerless `G₂, F₄, E₈`.
4. **Center-Blind `0⁺⁺` Cubic-Quadratic Dual-Coxeter Identification, Compact-Ball `O(4)` OS-RP Smearing, & `L = 320` Pythagorean `SO(4)` Restoration (`[PASS 14]`, `[PASS 17]`)**:
   - Certifies `∑ f_{abc}² = 2 (dim G) h∨(G)` (`SU(2), SU(3), G₂`), Chevalley `C = +1` symmetry of `Q₃^G(x) = -∑ ⟨[F_{μν}, F_{νρ}], F_{ρμ}⟩_𝔤` vs. `F ↦ -F` Gaussian/generalized-free vanishing (`Cov_GF(Q₃^G, Q₂^G) ≡ 0`), continuum contact coefficient `9 / (2 π⁶)`, Diagram II parity vanishing, 4D lattice mixing-invariant dual-Coxeter Wronskian `W_{3,2}^G(2, 3) > 0` (`ΔR_{3,2}^G / (2 h∨ g₀²) ≈ +0.1283` on `16⁴`), exact unmodified Osterwalder–Schrader reflection positivity of compact-ball auto-convolution smearing `Ψ_R = η_{R/2} * η_{R/2}` (`min_ev ≥ 0` vs. `-0.225 < 0` for unbuffered Gaussian time tails), and Pythagorean `(5m,0,0,0)` vs `(3m,4m,0,0)` `O(m^{-2})` decay up to `L = 320` (`0.1964 → 0.0035`, vs. `288/625` coarse hypercubic block retention).
5. **Two-Slice Hellinger Identity, 4-Corner Schur Spin-Wave `4 - 2√2` Area-Law Obstruction, & 4D Lattice 1-Loop Slope `-11/(12 π²)` (`[PASS 5]`, `[PASS 6]`, `[PASS 7]`, `[PASS 9]`, `[PASS 10]`)**:
   - Certifies Bieberbach glide-swap `M_U(L)` invariance, `Z_G^{(I)}/Z_G = 1 - H²(P^{(0,L/2)}, (S_I)_* P^{(0,L/2)})`, `6,561`-node `SU(3)⁴` 4-corner Schur identity, sharp all-`L` planar `SU(2)` spin-wave minimum `4 - 2√2`, `G₂` Voronoi coercivity `27 / (112 π²)`, 4D discrete lattice 1-loop slope `(-12 + 1)/(12 π²) ln L` up to `48⁴` (`rel_err = 0.0015`), `200/200` RP long-cylinder equivalence trials, and `E₈` Proca sub-physical `1/L_N` KL decay.
