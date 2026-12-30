# All-Simple-`G` Toron Asymptotics, Bieberbach Glide-Swap Gap Bounds, and Levi–Higgs Obstructions (`yang-mills-all-simple-g-torons-and-glideswap`)

Declarative, zero-`assert` verification suite certifying the center-free seed, toron-scaling,
physical spectral-gap upper-bound, and subgroup-transfer obstruction theorems for 4D pure Wilson
lattice Yang–Mills theory across arbitrary compact simple Lie groups `G` (explicitly including
centerless `SO(3)`, `G₂`, `F₄`, `E₈` as well as `SU(N)`, `Sp(r)`, and `Spin(m)`).

## Run Commands

```bash
python3 -E -B -O tools/verify_certificates.py \
    certificates/yang-mills-all-simple-g-torons-and-glideswap --tier all
python3 -E -B -O tools/check_submission.py \
    certificates/yang-mills-all-simple-g-torons-and-glideswap
```

## Certified Claims (`[PASS 1]`–`[PASS 6]` + `6` Negative Tamper Checks)

1. **Universal All-Simple-`G` Weak-Coupling Untwisted Toron Law & Sharp `-3/2` Non-Toroidal BFM Suppression (`[PASS 1]`–`[PASS 2]`)**:
   - Certifies across all 18 classical & exceptional simple Lie groups (`598` proper Levi strata up to `E₈`) that `u_L^G(β) = (dim G / 2) ln β + 1_{𝔤 ≅ 𝔰𝔲(2)} ln ln β + O_{L,G}(1)`, with exact `4 π⁶ ln 2` octave slope on `𝔰𝔲(2)`, convergent 4-matrix quartic commutator integrals for all `rank(G) ≥ 2`, and strict `O(β^{-3/2})` suppression of all disconnected non-toroidal Borel–Friedman–Morgan flat components (attained sharply on the 35 Klein-four `V₄` classes of `SO(3)` and `z(H) = 0` on Fano `ℤ₂³ ≤ G₂`).
2. **Two-Seam `C_{q,q}^G` Unification, `E_{2q}^G ≤ 16 u_q^G`, & `18/18` Zero-Float `Fraction` Strong-Coupling Certificates (`[PASS 3]`)**:
   - Certifies `C_{q,q}^G(β) = 2 ∑_{k=0}^3 a_G(2q, (2q)^k × q^{3-k}; β)`, `0 ≤ E_{2q}^G(β) ≤ min(C_{q,q}^G(β), 16 u_q^G(β))`, and `C_{q₀,q₀}^G(β_IR) < 37/100000 = 3.7×10^{-4}` in exact `fractions.Fraction` arithmetic at `β̃_IR = 1/80` across all 18 classical & exceptional simple Lie groups (`SO(3): q₀ = 26`, `G₂: q₀ = 28`, `F₄: q₀ = 30`, `E₈: q₀ = 32`).
3. **Locally `G`-Gauge-Invariant Reflection-Positive Levi–Higgs Obstruction & Simple Centerless `A₅ ≤ G₂` Counterexample (`[PASS 4]`)**:
   - Certifies positive-semidefiniteness of the Haar-integrated Levi–Higgs Gram kernel (`T_{R,GG} ≥ 0`), exact factorization of `Sp(2)` onto `U(1) × SU(2)` (ruling out embedded-`SU(2)` subgroup transfer without Weyl-transitive cross-root coupling), and faithful octonion-automorphism embedding `A₅ ↪ SO(3)_diag ↪ SO(4) ↪ G₂ ≤ SO(7)` (`|C₄(A₅)| = 5820 = 97 |A₅|`, `|Hom(Γ_U, A₅)| = 1500 = 25 |A₅|`).
4. **Center-Free Bieberbach Glide-Swap 4-Manifold `M_U(L)` Two-Ratio Gap Upper Bound & All-`G` Cutoff-Free Mesoscopic Ingredients (`[PASS 5]`–`[PASS 6]`)**:
   - Certifies fixed-point-free `U(x₁,x₂,x₃) = (x₂, x₁, x₃ + L/2)` transfer-kernel invariance across `SO(3)`, complex `SU(3)`, and `G₂`, toron-lifting `Z_G^{(U)}(L⁴; β) / Z_G(L⁴; β) ≍ β^{-(dim G)/4}` (`rank ≥ 3` and `B₂, C₂, G₂, F₄, E_{6,7,8}`), two-ratio spectral bounds on `m_N^G(r₁)`, `d = 4` zero-mode `L`-scale cancellation, positive-octant Haar Schwinger–Dyson divergence-freeness, and `S^{dim G - 1}` spherical observable variance floors across `dim G ∈ {3, 8, 14, 52, 248}`.
