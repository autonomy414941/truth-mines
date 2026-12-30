# 4D Pure SU(2) Yang-Mills Gear 2 Classical Z^4 Stationary Gap Rational & Integer-Polynomial Certificates

Declarative Python standard-library + `numpy` (`fractions.Fraction`, `int64`, and exact sparse
multivariate `PolyZ` polynomials over `Z`; zero `sympy`, zero bare `assert`s) proof certificates
for Stage-1 Exit Cell 1 (`Gear 2` / Bridge B: classical `Z^4` stationary `SU(2)` Wilson action gap
`S_def(U) > 12*pi^2/11 = 10.7668411648...`):

1. **`su2-gear2-riesz-sobolev-and-cup-repair`**:
   - Certifies `C_Sob(Z^4) <= 0.256679 < 257/1000` across `766,480` `S_4` Fourier-Riesz orbits of
     `[0, pi]^4` (`2.365x` Sobolev stationary floor gain) and universal non-flat stationary action
     floor `S_def(U) > 8/25 = 0.320000` across all `4,000` rational cells of `M_chord in (0, 2]`.
   - Verifies exact rational `(Z/4Z)^4` witness `U_wit` (`max_sigma N_+^2 / S_def > 1.99998 >> 1 + c_cup`)
     and certifies repaired 16-corner RMS (`M_chord <= 0.02185`) and single-corner path-telescope
     (`M_chord <= 0.0131`) zero-spline all-`k` chiral cube thresholds.
2. **`su2-gear2-halfmesh-m06842-and-lane-emden-0865`**:
   - Certifies `d_{Phi_b}(M_chord) > 0` across `M_chord in [0.0680, 0.0865]` (`+0.05469` at `0.0680`,
     `2.50x` over `+0.02188`) and exact 144-component 16-corner covariant Lane-Emden balance.
   - Unconditionally closes `S_def(U) > 12*pi^2/11` across **all `k(U) in Z`** up to chord cap
     **`M_chord(U) <= 3421/50000 = 0.068420`** (`max_bound = 0.9998733859 < 1`) via self-contained
     rational/integer synthesis of `Half mesh I` (`2,048` trace-Kato cells), `Half mesh II`
     (`97,513` integer `l^6` boxes), `Half mesh III` (`beta = 0.8070` + 24-variable `Z`-polynomial
     3-cube Bianchi identity), Bareiss-PD cubic B-spline Gram matrices (`a = 0.2540`), `1,024`-cell
     `gamma = 24` radial audit, `32,768 x 4` convexity breakpoints, and `16,384` imbalance bins.
3. **`su2-gear2-quadratic-green-and-chiral-thooft-03195`**:
   - Certifies quadratic-spline `1/6` massive-Green Color-Triple exclusions past `rho = 2/3`
     (`rho <= 0.6685 -> M_chord <= 0.06845`, `rho <= 0.672 -> 0.06740`, `rho = 0 -> 0.27080`),
     zero-spline 16-corner RMS gap `M_chord <= 0.02478`, Euler concave dual barriers `Lambda_dual < 1`
     when `S_avg` is dropped, and exact rational invariants of the 32-link locally stationary patch.
   - Proves over `Z` 18-variable chiral cubic decoupling, 48-variable Cartan-hook chiral orthogonality,
     and pointwise own-end cliff cancellation `l_C^0 + s_C`, and certifies across `2,000` rational
     interval cells of `z in (0, sqrt(6)*0.3195]` that minority-chiral `sqrt(3/11)` strictly dominates
     the single-cube 't Hooft cubic + quartic Bianchi budget (`1.253224` at `m = 0.3195`) with
     `min_ratio = 1.09015 >= 109/100 = 1.0900 > 1`, plus `k = 0` majority-chiral cup bounds through
     `M_chord <= 0.2400`.
4. **`su2-gear2-polar-schur-kato-and-cap-audit`**:
   - Certifies in pure `Fraction` arithmetic (zero `flint`) `Square-Root Test XV`'s 32-link facet
     Schur identity `G^T (A(1) - O) G == 0` and closed-space ranks `[11, 9, 14]`, reconstructs all
     9 cubes of `XV`'s Schur witness (`a_{C_0}/e_{C_0} < 4/25 = 0.1600`, `(l_{C_0}^0 + s_{C_0})/e_{C_0} < 39/100`,
     order-4 upgrade no-go `> 227/5`, zero-neighbor stationary flux `p_{C_0 D_0} = 1/4`), and verifies
     exact `Q(sqrt(2))` ratios on `XII`'s checkerboard harmonic mode.
   - Certifies an explicit zero-free `dF != 0` 2-form witness `F_23 = (1, 1, 10^6, 10^6)` on `(Z/4Z)^4`
     (`KG == 0`, `Q_lin < 65/100 < 1`) proving retained-hook Kato-Hodge coercivity requires 3-cube
     Bianchi holonomy, proves over `Z` (`PolyZ`) edge-paired Polar-Kato-Hodge `O_C/O_D` cancellation,
     zero-cube `1/eps` cancellation at stationarity, and 36-variable chiral Weitzenbock decoupling,
     and certifies the 7-point monotone Color-Triple curve `M_CT(rho)` (`0 -> 0.27080 .. 0.6685 -> 0.06845`).
5. **`su2-gear2-window1b-xxxii-and-xxxiv-audit`**:
   - Discharges `Square-Root Test XXXI-XXXII`'s `Re P_p >= 0` hypothesis unconditionally across
     `M_sin <= sqrt(6751)/100 = 0.82164` (`M_chord <= 0.92736`, `Re P_p >= +57/100 > 0`) via
     `Shell-7`'s `s_max < 157/100`, certifies `XXIX`'s degree-8 Bernstein radial-Green bounds at
     `m = 0.3195` (`> 1.150`) and `0.605` (`> 1`), and breaks `XXXII`'s `m = 0.3201` linearization
     wall via exact quadratic-in-`tau` secant convexity to extend all-`k` leading-triangle + full
     `8/3 |H|^2` absorption into Window `1B` through `m_sin = 0.3385` (`M_chord > 0.3436`, and
     through `m_sin = 0.8216` / `M_chord > 0.9272` for 2-color `det = 0` curvature).
   - Certifies on the exact Pythagorean rational out-of-plane affine Maxwell family `k in {20, 100}`
     (`eps_k = 6k/(k^2 - 1)`, `KG_0 = WG_0 = 0`, all 9 star amplitudes in `Q_{>0}`) that `Square-Root
     Test XXXIV`'s moving-midpoint site density satisfies `(-p_4 - s + corr - tr)(0) / eps_k^4 > +5/108 > 0`,
     proving a fourth-order pointwise site-density obstruction requiring inter-star divergence pairing.
