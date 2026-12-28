# Distinct-zero and Fourier-crowded multiplicity rigidity for higher-degree L-functions and infinite-order Hecke Größencharaktere

[Statement](Statement.lean) specifies three public claims on nontrivial zero multiplicities and critical-line-union proportions in `0 < Re(s) < 1, 0 < Im(s) ≤ T`:

1. `Claim.higherDegreeDistinctZeros` (`d ≥ 2`, conditional on `PrimeBound` and `IsPrimitiveSelberg`);
2. `Claim.higherDegreeCrowdedRigidity` (`d ≥ 2`, `1 ≤ k`, `d ≤ 2k + 1`, conditional on `PrimeBound` and `IsPrimitiveSelberg`);
3. `Claim.discEightHeckeZeroRigidity` (**unconditional**, for every nonzero integer power `ψ^j`, `j ≠ 0`, of the canonical infinite-order Hecke Größencharakter on `ℤ[√2]` from `TruthMines.Results.SubWeyl.DiscEight`, including an explicit `Family 2` admissibility and `IsPrimitiveSelberg` realization).

## 1. Complete Analytic Proof of the Unconditional Fixed-Cutoff Degree-`d` Pair-Correlation Functional (`β₀ = 5/4`)

Fix `d ≥ 2`, an admissible `F : HybridDensity.Family d` satisfying `PrimeBound F A`, and `x ∈ F.twists` satisfying `IsPrimitiveSelberg F x`.

1. **Non-degeneracy, closed-strip zero localization, and boundary finiteness**:
   From `F.Admissible.mult`, `F.Admissible.invMult`, and `F.a * F.b = 1`, we have `F.a 1 = 1`, so `F.L x s → 1` as `Re(s) → +∞` via `F.Admissible.series` and `F.Λ x` is not identically zero. From `Family.Admissible.invMean` (`HybridDensity/Energy.lean`) and Cauchy–Schwarz (`HybridDensity/Growth.lean`), `LSeries (twist x F.b) s` converges absolutely on `1 < Re(s)`, giving `(F.L x s) * LSeries (twist x F.b) s = 1` and `F.Λ x s ≠ 0` for `Re(s) > 1`. By `F.Admissible.reflection`, every zero `ρ = β + iγ` of `F.Λ x` lies in the closed strip `0 ≤ β ≤ 1`, and `HybridDensity.logFreeDensity` at `σ = 1` implies that at most `O_{F,x}(1)` zeros lie on the boundary lines `Re(s) ∈ {0, 1}`.

2. **Conjugated residue identity on the closed strip at shift width `β₀ = 5/4` (`σ = 7/4`)**:
   Write each closed-strip zero `ρ` (`0 ≤ Re ρ ≤ 1`) of `F.Λ x` with analytic multiplicity `m_ρ = analyticOrderNatAt (F.Λ x) ρ` as `ρ = 1/2 + δ_ρ + iγ_ρ` (`|δ_ρ| ≤ 1/2`). For any two zeros `ρ, ρ'`, set `u_{ρ,ρ'} := ρ + conj(ρ') - 1 = (δ_ρ + δ_{ρ'}) + i(γ_ρ - γ_{ρ'})`. Because `|Re(u_{ρ,ρ'})| = |δ_ρ + δ_{ρ'}| ≤ 1 < 5/4 = β₀`, neither pole of `((t - γ_ρ) + iδ_ρ)² + (5/4)²` nor of `((t - γ_{ρ'}) - iδ_{ρ'})² + (5/4)²` crosses `ℝ`. Residue evaluation (`Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh`, *Acta Arith.* 214 (2024), 357–376, Lemma 3 at `β₀ = 5/4`) gives for all `x ≥ 1`:
   $$
   \int_{-\infty}^{\infty} \left|\sum_{0 < \gamma_\rho \le T} m_\rho\,\frac{(5/2)\, x^{\delta_\rho + i(\gamma_\rho - t)}}{(5/4)^2 + ((t - \gamma_\rho) + i\delta_\rho)^2}\right|^2 dt
   = \frac{8\pi}{5}\, F_{5/4}(x, T),
   $$
   where `w_{5/4}(0) = 1` and (summing over all closed-strip zeros `0 ≤ Re ρ ≤ 1, 0 < γ_ρ ≤ T`):
   $$
   F_{5/4}(x, T) := \sum_{0 < \gamma_\rho, \gamma_{\rho'} \le T} m_\rho m_{\rho'}\, x^{\rho + \overline{\rho'} - 1}\, w_{5/4}\!\big(\rho + \overline{\rho'} - 1\big),
   \qquad
   w_{5/4}(u) := \frac{25}{25 - 4 u^2}.
   $$

3. **Explicit contour evaluation (`5`-disk `DiskPoles` covering), Gamma-pole budget, and `x = 1` Riemann–von Mangoldt asymptotic**:
   Let `S` be the finite shift set from `F.Admissible.arch`, so `θ₀ := min_{j} (Re(F.shift x j) + 1/2) > 0`, and set `T₀ := max_{μ ∈ S} |Im μ| + 10`. Define `W(s; t, x) := (5/2) x^{s - 1/2 - it} / ((5/4)² - (s - 1/2 - it)²)` (simple poles at `s_± = 1/2 ± 5/4 + it` with residues `∓ x^{± 5/4}`).
   Using `HybridDensity/Reflection.lean` (lines 127–152) and `HybridDensity/Growth.lean` for vertical-strip upper bounds on `F.Λ x` together with a right-line center lower bound at `Re(s) = 2`, `HybridDensity/LocalJensen.lean` bounds `N(t + 1) - N(t) ≪_{F,x} log(|t| + 2)`, so pigeonhole selects zero-avoiding heights `R_m ∈ [m, m + 1]` at distance `≫ (log m)⁻¹` from every zero. Stepping leftward across five overlapping disks of radius `3/2` from `Re(s) = 2` to `[-2, 3]` via `Core/NumberTheory/Analytic/DirichletZeros/DiskPoles.lean` (`norm_logDeriv_sub_disk_poles`) gives `‖logDeriv (F.Λ x) (τ ± i R_m)‖ ≪_{F,x} log² m` uniformly on `τ ∈ [-2, 3]`. Apply Cauchy's residue theorem to `W(s; t, x) (-Λ'/Λ)(s)` on `[-2, 3] × [-R_m, R_m]` (`m → ∞`, inside which entire `F.Λ x` has no Gamma poles):
   * On `Re(s) = -2`, `(-Λ'/Λ)(s) = -conj((-Λ'/Λ)(1 - conj s))` with `Re(1 - conj s) = 3 > 1`; shifting `Re(s) → -∞` crosses zero poles, so the `Re(s) = -2` integral vanishes identically and only the `s_- = -3/4 + it` residue survives.
   * On `Re(s) = 3`, closing each `c_n n^{-s}` term to `+∞` (`n ≥ x`) or `-∞` (`n < x`) combines with the `s_+` residue to give `-∑_{n ≥ 2} c_n n^{-1/2 - it} min{(n/x)^{5/4}, (x/n)^{5/4}}` (`c_n := logCoeff F n * x.χ n`, noting `c_1 = 0` since `log 1 = 0`), while shifting the archimedean digamma sum across `s_+`, `s_-`, and the trivial-zero poles `s = -μ_j - 2k` (`k ≥ 0`, residue `+1` of `-Γ_ℝ'/Γ_ℝ(s + μ_j)`) yields for all `x ≥ 1` and `t ∈ [T₀, T]`:
   $$
   \sum_{\rho} m_\rho\,\frac{(5/2)\, x^{\delta_\rho + i(\gamma_\rho - t)}}{(5/4)^2 + ((t - \gamma_\rho) + i\delta_\rho)^2}
   = -\sum_{n=2}^{\infty} \frac{c_n}{n^{1/2 + it}} \min\!\left\{\left(\frac{n}{x}\right)^{5/4}, \left(\frac{x}{n}\right)^{5/4}\right\}
     + x^{-5/4}\!\left(d \log\frac{t}{2\pi} + \log(F.\mathrm{conductor}\ x) - \sum_{n=2}^{\infty} \frac{\overline{c_n}}{n^{7/4 - it}} + O_{F,x}\!\left(\frac{1}{t}\right)\right)
     - \sum_{j=1}^{d} \sum_{k=0}^{\infty} W(-\mu_j - 2k; t, x).
   $$
   Since `|x^{-\mu_j - 2k - 1/2 - it}| ≤ x^{-θ₀}` and `|(5/4)² - (-\mu_j - 2k - 1/2 - it)²| ≫_S k² + t²` for `t ≥ T₀`, the trivial-zero series is `O_{F,x}(x^{-θ₀} / t)` pointwise with `L²([T₀, T])` norm `O_{F,x}(x^{-θ₀}) = O_{F,x}(1)`.
   * **Riemann–von Mangoldt asymptotic (`x = 1`)**: Integrating the `x = 1` identity over `t ∈ [T₀, T]` gives `d T log T + O_{F,x}(T)` on the right (`∑_{n ≥ 2} ‖c_n‖ / (n^{7/4} log n) < ∞`). On the left, Cauchy's theorem on the horizontal strip `|δ_ρ| ≤ 1/2 < 5/4` gives `∫_ℝ (5/2) / ((5/4)² + (u + iδ_ρ)²) du = 2π` for every closed-strip zero `ρ`; `LocalJensen` bounds the `T₀, T` tails by `O_{F,x}(log² T)`, and subtracting the `O_{F,x}(1)` boundary zeros on `Re(s) ∈ {0, 1}` establishes `zeroCount (F.Λ x) T = (d / (2π)) T log T + O_{F,x}(T)`.

4. **Fixed smooth cutoff `η_{δ'}`, `DirichletMoments.exponential_mean_square_le`, prime–archimedean cross term, and boundary-zero HS transfer**:
   Fix a cutoff margin `δ' ∈ (0, 1/4)` and define `η = η_{δ'} := c_{δ'} χ_{δ'} √f_d* ∈ C_c^∞((-1/2, 1/2))` (following Cobeli–Zaharescu §6, where `f_d*(u) = cos(√2 u / d) / (√2 d sin(1 / (d √2))) > 0` on `[-1/2, 1/2]`, `χ_{δ'} ∈ C_c^∞((-1/2 + δ'/2, 1/2 - δ'/2))` is even with `0 ≤ χ_{δ'} ≤ 1` and `χ_{δ'} ≡ 1` on `[-1/2 + δ', 1/2 - δ']`, and `c_{δ'} > 0` normalizes `∫ η² = 1`). Set `f := η² ∈ C_c^∞((-1/2 + δ'/2, 1/2 - δ'/2))`, `K(z) := ∫ f(u) e^{-2π i u z} du`, and `Q := f ∗ f ∈ C_c^∞((-1 + δ', 1 - δ'))`, so `Q(0) = ∫ f(u)² du = ∫ η(u)⁴ du` and `1 ≤ x = T^{|α|} ≤ T^{1 - δ'}` on `supp(Q)`.
   * **Truncation**: By `BGST` Lemma 4 with `LocalJensen` and `|δ_ρ| ≤ 1/2`, truncating `t ∈ ℝ` to `[T₀, T]` and extending `0 < γ_ρ ≤ T` to all closed-strip zeros incurs `L²` error `O_{F,x}(x log³ T) = O_{F,x}(T^{1 - δ'} log³ T) = o(T log T)`.
   * **Prime–archimedean mixed `L²([T₀, T])` inner product**: Because `c_1 = 0`, one integration by parts in `t` gives `∫_{T₀}^T n^{-it} log(t / (2π)) dt = O(log T / log n)` for every `n ≥ 2`. Splitting `2 ≤ n ≤ x` (Cauchy–Schwarz on `M(log x) ≪ log² x`) and `n > x` (`∑ ‖c_n‖ / (n^{7/4} log n) < ∞`) bounds the prime–archimedean cross inner product on `[T₀, T]` by `O_{F,x}((x^{-3/4} + 1) log² T) = O_{F,x}(log² T) = o(T log T)` uniformly for all `x ≥ 1`.
   * **Dyadic `exponential_mean_square_le` off-diagonal**: Decomposing `n ∈ (2^m, 2^{m+1}]` (`|log n₁ - log n₂| ≥ 2^{-m-1}`) and applying `DirichletMoments.exponential_mean_square_le` (`Core/NumberTheory/Analytic/DirichletMoments/PolynomialMean.lean:33`) on `[T₀, T]` bounds the prime off-diagonal `L²([T₀, T])` contribution by `O_{F,x}(x log² T) = o(T)` using `M(R) := ∑_{1 ≤ n ≤ e^R} ‖c_n‖² / n ≪_{F,x} R²`.
   * **Direct complex-ordinate weight removal & Karamata evaluation**: Set `z_ρ := i(ρ - 1/2) log T / (2π) = (-γ_ρ + iδ_ρ) log T / (2π)` for every closed-strip zero `0 ≤ Re ρ ≤ 1, 0 < γ_ρ ≤ T`. Then `i(ρ + conj(ρ') - 1) log T / (2π) = z_ρ - conj(z_{ρ'})` and `|Re(ρ + conj(ρ') - 1)| ≤ 1 < 5/2`, so entire continuation of `Q̂''(z) = -4π² z² K(z)²` gives `K(z_ρ - conj(z_{ρ'}))² = (Q̂(z_ρ - conj(z_{ρ'})) - (4 / (25 log² T)) Q̂''(z_ρ - conj(z_{ρ'}))) w_{5/4}(ρ + conj(ρ') - 1)`. Real-variable Weierstrass/Karamata approximation from `IsPrimitiveSelberg F x` gives `sup_{α ∈ [0, 1]} |M(α L) / L² - α² / 2| → 0` (`L = log T`), evaluating `r ∈ {Q, Q''}` on `Z_{T,closed}` as `limsup_{T → ∞} E_K(Z_{T,closed}) / N(T) ≤ R_d(η_{δ'}) := d ∫ η_{δ'}⁴ + (2 / d) ∫_0^1 α (η_{δ'}² ∗ η_{δ'}²)(α) dα`.
   * **Open-strip transfer (`InStripUpTo`)**: On `ℋ_ℝ` (§2.1), `A_{closed} = A_{open} + B_{boundary}`, where `B_{boundary}` sums the `O_{F,x}(1)` boundary zeros on `Re(s) ∈ {0, 1}` (`|y_ρ| = log T / (4π)`). On `supp(η_{δ'}) ⊂ [-1/2 + δ'/2, 1/2 - δ'/2]`, `|f_z(u)| ≤ ‖η_{δ'}‖_∞ T^{1/4 - δ'/4}`, so `‖B_{boundary}‖_{HS} ≪_{F,x,δ'} T^{1/2 - δ'/2}`. By the Hilbert–Schmidt triangle inequality `‖A_{open}‖_{HS} ≤ ‖A_{closed}‖_{HS} + ‖B_{boundary}‖_{HS}`,
   $$
   E_K(Z_{T,\mathrm{open}}) = \|A_{\mathrm{open}}\|_{\mathrm{HS}}^2 \le E_K(Z_{T,\mathrm{closed}}) + O_{F,x,\delta'}\!\left(T^{1 - \delta'/2}\sqrt{\log T}\right),
   $$
   so `limsup_{T → ∞} E_K(Z_{T,open}) / N(T) ≤ R_d(η_{δ'})` for every fixed `δ' ∈ (0, 1/4)`. Finally, after obtaining the `T → ∞` counting lower bounds at fixed `(δ', ε)`, letting `ε → 0⁺` and `δ' → 0⁺` uses `η_{δ'}² → f_d*` in `L¹` and `L²` (`∫ η_{δ'}⁴ → ∫ (f_d*)²`) to send `R_d(η_{δ'}) → R_d*`.

## 2. Spectral-Theorem-Free Real-Hilbert Operator & Rank-Free Tangent Proof (`distinctBound` & `crowdedBound`)

1. **Real Hilbert space operator `A` on `ℋ_ℝ`**:
   On `L²([-1/2, 1/2], ℂ)` with `(J v)(u) := conj(v(-u))` and real Hilbert `+1`-eigenspace `ℋ_ℝ := {v ∈ L² : J v = v}`, `f_z(u) := η(u) e^{-2π i z u}` (`η = η_{δ'}` real even, `‖η‖₂ = 1`) satisfies `⟨f_z, f_{z'}⟩ = K(z - conj(z'))` and `J f_z = f_{conj(z)}`. By `F.Admissible.reflection`, `Z_T := Z_{T,open}` is `conj`-invariant with `m_{conj(z)} = m_z`, so `A v := ∑_{z ∈ Z_T} m_z ⟨v, J f_z⟩ f_z` restricts to the finite-rank real symmetric operator on `ℋ_ℝ` (cf. Alpöge–Furman `arXiv:2608.13637v2` / Cobeli–Zaharescu `arXiv:2610.23467v1` §4):
   $$
   A = \sum_{x \in Z_T \cap \mathbb{R}} m_x\, (f_x \otimes f_x)
     + \sum_{\{z, \bar{z}\} \subset Z_T \setminus \mathbb{R},\, \operatorname{Im} z > 0} 2 m_z\, (g_z \otimes g_z - h_z \otimes h_z),
   $$
   with `g_z := (f_z + f_{conj(z)}) / 2 ∈ ℋ_ℝ`, `h_z := (f_z - f_{conj(z)}) / (2i) ∈ ℋ_ℝ`, `‖g_z‖² - ‖h_z‖² = Re⟨f_z, f_{conj(z)}⟩ = K(0) = 1`, `tr_{ℋ_ℝ}(A) = N := zeroCount (F.Λ x) T`, and `‖A‖_{HS(ℋ_ℝ)}² = ∑_{z, z' ∈ Z_T} m_z m_{z'} K(z - conj(z'))² = E_K(Z_T)`.

2. **Real-symmetric Fourier compression (`O(T^{-7/2} (log T)^{-4})` trace error)**:
   Every Fourier mode `e_m(u) = e^{-2π i m u}` (`m ∈ ℤ`) lies in `ℋ_ℝ`. For `z = x_ρ + i y_ρ ∈ Z_T`, `x_ρ = -γ_ρ log T / (2π) ∈ [-L_T, 0)` with `L_T = T log T / (2π) = (1/d + o(1)) N` and `|y_ρ| < log T / (4π)`. Let `Π_M` be orthogonal projection onto `V_{M,ℝ} := span_ℝ {e_m : -⌈L_T + ε N⌉ ≤ m ≤ ⌊ε N⌋} ⊂ ℋ_ℝ` of real dimension `D_M = (1/d + 2ε + o(1)) N`. Three-fold integration by parts gives `|⟨f_z, e_m⟩| ≤ ‖η‴‖₁ T^{1/4} / (8π³ |x_ρ - m|³)`, so `‖(I - Π_M) f_z‖₂² ≪_{δ',ε} T^{-9/2} (log T)^{-5}`, `‖Π_M A Π_M‖_{HS}² ≤ E_K(Z_T)` (Bessel), and `N_eff := tr(Π_M A Π_M) = N - O_{δ',ε}(T^{-7/2} (log T)^{-4})`.

3. **Spectral-Theorem-Free Rank-Free Adapted-Flag Tangent Lemma**:
   Let `W` (`dim_ℝ W = D`) be a finite-dimensional real inner-product space and `G = P + Q` on `W`, where `P = ∑_{i=1}^{s} c_i (p_i ⊗ p_i)` (`c_i ≥ 0`) and `Q = ∑_{j=1}^{b_+} α_j (q_j^+ ⊗ q_j^+) - ∑_{l=1}^{b_-} β_l (q_l^- ⊗ q_l^-)` (`α_j, β_l ≥ 0`). Define `U := span_ℝ {q_1^+, …, q_{b_+}^+}` directly as the positive-generator span (requiring **no** spectral decomposition or inertia theorem) and `V := U + span_ℝ {p_1, …, p_s}`. Immediately `r_+ := dim U ≤ b_+` (`Submodule.finrank_span_le_card`) and `r_2 := dim(V ∩ U^⊥) ≤ min(s, D - r_+)`. For every `v ∈ U^⊥`, `⟨q_j^+, v⟩ = 0` for all `j`, so `⟨Q v, v⟩ = -∑_l β_l ⟨q_l^-, v⟩² ≤ 0`. Choosing an orthonormal basis `{v_1, …, v_D}` of `W` adapted to `U ⊂ V ⊂ W` (`Gram-Schmidt`), `d_i := ⟨G v_i, v_i⟩` satisfies `d_i = ⟨Q v_i, v_i⟩ ≤ 0` on `V^⊥ ⊂ U^⊥` (`T_1 + T_2 ≥ tr(G)`) and `d_i ≤ ⟨P v_i, v_i⟩` on `V ∩ U^⊥ ⊂ U^⊥` (`T_2 ≤ tr(P)`). For **any** `a ≥ b ≥ 0` and `λ ∈ [0, 1]` (valid even when `r_+ = 0` or `r_2 = 0`), `(d_i - a)² ≥ 0` on `U` and `(d_i - b)² ≥ 0` on `V ∩ U^⊥` give:
   $$
   \|G\|_{\mathrm{HS}}^2 \ge 2 a \operatorname{tr}(G) - 2(a - b)\operatorname{tr}(P) - a^2 r_+ - b^2\big((1 - \lambda) s + \lambda(D - r_+)\big).
   $$

4. **Deductions of `distinctBound d` and all three branches of `crowdedBound d k`**:
   * **`distinctBound d` (mixed on-line & off-line pairs)**: On `W = span_ℝ({f_x} ∪ {g_z, h_z}) ⊂ ℋ_ℝ` (`G = A`, `tr(A) = N`), put `m_x ≤ d` critical-line blocks into `P` (`s = k_{≤ d}`, `tr(P) ≤ d k_{≤ d}`) and `m_x ≥ d + 1` critical-line blocks plus all `k_off` off-line pairs into `Q` (`b_+ = k_{≥ d+1} + k_off`, `N ≥ tr(P) + (d + 1) k_{≥ d+1} + 2 k_off`, `N_dist = k_{≤ d} + k_{≥ d+1} + 2 k_off`). Setting `a = d + 1, b = d, λ = 0` gives `E_K(Z_T) ≥ (2d + 1) N - d(d + 1) N_dist + (d² + 1) k_off ≥ (2d + 1) N - d(d + 1) N_dist`, then let `T → ∞` and `δ' → 0⁺`.
   * **`crowdedBound d k`**: On `W = V_{M,ℝ}` (`D = D_M`, `G = Π_M A Π_M`), put all critical-line projected blocks `m_x (Π_M f_x ⊗ Π_M f_x)` into `P̃` (`s ≤ s₁ := N_on`, `tr(P̃) ≤ s₁`) and all off-line projected blocks `2 m_z (Π_M g_z ⊗ Π_M g_z - Π_M h_z ⊗ Π_M h_z)` into `Q̃` (`b_+ = k_off ≤ (1 - σ - C) N / 2` where `u := criticalOrBoundedMultCount k / N`, `C := (k / (k + 1))(1 - u)`, `σ := s₁ / N ∈ [0, 1 - C]`). Taking `T → ∞`, `ε → 0⁺`, `δ' → 0⁺` (`D_M / N → 1/d`, `E_K / N ≤ R_d*`):
     - `d = 2` (`c := C_2* = √((R_2* - 2)/8)`): `a = 2 + 4c, b = 2 - 4c, λ = 1` cancels `σ` identically, giving `R_2* ≥ R_2* + 16 c (C - c)`;
     - `d = 3` (`c := C_3* = (6 R_3* - 14)/(9 R_3* - 15)`): `a = (4 - 3c)/(2 - 3c), b = 1, λ = (9c² - 24c + 8)/(2 - 3c)² ∈ (0, 1)` cancels `σ` identically, giving `R_3* ≥ R_3* + 4(C - c)/(2 - 3c)²`;
     - `d ≥ 4` (`d ≤ 2k + 1`, `c := C_d* = 1 - 2/R_d*`): `a = R_d* > 4, b = 1, λ = 0` (uncrowded) has `σ`-coefficient `(R_d*)²/2 - 2 R_d* + 1 ≥ 1 > 0`, giving `R_d* ≥ R_d* + 2(C - c)/(1 - c)²`.

## 3. `DiscEight` Infinite-Order Hecke Realization & Rational `t² = 1/8` Enclosure (`ℤ[√2]`)

1. **2D Gaussian theta completion, `F.Admissible.finiteOrder`, and `PrimeBound`**:
   `SubWeyl.DiscEight.psi` defines `ψ : Ideal R →*₀ ℂ` on `R = ℤ[√2]` with norm-`7` infinite-order witness (`SubWeyl/Seven.lean`); conjugation `I ↦ star I` makes `F.a n = ∑_{N(I)=n} ψ(I)^j` real. Applying Mathlib's `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` to 2D Gaussian lattice slices on `ℤ[√2]` (covolume `√8`, self-dual up to second-coordinate sign flip, zero mode vanishing for `j ≠ 0` upon folding over `{±u₀^m}`, exponential decay `e^{-c t}` as `t → ∞` replacing compact support in `SubWeyl/Poisson.lean`) constructs the entire order-`1` completion `Λ j` with `Λ j s = Λ j (1 - s) = conj (Λ j (1 - conj s))` (root number `+1`) and `|Λ j s| ≤ C₁ exp(C₂ (1 + ‖s‖) log(2 + ‖s‖))`. For `(Gammaℝ z)⁻¹ = π^{z/2} (Gamma (z / 2))⁻¹`, Stirling bounds `(Gamma w)⁻¹` directly on `Re(w) ≥ 1/2`, while on `Re(w) < 1/2` (`Re(1 - w) > 1/2`) Euler's reflection formula `(Gamma w)⁻¹ = Gamma(1 - w) sin(π w) / π` combined with Stirling on `Gamma(1 - w)` bounds `|(Gamma w)⁻¹| ≤ C₃ exp(C₄ (1 + |w|) log(2 + |w|))` across all `w ∈ ℂ`. Hence `F.L x s` satisfies `‖F.L x s‖ ≤ exp(b (1 + ‖s‖)²)` (`m = 2`), and the degree-`≤ 2` inverse Euler factors at `p = 2`, inert `p ≡ ±3 (mod 8)`, and split `p ≡ ±1 (mod 8)` discharge `F.Admissible` and `PrimeBound`.

2. **Real-ray `IsPrimitiveSelberg` proof**:
   Specializing `SubWeyl.raySubWeyl` (`SubWeyl/Solution.lean`) to `q = ⟨⊤, top_ne_bot⟩` and `a = fun _ => 1` proves that `L(s, ψ^{2j})` and `L(s, ψ^{4j})` (`j ≠ 0`) extend to entire functions on `ℂ`. On `1 + σ` (`σ → 0⁺`), `3 + 4 cos φ + cos 2φ ≥ 0` implies `ζ_K(1 + σ)³ |L(1 + σ, ψ^{2j})|⁴ |L(1 + σ, ψ^{4j})| ≥ 1`, forcing `L(1, ψ^{2j}) ≠ 0` and `-(d/dσ)(-L'/L)(1 + σ, ψ^{2j}) = O_j(1)`. Expanding `‖logCoeff F (p^r)‖²` over split primes `2(log p)² + (log p)²(ψ(𝔭)^{2j} + ψ(𝔭')^{2j})` and `O(1)` higher/ramified/inert prime powers gives
   $$
   \sum_{n=1}^{\infty} \frac{\|\mathrm{logCoeff}\, F\, n\|^2}{n^{1+\sigma}}
   = -\frac{d}{d\sigma}\!\left(-\frac{\zeta_K'}{\zeta_K}(1 + \sigma)\right)
     - \frac{d}{d\sigma}\!\left(-\frac{L'}{L}(1 + \sigma, \psi^{2j})\right) + O_j(1)
   = \sigma^{-2} + O_j(1),
   $$
   establishing `IsPrimitiveSelberg F x`.

3. **Pure rational `t² = 1/8` Taylor enclosure of `pairConstant 2` (`norm_num`-ready)**:
   At `t := 1 / (2 √2) ∈ (0, 1)` (`t² = 1/8 ∈ ℚ`), `(1 / √2) / tan t = 2 cos t / (sin t / t)` eliminates `√2`, and alternating degree-`6` Taylor bounds `cos t ≤ 1441 / 1536` and `sin t / t ≥ 2527055 / 2580480` yield `pairConstant 2 ≤ 4378819 / 2021644 < 2.16597`, certifying `4723 / 10000 < distinctBound 2` and `7119 / 10000 < crowdedBound 2 1` by rational arithmetic.
