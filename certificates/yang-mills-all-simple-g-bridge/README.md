# All-Simple-`G` Cell 2 & Cell 3 Bridges Certificate (`yang-mills-all-simple-g-bridge`)

Zero-float, zero-`assert` exact rational verification suite accompanying
`TruthMines/Results/YangMills4DMassGap/AllSimpleBridge.lean` and the Stage-2 / Stage-1
4D pure Yang–Mills main-goal roadmap (`Claim.yangMills4DMassGap` & `Claim.yangMills4DMassGapSU2`).

## Run Command

```bash
OMP_NUM_THREADS=2 python3 -E -B -O -W error \
    certificates/yang-mills-all-simple-g-bridge/verify_all_simple_g_cell2_cell3.py
```

## Certified Claims (`5/5` Positive + `4/4` Negative Tamper Checks)

1. **Universal 1-Loop Slope `IsOneLoopSlopeG` & Group-Independent 2-Loop Ratio `51/121` Across All 9 Cartan–Killing Dynkin Families + Explicit `14`-Dim Octonion-Derivation Algebra `𝔤₂ ≤ 𝔰𝔬(7, ℚ)`**:
   - Verifies `b₀(G, ρ) = (11 d / (24 π²)) (C₂(𝔤) / T(ρ))` and the group- and representation-independent 2-loop double-logarithmic exponent ratio `b₁(G, ρ) / b₀(G, ρ) = 51 / 121` across 16 classical, centerless-adjoint (`SO(3)`, `SO(7)`), non-cyclic-center balanced half-spin (`Spin(8)`, `Spin(12)` via `Δ₊ ⊕ Δ₋`), and simply-connected centerless exceptional (`G₂, F₄, E₈`) witnesses.
   - Extracts an explicit 14-element rational basis of `𝔤₂ = Der(𝕆) ≤ 𝔰𝔬(7, ℚ)` from Cayley–Dickson octonions, verifies `[𝔤₂, 𝔤₂] = 𝔤₂` (rank 14), non-degenerate Killing form, and exact Killing-to-trace identity `-Tr_{𝔤₂}(ad_X²) = 4 (-Tr_{ℝ⁷}(X²))` (`b₀(G₂, ρ₇) = 77 / (6 π²)`).
2. **Exact Rational Automorphisms in Simply-Connected Centerless `G₂(ℚ) ≤ SO(7, ℚ)` & Non-Vanishing Real-Orthogonal Lie-Corner Curvature**:
   - Constructs non-commuting exact rational `G₂(ℚ)` matrices via closed-form Pythagorean exponentials `exp(φ X) = I₇ + sin(φ) X + (1 - cos φ) X²` on Fano-line `𝔰𝔲(2)` subalgebras (`X³ = -X`), verifies all `8 × 8` octonion automorphism equations `U(e_a · e_b) = (U e_a) · (U e_b)`, and certifies that the gauge-invariant 3-plane commutator-corner trace `Re Tr(ρ(U₁ U₂ U₃ - U₃ U₂ U₁))` is nonzero and `G₂(ℚ)`-conjugation invariant despite `Im Tr_7(W) ≡ 0`, while vanishing identically on every Abelian subgroup.
3. **Group-Independent Untwisted `Cell 2` Quarter-Doubling Contraction & `(ℤ₂)³` Spatial-Parity 8-Sector Infrared Exclusion on Centerless Groups**:
   - Verifies `D_{2R} ≤ 26 D_R²` contraction from `Seed(r_*)` (`D_{L₀} ≤ 1981 / 100000`, `2 (-ln(25753/50000)) > 1.32`) and orthonormality of the 8 spatial-reflection characters `(ℤ₂)³ ≤ W(B₃)`, extending the planar two-normal 8-level exclusion `L = o(B² / (ln B)²) ⇒ liminf D_L ≥ (1/2) ln 8 > 0.01981` via spatial-reflection-odd Lie-commutator triple winding observables `Tr([A₁, A₂] A₃)` to centerless groups (`Z(G) = {1}`, including `SO(3), G₂, F₄, E₈`).
4. **Sard Dimension Obstruction to `81`-Shift Ambient-Matrix Submersion on `{F₄, E₆, E₇, E₈}`, `SU(3)` `ℤ₃`-Center Non-Separation, Universal `81`-Shift Entropy Margin, & Schur–Convexity Positivity Repair**:
   - Proves modulo `15 K⁴` internal fine-cell gauge transformations on a `K⁴` coarse torus (`49 dim(𝔤)` fine gauge-invariant degrees of freedom per `2⁴`-cell) that ambient matrix-span submersion `4 dim_ℝ End_𝕂(ℂ^{d_min}) ≤ 49 dim(𝔤)` holds on classical/fundamental groups (`dim_ℝ span_ℝ(SU(3)) = 18` verified explicitly over `ℚ[i]`) and `G₂`, **and fails by Sard's theorem on `{F₄, E₆, E₇, E₈}`** (`2704 > 2548`, `5832 > 3822`, `12544 > 6517`, `246016 > 12152`), while Schur's lemma + strict single-link log-partition convexity guarantee two-copy step-scaling positivity `P_{j,N}^{(G,ρ)} > 0` and universal `81`-shift entropy margin `H_noise^{(G)}(8) - H_W^{(G)} = (dim 𝔤 / 3)(H_noise^{SU(2)}(8) - H_W^{SU(2)}) > 0` across all compact simple `G`.
5. **`:φ²:` Massive Free-Scalar & `D_𝔤`-Color Massive Proca `:F²:` Foils to `NotWickGaussianOffDiagonal` vs. Non-Abelian `0⁺⁺` Lie-Corner Separation**:
   - Certifies in exact rational 4D arithmetic that `O = c :φ²:` passes `NotWickGaussianOffDiagonal` (`U₃ > 0, U₄ > 0`) with scale-free generalized-free identity `U₃(1,2,3)² / (U₂(1,2) U₂(2,3) U₂(3,1)) ≡ 8`, and Gaussian `D_𝔤`-color vector curvature satisfies `Cov_Gauss(O₃^𝔤, O₂) ≡ 0` by Wick parity `3 + 2 = 5`, whereas the non-Abelian `0⁺⁺` Lie-corner observable is nonzero (`-4` on `SU(2)`, `-2` and `-128/125` on centerless `SO(3)`).
