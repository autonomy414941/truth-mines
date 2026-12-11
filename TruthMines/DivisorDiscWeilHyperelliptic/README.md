# DivisorDiscWeilHyperelliptic

Pure-kernel Lean 4 analysis of the marked/divisor formal-disc height layer
(`MilnorWood.diffHeight`, `IsMarkedDisc`, `MarkedHeightLe`, `IsDivisorDisc`, `DivisorHeightLe`,
and `SmoothCurve.Pair.DiscLe` / `WeilOfDiscs`) from Levent Alpöge's December 2026
`SharpMordellConjecture.lean` release, together with all-genus (`g ≥ 1`) odd-degree hyperelliptic
formal-disc subalgebras, smooth-point restoration on the cuspidal cubic, and positive-genus
`WeilOfDiscs` point-height bounds.

## Modules

- `DivisorDiscMordellAndHyperelliptic.lean`:
  1. **Mordell-regime `diffHeight` collapse (`alpogeDiffHeight_eq_zero_of_le_one`)**: proves that
     whenever `d ≤ 1` (covering both Mordell regimes `(g ≥ 2, deg Δ = 0)` and `(g ≥ 1, deg Δ = 1)`
     in Clause 1 of `SmoothCurve.Pair.DiscLe`), `alpogeDiffHeight y = 0` identically, isolating
     `DivisorHeightLe` (Clause 2) as the sole carrier of arithmetic point height.
  2. **Forgetting monotonicity & `F`-rational character-ideal equivalence
     (`formalMarkedHeightLe_imp_formalHeightLe`, `formalDivisorHeightLe_imp_formalHeightLe`,
     `characterIdeal_ne_bot_isRadical_finrank_one`,
     `formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe`)**: proves that every
     `F`-algebra character `φ : A →ₐ[F] F` on a non-constant Laurent subalgebra `A ⊂ F⸨X⸩` defines
     a non-zero radical codimension-1 ideal `characterIdeal φ` satisfying
     `FormalDivisorHeightLe g (characterIdeal φ) h ↔ FormalMarkedHeightLe g ![φ] h`.
  3. **All-genus (`g ≥ 1`) odd-degree hyperelliptic Picard formal-disc subalgebras & `(2, 2g+1)`
     singular-origin collapse (`hyperellipticSubalgebra`,
     `weierstrassGapSet_hyperellipticSubalgebra`,
     `hyperellipticSubalgebra_isWeierstrassPointedSubalgebra`,
     `hyperellipticZero_singularOrigin_formalDivisorHeightLe_all`,
     `hyperellipticZero_singularOrigin_not_bddBelow`)**: constructs `y_hyp^2 = P_{2g+1}(x_hyp)` in
     `F⸨X⸩` via Picard iteration with exact hyperelliptic Weierstrass gap set
     `{1, 3, ..., 2g - 1}`, and proves that at the singular origin `(0, 0)` of `y^2 = x^(2g+1)`,
     `FormalDivisorHeightLe g` holds for every `h ∈ ℝ` (`¬ BddBelow`).
- `EllipticWeilOfDiscs.lean`:
  1. **Coordinate-free simultaneous Laurent / point-character extraction
     (`formalIsMarkedDisc_one_elliptic_point_and_disc_bounds`)**: lifts every finitely supported
     combination `c : ellipticModel a₄ a₆ →₀ E` to a single polynomial pair `(P, Q) ∈ E[X] × E[X]`
     representing both `c.sum (fun a e => e • ι a)` in `E⸨X⸩` and
     `c.sum (fun a e => e * algebraMap F E (φ a))` in `E`, and combines `v (μ^2 x_{0,E} + r₀) ≤ 1`
     with `b₁ = -2 s₁` and `b₂ = -3 r₀ - s₁^2` via
     `12 x_{0,E} μ^2 = 12 (μ^2 x_{0,E} + r₀) + 4 b₂ + b₁^2` (`twelve_point_shift_identity`).
  2. **Smooth-point Arakelov restoration on the singular cuspidal cubic `y^2 = x^3`
     (`elliptic_nonzeroX_formalDivisorHeightLe_one_lower_bound`,
     `cuspElliptic_smoothPoint_bddBelow`)**: proves `-(Module.finrank ℚ F : ℝ) * (Real.log 4716 / 2) ≤ h`
     whenever `x₀ ≠ 0` without assuming `shortDisc a₄ a₆ ≠ 0`, establishing a sharp point-by-point
     `BddBelow` vs. `¬ BddBelow` dichotomy on the **same** singular curve `y^2 = x^3`.
  3. **Positive-genus `WeilOfDiscs` point-height lower bound & Northcott finiteness
     (`elliptic_formalDivisorHeightLe_one_weilOfDiscs_numberField`,
     `elliptic_rat_formalDivisorHeightLe_one_weilOfDiscs`,
     `elliptic_rat_finite_points_of_formalDivisorHeightLe_le`)**: proves
     `(1 / 2) * Height.logHeight₁ x₀ ≤ h + Height.logHeight₁ (shortDisc a₄ a₆) / 12 + Real.log (10^24) / 12 + Real.log 12 / 2`
     across all `FormalDivisorHeightLe 1` witnesses over `ℚ`, and deduces finiteness of rational
     points of bounded divisor formal-disc height via Northcott's theorem.
- `Questions.lean`: registers three settled theorems and the higher-genus (`g ≥ 2`) smooth
  hyperelliptic `WeilOfDiscs` open frontier question (`HigherGenusHyperellipticWeilOfDiscsBound`).
