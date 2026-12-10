# DivisorDiscWeilHyperelliptic

Pure-kernel Lean 4 analysis of the marked/divisor formal-disc height layer
(`MilnorWood.diffHeight`, `IsMarkedDisc`, `MarkedHeightLe`, `IsDivisorDisc`, `DivisorHeightLe`,
and `SmoothCurve.Pair.DiscLe`) from Levent Alpöge's December 2026 `SharpMordellConjecture.lean`
release, together with all-genus (`g ≥ 1`) odd-degree hyperelliptic formal-disc subalgebras.

## Verified Modules (WIP Draft Stage 3)

- `DivisorDiscMordellAndHyperelliptic.lean`:
  1. **Mordell-regime `diffHeight` collapse (`alpogeDiffHeight_eq_zero_of_le_one`)**: whenever
     `d ≤ 1` (covering both Mordell regimes `(g ≥ 2, deg Δ = 0)` and `(g ≥ 1, deg Δ = 1)`),
     `alpogeDiffHeight y = 0` identically, isolating `DivisorHeightLe` as the sole carrier of
     arithmetic point height in `SmoothCurve.Pair.DiscLe`.
  2. **Forgetting monotonicity & `F`-rational character-ideal equivalence
     (`formalMarkedHeightLe_imp_formalHeightLe`, `formalDivisorHeightLe_imp_formalHeightLe`,
     `characterIdeal_ne_bot_isRadical_finrank_one`,
     `formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe`)**: for every `F`-algebra
     character `φ : A →ₐ[F] F` on a non-constant Laurent subalgebra `A ⊂ F⸨X⸩`, `I = ker φ` is a
     non-zero radical codimension-1 ideal satisfying
     `FormalDivisorHeightLe g I h ↔ FormalMarkedHeightLe g ![φ] h`.
  3. **All-genus (`g ≥ 1`) odd-degree hyperelliptic Picard formal-disc subalgebras & `(2, 2g+1)`
     singular-divisor collapse (`hyperellipticSubalgebra`,
     `weierstrassGapSet_hyperellipticSubalgebra`,
     `hyperellipticSubalgebra_isWeierstrassPointedSubalgebra`,
     `hyperellipticZero_singularOrigin_formalDivisorHeightLe_all`,
     `hyperellipticZero_singularOrigin_not_bddBelow`)**: Picard construction of `y^2 = P_{2g+1}(x)`
     in `F⸨X⸩` with exact hyperelliptic Weierstrass gap set `{1, 3, ..., 2g - 1}`, and proof that
     at `a = 0` (`y^2 = x^(2g+1)`), `FormalDivisorHeightLe g (characterIdeal φ_{(0,0)}) h` holds
     for all `h ∈ ℝ` (`¬ BddBelow`).
