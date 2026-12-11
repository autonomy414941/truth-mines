# Logarithmic Top-Form Lattices, Faltings Ramification Invariance, and `LangSilvermanConjecture` Reductions

Pure-kernel Lean 4 formalizations analyzing the higher-dimensional logarithmic top-form lattice
`InLogLattice`, ramification-normalized valuation `normalizedLogAbs`, Néron regular multiplier
duality `RegularOn`, and `CanonicalHeights` / `OverGround` / `HeightGap` reductions from Levent
Alpöge's December 7, 2026 `LangSilvermanConjecture.lean` and `HeightConjecture.lean`.

## Modules

- **`LogTopFormLatticeAndRamificationNorm.lean`**
  - Proves `existsUnique_ramificationFactor_of_isAbovePlace`, `alpogePlaceOrder_absNorm_pos`, and
    `normalizedLogAbs_eq_div_ramification_and_baseChange`: `IsAbovePlace w w'` uniquely determines a
    positive integer ramification index $e \ge 1$ such that
    $\mathrm{placeOrder}_{w'}(\iota(c)) = e \cdot \mathrm{placeOrder}_w(c)$ for all $c \in L^\times$,
    guaranteeing strict positivity of the denominator in `normalizedLogAbs` and exact base-change
    invariance $\mathrm{normalizedLogAbs}(w, w', \iota(c)) = -\mathrm{placeOrder}_w(c) \log N(w)$.
  - Proves `regularOn_inv_smul_imp_inLogLattice` and `mem_logNormSet_of_regularOn` across all
    dimensions $g \ge 0$, together with the all-dimension Jacobian multiplier-shift equivalence
    `regularOn_smul_logTopForm_iff_div_prod_mem` and the concrete `(X)`-adic witness
    `ratFunc_logOneForm_inLogLattice_not_regularOn` on `RatFunc ℚ` ($\omega_X = X^{-1} dX \in \mathrm{InLogLattice}$
    while $\omega_X \notin \mathrm{RegularOn}$).
- **`CanonicalHeightRegulatorAndOverGround.lean`**
  - Proves the non-weakening 3-to-2 `OverGround` equivalence `alpogeOverGround_iff_two_clause`,
    unconditional torsion vanishing `alpogeCanon_eq_zero_of_isOfFinAddOrder` and exclusion of cyclic
    torsion generation `not_alpogeGenerates_singleton_of_isOfFinAddOrder`, the rank-$1$ regulator
    identity `alpogeReg_fin_one_eq_canon_of_tendsto`, and `alpogeHeightGap_imp_torsion_encard_le`
    (deducing uniform torsion finiteness $\#(A(K)_{\mathrm{tors}}) \le B$ from `HeightGap`).
- **`Questions.lean`**
  - Registers 3 settled questions (`RamificationFactorAndNormalizedLogAbsInvariance`,
    `RegularToLogTopFormDualityAndPoleSeparation`,
    `LangSilvermanOverGroundAndHeightGapTorsionReduction`) and 1 open frontier question
    (`AlpogeEllipticHeightGapConjecture`, with verified implication
    `alpogeEllipticHeightGap_imp_uniformTorsion`).
