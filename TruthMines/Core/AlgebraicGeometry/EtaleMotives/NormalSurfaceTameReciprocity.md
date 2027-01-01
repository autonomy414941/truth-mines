# Two-dimensional tame-symbol reciprocity

**Theorem.** Let `A` be a two-dimensional Noetherian normal local domain, `F` its fraction field, and `x,y ∈ Fˣ`. For every height-one prime `p`, take the genuine signed discrete-valuation tame symbol at `Aₚ`. Its order at the closed point is measured in the integral curve `A/p`, with multiplicity; the curve need not be regular. Then the sum of these orders over all height-one primes is zero. Both functions may have a zero or a pole along the same prime. The characteristic, residue field, and excellence of the surface are unrestricted.

Import `TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalSurfaceTameReciprocity`. All names below are relative to `TruthMines.Core.AlgebraicGeometry.EtaleMotives`.

| Reference and mathematical object | Lean declaration |
| --- | --- |
| [Stacks, §42.5, Tame symbols](https://stacks.math.columbia.edu/tag/0EAH), discrete valuation case: the residue of the signed quotient of cross-powers | `DiscreteTame.symbol`, `DiscreteTame.symbol_uniformizer_zpow`, `DiscreteTame.symbol_steinberg`, `DiscreteTame.symbol_skew` |
| [Stacks, §42.6, Lemma 42.6.2](https://stacks.math.columbia.edu/tag/0EAW), common-parameter branch calculation, including arbitrarily large multiplicities | `CurveBranch.herbrand_localParameter`, `CurveBranch.branchIndex_eq_neg_tame`, `DivisorTame.reciprocity_regular` |
| [Stacks, Lemma 42.6.3](https://stacks.math.columbia.edu/tag/0EAX), normal-surface case: the codimension-two reciprocity law for arbitrary rational functions | `DivisorTame.reciprocity`, `DivisorTame.finsum_tame_orders_eq_zero` |

`DivisorTame.flagTerm_eq_neg_meromorphic_of_unit_right` and `DivisorTame.flagTerm_eq_meromorphic_of_unit_left` compare the two orientations with the existing meromorphic flag on its original domain. `DivisorTame.flagTerm_support_finite` gives finite support separately from vanishing.

The DVR symbol uses the actual residue of the unique local unit represented by the cross-power of the two nonzero elements of `F`; no leading-coefficient choice occurs in its definition. To prove cancellation, take the two-periodic complex on the principal **scheme** cut out by the product of two regular equations. Its signed homology length is zero. Passing to the images of its module at the individual generic points changes the complex only by finite-length kernels and cokernels. On each thickened branch the signed length recovers the order of the tame symbol with the opposite sign. Bilinearity extends the sum from regular to rational functions. The distinction between the signed index and the tame-symbol order matters, even though both sums vanish.

The existing proper meromorphic intersection theorem is not used as a substitute for the overlapping-prime case. This section does not construct the generalized tame symbol of a **nonnormal** one-dimensional local domain, prove exactness of a Gersten complex, or assert a supported Cartier pullback on arbitrary Chow classes.
