# Twenty-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.Results.UnitDistanceDensity20D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{20})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{20}$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{20}) \ge 697837$:

$$m_1(\mathbb{R}^{20}) \le \frac{1433}{1000000000} = 0.000001433 < \frac{1}{697836} \approx 0.00000143300145, \qquad \chi_m(\mathbb{R}^{20}) \ge 697837.$$

## Comparison with Published Benchmarks in Dimension $20$

| Reference | Upper bound on $m_1(\mathbb{R}^{20})$ | Lower bound on $\chi_m(\mathbb{R}^{20})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Bachoc-Passuello-Thiery (2015, `arXiv:1401.6140`) | - | - | Spectral Bessel LP up to $d = 18$ |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`) | $1.5393277 \times 10^{-6}$ | $\chi(\mathbb{R}^{20}) = \chi_m(\mathbb{R}^{20}) \ge 649635$ | Rational Cayley obstruction + LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`, Table 2) | $\frac{3589859}{25 \cdot 10^{11}} = 0.0000014359436$ | $\ge 696407$ | Unformalized numerical certificate (`cert_R20.json`, 1 symmetric midpoint cut; heuristic checkers A & B only) |
| **This formalization (`TruthMines.Results.UnitDistanceDensity20D`)** | **$\frac{1433}{1000000000} = 0.000001433$** | **$\ge 697837$** | **Nine-rung Bessel scale-derivative ladder $(\Omega_{20}, \Omega_{18}, \Omega_{16}, \Omega_{14}, \Omega_{12}, \Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ + 4 symmetric/asymmetric dyadic hypermetric cuts across 7 rational radii, $2^{37}$-scale pure-kernel Lean 4 (`decide +kernel`)** |

## Main Theorems

* `unitDistanceSupremeDensity_le_1433_div_1000000000` : `unitDistanceSupremeDensity ≤ 1433 / 1000000000`
* `unitDistanceSupremeDensity_lt_one_div_697836` : `unitDistanceSupremeDensity < 1 / 697836`
* `unitDistanceSupremeDensity_lt_crocker` : `unitDistanceSupremeDensity < 3589859 / 2500000000000`
* `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 15393277 / 10000000000000`
* `upperCubeDensity_le_1433_div_1000000000` : `upperCubeDensity A ≤ 1433 / 1000000000`
* `not_exists_measurableUnitDistanceColoring_of_lt_697837` : no measurable $k$-coloring for $k < 697837$
* `measurableChromaticNumber_ge_697837` : `697837 ≤ measurableChromaticNumber`
