# Erdős–Szemerédi 3-Sunflower-Free Capacity (`TruthMines.SunflowerFreeCapacity`)

Machine-checked pure-kernel Lean 4 formalization of the Erdős–Szemerédi 3-sunflower-free
capacity

$$\mu_3^{\mathrm{S}} = \lim_{n \to \infty} f(n)^{1/n},$$

where $f(n)$ (`maxSunflowerFreeSize n`) denotes the maximum cardinality of a 3-sunflower-free
family of subsets of $\{0, \dots, n - 1\}$, proving unconditional convergence of $f(n)^{1/n}$
and establishing a new world-record constructive lower bound

$$\mu_3^{\mathrm{S}} \ge \Bigl(282\,764\,720\,300 + \sqrt{57\,759\,669\,485\,300\,289\,993\,008}\Bigr)^{1/60} > \frac{1\,567\,868\,755\,905\,883}{10^{15}} = 1.567868755905883.$$

## Comparison with Prior Lower Bounds

| Source | Construction | Exact Lower Bound on $\mu_3^{\mathrm{S}}$ | Decimal Value |
| :--- | :--- | :--- | :--- |
| Abbott–Hanson–Sauer (1972) | Uniform Erdős–Rado product blocks | $10^{1/5}$ | $1.5157165665\dots$ |
| Deuber–Erdős–Gunderson–Kostochka–Meyer (1997) | Opposite-port gluing (Lemma 4.4) | Theorem 4.5 bound | $> 1.551$ |
| Naslund–Sawin (2017) | Unpublished lower-bound note (upper bound $\le 3/2^{2/3}$) | $\ge 1.554$ | $1.554$ |
| Cla2026 (`teorth` 49a, Oct 2026) | Alternating $K_5$ ($75$ sets) / $\mathbb{Z}_{11}$ ($121$ sets) chain | $(1042 + 2\sqrt{261207})^{1/17}$ | $1.5666969285\dots$ |
| Syl2026 (`teorth` 49a, Oct 2026) | 19-point single-pendant chain | $(1127 + \sqrt{925536})^{1/17}$ | $1.5678015323\dots$ |
| Kos2026 (`teorth` 49a, Oct 2026) | 28-point two-pendant core-augmented block ($252{,}292$ sets) | $(64728 + \sqrt{3018723123})^{1/26}$ | $1.5678599024\dots^*$ |
| Pin2026 (`teorth` 49a, Nov 2026, #1 certified) | 28-point two-pendant block $B_{28}$ ($252{,}303$ sets) | $(64728 + \sqrt{3019700660})^{1/26}$ | $1.5678643845728069\dots$ |
| Til2026 (`teorth` 49a, Nov 2026, unverified) | 54-point opposite-port join ($m = 52$) | $\rho(M_{54})^{1/52}$ | $1.567866388204975\dots^*$ |
| R2026e (`teorth` 49a, Nov 2026, unverified) | 54-point opposite-port join ($m = 52$) | $\rho(M_{54})^{1/52}$ | $1.567868436047630\dots^*$ |
| SparksC492026 (`teorth` PR #680, Dec 2026, #1 unverified) | 54-point opposite-port join ($m = 52$) | $\rho(M_{54})^{1/52}$ | $1.5678684781350837\dots^*$ |
| **This package (`MainTheorem.lean`)** | **62-point recursive two-pendant tree block $\mathcal{G}_{62}$ ($m = 60$)** | **$(282764720300 + \sqrt{57759669485300289993008})^{1/60}$** | **$1.5678687559058833\dots$** |

## Module Structure

* `Defs.lean`: Core definitions (`Is3Sunflower`, `Is3SunflowerFree`, `IsSperner`, `IsValidFamily`, `maxSunflowerFreeSize`, `maxUniformSunflowerFreeSize`, `sunflowerFreeRate`, `sunflowerFreeCapacity3`).
* `Gluing.lean`: Disjoint sum-products, supermultiplicativity of uniform 3-sunflower-free layers, and Lemma 4.4 of Deuber–Erdős–Gunderson–Kostochka–Meyer (1997) (`degkmGlue_isValid`).
* `ChainTransferBound.lean`: Fekete limit convergence `tendsto_sunflowerFreeRate` ($\lim_{n \to \infty} f(n)^{1/n} = \mu_3^{\mathrm{S}}$) and the $2 \times 2$ symmetric transfer-matrix Perron chain bound `chain_perron_lower_bound`.
* `TwoPendantAugmentation.lean`: Right-factor multi-port gluing counts `degkmGlue_right_pred_card` and pure-kernel radix-bucketed `Nat` bitmask certificate soundness (`checkSingleNatValid_sound`, `checkFactored28NatValid_sound`, `factoredNatFamily_filter_core_card`).
* `MainTheorem.lean`: Pure-kernel certification of the 10-edge $K_5$ family `f10Family` ($75$ sets), the 28-point block `b28Family` ($252{,}303$ sets: $P_0 = 98{,}708$, $P_1 = 153{,}595$), the 62-point recursive tree block `g62Family` ($N_{00} = 150{,}518{,}249{,}872$, $N_{01} = N_{10} = 282{,}764{,}720{,}300$, $N_{11} = 383{,}738{,}646{,}539$), `sunflowerFreeCapacity3_ge_tree62_radical`, and `sunflowerFreeCapacity3_gt_record`.
* `Questions.lean`: Frontier registry declarations.
