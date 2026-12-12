# Kaplansky's Zero-Divisor Conjecture in Characteristic Zero: Krylov–Hankel Trace Barriers, Multiplicative-Energy Obstructions, and the Hantzsche–Wendt Domain Theorem

Pure-kernel Lean 4 formalization (`4,542` lines across five modules, zero `sorry`, zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) studying **Kaplansky's zero-divisor conjecture in characteristic zero**: for every torsion-free group $G$ and characteristic-zero domain $K$, does the group algebra $K[G]$ (`MonoidAlgebra K G`) satisfy `NoZeroDivisors`?

## Mathematical Context and 2021–2026 Landscape

Following Giles Gardam's refutations of Kaplansky's **unit conjecture** on the torsion-free Hantzsche–Wendt / Promislow flat $3$-manifold group $P = \langle x, y \mid x^{-1} y^2 x = y^{-2},\ y^{-1} x^2 y = x^{-2} \rangle$ over $\mathbb{F}_2[P]$ (2021) and $\mathbb{Z}[\zeta_8][P] \subset \mathbb{C}[P]$ (2023), and the late-2026 refutations of **all four Kaplansky conjectures in positive characteristic** ($\mathbb{F}_2[G]$ by OpenAI, Sep 2026; odd characteristic $\mathbb{F}_p[G]$ by S. V. Ivanov, `arXiv:2610.17662`, Oct 2026; torsion-free hyperbolic groups in positive characteristic by N. Mghirbi and S. Douglas, `arXiv:2611.04599`, Nov 2026), **Kaplansky's zero-divisor conjecture in characteristic zero** ($\mathbb{Q}[G]$ / $\mathbb{Z}[G]$ / $\mathbb{C}[G]$) stands alongside Higman's integral unit conjecture for $\mathbb{Z}[P]$ (cf. M. Tabei, `arXiv:2607.18346` and `arXiv:2608.02982`, Aug–Sep 2026) as the central surviving frontier in group rings of torsion-free groups.

This package establishes four main contributions:

1. **All-Degree Krylov–Hankel Von Neumann Trace Duality and Strict $\ell^2$-Density Reduction** (`KrylovHankelTraceBarriers.lean`, `Questions.lean`):
   - For any $\alpha, \beta \in R[G]$ with $\alpha \beta = 0$, the self-adjoint Gram elements $A = \alpha^* \alpha$ and $B = \beta \beta^*$ satisfy $A B = B A = 0$, yielding the exact ring- and trace-level orthogonal deficit identity
     $$s^2 + \|P(A) + Q(B) - s \cdot 1\|_2^2 = \|s \cdot 1 - P(A)\|_2^2 + \|s \cdot 1 - Q(B)\|_2^2$$
     for all zero-constant Krylov polynomials $P(A) = \sum_{i=0}^{d_A - 1} c_{A,i} A^{i+1}$ and $Q(B) = \sum_{j=0}^{d_B - 1} c_{B,j} B^{j+1}$.
   - Deduces the all-degree complementarity barrier $1 \le \|1 - P(\alpha^* \alpha)\|_2^2 + \|1 - Q(\beta \beta^*)\|_2^2$ (`allDegree_krylov_complementarity_field`), the degree-$1$ reciprocal autocorrelation inequality $\|\alpha\|_2^4 / \|\alpha^* \alpha\|_2^2 + \|\beta\|_2^4 / \|\beta \beta^*\|_2^2 \le 1$ (`degreeOne_reciprocal_autocorrelation_bound_field`), exact cubic and quartic Hankel sum-of-squares moment identities (`leftGram_cubic_moment_sos_identity`, `selfAdjoint_quartic_hankel_sos_identity`), nontrivial idempotent extraction at Hankel degeneracy $\tau(A^2)\tau(A^4) = \tau(A^3)^2$ (`nontrivial_idempotent_of_hankel_degeneracy`), the degree-$2$ Schur–Hankel trace barrier (`degreeTwo_hankel_schur_barrier`), and the strict reduction `krylovL2DensityImpliesKaplanskyCharZero_proved` ($1 \in \overline{(\alpha^* \alpha)\mathbb{Q}[\alpha^* \alpha]}^{\ell^2} \implies \mathrm{NoZeroDivisors}(\mathbb{Q}[G])$).

2. **Nonabelian Multiplicative-Energy Signed-Lift Obstruction and Damped Catalan-Krylov Decay** (`SupportAndEnergyObstructions.lean`):
   - Defines nonabelian multiplicative energy $E^\times(S) = \sum_h r_S(h)^2 = |\{(a,b,c,d) \in S^4 : a^{-1} b = c^{-1} d\}|$, proves inversion invariance $E^\times(S^{-1}) = E^\times(S)$ (`mulEnergy_invFinset`), and proves that any uniform-modulus ($\pm c$) zero-divisor pair on finite supports $S, T \subseteq G$ satisfies
     $$|S|^2 E^\times(T) + |T|^2 E^\times(S) \le E^\times(S) E^\times(T)$$
     (`uniformModulus_mulEnergy_obstruction`), ruling out all uniform-modulus zero-divisors when either support is a multiplicative Sidon set ($E^\times(S) = 2|S|^2 - |S|$, `uniformModulus_mul_ne_zero_of_isMulSidonSet`, including every $2$-element support in a $2$-torsion-free group).
   - Proves the damped lazy-walk binomial return-moment identity (`damped_lazyWalk_krylov_energy`), the central binomial inequality $(2n+1)\binom{2n}{n}^2 \le 16^n$ (`centralBinom_sq_mul_succ_le`), quantitative $O(1/\sqrt{4d+1})$ Catalan-Krylov decay $(4d+1)\|\beta\|_2^8 \le \|\beta \beta^*\|_2^4$ for $(1 - g)\beta = 0$ (`one_sub_infiniteOrder_catalan_krylov_bound`), and the general two-term infinite-order non-zero-divisor theorem (`twoTerm_infiniteOrder_not_leftZeroDivisor`).

3. **Rational-to-Integral Descent and Simultaneous All-Prime Primitive Annihilation** (`SupportAndEnergyObstructions.lean`):
   - Proves $\mathrm{NoZeroDivisors}(\mathbb{Q}[G]) \iff \mathrm{NoZeroDivisors}(\mathbb{Z}[G])$ (`noZeroDivisors_rat_iff_noZeroDivisors_int`) and proves that any nonzero zero-divisor pair in $\mathbb{Q}[G]$ yields a **single** fixed integral pair $(\alpha_0, \beta_0) \in \mathbb{Z}[G]^2$ whose reductions modulo $p$ remain **both nonzero** zero-divisors in $(\mathbb{Z}/p\mathbb{Z})[G]$ simultaneously for **every** prime $p$ (`exists_simultaneous_allPrime_zeroDivisors_of_rat`), structurally separating characteristic zero from characteristic-specific constructions in $\mathbb{F}_p[G]$.

4. **Unconditional Characteristic-Zero Domain Theorem and Lipschitz Quaternion Unit Barrier on the Hantzsche–Wendt / Promislow Group $P$** (`HantzscheWendtCrossedProductDomain.lean`):
   - Formalizes $P$ via its faithful doubled crystallographic action on $\mathbb{Z}^3$ (`HantzscheWendtGroup`), proving `hantzscheWendtGroup_isTorsionFree`, vanishing of all homomorphisms $P \to \mathbb{Z}$ (`hantzscheWendtGroup_trivial_hom_to_int`), and pure-kernel verification of Promislow's $14$-element non-unique-product set (`hantzscheWendtGroup_not_hasUniqueProducts`)—showing that **both** classical characteristic-zero zero-divisor engines (unique products and indicability) fail on Gardam's unit-counterexample group $P$.
   - Constructs the $(-1,-1,-1)$ specialization $\pi_{Q_8} : \mathbb{Z}[P] \to \mathrm{LipschitzQuat}$ (`hwQuatRingHom`) and proves that every integral unit $u \in \mathbb{Z}[P]^\times$ satisfies $N(\pi_{Q_8}(u)) = q_0^2 + q_1^2 + q_2^2 + q_3^2 = 1$ (`higman_unit_lipschitz_norm_eq_one`).
   - Constructs the $3$D formal Taylor transform `hwTaylor` of $R[P]$ at $(t_1, t_2, t_3) = (-1, -1, -1)$, proves faithfulness (`hwTaylor_eq_zero_iff`) and the exact twisted convolution formula (`hwTaylor_mul`), and shows via lexicographic minimum extraction and Euler's four-square identity that for any strictly ordered commutative ring $R$,
     `NoZeroDivisors (MonoidAlgebra R HantzscheWendtGroup)` holds unconditionally (`hantzscheWendt_noZeroDivisors_of_strictOrderedCommRing`, instantiating `ℤ[P]` and `ℚ[P]`, together with `hantzscheWendt_only_trivial_idempotents`).

## Module Guide

| File | Main Definitions & Theorems |
| --- | --- |
| `Defs.lean` | `IsTorsionFreeGroup`, `IsTwoTorsionFreeGroup`, `HasUniqueProducts`, `IsTrivialUnit`, `groupRingStar`, `groupRingTrace`, `groupRingEnergy`, `groupRingEnergy_pos_of_ne_zero`, `star_mul_self_eq_zero_iff`, `mul_star_self_eq_zero_iff` |
| `KrylovHankelTraceBarriers.lean` | `leftGram`, `rightGram`, `krylovSum`, `groupRingEnergy_orthogonal_deficit_identity`, `allDegree_krylov_complementarity_field`, `oneSided_krylov_annihilation_bound`, `eq_zero_of_mul_eq_zero_of_krylov_approx`, `degreeOne_reciprocal_autocorrelation_bound_field`, `leftGram_cubic_moment_sos_identity`, `selfAdjoint_quartic_hankel_sos_identity`, `nontrivial_idempotent_of_hankel_degeneracy`, `degreeTwo_hankel_schur_barrier` |
| `SupportAndEnergyObstructions.lean` | `mulEnergy`, `mulEnergy_invFinset`, `uniformModulus_mulEnergy_obstruction`, `IsMulSidonSet`, `uniformModulus_mul_ne_zero_of_isMulSidonSet`, `damped_lazyWalk_krylov_energy`, `centralBinom_sq_mul_succ_le`, `one_sub_infiniteOrder_catalan_krylov_bound`, `twoTerm_infiniteOrder_not_leftZeroDivisor`, `noZeroDivisors_rat_iff_noZeroDivisors_int`, `exists_simultaneous_allPrime_zeroDivisors_of_rat` |
| `HantzscheWendtCrossedProductDomain.lean` | `HantzscheWendtGroup`, `hantzscheWendtGroup_isTorsionFree`, `hantzscheWendtGroup_trivial_hom_to_int`, `promislowSet`, `hantzscheWendtGroup_not_hasUniqueProducts`, `LipschitzQuat`, `hwQuatRingHom`, `higman_unit_lipschitz_norm_eq_one`, `hwTaylor`, `hwTaylor_eq_zero_iff`, `hwTaylor_mul`, `hantzscheWendt_noZeroDivisors_of_strictOrderedCommRing`, `hantzscheWendt_int_noZeroDivisors`, `hantzscheWendt_rat_noZeroDivisors`, `hantzscheWendt_only_trivial_idempotents` |
| `Questions.lean` | `@[open_question, search_keys ...]` declarations for `KaplanskyZeroDivisorConjectureCharZero`, `KrylovL2DensityTorsionFreeQuestion`, `HigmanIntegralUnitConjectureHantzscheWendt`, and settled barrier/reduction/domain theorems |

## Verification

```bash
lake build TruthMines.KaplanskyZeroDivisorCharZero.Questions
python3 tools/verify_lean.py TruthMines/KaplanskyZeroDivisorCharZero --compiled --require-compiled
python3 tools/check_submission.py TruthMines/KaplanskyZeroDivisorCharZero
```

## References

- I. Kaplansky, *Problems in the theory of rings*, National Academy of Sciences–National Research Council Publ. 502 (1957); *Fields and Rings*, Univ. of Chicago Press (1969).
- S. D. Promislow, *A simple example of a torsion-free, non-unique product group*, *Bull. London Math. Soc.* **20** (1988), 302–304.
- D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience (1977).
- G. Gardam, *A counterexample to the unit conjecture for group rings*, *Ann. of Math.* (2) **194** (2021), 967–979; *Non-trivial units of complex group rings*, `arXiv:2312.05240` (2023).
- M. Tabei, *Least sizes of non-unique-product sets: the Promislow group and a Heisenberg-type candidate*, `arXiv:2607.18346v2` (Sep 2026); *Higman in balls: the mod-2 dichotomy for integral units of the Promislow group*, `arXiv:2608.02982v1` (Aug 2026).
- S. V. Ivanov, *Zero Divisors in Group Algebras of Torsion-Free Groups in Odd Characteristic*, `arXiv:2610.17662` (Oct 2026).
- N. Mghirbi and S. Douglas, *Kaplansky's Conjectures Fail for Torsion-Free Hyperbolic Groups in Positive Characteristic*, `arXiv:2611.04599` (Nov 2026).
