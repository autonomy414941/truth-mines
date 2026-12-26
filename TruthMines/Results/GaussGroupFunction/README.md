# Group-theoretical Gauss function below three

This directory formalizes structural classification theorems, lower bounds, and explicit witness families for the group-theoretical Gauss function `f(G) = (1 / |G|) * sum_{H <= G} |Aut(H)|`, targeting Conjecture 7.1 (`conj:below-72`) and Problem 7.2 of Alejandro Rey Sanchez, "Accumulation points and small values of the group-theoretical Gauss function" (`arXiv:2611.36760v1`, November 2026). Every proof uses elementary finite group theory and standard Lean axioms only, with no Feit-Thompson odd-order theorem, no classification of finite simple groups, and no reliance on the automorphism-order conjecture (`|Aut(P)| >= |P|`).

## Source problem

For a finite group `G`, define the subgroup-automorphism sum `gaussSum G = sum_{H <= G} |Aut(H)|`, its noncyclic part `noncyclicGaussSum G = sum_{H <= G, not IsCyclic H} |Aut(H)|`, and the rational value `gaussFun G = gaussSum G / |G|`. Because the cyclic subgroups contribute exactly `|G|` to `gaussSum G` (`cyclic_gaussSum_eq_card`), the function satisfies

```text
gaussFun G = 1 + noncyclicGaussSum G / |G| >= 1,
```

with equality if and only if `G` is cyclic (`gaussFun_eq_one_iff_isCyclic`). On coprime direct products, `gaussFun` is multiplicative (`gaussFun_prod_of_coprime`).

In Section 7.4 of `arXiv:2611.36760v1`, Rey Sanchez extends the abelian classification of Section 5 and poses two open problems for general finite groups.

1. Problem 7.2 asks to determine all finite groups `G` with `gaussFun G < 3`. The candidate complete list consists of cyclic groups `Z_m`, abelian direct products `(Z_{2^k} x Z_2) x Z_m` (`k >= 1`, `m >= 1` odd), modular `2`-group products `M_{2^n} x Z_m` (`n >= 4`, `m >= 1` odd), and metacyclic products `(Z_3 ⋊ Z_{2^k}) x Z_m` (`k >= 1`, `m >= 1`, `gcd(m, 6) = 1`) where `Z_{2^k}` acts on `Z_3` by inversion.
2. Conjecture 7.1 (`conj:below-72`) states that `Im(gaussFun) ∩ [1, 7 / 2) = {1, 2, 3} ∪ {3 - 2^(-k) : k >= 1}`, and in particular that `3` is the smallest accumulation point of `Im(gaussFun)`.

The foundational embedding identity, coprime multiplicativity, abelian classification below `3`, and modular `p`-group formula were previously formalized in Lean 4 by Rey Sanchez (Section 7.1 of `arXiv:2611.36760v1`) and are developed self-contained here in `Defs.lean`, `Embedding.lean`, and `ModularGroup.lean`. Beyond those base results, the theorems in this directory settle Problem 7.2 completely on finite `p`-groups, finite nilpotent groups, all-Sylow-cyclic (`Z`-) groups, all finite supersolvable groups with abelian odd Sylow subgroups (in particular all finite supersolvable groups whose odd part of `|G|` is cube-free), coprime semidirect products `K ⋊ P` with a noncyclic `p`-group acting nontrivially, and finite groups containing an even-order non-abelian simple subgroup. The supersolvable abelian-odd-Sylow class simultaneously contains all four candidate families of Problem 7.2 and restricts values below `3` to `{1, 2} ∪ {3 - 2^(-k) : k >= 1}` (every member of which is attained inside the class via `Z_1`, `CoprimeMetacyclic 3 (2^k) (-1)`, and `Z_{2^k} x Z_2`). On all-Sylow-cyclic groups, the image of `gaussFun` below `4` is `{1, 2, 3}`, settling Conjecture 7.1 on `Z`-groups. Explicit infinite witness families attaining `2`, `3 - 2^(-k)`, `3`, and `7 / 2` are also constructed.

## Main results

Every theorem below depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

- `pgroup_gaussFun_lt_three_classification` and `pgroup_gaussFun_not_three` (in `MainTheorems.lean`): a finite `p`-group `P` satisfies `gaussFun P < 3` if and only if `P` is cyclic, `Z_{2^k} x Z_2` (`p = 2`, `k >= 1`), or `ModularPGroup 2 n` (`p = 2`, `n >= 4`), and no finite `p`-group attains `gaussFun P = 3`.
- `odd_pgroup_noncyclic_gaussFun_ge_thirtyseven_ninths` and `twoGroup_normal_elemAb_three_gaussFun_ge_bound` (in `MainTheorems.lean`): every noncyclic odd-order `p`-group satisfies `37 / 9 <= gaussFun P`, and every finite `2`-group with a normal elementary abelian subgroup of order `8` satisfies `137 / 32 <= gaussFun P`.
- `nilpotent_gaussFun_lt_three_classification` and `nilpotent_gaussFun_values_below_three` (in `MainTheorems.lean`): a finite nilpotent group `G` satisfies `gaussFun G < 3` if and only if `G` is cyclic, `(Z_{2^k} x Z_2) x Z_m` (`k >= 1`, `m >= 1` odd), or `ModularPGroup 2 n x Z_m` (`n >= 4`, `m >= 1` odd). Every such value equals `1` or `3 - 1 / 2^k` for some `k >= 1`.
- `allSylowCyclic_gaussFun_no_gap_lt_four`, `allSylowCyclic_gaussFun_lt_three_classification`, `allSylowCyclic_gaussFun_eq_two_classification`, and `allSylowCyclic_gaussFun_eq_three_classification` (in `MainTheorems.lean`): every all-Sylow-cyclic finite group has `gaussFun G` in `{1, 2, 3}` or at least `4`, so no value lies in `(2, 3) ∪ (3, 4)`. Below `3`, the noncyclic `Z`-groups are exactly `CoprimeMetacyclic 3 (2^k) (-1) x Z_m` (`k >= 1`, `m >= 1`, `gcd(m, 6) = 1`), all with `gaussFun G = 2`. At `3`, the `Z`-groups are exactly `CoprimeMetacyclic p (q^k) r x Z_m` with primes `p = 2q + 1`, `ord(r) = q`, `k >= 1`, `m >= 1`, `gcd(m, p*q) = 1`, together with `CoprimeMetacyclic 5 (2^k) zmodFiveUnitTwo x Z_m` (`k >= 2`, `m >= 1`, `gcd(m, 10) = 1`).
- `coprime_semidirect_gaussFun_mono`, `coprime_semidirectProduct_gaussFun_mono`, and `coprime_semidirect_nontrivial_action_gt_three` (in `MainTheorems.lean`): for every coprime semidirect product `G = K ⋊ P`, `gaussFun P <= gaussFun G`. When `P` is a noncyclic `p`-group acting nontrivially on `K`, the strict inequality `3 < gaussFun G` holds.
- `automatic_normal_two_complement_twoPowMulTwo_or_modular`, `no_normal_two_complement_cyclicMaximal_sylowTwo_ge_three`, and `dihedral_quaternion_semidihedral_sylowTwo_ge_three` (in `MainTheorems.lean`): every finite group with Sylow `2`-subgroup `Z_{2^k} x Z_2` (`k >= 2`) or `ModularPGroup 2 n` (`n >= 4`) admits a normal `2`-complement. Every finite group with no normal `2`-complement whose Sylow `2`-subgroup is cyclic-maximal noncyclic (`V_4`, `Z_{2^k} x Z_2` for `k >= 2`, `M_{2^n}` for `n >= 4`, `D_{2^n}` for `n >= 3`, `Q_{2^n}` for `n >= 3`, or `SD_{2^n}` for `n >= 4`) satisfies `3 <= gaussFun G`. For dihedral (`n >= 3`), generalized quaternion (`n >= 3`), and semidihedral (`n >= 4`) Sylow `2`-subgroups, `3 <= gaussFun G` holds unconditionally.
- `centerless_spectrum_ge_one_add_card`, `even_simple_subgroup_ge_three`, and `even_nonabelian_simple_ge_three` (in `MainTheorems.lean`): if `G` contains `k` pairwise non-isomorphic nontrivial centerless subgroups, then `1 + k <= gaussFun G`. Every finite group containing an even-order non-abelian simple subgroup, and in particular every finite even-order non-abelian simple group, satisfies `3 <= gaussFun G`.
- `supersolvable_abelianOddSylow_gaussFun_lt_three_classification`, `supersolvable_abelianOddSylow_gaussFun_values_below_three`, `supersolvable_and_abelianOddSylow_and_gaussFun_lt_three_characterization`, and `supersolvable_cubeFreeOdd_gaussFun_lt_three_classification` (in `MainTheorems.lean`): for any finite supersolvable group `G` whose odd Sylow subgroups are commutative (in particular whenever `p^3` does not divide `|G|` for any odd prime `p`, i.e., cube-free odd part of `|G|`), `gaussFun G < 3` holds if and only if `IsBelowThreeGroup G` (all four candidate families of Problem 7.2). Conversely, every group in `IsBelowThreeGroup G` is supersolvable with cyclic odd Sylow subgroups, and combining `supersolvable_abelianOddSylow_gaussFun_values_below_three` with `Z_1`, `witness_gaussFun_eq_two`, and `witness_abelian_gaussFun_eq_three_sub_inv_two_pow` shows that the values below `3` attained on this class are `{1, 2} ∪ {3 - 2^(-k) : k >= 1}`.
- Explicit boundary witness families in `MainTheorems.lean`: `witness_gaussFun_eq_two` (`CoprimeMetacyclic 3 (2^k) (-1)`, inversion action on `Z_3`, `k >= 1`, at `2`), `witness_abelian_gaussFun_eq_three_sub_inv_two_pow` (`Z_{2^k} x Z_2`, `k >= 1`, at `3 - 2^(-k)`), `witness_modular_gaussFun_eq_three_sub_inv_two_pow` (`ModularPGroup 2 n`, `n >= 4`, at `3 - 2^(-(n - 1))`), `witness_zgroup_gaussFun_eq_three` (`CoprimeMetacyclic 5 (2^k) zmodFiveUnitTwo`, order-`4` action on `Z_5`, `k >= 2`, at `3`), `witness_qeight_semidirect_gaussFun_eq_three` (`QEightSemidirectThreePow k`, order-`3` automorphism action of `Z_{3^k}` on `Q_8`, `k >= 1`, at `3`), and `witness_vfour_semidirect_gaussFun_eq_seven_halves` (`VFourSemidirectThreePow k`, order-`3` automorphism action of `Z_{3^k}` on `V_4`, `k >= 1`, at `7 / 2`).

## File inventory

- `Defs.lean`: defines `gaussSum`, `noncyclicGaussSum`, and `gaussFun`. Proves isomorphism invariance, `cyclic_gaussSum_eq_card`, `gaussFun_eq_one_iff_isCyclic`, coprime direct-product multiplicativity (`gaussFun_prod_of_coprime`), and basic lower bounds on `|Aut(G)|`.
- `Embedding.lean`: formalizes the fundamental embedding identity (`sum_card_mulAut_iso_eq_card_inj`), derives central rank-two lower bounds, proves the exact formula for `Z_{p^k} x Z_p` (`gaussFun_zmod_pow_mul_zmod`), and classifies abelian `p`-groups below `7 / 2` and below `3`.
- `ModularGroup.lean`: constructs `ModularPGroup p n` and `SemidihedralGroup n`, proves exact `gaussFun` formulas for `ModularPGroup p n` (`gaussFun_modularPGroup`, `gaussFun_modularTwoGroup`), and proves lower bounds `7 / 2`, `4`, and `17 / 4` for dihedral (`n >= 3`), generalized quaternion (`n >= 3`), and semidihedral (`n >= 4`) `2`-groups.
- `PGroupClassification.lean`: proves the `137 / 32` normal-`Z_2^3` bound, the `37 / 9` odd `p`-group bound, the classical classification of `p`-groups with no normal `Z_p x Z_p`, the full `p`-group and nilpotent classifications below `3`, `pgroup_gaussFun_ne_three`, and the minimum `5 / 2` bound for noncyclic `p`-groups (with equality if and only if `P` is isomorphic to `V_4`).
- `ZGroupFormula.lean`: proves Burnside's normal `p`-complement theorem (`exists_normal_complement_of_sylow_le_center_normalizer`), Holder's structure theorem for all-Sylow-cyclic groups (`allSylowCyclic_equiv_coprimeMetacyclic`), the exact closed form `gaussFun_coprimeMetacyclic_eq`, and the complete classification of `Z`-groups below `4`.
- `SemidirectMonotonicity.lean`: proves exact monotonicity `gaussFun P <= gaussFun (K ⋊ P)` for internal and external coprime semidirect products (`gaussFun_le_of_coprime_complement`, `gaussFun_le_semidirectProduct_of_coprime`).
- `CenterlessSpectrum.lean`: proves the universal centerless-spectrum lower bound `1 + s.card <= gaussFun G`, an elementary Baer-Suzuki involution theorem (`baer_suzuki_involution`) producing odd-prime dihedral subgroups, and `3 <= gaussFun G` for finite groups containing an even-order non-abelian simple subgroup.
- `CyclicMaximalSylowTwo.lean`: proves `coprime_semidirect_nontrivial_action_gaussFun_gt_three`, exact evaluations for `VFourSemidirectThreePow k` (order-`3` action on `V_4`, `k >= 1`, value `7 / 2`) and `QEightSemidirectThreePow k` (order-`3` action on `Q_8`, `k >= 1`, value `3`), Frobenius's normal `p`-complement criterion for `Z_{2^k} x Z_2` (`k >= 2`) and `M_{2^n}` (`n >= 4`), and the cyclic-maximal Sylow `2`-subgroup bounds.
- `CyclicMaximalAndSupersolvable.lean`: proves `gaussFun G < 3 <-> IsBelowThreeGroup G` for finite supersolvable groups with abelian odd Sylow subgroups (and cube-free odd part of `|G|`), together with converse proofs that all four Problem 7.2 families satisfy `IsSupersolvable` and cyclic odd Sylow subgroups, supported by the intrinsic Burnside-Roquette classification of finite `2`-groups with a cyclic subgroup of index `<= 2`, the odd-Sylow-cyclic reduction, the quotient-projected central-`Z_p x Z_p` embedding bound, closure of `IsSupersolvable` under subgroups, quotients, equivalences, cyclic-by-cyclic extensions, and direct products with a cyclic group, and Zappa's largest-prime normal Sylow theorem.
- `MainTheorems.lean`: re-exports the 29 headline classification theorems, lower bounds, and explicit witness families.
- `Statement/Groups.lean`: defines the explicit group models `ModularPGroup`, `SemidihedralGroup`, `CoprimeMetacyclic`, and `zmodFiveUnitTwo`.
- `Statement.lean`: defines `gaussSum`, `gaussFun`, `IsBelowThreeGroup`, `IsSupersolvable`, and the seven `Claim.*` propositions.
- `Solution.lean`: proves the seven `Claim.*` theorems from `Statement.lean`.

## Related open problems

- `AllFiniteGroupsGaussFunLtThreeClassification`: complete classification of all finite groups with `gaussFun G < 3` (`arXiv:2611.36760v1`, Problem 7.2).
- `GaussFunImBelowSevenHalvesConjecture`: the remaining open inclusion `Im(gaussFun) ∩ [1, 7 / 2) ⊆ {1, 2, 3} ∪ {3 - 2^(-k) : k >= 1}` of `arXiv:2611.36760v1`, Conjecture 7.1 (`conj:below-72`); the reverse inclusion is proved by the cyclic characterization and explicit witness theorems in `MainTheorems.lean`.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.GaussGroupFunction.Statement TruthMines.Results.GaussGroupFunction.Solution
python3 -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/GaussGroupFunction/Statement.lean TruthMines/Results/GaussGroupFunction/Solution.lean
python3 -B -m mining
python3 -B tools/check_records.py
python3 -B -m unittest discover -s experiments/gauss-group-function -p "test_*.py"
```
