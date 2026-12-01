# Property $\mathcal{D}$ in Finite Groups (`arXiv:2611.36043v1`)

Machine-checked Lean 4 resolution of **Problem 7.1**, a solvable family escaping all four of Das's structural criteria from Sections 4–6 (showing the Section 7 `< 200` coverage does not extend to all finite solvable groups, bearing on **Problem 7.2**), and partial structural characterizations for **Problem 7.3** from Angsuman Das, *Finite groups with no two normal subgroups of the same order*, [`arXiv:2611.36043v1`](https://arxiv.org/abs/2611.36043v1) (26 Nov 2026, `math.GR`).

A finite group $G$ has **property $\mathcal{D}$** (Das, Definition 1.1; earlier introduced as class $\mathcal{G}$ by Marius Tărnăuceanu, 2005) if any two normal subgroups of $G$ of the same order are equal:
$$\forall N_1, N_2 \trianglelefteq G,\quad |N_1| = |N_2| \implies N_1 = N_2.$$

## Main Results Verified in Lean 4

### 1. Complete Positive Resolution of Problem 7.1 (`DasProblem7_1`, `PropertyDOrderCharacterization`)
Das asked (Problem 7.1) for which positive integers $n$ there exists a non-cyclic group of order $n$ with property $\mathcal{D}$, noting by Lemma 2.1(4) that the existence of a non-nilpotent group of order $n$ is necessary and asking whether it is sufficient.

We prove (`TruthMines.PropertyD.problem7_1_tfae`) that for every integer $n \ge 1$, the following three conditions are equivalent:
1. There exists a finite non-cyclic (in fact non-abelian) group of order $n$ with property $\mathcal{D}$.
2. There exists a finite non-nilpotent group of order $n$.
3. (**Pazderski's criterion**) There exist distinct primes $p, q \mid n$ and an integer $1 \le k \le v_p(n)$ such that $q \mid p^k - 1$.

In particular, the necessary condition from Lemma 2.1(4) (existence of a non-nilpotent group of order $n$) is also sufficient for every positive integer $n$.

*Note on classical context:*
- Marius Tărnăuceanu, *On finite groups without normal subgroups of the same order*, Memoriile Secțiilor Științifice ale Academiei Române XXVIII (2005), 17–20 (MR 2360443), defined the same class $\mathcal{G}$ earlier and proved quotient closure (Remark), cyclicity of finite $p$-groups (the following Lemma), and cyclicity of finite nilpotent groups (Proposition 2).
- The equivalence `(2) ↔ (3)` is due to Pazderski (1959) (reproved in Pakianathan–Shankar, *Nilpotent Numbers*, 2000, Theorem 1). Standard constructions of non-nilpotent groups of order $n$ do not enforce property $\mathcal{D}$ — for instance, $S_3 \times C_3$ at $n = 18$ has two distinct normal subgroups of order $3$. Our proof constructs a property-$\mathcal{D}$ witness uniformly for every $n$ satisfying `(3)` via a standalone **finite local chain ring (Galois ring) engine** `TruthMines/PropertyD/GaloisRing.lean`.

### 2. Concrete Classes for Problem 7.3 (`SimpleProducts.lean`)
Das asked (Problem 7.3) to describe the non-solvable groups with property $\mathcal{D}$, and in particular to determine when a direct product of non-abelian simple groups, and when a perfect group, has property $\mathcal{D}$.

We prove exact characterizations in Lean 4 for three partial classes (the direct-product and quasisimple cases follow from classical normal-subgroup structure) together with an infinite non-semisimple perfect family; Problem 7.3 in general remains open:
- **Direct products of finite non-abelian simple groups (`hasPropertyD_pi_nonabelian_simple_iff`)**: $\prod_{i \in \iota} S_i$ has property $\mathcal{D}$ if and only if the subset-product map $I \mapsto \prod_{i \in I} |S_i|$ is injective on $\mathrm{Finset}\ \iota$ (using the classical normal-subgroup classification in direct products of non-abelian simple groups, cf. Miller 1975).
- **Pairwise distinct factor orders do not suffice (`alternating_triple_not_hasPropertyD`)**: For every $m \ge 5$, setting $N = m!/2$, the alternating groups $A_m, A_{N-1}, A_N$ are finite non-abelian simple groups with strictly increasing orders $|A_m| < |A_{N-1}| < |A_N|$ (since $m!/2 \ge 12m > m + 1$), yet $|A_m| \cdot |A_{N-1}| = |A_N|$, so $A_m \times A_{N-1} \times A_N$ fails property $\mathcal{D}$ (smallest member of this formalized family: $A_5 \times A_{59} \times A_{60}$).
- **Central extensions of direct products of non-abelian simple groups (`hasPropertyD_central_ext_pi_simple_iff`)**: For any finite group $G$ with $G/Z(G) \cong \prod_{i \in \iota} S_i$ ($S_i$ finite non-abelian simple, with no perfection assumption required on $G$), letting $G_I$ be the preimage of the $I$-coordinate subproduct and $E_I = [G_I, G_I]$, every normal subgroup has the unique form $E_I C$ (subgroup join $E_I \vee C$, with $E_I \cap Z(G) \le C \le Z(G)$) of order $|C| \cdot \prod_{i \in I} |S_i|$. Hence $G$ has property $\mathcal{D}$ if and only if $(I, C) \mapsto |C| \cdot \prod_{i \in I} |S_i|$ is injective on admissible pairs.
- **Quasisimple perfect groups (`hasPropertyD_quasisimple_iff`)**: A finite perfect group $G$ ($[G, G] = G$) with simple central quotient $G/Z(G)$ has property $\mathcal{D}$ if and only if $Z(G)$ is cyclic.
- **Infinite family of centerless non-semisimple perfect groups (`PerfectSemidirect.lean`, `exists_centerless_nonsemisimple_perfect_propertyD`)**: For every odd integer $n \ge 5$, let $V_n = \{ v : \mathrm{Fin}\ n \to \mathbb{F}_2 \mid \sum_i v_i = 0 \}$ be the $(n-1)$-dimensional deleted permutation module over $\mathbb{F}_2$. We prove in Lean 4 that $G_n = V_n \rtimes A_n$ (order $2^{n-1} \cdot n!/2$, starting at order $960$ for $n = 5$) has only three normal subgroups ($\{1\}, V_n, G_n$), satisfies property $\mathcal{D}$, is perfect ($[G_n, G_n] = G_n$) and centerless ($Z(G_n) = \{1\}$), and has the nontrivial abelian minimal normal subgroup $V_n$ (putting it strictly outside all central extensions of direct products of finite non-abelian simple groups). Because $V_n$ is the unique minimal normal subgroup and $G_n/V_n \cong A_n$ is simple, property $\mathcal{D}$ for this family also follows directly from Das's own Theorem 5.1 (Case 2) and Remark 5.2.
- **Quotient-centerless direct product criterion and two-parameter non-monolithic perfect family (`QuotientCenterlessProd.lean`)**: Defining `EveryQuotientCenterless G` (every quotient $G/N$ has trivial center), we prove that for *any* group $H$ (with no coprimality or simplicity assumption), every normal subgroup of $G \times H$ splits as $N_1 \times N_2$ (`normal_eq_prod_of_everyQuotientCenterless`), yielding an exact characterization of `HasPropertyD (G × H)` via order-product injectivity (`hasPropertyD_prod_iff_of_everyQuotientCenterless`). Showing that every $G_n = V_n \rtimes A_n$ (odd $n \ge 5$) is quotient-centerless, we obtain a two-parameter infinite family $G_n \times G_m$ (odd $5 \le n < m$, starting at order $960 \cdot 161{,}280 = 154{,}828{,}800$) of centerless non-semisimple perfect property-$\mathcal{D}$ groups with two distinct minimal normal abelian subgroups (`exists_nonmonolithic_perfect_propertyD_family`), escaping monolithicity (Theorem 5.1 Case 2) as well.

*External remarks (outside the Lean-verified theorems) and verification scope for Problem 7.3:*
- Among all triples of finite non-abelian simple groups with pairwise distinct orders, an external check in GAP 4.12.1 over all non-abelian simple group orders $\le 181{,}440$ identifies $A_6 \times \mathrm{PSL}(2,8) \times A_9$ (where $360 \cdot 504 = 181{,}440$, total order $32{,}920{,}473{,}600$) as the minimum-order counterexample; this minimality statement is not formalized in Lean.
- The Lean theorems settle direct products of finite non-abelian simple groups, quasisimple perfect groups, all central extensions with $G/Z(G) \cong \prod S_i$, and the infinite centerless non-semisimple perfect family $V_n \rtimes A_n$ (odd $n \ge 5$, starting at order $960$). The general classification of all non-solvable groups and non-semisimple perfect groups with property $\mathcal{D}$ remains open.

### 3. Solvable Property-$\mathcal{D}$ Family Escaping All Four Criteria (`SolvableEscape.lean`)
In Section 7 of `arXiv:2611.36043v1` (motivating Problem 7.2), Das verified via GAP/SageMath that all 88 non-supersolvable property-$\mathcal{D}$ groups of order $< 200$ satisfy at least one of his four structural criteria: Proposition 4.1 (all Sylow subgroups cyclic), Theorem 5.1 (Case 1) / Remark 5.2 (nontrivial proper normal Hall subgroup), Theorem 5.1 (Case 2) / Theorem 6.1 (unique minimal normal subgroup, which holds for every Frobenius group with minimal normal Frobenius kernel), or Theorem 5.4 (a minimal normal subgroup $N$ whose order divides no normal subgroup meeting $N$ trivially).

We prove (`TruthMines.PropertyD.exists_solvable_propertyD_escaping_das_criteria`, `SolvablePropertyDEscapesDasCriteria`) that this `< 200` coverage does not extend to all finite solvable groups:
- **General parametric family**: Given pairwise distinct odd primes $q_i$ ($i \in \iota$, $|\iota| \ge 2$; note that (i)–(ii) force $|\iota| \ge 3$ for actual instances) with even multiplicative orders $d_i = \mathrm{ord}_{q_i}(2) = 2 h_i$ ($h_i \ge 1$) such that (i) the subset-sum map $T \mapsto \sum_{i \in T} d_i$ is injective on $\mathrm{Finset}\ \iota$, and (ii) for every $i$ there is $K_T$ with $i \notin K_T$ and $d_i \le \sum_{j \in K_T} d_j$, let $\zeta_i \in \mathbb{F}_{2^{d_i}}^\times$ be a primitive $q_i$-th root of unity (satisfying $\zeta_i^{2^{h_i}} = \zeta_i^{-1}$ because $q_i \mid 2^{h_i} + 1$), and form the semidirect product
  $$G = \Bigl(\bigoplus_{i \in \iota} \mathbb{F}_{2^{d_i}}\Bigr) \rtimes \Bigl(\Bigl(\prod_{i \in \iota} C_{q_i}\Bigr) \rtimes C_2\Bigr),$$
  where the generator of $C_{q_i}$ acts on the $i$-th summand $\mathbb{F}_{2^{d_i}}$ by multiplication by $\zeta_i$ and trivially on all other summands $\mathbb{F}_{2^{d_j}}$ ($j \ne i$), while the generator of $C_2$ acts by inversion on $\prod_{i \in \iota} C_{q_i}$ and by the $h_i$-th Frobenius $x \mapsto x^{2^{h_i}}$ on each $\mathbb{F}_{2^{d_i}}$. Then $G$ is a finite solvable group of order $2^{1 + \sum d_i} \prod q_i$ with property $\mathcal{D}$ that simultaneously fails all four criteria.
- **Explicit verified instance**: Taking $\iota = \mathrm{Fin}\ 3$ with $(q_i, h_i) = ((5, 2), (17, 4), (11, 5))$ (dimensions $4, 8, 10$, subset sums $\{0, 4, 8, 10, 12, 14, 18, 22\}$) gives a concrete finite solvable property-$\mathcal{D}$ group of exact order $2^{23} \cdot 5 \cdot 17 \cdot 11 = 7{,}843{,}348{,}480$ escaping all four criteria. (An external remark: using an induced $6$-dimensional $\mathbb{F}_2[D_{14}]$-module for $q = 7$ in place of $q = 11$ yields a smaller group of order $2^{19} \cdot 5 \cdot 7 \cdot 17 = 311{,}951{,}360$; the uniform Frobenius-field construction at $(5, 17, 11)$ is what is formalized in Lean. Problem 7.2's full classification of finite solvable property-$\mathcal{D}$ groups remains open.)

## Proof Architecture

1. **`Defs.lean`** — Formalizes `HasPropertyD` (intended for `[Finite G]`), `PazderskiCondition`, isomorphism and quotient inheritance (Das Lemma 2.1(1)), cyclicity of finite nilpotent groups with property $\mathcal{D}$ (Das Lemma 2.1(4), proved via uniqueness of maximal subgroups in finite $p$-groups), cyclicity of the center (Das Lemma 2.1(3)), the normal Hall subgroup extension theorem in the strengthened form of Remark 5.2 (`hasPropertyD_of_normal_hall`), and the coprime direct product theorem (Das Corollary 5.3).
2. **`GaloisRing.lean`** — Reusable finite local chain ring engine. For distinct primes $p \neq q$ and $m \ge 1$, lets $k = \mathrm{ord}_q(p)$, proves the existence (`exists_irred_factor_cyclotomicPrime`) of a monic irreducible factor $\bar{f} \in \mathbb{F}_p[X]$ of $\Phi_q(X) = \sum_{t < q} X^t$ of degree $k$ coprime to its cofactor, performs elementary Hensel lifting in $\mathbb{Z}[X]$ modulo $p^m$, and establishes the complete ideal theory of $R = (\mathbb{Z}/p^m\mathbb{Z})[X]/(f)$: $|R| = p^{mk}$, units are $R \setminus pR$, ideals are exactly $(p^s)$ ($0 \le s \le m$) of order $p^{(m-s)k}$, and every additive subgroup invariant under multiplication by $\alpha = \bar{X}$ is an ideal.
3. **`Construction.lean`** — Given $n \ge 1$ satisfying `PazderskiCondition n`, writes $v_p(n) = a = mk + r$ ($0 \le r < k = \mathrm{ord}_q(p)$, $m \ge 1$), $v_q(n) = b \ge 1$, and $n = p^a q^b s$ with $\gcd(p^a q^b, s) = 1$, and forms
   $$G(n) = \bigl((\mathbb{Z}/p^r\mathbb{Z} \oplus \mathrm{GR}(p^m, k)) \rtimes_\varphi C_{q^b}\bigr) \times C_s,$$
   where $1 \in C_{q^b}$ acts as $(u, v) \mapsto (u, \alpha v)$. Averaging over the order-$q$ orbit yields the idempotent projection $(u, v) \mapsto (u, 0)$, splitting every $\varphi$-invariant subgroup into $U_A \oplus (p^s)$ of order $p^{(m-s)k + j}$ with $0 \le j \le r < k$. Uniqueness of Euclidean division by $k$ guarantees distinct orders, and Remark 5.2 + Corollary 5.3 yield `HasPropertyD G(n)`.
4. **`Necessity.lean`** — Self-contained elementary proof of Pazderski's necessity direction `(2) → (3)` using no transfer or character theory: (i) a fixed-point orbit lemma (`IsPGroup.card_modEq_card_fixedPoints`) proves any prime-order $q \neq p$ automorphism of a $p$-group of order $p^a$ satisfies $q \mid p^k - 1$ for some $1 \le k \le a$; (ii) under `¬ PazderskiCondition (Nat.card G)`, every normal $p$-subgroup $P \trianglelefteq G$ has $p$-group centralizer quotient $G / C_G(P)$; (iii) strong induction eliminates nontrivial proper normal subgroups; (iv) the Schmidt–Iwasawa maximal-subgroup intersection counting argument eliminates finite simple minimal counterexamples.
5. **`SimpleProducts.lean`** — Proves the Problem 7.3 characterizations (`hasPropertyD_pi_nonabelian_simple_iff`, `alternating_triple_not_hasPropertyD`, `hasPropertyD_central_ext_pi_simple_iff`, `hasPropertyD_quasisimple_iff`).
6. **`SolvableEscape.lean`** — Reuses `exists_irred_factor_cyclotomicPrime` from `GaloisRing.lean` to construct the uniform Frobenius–Galois semidirect product family, classifies all normal subgroups as $G$ or $V_T \rtimes A_S$ ($S \subseteq T$) via coordinate-averaging and odd-power projection, and instantiates $(5, 17, 11)$ to show that the `< 200` coverage by Das's four criteria does not extend to all finite solvable groups (`exists_solvable_propertyD_escaping_das_criteria`, `exists_solvable_propertyD_escaping_all_das_criteria`).
7. **`PerfectSemidirect.lean`** — Proves irreducibility and faithfulness of the deleted permutation module $V_n = \{ v : \mathrm{Fin}\ n \to \mathbb{F}_2 \mid \sum v_i = 0 \}$ under $A_n$ for every odd $n \ge 5$, classifies all normal subgroups of $G_n = V_n \rtimes A_n$ as $\{1\}, V_n, G_n$, and establishes an infinite family of finite centerless non-semisimple perfect groups with property $\mathcal{D}$ of order $2^{n-1} \cdot n!/2$ (`exists_centerless_nonsemisimple_perfect_propertyD`).
8. **`QuotientCenterlessProd.lean`** — Proves normal-subgroup splitting and the exact property-$\mathcal{D}$ direct product criterion for quotient-centerless groups `G × H` without coprimality or simplicity assumptions, shows `EveryQuotientCenterless (PerfectAffineGroup n)`, and proves the two-parameter non-monolithic perfect property-$\mathcal{D}$ family `(V_n ⋊ A_n) × (V_m ⋊ A_m)` (`exists_nonmonolithic_perfect_propertyD_family`).
9. **`Questions.lean`** — Registers the 10 settled theorems with `search_keys` for `#frontier` and `#frontier_json`.

## Prior-art Check

- **Checked on:** `2026-11-30` (UTC) via `tools/check_prior_art.py` (pre-work check at `15:54:43Z`: all 7 venues `ok`; pre-push re-check at `16:40:49Z`: 6/7 `ok`, `lefttosolve` transient HTTP 429) plus targeted web/literature search and independent peer verification across all 7 venues.
- **Queries:** `"2611.36043"`, `"no two normal subgroups of the same order"`, `"Angsuman Das"`, `"normal subgroups of different orders"`, `"Pazderski" "nilpotent"`.
- **Findings:**
  - `arXiv:2611.36043v1` (26 Nov 2026) is the source paper posing Problems 7.1–7.3 as open.
  - Marius Tărnăuceanu (2005, MR 2360443) earlier defined the same class $\mathcal{G}$ and proved quotient closure (Remark), cyclicity of finite $p$-groups (Lemma), and cyclicity of finite nilpotent groups (Proposition 2).
  - Classical literature contains `(2) ↔ (3)` (Pazderski 1959; Pakianathan–Shankar 2000) and the normal-subgroup structure of direct products of non-abelian simple groups (Miller 1975).
  - No prior proof or Lean 4 formalization resolving Das's Problem 7.1 sufficiency (`(3) → (1)`), constructing the solvable-escape family against all four Das criteria, or formalizing the Problem 7.3 property-$\mathcal{D}$ characterizations was found in the searched venues.
- **Scope note:** A clean search across these venues does not establish global novelty beyond the indexed sources and query date.

## Reproduce

```bash
lake build TruthMines
python3 -B tools/check_records.py
python3 tools/verify_lean.py --json \
  TruthMines/PropertyD/Defs.lean \
  TruthMines/PropertyD/GaloisRing.lean \
  TruthMines/PropertyD/Construction.lean \
  TruthMines/PropertyD/Necessity.lean \
  TruthMines/PropertyD/SimpleProducts.lean \
  TruthMines/PropertyD/SolvableEscape.lean \
  TruthMines/PropertyD/PerfectSemidirect.lean \
  TruthMines/PropertyD/QuotientCenterlessProd.lean
python3 tools/verify_lean.py --json \
  TruthMines/PropertyD/Questions.lean \
  --theorem TruthMines.PropertyD.dasProblem7_1_proved \
  --theorem TruthMines.PropertyD.propertyDOrderCharacterization_proved \
  --theorem TruthMines.PropertyD.simpleProductPropertyDCharacterization_proved \
  --theorem TruthMines.PropertyD.alternatingTripleNotPropertyD_proved \
  --theorem TruthMines.PropertyD.quasisimplePropertyDCharacterization_proved \
  --theorem TruthMines.PropertyD.centralExtSimpleProductPropertyDCharacterization_proved \
  --theorem TruthMines.PropertyD.solvablePropertyDEscapesDasCriteria_proved \
  --theorem TruthMines.PropertyD.centerlessNonSemisimplePerfectPropertyDFamily_proved \
  --theorem TruthMines.PropertyD.quotientCenterlessProdPropertyDCharacterization_proved \
  --theorem TruthMines.PropertyD.nonMonolithicPerfectPropertyDFamily_proved
lake env lean --stdin <<'EOF'
import TruthMines
#frontier
EOF
```
