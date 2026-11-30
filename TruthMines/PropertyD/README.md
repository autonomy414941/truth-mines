# Property $\mathcal{D}$ in Finite Groups (`arXiv:2611.36043v1`)

Machine-checked Lean 4 resolution of **Problem 7.1** and partial structural characterizations for **Problem 7.3** from Angsuman Das, *Finite groups with no two normal subgroups of the same order*, [`arXiv:2611.36043v1`](https://arxiv.org/abs/2611.36043v1) (26 Nov 2026, `math.GR`).

A finite group $G$ has **property $\mathcal{D}$** (Das, Definition 1.1; earlier introduced as class $\mathcal{G}$ by Marius Tărnăuceanu, 2005) if any two normal subgroups of $G$ of the same order are equal:
$$\forall N_1, N_2 \trianglelefteq G,\quad |N_1| = |N_2| \implies N_1 = N_2.$$

## Main Results Verified in Lean 4

### 1. Complete Positive Resolution of Problem 7.1 (`DasProblem7_1`, `PropertyDOrderCharacterization`)
Das asked (Problem 7.1) for which positive integers $n$ there exists a non-cyclic group of order $n$ with property $\mathcal{D}$, noting by Lemma 2.1(4) that the existence of a non-nilpotent group of order $n$ is necessary and asking whether it is sufficient.

We prove (`TruthMines.PropertyD.problem7_1_tfae`) that for every integer $n \ge 1$, the following three conditions are equivalent:
1. There exists a finite non-cyclic (in fact non-abelian) group of order $n$ with property $\mathcal{D}$.
2. There exists a finite non-nilpotent group of order $n$.
3. (**Pazderski's criterion**) There exist distinct primes $p, q \mid n$ and an integer $1 \le k \le v_p(n)$ such that $q \mid p^k - 1$.

In particular, the answer to Problem 7.1 is **yes** for every positive integer $n$.

*Note on classical context:*
- Marius Tărnăuceanu, *On finite groups without normal subgroups of the same order*, Memoriile Secțiilor Științifice ale Academiei Române XXVIII (2005), 17–20 (MR 2360443), defined the same class $\mathcal{G}$ earlier and proved quotient closure and cyclicity of finite $p$-groups and nilpotent groups (Proposition 2).
- The equivalence `(2) ↔ (3)` is due to Pazderski (1959) (reproved in Pakianathan–Shankar, *Nilpotent Numbers*, 2000, Theorem 1). Standard constructions of non-nilpotent groups of order $n$ do not enforce property $\mathcal{D}$ — for instance, $S_3 \times C_3$ at $n = 18$ has two distinct normal subgroups of order $3$. Our proof constructs a property-$\mathcal{D}$ witness uniformly for every $n$ satisfying `(3)` via a standalone **finite local chain ring (Galois ring) engine** `TruthMines/PropertyD/GaloisRing.lean`.

### 2. Concrete Classes for Problem 7.3 (`SimpleProducts.lean`)
Das asked (Problem 7.3) to describe the non-solvable groups with property $\mathcal{D}$, and in particular to determine when a direct product of non-abelian simple groups, and when a perfect group, has property $\mathcal{D}$.

We prove exact characterizations in Lean 4 for three concrete classes:
- **Direct products of finite non-abelian simple groups (`hasPropertyD_pi_nonabelian_simple_iff`)**: $\prod_{i \in \iota} S_i$ has property $\mathcal{D}$ if and only if the subset-product map $I \mapsto \prod_{i \in I} |S_i|$ is injective on $\mathrm{Finset}\ \iota$ (using the classical normal-subgroup classification in direct products of non-abelian simple groups, cf. Miller 1975).
- **Pairwise distinct factor orders do not suffice (`alternating_triple_not_hasPropertyD`)**: For every $m \ge 5$, setting $N = m!/2$, the alternating groups $A_m, A_{N-1}, A_N$ are finite non-abelian simple groups with strictly increasing orders $|A_m| < |A_{N-1}| < |A_N|$ (since $m!/2 \ge 12m > m + 1$), yet $|A_m| \cdot |A_{N-1}| = |A_N|$, so $A_m \times A_{N-1} \times A_N$ fails property $\mathcal{D}$ (smallest member of this formalized family: $A_5 \times A_{59} \times A_{60}$).
- **Central extensions of direct products of non-abelian simple groups (`hasPropertyD_central_ext_pi_simple_iff`)**: For any finite group $G$ with $G/Z(G) \cong \prod_{i \in \iota} S_i$ ($S_i$ finite non-abelian simple, with no perfection assumption required on $G$), letting $G_I$ be the preimage of the $I$-coordinate subproduct and $E_I = [G_I, G_I]$, every normal subgroup has the unique form $E_I \sqcup C$ ($E_I \cap Z(G) \le C \le Z(G)$) of order $|C| \cdot \prod_{i \in I} |S_i|$. Hence $G$ has property $\mathcal{D}$ if and only if $(I, C) \mapsto |C| \cdot \prod_{i \in I} |S_i|$ is injective on admissible pairs.
- **Quasisimple perfect groups (`hasPropertyD_quasisimple_iff`)**: A finite perfect group $G$ ($[G, G] = G$) with simple central quotient $G/Z(G)$ has property $\mathcal{D}$ if and only if $Z(G)$ is cyclic.

*External remarks (outside the Lean-verified theorems) and verification scope for Problem 7.3:*
- Among all triples of finite non-abelian simple groups with pairwise distinct orders, an external check in GAP 4.12.1 over all non-abelian simple group orders $\le 181{,}440$ identifies $A_6 \times \mathrm{PSL}(2,8) \times A_9$ (where $360 \cdot 504 = 181{,}440$, total order $32{,}920{,}473{,}600$) as the minimum-order counterexample; this minimality statement is not formalized in Lean.
- The Lean theorems settle direct products of finite non-abelian simple groups, quasisimple perfect groups, and all central extensions with $G/Z(G) \cong \prod S_i$. General non-solvable groups and non-semisimple perfect groups — for example, the centerless order-960 perfect group $\mathbb{F}_4^2 \rtimes \mathrm{SL}_2(\mathbb{F}_4)$ (external remark, not formalized in Lean) — remain open outside these classes.

## Proof Architecture

1. **`Defs.lean`** — Formalizes `HasPropertyD` (intended for `[Finite G]`), `PazderskiCondition`, isomorphism and quotient inheritance (Das Lemma 2.1(1)), cyclicity of finite nilpotent groups with property $\mathcal{D}$ (Das Lemma 2.1(4), proved via uniqueness of maximal subgroups in finite $p$-groups), cyclicity of the center (Das Lemma 2.1(3)), the normal Hall subgroup extension theorem in the strengthened form of Remark 5.2 (`hasPropertyD_of_normal_hall`), and the coprime direct product theorem (Das Corollary 5.3).
2. **`GaloisRing.lean`** — Reusable finite local chain ring engine. For distinct primes $p \neq q$ and $m \ge 1$, lets $k = \mathrm{ord}_q(p)$, proves the existence (`exists_irred_factor_cyclotomicPrime`) of a monic irreducible factor $\bar{f} \in \mathbb{F}_p[X]$ of $\Phi_q(X) = \sum_{t < q} X^t$ of degree $k$ coprime to its cofactor, performs elementary Hensel lifting in $\mathbb{Z}[X]$ modulo $p^m$, and establishes the complete ideal theory of $R = (\mathbb{Z}/p^m\mathbb{Z})[X]/(f)$: $|R| = p^{mk}$, units are $R \setminus pR$, ideals are exactly $(p^s)$ ($0 \le s \le m$) of order $p^{(m-s)k}$, and every additive subgroup invariant under multiplication by $\alpha = \bar{X}$ is an ideal.
3. **`Construction.lean`** — Given $n \ge 1$ satisfying `PazderskiCondition n`, writes $v_p(n) = a = mk + r$ ($0 \le r < k = \mathrm{ord}_q(p)$, $m \ge 1$), $v_q(n) = b \ge 1$, and $n = p^a q^b s$ with $\gcd(p^a q^b, s) = 1$, and forms
   $$G(n) = \bigl((\mathbb{Z}/p^r\mathbb{Z} \oplus \mathrm{GR}(p^m, k)) \rtimes_\varphi C_{q^b}\bigr) \times C_s,$$
   where $1 \in C_{q^b}$ acts as $(u, v) \mapsto (u, \alpha v)$. Averaging over the order-$q$ orbit yields the idempotent projection $(u, v) \mapsto (u, 0)$, splitting every $\varphi$-invariant subgroup into $U_A \oplus (p^s)$ of order $p^{(m-s)k + j}$ with $0 \le j \le r < k$. Uniqueness of Euclidean division by $k$ guarantees distinct orders, and Remark 5.2 + Corollary 5.3 yield `HasPropertyD G(n)`.
4. **`Necessity.lean`** — Self-contained elementary proof of Pazderski's necessity direction `(2) → (3)` using no transfer or character theory: (i) a fixed-point orbit lemma (`IsPGroup.card_modEq_card_fixedPoints`) proves any prime-order $q \neq p$ automorphism of a $p$-group of order $p^a$ satisfies $q \mid p^k - 1$ for some $1 \le k \le a$; (ii) under `¬ PazderskiCondition (Nat.card G)`, every normal $p$-subgroup $P \trianglelefteq G$ has $p$-group centralizer quotient $G / C_G(P)$; (iii) strong induction eliminates nontrivial proper normal subgroups; (iv) the Schmidt–Iwasawa maximal-subgroup intersection counting argument eliminates finite simple minimal counterexamples.
5. **`SimpleProducts.lean`** — Proves the Problem 7.3 characterizations (`hasPropertyD_pi_nonabelian_simple_iff`, `alternating_triple_not_hasPropertyD`, `hasPropertyD_central_ext_pi_simple_iff`, `hasPropertyD_quasisimple_iff`).
6. **`Questions.lean`** — Registers the 6 settled theorems (`DasProblem7_1`, `PropertyDOrderCharacterization`, `SimpleProductPropertyDCharacterization`, `AlternatingTripleNotPropertyD`, `QuasisimplePropertyDCharacterization`, `CentralExtSimpleProductPropertyDCharacterization`) with `search_keys` for `#frontier` and `#frontier_json`.

## Prior-art Check

- **Checked on:** `2026-11-30` (UTC) via `tools/check_prior_art.py` (pre-work check at `15:54:43Z`: all 7 venues `ok`; pre-push re-check at `16:40:49Z`: 6/7 `ok`, `lefttosolve` transient HTTP 429) plus targeted web/literature search and independent peer verification across all 7 venues.
- **Queries:** `"2611.36043"`, `"no two normal subgroups of the same order"`, `"Angsuman Das"`, `"normal subgroups of different orders"`, `"Pazderski" "nilpotent"`.
- **Findings:**
  - `arXiv:2611.36043v1` (26 Nov 2026) is the source paper posing Problems 7.1–7.3 as open.
  - Marius Tărnăuceanu (2005, MR 2360443) earlier defined the same class $\mathcal{G}$ and proved quotient closure and cyclicity of nilpotent groups (Proposition 2).
  - Classical literature contains `(2) ↔ (3)` (Pazderski 1959; Pakianathan–Shankar 2000) and the normal-subgroup structure of direct products of non-abelian simple groups (Miller 1975).
  - No prior proof or Lean 4 formalization resolving Das's Problem 7.1 sufficiency (`(3) → (1)`) or formalizing the Problem 7.3 property-$\mathcal{D}$ characterizations was found in the searched venues.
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
  TruthMines/PropertyD/SimpleProducts.lean
python3 tools/verify_lean.py --json \
  TruthMines/PropertyD/Questions.lean \
  --theorem TruthMines.PropertyD.dasProblem7_1_proved \
  --theorem TruthMines.PropertyD.propertyDOrderCharacterization_proved \
  --theorem TruthMines.PropertyD.simpleProductPropertyDCharacterization_proved \
  --theorem TruthMines.PropertyD.alternatingTripleNotPropertyD_proved \
  --theorem TruthMines.PropertyD.quasisimplePropertyDCharacterization_proved \
  --theorem TruthMines.PropertyD.centralExtSimpleProductPropertyDCharacterization_proved
lake env lean --stdin <<'EOF'
import TruthMines
#frontier
EOF
```
