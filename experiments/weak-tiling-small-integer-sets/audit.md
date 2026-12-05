# Verification record

This record lists what was checked for the note in [README.md](README.md), how, and with what result. The mathematical proof covers all \(N\). The programs check finite ranges and the finite facts that the proof uses.

## Exact verifier

`verify.py` uses the standard library and exact integer arithmetic. Every check raises an exception on failure, so the checks also run under `python3 -O`.

```text
python3 -E -B -O verify.py          # NMAX = 30, PMAX = 16, about 20 s
python3 -E -B -O verify.py 60 25    # larger run on a separate machine
```

The default run passes 745782 checks. For every \(N\le30\) and every \(A\subset\mathbb Z_N\) with \(0\in A\) and \(2\le|A|\le7\) it finds one witness:

| \(|A|\) | tiles | fibre certificates | hexagon certificates | collisions modulo \(\operatorname{lcm}S\) |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 155 | 0 | 0 | 280 |
| 3 | 400 | 0 | 0 | 3660 |
| 4 | 899 | 618 | 0 | 25888 |
| 5 | 2276 | 130 | 0 | 140100 |
| 6 | 4576 | 3857 | 690 | 584652 |
| 7 | 4890 | 763 | 0 | 2030147 |

Each row adds up to \(\binom{30}{k}\), the number of such sets, and the table covers 2803981 sets. As the proof predicts, the hexagon function is needed only for six points. In \(\mathbb Z_{p^m}\) with \(p^m\le16\), all 38356 sets with \(0\in A\) and at least two points get a tiling complement or a fibre certificate.

The larger run `verify.py 60 25` covers every \(N\le60\) and every \(p^m\le25\). It passed 110804099 checks in 43 minutes on 442255917 sets:

| \(|A|\) | tiles | fibre certificates | hexagon certificates | collisions modulo \(\operatorname{lcm}S\) |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 620 | 0 | 0 | 1150 |
| 3 | 2966 | 0 | 0 | 31254 |
| 4 | 17019 | 7784 | 0 | 462832 |
| 5 | 60727 | 6500 | 0 | 5394285 |
| 6 | 239960 | 248180 | 69048 | 49506672 |
| 7 | 446965 | 196756 | 0 | 385563199 |

Each row adds up to \(\binom{60}{k}\). For \(|A|\le6\) the tile counts agree exactly with those of the independent verifier below, which decides weak tiling by another method. In \(\mathbb Z_{p^m}\) with \(p^m\le25\) every set got a tiling complement or a fibre certificate, including all \(2^{24}-1\) sets of \(\mathbb Z_{25}\).

An earlier version of the verifier, for at most six points and for sets with \(\operatorname{lcm}S=N\) only, ran for every \(N\le90\) and passed 809407 checks in 47 minutes. For six points it found 5678 tiles, 18712 fibre certificates and 11292 hexagon certificates, and for four and five points 792 and 525 fibre certificates. By (F5) these sets carry every case of Theorem 1 with \(|A|\le6\) and \(N\le90\).

The verifier also checks these facts exactly:

- There are exactly six rotation classes of minimal vanishing multisets of at most seven 30th roots of unity, namely those listed in Section 4, with the class sizes in its table.
- The three class functions of Section 7 are nonnegative, have the stated mass and Fourier support, and no set of the given size has the given divisor set.
- The hexagon function certifies \(\{0,1,2,3,5,7\}\subset\mathbb Z_{12}\), where \(S=\{3,4\}\), and fails for the tile \(\mathbb Z_6\).
- The eight-point example of Section 7 has \(S=\{2,4,15\}\), has no fibre or hexagon certificate, and has the function on \(5\mathbb Z_{60}\) as a certificate.
- Bell's weak tiling of \(\{0,4,6,10\}\) with period 24 satisfies the convolution identity.

Mutations are rejected: a fibre cover whose product equals \(|A|\), a hexagon with one weight changed, a dodecagon with one weight added, a missing order 6 in (T2), and a miswritten weight-seven class (20 replaced by 26 in \(Z_1\)).

The prime \(P\equiv1\pmod N\) used to filter cyclotomic divisors is checked for primality by Miller–Rabin with the first twelve prime bases. These bases are deterministic below \(3.18\times10^{23}\) ([Sorenson and Webster](https://arxiv.org/abs/1509.00864)), and the program refuses larger \(P\). Every divisor found by the filter is confirmed by exact polynomial division.

## Independent verifier

`independent.py` was written by a separate Claude Opus 5.5 session that saw neither the proof nor `verify.py`. It decides weak tiling directly, without the theory of this note. It solves the linear feasibility problem \(y\ge0\), \(y(0)=1\), \(\mathbf 1_A*y=1\) by an exact fraction-free simplex method with Bland's rule. Every answer comes with a certificate that a separate function checks: a solution \(y\) is substituted into all \(N\) equations, and an infeasible system gets an integer Farkas vector. Tiling is decided by exact-cover search, and each complement found is checked by counting representations.

Three formulations of the weak tiling problem must agree on every set: the problem reduced to functions of \(\gcd(n,N)\), the unreduced problem in all \(N\) unknowns (for \(N\le28\) in the large run), and the Fourier form built from Ramanujan sums and \(S\). The program processes one representative of each orbit under \(A\mapsto u(A-x)\) and checks that the orbit sizes add up to \(\binom{N-1}{|A|-1}\). For small \(N\) it also processes every set and checks that the answers agree with the representatives.

```text
python3 -E -B -O independent.py      # N <= 40, about 30 s: passed 254860 checks
python3 -E -B -O independent.py --max-n 60 --full-lp-max-n 28 --brute-max-n 14 --evidence-max-n 28
                                     # about 18 min: passed 2009997 checks
```

In the larger run, for every \(N\le60\) and every \(A\ni0\) with \(2\le|A|\le6\), the set weakly tiles \(\mathbb Z_N\) exactly when it tiles:

| \(|A|\) | sets | orbits | tiling orbits | orbits that do not weakly tile | weak tiles that do not tile |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1770 | 201 | 111 | 90 | 0 |
| 3 | 34220 | 812 | 134 | 678 | 0 |
| 4 | 487635 | 6500 | 438 | 6062 | 0 |
| 5 | 5461512 | 47479 | 757 | 46722 | 0 |
| 6 | 50063860 | 341802 | 3012 | 338790 | 0 |

The same run checked \(|A|=7\) and \(|A|=8\) for \(N\le28\) (13877 and 31122 orbits) and found no weak tile that does not tile. The program was written before the seven-point case was proved, so it treats seven points as evidence only.

Its controls include small sets with known answers, infeasible and planted feasible systems, and rejected false solutions and certificates. Fault injection from outside the file (a missed tile, a dropped equation, a wrong \(S\), a false Farkas vector, a wrong stabilizer) was caught by separate checks. The independent session also observed that weak tiling depends only on \(N\), \(|A|\) and \(S\), which Section 2 of the README now proves.

## Reviews

Three referee reports were obtained from models of two other companies, through their command-line tools. Each reviewer received the manuscript and `verify.py` and was told not to change any file.

- **GPT, first round (six-point version): minor revision.** The reviewer confirmed (F1)–(F5), Lemma 2.1, Corollary 3.1, Theorem 4, the cases \(k\le6\), and the reduction to the integers. It asked for the empty set and one-point sets to be treated explicitly, for "at least two distinct prime factors" in (F1), for blocks to be defined as partitions of the points of \(A\), for the case without type \(\gamma\) in the third (T1) bullet, for "almost everywhere" in Corollary 3, and for credit to Kiss, Marshall, Matolcsi and Somlai, whose Remark 2.5 contains the hexagon weights. On the verifier it found that the old census covered only sets with \(\operatorname{lcm}S=N\), that a control did not test what its comment said, that the tile-side certificate check is empty for fibre covers, and that the primality test needed a stated range. All points were fixed. The census now covers every subset through (F5) and lifts each tiling.
- **Gemini (six-point version): minor revision.** The reviewer confirmed the main line of proof and added requests: a definition of weak tiling of \(\mathbb Z\) with \(x(0)=1\), merging intervals that share an endpoint, \(r\ge2\) in (T2), the convention \(B_\varnothing=\{0\}\), the reference for Lev and Matolcsi, stale theorem numbers in `verify.py`, and precise wording of what the verifier covers. All points were fixed.
- **GPT, second round (seven-point version): minor revision.** The reviewer checked the reduction of weight-seven sums to \(R_7\) and \(\mu_{30}\), the six classes, the class-size table, every valuation argument for the types \(\delta\), \(\varepsilon\) and \(\zeta\), the final cover, and the changed (T1) bullet for \(k=6\). It found no error in the proof. It asked for the classes \(Z_1\), \(Z_2\) to be checked exactly rather than through their class sizes, for the correct Miller–Rabin bound in a comment, and for clearer wording of the slices in Section 4. All points were fixed.

## Literature

[prior-work.md](prior-work.md) is the output of the repository's prior-art tool, with all ten venues reachable. Its hits are the open-math-agents pull requests that state the reduction to integers and prove it for at most three points, and lists of open problems. We also read the following sources directly:

- Kolountzakis, Lev and Matolcsi, arXiv:2506.23631 v2: Problem 4.2 and Theorem 3.8 (integer gaps and the support of weak tiling measures).
- Chen, Fan, Kolountzakis and Lai, arXiv:2609.34852: Theorem 5.1, three intervals of equal length.
- Kiss, Londner, Matolcsi and Somlai, arXiv:2411.03854: Proposition 4.1, positive-definite weak tiles of \(\mathbb Z_{p^m}\).
- Kadir and Fan, arXiv:2607.02149: weak tiles of \(\mathbb Z_{pq}\).
- Kiss, Marshall, Matolcsi and Somlai, arXiv:2611.13593: Remark 2.5 and Definition 2.6.
- Kiss, Łaba, Marshall and Somlai, arXiv:2507.11672: Definition 1.5 of unsupported divisors.
- Li and Shi, arXiv:2611.35390: Theorem 1.1 and Corollary 6.2, periodicity of weak tilings of \(\mathbb Z\).
- Bell, arXiv:2610.37975, and Shi, arXiv:2607.24005: spectral unions of four and three intervals, and Bell's Theorem 9.3.
- Formal Conjectures, `WeakTiling.problem_4_2`, and the open-math-agents pull requests #7904, #44059, #33230, #37676 and #142297.

None of them treats weak tiles of four to seven points.

## Search and exploration

The search in Section 7 of the README used `search/search_weak_tiles.py` with NumPy and SciPy (HiGHS) in floating point. It is evidence only.

For eight points we ran the certificates of `verify.py` on every eight-element set \(A\ni0\) with \(\operatorname{lcm}S=N\) and \(N\le64\). For every \(N\ne60\), each non-tile has a fibre certificate. At \(N=60\), 69358 non-tiles have a fibre certificate and 2160 have neither a fibre nor a hexagon certificate. The first 20 of these, including the example of Section 7, all have \(S=\{2,4,15\}\). A floating-point linear program over functions of \(\gcd(n,60)\) found the certificate on \(5\mathbb Z_{60}\) quoted there, and the verifier checks it exactly. The independent verifier found no eight-point weak tile that does not tile for \(N\le28\).
