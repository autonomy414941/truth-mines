# Universal lower bound for tolerant Tverberg numbers

This directory contains the exact Python companion verifier, unit test suite, and prior-work record for our universal lower bound on tolerant Tverberg numbers $N(d, k, t)$.

## Main theorem

For integers $d \ge 1, k \ge 2, t \ge 0$, let $N(d, k, t)$ be the smallest positive integer $n$ such that every $n$-point set $P \subset \mathbb{R}^d$ admits a $k$-partition $P = P_1 \sqcup \dots \sqcup P_k$ satisfying $\bigcap_{i=1}^k \operatorname{conv}(P_i \setminus Y) \neq \emptyset$ for every $Y \subset P$ with $|Y| \le t$.

For all integers $d \ge 2$, $k \ge 3$, and $t \ge 1$,

$$N(d, k, t) \ge k(t + d + 1) - (d - 2),$$

built inductively from the planar base bound

$$N(2, k, t) \ge k(t + 3).$$

In particular, $N(2, 3, 1) \ge 12$ (narrowing the gap against Soberón–Strausz's upper bound $N(2, 3, 1) \le 13$ to $\{12, 13\}$), $N(3, 3, 1) \ge 14$, $N(2, 4, 1) \ge 16$, and $N(2, 3, 2) \ge 15$.

## Proof structure

1. **Planar parabola face-killing ($(k, t) \neq (3, 1)$):** Place $N = k(t + 3) - 1$ points across $m = 2t + 3$ clusters of size at most $k - 1$ along the parabola $\gamma(x) = (x, x^2)$ (possible whenever $(2t + 3)(k - 1) \ge k(t + 3) - 1$, which holds for every $k \ge 3, t \ge 1$ except $(3, 1)$). Any $k$-partition has a part of size at most $t + 2$; deleting $t$ points leaves either an empty set, a singleton cluster, or a cyclically adjacent pair on $C_m$. Each such face is killed by a quadratic polynomial $g(x)$ vanishing on the face and strictly positive on the remaining clusters, yielding explicit Farkas separating functionals that survive any sufficiently small perturbation into distinct points (in Lean, a small distinct shift along the first coordinate axis yields a `Finset` of distinct points).
2. **Exceptional planar case $(d, k, t) = (2, 3, 1)$ ($N(2, 3, 1) \ge 12$):** On the doubled integer regular-like pentagon plus origin ($11$ multiset points), every one of the $6^5 = 7{,}776$ multiset $3$-partitions (with origin in part $0$) is killed either by empty deletion ($2{,}301$ cases), by vertex/edge face-killing ($5{,}445$ cases), or reduces up to cyclic $\mathbb{Z}_5$-rotation and part swap to a single chord-triple configuration ($30$ cases), each certified by exact integer Farkas weights. In Lean, perturbing the doubled regular pentagon + origin along the first coordinate yields an $11$-point `Finset` witness; independently, the Python verifier certifies an explicit $11$-point strict-general-position integer witness in $[-44, 50]^2$ whose $165$ triples are all non-collinear and whose $28{,}501$ unordered $3$-partitions are eliminated by empty deletion ($5{,}566$ cases), pairwise strict half-plane separation ($22{,}775$ cases), or $3$-way integer Farkas certificates ($160$ cases).
3. **Hyperplane lifting ($d \ge 3$):** Embedding any $(n - 1)$-point witness for $N(d, k, t) \ge n$ in a hyperplane $H = \{x_{d+1} = 0\} \subset \mathbb{R}^{d+1}$ and adding $k - 1$ apex points strictly in $\{x_{d+1} > 0\}$ (the construction used by Asada et al. 2018 for Reay partitions, following de Longueville's dimension induction for ordinary Tverberg partitions) guarantees an apex-free part in every $k$-partition, yielding $N(d + 1, k, t) \ge N(d, k, t) + k - 1$ for distinct finite point sets. Iterating from $N(2, k, t) \ge k(t + 3)$ produces $k(t + 3) + (d - 2)(k - 1) = k(t + d + 1) - (d - 2)$.

## Comparison with prior bounds

| $(d, k, t)$ | Soberón (2015) | Bereg–Haghpanah (2020) | Mulzer–Stein (2014) + lifting | **This work** | Soberón–Strausz (2012) upper |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $(2, 3, 1)$ | 9 | 10 | 10 | **12** | 13 |
| $(3, 3, 1)$ | 9 | — | 12 | **14** | 17 |
| $(2, 4, 1)$ | 12 | 13 | 14 | **16** | 19 |
| $(2, 3, 2)$ | 12 | 13 | 13 | **15** | 19 |
| General $(d \ge 2, k \ge 3, t \ge 1)$ | $k(t + \lfloor d/2 \rfloor + 1)$ | $k(t+2) + \min(t, \lfloor k/2 \rfloor)$ ($d=2$) | $k(t + d + 1) - d$ | **$k(t + d + 1) - (d - 2)$** | $(k-1)(t+1)(d+1)+1$ |

For every $d \ge 2, k \ge 3, t \ge 1$, our bound exceeds Mulzer–Stein + hyperplane lifting by a uniform $+2$, exceeds Soberón (2015) strictly, and exceeds Bereg–Haghpanah (2020) strictly in the plane.

## Files

- `verify_tolerant_tverberg.py` — Pure exact-integer / `Fraction` verifier (zero floats, zero `assert` statements) certifying the doubled pentagon + origin multiset ($7{,}776$ partitions), the $11$-point strict-GP planar witness ($28{,}501$ partitions), finite comparison checks over $5{,}175$ $(d, k, t)$ triples ($2 \le d \le 10, 3 \le k \le 25, 1 \le t \le 25$) and $24$ parabola face-killing certificates, plus $715$-quadruple strict $3\mathrm{D}$ general position checks and $20$ sample lifted $3\mathrm{D}$ Farkas certificates (the universal all-$(d, k, t)$ inequalities and full hyperplane-lifting proof of $N(3, 3, 1) \ge 14$ live in `TruthMines/TolerantTverberg/`).
- `test_verify_tolerant_tverberg.py` — `unittest` suite covering all verification routines plus positive and negative controls (collinear/coplanar failures, invalid Farkas weights, a $12$-point strict-GP $1$-tolerant set, invalid domains, and CLI exit code).
- `prior-work.md` — Unedited `tools/check_prior_art.py` report across all $8$ venues together with manual literature notes.

## Running the verifier and tests

Run from the repository root:

```bash
python3 -B experiments/tolerant-tverberg/verify_tolerant_tverberg.py
python3 -B -m unittest discover -s experiments/tolerant-tverberg -v
python3 -O -B -m unittest discover -s experiments/tolerant-tverberg -v
python3 -B tools/check_records.py
```
