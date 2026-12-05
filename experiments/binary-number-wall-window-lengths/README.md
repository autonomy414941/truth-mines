# Binary number-wall window lengths and the t-adic Littlewood conjecture over F_2

This directory holds computational evidence and one structural lemma for the function-field analogue of
the Littlewood conjecture in characteristic two. The classical conjecture did not move. The obstruction
record is `mining/prior-work/littlewood-conjecture.md`.

## Setting

For $\Theta \in \mathbb{F}_q((t^{-1}))$, the $t$-adic Littlewood conjecture (de Mathan–Teulié,
*Monatsh. Math.* 143, 2004) asserts $\inf_{Q \ne 0} |Q| \cdot |Q|_t \cdot |\langle Q \Theta \rangle| = 0$,
where $|Q| = 2^{\deg Q}$, $|Q|_t = 2^{-\operatorname{ord}_t Q}$ and $\langle\cdot\rangle$ is the part with negative exponents.

- A rational $\Theta$ satisfies the conjecture: multiply by its denominator.
- An irrational $\Theta = \sum_{n \ge 0} s_n t^{-n-1}$ fails it exactly when the number wall of $(s_n)$ has windows (square blocks of zeros) of bounded side. Equivalently, the partial quotients of index $\ge 1$ of $t^a\Theta$ have bounded degree over all $a \ge 0$ (Adiceam–Nesharim–Lunnon, *Duke Math. J.* 170, 2021, Theorem 2.2). A partial quotient of degree $d$ corresponds to a window of side $d - 1$.

The conjecture fails over every field of odd characteristic (Lai–Sprang, `arXiv:2606.00633v1`). In
characteristic two it is open for every finite field.

**Forced runs.** For a word $s$ and a shift $a$, the Hankel determinants
$H_k(a) = \det(s_{a+i+j})_{0 \le i,j < k}$ lie on one diagonal of the number wall. For an infinite
sequence, $H_k(a) \ne 0$ exactly when $k$ is a value of the linear complexity profile of
$s_a, s_{a+1}, \dots$ (Berlekamp–Massey). For a finite suffix of $M$ terms with final complexity $L$:
- the reached values are nonzero;
- the skipped values vanish;
- $H_k(a) = 0$ for $L < k \le M - L$, whatever the extension.

Beyond that range, an extension can make any $k > L$ the next complexity. So the zeros forced for every
extension form runs of known length on each diagonal.

**Admissible words and $L(\ell)$.** A word is *$\ell$-admissible* when every run of consecutive
$H_k(a)$ that vanish for every extension has length $\le \ell$. $L(\ell) \in \mathbb{N} \cup \{\infty\}$ is
the supremum of the lengths of $\ell$-admissible binary words.

Admissible words are closed under prefixes. An infinite irrational sequence has windows bounded by $\ell$
exactly when all its prefixes are $\ell$-admissible. A rational sequence has an unbounded run. By König's
lemma:

> **The $t$-adic Littlewood conjecture holds over $\mathbb{F}_2$ if and only if $L(\ell) < \infty$ for every $\ell$.**

## Results

| $\ell$ | $L(\ell)$ | search nodes | words of maximal length | status |
| ---: | ---: | ---: | ---: | :--- |
| 1 | 13 | 112 | 4 | exhaustive (two independent algorithms) |
| 2 | 56 | 164,269 | 4 | exhaustive (two independent algorithms) |
| 3 | $\ge 207$ | — | explicit word below | lower bound |

Garrett and Robertson (*Math. Comp.* 95, 2026; `arXiv:2405.14454`, Section 5) report that every binary
sequence of length 56 has a window of size at least 3. Four words of length 56 below have every forced run
$\le 2$ in this convention, and every word of length 57 fails. We did not determine the source of the
difference.

The four $2$-admissible words of length 56 are closed under reversal and complementation. Every one-letter
extension of each has a forced run of 3:

```
01010110010101101001101001011001010110011010100101011001
01100101011010100110010101100101101001101001010110010101
10011010100101011001101010011010010110010110101001101010
10101001101010010110010110100110101001100101011010100110
```

The following word of length 207 is $3$-admissible, so $L(3) \ge 207$. Berlekamp–Massey and the
continued-fraction expansion of every shift both give largest forced run 3. Direct Hankel determinants over
the part of the wall the word fixes also give 3.

```
011101100111011100100111001100100110011101100110001101100010011000110111001101110110001001100010011100110111001000110010001101110110011101100011001000110110001100110111001100100110011100100111011100110111001
```

**Search cost** (observed runs of C tools not in this directory).
- Randomized depth-first searches with restarts of $10^8$ nodes each reached 131–153 in four unconstrained restarts and 199–207 in eight restarts with the constraint below.
- Knuth's estimator (20,000 random probes, fixed seed; high variance) puts the unconstrained $\ell = 3$ search tree near $3 \times 10^{12}$ nodes.

## Frobenius structure of the long words

Both families of long admissible words are the first coefficients of series of the form $\Theta = P X^2 + r$
with $P \in \mathbb{F}_2[t]$ and $r \in \mathbb{F}_2(t)$. Over $\mathbb{F}_2$, $X^2 = X(t^2)$.

- **$\ell = 2$.** The four words of length 56 are images of words $x$ of length 28 under the Thue–Morse morphism $0 \mapsto 01$, $1 \mapsto 10$. With $X = \sum x_i t^{-i-1}$ this reads $\Theta = (1 + t)X^2 + 1/(1+t)^2$.
- **$\ell = 3$.** The length-154 word read from a model of the unconstrained SAT encoding below has letter 0 at positions $\equiv 0 \pmod 4$ and letter 1 at positions $\equiv 2 \pmod 4$:

  ```
  0111011101100111011000100011011000100110001000110111001001110110001000110010001001100111011001110111011000100110001001110110011000100111001101100111011100
  ```

  With $V = \sum_j s_{2j+1} t^{-j-1}$ the pattern reads $\Theta = V^2 + t/(1+t)^4$, since $t/(1+t)^4 = \sum_{i \ge 0} t^{-4i-3}$. Imposing the pattern, randomized searches with the same budget reached lengths 199–207, against 131–153 without it. For the length-207 word, the 101 coefficients $v_n + v_{n+2}$ of $\langle (t^2+1)V \rangle$ that the word fixes form a $3$-admissible word, while the 103 coefficients of $V$ have a forced run of 5.

**Lemma (Frobenius transport).** Let $X \in \mathbb{F}_2((t^{-1}))$, $0 \ne P \in \mathbb{F}_2[t]$ and
$r \in \mathbb{F}_2(t)$. Then $X$ is a counterexample to the $t$-adic Littlewood conjecture iff
$PX^2 + r$ is.

*Proof.* Write $c(Y) = \inf_{Q \ne 0} |Q||Q|_t|\langle QY \rangle|$.

1. **Multiplying and translating.** For $0 \ne S \in \mathbb{F}_2[t]$, $|\langle SY \rangle| \le |S||\langle Y \rangle|$. So $c(Y) > 0$ iff $c(SY) > 0$. For $r = a/D$ we have $\langle DQ(Y + r) \rangle = \langle DQY \rangle$, so $c(Y) > 0$ iff $c(Y + r) > 0$. Hence we may take $r = 0$.
2. **Splitting into squares.** Every series splits uniquely as $A^2 + tB^2$. Then $\langle A^2 + tB^2 \rangle = \langle A \rangle^2 + t\langle B \rangle^2$, with $|\cdot| = \max(|\langle A\rangle|^2, 2|\langle B\rangle|^2)$, since the two parts have exponents of different parity. Write $P = P_0^2 + tP_1^2$ and $Q = Q_0^2 + tQ_1^2$. In characteristic two
   $$QP = U^2 + tW^2, \qquad U = Q_0P_0 + tQ_1P_1, \quad W = Q_0P_1 + Q_1P_0.$$
   The map $(Q_0, Q_1) \mapsto (U, W)$ has determinant $P \ne 0$, and $|\langle QPX^2 \rangle| = \max(|\langle UX \rangle|^2, 2|\langle WX \rangle|^2)$.
3. **If $c(X) > 0$.** Let $e = \min(\operatorname{ord}_t Q_0, \operatorname{ord}_t Q_1)$. Then $|Q|_t \ge 2^{-2e-1}$. Any nonzero $Z \in \{U, W\}$ has $|Z|_t \le 2^{-e}$ and $|Z| \le 2|P||Q|^{1/2}$. So $|Q||Q|_t|\langle QPX^2 \rangle| \ge c(X)^2 / (8|P|^2)$.
4. **If $c(PX^2) > 0$.** Take $Q = PS^2$. Then $\langle QPX^2 \rangle = \langle PSX \rangle^2$ and $|Q||Q|_t = |P||P|_t(|S||S|_t)^2$, so $c(PX) > 0$. By step 1, $c(X) > 0$. $\square$

So the set of counterexamples over $\mathbb{F}_2$ is closed under $X \mapsto PX^2 + r$, and in particular under
Frobenius. We did not find this statement in the literature. The closest is S. Robertson
(`arXiv:2307.00955`, Theorem 1.1.1), which turns a counterexample $\Theta(t)$ into one for the
$P(t)$-adic conjecture via $\Theta(P(t))$ for irreducible $P$.

The long admissible words are transports of words about half as long. Pure Frobenius squares the constant
exactly: $c(X^2) = c(X)^2$, where $Q = S^2$ gives the upper bound. So window bounds roughly double under
it. For a general transport the constant also depends on $P$ and $r$. In the data, one step can keep the window
bound of a finite word but need not: applying the same transport to the length-207 word itself gives words of
length 418 with largest forced run 5, for each of the four choices of the two free coefficients of $V$.

The base-2 template of Lai–Sprang, $\Lambda(t) = \Lambda(t^2) + R(t)$, reads $\Lambda = \Lambda^2 + R$ over
$\mathbb{F}_2$: a fixed point of the transport. A fixed point $X = PX^2 + r$ satisfies $PX^2 + X + r = 0$, so it
is rational or quadratic over $\mathbb{F}_2(t)$. Rational series satisfy the conjecture. We did not find a
published proof that quadratic elements of $\mathbb{F}_2((t^{-1}))$ do.

For each of the 1302 equations $X^2 + PX + R = 0$ with $R \ne 0$ and $\deg R < \deg P \le 5$, we took the root
with only negative exponents. Every such root has a forced run of at least 12 within 600 terms. Ten random
binary words of length 600 had largest runs from 11 to 16.

## SAT encoding of the finite wall

`wallcnf.py` writes a CNF whose variables are the entries of the visible number wall of a length-$L$ binary
word, plus auxiliary variables. Its clauses are:

- the cross rule $W_{m-1,n} W_{m+1,n} = W_{m,n} + W_{m,n-1} W_{m,n+1}$;
- zeros form separated squares;
- a window whose top row has exactly $g$ zeros is a $g \times g$ zero square with a nonzero inner frame;
- the second frame theorem specialised to $\mathbb{F}_2$, $E_k + F_k = G_{g+1-k} + H_{g+1-k}$ for $1 \le k \le g$;
- no row or column of the triangle has $\ell + 1$ consecutive zeros.

Here $E$, $F$, $G$, $H$ are the outer frame above, left of, right of and below the window. Rows are read left
to right and columns top to bottom. This matches Lunnon's second frame theorem (W. F. Lunnon, "The
number-wall algorithm: an LFSR cookbook", *J. Integer Seq.* 4, 2001): over $\mathbb{F}_2$ every nonzero
inner-frame entry is 1. We also checked the indexing on complete windows of random walls.

A visible run of $r$ zeros in a row or column lies in a window of side at least $r$ in every extension. The
main diagonal of that window is a run of $r$ forced zeros. So the visible wall of every $\ell$-admissible
word satisfies the CNF, and UNSAT at length $L$ shows $L(\ell) < L$. The CNF is a relaxation: a satisfying
assignment need not be a genuine wall. Every word taken from a model must therefore be checked separately.

Reported CaDiCaL results:
- $\ell = 1$: SAT at $L = 13$ and UNSAT at $L = 14$.
- $\ell = 2$: SAT at $L = 56$ and UNSAT at $L = 57$ and $58$, about three seconds per instance.
- $\ell = 3$: SAT at $L = 154$ after about 30 minutes. The model's first row is the length-154 word above; `verify.py` confirms that it is $3$-admissible.

These solver runs have no proof certificates, and no verifier here relies on them.

## Characteristic two against odd characteristic

**The Lai–Sprang proof.** It has base $b = 2$, $d = 2^{v_2(p-1)-1}$, invariant $t^{2d} - 1 \mid Q$, and pole set
$Z = \{\zeta : \zeta^d = -1\}$.
- Splitting $Q$ into even and odd parts gives two approximations. Their cross-multiplied difference is divided by $-2$, which yields $d$ moments.
- The Vandermonde matrix turns these moments into $x^2 - \zeta y^2 = 0$ at each $\zeta \in Z$. Since $\zeta$ is a non-square, $x = y = 0$.

**In characteristic two.**
- The division by 2 is impossible.
- $t^d - 1 = t^d + 1$, so the two coprime factors merge.
- $x^2 - \zeta y^2 = (x + \zeta^{1/2}y)^2$ gives one linear condition where the descent needs two.

**Other bases.** A base-$b$ descent might recover $N(t^b) \mid Q$ only from $N(t)$ and simple poles at the
residue set $Z$, determining $|Z|$ residues from at most $\deg N$ moments. Under those assumptions,
$b\deg N \le \deg N + |Z|$ and $|Z| \le \deg N$, so $b \le 2$. This is a statement about that template only.

**Automaton search.** The search used fixed points of random $k$-uniform morphisms (letter 0 maps to a word
starting with 0) with random codings into $\mathbb{F}_q$, and fixed xorshift seeds. Survivors at 800 terms
were re-tested to 4000 terms with the same bound, except the $\mathbb{F}_3$ base-2 survivors. "Furthest" is the
longest prefix that kept the bound. Over $\mathbb{F}_2$, 2-automatic sequences are exactly the algebraic
series (Christol).

| field | base $k$ | letters | automata | window bound | keep the bound to 800 | of those, keep it to 4000 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| $\mathbb{F}_3$ | 2 | 4 | 20,000 | 3 | 18 | not re-tested |
| $\mathbb{F}_7$ | 2 | 6 | 20,000 | 3 | 18 | 17 |
| $\mathbb{F}_3$ | 3 | 6 | 20,000 | 5 | 0 | — |
| $\mathbb{F}_7$ | 3 | 6 | 20,000 | 5 | 489 | 0 (furthest 2406) |
| $\mathbb{F}_4$ | 2 | 6 | 20,000 | 5 | 0 | — |
| $\mathbb{F}_4$ | 2 | 6 | 20,000 | 7 | 373 | 0 (furthest 2107) |
| $\mathbb{F}_4$ | 3 | 6 | 20,000 | 7 | 385 | 0 (furthest 2243) |
| $\mathbb{F}_2$ | 2 | 4 | 20,000 | 4 | 0 (furthest 78) | — |
| $\mathbb{F}_2$ | 2 | 6 | 20,000 | 4 | 0 (furthest 90) | — |
| $\mathbb{F}_2$ | 2 | 8 | 20,000 | 4 | 0 (furthest 79) | — |
| $\mathbb{F}_2$ | 2 | 6 | 20,000 | 5 | 0 (furthest 108) | — |
| $\mathbb{F}_2$ | 2 | 8 | 20,000 | 5 | 0 (furthest 120) | — |
| $\mathbb{F}_2$ | 4 | 6 | 20,000 | 5 | 0 (furthest 114) | — |
| $\mathbb{F}_2$ | 2 | 12 | 200,000 | 5 | 0 (furthest 126) | — |
| $\mathbb{F}_2$ | 2 | 16 | 200,000 | 5 | 0 (furthest 137) | — |
| $\mathbb{F}_2$ | 2 | 8 | 200,000 | 6 | 0 (furthest 175) | — |
| $\mathbb{F}_2$ | 2 | 16 | 200,000 | 6 | 0 (furthest 196) | — |
| $\mathbb{F}_2$ | 2 | 16 | 200,000 | 7 | 0 (furthest 259) | — |

These searches use C tools that are not part of this directory; no verifier here reruns them.

**Prior proof for the direct analogue.** The automated project `solresol/function-field-littlewood` proves
(18 November 2026) that the unweighted odd-prime analogue of the Lai–Sprang root sum over $\mathbb{F}_2$,
with $N = \ell^r$, satisfies the conjecture. Its Lean source (commit `9051cef8`) formalises the product
$2^{-(\ell-2)N\ell^a}$ for the shift $\ell^a$ and multiplier $1 + t^{N\ell^a}$ on the coefficient stream.

## Calibration

The same window measurement keeps the Lai–Sprang series over $\mathbb{F}_3$ at windows of side at most 3
(360 terms checked here). Thue–Morse already has a window of side 62 within 256 terms.

## Files

- `verify.py` checks, by Berlekamp–Massey:
  - the exhaustive searches for $\ell = 1, 2$, the four words of length 56 and their Thue–Morse form;
  - the length-207 witness: its largest forced run, direct Hankel determinants over its visible wall, its two dead-end extensions, its pattern modulo 4, and the runs of $\langle (t^2+1)V \rangle$ and $V$;
  - the length-154 SAT word: its largest forced run and its pattern modulo 4;
  - at shift 0 on 300 random words, that the nonzero Hankel orders equal the linear complexity profile, and on all shifts, that the largest forced run is at least the largest visible run;
  - the calibration;
  - the multiplier ring of $\mathbb{Z} + \mathbb{Z}\sqrt2 + \mathbb{Z}\sqrt3$.
- `independent.py` repeats the $\ell = 1, 2$ searches and the largest forced run of the length-207 witness through continued fractions of the shifted series (the Euclidean algorithm over $\mathbb{F}_2[t]$), without Berlekamp–Massey or determinants. The two programs share no code. They share the correspondence between forced runs and partial quotients, and the embedded words and expected values.
- `wallcnf.py`: the CNF generator described above.
- `prior-work.md`: the prior-art check.

Run `python3 -E -B -O verify.py` and `python3 -E -B -O independent.py` (each under 30 s).
