# Which three-variable equations need more than four colours?

A homogeneous linear equation is *$k$-regular* if every $k$-colouring of the
positive integers has a monochromatic solution, and *regular* if it is
$k$-regular for every $k$. By Rado's theorem, $ax+by=cz$ with positive integers
$a,b,c$ is regular exactly when $a=c$, $b=c$ or $a+b=c$.

Fox and Kleitman proved that 24 colours always suffice for a non-regular
equation in three variables. [TruthMines/RadoBoundedness](../../TruthMines/RadoBoundedness/README.md)
lowers 24 to 12. From below, the equation $x+2y=5z$ is 3-regular, so some
equation needs 4 colours. Whether any non-regular equation in three variables
is 4-regular is open: Chang, De Loera and Wesley ([arXiv:2210.03262][cdw],
2022) write that no example is known. They show that no non-regular equation
with $1\le a,b,c\le 5$ is 4-regular.

This folder extends that range and lists the equations that resist.

## Result

Take all equations $ax+by=cz$ with $1\le a\le b\le 20$, $1\le c\le 20$,
$\gcd(a,b,c)=1$ that are not regular. There are 3,181.

- For 3,153 of them, [certificates.jsonl](certificates.jsonl) gives a
  4-colouring of the positive integers with no monochromatic solution. So none
  of them is 4-regular.
- **No non-regular equation with coefficients at most 8 is 4-regular** (187
  equations). With coefficients at most 10, the only equation without a
  certificate is $7x+8y=9z$.
- 28 equations have no certificate. The six with coefficients at most 12 are
  $7x+8y=9z$, $x+7y=11z$, $x+8y=11z$, $3x+6y=11z$, $7x+11y=8z$ and
  $4x+12y=7z$. They are the candidates for a 4-regular equation, and equally
  for a colouring of a kind not tried here.

Lean checks the result for coefficients at most 8:
`avoidsColoring_four_of_coeff_le_eight` in
[TruthMines/RadoBoundedness/FourColours](../../TruthMines/RadoBoundedness/FourColours/Main.lean)
(see [Lean proof](#lean-proof)). For larger coefficients the certificates are
checked only by the two programs below, which were written separately from the
search.

## Certificates

Each line of `certificates.jsonl` holds an equation `abc`, one class system
and a colour for each class, or `null` when the equation is open.

- `["p", p, m, k]`: the class of $n$ is $(v_p(n) \bmod m,\ n/p^{v_p(n)} \bmod p^k)$.
  Most certificates are of this kind (3,063).
- `["r", num, den, 1, M]`: the class of $n$ is $\lfloor\log_R n\rfloor \bmod M$
  with $R=\mathit{num}/\mathit{den}$ (90 certificates).

Why a check of finitely many cases proves a colouring valid for all positive
integers:

- **$p$-adic classes** ([verify_padic.py](verify_padic.py)). A solution in
  positive integers is a solution in non-zero $p$-adic integers. Among the three
  terms $ax$, $by$, $cz$ the least $p$-adic valuation occurs at least twice. The
  program lists every triple of classes that such a solution can have: the
  least valuation runs over one period modulo $m$, and the third term lies $d$
  above it for $d=1,\dots,k+m-1$; from $d=k$ on every unit class occurs for
  the same pairs of units and the valuation class repeats with period $m$, so
  $d=k,\dots,k+m-1$ stands for every $d\ge k$. No listed triple may be
  monochromatic.
- **Logarithmic classes** ([verify_log.py](verify_log.py)). If $x$ and $y$ lie
  in cells $i$ and $i+D$, then $z$ lies in cell $i+L$ or $i+L+1$ with
  $L=\lfloor\log_R((a+bR^D)/c)\rfloor$, computed in exact rational arithmetic.
  For large $|D|$ the value of $L$ is $D+\lfloor\log_R(b/c)\rfloor$ or
  $\lfloor\log_R(a/c)\rfloor$, from a bound the program computes, so one
  period of $D$ covers each tail.

Both programs also test each colouring by brute force on all solutions up to a
bound.

```sh
python3 -B experiments/rado-three-variable-lower/check.py 400
```

The command takes under a minute. A checker raises an error on a class system
or colour table that is not well formed, and `test_checkers.py` exercises both
checkers on a valid and on a spoiled colouring. It prints the number of certificates of
each kind, the number of failures, and the open equations for each bound on the
coefficients. A run with bound 1,500 passed for every certificate.

The search that produced the certificates is in [search/](search). It first
applies the published lemmas (`filter.py`, `filter2.py`), then lets a SAT
solver colour the classes of a class system (`classcol.py`, `search.py`). The
wider searches run on the open equations are `rfine.py` (logarithmic classes
with up to 48 cells), `qsys.py` and `qsys2.py` (digit classes in a composite
base), and `jointqr.py` and `jointpl.py` (pairs of systems). The search
programs need the `python-sat` package; the checkers need nothing beyond
Python.
Colourings that settle equations the published lemmas of [arXiv:2210.03262][cdw]
do not cover:

- Rado's colouring by the last non-zero digit in base 5;
- cosets of the fourth powers modulo 13, for example for $x+7y=2z$;
- logarithmic colourings with a fitted base, for example $R=41/20$ and four
  cells for $x+8y=3z$;
- tables on the classes $(v_2 \bmod 4,\ \text{unit} \bmod 4)$.

## Lean proof

For the 187 equations with coefficients at most 8, `gen_lean.py` writes
`TruthMines/RadoBoundedness/FourColours/Certificates.lean` from
`certificates.jsonl`:

```sh
python3 -B experiments/rado-three-variable-lower/gen_lean.py
```

Each of the 183 $p$-adic certificates becomes one theorem. Its proof applies
the soundness theorem of `PadicClass.lean` to the colour table, and Lean's
kernel evaluates the test on the table. The Lean test is not `verify_padic.py`:
it lists two unit parts modulo $p^k$ and computes the third. The generator
runs the Lean test in Python on every table before it writes the file.

The four equations with logarithmic certificates, $3x+6y=z$, $7x+8y=z$,
$x+8y=3z$ and $x+2y=6z$, are proved by hand in `LogClass.lean`. The Lean proofs
use integer bases in place of the bases in `certificates.jsonl`: $R=3$ and
$R=7$ with three cells for the first two, and $R=2$ with four cells for the
other two.

## The open equations

For the 28 open equations the search found no colouring among: classes at one
prime, units modulo every prime up to 241, logarithmic classes with up to 48
cells, digit classes in composite bases, and pairs of such systems. A SAT
solver still colours an initial segment with four colours for each of them
([search/sweep.py](search/sweep.py): at least $\{1,\dots,400\}$ for every
equation with coefficients at most 12, and $\{1,\dots,1600\}$ for 623 of the 655).

The equation $2x+7y=14z$ shows how far a segment can go. Its solutions are
$(x,y,z)=(7s,2t,s+t)$. Give a multiple of 7 the colour $v_7(n)\in\{1,2,3,4\}$
and every other $n$ a colour in $\{2,3,4\}$ according to $n \bmod 7$ up to
sign. This colours $\{1,\dots,16806\}$ with no monochromatic solution
([check_2_7_14.py](check_2_7_14.py) tests all solutions). At $7^5=16807$ a
fifth level appears and this pattern stops. Whether some 4-colouring exists
beyond that point is not known.

### A SAT campaign on four of them

A second search looked at $7x+8y=9z$, $x+7y=11z$, $3x+6y=11z$ and $x+8y=11z$
with a SAT solver. It did not decide whether any of them is 4-regular. Its
numbers were computed once and have not been rechecked by a second program,
except where a DRAT proof is mentioned.

| Equation | $R_2$ | $R_3$ | Largest $N$ with a 4-colouring of $\{1,\dots,N\}$ found | Where colourings by $p$-adic classes stop |
| :--- | ---: | ---: | ---: | :--- |
| $7x+8y=9z$ | 36 | 196 | 1407 | 1408 $=2^7\cdot 11$ |
| $x+7y=11z$ | 16 | 143 | 1209 | 1210 $=10\cdot 11^2$ |
| $3x+6y=11z$ | 16 | 110 | 2661 | 2662 $=2\cdot 11^3$ |
| $x+8y=11z$ | 26 | 180 | 1088 | 1089 $=9\cdot 11^2$ |

- The four values of $R_3$ come with DRAT proofs checked by drat-trim; the same
  pipeline reproduces the Schur number $S(4)=44$.
- Each 4-colouring in the fourth column is constant on $p$-adic classes and was
  checked on all solutions.
- At the value in the last column no 4-colouring that is constant on those
  classes exists, and the same holds for several weaker restrictions, with
  DRAT proofs for eight of them. For $3x+6y=11z$ and $N=2662$, for example,
  there is no 4-colouring in which only the multiples of 3 above 2000 are
  required to be constant on the classes $(v_{11},\ \text{unit} \bmod 11)$.
- Without any restriction the solver gave no answer at these values of $N$ nor
  at values up to three times larger, after up to $10^7$ conflicts per run.

So the question for these equations is whether a 4-colouring of another kind
exists just beyond the point where the class colourings stop.

### Cube-and-conquer on $3x+6y=11z$

A run started on 2026-12-01 tries to decide whether $\{1,\dots,2662\}$ has a
4-colouring without a monochromatic solution of $3x+6y=11z$. If it has none,
the equation is 4-regular. The programs and the way to check a finished run
are in [cnc/](cnc/README.md).

Random probes into the splitting tree ([cnc/est.py](cnc/est.py)) chose the
target. For $x+8y=11z$ and $N=1089$ the probes put the tree at about $10^{17}$
leaves, out of reach. For $3x+6y=11z$ and $N=2662$ the 41 probes at depths 8
to 20 that the solver finished all ended without a colouring, and they put the
cost between 200 and 15,000 CPU hours. $N=3993$ was not easier. The run stops
at the first colouring, or at 1,500 CPU hours.

The first version of the run gave each cube 500,000 conflicts and split it
when the limit was reached. That turned out to be the wrong trade: the cubes
of depth 8 that reached the limit are refuted directly in about 1.3 million
conflicts (two were measured, 256 seconds each), while the trees below them
cost hours. Since 14:21 UTC on 2026-12-01 the run keeps the closed cubes of
depth 8, solves the others directly with a limit of 20 million conflicts, and
splits only above that. At the change, half of the tree was closed, every
closed cube without a colouring, after 89 CPU hours.

## Prior work

The search report is in [prior-work.md](prior-work.md). We found no statement
of these results. The repositories it lists compute Rado numbers of regular
equations.

[cdw]: https://arxiv.org/abs/2210.03262
