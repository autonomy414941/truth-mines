# The modular analogue of Rado's boundedness conjecture, three variables

Fox and Kleitman asked ([On Rado's boundedness conjecture](https://doi.org/10.1016/j.jcta.2005.07.004),
Conjecture 5) whether there is a function $f$ such that, for every prime $p$ and all integers
$a_1,\dots,a_k$ of which no non-empty subset sums to $0$ modulo $p$, the non-zero residues modulo $p$
have an $f(k)$-colouring without a monochromatic solution of $a_1x_1+\dots+a_kx_k\equiv 0$. The
collection states it as `Green21.green_21.variants.fox_kleitman_modular` and says that it seems to be
open even for $k=3$, and that Green suspects the answer is negative.

This directory has an explicit form of a known bound, two limits on that method, and exact data for $k=3$.

## An upper bound for every prime

[An explicit colouring with logarithmically many colours](LOG-BOUND.md): at most
$512\,(1+\lceil\log_2(p/4)\rceil)$ colours for three variables, with a short proof and a program that
builds the colouring. A bound of this order was already proved in Lean by the outside reduction of
29 November; the explicit colouring and two reasons why colourings of this kind cannot be bounded
are what the file adds. Whether a number independent of $p$ suffices is the open question.

## Least number of colours for small primes

For a prime $p$ and an admissible triple, let $\chi$ be the least number of colours. Dividing by $a_1$
and permuting the variables leaves $\chi$ unchanged, so [chi.py](chi.py) takes one triple $(1,b,c)$
from each class and finds $\chi$ with a SAT solver: it reports the first $K$ that has a colouring, after
every smaller $K$ was refuted.

| $p$ | Classes of triples | Largest $\chi$ | Classes that need it |
| ---: | ---: | ---: | ---: |
| 5 | 2 | 4 | 1 |
| 7 | 5 | 6 | 1 |
| 11 | 15 | 5 | 11 |
| 13 | 22 | 6 | 5 |
| 17 | 40 | 6 | 19 |
| 19 | 51 | 6 | 22 |
| 23 | 77 | 6 | 56 |
| 29 | 126 | 7 | 5 |
| 31 | 145 | 7 | 4 |

For $p=5$ and $p=7$ the largest value is $p-1$: every two residues need different colours. At $p=37$
ten triples need 7 colours; the sweep was stopped there.

```sh
python3 experiments/rado-modular-analogue/chi.py 29
```

It needs `python-sat`. The refutations are the solver's answers; no proof file is written.

## Larger primes

[band.py](band.py) brackets $\chi$ for random triples with a conflict limit, and [slsmod.c](slsmod.c)
looks for colourings by local search. Neither settles a value beyond $p=37$, and the
[working notes](NOTES.md) explain why sizes like these cannot show how $\chi$ behaves for large $p$.

## Prior work

The [prior-work report](prior-work.md) lists two merged partial results on this statement in
`lefttosolve2/open-math-agents` (28 and 29 November 2026): the cases $k=1$ and $k=2$, a bound when
some multiple of the coefficients has small absolute residues, and large solution-free sets. Neither
settles $k=3$.
