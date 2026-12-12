# Which three-variable equations need more than four colours?

A homogeneous linear equation is *$k$-regular* if every $k$-colouring of the
positive integers has a monochromatic solution, and *regular* if it is
$k$-regular for every $k$. By Rado's theorem, $ax+by=cz$ with positive integers
$a,b,c$ is regular exactly when $a=c$, $b=c$ or $a+b=c$.

Fox and Kleitman proved that 24 colours always suffice for a non-regular
equation in three variables. [TruthMines/RadoBoundedness](../../TruthMines/RadoBoundedness/README.md)
lowers 24 to 12. From below, the equation $x+2y=5z$ is 3-regular, so some
equation needs 4 colours. Chang, De Loera and Wesley ([arXiv:2210.03262][cdw],
2022) write that no non-regular equation in three variables is known to be
4-regular, and they show that none with $1\le a,b,c\le 5$ is.

This folder gives a non-regular 4-regular equation, **$x+14y=2z$**, whose
proof is checked in the Lean kernel, so the number of colours that suffices
for every non-regular equation in three variables lies between 5 and 12. It
also gives a computer proof that **$3x+6y=11z$** is 4-regular and so needs
exactly five colours. The proof checker that accepted that proof is unsound,
so this second claim is
[unverified but not refuted](#provenance-flaw-in-the-leaf-certification).
The folder also extends the range of equations known not to be 4-regular and
lists the ones that are undecided.

## Result

### One equation that needs five colours, pending re-certification

- Every 4-colouring of $\{1,\dots,2662\}$ has a monochromatic solution of
  $3x+6y=11z$. This is a computer proof: a cube-and-conquer run whose case
  split is checked by a separate program and whose 4,243 cases each have an
  LRAT proof accepted by a proof checker. The
  [section below](#cube-and-conquer-on-3x6y11z) says what was checked and by
  what. That checker, `lrat-check` from drat-trim, is unsound and the proofs
  were not kept, so this claim is unverified
  ([provenance flaw](#provenance-flaw-in-the-leaf-certification)).
- $\{1,\dots,2661\}$ has a 4-colouring without one
  ([cnc/3-6-11-2662/colouring_2661.txt](cnc/3-6-11-2662/colouring_2661.txt);
  `cnc/check_colouring.py` tests all 643,721 solutions). So the 4-colour Rado
  number of this equation is at least 2662, and exactly 2662 if the first
  claim holds.
- The positive integers have a 5-colouring without one: colour $n$ by the last
  non-zero digit in base 11, up to sign. Lean proves this as
  `minColours ![3, 6, -11] ≤ 5` in
  [TruthMines/RadoBoundedness/FiveColours](../../TruthMines/RadoBoundedness/FiveColours/ThreeSixEleven.lean).

The lower bound is not proved in Lean. It rests on the programs and checkers
named in the section below, one of which, `lrat-check`, is unsound. The lower
bound 5 for all non-regular equations does not depend on it: it follows from
$x+14y=2z$, whose proof the Lean kernel checks.

### A second 4-regular equation

Every four-colouring of the positive integers contains a monochromatic
solution to $x+14y=2z$. A single LRAT certificate refutes four colours on
145 vertices for an augmented equation. Golowich’s colour-focusing lemma
transfers this result to positive solutions. Lean reconstructs the clauses from
the certificate and checks the transfer.
[Lean theorem](../../TruthMines/RadoBoundedness/FourteenLower/Bound.lean)

The same finite support admits
a five-colouring. The existence of a five-colouring of all positive integers
avoiding this equation remains open here.
[Proof, certificate and reproduction commands](one-fourteen-two/README.md)

### Equations that are not 4-regular

Take all equations $ax+by=cz$ with $1\le a\le b\le 20$, $1\le c\le 20$,
$\gcd(a,b,c)=1$ that are not regular. There are 3,181.

- For 3,153 of them, [certificates.jsonl](certificates.jsonl) gives a
  4-colouring of the positive integers with no monochromatic solution. So none
  of them is 4-regular.
- **No non-regular equation with coefficients at most 8 is 4-regular** (187
  equations). With coefficients at most 10, the only equation without a
  certificate is $7x+8y=9z$.
- 28 equations have no avoidance certificate. Two of them, $3x+6y=11z$ and
  $x+14y=2z$, are 4-regular. The other 26 are undecided: each may be 4-regular, or have a colouring of a
  kind not tried here. The five with coefficients at most 12 are $7x+8y=9z$,
  $x+7y=11z$, $x+8y=11z$, $7x+11y=8z$ and $4x+12y=7z$.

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

With no arguments, `verify_padic.py` and `search/check_cert.py` read all
entries of `certificates.jsonl` and test positive solutions up to 32 as a
cross-check. Their exhaustive class tests are independent of this bound.
`verify_log.py` checks the logarithmic entries in the same file.
To increase the bound for the combined checker, run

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

## The equations without a certificate

For the 28 equations without a certificate the search found no colouring among:
classes at one prime, units modulo every prime up to 241, logarithmic classes
with up to 48 cells, digit classes in composite bases, and pairs of such
systems. For $3x+6y=11z$ and $x+14y=2z$ no four-colouring exists
on all positive integers. The other 26 are open. A SAT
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
with a SAT solver. It did not decide whether any of them is 4-regular; the
run in the next section later decided $3x+6y=11z$. Its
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

**Claim.** $\{1,\dots,2662\}$ has no 4-colouring without a monochromatic
solution of $3x+6y=11z$ (solutions use positive integers that need not be
distinct).

**How it is proved.** The programs are in [cnc/](cnc/README.md) and the result
files in [cnc/3-6-11-2662/](cnc/3-6-11-2662/README.md).

1. *The formula.* `gen.py` and `cnf.py` write a CNF with a variable for
   "number $n$ has colour $k$", a clause for each number, and a clause for each
   of the 644,204 solutions and each colour. Four numbers get clauses that name
   the colours in order of first appearance; `cnf.py` gives the argument that
   this loses no colouring. A second writer, `cnf2.py`, produces the same file
   byte for byte from the definition.
2. *The case split.* `cnc.py` splits on the colour of one number at a time.
   The finished tree has 2,760 split nodes and 4,243 leaves, all at depth 8.
3. *The cover.* `treecheck.c`, which shares no code with the search, checks
   with its own unit propagation that at every split node each colour that was
   not kept is refuted, so the leaves cover every colouring. It prints
   `TREE COVERS`.
4. *The leaves.* For each leaf `certify.py` lets CaDiCaL 3.1.0 solve the
   formula with the leaf's assignments and stream an LRAT proof to
   `lrat-check` from drat-trim. `lrat-check` accepted all 4,243 leaves
   (`cert_summary.py`), but it is unsound; see the
   [provenance flaw](#provenance-flaw-in-the-leaf-certification). Summed over the workers, the solver and checker runs took
   221 hours.

**What this rests on.** The correctness of the two CNF writers, of
`treecheck.c`, and of `lrat-check`; the solver is not trusted, because every
answer comes with a checked proof. The proofs themselves are not kept (they
are streamed to the checker), so a re-check reruns `certify.py`. Nothing in
this chain is verified in Lean.

**Numbers.** The search took 266 processor hours: 89 for a first version that
split cubes after 500,000 conflicts, and 177 after the cubes of depth 8 were
solved directly with a limit of 20 million conflicts. The hardest leaf needed
2.7 million conflicts. Random probes into the tree
([cnc/est.py](cnc/est.py)) had chosen the target: for $x+8y=11z$ and $N=1089$
they put the tree at about $10^{17}$ leaves, out of reach, and for
$3x+6y=11z$ and $N=2662$ between 200 and 15,000 processor hours.

**Why 2662.** Colourings that are constant on the classes
$(v_{11}(n),\ n/11^{v_{11}(n)} \bmod 11)$ exist up to $2661$ and stop at
$2662=2\cdot 11^3$, where a fourth power of 11 would be needed.

### Provenance flaw in the leaf certification

Every leaf verdict in step 4 came from `lrat-check` in drat-trim. That checker
can print `VERIFIED` for an LRAT proof whose hints never reach a conflict
([drat-trim issue 42](https://github.com/marijnheule/drat-trim/issues/42), a
regression of issue 31, open since 29 September 2026), and `certify.py`
accepts a leaf on that line and a zero exit status. The proofs were streamed
to the checker and not kept. The 4,243 verdicts therefore do not certify the
claim, and `tools/check_submission.py` now rejects `lrat-check`.

This is a flaw in the verification, not a counterexample. No 4-colouring of
$\{1,\dots,2662\}$ without a monochromatic solution is known. The claim stays
unverified until every leaf is proved again and checked by a sound checker,
such as `cake_lpr` or a Lean kernel replay. Because no proof was kept, that
needs a new solver run. The other parts of the evidence do not use
`lrat-check`: the two CNF writers, the cover check by `treecheck.c`, the
four-colouring of $\{1,\dots,2661\}$, and the Lean bound
`minColours ![3, 6, -11] ≤ 5`. The frontier ledger
(`frontier/evidence.jsonl`) records the flaw against the claim and against
the uniform lower bound derived from it.

## Prior work

The search report is in [prior-work.md](prior-work.md). We found no statement
of these results. The repositories it lists compute Rado numbers of regular
equations.

[cdw]: https://arxiv.org/abs/2210.03262
