# Percolation triangle condition in $d=10$: where the NoBLE bootstrap fails

Fitzner and van der Hofstad proved the triangle condition, and with it mean-field critical behaviour, for
nearest-neighbour bond percolation on $\mathbb Z^d$ for every $d\ge 11$
([arXiv:1506.07977](https://arxiv.org/abs/1506.07977), Electron. J. Probab. 22 (2017), doi:10.1214/17-EJP56), with the
non-backtracking lace expansion (NoBLE) of [arXiv:1506.07969](https://arxiv.org/abs/1506.07969) and a
computer-assisted bootstrap in Mathematica notebooks. They write (1506.07977, Section 2.7) that the method no
longer works in $d=10$ because the improvement of the bootstrap function $f_3$ fails.

This directory runs their notebooks in the open-source interpreter Mathics3, reproduces the $d=11$
computation, and measures how far $d=10$ is from closing. The run found errors in the published notebooks:
after correcting them the published $d=11$ constants no longer close, but constants at most 6.3% larger do.
They still close when four matrix entries that reuse a bound of the wrong kind (one of them provably too
small; not corrected here) are tripled. For $d=10$ the result is negative. If the bounds of the corrected
notebooks grow with the assumed bounds, no choice of constants closes $d=10$ with them; we did not prove that
they do, but a finite-difference test found no violation at any point where we ran it. Counting longer walks explicitly gains little, and in a sensitivity test $d=10$ closes only when every bound
on a NoBLE coefficient is scaled by about 0.5, while $d=11$ still closes with those bounds scaled by 1.2.

## The bootstrap

The NoBLE analysis bounds three functions of $p\in[p_I,p_c)$, $p_I=1/(2d-1)$:
$f_1(p)=\max\{(2d-1)\bar\mu_p,\ c_\mu(2d-1)\mu_p\}$ with two quantities $\bar\mu_p,\mu_p$ of the expansion;
$f_2(p)$, the supremum over $k$ of $|\hat\tau_p(k)|$ divided by the critical non-backtracking walk two-point
function; and $f_3(p)$, the maximum over six pairs $(n,l,S)$ of a weighted
diagram $\sup_{x\in S}\sum_y\|y\|_2^2\tau_p(y)(\tau_p^{\star n}\star D^{\star l})(x-y)$ divided by a constant
$c_{n,l,S}$. The notebook assumes $f_1\le\Gamma_1$, $f_2\le\Gamma_2$, $f_3\le\Gamma_3=1$, bounds the
lace-expansion coefficients by diagrams, feeds those bounds into the general analysis, and concludes new bounds
on $f_1,f_2,f_3$ and $\bar\mu_p/\mu_p$. The bootstrap closes when every concluded bound is below the assumed one,
the bound on $\bar\mu_p/\mu_p$ is below $c_\mu$, and three technical conditions hold. Below, *ratio* means concluded divided by
assumed; the bootstrap needs every ratio below 1.

## Results

All numbers come from the logs in [results/](results/); `run_all.sh` starts every run. Runs named *notebook*
use Percolation.nb as published, runs named *corrected* use it with the corrections listed under "Findings
about the notebooks". The runs do not control rounding, so they reproduce the computation and do not re-prove
it. The double-precision error of the SRW tables (under "Running the notebooks in Mathics3") is three orders of
magnitude below an error in the tabulated data whose whole effect on the ratios is at most $1.6\times10^{-5}$.

### $d=11$

With the constants of the paper ($\Gamma_1=1.01306$, $\Gamma_2=1.07513$, $c_\mu=1.0029684$,
$c=(0.008714,0.0661,0.108,0.05352,0.0404,0.022)$) one pass of the published notebook concludes
$f_1\le1.01306$, $f_2\le1.07512$, $f_3\le0.999971$; the ratios for $(f_1,f_2,f_3,\bar\mu_p/\mu_p)$ are
$(0.999999, 0.999994, 0.999971, 0.999998)$ and the six ratios of $f_3$ lie between 0.9975 and 0.99997
([results/search-d11-notebook.log](results/search-d11-notebook.log)). The concluded bounds lie just below the
paper's constants.

The corrected notebook does not close with these constants: the ratios are $(1.00011, 1.00115, 1.01838,
0.999998)$; the part of $f_3$ with constant $c_{0,0,\mathbb Z^d\setminus\{0\}}$ exceeds it by 1.8%. The search
`mathics/bootstrap_search.m` sets each assumed bound to the concluded one times $1+10^{-3}$ and repeats. It stops
with success at the first pass in which every ratio is below 1 and the technical conditions hold, as failed
when the bound on $f_2$ on $(p_I,p_c)$ is not a positive number or $\Gamma_2$ exceeds 5, and otherwise after 30
passes; it does not test the convergence of the series, which we report separately. From the paper's constants
it closes in the seventh pass, at $\Gamma_1=1.01555$,
$\Gamma_2=1.08007$, $c_\mu=1.004$, $c=(0.008868,0.07027,0.10962,0.05449,0.04110,0.02237)$: every ratio lies
between 0.99900 and 0.99979, the technical conditions hold, and the spectral radii of the matrices whose
series bound the coefficients are at most 0.08
([results/search-d11-corrected.log](results/search-d11-corrected.log)). The corrections therefore do not
overturn the $d=11$ result: it closes with $c_{0,0,\mathbb Z^d\setminus\{0\}}$ 6.31% larger and the other
constants at most 1.82% larger. This is not a verification of the proof. Four blocks of a matrix that bounds
the lace-expansion series keep the notebook's bounds, which are of the wrong kind and in one case provably too
small (finding 10); the search still closes with those blocks tripled. The runs also do not control rounding.

### $d=10$ with the $d=11$ constants

One pass of the corrected notebook with the constants of the paper concludes $f_1\le1.0216$, $f_2\le1.1284$
and $f_3\le2.588$ on $(p_I,p_c)$; at $p_I$ alone it gives $f_2(p_I)\le1.0900$, already above
$\Gamma_2=1.07513$. The ratios are $(1.0085, 1.0495, 2.588, 1.0008)$, and each of the six parts of $f_3$ is
between 1.96 and 2.59 times its constant ([results/search-d10-corrected.log](results/search-d10-corrected.log);
the published notebook gives $(1.0081, 1.0464, 2.581, 1.0008)$,
[results/search-d10-notebook.log](results/search-d10-notebook.log)). The technical conditions hold. $f_3$ is
the obstruction, as the paper says, and it fails by a factor of about 2.6, not by a few per cent.

### Searching for constants in $d=10$

Setting each assumed bound to the concluded one times $1+10^{-3}$, starting from the $d=11$ constants, makes
things worse: the $f_3$ ratio goes 2.59, 2.54, 6.77, 610, and in the fourth pass the technical conditions on
$(p_I,p_c)$ fail ([results/search-d10-corrected.log](results/search-d10-corrected.log)). On a grid over
$\Gamma_2\in\{1.06,1.09,1.12,1.15,1.20,1.30\}$ and the six $f_3$ constants equal to $t\in\{0.5,0.75,1,1.25,1.5,2,3\}$
times the parts concluded in the first pass, with $\Gamma_1$ and $c_\mu$ set by two inner passes to their
concluded values times $1+10^{-5}$, the smallest $f_3$ ratio is

| $\Gamma_2$ | 1.06 | 1.09 | 1.12 | 1.15 | 1.20 | 1.30 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| smallest $f_3$ ratio (at $t$) | 2.11 (1) | 2.34 (1) | 2.62 (1) | 2.96 (1) | 3.75 (0.75) | 6.82 (0.5) |
| $f_2$ ratio there | 1.16 | 1.14 | 1.13 | 1.12 | 1.06 | 1.01 |

([results/grid-d10-gamma2-*.log](results/)). At the overall minimum all six parts of $f_3$ fail, by factors
between 1.72 and 2.11.

### No choice of constants closes $d=10$ if the bounds grow with the assumed bounds

The assumed bounds enter the notebook in nine numbers. $f_1=\max\{(2d-1)\bar\mu_p, c_\mu(2d-1)\mu_p\}\le\Gamma_1$ is used
as $p\le P/(2d-1)$ (the notebook's `z[o]`, which also bounds $\bar\mu_p$) and $(2d-1)\mu_p\le U$, with $P=\Gamma_1$
and $U=\Gamma_1/c_\mu$; these are the only places where $\Gamma_1$ and $c_\mu$ appear. With $\Gamma_2$ and the six
constants $c$ of $f_3$ this gives $x=(P,U,\Gamma_2,c)$. One pass of the corrected notebook concludes
$F(x)=(P',U',\Gamma_2',c')$, each the larger of the values at $p_I$ and on $(p_I,p_c)$, and constants that close
the bootstrap give an $x$ with $F(x)<x$ in every component and the analysis valid. (In the original variables the
concluded bounds are not monotone: a larger $c_\mu$ sharpens the assumed bound on $\mu_p$ and lowers the bound on
$f_2$. In $(P,U)$ this effect is gone.)

Every closing $x$ lies above $x^{(0)}=(1, U_0, 1/2, c^{(I)})$: $P\ge(2d-1)p_I=1$, since $P/(2d-1)$ bounds $p\ge p_I$;
$U_0$ (0.9964 in $d=10$) is the notebook's own lower bound on $(2d-1)\mu_{p_I}$ (`mumin[i]`); $\Gamma_2\ge f_2(p_I)$, and
$f_2(p_I)\ge\frac{2d-1}{2d-2}(1-\tau_{p_I}(e_1))\ge\frac{2d-1}{2d-2}(1-p_I)\bigl(1-(1-(1-p_I)^{2d-1})^2\bigr)=0.588$ (average
$[1-\hat D(k)]\hat\tau(k)$ over $k$; a connection from 0 to $e_1$ that avoids the bond between them needs another
open bond at each end); and $c^{(I)}$, the notebook's bounds on the six parts of $f_3$ at $p_I$ (`boundF3[j, i]`),
are computed from $p_I$ without the assumed bounds and must lie below $c$.
Suppose that $F$ is nondecreasing on the region where the analysis is valid, and that the quantities whose
positivity makes it valid (the technical conditions, the denominators, one minus the spectral radius of the
matrices $B$ and $\bar B$ whose geometric series bound the lace-expansion coefficients) are nonincreasing.
Then a closing $x$ lies above every iterate $x^{(k+1)}=F(x^{(k)})$ that follows a valid iterate.
`mathics/from_below.m` runs this iteration, and at each valid iterate also raises each of the nine
coordinates by 1% and compares the outputs and margins
([results/from-below-d10.log](results/from-below-d10.log)):

| iterate | $P$ | $U$ | $\Gamma_2$ | $c_3$ (the largest constant) | spectral radius of $B$ on $(p_I,p_c)$ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $x^{(0)}$ | 1 | 0.9964 | 0.5 | 0.0905 | 0.033 |
| $x^{(1)}$ | 1.0175 | 1.0138 | 1.0891 | 0.1114 | 0.123 |
| $x^{(2)}$ | 1.0230 | 1.0191 | 1.1409 | 0.2562 | 0.142 |
| $x^{(3)}$ | 1.0261 | 1.0221 | 1.2879 | 0.6628 | 0.196 |
| $x^{(4)}$ | 1.0337 | 1.0295 | 2.479 | 6.788 | 1.798 |

At $x^{(4)}$ the spectral radii of $B$ and $\bar B$ on $(p_I,p_c)$ are 1.80 and 1.70, so the series that bound the
NoBLE coefficients diverge and the analysis gives no bound. (Evaluated anyway, the formulas then return a
negative bound on a sum of absolute values and an $F(x^{(4)})$ below $x^{(4)}$, which a check of the technical
conditions alone would take for success.) $B$ and $\bar B$ have nonnegative entries, and the spectral radius
of a nonnegative matrix does not decrease when its entries grow, so every $x$ above $x^{(4)}$ fails as well
if the diagram bounds that form the entries grow with $x$. Hence no constants close $d=10$ in this
analysis. At $x^{(0)},\dots,x^{(3)}$ none of the 36 perturbations (each coordinate raised by 1%, compared
with relative tolerance $10^{-12}$) raised a margin or lowered an output. We did not test the validity of the
perturbed points, and finite differences at four points do not prove the assumption. The statement concerns
the bounds of the notebooks as corrected here, not the NoBLE method with better bounds. Four entries of
$\bar B$ reuse bounds of the wrong kind, one provably too small (finding 10); valid bounds for them would only
make $\bar B$ larger.

The same iteration in $d=11$ converges in 22 steps to $P=1.0132$, $U=1.0102$, $\Gamma_2=1.07633$,
$c=(0.008655,0.06731,0.10773,0.05325,0.04010,0.02181)$
([results/from-below-d11.log](results/from-below-d11.log)). This limit exceeds the published constants in $P$,
$U$, $\Gamma_2$ and $c_{0,0,\mathbb Z^d\setminus\{0\}}$ (the last by 1.8%), which is why they fail after the
corrections, and lies below the constants that the search found in every coordinate (by 0.1% to 4.4%), as
monotonicity requires.

### How much better the diagrammatic bounds would have to be

With the $d=11$ constants in both dimensions, the bounds on the NoBLE coefficients and the quantities $\beta$
of the general analysis built from them grow as follows from $d=11$ to $d=10$ (on $(p_I,p_c)$, corrected
notebook; [results/coefficients-d11-corrected.log](results/coefficients-d11-corrected.log),
[results/coefficients-d10-corrected.log](results/coefficients-d10-corrected.log); the published notebook's values
are in [results/coefficients-d11-notebook.log](results/coefficients-d11-notebook.log) and
[results/coefficients-d10-notebook.log](results/coefficients-d10-notebook.log)):

| quantity | $d=11$ | $d=10$ | factor |
| :--- | ---: | ---: | ---: |
| $\sum_x\lvert\Xi(x)\rvert$ | 0.01977 | 0.03219 | 1.63 |
| $\sum_x\lvert\Xi^\iota(x)\rvert$ | 0.003923 | 0.005689 | 1.45 |
| even tail of $\Xi$ | 0.001260 | 0.003576 | 2.84 |
| odd tail of $\Xi$ | 0.0000910 | 0.000401 | 4.40 |
| $\beta_{\hat\Psi}$ | 0.006789 | 0.01286 | 1.89 |
| $\beta_{R_F}$ | 0.03038 | 0.04898 | 1.61 |
| $\beta_{R_\Phi}$ | 0.01460 | 0.02640 | 1.81 |
| $\beta_{R_\Phi,\Delta}$ | 0.03126 | 0.06482 | 2.07 |
| $\beta_{\lvert R_F\rvert,\Delta}$ | 0.09354 | 0.1561 | 1.67 |

The even and odd tails (lace-expansion orders $N\ge2$) grow most, but they are small: in $d=10$ they make up
12% of the bound on $\sum_x\lvert\Xi(x)\rvert$. The orders $N=0$ (0.00654 to 0.00917) and $N=1$ (0.01187 to
0.01905) make up the other 88% and grow by factors 1.40 and 1.60.

To put a number on the gap, `percolation-corrected-kappa.m` lets the general analysis read every bound on a
NoBLE coefficient ($\Xi$, $\Xi^\iota$, $\Psi$, $\Pi$, explicit parts included) multiplied by a factor $\kappa$, and
the search runs as before. This scales lower bounds that the analysis subtracts as well as upper bounds, and
it leaves the diagram bounds that enter the bound on $f_3$ directly untouched. It measures the size of the gap;
it does not show that any particular improvement of the bounds is necessary or sufficient.

| $\kappa$ | 0.4 | 0.5 | 0.55 | 0.6 | 0.7 | 0.8 | 1 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $d=10$: $f_3$ ratio of the first pass | 1.51 | 1.67 | 1.76 | 1.85 | 2.02 | 2.21 | 2.59 |
| $d=10$: search | closes (7 passes) | closes (15) | fails (18) | fails (10) | fails (6) | fails (5) | fails (4) |

| $\kappa$ | 1 | 1.05 | 1.1 | 1.2 | 1.3 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $d=11$: $f_3$ ratio of the first pass | 1.018 | 1.072 | 1.125 | 1.234 | 1.345 |
| $d=11$: search | closes (7) | closes (9) | closes (10) | closes (21) | fails (15) |

([results/kappa-d10-*.log](results/), [results/kappa-d11-*.log](results/).) At $\kappa=0.5$ the search ends at
$\Gamma_1=1.01513$, $\Gamma_2=1.0907$, $c_\mu=1.00484$, $c=(0.0189,0.1035,0.1739,0.0883,0.0700,0.0415)$ with every
ratio below 1. At $\kappa=0.55$ the $f_3$ ratio falls to 1.069 and then runs away. In this
measure $d=11$ has room for coefficient bounds 1.2 times larger than the notebook's, and $d=10$ needs them
about 2 times smaller.

### Counting longer walks explicitly

The notebook counts walks and polygons of up to `ComputedSteps` $=10$ steps exactly and bounds the longer ones
by simple-random-walk integrals. Setting `STEPS` to 6 or 8 instead shows what the explicit counting gains
([results/extraction-length-*.log](results/); the runs with `STEPS` $=10$ repeat the corrected searches):

| explicit length | 6 | 8 | 10 |
| :--- | ---: | ---: | ---: |
| $d=11$: $f_3$ ratio of the first pass | 1.222 | 1.025 | 1.018 |
| $d=11$: search | no success in 30 passes (ratio $\ge1.004$) | closes (8 passes) | closes (7) |
| $d=10$: $f_3$ ratio of the first pass | 2.962 | 2.570 | 2.588 |
| $d=10$: search | fails (3) | fails (4) | fails (4) |

From 6 to 8 steps the $d=10$ ratio drops by 13%; from 8 to 10 it rises by 0.7%. One reason shows in the logs:
the SRW tables stop at `MaxNumberOfSteps` $=20$, and the bound `K[1, l, {1}]` on walks of $l\ge11$ steps falls
back to an estimate that does not decay in $l$. With 8 explicit steps the corrected extraction bound on the
open triangle at $p_I$, $m=2$ is 0.052 and is used; with 10 it is 0.197, and the minimum takes the crude bound
0.066 instead (lines `PROBE`). Counting beyond 10 steps would need new exact walk counts and longer SRW
tables; these runs do not measure what it could gain. They show that within the notebook's range, two more
explicit steps move the $d=10$ ratio by 13% at most, against the factor 2.6 that is missing.

### Sensitivity to the SRW data

Replacing the tabulated $G(0)$ by $1+G(e_1)$ (finding 9 below) moves the first-pass ratios in $d=11$ by up to
$1.5\times10^{-5}$ in the published notebook and $1.6\times10^{-5}$ in the corrected one. The published notebook still
closes in one pass at $f_3$ ratio 0.999971, the corrected one in seven passes as before
([results/green-identity-d11-notebook.log](results/green-identity-d11-notebook.log),
[results/green-identity-d11-corrected.log](results/green-identity-d11-corrected.log)). The published constants
leave margins of order $10^{-5}$, about the size of this effect.

### Verdict

The go/no-go gate is **no-go** for this route.

1. With the diagram bounds and update formulas of the notebooks, as corrected here, no choice of constants
   closes $d=10$, provided that the concluded bounds grow with the assumed bounds $(P,U,\Gamma_2,c)$. This was
   not proved; finite differences in all nine directions at the four valid iterates agreed with it, and the
   iteration from below runs into the region where the analysis is invalid, while in $d=11$ it converges.
2. Counting longer walks explicitly is not the missing factor: within the notebook's range two more steps
   move the $f_3$ ratio by 13% at most, against a factor of 2.6. Lengths beyond 10 were not tested.
3. In the sensitivity test, scaling every bound on a NoBLE coefficient by about 0.5 closes $d=10$. Most of
   each bound comes from the lowest lace-expansion orders $N=0,1$, and Fitzner and van der Hofstad name the
   weighted open bubbles as the obstruction (1506.07977, Section 2.7). Sharper bounds on those diagrams, for
   example with endpoint-resolved walk counts, are untested here. Whether they can supply a factor 2 is a
   question for new analysis, which the authors judged "not in relation to the possible gain". More machine
   time on the present bounds cannot supply it.

We therefore did not port the analysis to Arb ball arithmetic: rigorous rounding cannot rescue a computation
that fails by a factor of 2.

## Findings about the notebooks

1. **Open triangle: the published bound is invalid at $m=1$.** Percolation.nb bounds the repulsive open
   triangle $T$ with $m_1+m_2+m_3=m$ at $x=e_1$ by the minimum of a crude bound and an extraction bound. In the
   raw notebook a literal `"*"` box multiplies the explicit part of the extraction bound by its first remainder
   term; (5.41) of 1506.07969 adds them. The minimum then picks the product at $m=1,2$, at $p_I$ and on
   $(p_I,p_c)$. At $m=1$ the product is below the quantity it bounds: in $d=11$ at $p_I=1/21$ the notebook uses
   $T\le0.048866$, but taking both intermediate points at $e_1$ gives
   $T_{1,0,0}(e_1)\ge\mathbb P_{p_I}(0\leftrightarrow e_1)\ge1-(1-p_I)(1-p_I^3)^{20}=0.049674$ (the direct bond or one
   of the 20 bond-disjoint three-bond detours). At $m=2$ the product is no valid bound either, but we have no
   example in which it is too small. On $(p_I,p_c)$, $m=1$, the notebook uses 0.0660 where the corrected minimum is
   0.1404 ([results/search-d11-notebook.log](results/search-d11-notebook.log), lines `PROBE`).
2. **Open square.** The same `"*"` appears in the open square, whose remainder coefficients also use a fixed 10
   where (5.42) has $M=$ `ComputedSteps` $+1$. At 10 explicit steps the crude bound wins the minimum in every
   case we ran, so this error does not change the published computation; with 8 steps the corrected extraction
   bound wins in $d=11$ on $(p_I,p_c)$, $m=1$ ([results/extraction-length-d11-8.log](results/extraction-length-d11-8.log)).
3. **Remainder coefficients.** In (5.41) of 1506.07969 the first remainder term of the triangle, which
   contains one $G$, occurs once for each choice of the explicit lengths $s_1\ge m_1$, $s_2\ge m_2$ of the first
   two legs with $s_1+s_2\le M-m_3-1$. With $q=M-m_{1,3}$ there are $q(q+1)/2$ such choices, as the middle line of
   (5.41) sums, but the last line, and the notebook, have $q(q-1)/2$. The term with $G^{\star2}$ of the square in
   (5.42) has the same count and the same error; its term with one $G$ has $(q+1)(q+2)(q+3)/6$, more than the
   $q(q+1)(q+2)/6$ needed. The notebook uses the smaller coefficients for the open triangle and square and for
   the closed triangle and square (with $M=$ `RSteps`). The corrected notebook uses $q(q+1)/2$.
4. **Missing factor $\Gamma_2$ in remainders.** The first remainder term of the open bubble and the 11
   remainder terms of the weighted bubbles (`WeightedBubble` with 3 to 5 explicit steps) bound a two-point
   function by the SRW Green function without the factor that (5.39)–(5.40) of 1506.07969 require and that
   the notebook's own bound on $G$ includes (`VarGamma2`: $\Gamma_2(2d-2)/(2d-1)$ on $(p_I,p_c)$, 1.024 in $d=11$
   at the published $\Gamma_2$; $(2d-2)/(2d-1)$ at $p_I$).
5. **Non-repulsive blocks.** By (5.5) of 1506.07977 the matrix $\bar B$ combines $A^\iota$ with the non-repulsive
   blocks $A^\ast$. The notebook defines bounds `Bound[ANonRep, ...]` for them but builds `Matrix[ANonRep, s]`
   from the repulsive bounds `Bound[A, ...]`. These coincide with them in the rows $a=0,1$ and are smaller in
   the row $a=2$, where the repulsive bounds take a minimum with an extraction bound. The defined entry with
   three two-point functions, `Bound[ANonRep, 2, 2, s]`, also has the factor `VarGamma2` squared where (5.39)
   of 1506.07969 gives the cube.
6. **Lower bound on the NoBLE remainder.** The call of `betaRfDeltaLower` passes the odd part of
   $\Delta\Xi^\iota$ at 0 twice; the second argument should be the even part.
7. **Technical condition II.** The denominator of the bound on $f_2$ is
   $\beta_{a_f,\mathrm{lower}}+\beta_{R_F,\mathrm{lower},\Delta}$ with $\beta_{R_F,\mathrm{lower},\Delta}<0$, but the
   condition tests $\beta_{a_f,\mathrm{lower}}-\beta_{R_F,\mathrm{lower},\Delta}>0$, which always holds. In $d=11$ the
   denominator is $1.0436-0.0529>0$, so the proof is unaffected. In the fourth pass of the $d=10$ search of the
   published notebook the bound on $f_2$ comes out negative ($-0.039$) while the published condition holds
   ([results/search-d10-notebook.log](results/search-d10-notebook.log)).
8. **Swapped arguments in the bound on $f_3$.** The notebook passes $\beta_{R_\Phi}$ and $\beta_{R_F}$ to
   `BoundFThree`, whose parameters are in the order $\beta_{R_F},\beta_{R_\Phi}$; only the second is used, in the
   term of (3.64) of 1506.07969 that needs $\beta_{R_\Phi}$. The notebook therefore uses $\beta_{R_F}$ there, which
   is the larger of the two in all four coefficient logs, so there the error weakens the bound without
   invalidating it.
9. **SRW data.** The tabulated $I_{1,0}(0)=G(0)$ is about $2\times10^{-9}d$ smaller than $1+G(e_1)$ in every
   dimension of the table ($2.0\times10^{-8}$ in $d=10$, $2.2\times10^{-8}$ in $d=11$), which the identity
   $G(0)=1+G(e_1)$ forbids; an Arb quadrature agrees with $1+G(e_1)$ ([results/srw-crosscheck.log](results/srw-crosscheck.log),
   a numerical comparison, not an enclosure). The other values checked agree to $10^{-13}$ or better.

10. **Non-repulsive blocks that reuse repulsive bounds (not corrected).** By Table 9 of 1506.07977 the blocks
    $A_{a,b,\ast}$ with $b\ne0$ are the diagrams of $A_{a,b}$ (Table 8) with the non-repulsive diagrams
    $B^\ast,T^\ast$ of (4.5)–(4.6) in place of the repulsive ones, and the matrix entry is
    $(A^\ast)_{a,b}=\sup_v\sum_{x,y}A_{a,b,\ast}(0,v,x,y)$. For $(a,b)=(0,1),(0,2),(1,1),(1,2)$ the notebook's
    `Bound[ANonRep, a, b, s]` is the repulsive bound, and for $(0,1)$ it is too small. There
    $(A^\ast)_{0,1}=\sum_{x,y}\tau_{1,p}(x)\tau_{\underline1,p}(y-x)\tau_{1,p}(y)$, where the middle factor is $p$ for a
    neighbour. The terms in which one of $x,y$ is a neighbour of 0 and the other is at distance 2 alone give
    $2p^4[2d(2d-2)(2-p^2)+2d]$, using $\tau_p(e)\ge p$, $\tau_p(2e)\ge p^2$ and $\tau_p(e+f)\ge1-(1-p^2)^2$ for
    orthogonal unit vectors $e,f$. At $p_I$ in $d=11$ this is 0.0092657, while the notebook uses 0.0089220
    (line `PROBE s=i NonRep01` in [results/nonrep-d11-1.log](results/nonrep-d11-1.log)). The repulsive diagram
    counts only bond-disjoint loops; the non-repulsive one also counts paths that share bonds. We have no
    derived bound for these four blocks, so the corrected runs keep the notebook's. As a sensitivity test,
    `percolation-corrected-nonrep.m` multiplies all four by `NONREP`. With `NONREP` $=1.5$, 2 or 3 the $d=11$
    search still closes in the seventh pass, with constants within 0.05% of those of the corrected run and
    $f_3$ ratio at most 0.999806 ([results/nonrep-d11-1.5.log](results/nonrep-d11-1.5.log),
    [results/nonrep-d11-2.log](results/nonrep-d11-2.log), [results/nonrep-d11-3.log](results/nonrep-d11-3.log)).

The *corrected* runs apply 1–8; the data correction of 9 is used only in the two runs named *green-identity*,
and 10 only in the sensitivity runs named *nonrep* (`NONREP` $=1$ repeats the corrected search).

## Running the notebooks in Mathics3

`linearize_notebook.py` turns the input cells of a notebook into Wolfram Language text. It writes the box
structure in order and separates two operator characters that meet at a box boundary: the SRW notebook
contains `RowBox[{RowBox[{..., ";"}], ";"}]`, which concatenated would read as `;;` (`Span`) instead of two
statement separators. Mathics3 10.0.1 differs from Mathematica in three further ways that matter here; each
is handled without touching the mathematics.

- `Product[f, {s, 1, n}]` evaluates `f` once with `s` symbolic, so `Product[x[[s]]!, ...]` returns a wrong closed
  form, and the routine for the SRW integrals $L_n$ never finishes. `build_mathics_sources.py` replaces every
  `Product` (all have numeric bounds and scalar factors) by a product over a `Table`.
- The notebooks' long loops exceed the default `$IterationLimit`; the drivers raise it.
- A symbol with $N$ tabulated values costs $O(N)$ per call and $O(N^2)$ to load. `patch_mathics.py` adds a hash
  index for unconditional definitions `f[a1, a2, ...] = value` whose arguments are built from integers, strings,
  symbols and lists; such a left side matches only the identical expression. A lookup uses the index only when
  the ordered scan of Mathics3 would return the same rule: the rule list is sorted by precedence and has at most
  one such definition per left side (an assignment to `DownValues` can break both), no other rule for `f` (a
  pattern, a conditional definition or a definition with other arguments) has a precedence key at or below the
  indexed rule's, and neither `f` nor `List` is `Orderless`, `Flat` or `OneIdentity` (`List` is `Locked`, but
  Python code can change its attributes). Otherwise the full scan and the interpreter's own insertion run. On
  the edge cases in `patch_mathics_cases.m` (conditional and literal definitions of the same left side,
  patterns, `Unset`, `Clear`, attributes set later, an `Orderless` head inside a held argument, real-number
  keys, `DownValues` assigned out of order or with a repeated left side) and in `patch_mathics_cases.py`
  (`List` made `Orderless` from Python) the patched and unpatched interpreters print the same results. The
  notebooks assign neither `DownValues` nor attributes of `List`. With the index, a run loads the notebooks in
  about a minute and repeats a pass of the percolation notebook in about 25 seconds.

The notebooks also clear variables such as `t`, `m`, `a`, `b` and `v`; the drivers' loop variables avoid those
names. The data notebooks hold 30-digit numbers, which `build_mathics_sources.py` rounds to double precision.
The SRW notebook takes repeated differences of them with 30 digits. Done in double precision from the same
data, these differences are off by at most $5\times10^{-12}$ relative in $d=10$ and $4.4\times10^{-11}$ in $d=11$
([results/srw-table-precision-d10.log](results/srw-table-precision-d10.log),
[results/srw-table-precision-d11.log](results/srw-table-precision-d11.log)), far below the error of
$2\times10^{-8}$ in the tabulated $G(0)$ (finding 9), whose whole effect on the ratios is at most $1.6\times10^{-5}$.
We did not propagate either error through the analysis.

## Files

| file | purpose |
| :--- | :--- |
| `fetch_notebooks.sh` | download the five notebooks from the authors' site and check `notebooks.sha256` |
| `linearize_notebook.py` | turn the input cells of a `.nb` file into linear Wolfram Language text |
| `build_mathics_sources.py` | write `build/` from `notebooks/`: the notebook as published, the corrected version, the $\kappa$ and non-repulsive variants, and the data with or without the corrected $G(0)$ |
| `patch_mathics.py` | literal-rule index for Mathics3 (speed only) |
| `patch_mathics_cases.m`, `patch_mathics_cases.py` | edge cases on which the patched and unpatched Mathics3 must print the same |
| `run_all.sh` | start every run quoted here |
| `run_mathics.sh` | start one driver at low priority in an output directory |
| `mathics/load.m` | load the SRW and general notebooks; `STEPS` sets the explicit walk length (default 10), `DATA` the data directory |
| `mathics/bootstrap_search.m` | one pass from the $d=11$ constants, then set each assumed bound to the concluded one times $1+$`MARGIN` until success or divergence |
| `mathics/from_below.m` | iterate the concluded bounds from below in the variables $(P,U,\Gamma_2,c)$; with `MONOTONE`, also test monotonicity at each iterate |
| `mathics/constant_grid.m` | grid over $\Gamma_2$ and a common scale of the $f_3$ constants |
| `mathics/coefficient_report.m` | coefficient bounds and the derived quantities $\beta$ at the $d=11$ constants |
| `mathics/open_diagram_probe.m` | both forms of the open triangle and square bounds, and the block $A^\ast_{0,1}$ at $p_I$ against a lower bound on its diagram |
| `mathics/report.m` | outcome of one pass |
| `srw_crosscheck.py` | compare tabulated SRW integrals with an Arb quadrature (a numerical check, not an enclosure) |
| `srw_table_precision.py` | error of the SRW difference tables in double precision against 80 digits |
| `prior-work.md` | output of `tools/check_prior_art.py` |
| `results/` | logs of every run quoted above |

## Reproduction

```
./fetch_notebooks.sh
python3 build_mathics_sources.py
python3 -m venv venv && venv/bin/pip install mathics3==10.0.1 python-flint
venv/bin/python patch_mathics.py venv/lib/python3.12/site-packages
venv/bin/mathics -q -f patch_mathics_cases.m
venv/bin/python patch_mathics_cases.py
MATHICS=$PWD/venv/bin/mathics ./run_all.sh
venv/bin/python srw_crosscheck.py build/data/SRWIntegralsData.nb 10
venv/bin/python srw_table_precision.py notebooks 10
```

`PARAM=4` computes SRW integrals up to $G^{\star4}$, which is finite in $d\ge9$; the percolation notebook
needs no more. Each log in `results/` is `out/<name>/run.log` without the progress lines `CELL ...`.

## Prior work

`tools/check_prior_art.py` (all venues answered; [prior-work.md](prior-work.md)) finds no proof of the
triangle condition for nearest-neighbour percolation in any $d\le10$, and neither do the 125 works citing
1506.07977 that Semantic Scholar lists in December 2026 (we read the abstracts of the 16 on high-dimensional
percolation). The 2026 proof of $\theta(p_c)=0$ on $\mathbb Z^d$, $d\ge2$ (the inequality conjectured by Kozma
and Nitzan, [arXiv:2401.12397](https://arxiv.org/abs/2401.12397), with a proof provided by OpenAI; expositions
[arXiv:2610.30063](https://arxiv.org/abs/2610.30063) and [arXiv:2610.10502](https://arxiv.org/abs/2610.10502))
gives continuity at $p_c$ but neither the triangle condition nor mean-field exponents. For spread-out
percolation the lace expansion covers every $d>6$ (Hara, van der Hofstad and Slade, Ann. Probab. 31 (2003)).
The recent papers we found that state results for nearest-neighbour percolation in $7\le d\le10$ assume the
two-point function bound that the lace expansion gives for $d\ge11$.
