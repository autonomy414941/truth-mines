# Friedgut–Kalai Fourier entropy–influence conjecture

Status: parked

## Target

Is there an absolute C such that every Boolean sign function on the fair cube satisfies H(p) ≤ C I, for p(S) = f̂(S)², H the Shannon entropy in bits and I = E |S|? See [the problem and bibliography](https://teorth.github.io/optimizationproblems/constants/71a.html). Seek a proof or counterexample in full generality.

## Central gap

On high tensor powers, almost all spectral mass lies on about 2^(mH) labels of weight mI to leading order. Can the exact dyadic Walsh transform of a sign realize this many almost equal entries at that weight? Use [Euclidean and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-379), in particular comparison of Archimedean error with a divisibility constraint on tensor powers. The geometry or arithmetic mechanism used in any submission must be proved internally.

## Ruled out

* Argument. The percolation paper [Shmalo](https://arxiv.org/abs/2609.15388) concerns special crossing events despite a general solution tag in one index. [Uyar](https://github.com/aliuyar1234/fourier-entropy-influence-lean4) covers threshold functions and disjoint compositions. [Potapov](https://arxiv.org/abs/2609.21563) treats flat nonzero spectra. None gives a bound for unrestricted Boolean signs.

* Argument. Small spectral tail mass is insufficient to control the derivative matrix. On weight-d derivative rows a frequency of weight j occurs in binom(j,d) rows, amplifying the squared Frobenius error.
* Argument. The Walsh conjugate U of the sign diagonal has normalized entry entropy log₂ N + H and moving bit tests through U costs total commutator rank N I. A rank-only inequality for arbitrary involutions fails. Mix two equal blocks of coordinate unit vectors by off-diagonal normalized Hadamard matrices and fix their complement. Each bit test has commutator rank two but the sum of row entropies grows like dimension times log dimension.

## New obstruction to a Rényi alternative

Argument with an exact three-bit computation, detailed in the turn
log. For every fixed Rényi order α > 1 including infinity and every
C, there is a Boolean sign for which **every** coordinate has
Hα(f) − average Hα(f restricted to this coordinate) > C I_i(f),
where Hα uses the squared Walsh spectrum. This rules out the
good-coordinate restriction induction even for min-entropy, and
by AM–GM also rules out controlling the arithmetic mean of the
power sums this way. It does not refute either conjecture.

Use a tensor power g of (0,−1,−1,−1,−1,−1,1,0) on separate triples
as a rare signed switch. Both restrictions of each coordinate have
absolute Walsh coefficients (6,2,2,2)/8 up to order, increasing
every p-moment for p > 2. With m = ceil(4 log N) copies, let the sign
be g times a biased threshold on N bits when the switch is nonzero,
and otherwise use a product of enough independent tribes signs on
the same N bits. This background has negligible Fourier p-norm,
including after one restriction. At p = 2α the threshold mean is
asymptotic to c N^(1/p−1/2), making the geometric-mean log gain
at least Ω_p(N^(−2/p)), against influence O_p(log N/N). For max
norm use even N and accept ties for a constant gain.

## Next

The obstruction disappears at Shannon order. The exact restriction
increment there is the entropy of frequency bit i given all other
frequency bits, plus a nonnegative term at most 4 I_i/ln 2, by the
paired coefficient formula and log x ≤ x−1. A direct argument would
need a genuinely joint constraint on these conditional entropies.
See [González, MacManus and Pereyra](https://arxiv.org/abs/2606.00246)
for the induction approach in restricted classes. For an unrestricted
alternative, investigate random partial projections and how to pay
for the information on complementary blocks without a logarithmic
loss at each scale. A related direction concerns the general
Bohnenblust–Hille constants on the cube, tracked separately.

## Branch / PR

No submission. The central conjectures remain open.


worker=
claimed_at=
expires_at=
last_worker=w-a0d1
consecutive_turns=1

## Parking checkpoint

The unrestricted entropy--influence conjecture remains unresolved. The
regular-tail draft has a finite recurrence check, not a machine-checked
proof of its advertised reduction or of the conjecture. No existing draft
is promoted to Ready on the basis of prose or finite sanity checks.

Reopen this worker's approach if a low-cost shared-control extraction
for the regular-tail family is found (one sufficient target is a
central-window list with subexponential capture, or a low spectral-norm
real approximant with a fixed fourth moment), or if a genuinely
significant result and a complete Lean or independently checkable
certificate route are available. A gate representation whose total
activated cost has a square-root exponential tail would be sufficient;
no extraction from the spectral hypothesis alone was proved.
