# Ordinary one-way functions and public-tape prefix prediction

Draft for scope and proof review. This note gives a conditional equivalence,
not an unconditional solution to the existence of one-way functions. The proof
is a mathematical manuscript, not a Lean development or a proof certificate.

## Question and claim

Nandakumar et al., *One-Way Functions and Polynomial-Time Dimension*, discuss
the all-length issue in Section 10 of [ECCC TR25-028 revision 1](https://eccc.weizmann.ac.il/report/2025/028/revision/1/download/).
The usual reverse implication from their dimension-gap distribution yields
infinitely-often one-way functions. The statement below changes the predictor
model: it uses a uniform, public-tape probability predictor whose tape-fixed
predictions are required to be exactly normalized. It does not resolve the
question about their original class of gales.

Ordinary uniform one-way functions exist if and only if there is a consistent
polynomial-time prefix source with o(n) random bits for length n such that,
for every uniform polynomial-time public-tape predictor Q, the log-loss
redundancy relative to the source is at least (1-o(1))n almost surely over
the source and the tape. In the converse we prove a stronger quantitative
statement about arbitrary polynomial-time sources: if ordinary one-way
functions do not exist, then each fixed positive gamma admits one predictor
with redundancy O(n^gamma + log n) at infinitely many common horizons,
almost surely. The predictor does not have to know which horizons are good.

## 1. Models

A prefix source is a probability measure on infinite binary sequences whose
length-n marginal is sampled uniformly in polynomial time, consistently across
lengths. A public-tape probability predictor computes a rational cylinder
probability Q_R(w) in uniform polynomial time given w and a sufficiently long
prefix of a single independent public random tape R. For every fixed R, Q_R
must be a probability measure. Logarithms are base 2. Redundancy on a source
path is log(ν(X up to n)/Q_R(X up to n)). Public tape success is a joint
probability statement, not nonuniform advice security.

Ordinary OWFs require negligible inversion success at all sufficiently large
lengths; the i.o. version requires infinitely many lengths for each adversary and
inverse-polynomial success threshold. Do not confuse these with adversary-
dependent inverse-polynomial *failure*: CCC 2025 Definition 47 uses a
different i.o. terminology.

## 2. Synchronized, one-sided density estimation

A fixed collection of polynomially many uniform inversion targets indexed by a
horizon N can share a single target of seed length N^d. Include a tag, simulate the
chosen target, ignore padding, and tag its output. Turn this family into a total
length-indexed function by assigning EVERY actual length in
[N^d+b,(N+1)^d+b) to horizon N. Every tag receives inverse-polynomial mass.
The absence of ordinary OWFs and weak-to-strong amplification give one
inverter with arbitrarily small prescribed inverse-polynomial failure at
infinitely many actual lengths. All tag failures are then small at the same good
lengths. When inverting a tag at horizon N, try all polynomially many actual
lengths in its bucket and verify the candidates; hence the good length need not
be recognizable.

For an efficiently samplable marginal w=S_m(r), r uniform of length l, let M be
its fiber size. The target includes samplable pairwise-independent h, scale k,
and outputs (m,k,w,h,h(r)). Scale and marginal are tags. For fixed w,k,
uniform (h,b) probes can always be verified; false positives are impossible.
If k <= log M-4, leftover hashing puts (h,h(U_fiber)) within 1/8 TV of uniform
(h,b), whereas for k >= log M+4 occupancy is at most 1/16. Inversion failure
averaged over actual (h,h(r)) is small for most w simultaneously across scales
by Markov and the tag bound. Thus one can estimate log M within an absolute
constant on most samples at every good horizon, and never recognize an element
outside the support.

Refinement: from a preliminary constant-scale estimate, choose k so that
lambda=M/2^k=Theta(epsilon). Pairwise independence and Bonferroni bound the
occupancy probability between lambda-lambda^2/2 and lambda. False rejection
under uniform probes is at most lambda times inversion failure under actual
fiber probes, since every occupied bucket has actual conditional mass >=1/M.
Estimate verified-success probability p to absolute error O(epsilon^2) with
fresh trials, then subtract a confidence allowance before scaling by
2^(k-l). This is a (1-O(epsilon)) lower estimate for nu_m(w) on typical w
at good horizons. Its upper soundness holds with arbitrarily small inverse-
polynomial error for each fixed w even at bad horizons, solely by verification
and concentration. Tags may support k up to l+O(log N); a random affine
linear hash with an offset is pairwise independent even beyond input length.
One uses independent tape segments for the preliminary estimate and refinement.

## 3. Prediction and dimension

No ordinary OWF: for each fixed gamma in (0,1), assign horizon N an account of
mass 1/[N(N+1)]. Bet uniformly until floor(N^gamma), then predict each bit
until N using the normalized two density estimates from Section 2 with
epsilon=N^-2 (all intermediate lengths synchronized), and uniformly thereafter.
At a good horizon, the realized numerator is at least (1-O(epsilon)) times
the true density and the sum of the two estimated child densities is at most
the parent's true density, except on a summable probability over X and R.
Indeed upper soundness holds for both children after fixing X and drawing
fresh tapes; the lower estimate is only needed for the actual child, whose
marginal is nu_m. The prefix incurs at most N^gamma uniform bits and the
account weight O(log N) bits. Therefore a.s. along infinitely many common
horizons, redundancy of the mixture is O(N^gamma+log N).
At length n only horizons N<=poly(n) have started; all remaining weights
telescope into a uniform account. Assign disjoint polynomial-length public
tape segments to the finite computations, consistently at every prefix.
Each fixed tape normalizes exactly; rational arithmetic has polynomial bit
complexity. Low strong time-bounded description rate yields low pointwise
information rate almost surely by counting and Borel--Cantelli, and hence a
limsup dimension upper bound. An arbitrary liminf description rate alone need
not align with the good horizons.

## 4. Forward direction and comparison

Ordinary OWFs imply ordinary PRFs by the standard HILL/GGM constructions (for
the model and references see [One-Way Functions and Polynomial-Time Dimension,
Definitions 16–17 and Theorem 18](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.44)).
At each (m_i=2^{2^i}), generate one block of length (L_i=m_i^d) from an
independent PRF seed with security parameter (m_i). Evaluate the PRF at a fixed
list of distinct addresses, and truncate the resulting stream to (L_i) bits.
Take (d>2a), where key length is at most (m_i^a). Use independent seeds
across blocks. Prefix sampling uses (o(n)) seed bits even at the start of a
new block because the preceding block has length (m_i^{d/2}). Sampling
time is polynomial in the requested prefix length.

For any normalized $Q_R$ and fixed $\eta>0$, consider the test
$Q_R(w)>2^{-(1-\eta)n}$ for a prefix of length (n). If (n) lies inside
block (i), replace the previous full block and the current partial block by
uniform bits. The length (s) of the preceding prefix is (o(n)). For each
fixed public tape and fixed preceding prefix, normalization bounds the
test probability in this hybrid by
$2^{-(n-s)} 2^{(1-\eta)n}=2^{s-\eta n}.$.
The original and hybrid test probabilities, averaged over the choice of
(n) uniformly in block (i), differ negligibly by two PRF hybrids. Each
hybrid is uniform: from a challenge parameter (m_i) (or (m_{i-1}))
it chooses the required (n), produces the other blocks, and samples the
predictor tape. Its total time and the block length are polynomial in either
challenge parameter. Ordinary PRF security applies along all sufficiently
large parameters, so multiplying the block average by the block length still
gives a summable sequence. Borel–Cantelli and a countable sequence of
positive rational $\eta$ give the claimed eventual lower bound. For every
supported prefix, its information content is no greater than the number of
sampling bits, so replacing log loss by redundancy costs only (o(n)).

The relevant difference from Section 10 of TR25-028 is the simultaneous
hash-inversion horizon, followed by a normalized mixture of accounts. Its
reduction does not require recognizing good horizons or producing a
uniform deterministic gale out of the public tape. A fixed-tape,
uniform deterministic converse for their original dimension formulation
is not claimed.

## Verification and early-review questions

1. Check that the horizon packaging covers all actual seed lengths, and that
   the upper bound for the hash estimator does not rely on a good horizon.
2. Check cylinder consistency and the polynomial cost of the active accounts
   and finite public-tape segments.
3. Check whether this specific public-tape equivalence or the same quantitative
   all-length repair already follows from a published theorem, and whether
   it qualifies as an advance toward the all-length inverse question.

Finite sanity check: exhaustive affine-hash occupation bounds for nonempty
fibers of dimensions 1–3 and hash-output lengths 0–3 pass all 1,092 cases.
The check is only for the Bonferroni occupancy formula; the asymptotic
argument is unformalized. No assertion of novelty priority is made.
