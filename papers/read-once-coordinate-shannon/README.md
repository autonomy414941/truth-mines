# Coordinatewise Shannon restriction for read-once formulas

**Draft for statement and novelty review.** O'Donnell and Tan already prove
global Fourier entropy–influence for bounded-arity read-once formulas
([arXiv:1304.1347](https://arxiv.org/abs/1304.1347)).
The claim here is coordinatewise, not a new global FEI bound. It gives a
setting where the proposed good-coordinate Shannon restriction induction
actually works, but does not establish that induction for general Boolean
functions. The argument is not formalized; the script checks one finite
coefficient inequality only.


### Closest local comparison

Shmalo's [Good coordinates in the Fourier entropy-influence conjecture](https://doi.org/10.5281/zenodo.24139705)
studies the same conditional spectral quantity. Its [indexed author abstract](https://aixiv.online/abs/2611.01209)
reports a sharp per-leaf bound for read-once AND/OR formulas, as well as a
biased block-composition identity and the good-coordinate characterization.
We do not claim the AND/OR per-leaf result or the characterization as new.
The proposed scope here is arbitrary Boolean gates of bounded fan-in,
including gates outside AND/OR; the displayed constant is not sharp.
In addition, Uyar's [product-space preprint](https://doi.org/10.5281/zenodo.25126903),
Theorem 4, gives a global FEI+ result for bounded-width read-once branching
programs. That global upper bound is not the coordinate-specific statement
here. Full comparison with Shmalo's proof remains an early-review question.

## Statement

Let f be a Boolean sign computed by a read-once formula over Boolean gates
of fan-in at most k >= 1. Give its distinct inputs independent fair signs.
Let B be the random Fourier subset drawn with probabilities fhat(S)^2,
write H for entropy in bits, and take an active input i of influence I_i.
Then

    H(B_i | B_without_i) <= (4(k-1) + log2(111) + 3 log2(e)) I_i.

Furthermore H(f) minus the mean entropy after restricting input i to a fair
sign is at most the same bound plus 4 log2(e) I_i. Intermediate gate biases
may be arbitrary; neither bound depends on formula depth.

## One-gate estimate

Fix a selected input x to a sign-valued gate, writing it as
a(y) + x d(y), where y are k' <= k-1 independent sibling signs,
|a| <= 1, and d belongs to {-1,0,1}. Remove deterministic sibling inputs.
Use the orthonormal biased product basis. For a nonempty label T, let s_T
be the product of the standard deviations in T. Iterated discrete
differences give |ahat(T)| <= s_T: in one variable the coefficient is its
standard deviation times half the difference of its two values; iterate
and average over other variables. The basis character has magnitude at
most 2^|T| / s_T. A mode c of d has mass >= 1/3, so
E|d-c| <= 2 Pr[d!=c] <= 6 Var(d), using independent copies in the pair
formula for the variance. Subtracting c in the nonempty coefficient gives

    |ahat(T) dhat(T)| <= 6 * 2^|T| Var(d).

With u_T = dhat(T)^2 / Var(d), this yields
|ahat(T)/dhat(T)| <= 6 * 2^|T| / u_T on its support. Averaging
log2(1+|ahat(T)/dhat(T)|^2) under u is therefore at most
log2(37) + 2 E|T| + 2 H(u) <= log2(37) + 4 k'.
When Var(d)=0 the conditioned nonempty event has zero probability.

When the sibling signs are outputs of disjoint formulas, their centered
normalized signs expand into only nonempty Fourier labels. A fair-cube
label in their union identifies exactly which sibling blocks have nonempty
labels. The two expanded coefficients for a and d are their corresponding
biased coefficients times the same product of inner coefficients. Squaring
and summing the normalized inner factors preserves the gate estimate.

## Path estimate

Order the nodes from the root to input i and write their affine descriptions
as a_j + d_j x. The sibling blocks are disjoint. Thus the final derivative
is d = prod_j d_j and the constant term is a = sum_j a_j prod_(l<j) d_l.
Under the spectral law dhat(T)^2 / I_i the sibling labels are independent.
The empty-label probability q_j = (E d_j)^2 / E d_j^2 is at most |E d_j|,
since |E d_j| <= E d_j^2. Let L be the deepest node with a nonempty
label, or 0 if all labels are empty. Its cumulative probability at t is
Q_t = prod_(j>t) q_j, interpreting t=0 as a product over all nodes.

In a sample with L=t>0, terms j<t vanish. After canceling prefix and
node-t derivative coefficients, the term at t contributes the local
ratio r_t = |ahat_t(T_t)/dhat_t(T_t)|, and all later terms contribute the
expected constant part of the remaining subformula, of magnitude <= 1.
The denominator over later nodes is at least Q_t. Thus the final
|ahat/dhat| is at most (1+r_t)/Q_t. For t=0 the numerator is at most 1;
put r_0=0. Zero-probability labels need not be included. Conditioning on
L=t only conditions node t to be nonempty, so the one-gate estimate applies.
For a discrete variable with CDF Q, Pr[Q_L<=v]<=v; integrating gives
E log2(1/Q_L)<=log2(e). Since
1+(1+r)^2/Q^2 <= 3(1+r^2)/Q^2, average the logarithm to obtain the stated
bound on conditional entropy, using
phi(A,B)/B <= log2(1+A/B)+log2(e) for the two entropy masses
A=ahat(T)^2 and B=dhat(T)^2. Terms with B=0 contribute zero.
This proof allows all intermediate biases.

For the restriction statement, the two restriction spectra at label T
have masses (ahat(T)+dhat(T))^2 and (ahat(T)-dhat(T))^2. Their equally
weighted mixture has mass A+B. The entropy decrement is H(B_i|B_without_i)
plus the mutual information between the fair restriction sign and its
drawn spectral label. Bound that mutual information by the mean
chi-square divergence from the mixture, times log2(e), giving
sum_T 4 A B/(A+B) log2(e) <= 4 log2(e) I_i.

## Check

Run `python3 -B papers/read-once-coordinate-shannon/check_gate.py`.
This checks the integer-cleared one-gate coefficient inequality for all
256 three-input sign gates, two independent biases from 1/8 through 7/8,
and all nonempty sibling labels (37,632 cases). It does not check the
asymptotic proof.
