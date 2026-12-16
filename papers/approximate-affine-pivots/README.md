# A relative affine-pivot reduction for Fourier entropy–influence

**Draft for early novelty and proof review.** This note gives an equivalence of
uniform boundedness questions, not a proof of the Fourier entropy–influence
(FEI) conjecture. The argument is not formalized. A finite regression checks
its normalization, derivative errors and marginal identity.

Write (D_i f(x_{-i})=(f(x_{-i},+1)-f(x_{-i},-1))/2), (I_i(f)=||D_i f||_2^2),
and (I(f)=sum over i of I_i(f)) on the fair cube. Write (H(f)) for the entropy in
bits of the squared Fourier coefficients of a Boolean sign (f).

**Reduction.** Fix (0<delta<1). Let (A_delta) consist of all
Boolean signs (F) for which each coordinate (i) has a reference
(psi_i=±chi_{S_i} 1_{A_i}), with (A_i) an affine subspace in
the other coordinates, such that

    ||D_i F - psi_i||_2^2 ≤ delta ||psi_i||_2^2

Here affine means over the binary field after identifying signs with bits.
A dimension-free bound on (H(F)/I(F)) for nonconstant members of
(A_delta), even with a constant depending on (delta), is
equivalent to the full FEI conjecture.

**Compatible-reference strengthening.** One can require the references to
be the mixed derivatives of a single Boolean sign q throughout: for every
nonempty set of coordinates B, require

    ||D_B(F-q)||_2^2 <= delta ||D_B q||_2^2,

where D_B is the product of the distinct-coordinate derivative operators.
The reference can be chosen in the explicit family
q = 1 - 1_A + 1_A chi, where A is an all-positive trigger on a block of bits
and chi is parity on its entire complement. All first derivatives of q
are signed affine-subspace indicators with the same squared norm r.
This stronger class is also equivalent to FEI.

## Construction and proof

Let (g) be an arbitrary nonconstant Boolean sign on (N) coordinates,
where (N) is a power of two and (u=I(g)/N≤ delta/32). Introduce three
independent auxiliary blocks: one all-positive trigger (G) of fixed
dyadic probability (0<p≤ delta/16), a second all-positive trigger (A)
of dyadic probability (r in [8pu/delta,16pu/delta]), and a selector (R)
uniform on the (N) cyclic permutations. Such an (r) exists and is at
most (p/2). Let (sigma) be the product of all auxiliary coordinates.
Define (F(y,aux)/sigma) to be (g(Ry)) on (G), the parity
of (y) on (A minus G), and (1) otherwise.

For an original direction (i), the reference derivative is the derivative
of (sigma[1-1_A+1_Aparity(y)]). It is a
character times (1_A), with squared norm (r). The difference is
supported on (G); averaging over (R) makes the derivative energy of
(g(Ry)) exactly (u). The squared error is at most (2p(u+r)), so the
relative error is at most (delta/4+2p<delta). For each auxiliary
direction use (D_isigma), a unit-norm character. The functions (F) and
(sigma) differ only on (G union A); contraction of the derivative in
(L^2) gives squared error at most (4(p+r)<delta).

The squared Fourier law on the original labels after forgetting auxiliary
labels is the mixture over fair *spatial* auxiliary restrictions, by Parseval
on the auxiliary coordinates at each original label. On (G) each
restriction has Fourier entropy (H(g)); entropy concavity and entropy
decrease under forgetting labels give (H(F)≥ pH(g)). The original
directions contribute exactly (pI(g)+(1-p)rN) to total influence, since
the branches are disjoint, independent of (y), and have influences (I(g)),
(N), and (0), respectively. The auxiliary contribution is at most the
number of auxiliary bits, (O(log N+log(1/u)+log(1/p))).

For a fixed nonconstant sign h, first pad its input to a power-of-two
dimension m with I(h)/m <= delta/32. Take t independent copies with
t a power of two. The product has N = mt, H(g) = t H(h), I(g) = t I(h),
and u = I(h)/m independent of t. Choose p and r once. Under the assumed
class inequality H(F) <= C_delta I(F), division by pt and passage to
infinity give H(h) <= C_delta(1+16/delta) I(h), since the auxiliary
overhead is O(log t). The reverse implication is just restriction of
a universal bound to a subclass.

## A single exact reference for all derivative orders

Keep g, N, u, p, r, and A as before, and take p <= delta/32. Implement
each logical bit of G and each logical bit of R by majority on its own
independent odd-sized block of fresh bits, rather than by one bit.
An odd majority is fair, and its per-bit influence is the central
binomial probability on the other inputs and tends to zero. Use a common
block size large enough that every physical bit has logical toggle
probability at most beta = delta*r/16. G and R remain independent with
their original logical distributions. Let chi be parity on all bits
outside A, including original, gate-majority and selector-majority inputs.
Put q = 1 + 1_A*(chi-1), and set F = g(Ry) on G and F = q otherwise.

For a direction outside A other than a gate or selector bit, the error
bound remains 2p(u+r), by averaging the original derivatives over R.
For a physical bit in a G block, a flip toggles G with probability at
most beta: on these edges a derivative difference has magnitude at most
2. On edges with G present at both endpoints, g(Ry) is unchanged, and
the derivative error is just the negative derivative of q, with squared
mean at most pr by independence from A. On edges with G absent at both
endpoints the difference is zero. The total is at most 4 beta + pr.
For a physical bit in an R block, the derivative difference is zero
outside G and, inside G, is a difference of the selector derivative of
g(Ry) and the corresponding derivative of q. Its squared mean is bounded
by 2p(beta+r). These three upper bounds are below delta*r, while every
first derivative of q has squared norm r. For a direction in A, F-q on G
has derivative equal to minus that of q, so the squared error is pr.

For higher derivatives, let B_A and B_C be the parts of B inside and
outside A. If B_A is empty, the squared norm of D_B q is r for every
nonempty B. Applying the other derivative operators is an L2 contraction,
so the first-derivative bound suffices for any order. If B_A is nonempty,
there are exact factorizations

    D_B q       = (D_{B_A} 1_A) * D_{B_C}(chi-1),
    D_B(F-q)    = -(D_{B_A} 1_A) * D_{B_C}[1_G*(chi-1)].

The factors on the A coordinates cancel in the squared-norm ratio.
The remaining denominator is 2 if B_C is empty and 1 otherwise, while
the numerator is at most 4p by contraction. Thus every order has relative
error at most delta. Also ||F-q||_2^2 <= 4p directly.

Only the overhead changes in the entropy/influence reduction. The original
directions still contribute p I(g)+(1-p)rN, and the Fourier marginal still
has entropy at least p H(g). The number of auxiliary bits is
O_{delta,u}(1+log N): the per-logical-bit block size can be bounded
uniformly in the tensor repetition because u stays above I(h)/(2n) for
the fixed input h. Hence the same amortization applies. The reference
itself has mean 1-r, its nonempty Fourier coefficients all have modulus r,
and its influence is r times its dimension. This is not just an arbitrary
compatible Boolean reference.

## Vanishing errors along counterexample sequences

The same estimates also give a sequential statement without choosing a rate
in terms of dimension. If FEI were false, take Boolean signs with ratios
R_j = H(h_j)/I(h_j) tending to infinity, and set delta_j = 1/sqrt(R_j)
for sufficiently large j. The tensor-padded signs have
u <= 1/R_j from H(g) <= N, so they eventually satisfy u <= delta_j/32.
For each j choose the tensor repetition large enough that the auxiliary
influence overhead is at most p I(g). The construction then gives
H(F_j)/I(F_j) >= R_j/(2+16/delta_j) >= sqrt(R_j)/18 while the maximum
relative squared derivative error is at most delta_j. Thus even the
assertion that **every** sequence with vanishing maximum error has bounded
FEI ratios is equivalent to FEI. This does not give any preassigned
vanishing error rate as a function of the final dimension.

## Comparison and review questions

* [Shmalo, *Fourier entropy of threshold functions and their compositions*,
  Section 8.4](https://arxiv.org/html/2610.16069v1) uses rare activation to
  preserve the FEI ratio (Proposition 8.9 and Corollary 8.10). Here rare
  activation is not presented as new. It does not itself imply even the
  first-derivative condition: each pivotal support of five-bit majority
  has six points. Under a one-point trigger its size remains six. Under
  tensoring with signs on disjoint blocks it is multiplied by a power of
  two. Its symmetric difference from a set of power-of-two size is at
  least the difference in their sizes; divided by the latter size this
  gives relative squared error at least 1/4 for any affine indicator.
  A character sign cannot reduce this support error. The
  extra assertion is relative affine approximation in **every** derivative:
  cyclic balancing regularizes the masked derivative cost, the independent
  parity pedestal gives each derivative an affine reference, and auxiliary
  parity gives references in the selector and trigger directions.
* [Potapov, *On the Fourier Entropy-Influence Conjecture for Boolean
  Plateaued Functions*](https://arxiv.org/abs/2609.21563) gives an exact
  positive result for plateaued functions. The condition here is on
  physical-space derivatives, not on every Fourier magnitude. In particular,
  this is not a claim about global Fourier-amplitude stability of plateaued
  signs. The common reference q in our construction does have perfectly
  flat nonempty Fourier magnitudes. The reduction shows that relative
  approximation to such a reference in every coordinate mixed-derivative
  norm, even simultaneously, cannot by itself give a stability proof of
  a dimension-free entropy bound without proving all of FEI.
* Please check whether the per-coordinate approximation conclusion already
  follows from a published regularization, and independently audit the
  three types of auxiliary derivatives and the order of the limits.
  No priority, optimal constant, or resolution of FEI is claimed.

The second finite check enumerates all 16 two-input signs and all mixed
orders in a nine-bit toy model using exact integer Walsh sums; its large
test gate probabilities do not implement the small asymptotic tolerance.

Run the finite regression with `python3 -E -B check_reduction.py` from this directory.
