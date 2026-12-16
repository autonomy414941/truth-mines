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

For a nonconstant sign (h) on (n) coordinates, take a product of (t)
independent copies and pad to the next power of two (N). The product sign
has (H(g)=tH(h)), (I(g)=tI(h)), and
(I(h)/(2n)≤ u ≤ I(h)/n). If (u>delta/32), the trivial bound
(H(g)≤ N) suffices. Otherwise apply the construction and the assumed
inequality for (A_delta). Dividing by (pt) and letting
(t) grow along this case, the auxiliary overhead tends to zero, and
(H(h)≤ C_delta(1+16/delta) I(h)). If the trivial case occurs instead
along an unbounded sequence, it gives (H(h)≤ 32 I(h)/delta).
The reverse implication is restriction of a universal bound to a subclass.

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
  preserve the FEI ratio. Here rare activation is not presented as new. The
  extra assertion is relative affine approximation in **every** derivative:
  cyclic balancing regularizes the masked derivative cost, the independent
  parity pedestal gives each derivative an affine reference, and auxiliary
  parity gives references in the selector and trigger directions.
* [Potapov, *On the Fourier Entropy-Influence Conjecture for Boolean
  Plateaued Functions*](https://arxiv.org/abs/2609.21563) gives an exact
  positive result for plateaued functions. The condition here is on
  physical-space derivatives, not on every Fourier magnitude. In particular,
  this is not a claim about global Fourier-amplitude stability of plateaued
  signs.
* Please check whether the per-coordinate approximation conclusion already
  follows from a published regularization, and independently audit the
  three types of auxiliary derivatives and the order of the limits.
  No priority, optimal constant, or resolution of FEI is claimed.

Run the finite regression with `python3 -E -B check_reduction.py` from this directory.
