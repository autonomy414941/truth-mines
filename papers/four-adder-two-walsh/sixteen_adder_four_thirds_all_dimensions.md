# Sixteen iid summands: order four thirds, all dimensions

For sixteen iid samples from any common probability law on the binary n-cube, the coordinatewise integer sum has order-4/3 Rényi entropy at most the fair cube's value, for all n. It also holds for a non-explicit open interval containing order 4/3. This is the fixed h=16 case of [Gu, Conjecture 5.4](https://arxiv.org/abs/1809.07364), not a general order or arity theorem. The proof uses exact integer checks, not Lean; independent review is pending.

## Eight moments and contact

Use the Krawtchouk coefficients, binomial escort and evaluation normalization of the twelve/thirteen-summand note. Set h=16 and let m_j=(-1)^j E_pi[K_(2j)]/binom(16,2j), j=0,...,8. Choose two four-point off-axis rings symmetric in both coordinate signs, each weighted uniformly internally. Their (total mass, squared radius, cosine of twice the offset from the imaginary axis) are:

- (448335516/10^16, 1243143286/10^9, 851729214/10^9);
- (126876100/10^16, 1665709806/10^9, 976333524/10^9).

Subtract the signed even moments of both rings, forming M_j. Compute four-node Gaussian quadrature of the normalized moments b_j=M_(j+1)/M_1, j=0,...,7. If x_i>0 are the roots of the monic orthogonal quartic and l_i the quadrature weights, assign mass M_1 l_i/x_i to the two pure imaginary points of squared radius x_i, split equally. Put the rest of M_0 at zero. Quadrature through degree 7 supplies exactly M_j for every j=1,...,8, and the atom at zero supplies M_0. All root brackets and masses have strictly positive verified signs. The phases match all sixteen evaluation means because odd moments vanish and every even moment agrees. The parameters, weights and contact remain continuous as the order varies near 4/3 with both off-axis rings fixed.

## Reflection-block certificate

For each conjugate group record the real and imaginary evaluation multiplied by the square root of its total group mass. The zero atom contributes only its real component. There are seventeen coupled real coordinates. Count reflection fixes the pure-group real coordinates and negates the imaginary ones; within each off-axis ring it swaps the real rows and swaps-and-negates the imaginary ones. Their normalized sum/difference coordinates give nine even and eight odd coordinates. A Householder map in the even part sends the weighted mean to the first unit vector. Divide each evaluation by its contact mean mu_k. The resulting rows are (1,v_k) and E_pi v_k=0, as in the fifteen-adder calculation.

At conjugate order 4 the normalized deficit is (x²+||y||²)^2−E_pi(x+y·v_k)^4. Its pure x^4 and x^3*y coefficients vanish, and every coefficient of odd total degree in the eight odd coordinates vanishes. Use all x*y_i and y_i*y_j with i≤j, split by reflection. The blocks have sizes 80 and 72, and coefficient matching gives 2,436 groups. A rounded numerical search supplies an untrusted seed on the 10^-13 grid. The verifier projects exactly onto each coefficient sum, encloses the resulting entries, and proves positive definiteness via 152 positive Bareiss pivots of symmetric row-radius lower bounds. Thus the full quartic comparison holds globally. Strict transverse Hessian and strict off-mean domination give an open interval of conjugate orders by continuity and compactness.

The evaluation norm tensorizes because the conjugate-symmetric kernel has real Gram, allowing complex intermediate arrays and mixed-norm iteration. Applied to P^{*16}, the evaluation is G^16 with EG=1. Jensen gives the sharp fair-input lower bound on its output power sum, equivalently the claimed entropy upper bound for order above one.

Reproduce with `node verify_sixteen_adder_four_thirds.js`. The SOS search and its eigenvalues are not trusted by the verifier. Independent review of the reduction and exact computation is pending.
