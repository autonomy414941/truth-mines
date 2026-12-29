# Broad Wilson probes IV. An extensive lower bound on the physical thermal trace from conditional information

This upgrades the one-excitation test of III to a volume estimate for the periodic, isotropic four-dimensional SU(2) Wilson law. The only weak-coupling input is the comparison proved in I, II. We do not assume clustering, independence of separated subboxes, or any bound on the multiplicity of low excitations.

## 1. Result

On spatial sides \(v=(v_1,v_2,v_3)\), let T be the physical transfer normalized by its largest eigenvalue and \(T_0\) its restriction to zero electric flux, including the ground state. There are absolute \(b_1,c_1,c_2,C>0\) such that, writing \(|v|=v_1v_2v_3\),
\[
 b\ge b_1,\quad 1\le t\le c_1(b/\log b)^{5/28},\quad \min v_i\ge C t^{7/5}
 \quad\Longrightarrow\quad
 \boxed{\quad \log\operatorname{Tr}T^t\ \ge\ \log\operatorname{Tr}T_0^t
                    \ \ge\ c_2\,|v|/t^3.\quad}                                \tag{1}
\]
All sides and times are integers. In particular the physical replica defect
\[
 A_p(t,v)=\log Z(t,v)-p^{-1}\log Z(pt,v)
                 \ \ge\ (1-1/p)c_2 |v|/t^3,\qquad p\ge2 .
\]
Indeed the ground terms cancel and the ground-normalized trace decreases in time. Also the infinite spatial pressure at temporal length t, minus the all-large pressure, is at least \(c_2/t^4\), by dividing (1) by \(t|v|\) and using monotonicity of the ground pressure in the spatial sides to the common infimum.

Constants here may be very small. This is a **lower** bound on thermal corrections in the pre-crossover regime. The upper bound needed for a weak trigger at much larger t is open. There is no assertion that the sides \(v_i=t\) satisfy (1).

## 2. A local experiment

Let R be large. Use the centered-time reading \(O_i=e^{-|V_i|^2}\) of III at many spatial centers \(x_i\), at time zero. Generate binary variables \(U_i\) with success probabilities \(O_i\), using independent coins conditional on the field. Generate \(Y_i\) in the same way at time \(20R\), with fresh coins. The construction takes place on the vacuum cylinder by taking a sufficiently long periodic time to infinity first. We will have
\[
 \operatorname{Cov}(U_i,Y_i)>a,\quad a=10^{-73},\qquad
     \mathbb E|\mathbb E[U_i\mid U_{<i}]-\mathbb E U_i|<a/2.                   \tag{2}
\]
The second estimate will be uniform in the number of previous points. It does not claim a worst-case estimate given each value of the conditioning data.

Here is a helpful adjustment of the comparison scale. Fix \(A\) sufficiently large and use
\[
 b/\log b\ge (A R)^{28/5},\qquad h=\lfloor c (A R)^{7/5}\rfloor,\quad
            \min v_i\ge4h,\quad H=\lfloor h/100\rfloor
\]
where c is from I. This h is allowed by I even for b arbitrarily large at a given R. With \(e^2=\log b/h,\ \epsilon=b^{-1/2}\), the errors of II still hold in their unspecialized form (II (1)–(6)). In fact
\(\epsilon R^{7/2}e\le C A^{-7/2}\), the cutoff error \(R^2(R/H)^8=O_A(R^{-6/5})\), and all other terms vanish uniformly as \(R\to\infty\). For \(\epsilon R^4 e^2\) use that \(\log b/\sqrt b\) decreases at large b, with \(\log b=O_A(\log R)\) at the smallest allowed b. This proves the first assertion of (2) for A and R large enough by exactly the compact-argument integration in III. All estimates to follow can also be proved first in finite time and passed to the vacuum limit for each finite spatial box.

## 3. A derivative at a distant center

Fix i. For a scalar linear combination \(X_f\) of the three components of \(V_i\) with coefficients in a compact set, take the corresponding divergence-free derivative \(D_a\) of II rooted at i, here using a for its 1-form (distinct from the numerical bound in (2)). For a different center j at periodic spatial distance r, write \(u=1+r/R\). Uniformly in j,
\[
                  \|D_a O_j\|_1\le C_{\rm compact}
                               [u^{-12}+\epsilon R^2 u^{-10}].                 \tag{3}
\]
Use periodic maximum distance. If the path and face support of j misses the support of the derivative the expression vanishes. Otherwise all required links fit in radius \(3H\) about i for large R. For edges near that support of j, (2) of II and one further unit difference of the kernel imply
\[
 |a_l|\le C R^{-1}u^{-11},\qquad |\nabla a_l|\le C R^{-2}u^{-12}.
\]
In the near zone for the second estimate, put the extra difference on the sampled smooth test to avoid the absolute sum of the second Green differences. In the far zone the eight cancellations apply also to the differentiated kernel. The derivative of the cutoff costs \(O(1/H)\) at distance comparable to H.

In the frame of j the coefficients of the original link variation are rotated by the relative frame at each tail. Across one edge the difference of these rotations is bounded by a constant times the sum of the two tree-link chords in the frames of i and j. This follows by writing the link gauge transformation at both endpoints and using unitarity. Hence that difference is \(O_{L^1}(\epsilon R u)\) by the elementary strip bounds. On a face the constant part of the variation at identity links cancels between parallel edges. Telescoping the true j-frame links therefore bounds the raw derivative of each scaled imaginary face by
\[
 C[R^{-2}u^{-12}+\epsilon u^{-10}]\quad\text{in }L^1 .
\]
Differentiating the j-frame path adds at most \(C\epsilon u^{-11}|F_p|\) per face since it has length \(O(R)\). Sum against a test with \(\ell^1\) norm \(O(R^2)\), and use the bounded derivative of \(v\mapsto e^{-|v|^2}\). This proves (3). In particular it does not require the two frames to be close by a single deterministic rotation.

## 4. Conditioning on an arbitrary number of binary outputs

Choose a rectangular grid of centers with cyclic spacings at least \(D R\), where D will be a large fixed integer. For example take \(\lfloor v_k/(D R)\rfloor\) points on axis k spaced \(D R\) apart with the excess in the last gap. For large R this gives \(n\ge |v|/(2D R)^3\). For any function B of the earlier binary outputs bounded by one, let \(B_*\) be its conditional mean given the links. It is a multilinear function of the earlier probabilities with every first partial bounded by two, by taking the difference of the expectations with that output fixed at 1 and 0. Thus
\[
          \|D_a B_*\|_1\le 2\sum_{j<i}\|D_a O_j\|_1\le C_{\rm compact} D^{-10}. \tag{4}
\]
Indeed the grid has \(O((s+1)^2)\) points in a shell of width DR at distance \(s D R\), by disjoint small cubes or counting coordinate intervals. We used \(\epsilon R^2\le1\).

Repeat the characteristic-function calculation of II with \(B_* e^{itX_f}\), \(0\le t\le1\). Only one extra term \(\mathbb E e^{itX_f}D_a B_*\) occurs. The initial value is now \(\mathbb E B_*\). Solving the same linear equation and subtracting the estimate with no B gives
\[
  |\operatorname{Cov}(e^{iX_f},B_*)|
       \le C_{\rm compact}\left[\mathcal E +D^{-10}\right],
\]
where \(\mathcal E\) is II (1) with the h above. Integrate against the three-dimensional normal of covariance \(2I\) to obtain the same conclusion for \(O_i\) up to an arbitrarily small tail error. Choose the compact set first, then A and D, then R large. This gives \(|\operatorname{Cov}(U_i,B)|<a/2\) uniformly over B, since the coin for i is fresh. Taking B the sign of the conditional bias proves the second assertion of (2). All derivative estimates used only unconditional moments, even though the conclusion controls prediction from the whole binary past.

## 5. Information and the physical trace

Write information in nats. With \(W_i=U_{<i}\), (2) gives
\[
 \mathbb E\operatorname{Cov}(U_i,Y_i\mid W_i)
      =\operatorname{Cov}(U_i,Y_i)
        -\operatorname{Cov}(\mathbb E[U_i\mid W_i],\mathbb E[Y_i\mid W_i])
          >a/2 .
\]
The conditional covariance is the discrepancy on the event that both bits equal one. Pinsker's inequality, Jensen and the chain rule give
\[
 I(U^n;Y^n)\ge\sum_i I(U_i;Y_i\mid W_i)
       \ge 2\sum_i(\mathbb E\operatorname{Cov}(U_i,Y_i\mid W_i))^2
       \ge n a^2/2 .                                                           \tag{5}
\]

For clarity, the other direction uses actual transfer eigenvalues. The two groups of slab variables are separated by the spatial slices at \(5R,15R\). In the vacuum Markov representation the conditional laws of the past and future outputs given their respective endpoints are probability kernels. The Wilson transfer before ground normalization is spatial half-weights times the temporal kernels times spatial half-weights, with the gauge average from temporal links. If \(\Omega\) is the unit positive ground vector in spatial Haar measure \(\mu\), the stationary measure is \(\nu=\Omega^2\mu\) and the endpoint joint density relative to \(\nu\otimes\nu\) is
\[
                  T^{10R}(x,y)/(\Omega(x)\Omega(y)).
\]
One may extend the physical operator by zero on the orthogonal complement in full spatial \(L^2(\mu)\). The past and future kernels are gauge invariant and **separately invariant under spatial electric center rotations of their own endpoint** by changing variables in that half of the cylinder. The center is a symmetry of the action and the positive simple ground vector, and all the readings are unchanged. Therefore the same output law is obtained by averaging the endpoint joint distribution independently in x and y over these rotations. Its density is the same expression with \(T_0^{10R}\) in place of \(T^{10R}\). This is still a nonnegative density with unchanged marginals by the averaging.

Use data processing, then Jensen under this joint distribution, to bound (5) above by the log of the squared density integral against \(\nu\otimes\nu\). The result is **exactly**
\[
                         \log\operatorname{Tr} T_0^{20R}.
\]
Together with the packing count this proves (1) for \(t=20R\). Given arbitrary t take \(R=\max(R_0,\lceil t/20\rceil)\) for the fixed sufficiently large \(R_0\). Monotonicity of the positive heat, decreasing \(c_1,c_2\), and increasing C and \(b_1\) as needed prove the stated result including small integers. No exponential mixing hypothesis has entered in obtaining the extensive lower bound.

The script checks the exponents, a packing count and small finite information examples. The finite examples illustrate the entropy inequalities and are not input to the proof.
