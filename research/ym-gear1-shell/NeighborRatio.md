# The square-root test XLII. Two-sided neighbor control for the positive weight and a ratio above two within the action budget

We bound the single and paired neighbor ratios of the function in XLI, using a finite set of dual coefficients. The lower bound for the **sum** in each axis yields a positive coefficient even where the individual ratio drops below one half. The second part shows why the individual ratio cannot simply be assumed above one half from the scalar hypotheses.

## 1. Bounds independent of the boundary values

Write \({\cal L}\Phi(x)=\sum_{y\sim x}(\Phi_x-\Phi_y)\), and let \(\Phi>0\). For every coordinate direction put \(r_\pm=\Phi(x\pm e_i)/\Phi(x)\). If \(0\le {\cal L}\Phi\le1.55\,\Phi\) in the box of radius seven around x in the maximum norm then the following upper, sum and difference bounds hold. The single-ratio lower bound uses the same box condition centered at the neighboring point.
\[
 \boxed{\quad 1/2.592<r_\pm<2.592,\qquad
         1.005< r_++r_-<3.162,\qquad |r_+-r_-|<2.125.\quad}                     \tag{1}
\]
Only positivity is needed at the exterior points used by the box equations. All bounds apply on the full lattice in XLI §5 since \(8\gamma(.3195)/.998<1.55\).

For the proof center at zero and use the first coordinate axis. Given \(b=(b_0,b_+,b_-)\), let \(P_b=b_0\delta_0+b_+\delta_{e_1}+b_-\delta_{-e_1}\). The attached certificate constructs an integer function T supported in the box satisfying
\[
          {\cal L}T-1.55(T)_+\ \ge\ 10^{15}P_b
\]
with strict inequality at every interior test site including the boundary of the box. The four triples b are
\[
   (-2592,1000,0),\quad (-2125,1000,-1000),\quad
   (-3162,1000,1000),\quad (1005,-1000,-1000).
\]
Multiply by \(\Phi\) and sum. The left sum is nonpositive by the bounds on \({\cal L}\Phi\). Permutations, reflections and the noted change of center give (1).

The verifier represents a site by its signed first coordinate and the ordered absolute values of the other three. It computes the eight adjacent representatives with multiplicities. The search for T uses integer iteration, with a small positive forcing term and an overrelaxation after the initial sweeps. No convergence assertion enters the proof. The last two tests require strict negativity of T on the boundary, ensuring \({\cal L}T\ge0\) outside, and the strict integer inequalities at all \(15\binom{10}{3}=1800\) representatives. The smallest four residuals after multiplying by 1000 are respectively \(6847843400,6961400000,7017815000,6849336150\).

## 2. The budget does not give ratio two

Here we use the actual scalar equation of XLI §5 with \(a=.999\). Define
\[
 X=\{x\in\mathbb Z^4:x_1\le0,\ (x_1+1)^2+2(x_2^2+x_3^2+x_4^2)\le4\}.
\]
Take \(w=1.54,\ p=aw/(8+aw)\). Use \(u=\sqrt6\,2p\sqrt{1-p^2}\) on X, zero elsewhere. The set has 34 points, \(2p\sqrt{1-p^2}<.3195\), and
\[
        \sum u^2(1+u^2/24)<24\pi^2/11 .
\]
Thus XLI applies and the unique solution of \({\cal L}\Phi=w{\bf1}_X\Phi\), differing from one by a finite-energy function in the energy completion, satisfies
\[
                         \Phi(0)>2.0313\,\Phi(e_1).                              \tag{2}
\]
This witness concerns arbitrary scalar potentials subject to the budget. It does not realize the potential by Wilson plaquettes or claim an example of global stationarity.

Here is the proof of (2). Let \(G\) be the lattice Green function, \(p_n(d)\) the n-step probability from zero to d of a nearest-neighbor simple random walk, and M a positive even integer. Write
\[
   K(d)=\tfrac18\sum_{n<M}p_n(d),\qquad
   G(d)=K(d)+C-E_d,\quad C=G(0)-K(0),\qquad
   0\le E_d\le |d|^2 p_M(0)/8 .
\]
In fact with \(\lambda=\tfrac14\sum_i\cos\theta_i\),
\(E_d=\tfrac18\int\lambda^M(1-\cos(d\cdot\theta))/(1-\lambda)\) for normalized measure. The integrand is nonnegative. Average over coordinate signs, use \(1-\prod\cos(d_i\theta_i)\le\sum_i(1-\cos(d_i\theta_i))\), and then \(1-\cos(n t)\le n^2(1-\cos t)\). Permutation symmetry gives the result.

By the Green representation \(\Phi=1+wG*({\bf1}_X\Phi)\). This follows from the energy solution for a finite source. Divide by \(1+w C\sum_X\Phi\), a common positive factor, to get
\[
                Y=1+w(K-E)*({\bf1}_X Y).
\]
Using a common factor avoids any need to estimate C. Restrict the system to X and \(e_1\). There are nine orbits under the transverse symmetries. The certificate at \(M=256\) brackets the nonnegative matrix in this system by \(A_\pm\) using the two bounds on E. Only the source columns of X occur. Nonnegative entries of the lower matrix are verified directly. It constructs positive vectors \(l,h\) satisfying
\[
                l\le1+A_- l,\qquad h>1+A_+ h .
\]
The second inequality gives operator norm less than one in the maximum norm weighted by h. Positive iteration now yields \(l\le Y\le h\). The ratio \(l_0/h_{e_1}=48210094033275/23733176357606\) proves (2).

For reproducibility, in two dimensions the number of n-step walks ending at \((a,b)\) is
\(\binom{n}{(n+a+b)/2}\binom{n}{(n+a-b)/2}\) with out-of-range or nonintegral lower arguments giving zero. This is the change to the two independent signs along the diagonals. Split the four axes into two pairs and convolve the two counts with the binomial choice of times for the first pair. This gives the integer \(8^n p_n(d)\) used by the verifier.

Run harratio.py, standard Python. It checks both the budget witness and all four dual tests with integer or rational arithmetic.
