# Fourfold binary adder entropy at order four thirds, in every dimension

Let P be any probability distribution on the binary n-cube, let the four input rows be independent copies with law P, and add over the integers in each coordinate. At Rényi order 4/3 the entropy of the output is at most n times the order-4/3 entropy of Bin(4,1/2). The independent fair coordinates attain equality. This is one order of Gu's Conjecture 5.4 for four summands, with no restriction on dimension or the input correlations. It does not establish other arities or the whole open order interval.

The proof extends the complex-evaluation strategy from TruthMines.AdderCube (three summands at orders 1<alpha<=2). TruthMines.ManyAdder gives all arities at alpha<1 but not this order. Gu's Remark 5.5 and Proposition 3.8 give the Shannon/collision endpoints. The manuscript and arithmetic certificate below have been checked by the author; independent review is pending.

## Choice of evaluation distribution

Put A=4^(1/3), B=6^(1/3), Z=2+8A+6B, and c=16/Z. Choose a symmetric random u with values 0 and +/-ir, with total mass rho at +/-ir. Put m2=c(B-1)/8, m4=1-cA, r^2=m4/m2, and rho=m2^2/m4. Exact arithmetic verifies m2,m4>0 and 0<rho<1. Then E[(Im u)^2]=m2 and E[(Im u)^4]=m4.

For an output count k in {0,1,2,3,4} define phi_k(u)=(1-u)^(4-k)*(1+u)^k. Let a_k=Re phi_k(ir), b_k=Im phi_k(ir). Up to a common change of sign for b, the first three entries are
a=(1-6r^2+r^4, 1-r^4, (1+r^2)^2),
b=(4r(1-r^2), 2r(1+r^2),0);
a is reflected evenly and b reflected oddly. The real mean mu_k=(1-rho)+rho*a_k equals c*binom(4,k)^(1/3). Indeed the three means are 1-6m2+m4, 1-m4, 1+2m2+m4, respectively c,cA,cB by the definitions.

For real output rows f, the squared L2 norm of T f=sum_k f_k*phi_k(u) has the real Gram representation given by the three rows sqrt(1-rho)*1, sqrt(rho)*a, sqrt(rho)*b. Change orthonormal coordinates in the first two rows to the mean direction (sqrt(1-rho),sqrt(rho),0) and its orthogonal complement. In these coordinates the dual row evaluates a unit vector (x,y,z) as mu_k*(x+y*v_k+z*w_k), where v_k=sqrt(rho(1-rho))*(a_k-1)/mu_k, w_k=sqrt(rho)*b_k/mu_k. Use the probability weights pi_k=binom(4,k)^(4/3)/Z, proportional to mu_k^4. Both signed means are zero: for v, pi_k/mu_k is proportional to binom(4,k), and sum binom(4,k)*phi_k(ir) is 16 by the binomial theorem. For w and every product odd in w, use reflection.

## The scalar dual inequality

Write m_jk=E_pi[v^j*w^k]. The seven outward integer-arithmetic bounds in the verifier are
m20<1/24, m02<8/25, |m30|<1/60, |m12|<1/10,
m40<1/50, m22<1/12, m04<2/5.
The remaining nonzero terms are fixed by the means and reflections above. The difference (x^2+y^2+z^2)^2-E_pi[(x+yv+zw)^4] is at least
(7/4)x^2*y^2+(2/25)x^2*z^2+(49/50)y^4+(3/2)y^2*z^2+(3/5)z^4
- (1/15)|x*y^3| - (6/5)|x*y*z^2|.
The first negative term is bounded by (x^2*y^2+y^4)/30; the second by (18/25)*x^2*y^2+z^4/2. Thus the difference is nonnegative, and strictly positive unless y=z=0 on the unit sphere. By ordinary finite-dimensional duality the desired norm is ||T||_(ell^(4/3)->L2)<=C=(sum_k mu_k^4)^(1/4). This value is sharp along the mean direction in the dual.

## Tensorization and the fair value

The complex Gram matrix of T is real because the measure of u is conjugation invariant. For real x,y, this implies ||T(x+iy)||_2^2=||T x||_2^2+||T y||_2^2. The real bound therefore extends to complex rows, since for p=4/3 the inequality ||x||_p^2+||y||_p^2<=||x+iy||_p^2 follows by the triangle inequality in ell^(2/p) applied to the two-vectors (|x_k|^p,|y_k|^p) and summed over k. Tensorize ||T|| by the triangle inequality in L^(2/p): for mixed variables, the L2 norm of an ell^p norm is at most the ell^p norm of the component L2 norms. Applying this after each one-coordinate bound gives ||T^(tensor n)F||_2<=C^n||F||_p.

For F=P^{*4}, evaluation factors, T^(tensor n)F=G(u_1,...,u_n)^4, with G=sum_x P(x)*product_j(1+(-1)^(1-x_j)*u_j) and independent copies of u. Symmetry gives E G=1. Jensen yields ||T^(tensor n)F||_2=(E|G|^8)^(1/2)>=1. Consequently sum_z F(z)^(4/3)>=C^(-4n/3)=(Z/16^(4/3))^n, the fair-binomial power sum. At order >1 this is precisely the upper entropy bound. No finite-dimensional grid search or probabilistic evidence enters this inference.

Reproduce the seven moment bounds with node verify_four_adder_four_thirds_moments.js. The rational bounds in the proof, not the printed decimal conversions, determine acceptance.

## An open interval of orders

The same construction also proves the inequality on an open order interval containing 4/3, without determining its width. For variable alpha replace A,B by 4^(alpha-1),6^(alpha-1) and let q=alpha/(alpha-1); the mean matching mu_k=c*binom(4,k)^(alpha-1), the weights pi proportional to mu_k^q, and the identities E v=E w=E vw=0 persist. All evaluation parameters remain well-defined by continuity and the strict inequalities at 4/3.

On the real unit sphere, the difference D=(x^2+y^2+z^2)^(q/2)-E|x+yv+zw|^q is strictly positive at alpha=4/3 away from the two poles y=z=0. At the poles it and its in-plane first derivatives vanish for all nearby orders. Its in-plane Hessian (holding x fixed) at (x,0,0) is q|x|^(q-2) times I-(q-1)diag(m20,m02), positive definite at q=4 since both second moments are strictly less than 1/3. The Hessian is continuous near these points (indeed q>2 locally). Thus small pole neighborhoods remain nonnegative by the second-order integral formula; the complement is compact and keeps positive margin by continuity. This extends the sharp operator inequality and the same tensorization argument to all orders sufficiently close to 4/3.
