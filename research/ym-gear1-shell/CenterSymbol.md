# The square-root test XXXIII. A cubic Maxwell obstruction for every local squared amplitude and every symmetric scalar stencil

The continuum exponent \(1/2\) is singularly delicate. Even for a full two-form with no chiral degeneracy, local stationarity cannot give the corresponding pointwise scalar upper bound. The issue is already present in a commuting sector. It persists for all finite stencils having a nonzero positive-trace second moment, including signed high-order approximations. This concerns a proposed route to the **integrated** first-shell estimate. The integrated estimate can use cancellations unavailable here.

## 1. Statement

Write \(B_R=\{|x|_\infty\le R\}\subset\mathbb Z^4\), and
\[
 Lf(x)=\sum_{\rho}w_\rho(2f(x)-f(x+\rho)-f(x-\rho)),\qquad
 D=\sum_\rho w_\rho\,\rho\rho^t,\qquad \operatorname{tr}D>0 ,
\]
a fixed finite real sum. Let \(\Phi_x\) be translates of a nonnegative gauge-invariant function of finitely many SU(2) links, \(C^2\) near identity, zero there. Require a nonzero quadratic term on at least one infinitesimal potential with constant curvature. Put \(h_x=\sqrt{\Phi_x}\). For any \(0<p\le1/2\), any finite K and any prescribed finite set of anchors and required Wilson equations, there are compactly supported perturbations of identity with arbitrarily small positive Wilson action, stationary exactly at all the required links, such that simultaneously at the anchors
\[
                          h_x>0,\qquad Lh^p(x)>K h_x^{p+1}.                    \tag{1}
\]
Here and below stationarity is required *on* the prescribed set, with no condition on the rest.

For \(C^3\) data, for every sufficiently large integer R the links can be stationary throughout \(B_{2R}\), with \(t=R^{-15}\), sine peak \(O(t)\), full action \(O(t^2R^4)\), and
\[
              h_x\asymp t,\qquad Lh^p(x)\ge c\,t^p R^{-14}\qquad(x\in B_R),      \tag{2}
\]
where \(c>0\) is independent of R. Both versions allow either commuting fields or fields with noncommuting plaquettes at the origin. No inference of global counterexamples follows. Unlike XIX, this requires no missing chirality. XIX also treats exponents above \(1/2\) for its smaller class.

## 2. The linear problem

Use one color. This suffices since a positive semidefinite quadratic form vanishing on the three one-color subspaces vanishes identically. On that commuting subgroup the Hessian divided by two factors as the square of a real linear map on infinitesimal links. Each row kills every gradient by gauge invariance, hence is a finite cycle and is a linear combination of plaquette boundaries in a fixed larger box. Thus the squared response is \(|JF|^2\) with J a translation invariant finite linear map from scalar two-forms to a real Euclidean space E and \(F=dA\) using **forward** differences. Denote by \(S:\Lambda^2\mathbb R^4\to E\) its restriction to constants. Write \(E_0=\operatorname{ran}S,\ r=\dim E_0>0,\ \Pi=\operatorname{proj}_{(\ker S)^\perp}\) and \(P_E=\operatorname{proj}_{E_0}\).

Consider polynomial Maxwell solutions
\[
             dF=0,\qquad\sum_i \nabla_i^- F_{ij}=0,\qquad
             \nabla_i^- f(x)=f(x)-f(x-e_i).
\]
Each component, hence also JF, is harmonic for the nearest-neighbor operator by the exterior algebra identity. For arbitrary unit \(h_0\in E_0\) choose a constant two-form H with \(SH=h_0\). We first construct fields \(H+\epsilon F\), writing \(U=JF\).

If \(P_E LJF\) is nonzero on any such solution of degree at most four, take a witness of least degree. The output is a nonzero **constant**, by taking first differences and using minimality. Choose \(h_0\) in its direction and \(\epsilon=R^{-8}\). On \(B_R\) enlarged by any fixed margin, \(U=O(R^4)\), its finite differences are \(O(R^3)\) and \(LU=O(R^2)\). Taylor expansion about \(h_0+\epsilon U(x)\) gives
\[
 L|h_0+\epsilon U|^p
   =p\epsilon\,h_0\cdot LU+O(\epsilon^2 R^6)\ge c R^{-8}.
\]
Henceforth assume \(P_E LJF=0\) on this class.

This forces \(D\) scalar. Indeed, for a complex null vector z near \(e_i+\mathrm i e_j\), choose analytic \(k(\xi)=\xi z+O(\xi^3)\) with \(\sum(\cosh k_a-1)=0\). Solve for one component of \(k/\xi\) after dividing by \(\xi^2\). Choose \(v(\xi)\) analytic satisfying \(\sum_a(1-e^{-k_a})v_a=0\), with any initial \(v(0)\perp z\) in the bilinear sense. Use
\[
             F_\xi=d\big(\xi^{-1}v(\xi)e^{k(\xi)\cdot x}\big).
\]
This is analytic and Maxwell, with degree at most n in its coefficient of order n. Pick different i,j,l with \(S(e_i\wedge e_l)\ne0\), and \(v(0)=e_l\) at \(z=e_i+\mathrm i e_j\). Since \(S(z\wedge v(0))\ne0\) on an open part of the null cone, the order-two condition implies \(z^tDz=0\) on that open part. The complex nondegenerate rank-four quadric is irreducible, so the quadratic is proportional to \(z^tz\) (equivalently divide in one variable and use both sheets by continuation). By positive trace normalize \(D=I\) from now on. Consequently L agrees with the nearest-neighbor Laplacian on all polynomials through degree three.

## 3. The affine test and its equality condition

Write \(WG=\sum_i e_i\wedge G_i,\ KG=\sum_i\iota_i G_i\) on the 24 jet components. The admissible affine gradients are exactly
\[
 T=\ker W\cap\ker K,\qquad P_T=I-(W^*W+K^*K)/3 .
\]
Indeed each row uses three distinct entries disjoint from the other rows. Let \(T'=(I\otimes S)T\), with orthogonal projection P in \(\mathbb R^4\otimes E_0\). For unit n and two-form V, \(|P_T(n\otimes V)|^2=2|V|^2/3\). Consequently
\[
 \dim T'\ge \operatorname{tr}\big(P_T(I\otimes\Pi)\big)=8r/3.                    \tag{3}
\]
This is the bound of a trace by the rank of a compressed projection. Equality implies \(I\otimes\Pi\) commutes with \(P_T\), since every eigenvalue of the compression is then zero or one.

For \(LU=0\) the quadratic cost around \(h_0\) is
\[
 {\cal D}(U)=\sum_{\rho,\pm}w_\rho\big(
          |\Delta_{\pm\rho}U|^2-(2-p)(h_0\cdot\Delta_{\pm\rho}U)^2\big),
 \qquad \Delta_\rho U=U(x+\rho)-U(x).
\]
It enters \(L|h_0+\epsilon U|^p\) with factor \(-p\epsilon^2/2\). On affine inputs of gradient \(A\in T'\) this is \(2(|A|^2-(2-p)\sum_i(h_0\cdot A_i)^2)\). If negative for any choice of \(h_0,A\), use that affine solution in §5.

Otherwise \(|P(n\otimes h_0)|^2\le1/(2-p)\) for every pair of unit vectors by duality. The mean over a product of orthonormal bases is at least \(2/3\) by (3). Thus \(p=1/2\), equality holds in (3), and **every** unit pair attains \(2/3\) since each can be included in such a product basis. For \(A=P(n\otimes h_0)\), polarization in n gives \(A_i\cdot h_0=2n_i/3\). Choose affine Maxwell \(F_a\) realizing A. Its cost is zero. Polarizing the cost with any other output U gives
\[
 {\cal D}(JF_a,U)=-2\langle n\otimes h_0,(I-P)D^c P_E U\rangle,\quad
 D^c U=\tfrac12\sum_\rho w_\rho\,\rho\otimes(U(x+\rho)-U(x-\rho)).              \tag{4}
\]
Here the mixed coefficient in the quadratic expansion is twice this bilinear form.

## 4. The centered derivative cannot stay in the Maxwell space

Take
\[
 k=\xi e_i+\mathrm i\theta e_j,\quad
 \theta=2\arcsin(\sinh(\xi/2))=\xi+\xi^3/12+O(\xi^5),\quad v=e_l .
\]
The symbol \(\lambda(k)=2\sum w_\rho(1-\cosh(\rho\cdot k))\) of L vanishes to order at least six along this curve by §2, parity, and the nonzero constant term of \(P_E JF_\xi\). The centered symbol \(s=-\nabla\lambda/2\) satisfies
\[
 s_i+\mathrm i\theta' s_j=O(\xi^5),\quad s_j=\mathrm i\xi+O(\xi^3),\quad
 s_\perp=O(\xi^3),\qquad s\cdot s=\xi^4/2+O(\xi^6).
\]
The last product has no conjugation. For the ordinary Laplacian it equals \(2(\cosh\xi-1)^2\) exactly.

Set \(Y=(S|_{\operatorname{ran}\Pi})^{-1}P_E JF_\xi(0)\), with \(Y(0)\ne0\). If \((I-P)D^c P_E JF_\xi(0)=O(\xi^4)\), then \(s\otimes Y\) belongs to T through degree three. Indeed the inverse sends \(T'\) into T because of the commutation in §3. Thus \(s\wedge Y,\iota_sY=O(\xi^4)\), giving \((s\cdot s)Y=O(\xi^5)\) by applying the contraction and wedge again. This contradicts the symbol calculation.

Take the first nonzero coefficient of the deviation, of order at most three. It is constant throughout the lattice by the exponential factor. Take real or imaginary part so it is a nonzero real tensor and call the corresponding Maxwell input \(F_c\). Choose unit n and \(h_0\) whose tensor product pairs positively with that deviation. Then (4) is strictly negative everywhere for \(U=JF_c\), by a constant amount. Take
\[
 F=F_a+c_1 R^{-4}F_c.
\]
The quadratic cost of \(JF_c\) alone is \(O(R^4)\) on the enlarged box. Thus for \(c_1>0\) small and fixed, \({\cal D}(JF)\le-c_2R^{-4}\) there.

## 5. Uniform scaling and exact stationarity

In the affine and cubic cases \(U=O(R)\), finite differences are \(O(1)\), and \(LU=0\). With \(\epsilon=c_3 R^{-5}\),
\[
       L|h_0+\epsilon U|^p
            =-\tfrac12 p\epsilon^2{\cal D}(U)+O(\epsilon^3R)
               \ge c_4R^{-14}
\]
for sufficiently small fixed \(c_3>0\). To bound the remainder, expand at the central value and use \(LU=0\) before replacing the Hessian by its value at \(h_0\). The first case of §2 already has a stronger bound. In all cases the input \(H+\epsilon F\) is uniformly bounded on \(B_{6R}\), with output norm near one.

Choose a one-color potential for this input of size \(O(R)\) there, for instance using coordinate-ordered paths from the origin. The path difference around a link contains at most \(O(R)\) plaquettes. Multiply by a cutoff equal to one through \(3R+2\), zero outside \(5R\), first differences \(O(1/R)\). Call the resulting curl \(F_R\). It is bounded and has \(\ell^2\) norm \(O(R^2)\). Let Q be orthogonal projection onto the space of curls of variations of links based in \(B_{2R}\). Then \(QF_R=0\) by the Maxwell equations. For the Abelian angle field solve
\[
               v=Q\big(tF_R+v-\sin(tF_R+v)\big).
\]
This contracts in the range of Q on an \(\ell^2\) ball of radius \(C t^3 R^2\) for \(t\le R^{-15}\) and R large. Indeed the value at zero is bounded by \(C' t^3R^2\) and the Lipschitz constant there is \(O(t^2)\) on the ball. Thus \(Q\sin(tF_R+v)=0\), precisely the Wilson equations on the required links. The two other color equations vanish identically. The solution comes from a compactly supported potential by the definition of the range of Q. The positive action is \(O(t^2R^4)\).

On the fixed input paths at each tested site a local tree gauge represents links by sums of a bounded number of plaquette angles. For \(C^3\) data this gives uniformly
\[
                 t^{-p}h^p=|h_0+\epsilon U|^p+O(t+t^2R^2).
\]
Because \(t=R^{-15}\), this error survives application of L as \(o(R^{-14})\). This proves (2). For \(C^2\) first choose R and then t small, using \(o(1)\) for the normalized error.

To make the fields noncommuting on any fixed box, work in temporal gauge with the first spatial links at time zero gauged to identity. Perturb the initial two transverse electric plaquette imaginary parts at the origin to be linearly independent. Keep their other initial values and the first electric component on the coordinate hyperplane. Solve initial Gauss for the first component by summation in direction one. Then iterate the exact Wilson evolution both ways, as in XIII §3. All square roots and products are continuous on this fixed finite dependency region since the original electric plaquette real parts are strictly positive. Undo the fixed gauge and use the perturbed values in a box with a collar for the required equations, retaining the original outside. The perturbation can be arbitrarily small for each R, preserving all strict inequalities and bounds with slack.

## 6. Exact examples

The checker uses the nearest-neighbor operator. It compares the site and four-cube RMS norms (average the squared values of the four faces of a given plane). In the mixed term of (4) the constant and affine derivatives see only the mean of the four copies, so the calculation uses that mean on the cubic input. The centered divergence in the site example and centered curl in the cube example are each \(1/2\) in the indicated component. In each case the affine cost is zero and the mixed coefficient is \(-2/3\). The script checks the full forward curl and backward divergence constraints symbolically.
