# Parabolic angular waves in Newton's short-body rim

Hand-proof checkpoint, not a Ready submission. Let J_all and J_rad be
the unrestricted and radial infima for the unit disk and height M.
The construction below gives
liminf_{M -> 0+} (J_rad(M)-J_all(M))/M^3 >= 7 pi/1080,
using the radial upper savings bound in Truth Mines PR #720. It does
not determine the limit or the unrestricted minimizer.

Write M=L+L^2/2, x=(r-1+L)/L, y=theta/L. Put u=M on r<=1-L;
on the rim put u=M-Lx+L^2(-x^2/2+v(x,y)), with v(0,y)=v(1,y)=0.
For a smooth periodic v with uniformly bounded derivatives and
D^2 v <= (1-delta)I, the physical polar Hessian converges uniformly
to D^2 v-I. Indeed its entries are u_rr, u_rtheta/r-u_theta/r^2,
and u_thetatheta/r^2+u_r/r. At the join to the top the gradient jumps
only in the outward radial direction, from zero to -1+O(L); hence the
result is concave on every straight segment. The heights remain in
[0,M] for small L by negative radial derivative on the rim.
A period ell in y is realized by n_L=floor(2pi/(L ell)) waves,
using the rescaled period ell_L=2pi/(L n_L) -> ell; uniform strict
curvature margin is preserved.

The gradient square is 1-2Lw_x+L^2(w_x^2+w_y^2/r^2), w=-x^2/2+v.
Uniform Taylor expansion of its reciprocal resistance density and
multiplication by r=1-L+Lx show that the L^2 term involving v averages
to zero, since the boundary values of v vanish. In the L^3 term the
linear part is -v_x/2, which also integrates to zero. Thus the gain
over v=0, divided by L^3, tends to 2pi times the period average of
integral_0^1 (v_y^2-v_x^2)/4 dx. The v=0 savings are
pi(L-L^3/3)+O(L^4) by expansion, matching the PR #720 radial upper
savings estimate to order L^3.

Take v=A x(1-x) g(y), where g(y)=(y/ell)^2/2-1/24 on one centered
period, extended periodically. Write s=y/ell, z=1-2x, h=ell^2.
Away from the joins,
det(I-D^2v)=(1-A/12+A s^2)(1-A/(4h)+A z^2/(4h))-A^2 z^2 s^2/h.
It is bilinear in s^2,z^2, so test s^2 in {0,1/4}, z^2 in {0,1}.
At A=2 and h>3/4 each corner is strictly positive, and the first
diagonal is at least 5/6. The angular derivative has only downward
jumps at the joins, since A x(1-x)>=0; mollifying periodically
therefore preserves the strict matrix upper bound. Varying ell
slightly preserves it too. For any fixed h>3/4 take the short-body
limit with a fixed mollification, then let the mollification vanish
in W^(1,2), then h decrease to 3/4.
The period averages of g^2 and g_y^2 are 1/720 and 1/(12h).
The resulting averaged gain A^2/(1440h)-A^2/8640 tends to 7/2160.
Since L/M -> 1, multiplication by 2pi gives the claimed lower bound.

Current verification is hand derivation and rational integrals.
The next substantive step is a sharp uniform upper coefficient with
moving rim boundaries or an unrestricted compactness argument, not
merely improving the constants of one angular ansatz.
