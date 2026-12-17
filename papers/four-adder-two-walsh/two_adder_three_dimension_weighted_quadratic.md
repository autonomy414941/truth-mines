# Two summands, arbitrary law in dimension three: rectangle compensation

Let mu be the joint law of the first two bits, ν=mu*r for the conditional last-bit bias r. On sum cells set Q=mu*mu, U=mu*ν, V=ν*ν. For h=2, the earlier product-prefix reduction only needs U,V through their scalar inequality
P_alpha >= P_alpha(fair) - C_alpha s2 + D_alpha s1^2,
where P_alpha is signed power sum, s1=2U/Q, s2=V/Q, and
4 D_alpha >= C_alpha >0 for 0<alpha<=2, alpha!=1.
Thus sum Q^(alpha-2)(U^2-QV)>=0 proves fairing the final bit at
fixed arbitrary prefix. Shannon follows by continuity.

For a positive two-bit law, there is one collision cell, the center. Label diagonals by i=1,2. Put w_i=2 p_i+ p_i-, Q=w1+w2, a=w1/Q, b=w2/Q.
Put m_i=(r_i+ + r_i-)/2, d_i=(r_i+ - r_i-)/2 and u=m1-m2.
The center contribution is
Q^(alpha-1)(w1 d1^2+w2 d2^2)-Q^(alpha-2) w1 w2 u^2.
The other nonsingleton cells are the four edge pairs. Their contribution
is sum over all cross-diagonal pairs of (2 p_i p_j)^alpha (r_i-r_j)^2/4.
In pair i, let X_i=(p_i+^alpha + p_i-^alpha)/(2(p_i+ p_i-)^(alpha/2))>=1,
and l_i=(p_i+^alpha-p_i-^alpha)/(p_i+^alpha+p_i-^alpha) so l_i^2=1-X_i^-2.
Write X=X_1, Y=X_2, h=(ab)^(alpha/2)XY. Normalize energy by Q^alpha.
The total becomes
h (u+l1 d1-l2 d2)^2 + (h/X^2+a)d1^2 + (h/Y^2+b)d2^2 - ab u^2.
This is PSD exactly when
ab/h <= b(a+h)/(a X^2+h) + a(b+h)/(b Y^2+h).
Indeed minimize in d1,d2 by weighted Cauchy, getting minimal positive
energy for fixed u equal to h u^2/(1+l1^2/(X^-2+a/h)+l2^2/(Y^-2+b/h)),
then rearrange.

The RHS is increasing in h, and the LHS decreasing in h. Fix a,b,X,Y.
At alpha=2 one can realize them by choosing positive diagonal products
with ratio a:b and choosing independent diagonal ratios with the desired
X and Y (normalizing the four masses does not change any of these).
The alpha=2 inequality always holds by Parseval, since
sum (mu*ν)^2 >= sum (mu*mu)(ν*ν) from
|mu_hat ν_hat|^2 >= Re(mu_hat^2 conjugate(ν_hat)^2) pointwise.
Thus all alpha<=2 work because (ab)^(alpha/2) >= ab. Zero masses follow
by continuity, since both U and V are bounded in absolute value by Q.
Applying the arbitrary two-bit prefix result completes dimension three.
This is not a proof in arbitrary dimension: prefix rectangles can share
edge cells and larger collision cells are no longer single diagonal pairs.

The scalar inequality used in the first paragraph is derived in the
h=2 subsection of [the accompanying product-prefix note](product_prefix_one_conditional_coordinate.md).
Its pointwise derivation makes no assumption about the prefix. Gu,
[arXiv:1809.07364](https://arxiv.org/abs/1809.07364), Proposition 3.8
already proves the collision-order endpoint in all dimensions, and
Propositions 5.6 and 5.7 concern local behavior. The argument here
gives a global statement in three dimensions, not the dimension-free
assertion of Conjecture 5.4. Independent proof review is pending.
