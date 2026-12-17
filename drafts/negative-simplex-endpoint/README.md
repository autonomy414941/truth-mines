# Endpoint tetrahedral Hessian checkpoint
For pointed cones in R^3, the leading same-label Gaussian agreement
coefficient as correlation tends to -1 is, up to a common constant,
the integral of exp(-|x+y|^2/4) over each cone squared, summed over cells.
This follows by scaling both x and y by sqrt(1-t) at correlation -t.
For a cone with invertible ray matrix U its integral is
det(U)^2 times the positive-orthant integral of
(z1 z2 z3) exp(-|Uz|^2/4), by taking the sum of the two coordinate vectors.

For the standard tetrahedral fan use the columns of U=J-2I and the
four even sign patterns. Let X have normalized even-sign and
coordinate-permutation invariant density obtained by pushing forward
and summing those integrands. Its radius has E|X|^2=12 and E|X|^4=192
by radial homogeneity. For a symmetric trace-zero H, deform the fan
by exp(sH); the normalized second derivative is
E[(X^T H X)^2/4-X^T H^2 X]. Signs and permutations cancel mixed
diagonal/off-diagonal and distinct off-diagonal terms. For
H=diag(1,-1,0) this is 24-3b/2 and for H12=H21=1 (others zero)
it is b-8, where b=E[X1^2 X2^2]. The first derivative vanishes by
symmetry and trace zero. Rotation and scale do not change the coefficient.

Write z=r p, p1+p2+p3=1, and R=4 sum p_i^2-1>=1/3. Radial integration
gives b=192 N/D for
D=integral p1 p2 p3/R^3 and
N=integral p1 p2 p3 (1-2p1)^2(1-2p2)^2/R^5.
The checker covers the simplex with 1024^2 equal-area triangles.
Coordinates of each triangle lie between the reported integer
grid endpoints, in units 1/1024. It bounds every factor on that box
and rounds only outwards. Common area and scaling cancel in the
ratio. The integer inequalities give 8<b<16.

This is a local endpoint statement restricted to linear deformations.
It does not establish finite-correlation stability or arbitrary
partition optimality. Intermediate checkpoint, no PR.

## Transfer to finite correlations near -1

At correlation -t the scaled kernel is exp(-(|a|^2+h|b|^2)/4),
where a=u+v, b=u-v, h=(1-t)/(1+t). In each regular cell the ray
angle to its axis has cosine 1/3, so |b|<=|u|+|v|<=3|a|.
Differentiation under the integral near identity is justified by
polynomial domination against an exponentially decaying function
of |a|^2, since the deformations have singular values bounded below.
For ||H||op<=1 put r=|a|. The Hessian integrand, relative to the endpoint
weight exp(-r^2/4), is
[((a^T H a+h b^T H b)^2)/4 - a^T H^2 a-h b^T H^2 b] exp(-h|b|^2/4).
Its difference from h=0 is bounded by
h[((18+81h)/4+9/4)r^4 + 9r^2 + 9r^6/16].
Indeed the polynomial difference is at most
h[(18+81h)r^4/4+9r^2], and the endpoint polynomial has absolute
value at most r^4/4+r^2 while 1-exp(-h|b|^2/4)<=9hr^2/4.
The radial moments of order 2,4,6 are 12,192,3840, respectively.
For 0<h<=10^-5 the normalized error is less than 0.036.
The grid bound b<15.936 makes the endpoint diagonal mode greater
than 0.096, and b>13.237 makes the endpoint off-diagonal mode greater
than 5.237. The same symmetry argument for every h gives stationarity
and separates the two Hessian modes. Thus the regular tetrahedron is
a strict local minimum modulo rotations and uniform scale among its
invertible linear deformations for 0<(1-t)/(1+t)<=10^-5. This concerns
the actual probabilities, not only their endpoint coefficient, but
still makes no claim about nonlinear variations or global optimality.
