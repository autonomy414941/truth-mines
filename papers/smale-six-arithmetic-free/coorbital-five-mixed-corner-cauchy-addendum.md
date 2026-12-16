# Cauchy enlargement of the zero-weight corner

The [second-order corner certificate](coorbital-five-mixed-zero-mass-corner-addendum.md)
excluded only a rectangle of approximate half-width 3e-11 about
`d*=1-sqrt(2)`. The same contact is now excluded for
`max(|Re(d)-d*|,|Im(d)|) <= 1/250000`.
This expands the verified neighbourhood by over five orders of
magnitude. It does not certify the rest of the intermediate annulus.

Retain the signed phase tests G and the real direct-energy test E
of the previous note. Root tubes on a rectangle containing
`|d-d*| <= 1/10000` label the stationary projection sheet and the
three triplet roots holomorphically. Strict Rouche counts, disjoint
disks and containment of the exact central roots identify the
branches; the candidate seeds themselves are not proofs. The
outward checks exclude the other two projection sheets and both
minority tests for the real-root label on the smaller rectangle.

For the exceptional sheet let x and y vary independently in
complex disks of radius `rho=1/20000`; put `u=x+i y` and
`v=x-i y`. Thus both `|u|, |v| <= 1/10000`. Extend each
conjugated factor by replacing it with its conjugate-coefficient
holomorphic function of v. For instance the continued weight normal
is `(w_j(u) w_k*(v)-w_k(u) w_j*(v))/(2i)`, with star denoting
coefficient conjugation at the real centre d*. This gives holomorphic
extensions of G and E jointly in x,y. Triangle bounds from the
validated root tubes give `|G|<.074` and `|E|<.006` on that
polydisk. The energy denominator never vanishes there. The existing
real-axis permutation identity makes E odd in y, hence its series is
divisible by y. Reflection also swaps the two remaining minority
labels, so only two phase series need explicit calculation.

The verifier computes the total-degree-eight jets exactly over
Q(sqrt(2),i). For a remainder of total degree at least nine,
the multivariable Cauchy estimate bounds every coefficient of degree
n by `M/rho^n`, where M is the relevant supremum bound. There are
n+1 monomials of total degree n. On the target square of radius r,
the omitted terms therefore have normalized bound
`(M/r^m) q^9(10-9q)/(1-q)^2`, with `q=r/rho`.
Here m=1 bounds the error in G divided by
`s=max(|x|,|y|)`; m=2 bounds the error in E divided by
`|y| s`, using divisibility by y. These bounds at radius r also
apply to smaller s by monotonicity of each nonnegative power.

Combining exact coefficients and the tails gives
`|G-G_x(0)x-G_y(0)y| < .01 s` away from the origin, with
`|G_x(0)|<.5` and `|G_y(0)|>1.05`. A phase zero off the real
axis forces `s=|x|` and `|y|<|x|/2`. Likewise
`|E/y-E_xy(0)x|<.57 s` while `E_xy(0)>.96`, so its energy
cannot be real at a phase zero. The real-axis certificate is unchanged.

Replay `python3 verify-coorbital-mixed-corner-cauchy.py` with
SymPy and Node.js. This is an author verification, not independent
review and not a proof of arbitrary-positive-mass six-body finiteness.
