# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 19fcb847 rules out a quadratic-size merger of the cubic Sidon label and the slope coordinate for affine-subspace cluster labels. In (x,u,x^3+ux), any a,b in the label direction space with a!=b and ab a nonzero allowed tag creates a spurious four-cluster plane. The even-characteristic Kloosterman bound guarantees such a collision when P^2/q exceeds 2sqrt(q)+2, so a successful encoding in this particular family requires ambient size Omega(P^(8/3)). Finite arithmetic replay confirmed collision witnesses for 49 hyperplane/tag choices over F_256. Static gate passed.

This is a written obstruction to a specified family, not a global size barrier, and it does not cover non-affine label selections. Draft unchanged.
