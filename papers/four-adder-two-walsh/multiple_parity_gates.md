# Multiple conditional parity biases

Split the binary cube into fair reference coordinates x and z. Let
S_1,...,S_m be distinct nonempty subsets of the z coordinates, with
no XOR relation of length at most five among distinct sets. Suppose

    p/U = 1+g,   g(x,z)=sum_i chi_(S_i)(z) f_i(x),
    sum_i |f_i(x)| <= 1 for every x,

and E f_i=0 if |S_i|=1. For four iid summands at Rényi order 3/2,
uniform uniquely maximizes the output entropy in this class.
The number of terms and dimension are arbitrary. No Fourier-l1
bound is imposed on the functions f_i. If the pointwise sum is
at most 1/2 instead, the zero-mean assumptions may be dropped.

This advances a restricted case of
[Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21).
In particular it allows arbitrarily many conditional bits with
additive biases, and arbitrary overlapping, linearly independent
conditional parity characters. Linear independence is stronger
than needed; all relations longer than five are allowed.
It does not assert the conjecture for arbitrary joint conditional
laws, and does not include the unrestricted single-bit bias
extension in [parity_gated_bias.md](parity_gated_bias.md).

Use the same fair escort and A,B=-b,C,D=-A/3, likelihood ratio R,
and conditional products t_j as in that proof. Write r_i=|S_i|,
w_i=A^r_i ||T_sqrt(A) f_i||_2^2, u_i=||f_i||_2 and T=sum w_i.
Then E t_1^2=T, E t_1=E t_1^3=0, and
E R t_1=4(T+I), I=E t_1 t_3. Indeed any union of chosen label
occurrences contributing to such an average must have XOR zero
in the z block, since a column with odd occupancy averages to
zero. The absence of relations through length five eliminates
E t_1 t_2 and E t_1 t_4; for the four occurrences in I and in
E t_4, only four equal labels or two equal pairs survive.
The necessary length-five check arises specifically from t_1 t_4.

For the four equal labels in I, the special block contributes
D^r_i, so the existing complex conditional-probe bound controls
this term by (1/3) w_i u_i^2. For two different labels let i be
that of the probe, and j the label of the pair of true rows. In
the special block, coordinates exclusive to i have factor A
(probe–row), exclusive to j factor B (row–row), and those in the
intersection factor D (all four). Divide these by
A^(1/3), A^(2/3), and A, respectively, as the normalization
from w_i^(1/3) w_j^(2/3). Their absolute values are at most
A^(2/3), b/A^(2/3), and 1/3. Distinct nonempty sets yield a
product at most 1/9: if disjoint there is a coordinate of each
exclusive type and the product is at most b<1/9; otherwise
there is an intersection and an exclusive coordinate, whose
normalized bounds are each at most 1/3. There are three choices
of the true row sharing the probe's label. On the remaining
block the same conditional-probe Hölder estimate factors into
one probe L2 norm and three ordinary L2 norms. Thus

    |I| <= (1/3) sum_(i,j) u_i^(4/3) w_i^(1/3)
                                          u_j^(2/3) w_j^(2/3)
        <= (1/3) (sum u_i^2) T

by two applications of Hölder. This includes the diagonal.

For the quartic term on two distinct paired labels, normalized
by sqrt(w_i w_j), the special factors are b/sqrt(A) on each
exclusive coordinate and C/A on intersections. Since C/A<=b/sqrt(A),
both types are <=1, and there are at least two such factors for
distinct nonempty labels. Their product is at most b^2/A.
The quartic L4 bound on the remaining block yields the
u_i u_j factor. Accounting for all six pair placements gives a
coefficient 3 b^2/A per ordered pair. For four equal labels,
the bound is (C/A)^r_i <=3 b^2/A. Therefore

    |E t_4| <= (3 b^2/A) (sum_i u_i sqrt(w_i))^2
             <= (3 b^2/A) (sum_i u_i^2) T.

The inputs satisfy sum u_i^2<=1, or <=1/4 in the small-bias case.
With the zero-mean assumptions, every odd input Fourier degree
is at least three, and E t_2 >= -(b/A)^3 T. Use the Fenchel test
1+t_1 as in the single-gate proof. The gain divided by T is at
least 4-3/2-9(b/A)^3-(3/2)(3 b^2/A)>0. In the small-bias case
use 1+2t_1 and E t_2>=-(b/A)T to obtain
6-9(b/A)-(4+(3/2)(3 b^2/A))/4>0. These strict inequalities
hold with b/A<.484 and 3 b^2/A<.129. The verifier
verify_parity_gated_bias.py checks the scalar constants using
exact rational arithmetic; the factorization and dimension-free
argument here are a prose proof that has not yet been independently
reviewed.
