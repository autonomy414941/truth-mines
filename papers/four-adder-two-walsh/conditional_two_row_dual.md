# A conditional two-row Hölder witness for the four-adder at order 3/2

## Statement and scope

Let U be uniform on the binary n-cube, and write an arbitrary input
density as g = p/U = 1 + sum a_S chi_S, summing over nonempty coordinate
sets. Put W = sum |a_S| (17/20)^|S|. If W <= 7/200, uniform maximizes the
order-3/2 Rényi entropy of the four independent identically distributed
coordinatewise integer sums, with equality only if p=U.
Alternatively, with unweighted M = sum |a_S| and minimum nonzero
degree L, the same conclusion holds if

    4 (61/100)^L (20 M + 15 M^2 + 6 M^3 + M^4) < 12 - 18/2^L.

Neither condition requires independence of the Walsh supports, and
the second allows M well above one. For example M=4 and L=12 suffice.
The weighted condition gives all sufficiently long disjoint-block
parity lifts of any fixed input; it does not transfer back to the
original law. Neither statement solves unrestricted correlated inputs.

The target is [Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21);
Gu's Proposition 3.8 treats order two, not order 3/2. The original
[Ajjanagadde–Polyanskiy paper](https://gajjanag.github.io/doc/allerton15_renyi.pdf)
addresses the binary adder and the distinction between the Shannon and
Rényi objectives. Other results in this draft already apply to, e.g.,
bounded unweighted Fourier mass under various assumptions, single
parities, or centrally symmetric inputs. The point of the present
argument is the same explicit test for arbitrary overlapping short
relations and potentially large unweighted mass, under a spectral
size condition. It is independent of the reflection Gram proof.
We request early review of the six-replica reduction and scope, not
verification of a full solution.

## The dual reduction

Let Q0=U^{*4}, P=p^{*4}, and Z=sum Q0^(3/2). Write nu=Q0^(3/2)/Z and
R=P/Q0. Given the sum Y of four fair rows, put
phi(Y)=E[g(X1)g(X2) | Y]. Set N=E_nu R phi and D=E_nu phi^3.
Hölder gives (E_nu R^(3/2))^(2/3) >= N/D^(1/3).
Here D>0 because g is nonnegative and nonzero and there are fair row
tuples with both first rows at a positive input. It is enough to show
3N-D-2>0, since N>=0 and N^3>=3N-2.

Both N and D are expectations of six replica densities. For N,
conditional on Y, take all four fair rows and the first two of an
independent conditional fair four-tuple. The first four densities
satisfy E[product of their densities | Y]=R(Y).
For D, take three conditionally independent pairs from such four-tuples.
In both cases the columns are independent. For one column let y be
its count, m=1-y/2, b=(4m^2-1)/3, c=(-1)^y, and note that the
unnormalized tilted count law is (1,8,6 sqrt(6),8,1). Conditional
joint sign moments for i selected rows of an original four-tuple
are (1,m,b,mc,c)[i]. For N multiply this by (1,m,b)[j] for the
selected count in the new pair, then average over y. For D average
the product of three pair factors. Every odd-size moment vanishes.

## Fourier bound

Put A=E_nu m^2=1-sqrt(2/3), B=E_nu b=(4A-1)/3, and
T=sum a_S^2 A^|S|. The pair moments are seven B and eight A for N,
three B and twelve A for D; this follows because distinct pairs
in independent groups have conditional moment m^2. The global
degree-two part of 3N-D-2 is therefore
sum a_S^2 (18 B^|S|+12 A^|S|).
Since 0<-B<A/2, it is at least (12-18/2^L)T, and exceeds 3T
whenever T>0. There is no degree-one part.

For degree d>=3 expanded monomials, nonzero expectation requires
that the XOR of the selected d support sets is zero. Indeed otherwise
some column has odd replica count. Consider the first two selected
sets S_i,S_j in row order, and every other selected set thereafter.
For each column let e be its count in the first two sets, and t its
count in the others. The one-column moment obeys
abs(moment) <= A^(e/2) (17/20)^t.
For the second condition, use only the third selected set S_k:
abs(moment) <= A^(e/2) (61/100)^1{column in S_k}.
These one-column bounds follow from the five-point moments above.
For the second one, if the column belongs to S_k and both of the
first two, its even count is at least four and its absolute moment
is at most 1/9 < (61/100) A. If it belongs to S_k and one of the
first two, use A <= (61/100) sqrt(A); if neither use A <= 61/100.
Outside S_k the bound follows from the bound A on every nonempty
even moment.

Consequently, the product over columns reserves the factor
A^((|S_i|+|S_j|)/2) for the first two labels, and either damps every
other label by (17/20)^|S| or damps the third by at most (61/100)^L.
Fix all labels after the first two. The XOR condition specifies
S_i XOR S_j. Summing the first two weighted amplitudes costs at
most T by Cauchy–Schwarz, since translation by the fixed XOR
permutes all coordinate sets (set absent coefficients to zero).
The remaining sum over labels costs W^(d-2) with distributed
damping, or (61/100)^L M^(d-2) with third-label damping. There
are binom(6,d) choices of selected rows and the absolute external
coefficients for N,D sum to four. Thus the total loss in degrees
3 through 6 is at most

    4 (20 W + 15 W^2 + 6 W^3 + W^4) T

or the same polynomial in M times (61/100)^L T. The first coefficient
is <3 at W<=7/200. The second is smaller than the degree-two
coefficient by hypothesis. This proves the strict statement.

## Reproduce

Run `python3 -E -B -O papers/four-adder-two-walsh/verify_conditional_two_row.py`.
It verifies the 128 one-column moments, the required damping relations
and the displayed thresholds using integer/rational arithmetic in
Q(sqrt(6)); the dimension-free reduction above is a prose proof,
not formalized in Lean or independently reviewed.
