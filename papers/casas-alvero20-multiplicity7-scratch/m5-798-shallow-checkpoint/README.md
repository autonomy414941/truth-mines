# m=5 mask 798: author-side shallow-only exclusion

Let rho be the minimum positive valuation of a displacement
from the distinguished multiplicity-seven root among the
other unit-side roots. The argument uses v(19)=1. In
this mask H7 vanishes at zero in the original normalization,
rather than at a unit witness. Write (b,c,d,e,u,r) for
the displacements of witnesses H8,H9,H10,H11,H15,H16 and
E(X)=f(1+X)/X^7.

Descending through H11,...,H8 gives, for j>=1 below j=5,
v([X^j]E)>=1+(5-j)rho. The j>=5 and j<12
terms also have v>=1; the coefficients of X^12 and X^13
are 20 and 1. If rho<1/7, E on the minimally valued
roots must therefore balance only X^12 and E(0).
Normalize by one such root. Its residue palette is
{0} union mu_12 in F19^2, with 0 representing only
the exact center because the scaled E has nonzero constant.
All nonzero residues are simple, so actual aliases are forced
whenever residual marks coincide.

The first H1 form is proportional to r-e, so r=e holds
exactly. With this alias, the degree-two part of E(0)/19
is 14 times the degree-two part of H1/19. Thus
T=E(0)-14H1 starts at weight 1+3rho (up to coefficient
multiples of 19^2) and rho>=1/9. The H1 degree-two part
is 2(u-d)(u+d-2e). The degree-three part of T on either
factor of this relation is
(c-e)*(8c^2+3ce-5d^2-9de+3e^2).

For rho<1/8, the first displacement correction of a residue
x (with anchor residue 1) is x(1-x)/12 at relative order rho.
This comes from X^13 and the equation at the anchor;
all p-weight-five nonconstant terms only enter at relative
order 1-7rho>rho. The palette check of H1 at cubic weight
leaves 24 tuples with T3 nonzero and 13 with T3 zero.
The latter are precisely c=d=e=u and force actual aliases;
both H1 and T then vanish through degree three, contradicting
rho<1/8. The former can only have rho=1/9. Up to simultaneous
mu_12 multiplication, they give 26 slots after b is included.
Use t^9=19 K with K=-T3 and normalize the E equations by
subtracting 14H1. The compatible full rank exact lifts
reject 25 at digit 2 and one at digit 3, without requiring
that the original coefficient field be unramified.

At rho=1/8 the root velocity includes
x*(psi(1)-psi(x))*lambda/12 where lambda=19/t^8 and
psi consists of the degree-five p-weighted nonconstant
terms of E. H cubic and T3, followed by T4 and its derivative,
give a linear and a quadratic condition on lambda. There are
13 normalized viable layouts, all with c=d=e=u, and no
non-linear extension cases. Their exact aliases reduce to
the two-variable integer resultants, whose gcds are all 1,
including the cases where a mark is the exact center.

For 1/8<rho<1/7, T3 must vanish. If u=d, the degree-two
part of H1 vanishes under this actual alias and the cubic check
again forces c=d=e=u (excluded by the same resultants).
If u!=d, checking the palette on u+d=2e forces e=0,u=-d.
T3=c*(8c^2-5d^2) then forces c=0: 5/8=3 is not in mu_6.
In the latter chart the first nonconstant root perturbation
occurs at relative order 1-7rho<rho. H1 would require
psi(d)=psi(-d), i.e. 6 z^2+2 z-9=0 for z=(b/d)^2.
Its values on {0,1,7,8,11,12,18} are
{10,18,14,11,17,5,14} respectively, none zero.

The critical branch rho=1/7 remains. Q there is no longer
a binomial; repeated residues and vanishing constant must
not be treated as simple or as actual aliases. This author
result has not been independently audited.
