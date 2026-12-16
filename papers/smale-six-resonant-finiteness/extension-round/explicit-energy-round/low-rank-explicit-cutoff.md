# An explicit cutoff for the low-rank and small-block pole cases

This addendum is independent of the real Puiseux analysis of the genuinely
four-body cases. Work at the good pole furnished by the full-depth
certificate. The fixed positive masses are (1,1,1/4) and each light
mass is at most eta=2^-17. The two unit labels cannot occur in one
finite-distance block. The physical constant satisfies U>1: indeed
A=sum_{i<j}m_i m_j >=3/2, M<3, and U>=A/M^(1/3).

## Complete collinear signed blocks of at most four bodies

A nonisotropic complex line may be parametrized by a complex scalar u
so that r_{ij}=+- (u_i-u_j); a fully isotropic line is impossible
because all distances are nonzero. The signed scalar equations satisfy
the mass-weighted force cancellation identity, independent of
individual signs, and U=I with
I=M^-1 sum_{i<j}m_i m_j (u_i-u_j)^2.
Take the scalar positions mass-centred and write R=max |u_i|.
Project complex u onto the real direction of an outermost position.
One projection is nonpositive by centring and another is R. Include
R/2 and partition [R/2,R] by projections to obtain a gap of width at
least R/(2n), n the number of bodies. Add mass-weighted force equations
over the group above the gap. Its projected position sum is at least
R/2 times its mass; cross forces have modulus at most n-dependent gap
inverse square times the pair mass, since each force is signed
(u_i-u_j)^{-2}. Dividing by the group's positive mass gives
R^3 <= 8n^2 M. In these blocks M<=3/2 and n<=4, so R<6.

If there is at most one fixed label, every pair has at least one
light label, and its mass sum is bounded by M times total light
mass. Hence |I| <= 144*4*eta <1/100. If two fixed labels occur,
they have masses a=1,b=1/4; the remaining pair-mass sum after
removing this heavy pair is at most M*2*eta <=3*eta. Its
contribution to |I| is at most 432*eta (we use M>=1).
If the heavy separation D has modulus less than 1/4, its own
contribution is at most 1/64, enough.

Otherwise connect pairs whose scalar separation has modulus less
than delta=5/64. The heavy vertices are in distinct components:
a connecting path would have at most three edges and hence length
less than 15/64 <1/4. Sum the exact signed forces in the component
containing each heavy vertex. All internal terms cancel. The only
heavy-heavy term in each cut is its direct interaction with the
other heavy vertex. Every other cut term has distance magnitude
at least delta and the sum of its pair masses is at most 3*eta.
The signed sum of the light positions in the component is at most
12*eta in modulus (total light mass <=2*eta and R<6). Dividing by
the heavy mass gives, with r^2=D^2 and D=u_1-u_2,

    |u_1-bD/r^3| <=4(12 eta+3 eta/delta^2),
    |u_2+aD/r^3| <=4(12 eta+3 eta/delta^2).

Subtract, then divide by |D|>=1/4, obtaining
|1-(a+b)/r^3| <=32(12 eta+3 eta/delta^2)<1/6.
Thus |D|^3=|r|^3<3/2, so |D|^2<2. The signed block's energy
is bounded by 2ab/(a+b)+432 eta <41/100. This proof does not
need any comparison of light scales or reality of u.

## Complete blocks with constant distance cubes, and partial triples

For a noncollinear honest triple the weighted Laplacian identity
gives r_{ij}^3=M, as does zero shifted stress rank in an honest
four-body side. Hence |U| <= A/M^(1/3). The light pair contribution
is at most M^(2/3) times total light mass, bounded by 8 eta.
A fixed pair contributes at most 1/4. Thus the same respective
bounds 1/100 and 41/100 hold.

For two extremes a,b and an attached tail c, the exact formula in
quarter-middle-balances.md gives
|U| <= (a+b)c^(2/3)+ab/(a+b)^(1/3).
The absent-tail binary is covered with c=0. Use eta^(2/3)<1/2048
and ab/(a+b)^(1/3) <= max(a,b)*min(a,b)^(2/3).
With at most one fixed label the sum is bounded by
max(3 eta^(2/3), 2 eta+eta^(2/3)) <1/100.
With two fixed labels, if the tail is light the bound is
2 eta^(2/3)+1/4. If it is a unit the bound is
1/4+eta+eta^(2/3). If it is the quarter mass the bound is
(1+eta)(2/5)+eta^(2/3), since (1/4)^(2/3)<2/5.
All are below 41/100. For a finite middle bond, the same bounds
hold directly: its signed distance cube is one participating mass
or their sum, yielding |U| <= max(a,b)*min(a,b)^(2/3).

## Pole branches now explicit

* (3,3): both honest triples are covered and their contributions
  total at most 82/100<1.
* (2,2;2): both extreme sets with their possible tails plus a possible
  middle bond are covered. They share no finite edges; a fixed pair
  can occur only once, and there are only two possible fixed pairs
  (each joining a unit to the quarter). Thus at most two blocks
  require the bound 41/100, and a third has 1/100. The sum is below 1.
* (3,2;1) with no tail on the three side: honest triple and at most
  one partial triple, hence below 1. If a tail attaches only to the
  three side, the previous exact primary torque argument either
  rules it out or makes the four side honest, so the next item applies.
* (2,4), and any honest four side in the preceding branch:
  the scalar collinear or zero shifted-stress rank cases are
  bounded as above, as is the opposite binary.

The full positive-mass threshold is **not** obtained here. The necessary
honest noncollinear stress-rank-one and coupled double-attachment four-side
exclusions in v4 still use limiting arguments. This computation neither
evaluates their threshold nor weakens their stated hypotheses.
