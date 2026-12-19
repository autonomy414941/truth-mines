# The six-cycle collision graph is impossible

Author proof, not independently reviewed. Together with
interior-sparse-collision-graphs.md and its exact finite check,
this shows a hypothetical positive-dimensional six-body
physical curve has at least seven varying distances.

## Relative coordinates and inertia

Suppose the graph of varying distances is C6. Its complement
is a triangular prism: two disjoint triples A,B of fixed
internal distances and a matching of three fixed positive
cross distances. Relabel so matching edges have the form A_i B_i.
Fix A using direct isometries, and put its weighted centre at
zero. On the real arc B is a translate and direct rotation of
one constant copy with its weighted centre at zero. Any
reflection choice is fixed on the arc; collinear triples
are also covered by using one directed nonzero edge to fix
the rotation. Write complexified planar coordinates z=x+iy,
w=x-iy. The point A_i has fixed constants (a_i,bar(a_i));
B_i has (t+e*b_i,s+e^(-1)*bar(b_i)), with distinct fixed
complex numbers a_i and distinct b_i. Here t,s are the
complex coordinates of B's weighted centre and e its
rotation variable, a unit on the physical arc. All are
meromorphic functions on the complete normalization of the
same algebraic physical arc in this gauge. For example e is
the ratio of the actual B z-difference of a fixed nonzero
edge to the corresponding fixed b-difference. The w-ratio
is its inverse by that edge's squared metric.

The normalized inertia I is constant on the arc since I=U
and U+I/2 is stationary in the positions at fixed masses.
The internal inertias are constant. The parallel-axis
identity therefore gives ts=D^2 constant, with D>=0, the
physical barycentre separation. If D=0 then t=s=0 on the
real arc, and identically on its algebraic curve; otherwise
s=D^2/t. All the fixed matching metrics satisfy

    (t+e*b_i-a_i)(s+e^(-1)*bar(b_i)-bar(a_i))=M_i^2>0.

## Points at infinity do not give a zero of a varying distance

Suppose e has a pole. At least two of the three z factors
of the matching metrics have poles (if t has the same pole
order as e, at most one of the distinct b_i cancels the
leading term; if it has lower order, at most one b_i is
zero; if higher order all three have poles). Each of the
corresponding w factors must tend to zero. If s has a pole,
all w factors have poles, contradiction. Otherwise e^(-1)
vanishes, and the common limit of s must equal two different
bar(a_i), also impossible. Exchanging z and w proves exclusion
of a zero of e in the same way.

Thus e is a unit at every place. One can already infer it is
constant, but the following argument also identifies why
the local degrees matter. If t has a pole then s tends to
zero, each matching z factor has a pole, and consequently
lim(e^(-1))*bar(b_i)=bar(a_i) for every i. For any nonmatching
edge A_i B_j the w factor instead tends to
bar(a_j)-bar(a_i) != 0, while its z factor has a pole. Hence
nonmatching squared distances have poles, not zeros.
Exchange columns for a pole of s. The argument includes
t=s=0 by the first step (no t or s pole). Thus any zero of
a varying distance occurs where all six positions are finite.

## Finite complex collisions force an impossible alternating pattern

At a finite place let the zero graph consist of the edges
whose signed distances vanish there. Each vertex incident
to a zero edge must have at least two such edges. Otherwise,
in its vector Newton equation there is just one singular
interaction: write v(r)=k>0, and r^2=delta z * delta w, so at
least one difference has valuation <=k and the corresponding
force component, difference divided by r^3, has valuation
<=-2k. All nonzero-distance terms are regular because
positions are finite, even if a nonzero distance could have
been a pole (here squared distances are finite). The centre
term is regular as well. Therefore no vertex has zero-graph
degree one. A nonempty subgraph of a six-cycle with no
degree-one vertex is the entire six-cycle.

Every vanishing cross edge equates its two endpoints in at
least one of z,w at the place. At a vertex the two incident
edges cannot give equality in the same column: their other
endpoints are distinct points in one triple with fixed
nonzero squared distance. In particular no vanishing edge
can give equality in both columns. The equalities must
alternate, giving two perfect matchings. For this argument,
renumber B so its z equality is B_i with A_i. Its w equality
is then B_i with A_sigma(i), where sigma is a fixed-point-free
permutation of three indices, hence a 3-cycle. Write its cycle
as (1 2 3). The fixed squared lengths internal to B now yield

    (a_i-a_j)*(bar(a_sigma(i))-bar(a_sigma(j))) > 0 real

for every i != j. Thus the directed A edges
a_1-a_2, a_2-a_3, a_3-a_1 are successively positive real
multiples of one another: a nonzero v with u*bar(v)>0
implies u/v>0. This contradicts their sum being zero, even in
a collinear triple.

A nonconstant distance must have at least one zero on the
complete normalization. Since there is no zero place at all,
the C6 assumption is impossible. This proof has no
generic-mass restriction, relies on the same physical
meromorphic component throughout, and does not use 3-RPR
motion classification or claim the full finiteness problem.
