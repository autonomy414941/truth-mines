# Constant-gap simulation by unit XX and ZZ clauses of maximum degree four

Paper proof, 26 December 2026. The three relevant features are unit couplings, a degree bound independent of the requested accuracy, and a decoder on **three** qubits per original vertex independent of that accuracy and of the input incidence. All four signed interactions are allowed. The two colors have disjoint pairs and a common bipartition. This strengthens the degree bounds of UnitDegree.md and DegreeFive.md, at the cost of replacing a bare central observable by a fixed local decoder.

## 1. Statements

Take a signed unit XX, ZZ list H on n qubits with distinct endpoints, possible repetitions, and occurrence at most d_0. For any fixed d_0 and eta>0 there is a simple bipartite field-free signed unit graph of maximum degree **four** with Theta(n) vertices and edges, of total cost C, with constants a>0 and a computable extensive shift h such that

    min C <= h + a (min H + eta n),
    C_b >= h I + a (F_b* U* (H tensor I) U F_b - eta n I).                    (4.1)

Here min is the least eigenvalue. The second inequality holds on each classical reference sector b. F_b is one of four global Pauli products on the other spins. U is a product of the same three-qubit decoder on disjoint triples. The old output bit is in each decoded triple. All extra systems are unrestricted. Choices of a, the block sizes and h may depend on d_0,eta. The decoder does not. This is a linear-size constant-accuracy reduction and no spectral simulation to inverse-polynomial accuracy is claimed.

By Section 9 of UnitDegree.md the bounded-degree quantum PCP conjecture with arbitrary imperfect completeness is equivalent to the corresponding assertion for these degree-four graphs with fixed rational cuts strictly inside

    a_0 < b_0 < min(3a_0/2, 1/4+a_0/2).

There is no uniform amplification of the decision gap. There is also **one** expanding graph family of this degree on every sufficiently large N as in (G1)-(G2) of OneFamily.md. In particular its ground cost per edge is in [1/8-1/N,1/8], and for every fixed pair D,d the spectral event of cost at most 1/8+epsilon has probability at most exp(-cN) after depth D, global Clifford, interleaved Clifford and Pauli rotations of transported binary rank <=beta N, depth d, and arbitrary discard. All stages act on arbitrary finite width. The constants epsilon,c,beta>0 may depend on D,d. The second guarantee (G2) allows growing D with a cut chosen before D, for each d. Section 10 gives the details and the qualification about computing the minimum.

The proof uses two distinct lengths of a constrained-flip chain. Its last spin has **no** physical longitudinal field. A transverse leaf and a two-spin parity sector jointly pay for the end. The two signs of a bond have independent chains. Their time evolutions need not be entrywise nonnegative in a common basis with the desired external symmetries. We isolate the terms using just one chain at each end by a finite difference before using positivity.

## 2. A critical chain with a gapped boundary

Write Z for a longitudinal axis, X for its transverse axis and n=(I-Z)/2 locally, interchanging the physical X and Z as needed. Inside this section indices label spins. Take r>=2, with spins 1,...,r and an additional spin 0. Set

    S_r = 3 n_0 + 2 n_1 - X_0 X_1/2
                 + sum_(i=2)^r n_i - sum_(i=1)^(r-1) n_i X_(i+1).

This is a constrained-flip chain of [East type](https://arxiv.org/abs/1910.06616). The eigenvalue of Z_0 Z_1 is conserved. Represent the even sector by spins 1,...,r, so 3 n_0+2 n_1 becomes 5 n_1 and the transverse pair is -X_1/2. Define

    K_r(t) = sum_(i<r, i>=1) n_i (1-X_(i+1)) + t n_r.

For t>=1/20, K_r(t) is at least 13/1000 on the complement of the vacuum. Here is a certificate valid at every length. On a nonzero string let l be its rightmost one, b its bit at l-1, and c its bit at l-2, padding by zeros on the left. Use the positive function

    f = z^l g_b,     z=19/20,     g_0=1, g_1=61/60.

At t=1/20 the ratio (K_r(t) f)/f is

    (1/20 if l=r, else 1-z g_1/g_b)
       + b(1-g_c/(z g_b)) + c(1-g_(1-b)/g_b).

The first term advances the last bit or counts its boundary cost, the second removes it, and the third flips its predecessor. All other flips preserve f. The eight values in lexicographic order of (b,c,1[l=r]) are

    41/1200, 1/20, 7/400, 1/30, 339/23180, 339/23180, 319/23180, 319/23180.

For a real symmetric matrix M with nonpositive off-diagonal entries and a strictly positive f, the difference M-diag((Mf)/f) is positive. Its quadratic form is the sum over unordered pairs of -M_ij f_i f_j |v_i/f_i-v_j/f_j|². The vacuum decouples. This proves the certificate.

Write E_r for the minimum of S_r, chi_r for its unit ground vector, P_r for the ground projection, Q_r=1-P_r, H_r=S_r-E_r. In the even sector the matrix S_r-(19/20)n_r is

    K_r(1/20) + 4 n_1 - X_1/2.

Off the vacuum its form is at least 13/1000+(4-sqrt(17))/2. A trial state for S_r varying only the first encoded spin gives E_r<=(5-sqrt(26))/2. The first bound exceeds this upper bound by more than 9/10000. In the odd sector the last two terms after K_r are 3-2 n_1-X_1/2, bounded below by 2-sqrt(5)/2>0. Thus S_r has a unique ground line in the even sector. It is strictly positive there by connectivity, since one can fill bits with ones from the left. Both S_r and S_r-(19/20)n_r have second eigenvalue at least E_r+9/10000 by min-max.

The occupation p_r=||n_r chi_r||² satisfies, for some numerical c,C>0,

    exp(-C r log(2r)) <= p_r <= exp(-c r).                                  (4.2)

For the upper bound write q_j for the norm of the part of chi_r with a one in j,...,r and q_0=1. On this range the form of H_r is at least delta=9/10000. The only incoming transition flips j from a string whose rightmost one is j-1, or from the vacuum when j=1. The ground equation gives delta q_j <= sqrt(q_(j-1)²-q_j²). For the lower bound start with an even-sector component of size >=2^(-r/2) and fill with ones in order. At most r steps of weight >=1/2 suffice. The positive ground equation and an O(r) diagonal bound lose a factor at most C' r per step.

In particular for all large r there is a common c_1>0 such that

    Q_r (H_r - (19/20)n_r) Q_r >= c_1 Q_r,
    H_r - (19/20)n_r >= (c_1/2) Q_r - C p_r I.                              (4.3)

Indeed deleting the P_r,Q_r off-diagonal blocks costs at most sqrt(p_r), and the P_r block is nonpositive. Apply the second-eigenvalue estimate, then absorb the cross term by a quadratic inequality. All constants are independent of the length.

## 3. Bare blocks and the physical bond

In the remaining sections P denotes either physical order axis and P' the other. A bare center consists of a bit o and one direct leaf u_P for each axis, with Hamiltonian

    - sum_(P=X,Z) (P_o P_(u_P) + P'_(u_P))/2.

For each axis take a separate order tree. Use a root with one child, followed by a full binary tree of height h_0+1 with 2^h_0>=d_0. Each sibling pair of bottom leaves has one direct leaf and one receiving leaf. The extra top root is also receiving. Use -P_i P_j/2 on all tree edges and -P'_i/2 at all tree vertices. Each receiving vertex v has the following permanent decoration, with two independent pairs k_s,j_s for s=+1,-1. In local longitudinal notation Z=P, X=P' the static energy per pair is

    -(3 Z_(k_s) + 2 Z_(j_s) + X_(k_s) X_(j_s) - s P_v Z_(j_s))/2.           (4.4)

This includes a field at k_s which is replaced when the vertex is used. Unused receivers retain it. Call the sum of center and decorated tree terms, with their separate minima subtracted, B. We also use B for any collection of such bare blocks. Each direct leaf u has exactly one neighbor in B and the transverse field -P'_u/2.

A bond of sign eta' in {+1,-1} connects a direct leaf u to a receiver v, at the same physical order P. Use two independent copies of Section 2 of the same length r, one per sign s. Their added energies relative to B, including the shifts of Section 2, are

    H_(r,s) - n_(r,s) L_s,         L_s=2 n_(k_s) + eta' s P_u.               (4.5)

The last spin is longitudinal in P. This prescription has the following physical implementation. Delete the final n_r from S_r and one of the three longitudinal fields at k_s. Insert edges -Z_r Z_(k_s)/2 and +eta' s Z_r P_u/2. The residual field on u cancels between signs. In fact n_r(1-L_s)=n_r(Z_(k_s)-eta' s P_u). Only constants, including those from n operators and the subtracted minima, are suppressed in this description. Each controlled flip -n_i X_(i+1) uses a field and an edge. Use alternating longitudinal axes along the chain and the same longitudinal axis at 0 and 1.

For an isolated site use positive bonds of length l from its two center leaves to its two tree roots, with l sufficiently large. Interactions between distinct sites will use a longer r and separate bottom leaves. Orient the old list arbitrarily and assign distinct direct leaves for departures and distinct receivers for arrivals in each order. Both types have sufficient capacity. The site before intersite insertion is independent of the assignment. All leaves in a fixed role and axis are equivalent by tree automorphisms preserving the two roles.

The degree ledger counts a unit field as one incidence.

| spin | incidences |
| --- | ---: |
| o | 2 |
| direct leaf in use | parent, transverse field, two terminal edges |
| receiving vertex | one tree neighbor, transverse field, two j edges |
| other tree vertices | at most three neighbors and one transverse field |
| j_s | two fields, one transverse pair, one receiving edge |
| k_s | two fields, one transverse pair, one terminal edge or one extra field |
| 0 and 1 | three fields and one pair at 0, two fields and two pairs at 1 |
| internal chain spin | two fields and two pairs |
| r | one transverse field, its predecessor, two outgoing edges |

All pairs are distinct. Give every o the same color. Each direct center leaf and each receiving root have the other color. All bottom leaves have the same color. The path u,r,k_s,j_s,v has even length four. Extend the coloring up the chains. Thus a common bipartition works even for repeated occurrences. Every spin either has a field or is adjacent to a spin with a field.

## 4. A simultaneous end estimate

For any fixed subset A of individual signed chains, one has

    B + sum_(a in A) (Z_(k_a)-eta'_a s_a P_(u_a)) >= |A|/16 I.             (4.6)

The right side charges each active terminal separately. Pairs k,j are private. Each direct leaf has at most the two opposite signs of one bond. The proof permits arbitrary correlations of the other spins.

First, in a ground state of I tensor D - X/2 - Z tensor M, with ||M||<=a, the absolute polarization in Z is at most 2a/sqrt(1+4a²). Indeed write x,y for the two components and B_+,B_- for the diagonal blocks after the minimum is subtracted. They are positive semidefinite with B_+ x=y/2, B_- y=x/2 and B_-<=B_+ + 2a I. Cauchy-Schwarz for B_- gives

    ||x||^4/4 <= (<x,B_+ x>+2a||x||²) <y,B_- y>.

Thus ||y||/||x|| >= sqrt(1+4a²)-2a, and the same holds in reverse. The components are nonzero by the equations. Perturbing one direct leaf by a field of magnitude t from 0 to 1 uses a<=1/2+t. Integration of the bound gives a gain at most (sqrt(10)-sqrt(2))/2 < 7/8. Two opposite fields on the same leaf cancel. All integrations here are of least eigenvalues of finite affine Hermitian families. These functions are Lipschitz and the derivative at differentiability points equals the directional expectation in any ground vector, by the variational inequalities.

Second, Z_k Z_j is conserved by (4.4) and the added field. In the even sector write Z_k=Z_j=Z. Adding t Z_k gives the single-spin matrix

    -X/2 - (5-s P_v-2t) Z/2.

Here B_- >= B_+ + (4-2t) I. Therefore ||y||<=||x||/(2(4-2t)), and the polarization is at least 1-1/(2(4-2t)²). Integration from zero to one yields an energy increase at least 15/16. This estimate uses only the order of the blocks. In an odd sector at t=0 or 1 the coefficient of Z has magnitude at most 2 in the same half-unit convention, so the term is at least -sqrt(5)/2. At t=0 an even trial spin optimized at coefficient 4 costs at most -sqrt(17)/2 for every state of the other spins. Replacing an odd pair by this trial spin while keeping the rest's marginal saves at least (sqrt(17)-sqrt(5))/2>15/16, also for an odd active pair relative to the even static choice. Replace all odd pairs this way and interpolate the remaining active even pairs back to static. Apply the direct-leaf bound. This proves (4.6), including the case of a superposition of parity sectors.

For later use retain 1/1000 of B. Each added summand of (4.6) has norm <=2, and (999/1000)/16-2/1000>1/20. Diagonalize all terminal occupations when applying this bound, before restoring any H_r terms. For any set J of enabled interactions in (4.5), with arbitrary lengths r_a including l, it follows that

    B + sum_a H_(r_a) - sum_(a in J) n_(r_a) L_a
      >= B/1000 + sum_a (H_(r_a)-(19/20)n_(r_a)).                           (4.7)

Unused terms have the same weaker lower bound by positivity of n. This proof uses no assumption that the occupations commute with the transverse flips in S_r. In particular (4.3) applies simultaneously to every subset J.

## 5. A fixed decoder and a uniform site gap

For the bare center define the two logical generators

    Zc = Z_o Z_(u_X),          Xc = X_o X_(u_Z).

They commute with its Hamiltonian and anticommute with each other. In the physical Z basis the matrix has nonpositive off-diagonal entries. Its flip graph has exactly the two connected classes of Zc, since it flips o and u_X together and flips u_Z singly. Xc permutes the classes. Perron-Frobenius gives one positive ground vector in each class. The two form the columns of an isometry Jc, intertwined with Zc,Xc. The compression Jc* X_(u_X) Jc is a strictly positive multiple of X since the leaf flip interchanges the classes. The other axis follows by symmetry. Choose any one three-qubit unitary D_3 sending these columns to |0,00>, |1,00>. This fixes U in (4.1) once and for all. It has an absolute finite depth in one- and two-qubit gates by ordinary exact finite-unitary synthesis.

Each bare tree has a unique gapped ground vector. The odd sectors of its decorations are excluded by Section 4. In the longitudinal basis the flips in the even sector are individual transverse flips, giving irreducibility. Its symmetry R_P reverses all order spins by P' and exchanges the two decorations at each receiver. The positive ground vector is invariant. At a site extend R_P by exchanging the two associated center-to-tree chains. Then

    Zbar = Zc R_X,             Xbar = Xc R_Z

commute with the full site Hamiltonian and anticommute with each other. In verifying this use the simultaneous reversal of the direct order observable and the exchange of the two terminal signs. All unperturbed chain vectors are invariant in the corresponding product.

Let G_0 be Jc tensored with the two bare tree ground states and the four isolated chain vectors of length l. Let H_site^raw denote the site energy with bare minima and chain minima already subtracted, E_site its minimum, H_site=H_site^raw-E_site. Write p_0=p_l. By (4.3) and (4.7),

    H_site^raw >= B/1000 + c_2 sum_a Q_(l,a) - C p_0 I

for a uniform c_2>0. The compression onto G_0 is O(p_0) by (4.5). The bare center and trees have fixed gaps once d_0 is fixed. Thus |E_site|<=C p_0, and the ground space has dimension at most two with squared leakage O(p_0) from G_0. The anticommuting symmetries force dimension two. Min-max gives a positive gap independent of large l. Choose the site ground isometry J by normalizing the projection of G_0 onto this space. Because the projection intertwines both generators, its Gram matrix is a scalar, and

    G_0* J = a_l I,     1-a_l=O(p_0),     ||J-G_0||=O(sqrt(p_0)).            (4.8)

In particular the compression of D_3* (P tensor I) D_3 on the center differs from the desired logical P by O(sqrt(p_0)). No decoder on the tree is needed. Tree permutations and physical Hadamards with arm exchange realize the identical placement and axis symmetries on the ground doublet, up to phases. The center basis under exchange may equivalently be fixed by the fact that the logical generators are exactly exchanged.

## 6. A two-site coefficient

Use two identical sites and one intersite bond of length r. Write p=p_r. Each of its two signs will be treated as a separate interaction in second-order perturbation theory. For one sign alone write

    H_b = H_site,1 + H_site,2,       A=H_b + H_r,        L=n_r L_s,
    G=J tensor J tensor chi_r,       Q=Q_r,
    R=Q(A-L)Q on ran Q.

All unused receiving terms are the static ones in (4.4). By (4.3), (4.7), the shifts O(p_0) and the gaps in Section 5, R>=gamma I with gamma>0 for all large l,r independently. Also ||L P_r||<=3 sqrt(p) and P_r L P_r = p L_s P_r. Define on the logical pair

    K_s = -G* L G - G* L Q R^(-1) Q L G.                                   (4.9)

Each K_s has norm O(p). The sum over the two signs has the form

    K_+ + K_- = alpha I - eta' beta P tensor P.                              (4.10)

Indeed each lifted logical P separately commutes with the terms and ground projections. Simultaneous order reversal on the two sites, with exchange of the signed chains, preserves the sum, killing single order terms. Reversing just the direct site implements the other edge sign. Every old occurrence uses the same direct and receiving roles up to the indicated symmetries. In particular alpha,beta are instance-independent. The first terms in (4.9) act on single sites after summing their additive pieces and cannot give the two-site coefficient.

We prove the following quantitative form of strict transmission for one choice of lengths. With r=l^3 and all sufficiently large l,

    c p p_0² / ((1+r)(1+l)²) <= beta <= C p.                               (4.11)

A lower bound polylogarithmic in 1/p times p is unnecessary. We only need beta to dominate the local expansion error in Section 9. The proof is in Sections 7-8. The two sites' energy terms in R are retained throughout.

## 7. Short time integrals and a finite difference on the site chains

Use P=X, eta'=+1 and the 00,11 entry of the sum of the second terms in (4.9) with their minus signs removed. This entry is beta. Put T=l². First replace

    G* L Q R^(-1) Q L G

by the integral from t=0 to T of

    G* L exp(-t(A-L)) L G.                                                   (4.12)

The error is O(p exp(-gamma T)+p²(1+T)^3) in norm. To see this, truncate the positive-gap inverse integral on Q. The diagonal P_r block of A-L is at least -3p, its Q block is R, and the norm of its off-diagonal part is <=3 sqrt(p). The two endpoint vectors have Q norms O(sqrt(p)) and P_r norms O(p). In the convergent time-ordered expansion about these two blocks, zero switches in P_r costs O(p²), one switch costs O(t p²), and two or more cost O(t² p²), uniformly for t<=T since T sqrt(p) tends to zero. These estimates include a bounded exponential factor. They also show ||exp(-t(A-L))|| is bounded on this interval.

Next replace each site J at both ends by exp(-T H_site)G_0, then divide the matrix by a_l^4. Equation (4.8) and the site gap give a total error O(p T exp(-c T)), since L costs O(sqrt(p)) on every vector with last factor chi_r. We now have a bare input and output, two outer evolution intervals of length T with the site Hamiltonians and a central interval of length t also containing the intersite sign. The inserted L's act only at the boundaries of the central interval. Include the decoupled H_r on the outer intervals if desired, since it kills chi_r.

There are eight site chains, four per site. For fixed s,t let F(J') denote the resulting 00,11 entry **before** division by a_l^4 when only the site interactions in the subset J' of these eight are enabled in all three time intervals. Leave H_r and the intersite sign in the middle, all isolated chain terms, and the same scalar shifts -E_site in place. This definition concerns a subset of the terms -n_a L_a in (4.5), with the paired direct fields already canceled in that formula. For a set S of site chains define

    D(S) = sum_(J' subset S) (-1)^(|S|-|J'|) F(J').

Then F(all)=sum_S D(S). Uniformly for t<=T we have

    |D(S)| <= C p [C(1+T)² p_0]^|S|.                                      (4.13)

Here are details of the estimate. In every interval use simultaneous P_l,Q_l status projections for the eight site chains. Treat the Q_l-to-Q_l part of each enabled interaction as zeroth order. Keep its P_l-to-P_l part, of norm <=3p_0, and each switch, of norm <=3 sqrt(p_0), as insertions. Zeroth order is block diagonal. Its block semigroups for duration u have norm at most exp(C(p+p_0)u). Indeed compress (4.7) and (4.3) in that block for the subset of enabled interactions whose status there is Q_l, including the intersite interaction in the middle interval. This also applies if some chains are disabled throughout. The isolated intersite term in the outer intervals preserves chi_r. The two inserted boundary L operators preserve all site statuses and cost O(sqrt(p)) each in the norm bound, by contracting from the outside, since the outer intervals leave the intersite factor in chi_r.

Use the time-ordered expansion in the insertion terms, absolutely convergent in each finite dimension. Each term starts and ends with all site statuses P_l. It specifies a sequence of insertions and thus an entire sequence of statuses. A site chain absent from those insertions stays in P_l and the zeroth-order propagators on that sequence are independent of its enable bit. The finite difference therefore cancels the term unless every member of S is present. Each present member either has a diagonal insertion of order p_0 or at least two switches of order sqrt(p_0). More explicitly, if there are i switches and j diagonal insertions, i+2j>=2|S|. After summing over interval allocations and the bounded choices of labels, the norm estimate is at most

    C p exp(C(p+p_0)3T) (C(1+T))^(i+j) (sqrt(p_0))^(i+2j)/(i+j)!,

with the binomial choices included in C^(i+j). Sum using (1+T)sqrt(p_0) tending to zero and |S|<=8. The finite difference itself costs at most 2^8. This proves (4.13).

If S lacks an X center-to-tree interaction at either site, F(J')=0 throughout that difference. Indeed the corresponding **bare** Zc is then conserved and its input and output have different signs. Consequently the only contributions with |S|<=2 are the four choices of one X site chain at each endpoint. For each, D(S)=F(S). All the Z interactions between centers and trees are disabled in these four expressions. The integrated remainder from |S|>=3 has norm at most

    C p (1+T)^7 p_0³.                                                       (4.14)

This argument only estimates the unwanted contributions. It imposes no simultaneous positivity assumption on the two driven copies at an endpoint. In particular it does not require a uniform lower bound on any individual exact leaf compression.

## 8. Positivity at the first surviving order

Work in the even sectors of all chain starters and receiving decorations. These contain the external bare vectors and are conserved. Use longitudinal coordinates for the chains. For a bare center use the basis of Section 5. For each X order tree use the physical Z basis on the tree itself. On the two effective spins k_+,k_- at each receiver use

    00,    S=(10+01)/sqrt(2),    T'=(10-01)/sqrt(2),    11.

Write N_k=n_(k_+)+n_(k_-) and D_k=n_(k_+)-n_(k_-). The matrix N_k is diagonal nonnegative, D_k exchanges S,T' and vanishes on 00,11. The sum of the two X flips in local coordinates connects 00 and 11 to S and kills T'. The receiving term from (4.4) involving the tree is -D_k P_v. Thus all off-diagonal entries of the bare trees are nonpositive. The Z tree factors may be left in their ordinary longitudinal basis, since their contacts are disabled.

The two connected classes on a decorated X tree have sign equal to the Z parity of its tree vertices times the exchange parities of all the pairs. Tree-edge flips generate all even changes of the vertex bits. At any decoration the three even letters communicate, and S and T' can be exchanged while flipping the corresponding vertex. This describes the classes completely. The unique ground state has positive symmetry by the longitudinal argument in Section 5 and has a strictly positive representative on the positive class. Within either class the semigroup at any strictly positive time has all entries strictly positive, as follows by shifting a finite matrix by a scalar and using the exponential series. All bare input and output vectors can thus be taken nonnegative. On every X bond the contact factor in (4.5) now reads

    L_s = N_k + s (D_k + X_u),

where the three displayed individual matrices have nonnegative entries. This holds for each enabled X site contact and the central intersite contact.

In the four F(S)'s sum independently over the choice of one site sign on each side, and also over the intersite sign in (4.9). Expand the three evolution intervals about the bare blocks and isolated chain terms by the time-ordered series in the enabled n_a L_a. For the two boundary insertions use the same expansion of the factor L_s into its three pieces. After relabeling the two copies of each isolated site chain, the only dependence on a chosen sign is its scalar multiplier for each D_k or X_u occurrence, since exactly one copy per bond is enabled. The decorations were already part of the bare Hamiltonian. The sign sums delete terms with odd total multiplicity of these two pieces at any of the three bonds and keep the others with positive multiplier. The bare semigroups, n factors, boundary vectors and remaining matrices are all entrywise nonnegative. The finite-dimensional series is absolutely convergent for each choice of lengths and times. This proves positivity after the indicated sum, including contributions with arbitrarily many insertions on one copy.

For a lower bound keep the following terms alone. Read the two exterior bare center labels from 11 to 00. In the first outer interval put one X_u and one D_k insertion on each of the two chosen site bonds. Here the latter D_k is at the receiving root of that site's order tree. Use no further insertions from the evolution intervals. At the two boundaries of the central interval choose respectively the X_u of the direct bottom leaf and the D_k of the other tree's receiving bottom leaf. Each sign has occurred exactly twice. More explicitly, put the first insertion of each site pair in fixed disjoint time windows at distances in [3,4] and [1,2], respectively, before the central interval. Put its second insertion immediately afterwards with separation in [0,1/(1+l)], shortening each first window to a subinterval of length 1/4 away from its endpoints. Use 0<=t<=1/(1+r).

* At either center the two ground vectors give a strictly positive matrix element of the direct flip X_u by Section 5.
* In each tree the root D_k carries the positive ground vector to a nonzero nonnegative vector in the negative class. The chosen bottom insertion does the same when applied to the ground bra. The intervening tree time is bounded above and below by positive constants, so the corresponding contraction is uniformly positive by the two-class argument and compactness. All other bare ground factors have unit contractions.
* Each active chain contributes a factor <chi_m,n_m exp(-w H_m) n_m chi_m> with m=l or r and separation w<=1/(1+m). This is at least exp(-w ||H_m||) p_m >= c p_m. The scalar site shifts contribute a uniformly positive factor since T p_0 tends to zero.

Integrating these windows gives at least c p p_0²/((1+r)(1+l)²). The division by a_l^4 changes the constant by a bounded factor. With r=l³, T=l² the errors in Section 7 are smaller than half this amount for all sufficiently large l. Indeed each of exp(-cT) and p decays faster than any fixed power of p_0 times any inverse polynomial in l, by (4.2). Also p_0 times every fixed polynomial in l tends to zero. This proves (4.11).

## 9. All occurrences at once

We spell out the uniformity needed when the sites themselves vary with l. For each intersite signed chain e write L_e=n_(r,e) L_s as in (4.5), P_e=P_r, Q_e=Q_r. Retain the two signs separately in this section. Up to the already specified shifts the total Hamiltonian is

    Hraw = Z + sum_e (B_e + W_e),
    Z    = sum_v H_site,v + sum_e A_e,
    A_e  = Q_e (H_(r,e) - L_e) Q_e,
    B_e  = -Q_e L_e P_e - P_e L_e Q_e,      W_e=-P_e L_e P_e.

Thus ||B_e||<=6 sqrt(p) and ||W_e||<=3p. There is a constant c_3>0 independent of large l, with r=l³, such that for the exact site failure projections Q_v,

    Z >= c_3 (sum_v Q_v + sum_e Q_e).                                       (4.15)

To see this work on a fixed pattern A of failed intersite chains. On all sites untouched by A retain the exact site gap. At most 2|A| other sites occur. On these use (4.7) with their four internal signed chains each and the intersite interactions in A. Compress to the given pattern. Equation (4.3) pays a positive constant per failed chain, at a cost at most C(p+p_0)|A| including all affected site shifts. The untouched intersite P blocks contribute zero. Absorb the cost and use sum_(affected v) Q_v <= 2|A| I. This proves (4.15). Charging every site an error of order p_0 regardless of failures would be too expensive.

Use the local expansion in Section 5 of UnitDegree.md with H_v=H_site,v, the present Z,B_e, and s_0=sqrt(p). The signed chains are separate edges in that expansion, so the two signs are given separate matching colors. There are O(d_0) colors. For clarity, with G_e=(1-Q_u)(1-Q_v)P_e and Z_e=H_u+H_v+A_e, take

    T_e = -(Q_e Z_e Q_e)^(-1) Q_e B_e G_e,      S_e=T_e-T_e*,

with inverse on Q_e, and take the ordered product of the matching layers exp(S_e). The inverse norm is uniformly bounded by Section 6, so ||S_e||<=C s_0. Treat W_e as degree two. Each local term of Z has norm O(r), and the number of blocks in a conjugation cone and the number of cones meeting a block are bounded in terms of d_0 alone. The exponential-series bound of that section gives total remainder O(n r s_0³) after order two, including the conjugation of W_e.

For detail, each linear term B_e+[Z_e,S_e] annihilates G_e on both sides. The other commutators [A_f,S_e] for f different from e are supported in Q_f. Thus all linear terms are charged by O(r s_0) times the sum of failure projections. Quadratic terms with changes of distinct intersite chain statuses have zero local ground compression. The only surviving groups are

    W_e + [B_e,S_e] + (1/2) [[Z_e,S_e],S_e].

Their compressions give (4.9) by block multiplication. Terms with A_f, f different from e, between two changes of e vanish on P_f. This argument is unchanged when f and e are the two signs sharing both endpoints. Consequently a trial state obtained by encoding any logical state in the ground blocks and applying the matching layers has energy

    alpha m - beta sum_(uv) eta'_(uv) <P_u P_v> + O(n r s_0³),               (4.16)

where m counts the original occurrences.

For a full-space lower bound sum the two signs of each occurrence before comparing to (4.10) with the bare decoded operators D_3* (P tensor I) D_3. By (4.8) the ground compression error per occurrence is at most C beta sqrt(p_0). Each quadratic difference has norm O(r p). For a Hermitian difference of norm L' with local ground compression bounded by q, the local lower bound is

    -q I - (L'+s_0) Q_local - (L')²/s_0 I,

where Q_local is failure of at least one of its ground tests. This follows by Cauchy-Schwarz on the two blocks. In view of bounded participation, (4.15) absorbs these charges and all the linear charges. Undoing the matching layers on the decoded comparison costs O(n beta s_0) by the same cone count. The total remaining error is

    O(n [beta sqrt(p_0) + r² s_0³ + beta s_0]) = o(n beta),                 (4.17)

since (4.2) and (4.11) give r² s_0³/beta <= C r²(1+r)(1+l)² sqrt(p)/p_0² tending to zero. All big-O constants can depend on d_0 but are independent of l and n. Equations (4.16)-(4.17) prove (4.1) with a=2 beta before converting fields. First select the required fixed relative tolerance, then fix l large enough and r=l³. Finite matrices and all strict comparisons here allow hardwiring, or finite search with certified intervals. The physical constants in the shifts include alpha m-beta m.

## 10. Fields, expansion and transfer

Use the explicit reference trees of UnitDegree.md Section 7. In each axis start with the simple path-replaced degree-16 bipartite expander and attach each 64-leaf tree at distinct position-zero endpoints, never reusing an old path. Those endpoints have at most two incidences before attachment. Each tree root has two children and one field edge. Thus all reference degrees after field placement are at most **three**. The minority-port bound proved there applies without modification. All remaining spins are at distance at most two from a reference by the ledger. Flipping both physical axes as needed on all nonreference spins fixes the majority signs and preserves every pair interaction. The sector lower bound and the aligned trial state give (4.1). The flip is performed before D_3, so there is no covariance requirement on the chosen decoder outside the bare ground doublet.

For decision gaps use the real or complex reduction in CSSConstruction.md and the normalization of UnitDegree.md Section 9. The counts of sites and intersite bonds are prescribed by the padded list. Each receiving decoration is already present at rest, and using a receiver replaces exactly one field per sign as specified above. The total field count is therefore fixed for these counts. Reference capacities can use fixed worst-case bounds on both sides and axes. Rational rounding, frustrated four-cycles and isolated satisfiable edges preserve degree four and simplicity. Conversely the target is a bounded-degree qubit subclass.

For spectral transfer apply (U9)-(U10) of UnitDegree.md to the right side of (4.1). Its terms act on at most six old center-module qubits, with bounded incidence. The frame and decoder use an absolute additional depth, independent of d_0 and the tolerance. This is why the three-qubit choice suffices when selecting the hard blocks of OneFamily.md. In the first paragraph of the proof of its Section 2 choose the target terminal depth larger by this additional constant, absorbing the Pauli layers as well. For every j the same two types of independent blocks then satisfy the required block estimates with degree four. This argument also transfers the paper distributed-communication bound in Communication.md using the same separate program as there and adding the decoder's absolute depth.

In the universal enumeration of OneFamily.md require maximum degree four and reference degree at most three for each accepted program. In the final host send all reference attachments to distinct base vertices as before. At least 3H/4 base vertices are unused since n_0<=N/64 and H>=N/16. Distribute all cycles and remaining path lengths evenly over these unused vertices alone. Concatenate the two parts of each branch as in DegreeFive.md Section 7, attaching a path to a spare vertex on the last cycle when present. Thus each base vertex uses at most one additional incidence, every upgraded reference has degree at most four, and the maximum distance to the base is absolutely bounded. The count M, the exact minimum formula (G4), the connected-cell expansion proof and the spectral projection inequality (G5) are unchanged. This proves both (G1) and (G2) on the same degree-four family. Its 1/8 calibration still uses exact core minima. The polynomial-generation version has the same lower bounds relative to the actual minimum. No lower bound on a universal gap independent of both stage depths, unrestricted NLSS statement, or constant-gap QMA-hardness proof is inferred.

The finite checks in checks/degree_four.py verify the eight rational inequalities, the parity and polarization margins by integer comparisons, all nonzero strings through length nine, opposite signs, assignments of the physical couplings, the reference conversion and the final host. The finite spectral and noncommutative-environment tests are numerical checks in addition to the proof. checks/four_response.py independently evaluates (4.9) in three small collapsed tree examples with a fixed central order sign, checking the cancellation of the first-order mixed response, the strictly positive sign of beta and the reversal test. These reduced examples test matrix conventions only. They do not have the physical degree or asymptotic lengths of the construction.
