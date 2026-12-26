# Reducing unweighted signed XX and ZZ models to a uniform degree bound of six

Paper proof, 26 December 2026. The construction keeps one distinguished qubit per old vertex. Soundness can be read there by discarding other qubits and trying four global Pauli frames. There is no circuit on a growing neighborhood in this decoding. All internal interactions have unit weight in the final cost convention. This permits a single family for a sequence of different terminal-depth bounds.

## 1. Finite simulation statement

Fix any integer d_0>=1 and any desired error eta>0. Let H be a sum on n qubits of unit clauses

    (I - sigma P_u P_v)/2,            sigma in {1,-1}, P in {X,Z},

with different endpoints and maximum occurrence d_0. Parallel occurrences are allowed. There is a simple **bipartite** graph on N=Theta(n) qubits with m'=Theta(n) edges, maximum degree **six**, with one unit clause per edge and no fields. Write C for its extensive cost. There are constants a>0 and a computable shift h=O(n), with a independent of the instance and its size, such that

    lambda_min(C) <= h + a (lambda_min(H) + eta n).                          (U1)

Two sets of auxiliary reference bits have exact classical sectors in the designated bases. On every reference sector r,

    C_r >= h I + a (F_r* H F_r - eta n I),                                  (U2)

with identity extension and F_r one of four global product Paulis on the distinguished original bits. Scale and shift can be computed to arbitrary precision from finite matrices of bounded sizes. Keeping a fixed margin allows rational choices throughout the reduction. Factors of proportionality in the size, precision and scale can depend on d_0 and eta. In particular no uniform lower bound on a is claimed as eta goes to zero. There is no claim of preservation of the full spectrum or the degeneracy of the ground state.

For any fixed separated extensive thresholds, (U1)-(U2) preserve a positive gap in average cost after choosing eta sufficiently small. An exponentially small spectral error is available for separated bands in (U2), at the new fixed constants. See Section 8. Section 9 gives the constant-gap consequence and distinguishes it from an amplification result.

The reason to control degree independently of the accuracy and of d_0 is that a disjoint union over depth bounds may otherwise have unbounded degree. A weighted fork construction would also leave a normalization issue. The solution here uses a weak interaction of uniformly bounded degree and strength built from a finite chain, and a two-dimensional space with a copy of each axis visible at many ports. The port signals may be extremely small. Positivity rules out their exact cancellation.

## 2. A chain with a controlled pair at the end

Until the fields are removed, ignore additive constants. We use terms of the form plus or minus P/2 and plus or minus P P'/2, where an edge uses identical physical axes. Repeated fields are counted individually. At spin j write Z_j for its longitudinal axis (physical X or Z), X_j for the other axis and n_j=(I-Z_j)/2. The notation in this section is local to a chain.

Use r>=1 ordinary spine spins, one last control l and two distinct terminal spins a,b. Put

    Hs = 3 sum_(j=1)^r n_j - X_1/2 - sum_(1<=j<r) n_j X_(j+1),
    B = 2(n_l+n_a+n_b) - n_l(X_a+X_b),        D = n_a - n_b,
    H_r = Hs + B - n_r X_l.

This is a finite constrained-flip chain of [East type](https://arxiv.org/abs/1910.06616). Alternate the longitudinal axes on consecutive vertices, with identical axes at the two terminals. Each controlled flip is one field and one unit pair. The outside coupling

    -D (P_u + sigma P_v)

uses four unit edges, with the terminal longitudinal axis equal to the physical axis P. No field on u,v is needed. Exchanging the terminals negates D. Each ordinary spine spin has at most two neighbors and four fields. The last control and each terminal have at most three neighbors and three fields.

Let chi_s be the positive unit ground vector of Hs, of energy E_s<=0 by the trial vacuum. The flip graph is connected by setting the spins to ones in order. In the longitudinal basis all off-diagonal entries are nonpositive. Thus Perron-Frobenius gives uniqueness and strict positivity. Write P_s for this line and Q_s=I-P_s. We have

    Hs >= 2 sum_(j=1)^r n_j - I/2,     Hs-E_s >= (3/2) Q_s,
    d_r = ||n_r chi_s|| <= (2/3)^r.                                          (U3)

Indeed the vacuum complement has energy at least 3/2, giving the eigenvalue bound by min-max. In the equation (Hs-E_s)chi_s=0 the quadratic form on the range of n_j is at least 3/2. The only off-diagonal term across that projection flips j, with norm on the incoming component at most ||n_(j-1) chi_s|| or 1/2 at j=1. This proves the decay by induction.

Consider the end with an external Hermitian t of norm <=2. The three end spins commute with t. For n_l=0 the operator B-tD is (2-t)n_a+(2+t)n_b. For n_l=1 it is at least 3-sqrt(5)>0. Indeed the minimum eigenvalue of c n-X is (c-sqrt(c²+4))/2. The sum for c=2-t and 2+t, with the additional 2, is concave on [-2,2] and takes its minimum at an endpoint. This proves B-tD>=0. Its only possible zero states beyond the end vacuum require the external eigenvalue **exactly** +2 or -2. In fact the bare chain gap goes to zero at those fields. For t=2, before restoring the omitted spine blocks below, both end states with n_l=n_b=0, n_a=0 or 1 are zero states with the spine in chi_s. At t=-2 exchange the roles of a and b. The first two eigenvalues are therefore within O(d_r) of each other by the same norm estimate.

The following observation handles those fields. For a fixed finite external Hamiltonian Hext>=0 suppose its kernel contains no nonzero vector with t eigenvalue +2 or -2. Then

    Hext + B - tD

has precisely the kernel ker Hext tensor |000>, with a positive gap by finite dimension. The same holds for any fixed number of disjoint ends coupled to the same external space by operators t_j satisfying the same condition individually. No commutation of the t_j is needed, since the end terms are separately positive. To verify the kernel assertion first intersect with ker Hext. In the common end occupation basis at n_l=0 each nonvacuum coefficient would have to be an extremal eigenvector, and n_l=1 is strictly positive.

Now attach the independent spines. For each coupling -n_r X_l first keep only its Q_s to Q_s block. This costs at most Q_s in the lower bound and annihilates the spine ground line. By (U3), after subtracting all E_s, this truncated Hamiltonian dominates the sum of (1/2)Q_s and the end-plus-exterior Hamiltonian. Consequently it has kernel

    ker Hext tensor product_j (chi_s tensor |000>)_j

and a gap bounded below independently of r. Restoring the omitted blocks costs at most 3 d_r in norm per spine by (U3). This observation holds also for the opposite signs of the t_j.

At t=0 let E_r and chi denote the ground energy and normalized ground vector of H_r. The full longitudinal flip graph is connected and has nonpositive off-diagonal entries, so chi is uniquely positive. In particular chi is invariant under the terminal swap. Write Hc=H_r-E_r, P_c=|chi><chi|, Q_c=I-P_c and

    p = ||D chi||² > 0,             <chi,D chi> = 0.

The preceding observation with trivial exterior gives E_r-E_s=O(d_r) and ||chi - chi_s tensor |000>||=O(sqrt(d_r)) by the uniform gap and the trial vector. Hence p=O(d_r), more than sufficient below. In particular ||Hc||=O(r) and every fixed power of r times sqrt(p) tends to zero.

For a fixed external system as above, on the range of Q_c one has for all sufficiently large r

    Q_c (Hext + Hc - tD) Q_c >= gamma Q_c                                    (U4)

with gamma>0 independent of r. Indeed a unit vector there has overlap O(sqrt(d_r)) in norm with the preceding truncated kernel, by closeness of the two ground lines, and the scalar and operator changes are O(d_r). This proves (U4) without assuming any gap for a chain in an arbitrary field. With respect to P_c,Q_c the P_c block is Hext on that component and the cross block has norm at most 2 sqrt(p). Thus the whole operator is at least -4p/gamma. The distinction between (U4) and a claim for a bare field is what saves the seventh incidence.

## 3. A site with many ports and an essentially unchanged central qubit

Fix a height h_0 with 2^h_0>=d_0. Give each old qubit v two disjoint full binary trees of height h_0. In the P tree let the order axis at every vertex be physical P, and give the tree Hamiltonian

    - sum_(tree edges ij) P_i P_j/2 - sum_(tree vertices i) P_i^perp/2,

where P^perp denotes the other axis. It has a unique ground vector, positive in the order basis by the transverse flips, and invariant under the simultaneous order reversal (product of the transverse axes). Its gap is positive since the tree size is fixed. Connect v to the root w_P of each tree by a separate chain from Section 2, of one fixed length r_0, with coupling -D(P_v+P_(w_P)). This defines the site Hamiltonian. The two trees and their chains are isomorphic after exchanging physical X and Z axes. Let S_P denote the swap of the terminals in the P chain.

Define two symmetries

    Zbar = Z_v S_X product_(X tree) Z_i,
    Xbar = X_v S_Z product_(Z tree) X_i.

They commute with the Hamiltonian, square to identity and anticommute with each other. The site has a ground doublet with an isometry J from one abstract qubit carrying these Pauli actions. We prove below the following facts, with the ground energy subtracted so the site term H_v is nonnegative.

* There is a positive gap above the doublet. Each leaf u of the P tree satisfies J* P_u J = m P with the **same** m>0.
* For an arbitrarily small prescribed xi>0, the length r_0 can be fixed so that ||J* P_v J - P||<=xi for both axes. This choice is made before choosing the length of any intersite bridge.

Apply Section 2 with two ends and Hext the sum of the shifted tree Hamiltonians and a free central qubit. Each t is the sum of the central and tree-root order observables. An extremal eigenvector would require a definite order sign at the tree root. This is impossible in the tree ground vector by strict positivity. Write chi_0 for the product of the tree and isolated chain ground vectors. The restored site Hamiltonian has a ground space of vanishing squared leakage from the central qubit tensored with chi_0 as r_0 tends to infinity. Indeed the truncated operator has a gap bounded below over a kernel consisting of the central qubit times the tree ground vectors and bare-end spine lines. Its norm change tends to zero, and the isolated chain vectors approach those lines. Projection onto the central qubit tensored with chi_0 is therefore injective on the ground space for long enough r_0. Its dimension is at most two, and the two anticommuting symmetries force equality. On the bare subspace with chi_0 they are exactly Z_v and X_v. Choose a real unit vector of Zbar sign + and its Xbar image as the two columns of J. Projection is a common scalar times the obvious identification, since it intertwines both Paulis. Its squared modulus tends to one. Up to a common sign this proves the second assertion in operator norm.

For strict positivity of the leaf signal use the following basis for the whole site. Use the Z basis on v and the Z tree, and the transverse (physical Z) basis on the X tree. Use the longitudinal bases on the chains, except for the X chain's two terminals. On these take

    00,    s=(10+01)/sqrt(2),     a=(10-01)/sqrt(2),     11.

Here D exchanges s and a and vanishes on 00 and 11. The sum of the two terminal flips connects 00 and 11 to s with positive matrix elements and kills a. Every off-diagonal entry of the site Hamiltonian is nonpositive. Zbar is diagonal in this basis. The flip graph is connected within each of its two signs, as can be seen as follows.

* Every spine can be set to ones and undone. The Z tree and both Z terminals can be changed freely. The even X-terminal states 00,s,11 connect to one another when the last spine spin is one.
* On the X tree the edge flips generate precisely the even-parity changes, by paths in the tree. From s to a or back one can flip either the central bit or the tree root, by the -D coupling. These two changes generate all allowed changes of central bit, X-tree parity and terminal exchange parity preserving their product. In particular an odd terminal can first be changed to s. There are no additional restrictions.

The two ground vectors can therefore be chosen strictly positive on their respective signs. Xbar permutes the basis and interchanges the signs, so this choice agrees with the Pauli identification. Every X leaf acts as a permutation carrying one sign to the other, and commutes with Xbar. Its compression is m X with m strictly positive. Tree automorphisms identify all leaves. Hadamards exchanging the two axes together with the exchange of the two whole arms interchange the two symmetries, and carry X leaves to Z leaves. Their common coefficient is therefore exactly the same. This uses the common last control on the two terminal spins. Two unrelated long chains would not give this positivity argument.

## 4. The sign and size of an effective interaction

For each occurrence e between u and v give each endpoint a separate unused leaf on the required P tree. Between these two leaves use an independent new chain of length r, with terminal difference D and coupling

    V = -D (P_leaf,u + sigma P_leaf,v).

All these bridge chains have the same length, chosen after the sites. The following argument keeps the site Hamiltonians in the energy denominator. Ignoring them could lead to errors of the same size as the desired interaction.

In this section only, set A=H_u+H_v+Hc, Q=Q_c, G=J tensor J tensor chi and R=Q(A+V)Q on ran Q. The compressed leaf coefficient m is strictly less than one. Otherwise the order observable of an X leaf would preserve the ground doublet, since its compression would already be unitary. Its physical commutation with the central Z would imply commutation of their compressions, impossible since the latter axis is nonzero and can be made arbitrarily close to Z. Use axis exchange for a Z leaf. Thus no two-site ground vector can have eigenvalue +2 or -2 under the signed sum of the two leaf observables. By (U4), R>=gamma I on Q, uniformly in r for the fixed sites. The same is true with the sign of V reversed. The isolated effective matrix on the two logical qubits is

    K_e = -G* V Q R^(-1) Q V G.                                             (U5)

Its norm is at most 4p/gamma. It has the form

    K_e = alpha I - beta sigma P tensor P,      beta >= c m^2 p/r > 0         (U6)

for all sufficiently large r with a site-independent numerical c>0. Here m denotes the leaf coefficient and the central error xi is chosen below 1/2. The scalar alpha and beta are common to every edge. Indeed the lifted P symmetry on each site commutes with A,V,Q. Flipping both logical order axes and swapping the bridge terminals also gives a symmetry. Hence only I and P tensor P can occur. Reversing one site's order and swapping terminals if necessary gives the opposite sign. The axis exchange and tree automorphisms identify the coefficients. It remains to rule out a zero or wrong-sign beta.

Take P=X and sigma=+1. Work in the real basis from Section 3 at both sites. On the bridge use the symmetric and antisymmetric basis at the terminals, as on the X arm. In this basis A has nonpositive off-diagonal entries and L=-V has entrywise nonnegative entries. The bridge ground vector is entrywise nonnegative by swap invariance and positivity in the original basis. The G images of the logical coordinate vectors are entrywise nonnegative.

Put mu=sqrt(p). Compare the inverse on Q with a full inverse. The two matrices A+mu I plus or minus L are positive definite for large r by (U4), since mu>4p/gamma. Thus the Neumann expansion of (A+mu I-L)^(-1) about A+mu I converges. Indeed the sandwich of L by (A+mu I)^(-1/2) has norm strictly below one by the two inequalities. The matrix (A+mu I)^(-1) is entrywise nonnegative, for example by integration of the entrywise nonnegative semigroup with the scalar decay. All terms in the Neumann expansion using this inverse and L are entrywise nonnegative. Consequently the 00,11 entry of

    G* L (A+mu I-L)^(-1) L G

is at least that of the first term G* L (A+mu I)^(-1) L G. The two cross choices of the leaves give exactly

    2 m² <D chi, (Hc+mu I)^(-1) D chi> >= 2 m² p/(||Hc||+mu).

For each cross choice the site acted on first is tested on the other side against a ground vector, and the other site starts in a ground vector. The site ground projections commute with the unperturbed resolvent and can thus be inserted on both sites. The remaining choices have nonnegative entries. The denominator is O(r).

Here is the error in replacing the full inverse by R^(-1). The vectors L G have norm at most 2 sqrt(p) and lie in Q, since P_c D P_c=0. In the decomposition P_c,Q the P_c block of A+mu I-L is H_u+H_v+mu I and the off-diagonal block has norm at most 2 sqrt(p). By the block inverse formula the Q block of its inverse is the inverse of R+mu I minus a positive correction of norm at most 4p/mu **inside** that inverse. The distance of the inverse block from R^(-1) is O(sqrt(p)), by R>=gamma and the resolvent identity. Sandwiching costs O(p^(3/2)). Since r sqrt(p) tends to zero at fixed sites, this is less than half the displayed lower bound for large r. The corresponding entry of -K_e is beta. This proves (U6). No estimate uniform in the port coefficient m is required.

## 5. Simultaneous use of all the bridges

The following local expansion is included to handle noncommutation between the X and Z ports. The total number of vertices can be arbitrarily large compared with any single bridge. All constants in this section may depend on the fixed site and d_0, but are uniform in r and n for r sufficiently large. Write s=sqrt(p). Denote the site ground projectors by P_v and the bridge ground projectors by P_e. In this section, P_e,Q_e=I-P_e refer to the isolated chain at zero endpoint field.

Let Hraw be the physical Hamiltonian, with decoupled site and bridge energies subtracted. Decompose it as

    Hraw = Z + sum_e B_e,
    Z = sum_v H_v + sum_e A_e,         A_e=Q_e(Hc_e+V_e)Q_e,
    B_e = Q_e V_e P_e + P_e V_e Q_e.

Then ||B_e||<=2s, ||A_e||=O(r). We next verify that Z dominates c_0 times the sum of all site and bridge failure projectors for a fixed c_0>0. Every node of either tree has bounded degree even when the number of ports is large. To account for shared sites put lambda=1/(2d_0). Apply (U4) with Hext=lambda(H_u+H_v), whose kernel is unchanged. On Q_e this gives gamma' Q_e as a lower bound on lambda(H_u+H_v)+A_e, for some gamma'>0 independent of r. The same lower bound holds on the whole space by block diagonality and positivity on P_e. Sum over e. At least half of each H_v remains, proving the asserted lower bound by the fixed site gap. The Z terms need not commute.

For e=uv put

    G_e=P_u P_v P_e,      Z_e=H_u+H_v+A_e,
    T_e=-(Q_e Z_e Q_e)^(-1) Q_e B_e G_e,      S_e=T_e-T_e*.

The inverse is restricted to Q_e. We use G_e as a projection here, in contrast to the isometry G of (U5). We have ||S_e||<=4s/gamma. Color the occurrences with at most 2d_0 colors so that each color is a matching. Fix the ordered product U of the layers exp(S_e). Expand U* Hraw U keeping degrees zero, one and two, counting S_e and B_e as first degree and the displayed summands of Z as zeroth degree. This is a norm estimate on **each local summand**, with Z and S_e held fixed in the expansion. The total norm of all remainders is O(n r s^3).

To justify that estimate explicitly, introduce a common indeterminate t multiplying S_e and B_e. Under conjugation through one color a local summand can meet only as many gates as the number of sites and bridges in its support. Each meeting adds at most two sites and one bridge. The number of colors and all sizes and participation counts measured in *blocks* are bounded independently of r,n. Thus for each initial summand the entire expansion contains commutators with at most a fixed number of distinct gates, even at high Taylor orders. For a fixed list of at most b such gates the sum of norm bounds at order j from the exponentials is <=(8 b s/gamma)^j/j! times the initial norm, by the multinomial formula. Sum the tails starting at j=3 for Z terms and j=2 for B terms. The same cone argument bounds the number of expanded terms of degrees at most two meeting any fixed site or bridge. It also gives ||U O U* - O||<=C s for any norm-one operator on a fixed pair of sites.

On each expanded term let its local ground projection be the product of the P's in its support. For counting support include the whole two-site and bridge triple of any edge mentioned by the term. All these projections commute. The degree-one expression is

    sum_e (B_e+[Z_e,S_e]) + sum_e sum_(f different from e) [A_f,S_e].

The first parentheses annihilate G_e on either side since Z_e T_e=-Q_e B_e G_e. The remaining commutators are supported in Q_f because S_e acts trivially on bridge f. Every term therefore vanishes on its entire local ground subspace, including its off-diagonal block from there. Their absolute quadratic forms together are at most C r s times the sum of failure projections.

The only degree-two terms with possibly nonzero compression on their local ground space are

    [B_e,S_e] + (1/2) [[Z_e,S_e],S_e].

Indeed S_e changes the status of bridge e between P_e and Q_e. B_e also changes that status and every Z term preserves every bridge status. Two different changes cannot survive compression. If a term A_f with f different from e occurs between two changes of bridge e, it vanishes in P_f. This covers any order of distinct colors. Directly compressing the displayed expression gives (U5), under the identification of ran G_e with the logical qubits. In detail the first term gives minus twice G_e B_e Q_e R^(-1) Q_e B_e G_e and the second gives this same positive matrix once. Here R is as in (U5).

For completeness the product of the site isometries and bridge ground vectors followed by U thus has energy

    alpha |edges| - beta sum_e sigma_e <P_u P_v> + O(n r s^3)              (U7)

for **every** logical state. This includes a minimizer of H. For soundness, compare each degree-two group on e with the bare-root operator alpha I - beta sigma_e P_u P_v. Its compression error is at most 2 xi beta by Section 3 and (U6). The other degree-two groups have zero compression. All differences have norm O(r s^2). For a Hermitian difference D' with local ground projector G', put Q'=I-G'. If ||G'D'G'||<=q then

    D' >= -q I - (||D'||+s) Q' - ||D'||^2/s I.

This is the two-block quadratic form bound. Since each Q' is at most the sum of the corresponding local failure tests with bounded participation, the total charge O(r s+s) to the failure projections is absorbed by Z for large r. The remaining scalar loss is at most 2 xi beta |edges| + O(n r^2 s^3). Undoing U on the bare comparison costs at most C n beta s, by the local cone estimate above. The result holds on the full space,

    Hraw >= alpha |edges| I - beta sum_e sigma_e P_u P_v
                          - 2 xi beta |edges| I - O(n(r^2 s^3+beta s)) I.   (U8)

First fix xi small relative to eta and d_0. This fixes the site, and m>0 may now be extremely small. By (U6), r^2 s^3/beta <= C r^3 s/m² tends to zero, so fix r large enough afterwards. Undo scalar shifts, use -beta sum_e sigma_e P_u P_v=2 beta H-beta |edges| I, and take a=2 beta. Equations (U7)-(U8) give (U1)-(U2) before field removal in the positive reference frame. In particular the lower bound acts on the **bare central qubits**. A decoder involving the unitary U or the isometry J is unnecessary.

## 6. Degree, axes and the reference bits

The site center has four ordinary neighbors. Each tree root has two incident terminals and at most two children. A leaf has two intersite terminals if used, and at most one parent. Even when the root is a leaf its degree including the transverse field is at most five. Other tree vertices have degree at most four including their field. Chain spin counts are given in Section 2. Thus the largest degree with one private edge per unit field is six.

Put every central qubit and every tree root on the same side. The two terminals of a site chain are on the opposite side. All tree leaves have the same parity of depth, so an intersite bridge can put both its terminals on the side opposite the two leaves. Every spine is a pendant path from its last control with no other attachment. This describes a common bipartition. No pair is repeated, including when the original graph contains parallel occurrences. Using physical P on the longitudinal axes of the terminal pair and alternating up the spine realizes every term with one physical axis per edge. A field ±P/2 is converted to a signed P pair on an unused opposite-side reference vertex.

For each axis use a separate simple bipartite reference expander of maximum degree at most four, with a set of ports on either side chosen at pairwise distance at least 2/c, where c>0 is its edge expansion. The port density on each side can be fixed positive. Section 7 gives details. All its internal edges favor alignment in that axis. In a reference sector, pick a majority sign and let S be the minority. Each connected component of the induced minority graph incurs at least one boundary cost. If it contains j>=2 ports, a depth-first tour of its spanning tree visiting the ports has length at most twice the component size and at least 2j/c by the cyclic distances between successive distinct ports. Expansion thus charges at least j boundary edges. This also proves the required inequality for a one-port component. In particular the total ferromagnetic cost is at least the number of minority ports. Changing those fields to the majority costs at most one per port, even for arbitrary states of the other spins.

When all fields of a given axis have a negative reference, conjugate every nonreference bit by the opposite Pauli. Products of two equal axes are unchanged under these global conjugations. The two signs require at most four frames. This proves the sector inequality (U2) after applying (U8). Aligned positive references give (U1) from (U7). Each reference bit has at most one port edge. The remaining shifts from changing ±P/2 or ±P P'/2 to unit clauses are explicit half-integers. The other shifts are the decoupled block energies and the local effective constants of (U5). They depend only on fixed local matrices and the counts of vertices and occurrences.

## 7. Reference graphs

Here is one way to avoid any dependence of the degree on the number of ports. Start with any fixed-degree expander family of bounded consecutive size ratios with a uniform positive edge expansion, and use a bipartite version. In detail, a symmetric regular graph with a fixed one-sided spectral gap may first be made lazy by doubling the degree with diagonal incidences. The bipartite double cover of this lazy adjacency has the same normalized second-eigenvalue upper bound as the lazy walk, and hence positive edge expansion by testing the centered indicator of each set. Multiple edges are harmless in this intermediate step. One explicit source is the Margulis-Gabber-Galil family on pairs modulo t, degree eight, with second eigenvalue at most 5 sqrt(2), as in Hoory, Linial and Wigderson, *Expander Graphs and Their Applications*, Section 8. The sizes t² have bounded consecutive ratios.

For clarity reduce any such bipartite regular multigraph of degree d to a simple one. Replace each vertex by a path on 2d vertices. Connect the incident edges to distinct even positions, one edge at each position. The bipartition colors of those even positions agree with the old bipartition. There are no repeated pairs and the maximum degree is three. For an arbitrary cut round each path to its majority, breaking ties arbitrarily. Each split path costs at least one cut edge of the new graph, so the symmetric difference from the rounded cut is at most 2d times the new boundary size. The old boundary of the rounded cut is at most (1+d) times the new boundary, since at most d old edges per split path may be lost. If the old edge expansion is c_0, the smaller side of the original new cut therefore has size at most

    (2d + 2d(1+d)/c_0) times the new boundary size.

Thus the required c>0 is a constant. For sufficiently large graphs greedily pick ports on one side, then the other, removing fixed-radius balls. There are equal numbers on the two sides and every such ball has bounded size. Taking a sufficiently small fixed density on each side succeeds. Bounded consecutive ratios give enough ports with linear overhead, including padding for a bounded number of small sizes.

One alternative for the fields gives quite explicit reference sizes. For the lazy bipartite degree-16 graph just described one may use c_0=(8-5 sqrt(2))/2>2/5. After path replacement attach a private complete binary tree of height six at each port, with the port as root. Join its 64 leaves to one even position in each of 64 distinct old paths, choosing the needed side and never reusing a path. Use position zero, an endpoint. This requires at most 64 old vertices per port on either side, rounded up to the next square on both sides. The pre-field degree remains at most three. Use as reference sign the majority **after rounding the old paths**, ignoring the added trees. A minority port either incurs a cut on its tree or its 64 attachment edges, or all 64 positions are minority. In the latter case each of the 64 paths is split or has rounded minority sign. If b edges of the path-replaced base are cut, at most b paths are split and at most 17b/c_0 old vertices are rounded minority by the previous argument. Since 1+17/c_0<64, these remaining minority ports cost at most b in total. The charges use disjoint edges from the first case. This again proves (U2), with a simpler size estimate and without computing any distances. The pre-field reference graph also has uniform expansion, by the connected-cell argument in OneFamily.md Section 4. Only the base, before adding port trees, is used as the host in that note.

## 8. Spectral transfer

On a fixed reference sector let A=(C_r-h I)/a and B=F_r* H F_r. Equation (U2) gives B-eta n I<=A. Both are local sums of bounded incident norm and total term norm O(n) for the fixed parameters. This includes every sector, since reference edges only contribute constants or signs. For any fixed t and u with u>t+eta,

    || 1[B>=u n] 1[A<=t n] || <= exp(-c' n)                               (U9)

for some c'>0 independent of r and n. To verify it, put G=B-eta n I and consider W(y)=exp(yG)exp(-yA). For small fixed y>=0 the norm of exp(yG) A exp(-yG)-A is O(n y). Indeed the j-th commutator with G has norm <=C n C_0^j j! by summing connected sequences, since each step increases the support by at most a constant. Scalar shifts commute. The Hermitian part of W' W^(-1) is at most O(ny) I by G<=A. Integration gives ||W(y)||<=exp(C n y²). Insert the two spectral projectors on opposite sides and choose y small relative to u-t-eta. This proves (U9).

Take the direct sum over reference sectors with the same frame and use the adjoint. For any unit vector phi the probability of C<=h+a t n is at most

    sum_(four frames F) ( ||1[F* H F < u n] phi|| + exp(-c' n) )².            (U10)

The target projections act only on the old centers. The sector projection can only decrease the norm after this relaxation. Thus any low-band exclusion allowing free discard and one layer of global product flips transfers with a constant change of threshold and rate. One may instead first absorb the flips in the last layer when that layer is present. It is unnecessary to implement majority by the depth-bounded preparation.

## 9. Decision consequence

Given a constant gap for bounded-degree finite-dimensional local Hamiltonians with arbitrary imperfect completeness, use the bounded-error reduction of CSSConstruction.md to a fixed-degree signed XX and ZZ list with unit weights and linear size, allowing parallel occurrences. This first step uses the two signs of powers of commuting Pauli sums in the square-completion gadgets, and constant-size arithmetical grids. Unused original vertices can be dropped. Apply (U1)-(U2) with eta small relative to the resulting extensive gap. Only the one-way mean comparison is needed for the decision assertion. Conversely the final family itself is a subclass of bounded-degree qubit local Hamiltonians.

Here are normalization details when fixed rational thresholds and a common simple bipartition are desired. Arrange the intermediate number of edges and vertices to be fixed linear multiples of the original term count by the padding in CSSConstruction.md and isolated vertices. Use one site size and one bridge length. The count of fields of each type and side may vary, but their total count is fixed. Size both reference graphs for the worst case independent of the instance. Thus the additive shift per original term and the total edge count per original term are fixed up to the reference-size rounding, and depend on known constants. Equivalently take a larger rational upper shift and fill the difference, to a fixed small fraction of the promise gap, with disjoint frustrated four-cycles of a single axis. Each such cycle has minimum cost one. Add satisfiable isolated edges to reach a common linear total. Rounding every constant with fixed absolute error and rounding the cycle count changes energies by an arbitrarily small fraction of the gap for large inputs. A fixed repetition of the input handles small sizes. Take the shift and final edge multiplier sufficiently large to put the two rational thresholds strictly inside a<b<min(3a/2,1/4+a/2). This costs only a fixed factor. All gadget choices can be hardwired for the fixed input parameters. Finite spectral comparisons use ordinary algebraic matrices, so the constants also admit effective searches with strict slack.

In particular, for the **bounded-degree** conjecture with input-encoded local terms, one may require maximum degree six, simple joint bipartiteness, unit clauses, no external fields and disjoint color classes. This is a conditional equivalence of the decision conjectures. It provides no proof of either side. The degree bound is universal over the input locality, dimension, occurrence and fixed promise parameters. The scale of the induced gap is not universal.

Compare Hecker [arXiv:2609.39592](https://arxiv.org/abs/2609.39592), Section 9.1, for a single-interaction normal form, and the theory of universal Hamiltonians, including [Cubitt, Montanaro and Piddock](https://arxiv.org/abs/1701.05182). This construction allows four signed two-body interactions. Its target is a fixed positive error in extensive units and the direct bare-qubit sector inequality. There is no claim of a single interaction or inverse-polynomial simulation precision with the same resource scaling.
