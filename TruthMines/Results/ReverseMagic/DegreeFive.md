# Unit-strength simulation at degree five by two symmetric terminal pairs

Paper theorem, 26 December 2026. The maximum degree in UnitDegree.md and OneFamily.md can be reduced from six to **five**. Here is a proof, giving the changes to those two notes. The simulated alphabet, common bipartition, bare-qubit lower comparison, positive scale conventions and spectral transfer are unchanged. The price is a more complicated finite link. This bound does not require a classification or optimality claim about degree four.

## 1. The link

Use longitudinal notation Z, X and n=(I-Z)/2 locally at each spin, with transverse X. A constrained flip -n_i X_j needs one field and one edge. The longitudinal axis at i and the transverse one at j must be the same physical axis. Let P be the desired common physical axis of two exterior qubits. On them the terms of a link are

    -D_1 P_u - sigma D_2 P_v,        D_1=n_a-n_b,   D_2=n_c-n_d.                (5.1)

There are two terminal pairs A=(a,b), C=(c,d), all four spins longitudinal in P. Introduce a third pair W=(w,z) also longitudinal in P. For each of the two triples (i,j,k)=(a,c,w),(b,d,z) use

    F(i,j,k) = - (2 Z_k + X_k + Z_i Z_k + Z_j Z_k)/2 + sqrt(17) I/2.

On controls l,m immediately above A,C respectively put

    B = n_l + n_m + n_a+n_b+n_c+n_d
        - n_l(X_a+X_b) - n_m(X_c+X_d) + F(a,c,w) + F(b,d,z).

Their longitudinal axis is the opposite of P. A fork f feeds two arms, each of two ordinary spins h_i,k_i, ending in l and m respectively. Put t_1=l, t_2=m and

    J = B + n_f + sum_(i=1,2) [2(n_(h_i)+n_(k_i))
               - n_f X_(h_i) - n_(h_i) X_(k_i) - n_(k_i) X_(t_i)].

Finally attach a spine of length r>=1,

    Hs = 2 sum_(j=1)^r n_j - X_1/2 - sum_(j<r) n_j X_(j+1),
    H_r = Hs + J - n_r X_f.                                                   (5.2)

All axes alternate on the controlled-flip part. The two terminal pairs have the same depth. For the bipartition put u,v on one side, A,C on the other, W and l,m on the first. Color the two arms and spine by distance from the terminals. All edges use equal physical axes at their two endpoints. Reversing the terminal assignment, or applying the simultaneous swap a with b, c with d and w with z, has the evident symmetries. In particular this simultaneous swap negates both D_i.

The degree ledger, before replacing a unit field by a private port edge, is as follows.

| spin | pair incidences | longitudinal fields | transverse fields |
| --- | ---: | ---: | ---: |
| ordinary spine, h_i, k_i | at most 2 | 2 | 1 |
| f, l, m | 3 | 1 | 1 |
| a,b,c,d | 3 | 1 | 1 |
| w,z | 2 | 2 | 1 |

The W pair is the reason the two arms interact. Its longitudinal biases keep the terminal excitation costs large, and its transverse term leaves a nonzero response. It is important that both arms are fed by the **same** rare fork event.

## 2. A uniform complement gap, including the endpoints of the field interval

Let x,y be independent scalar signs in {1,-1}. We prove that

    J - x D_1 - y D_2 >= 0

has precisely one kernel line, independent of the signs. It has f, both arms, l,m,A,C all zero and the two W spins in their individual ground state for these zero terminals. The same holds for x=y=0 by averaging. Thus it also works for contractions on distinct external bits by simultaneous diagonalization and convexity, with a uniform positive gap off this line.

We give rational certificates. For fixed longitudinal bits of i,j, minimizing F(i,j,k) over k costs, according as i+j is 0,1,2,

    0,     (sqrt(17)-sqrt(5))/2 > 94/100,     (sqrt(17)-1)/2 > 156/100.

Thus it dominates the corresponding diagonal matrix V=diag(0,94,94,156)/100 tensored with identity. This is a full-space operator inequality even when the i,j spins will be flipped elsewhere. For eigenvalues L,M in {0,1} of n_l,n_m, define on a,c

    T(L,M,x,y) = V + (1-x)n_a + (1-y)n_c - L X_a - M X_c.

The bound for b,d is T(L,M,-x,-y). At L=M=0 the only possible kernel has all four terminals zero, and the exact F terms then specify W uniquely. For L>=M and L=1, the following are the leading minors of 100 T+q I in order 00,01,10,11.

| L M | x y | q | first | second | third | fourth |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1 0 | - - | 31 | 31 | 10075 | 24375 | 13558125 |
| 1 0 | - + | 31 | 31 | 3875 | 9375 | 2878125 |
| 1 0 | + - | 64 | 64 | 22912 | 40096 | 15720320 |
| 1 0 | + + | 64 | 64 | 10112 | 17696 | 2773120 |
| 1 1 | - - | 63 | 63 | 12491 | 889287 | 100648653 |
| 1 1 | - + | 96 | 96 | 8240 | 1313600 | 36947200 |
| 1 1 | + - | 96 | 96 | 27440 | 1313600 | 36947200 |
| 1 1 | + + | 131 | 131 | 19475 | 2131875 | 22348125 |

By Sylvester's criterion the loss for each triple is <q/100. Pairing opposite signs, the losses sum to at most 95/100 for one control and 194/100 for both. Exchange the arms for L<M. Consequently B-x D_1-y D_2 is positive with the asserted kernel on its bits.

For f=0, the rest of J is bounded below by B plus n_(h_i)+n_(k_i) summed over the two arms, including the two control-flip terms in this bound. This establishes the kernel assertion in that block. For f=1 use the preceding positivity of B with the exterior signs. The terms of one arm, for any value of X_(t_i), are bounded below by

    2 n_h + n_k - X_h - n_h X_k > -(48/100) I.

Indeed after multiplication by 100 and addition of 48 I the leading minors are 48, 7104, 281792, 7983616. Thus n_f pays both losses with positive slack. This proves the claim for J, using order inequalities only, without conditioning any state on noncommuting controls.

## 3. Decay on the weaker spine

Let E_s,chi_s be the isolated spine ground energy and positive unit vector, and let Q_s be the complement of this line. Positivity and uniqueness follow from the connected flip graph. We have

    Hs >= sum_j n_j + n_r - I/2,     E_s <= 1-sqrt(5)/2 < -1/10.

For the upper bound optimize just the first spin with the rest zero. In consequence the squared component of chi_s away from the vacuum is at most E_s+1/2. Any unit vector orthogonal to chi_s has vacuum probability at most that same bound. It follows that

    Q_s (Hs-E_s-n_r) Q_s >= -2 E_s Q_s >= (1/5) Q_s.                           (5.3)

For j>=1 let q_j be the norm of the component of chi_s having a one somewhere in j,...,r. Put q_0=1. The block of Hs-E_s there is bounded below by 1/2. Its only incoming transition flips j and requires the rightmost one at j-1, or the vacuum if j=1. Taking an inner product in the ground equation gives

    q_j/2 <= sqrt(q_(j-1)² - q_j²),     ||n_r chi_s|| <= (2/sqrt(5))^r.

For the coupling -n_r X_f keep first only its Q_s to Q_s block. By (5.3) and Section 2 the resulting shifted link, at any pair of exterior signs, has a gap bounded below over the line chi_s times the kernel vector of J. Restoring the omitted blocks has norm at most 3 q_r. Write E_r and chi for the isolated link ground energy and unit vector at x=y=0. Then |E_r-E_s|<=3 q_r, and chi is within O(sqrt(q_r)) of that product line. As in UnitDegree.md, for Hc=H_r-E_r, P_c the projection onto chi and Q_c its complement, we obtain

    Q_c (Hc-x D_1-y D_2) Q_c >= gamma Q_c                                     (5.4)

uniformly for all external signs and all large r. This time no share of the exterior energy is needed. Indeed restriction to Q_c has at most O(q_r) squared projection onto the common truncated kernel. Restoring the coupling and scalar shifts costs O(q_r). Equation (5.4) also holds for commuting sign observables on other bits and after adding arbitrary nonnegative exterior terms.

In the ordinary longitudinal basis the flip graph of the isolated link is connected, all off-diagonal entries nonpositive. Simultaneous swap leaves the unique positive chi invariant. Consequently

    <chi,D_i chi>=0,    p=||D_1 chi||²=||D_2 chi||²>0,   p=O(q_r).

The equality of the squared norms also uses exchange of arms. Put s=sqrt(p). As in the earlier proof, every fixed polynomial in r times s tends to zero. The ground-to-complement coupling in (5.1) has norm <=2s.

## 4. Positive representation and the two-site module

Use exactly the two order trees and old central bit of UnitDegree.md Section 3. Replace each of the two center-to-tree links by (5.1)-(5.2) with positive sign and length r_0. The other links later run between distinct leaves. At either kind of link, assign A to one endpoint and C to the other. The old endpoint degrees are unchanged, two incidences on each. Every site and every tree including its fields has degree at most five. The same two site symmetries work with the simultaneous three-pair swap of the relevant link in place of the previous terminal swap. The doublet and the convergence of its central compression follow by the truncated-kernel argument as before, using (5.3)-(5.4) and the finite tree gap.

Here is the positive representation needed both for the leaf signals and for the link response. On an X link use longitudinal bases except that each of A,C,W uses the four letters

    00,    S=(10+01)/sqrt(2),     T=(10-01)/sqrt(2),    11.

For any of these pairs let D be the difference of its two n's and U the average of its two Z's. Then U is diagonal, D exchanges S and T and is zero on 00 and 11. The sum of the pair's transverse flips connects 00 and 11 to S with entry sqrt(2) and kills T. The two longitudinal edges from A to W contribute -U_A U_W - D_A D_W and likewise from C to W. The bias fields give diagonal terms. Thus the link matrix is real with nonpositive off-diagonal entries in this basis. In particular D_1,D_2 have nonnegative entries.

The simultaneous swap has sign given by the parity of the three T letters. At fixed fork value one, every configuration of the arms, controls and three pairs with a given parity connects to every other with that parity. Set the ordinary arms and both controls to ones, so all even letters can be moved to S. Use D_A D_W and D_C D_W to move the T letters in any way preserving their parity. Undo the ordinary settings in reverse order. The same reasoning works with the full spine attached. The isolated chi in this basis is supported on the even class and can be chosen strictly positive there by Perron-Frobenius. Its overall sign agrees with the all-zero coefficient in the ordinary basis.

At a site keep the Z link entirely in the longitudinal basis. Use the previous physical Z bases on the center and both trees. The D_A X_center and D_C X_root moves of the X link connect the two possible parity classes by changing the central bit or the tree parity at the same time. Within a tree parity, edge flips generate all changes. The Z tree and the Z link can be changed freely. These moves give precisely the two classes of the lifted logical Z, with a connected flip graph and nonpositive off-diagonal entries in each. The lifted logical X permutes the classes. This proves the strict positive leaf coefficient m, identical for both axes by physical axis exchange. The isometry and bare central comparison of UnitDegree.md therefore hold with these new sites.
## 5. Quantitative transmission through the fork

Strict positivity for each r would not suffice here. We need a lower bound on a cross response relative to the one-arm intensity p. We prove that for numerical c>0 and a fixed integer L,

    <D_1 chi, (Hc+s I)^(-1) D_2 chi> >= c p / (1+r)^L.                         (5.5)

First ||n_f chi||² >= c_0 p for some fixed c_0>0. Let Y project onto the complement of the zero-fork ground vector on **all arm and pair bits except f**, including l,m,W. Here zero-fork means the vector of Section 2 at n_f=0. Then D_1 annihilates its complementary line and p<=||Y chi||². For the ground equation remove the term -n_f (X_(h_1)+X_(h_2)). The remaining operator preserves Y. On Y the arm part has a fixed gap g>0 by Section 2 at x=y=0 with f=0. The rest Hs+n_f-n_r X_f is at least E_s - 3 q_r by the spine truncation. As |E_r-E_s|<=3 q_r, projecting the equation gives

    (g/2) ||Y chi|| <= 2 ||n_f chi||

for all sufficiently large r. This proves the comparison.

Fix the three-pair representation and a particular configuration of the ordinary spine with f=1. For the remaining finitely many coordinates in the even class choose a reference configuration b_* with both controls and all ordinary arm spins one and all three pair letters S. Along each edge of a path in the fixed-fork flip graph the magnitude of the negative off-diagonal entry is bounded below by a positive constant. All diagonals of Hc are at most C(1+r). By the nonnegative ground equation each step can reduce a component by a factor of at most C'(1+r). The fixed graph in Section 4 is connected with finite diameter independent of r. Therefore after summing squared components over the distinct spine configurations,

    sum_spine chi(spine,1,b_*)² >= c_1 ||n_f chi||² / (1+r)^L0

for fixed L0. One can take K=2^6 times 4^3 as an upper bound on the number of remaining coordinates and L0=2K. This very weak polynomial bound suffices.

Acting on b_* the two differences D_1 and D_2 create a T letter in A and C respectively. The resulting configurations are joined by two off-diagonal steps of magnitude one via W, using -D_A D_W and -D_C D_W. For M>=||Hc+s I|| with M=O(1+r) the identity

    (Hc+s I)^(-1) = sum_(j>=0) [I-(Hc+s I)/M]^j / M

is entrywise nonnegative term by term. Keep the two steps just described, and the nonnegative coefficients of D_1 chi,D_2 chi at their endpoints. This proves (5.5) with L=L0+3. The proof uses a common fork to keep the two-arm comparison polynomial even though p itself can be exponentially small.

## 6. Effective coupling and transfer

Use the two-site isometry G of UnitDegree.md Section 4 with this isolated chi, the same positive site terms and A=H_u+H_v+Hc. For the positive X link let L'=D_1 X_leaf,u+D_2 X_leaf,v. In the positive representation L' is entrywise nonnegative, A has nonpositive off-diagonal entries, and the columns of G are nonnegative. The lifted order at each endpoint commutes with the link. Flipping both logical orders and swapping all three pairs gives a symmetry. Thus the effective matrix -G* L' Q_c R^(-1) Q_c L' G has only a scalar and an XX term, with the sign reversed for a negative edge. The symmetries also identify the coefficients for every placement, reversed orientation and axis.

As in UnitDegree.md, (5.4) and the off-diagonal coupling norm <=2s imply that A+s I plus or minus L' are positive definite for large r. Expand the full inverse of A+s I-L' about A+s I. All terms have nonnegative entries. The 00,11 entry of the first term of the sandwiched inverse is bounded below by its two cross choices, equal in sum to

    2 m² <D_1 chi, (Hc+s I)^(-1) D_2 chi>.

Here the two site ground projections can be inserted because the sites are acted on separately at opposite ends of the resolvent. Replacing the full inverse by the inverse on Q_c at shift zero costs O(p^(3/2)) after sandwiching, by the identical block inverse argument, since the exterior share is unnecessary in (5.4). Consequently the effective -XX coefficient beta satisfies

    c m² p / (1+r)^L <= beta <= C p.

For simultaneous insertion use exactly Section 5 of UnitDegree.md. In this instance even A_e itself is at least gamma Q_e by (5.4). The Taylor and absorption losses are O(n(r² s³+beta s)) in addition to the central comparison. Dividing by n beta gives a bound tending to zero at each fixed site, since (1+r)^(L+2) s tends to zero. First choose the site accuracy, then the common link length. Thus (U1)-(U2) and (U9)-(U10) hold at degree **five**. Every spin of the new link has a field. The reference graphs and color placement are unchanged and the old site centers remain within distance two of a reference. This proves the degree-five normal form, including the decision equivalence of UnitDegree.md Section 9 with correspondingly fixed positive parameters.

## 7. The common family

Take the new blocks in OneFamily.md, checking maximum degree five for accepted programs and keeping the bound four on their designated reference degrees. A minor change to the final host keeps degree five everywhere. At each base vertex concatenate the assigned cycle branch and the assigned path. If the vertex has cycles, attach the path to a distinct spare vertex on its last cycle. Without cycles attach it directly to the base. Thus a base vertex needs at most three internal edges, one reference attachment and one branch. The new maximum branch length remains absolutely bounded. Bipartition choices, edge count, minimum formula, commutation and the expansion proof are unchanged. In particular (G1)-(G2) hold on one expanding family of simple bipartite graphs of maximum degree five.

This gives a second mechanism proving the earlier degree-six statements as well. The older one has a smaller finite end and provides an example of recovering a missing gap from the exterior. The present proof uses a uniform end gap and a two-step positive transmission estimate. Neither argument furnishes a threshold independent of the terminal circuit depth.
