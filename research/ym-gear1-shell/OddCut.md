# The signed replica estimate XIX. Cutting odd periods, a uniform complex disk for consecutive Wilson cubes and the ordinary trigger

The theorem here transfers **two free-grid moment bounds** to periodic tori of either parity. Take the two bounds in section 3 as hypotheses throughout. The code verifies the transfer constants, not the free-grid hypotheses. All partition functions use Haar probability.

## 1. Result

On the four-dimensional periodic SU(2) cube of integer side n, the ordinary Wilson partition at complex coupling z has **no zeros on the closed disk** of the indicated radius, for all \(n\ge N\). The last columns concern the proof.

| N | radius | coefficient multiplier \(\mu\) | log expansion rate \(\delta\) |
|---:|---:|---:|---:|
|320|.750|.7515|.003|
|512|.827|.83305|.0006|
|1024|.897|.9084|.0014|
|2048|.936|.951|.0012|
|8192|.968|.9862|.0011|
|24576|.976|.995|.0009|
|262144|.980546|1|.0002|
|2097152|.980546|1|.0006|
|100000000|.98115|1.00067|.00003|

In fact for the envelope of §2, at any one row,
\[
   \sum_{A\ni p}|c(A)|\exp((\theta+\delta)|A|)<\theta,\qquad
                              \theta=.016345,                                 \tag{1}
\]
where c is the square-free joint Haar cumulant of the mean-zero face functions. Thus even the real character envelope at \(b=1.070\) itself works on both parities starting at \(2^{18}\).

## 2. Character comparison

Use normalized Haar probability and plaquette weight \(\exp(z\chi_1/2)\), with \(\chi_j\) the SU(2) character at twice-spin j. Factoring out \(2I_1(z)/z\) leaves \(1+f_p\), with
\[
 f_p=\sum_{j\ge1}(j+1)d_{p,j}\chi_j,\qquad
 u_j(z)=I_{j+1}(z)/I_1(z).
\]
For the disk of radius x in the table we have \(|u_j(z)|\le\mu u_j(b)\) for every j at \(b=1.070\). The proof of (1) allows arbitrary, possibly inhomogeneous complex \(d_{p,j}\) with this last absolute bound. Factorial decay ensures absolute character summability on each finite set.

Here are details. For \(|z|\le1.2,\ k\ge1\), the normalized series \(k!(2/z)^k I_k(z)\) differs from one by at most \(\exp(.36/(k+1))-1<1\). For the ratio \(R_k=I_{k+1}/I_k\) the recurrence is
\[
               R_k(z)=\frac{z}{2(k+1)+z R_{k+1}(z)} .
\]
The series for \(R_k(z)/z\) in \(-z^2\) has nonnegative coefficients. Expand the recurrence as a geometric series and induct on degree simultaneously for all k. It converges past the radii used here by the nonvanishing estimate. Thus the exact maximum of \(|R_k|\) on the disk is \(p_k=J_{k+1}(x)/J_k(x)\), at \(ix\), with J the ordinary Bessel function. The code checks \(p_1<\mu R_1(b)\) by the power series. For \(k\ge2\),
\[
 p_k\le \frac{x}{2(k+1)-x^2/(2(k+2)-1)},\qquad
 R_k(b)\ge \frac{b}{2(k+1)+b^2/(2(k+2))}.
\]
For the former, \(p_l\to0\) and backward induction gives \(p_l\le x/(2(l+1)-1)\) for \(l\ge2\), as \(x^2/5<1\). The latter follows by positivity. Cross multiplication is weakest at \(k=2\), where the code checks the comparison. Multiply the ratios. This also gives \(|u_j(z)|\le u_j(1)\) throughout \(|z|\le.75\).

## 3. Ordinary moments on a cut box

Say a face set is connected if its adjacency by shared links is connected. For each connected set B, let \(M(B)\) denote the sum of the absolute Haar moments at fixed nonzero labels including their coefficients at the **unit multiplier** \(\mu=1\). We use precisely the following inputs on finite free subsets of the full lattice, with \(y=1.04884\).

1. At weight \(y^{|B|}\), the sum of \(M(B)\) over connected sets containing a specified face is at most .016339. At a specified link, requiring use of the link and avoiding any two specified incident faces, the sum is at most .020423.
2. Given h specified links, leave their variables unintegrated. Sum the supremum of the modulus of the partial Haar moment over all fixed labels and sets such that **each** connected component uses a specified link. Include the empty set. At the same weight the sum is at most \(\exp(10.7 h)\).

In the first bound a restriction to a smaller free set is by enlargement in the absolute sums.

On the n cube we obtain instead
\[
    y_n=y\exp(-(6\log n+56)/n),\qquad
    C=.016340,\quad I=.020424                                             \tag{2}
\]
for the two sums in input 1. The proof uses all cuts with equal probability. Choose the origin independently in every direction. Use representatives \(0,\ldots,n-1\) for the base of a positive face. Lift it with the same base and both positive steps into the free vertex box \([0,n]^4\). Count h crossings for B, one for each face and each of its two directions in which its base coordinate equals \(n-1\). A face in a double cut contributes twice. For \(k=|B|\), \(\mathbf E h=2k/n\). Put \(\tau=3\log n+28\). Jensen gives
\[
                        y_n^k\le y^k\,\mathbf E e^{-\tau h}.
\]
Take a fixed cut after this comparison.

If \(h=0\), incidences are unchanged, and the face-root or link-root sum is bounded directly by input 1. For a link-root lift, an excluded face that would cross a cut cannot be present. The corresponding incident face in the full free grid can still be forbidden. If the root link itself crosses, there is no term at zero crossings.

For nonzero moments, any nonempty crossing layer has at least four faces. At every used link at least two faces occur, by the zero mean of a nontrivial representation. In a fixed layer, crossing faces form a simple graph on the transverse three-dimensional torus. Its vertices are crossing links and every nonisolated vertex has degree at least two. The girth is at least four. Thus \(h>0\) implies \(h\ge4\).

At a crossing record the lifted face and its crossing direction. There are \(12n^3\) possible records at this cut. The tangential link at the upper end of the face has been moved to the coordinate n. Pin both this copy and its coordinate-zero copy. This uses at most \(2h\) pins D. These pairs include **all** identifications required to return to the torus. Indeed every directed link on a lifted face starts at its base or at the base plus just one coordinate vector. A moved start therefore lies at n in exactly one coordinate. Condition first on the common torus values of these pins. The remaining used links are integrated independently. The desired absolute moment is at most the supremum of the partially integrated free moment over independent pin values.

Every lifted component touches D. Otherwise it could not be joined to the component of a crossing face by the identifications, contrary to connectedness before the cut. For each set of records the lift is injective on supports and labels. We may now discard the root requirements for the positive-crossing sum and use input 2. Its total price is at most
\[
       \sum_{h\ge4}(12n^3 e^{21.4-\tau})^h
                 \le\sum_{h\ge4}(1/50)^h<10^{-6}.
\]
This proves (2). The number of sites does not appear as an extra factor in this use of Jensen.

## 4. A second cut for the cumulant

Fix any forest F of links. In the moment-cumulant formula split each moment into components for adjacency through links **outside** F. The partial integral on the retained forest is gauge invariant and hence constant by setting forest links to the identity, so the split is exact. For a fixed partition into such connected blocks, the possible regroupings are partitions into independent sets of their contact graph by common links outside F. The coefficient is the linear coefficient of the chromatic polynomial, whose absolute value is at most the number of spanning trees by deletion-contraction. We can enlarge the block class to all connected sets. Each tree edge can use one witnessing link outside F.

In a freshly cut box keep only the noncrossing links matching the following parity pairs, with the coordinates as bits,
\[
 (0,1),(2,6),(3,11),(4,12),(5,7),(8,10),(9,13),(14,15).
\]
It has one edge on each binary square. At a vertex all kept links are along just one axis. They form a forest since wrap links were removed. Each face away from the cut has one kept link. If d(B) counts faces with one or both crossings, a block B with nonzero moment consequently uses at most
\[
                      3|B|/2+d(B)/2
\]
links outside F, by twice incidence. This does not require bipartiteness of the torus. For the full support A of a square-free cumulant, \(\mathbf E d(A)\le 2|A|/n\). A second Jensen inequality gives
\[
 e^{(\theta+\delta)|A|}\le
  \mathbf E\exp((\theta+\delta+I/n)|A|-I d(A)/2).
\]
Apply the preceding tree bound at the cut inside this expectation. The exponent on the right is additive over the disjoint blocks.

Root at the block of the distinguished face. On a tree edge, the parent uses at least two faces at the witness link. Designate two such faces to be excluded by the child. By induction on depth the incoming child sum before choosing the link is at most I. To see this, order the distinct children and divide by their factorial, then relax all disjointness except the two exclusions. The descendants cost at most \(\exp(I(3|B|/2+d(B)/2))\). This cancels the d term. Thus for each block the total multiplier on \(M(B)\) is at most
\[
       \left[\mu \exp(\theta+\delta+(3/2+1/n)I)\right]^{|B|}
                   \le y_n^{|B|}.                                             \tag{3}
\]
The code checks (3) at the lower size in each row. The allowance increases with n. Now (2) proves the induction at the incoming link, and bounds the root by \(C<\theta\), giving (1).

## 5. The periodic comparison

By moment-cumulant inversion the normalized partition is a gas of the supports A with exclusion by common face. In its logarithm bound connected coefficients by trees as above, now with repeated occurrences allowed. Root at a chosen occurrence of a face. Each child may select a common face in its parent and the ordered-series factorials give unordered children. By induction (1) bounds the total price entering a face by \(\theta\), since the descendants of A cost at most \(\exp(\theta |A|)\). Thus the log expansion is absolutely summable at weight \(e^\delta\) per occurrence of a face, with weighted sum at most \(6\theta n^4\). Exponentiate first near fugacity zero and then through one by convergence. Together with the nonzero single-face mean this proves the disk claim.

For homogeneous data on two equal-sided cubes \(n<m\), the contributions per site below \(4n\) occurrences agree. In each moment in a surviving term the crossing graph used in §3 applies on every layer. A connected support below this count therefore misses a layer in each direction, lifts to the full grid and has width at most \(n-1\) in each direction. Projection to either torus preserves the incidences. Root at one face occurrence for counting per unit volume. The single-face constants cancel. Consequently
\[
                |P_n-P_m|\le12\theta e^{-4\delta n}.
\]
For real \(0\le b\le1.070\), all \(u_j(b)\le u_j(1.070)\) by monotonicity of successive Bessel ratios. For example each is a product of tilted first moments on the interval with fixed even densities proportional to \((1-s^2)^{k-1/2}\), whose derivatives are variances. With \(P_n=n^{-4}\log Z_n\), monotonicity of the pressure per site when lengthening any axis gives, at \(m=2n\),
\[
     D_{2n}=\log Z(n,2n,2n,2n)-\tfrac12\log Z_{2n}
          \le 96\theta n^4 e^{-4\delta n}<e^{-159}
\]
for \(n\ge 2^{18}\) with \(\delta=.0002\), or \(n\ge 2^{21}\) with \(\delta=.0006\). Use monotonicity of the final bound in n on each range. The displayed estimate bounds the ordinary periodic trigger. It does not establish its behavior through crossover.

Run oddcut.py with standard Python. It checks the log and coefficient inequalities with fractions, the parity matching on all binary values and the lift on all faces at sides 4 to 7. These last checks concern the geometry only.
