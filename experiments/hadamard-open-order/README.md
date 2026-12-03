# Prime normalizers and an affine obstruction for real Hadamard matrices

In the signed automorphism group of a real Hadamard matrix of order 2876, every subgroup of order 719 is Sylow. Its normalizer modulo that subgroup embeds in the direct product of the quaternion group of order eight and the cyclic group of order two. This restricts every signed row-and-column automorphism normalizing the subgroup. The same bound holds at 21 other orders in the December 2026 catalogue.

At the smaller order 2676, the normalizer of any subgroup of order 223 has order prime to 37. A separate finite calculation rules out the periodic T-sequence construction obtained by affinely rearranging the four published length-223 Goethals–Seidel words and transforming the four channels. Existence remains open at both orders.

## A theorem for orders four times a prime

Let $p\equiv11\pmod{12}$ be prime. Write $G$ for the group of signed permutation pairs $(R,C)$ satisfying $RH=HC$, for a real Hadamard matrix $H$ of order $4p$. Let $P\le G$ have order $p$, and write $N=N_G(P)$. Let $M\le\mathbb F_p^\times$ be its conjugation image on $P$. Then

1. $P$ is Sylow and $N/P\hookrightarrow Q_8\times M$.
2. For every odd prime $\ell\mid |M|$, there exist four positive odd integers $r_i\equiv\pm1\pmod{2\ell}$ satisfying $\sum_{i=1}^4r_i^2=4p$.
3. If no odd prime factor of $p-1$ passes this test, $N/P\hookrightarrow Q_8\times C_2$. In particular $|N|\mid16p$ and $N/\langle P,(-I,-I)\rangle\hookrightarrow C_2^3$.

Here transposition is outside the chosen group action. The equations impose no assumption that the full matrix comes from a Goethals–Seidel or Williamson array.

### The orbit matrix

Choose a generator of $P$. A signed permutation of order dividing $p$ has positive sign product on each cycle, since $p$ is odd. By diagonal sign changes on the two sides, represent the generator by ordinary permutations. These permutations are similar via $H$, hence have the same number $f$ of fixed positions. Neither permutation can be the identity: the relation $RH=HC$ and invertibility of $H$ would force both to be the identity. For a moving column cycle $O$, the vector $H\mathbf1_O$ has squared norm $4p^2$. Every fixed row is constant on $O$, contributing $p^2$ to that squared norm. Thus $f\le4$. Also $f\equiv 4p\pmod p$, so $f=0$. The same reasoning applies to each order-$p$ element. A nontrivial point stabilizer in any $p$-subgroup would contain such an element. Consequently every $p$-subgroup acts freely on the row positions, so its order divides $4p$.

Label each of the four orbits on each side by $\mathbb F_p$ with generator acting as $x\mapsto x+1$. The sixteen blocks are circulants. On the normalized orbit indicators the map $H$ has matrix $A$, with entries the individual circulant sums. Both $H$ and $H^t$ preserve the corresponding orbit-constant subspaces in the two directions. Thus $AA^t=4pI_4$, with all entries odd.

A member of $N$ permutes the orbits. On each it has a constant sign and coordinate map $x\mapsto ax+b$. The multiplier $a\in M$ is the conjugation exponent and is common to all eight orbits. Indeed, write a signed action on a basis element as $e_{j,x}\mapsto s(j,x)e_{\pi(j),f_j(x)}$. Intertwining translation by one with translation by $a$ gives $s(j,x+1)=s(j,x)$ and $f_j(x+1)=f_j(x)+a$. The two induced signed permutations on orbit constants stabilize $A$. In the joint kernel of this action and the multiplier map, the action on rows consists of translations on each of the four fixed orbits with positive sign. Since $R$ determines $C$, the kernel embeds in the additive group $\mathbb F_p^4$. It contains $P$, hence equals $P$ by the Sylow bound.

### The stabilizer of an odd four-frame

For a prime $p\equiv11\pmod{12}$, we show that for every odd integral $4\times4$ matrix $A$ with $AA^t=4pI$, its two-sided signed permutation stabilizer is $Q_8$. Identify half of each row with a quaternion $x$ in the Hurwitz order $D$ (coordinates all integral or all half-integral), with norm $p$. Reduction gives $D/pD\cong M_2(\mathbb F_p)$, taking conjugation to adjugation and norm to determinant. For an explicit splitting send $i$ to the matrix with rows $(0,1),(-1,0)$ and $j$ to the matrix with rows $(a,b),(b,-a)$, where $a^2+b^2=-1$. Existence follows by intersecting the squares and minus one minus the squares, each of size $(p+1)/2$. The images anticommute and square to $-I$. The images of $j,ij$ are independent symmetric traceless matrices since $a^2+b^2\ne0$. Together with $1,i$ they form a basis. The index of the integral-coordinate lattice in $D$ is two, invertible modulo $p$.

The span of the four reductions consists of singular matrices because the norm of any integral combination of the four orthogonal half-rows is divisible by $p$. Each individual reduction is nonzero since membership in $pD$ would make its norm divisible by $p^2$. A linear space of singular two-by-two matrices has a common image line or a common kernel line. Indeed, two independent rank-one matrices $uv^t, st^t$ have singular sum exactly when $u,s$ are parallel or $v,t$ are parallel. If the first pair shares just its image, any third must share that image to have singular sum with both. The kernel case is identical, and a one-dimensional space admits both descriptions.

Fix a half-row $x$. In the common-image case, every other half-row $y$ satisfies $\bar x y=0\pmod {pD}$. Thus $u=\bar x y/p\in D$ has norm one and real part zero, the latter by orthogonality. The only possibilities are $\pm i,\pm j,\pm k$. Since $y=xu$, the eight signed half-rows form $xQ_8$, where $Q_8=\{\pm1,\pm i,\pm j,\pm k\}$. In the common-kernel case $y\bar x=0\pmod{pD}$ and the frame is $Q_8x$. Right or left multiplication by $Q_8$, respectively, acts transitively on the frame by signed coordinate permutations.

The reduced span of $xQ_8$ is $xM_2$, a plane of matrices with common image. That of $Q_8x$ is $M_2x$, a plane with common kernel. These two types are distinct. Any signed coordinate permutation can be composed with left multiplication by a coordinate unit to fix $1$. Such multiplication has positive determinant and preserves each plane type. On the imaginary coordinates the resulting orthogonal map preserves the cross product for determinant $+1$ and reverses it for determinant $-1$. Accordingly it is a quaternion automorphism or anti-automorphism. These maps preserve $D$ and reduce modulo $p$. An anti-automorphism interchanges right and left ideals and hence interchanges the two plane types. It follows that a determinant-negative coordinate permutation cannot stabilize the frame.

No three coordinates of $2x$ have the same absolute value: $4p=a^2+3b^2$ is impossible modulo three. Nor can there be two equal pairs, since the equation $2p=a^2+b^2$ is impossible modulo eight for odd $a,b$ and $p\equiv3\pmod4$. All coordinates are nonzero. After changing signs to make them positive, any nonidentity signed permutation fixing $x$ would therefore be a single transposition, of determinant $-1$. The frame stabilizer has trivial point stabilizer. Transitivity now gives exactly the indicated $Q_8$. Each signed coordinate permutation preserving the signed rows determines a unique compatible signed row permutation since $A$ is invertible. This proves the first assertion about $N/P$.

### Restricting the multiplier

For an odd prime $\ell\mid |M|$, choose a preimage of an order-$\ell$ element of $M$. Raising it to the prime-to-$\ell$ part of its order gives an $\ell$-element whose image still has order $\ell$. Its action on orbit constants is trivial because the stabilizer has order eight. It therefore preserves each block with positive signs. On that block's difference coordinate its action is $t\mapsto at+b$ with $a$ of order $\ell$. This permutation has one fixed point and $(p-1)/\ell$ cycles of length $\ell$. The number of these cycles is even. Their signed contributions sum to a multiple of $2\ell$, giving each block sum the residue of its one fixed sign. Orthogonality of a quotient row gives assertion 2. Since $p-1\equiv2\pmod4$, eliminating every odd prime leaves $|M|\le2$. The global sign has image $(-1,1)$ with first coordinate the central involution in $Q_8$. Quotienting the embedding by this central subgroup proves assertion 3.

For $p=719$, the sole odd prime factor of $p-1$ is 359. The only permitted absolute sum up to $\sqrt{2876}$ is 1, so the four squares cannot sum to 2876. Repeating the same exact test on the catalogue gives these 22 orders:

```text
2876 3452 3788 4076 4748 5036 5132 5276 5468 5708 5756
5948 6236 6476 7628 7916 8108 8156 8252 8396 8828 9836
```

The factor 16 is attained at order 44. The certificate constructs the Williamson array with the four symmetric circulants printed in `verify.py`, checks its full Gram matrix, and uses the simultaneous block shift as $P$. For each multiplier $+1,-1$ it finds eight different signed permutations of the four row orbits with zero translation offsets that send the set of signed columns to itself. Each extends uniquely to a signed column permutation and normalizes $P$ (the faithful row projection suffices). These sixteen row actions represent different cosets modulo $P$: a nontrivial block shift would change the common zero offset. Since the sole odd prime factor of $11-1$ is 5 and $9^2>44$, the theorem bounds the quotient by 16. Equality follows.

The order-2396 arithmetic also excludes both 13 and 23. The existence of Hanson's matrix is compatible with this restriction.

## A forbidden prime in the normalizer at order 2676

Suppose more generally that $H$ has order $tp$, with $p$ an odd prime and $t<p$, and that $P$ has order $p$. The moving-cycle norm argument gives $f p^2\le tp^2$, so $f\le t<p$ and $p\mid f$ imply $f=0$. Hence the quotient has $t$ cycles on each side, and a $p$-subgroup acts freely, so $P$ is Sylow. Its normalizer modulo $P$ embeds in the product of two signed permutation groups on $t$ coordinates and the multiplier group. The proof of the joint kernel above uses only the free cycles and works verbatim.

Let $\ell>t$ be an odd prime divisor of $p-1$. If it divides the order of the normalizer, then it divides the conjugation image, since the two signed permutation groups have orders $2^t t!$ and the kernel has order $p$. An $\ell$-primary lift with multiplier of order $\ell$ acts trivially on both sets of signed orbit indicators. The same fixed-sign argument forces all quotient entries to be $\pm1$ modulo $2\ell$. When $2\ell-1>\sqrt{tp}$, every entry must therefore have absolute value one. Its row would have squared norm $t$ instead of $tp$, a contradiction.

For $t=12$, $p=223$ and $\ell=37$, we have $37>12$ and $73^2>2676$. Thus **37 does not divide the order of the normalizer of any order-223 subgroup at order 2676**. In particular no subgroup of order $223\cdot37$ can occur in the signed automorphism group: in such a subgroup the Sylow 223-subgroup would be unique and normalized by all of it. This does not exclude a 37-element elsewhere in the automorphism group.

## Testing five cyclic quadruples for a T-sequence lift

A periodic T-sequence of length $p$ is a quadruple of ternary words with one nonzero sign at each index and total periodic autocorrelation zero at every nonzero shift. The corresponding circulants are T-matrices. Hexagon [already establishes](https://hexagonmath.org/pdf/2611.00637v1) zero constant-product lifts under single-block shifts, reversals, and the eight surviving sign classes in ${\pm1}^3$. Our finite search extends this result to every nonzero relative multiplicative dilation $a\notin\{\pm1\}$ and shows that each such dilation breaks complementarity. The Cooper–Wallis construction combines T-sequences with a Williamson-type quadruple of order $w$ to give Hadamard order $4pw$. In particular $p=223,w=3$ targets 2676. A symmetric circulant Williamson quadruple at $w=3$ has first rows $(+++),(+--),(+--),(+--)$. See the survey for the product theorem. [Egan et al., constructions using T-matrices](https://arxiv.org/abs/2610.27175v2)

Start with one of the five specified quadruples of published binary periodic words. Allow a separate invertible affine map on the cyclic index and a constant sign for each word, and permute the words. Precompose the four affine maps with the inverse of the first. This fixes the first word in its original orientation and phase, while preserving both required identities, since the common multiplier only permutes the nonzero shifts. The transform may use any one fixed real $\pm1$ Hadamard matrix of order four, divided by four. All such matrices are equivalent by signed row and column permutations: make the first row and column positive, whereupon the lower three rows each have just one more positive and these positions are distinct.

For the normalized Sylvester transform, a sign column is sent to a signed coordinate vector precisely when the product of its four entries is positive. The eight such sign columns are the four columns of the inverse transform before scaling and their negatives. A constant negative product is equivalent after negating one entire input word. Global permutations and signs are thus covered by the constant-product test. Orthogonality of the transform also makes zero total periodic autocorrelation equivalent before and after the change of channels.

The certificate packs minus signs as one-bits, index zero least significant. For each of the last three words it enumerates the distinct dilations by nonzero residues. At shift $k$, with cyclic Hamming distances $d_i(k)$, the total autocorrelation is $4p-2\sum_i d_i(k)$. A pair-sum lookup finds all multiplier triples attaining zero simultaneously at the nonzero shifts up to reflection. Translations leave these distances invariant. For each surviving triple with words $A,B,C,D$, let $S$ be the one-step cyclic shift and form the set of all $A\oplus S^u B$ and their bitwise complements. Test membership of $S^v(C\oplus S^wD)$ for every $v,w$. This represents all three independent translations with the first fixed. Membership is equivalent to a constant four-word product. The finite counts are as follows. The inputs come from Tables 3 and A1 of the primary construction. [Published data and decoding convention](https://hexagonmath.org/pdf/2611.00637v1)

| Word length | Distinct normalized complementary multiplier triples | Translation pair lookups | Matches |
| ---: | ---: | ---: | ---: |
| 223 | 8 | 397832 | 0 |
| 283 | 8 | 640712 | 0 |
| 311 | 8 | 773768 | 0 |
| 487 | 8 | 1897352 | 0 |
| 491 | 8 | 1928648 | 0 |

Among the 78 catalogue entries, the indicated product also reaches the candidate orders 4460 from length 223, 7924 from length 283, and 5892 from length 491, if the required T-sequences can be found. Other cyclic quadruples of the same lengths and other constructions remain possible.

## Reproduction

Run the following commands in this directory with Python 3.10 or later. These two commands use the standard library.

```sh
python3 -B verify.py
python3 -B affine.py
```

To check the December 2 order-2396 construction, download the compressed sign matrix from the deposit and run the command below. The verifier checks both dimensions, every entry and all unordered pairs of rows. It accepts the order-four Sylvester matrix and rejects a single altered sign, an invalid character and an incomplete row. [Hanson, explicit matrix](https://doi.org/10.5281/zenodo.24761030)

```sh
python3 -B verify.py --hanson H_2396.txt.gz
```

The independent normalizer verifier uses the standard library. The independent affine replay uses NumPy, recomputes the source words from multiplicative cosets, and uses dot products and packed byte arrays. See [audit.md](audit.md) for the independent checks and [frontier.md](frontier.md) for the 78 remaining entries.

```sh
python3 -B independent.py
python3 -B independent_affine.py
```
