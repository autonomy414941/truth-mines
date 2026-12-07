# Upper bounds for snakes and coils from five-dimensional cube faces

A snake is an induced path in the binary hypercube $Q_n$. A coil is an induced cycle. Write $s(n)$ and $c(n)$ for their maximum lengths in **edges**. In the first open dimension we obtain **$191\le s(9)\le 225$ and $192\le c(9)\le 222$**. The new contributions are the upper endpoints. The same face calculation improves the upper bounds in dimensions 10 through 13.

| Dimension | Previous $s(n)$ upper | New $s(n)$ upper | Previous $c(n)$ upper | New $c(n)$ upper |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 248 | **225** | 246 | **222** |
| 10 | 495 | **456** | 494 | **452** |
| 11 | 991 | **917** | 990 | **912** |
| 12 | 1986 | **1844** | 1984 | **1838** |
| 13 | 3980 | **3706** | 3978 | **3698** |

The comparison columns use Hashimoto's December 7, 2026 preprint, including its integral rounding. Each new entry applies to every induced path or cycle of its type. [Hashimoto, table of certified upper bounds](https://doi.org/10.5281/zenodo.24916160) · [accompanying certificates](https://doi.org/10.5281/zenodo.24916094)

## Reusable core & next barrier

The occupied vertices of a four-dimensional face have several path components. A parallel layer can join two of them. All such joins, across **every** neighboring layer, have to fit in a single forest. This gives a family of rank inequalities indexed by subsets of the components. Around a three-dimensional face, a square of a sum over exterior directions gives a second set of constraints measurable inside individual five-faces. Both families can be used with arbitrary cube-invariant weights. The remaining gap in dimension nine is between actual global paths or cycles and distributions of face patterns satisfying the tested constraints. The exact maxima remain open.

## The face inequality

Fix a path or cycle with vertex set $T$. For a cycle we may assume $|T|>16(n-3)$, since shorter cycles already satisfy all the claimed bounds. A path of at most one vertex also satisfies the bounds. The intersection of $T$ with a coordinate five-face is an induced linear forest, a disjoint union of paths including isolated vertices. Indeed, a subgraph of one cycle can contain a cycle only if it contains the whole cycle.

Sample a coordinate five-face $H$ uniformly, including its fixed coordinate values. Write $M=T\cap H$. Each vertex of $Q_n$ has probability $2^{5-n}$ of lying in $H$, so $\mathbb E|M|=2^{5-n}|T|$. A facet of $H$ is a four-face $F$. Identify the parallel layer opposite $F$ with $F$ by flipping the fifth coordinate. Let $A$ and $B$ be the occupied masks on $F$ and that layer. All functions below are invariant under a simultaneous change of coordinate frame on the parallel layers.

### Degree and the two endpoints

For a fixed $F$ there are $m=n-4$ exterior directions. Write $B_j$ for the occupied mask in the layer reached in direction $j$. For $v\in A$ let $d_A(v)$ be its degree within $A$. For any chosen root weight $w(A,v)$ the local term for direction $j$ is

$$
w(A,v)\big(m\,\mathbf 1_{v\in B_j}+d_A(v)-2\big).
$$

A uniformly chosen facet of $H$ has the law of a uniform four-face extended in one uniform exterior direction. Given $F$, the mean of the parenthesis is the degree of $v$ in $T$ minus two. It vanishes at an interior vertex and equals $-1$ at an endpoint. Let $W_0,W_1$ be the maximum root weights at occupied vertices of degree zero and one in $A$, respectively, including any weights set to zero. For each endpoint, the probability of lying in $F$ is $16/2^n$. Conditional on this event its unique incident direction belongs to $F$ with probability $4/n$. Thus the sum of the root terms over all ten facets of $H$ has expectation at least

$$
-\frac{10\cdot16}{2^n}\frac{e}{n}\big((n-4)W_0+4W_1\big),
\tag{1}
$$

where $e=0$ for a coil and $e=2$ for a snake.

### A forest on the components of a four-face

Fix $F$ and a union $S$ of $k\ge2$ components of $A$. In the neighboring layer $B_j$, a component has at most two contacts with $A$, through vertical edges. On a nontrivial component such contacts can occur only at its endpoints. A singleton has at most one vertical edge back to $F$. Let $L_j(S)$ count the components with two contacts, both in $S$.

The base and the $m$ parallel layers together have $16(1+m)$ vertices. The restriction of $T$ to their union is a forest by the size assumption for coils and by acyclicity for paths. Keep the $k$ base components and the paths through the counted components of the parallel layers, including their vertical edges. Contract each base component to one vertex and suppress each connecting path to one edge. The connecting paths have disjoint interiors, and their interiors miss the base. A loop, parallel pair or longer cycle would lift to a cycle in the original forest. Hence

$$
\sum_{j=1}^{m} L_j(S)\le k-1.
\tag{2}
$$

For a nonpositive weight $w(A,S)$, the expectation of $w(A,S)(mL_j(S)-(k-1))$ over the choice of $j$ is nonnegative. Sum the term over the component unions and the ten facets. A union with several descriptions by isometries receives its weight once.

### Squares around a three-face

Fix a coordinate three-face $F$ with occupied mask $A$ and let $r=n-3$. Choose an integer-valued isometry-invariant function $h(A,B_j)$ of the base and one neighboring layer. Write $h_j=h(A,B_j)$. Each five-face through $F$ specifies two distinct exterior directions $j,k$. Define

$$
K(x,y)=x^2+2(r-1)xy+y^2.
$$

Summing $K(h_j,h_k)$ over the $\binom r2$ unordered pairs gives $(r-1)(\sum_j h_j)^2$. In particular the conditional mean is $2(\sum_j h_j)^2/r\ge0$. A uniform three-face of a uniform five-face has this same distribution of exterior directions. Summing over the forty three-faces of $H$ therefore preserves nonnegative expectation for each square with a nonnegative multiplier $u$. An individual $K$ may be negative. The certificate uses these squares in dimension nine.

### From a local maximum to a length bound

Use $D=10^6$. The score of $M$ is $200$ times the sum of $D|M|$, the root terms and the component terms over all facets, plus the sum of $uK$ over all square terms and three-faces. Write $U$ for the maximum integer score over the induced linear forests of $Q_5$. Combining (1), (2) and the square identity with $\mathbb E[\mathrm{score}(M)]\le U$ gives

$$
|T|\le \frac{2^{n-5}U}{200D}
       +\frac{5e}{nD}\big((n-4)W_0+4W_1\big).
\tag{3}
$$

For snakes take the integer part and subtract one to count edges. For coils round down to the largest even integer, since every edge of the cube changes the parity of Hamming weight.

For the nine-cube snake certificate, $U=2{,}809{,}505{,}400$ and $(W_0,W_1)=(224074,200968)$. Formula (3) gives $408417261600/1800000000<227$ vertices, hence at most 225 edges. The coil certificate gives $U=2{,}799{,}232{,}000$ and a vertex bound of $403089408000/1800000000<224$. The largest possible even length is therefore 222.

## Exact certificate and replay

Run the following command from the repository root with Python 3.10 or newer.

~~~sh
python3 -E -B -O experiments/hypercube-face-certificates/verify_faces.py
~~~

The certificate stores signed root weights, nonpositive component weights and nonnegative square multipliers. A mask has bit $v$ set when vertex $v$ is present, with vertices numbered in binary. Each root row is $[A,v,w]$, each component row is $[A,S,w]$, and each square row gives $A$, a sparse table of $h(A,B)$ indexed by $B$, and its multiplier. Missing entries are zero. The file uses minimum integer masks in each orbit under coordinate permutations and translations. For a fixed canonical base the verifier expands its stabilizer, so the value on a labeled face is independent of the isometry taking it to the representative. Linear programming and numerical eigenvectors supplied candidate weights. Every inequality used for the table is recomputed with integer arithmetic. [Integer weights](weights.json) · [verifier](verify_faces.py)

The verifier first tests the $2^{16}$ four-face masks for membership in a linear forest, directly or via isometry to an already tested mask. It finds 14,911 labeled masks in 102 orbits. For each directed facet split of a five-face, its key is the least pair $(A,B)$ obtainable by relabeling the four free coordinates and translating them. The least of the ten keys is a complete orbit representative. Every five-cube isometry sends the chosen facet to a facet and induces a four-cube isometry in its frame. Conversely, a matching pair of keys extends to a five-cube isometry. The verifier tries every canonical base and every labeled linear-forest partner, tests their induced union for acyclicity and degree at most two, and retains the least split. This gives 20,594 five-face orbits. It scores them all for each entry of the table.

The verifier also checks both nine-dimensional lower witnesses by testing every vertex pair, and checks the averaging inequality on every coordinate five-face of those witnesses. Its negative controls include a chordless square and a claw offered as linear forests, repeated transitions in both witnesses, forbidden multiplier signs, and a zero-weight checkerboard pattern that misses every claimed upper bound. Each run prints the integer score maximum, endpoint caps, rational right-hand side of (3) and resulting edge bound. [Recorded lower witnesses](lower-witnesses.json)

## Published comparisons and constructions

- Orland, Fagan, Tarquini, Passaro and coauthors report snake lengths 191, 379, 746, 1476 and 2924 in dimensions 9 through 13. Their coil table gives 192, 374, 734, 1466 and 2916. The archived nine-dimensional snake used here is the first record in the Lean witness project. The coil is the published transition sequence indexed as `co9` by Ace. [Orland et al., Tables 1 and 2](https://arxiv.org/html/2607.15270v3) · [Lean snake witness](https://github.com/8xp4jtb47i5h/snake9-lean) · [Ace's transition sequences](https://www.minortriad.com/snake/)
- The December 2025 Ace paper gives snake lower bounds of 376, 736, 1445 and 2854 in dimensions 10 through 13. By December 7, 2026 the lower endpoints recorded by Hashimoto for dimensions 9 through 13 were 191, 379, 750, 1480 and 2950 for snakes, and 192, 374, 740, 1468 and 2932 for coils. The 2950 entry also appears in the November 14 EinsteinArena evaluation. [Ace's paper](https://doi.org/10.5281/zenodo.18079790) · [EinsteinArena evaluation](https://einsteinarena.com/api/solutions/2779) · [Hashimoto's comparison](https://doi.org/10.5281/zenodo.24916160)
- Yu proves that a nine-dimensional snake of length at least 190 has at least 140 three-faces meeting the snake in two opposite parallel edges. The condition is a structural constraint on long snakes. Hashimoto uses complement shells, global triples and local subcube cuts for unrestricted upper bounds. Our certificate tracks the attachments of individual components across the layers adjoining each four-face and the second moments around each three-face. [Yu's theorem](https://doi.org/10.5281/zenodo.24801520) · [Hashimoto's paper](https://doi.org/10.5281/zenodo.24916160)

The opening and final literature searches are archived as separate unedited reports. [Opening search](prior-work-opening.md) · [Final search](prior-work.md)
