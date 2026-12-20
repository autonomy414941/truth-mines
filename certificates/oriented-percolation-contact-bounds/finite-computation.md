# The three finite inequalities

Offsets increase to the left. Bit zero of an integer represents the closest site in the encoded interval. Rates and probabilities below concern the original nearest-neighbor models. The domination and extinction argument is in [right-edge.md](right-edge.md).

## Contact process

Write the word behind the occupied tip as the integer `z=x+2^m y`, where `m=14`, `n=18`, and `x,y` have respectively m and n bits. Continue all bits past the end with ones. A birth to the right moves the edge by +1 and sends z to 2z+1 modulo the window size. A death at the tip moves the edge by −g, where g is one plus the position of the lowest occupied bit of the continued word. The new word behind the tip is the continued word shifted right by g. At each position strictly behind the tip, an occupied bit flips at rate 1. A vacant bit flips at the infection rate times the number of occupied neighbors, including the tip and the filled boundary when applicable.

The certificate specifies `D=500000000000`, two signed integer matrices of rank at most 56, and an integer vector f. In the formulas below, a matrix row is a vector and a dot denotes its integer inner product. Put

    h(x,y) = [U(x) · V(y) + f(x)] / D.

Append f to U as a column and append a column of ones to V. Denote the augmented matrices again by U and V. Put a=159, b=100. Let A_t U be the generator numerator on the m head bits, with external neighbors 1 and t; let B_e V be its counterpart on the n tail bits, with external neighbors e and 1. At either end use the same flip rule just stated, with rates b for deaths and a per occupied neighbor for births. Write t for the low bit of y and e for the high bit of x. Let (x',y') be the retreat destination. Then bD times the drift of the edge plus h is exactly

    (a-bg)D
      + [(A_t U)(x) − (a+b)U(x)] · V(y)
      + U(x) · (B_e V)(y)
      + a U((2x+1) mod 2^m) · V((2y+e) mod 2^n)
      + b U(x') · V(y').

The two internal generators sum because each internal event flips a single bit. Subtraction of (a+b)U accounts for the two edge events. This identity includes jumps whose destination is the source state.

For x>0, g is fixed by x. Given the low g bits u of y, the retreat head is `(x >> g) | (u << (m-g))` and the retreat tail is y shifted right by g with high bits filled. Group by g, e and u for g ≤ 6. The four dot products can now be checked as one rectangular integer matrix product per group. On the remaining heads, including zero, use the full continued word to compute each retreat. The groups partition the entire Cartesian product. Triangle-inequality bounds checked on the input factors and their internal generators keep every partial sum within signed 64-bit range. The maximization covers 4,294,967,296 states.

### How the witness was found

Fit a low-dimensional basis for functions of the tail using smaller-window Poisson potentials. Interpolate at 56 selected tails and solve the resulting collocation equation on all heads. The uncorrected product has positive residuals on some omitted tails. To repair it, consider a further potential depending only on x. At a fixed head, the contribution of this correction depends on the tail only through its low bit and the retreat head. For each such profile take the **maximum** residual over all compatible tails of the uncorrected product. A policy iteration on the resulting finite maximum of affine functions gave a correction f. Quantize the two factors and f, then check the displayed identity directly. The proof only uses the resulting integer certificate.

## Oriented bond percolation

Write `a_j` for the occupied old sites, with `a_-1=0, a_0=1` and `a_j=1` from j=L onward. Destination j has parents j−1 and j. Given the old row, its Bernoulli success probability is `q_j=1-(1-p)^(a_{j-1}+a_j)`. Different destinations use disjoint bonds. If the first success occurs at J, the next rooted word consists of that success and the next L−1 bits, and the edge displacement is `1-2J`.

Let `S=1000000` and let H be an integer potential in these units. Conditional on J, let v be the L-bit old word starting at a_J, the second of the two parents of destination J, and let the following trials refer to destinations J+1 through J+L−1. Write T(v) for the expectation of H over the next L−1 independent trials. It is obtained by conditioning on each bit with its two old parents. One transfer step replaces a pair of child-zero and child-one values by their Bernoulli average for each of the old parent pairs. All expectations used below can be bounded from above by rounding **every** such average upward.

For an (L+1)-bit word i encoding the two parents of the first trial and the following old parents, define F(i) to include the cost of moving left until the first success. With `j=(i >> 1)`, `k=j+2^L` and q the probability determined by the two low bits of i,

    F(i) = q T(j) + (1−q)(F(k)−2S).

For the all-ones word the geometric sum gives `F=T(all ones)−2S(1−q)/q`. All other k are larger than i. For state s, the bits behind the tip, the integer upper transfer is `Hnew[s] = S + F(4s+2)`, with upward rounding throughout. The terminal is also rounded upward. For any input, `Hnew >= S E[edge movement] + P H` entrywise. The implementation shares a suffix table once four leading trials have been discarded, and computes the first four conditionings directly. This changes memory use only.

For L=32, write s=x+8192y. The initial witness is `H0[s]=floor(U(x)·V(y)/10000)`. The factors came from collocation using thinner windows. Under the unshifted (`f = 0`) integer upper transfer (`bond_verify.cpp` in the paper), applying the transfer twice defines H2 and a third pass checks `H3-H2 <= -112` in every state (`max_diff`: 3926, 594, -112). The shipped verifier `bond_edge_verify.cpp` shifts and scales `H` by `2^f` (`f = 6` fractional bits at full size) before rounding conditional expectations upward, yielding `max_diff`: 3921, 587, -119. Thus H2/S is a one-step Poisson witness, regardless of the accuracy of the initial numerical fit or of the first two upper bounds. The primary bond verifier specializes to p=5247/8192, so the two nonzero probabilities have common denominator 2^26. All averaging uses signed integer arithmetic.

## Oriented site percolation

With the same offsets, put `w_j = a_{j-1} OR a_j`. The child sequence is `w_j AND X_j` for independent Bernoulli(p) variables. Both the edge displacement and the next w are functions of that sequence. Two rows giving the same w therefore induce precisely the same joint transition law. In particular, correlations between the jump and the next state are preserved.

The allowed L-bit w's start with 11 and have no internal substring 010. Indeed, zeros on the two sides of a position force both its contributing bits to zero. Conversely, extend w by setting `w_L=1` and take `a_j=w_j AND w_{j+1}` for 0≤j<L. Then a is rooted and recovers w by adjacent OR. An isolated one at the last position along the reading direction is permitted. From the all-occupied row every rooted word has positive probability in one step.

After the initial 11, the remaining L−2 bits constitute an arbitrary 010-free word. Remember the longest suffix that is a proper prefix of 010 (the empty suffix, 0 or 01). The three-state counting matrix has characteristic polynomial `r(r−1)^2−1`. Its Perron root is about 1.75488. This gives 15,346,786 classes at L=31, compared with 1,073,741,824 rooted words.

After the first success, thin the next L−1 availability bits in order. A transfer entry stores the already generated next-mask prefix, the preceding success bit (the carry for adjacent OR), and the remaining old suffix. Its two possible children append the OR of the carry and the next generated bit. The latter bit has probability p when the old position is enabled and probability zero otherwise. Backward conditioning computes the expected terminal potential. At the cut after k generated positions the numbers of possible prefixes with a carry and possible old suffixes are respectively O(r^k) and O(r^(L−k)); summing over cuts gives O(L r^L) operations once the tables are indexed. Finally average over the first success. In the all-enabled tail the expected number of failures is (1−p)/p. Upward rounding of every division preserves the upper inequality by positivity of the weights.

The site integer potential in units 10^−9 is stored as a product over the low 15 bits and the high 16 bits of w. Enumerate the occurring low and high words in increasing integer order, take their rank-100 dot product, then divide by 100000 and round down. Enumerate the resulting potential in increasing order of w. Both verifiers reconstruct and check the edge recursion, with independent state enumerations and rounding precisions.
