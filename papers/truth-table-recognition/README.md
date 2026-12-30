# Exact recognition of small XOR–AND truth tables

Research note, 2026-12-30. The upper and lower bounds in this note are mathematical arguments. The accompanying programs check finite cases independently. The general complexity estimates are not machine-verified. The conditional theorem assumes NP ⊆ P/poly. The unconditional theorem does not. Neither theorem proves a class separation.

Let L = 2^n. Write C∧ for the number of AND gates with unrestricted XOR, constants, depth and reuse. Write C₂ for size with arbitrary binary gates. Let M(n,s) on L bits T ask whether the n-variable truth table T has C∧ at most s. Gate i has two affine operands on the n input bits and i−1 earlier products, followed at the end by an affine output. Zero products allow padding. The resulting description length is

    W(n,s) = ∑_{i=1}^s 2(n+i) + n+s+1 = s²+(2n+2)s+n+1.

Thresholds are nonuniform functions of n. All logarithms are binary unless specified otherwise.

## 1. An unconditional exclusion extending to square-root thresholds

Put d=s+1, K=∑_{i≤min(d,n)} binom(n,i), and r=min(2s,n). There are absolute constants in the following bounds.

    L−W(n,s)−1 ≤ C∧(M(n,s)) ≤ max(0,L−K−1) + 2^{W(r,s)/2 + O((s+1)log(n+2))}
    C₂(M(n,s)) ≤ O((s+1)L) + 2^{W(r,s) + O((s+1)log(n+2))}.

In particular, W(2s,s)=5s²+4s+1. Thus for fixed c and 0≤s≤c√n,

* c < √(2/5) gives (1+o(1))L AND complexity,
* c < 1/√5 gives full-basis size O((s+1)L) = o(L log L).

For s=o(√n), the AND upper bound is L+L^{o(1)}. A proof of superlinear multiplicative complexity or of Ω(L log L) full-basis size for these thresholds is therefore impossible. In particular the suggested choice s=⌈n^ε⌉ for arbitrarily small positive ε cannot realize either magnification premise. These conclusions concern actual circuits, without assumptions on the proof method.

### Proof of the lower bound

An AND circuit with j products has Boolean degree at most j+1. Start with the affine output on independent input and gate variables. Eliminate the last remaining product variable by its two affine operands, reducing squares to first powers before the next substitution. Each elimination increases degree by at most one. This reasoning permits repeated wire use.

A nonzero function of Boolean degree D on m bits has at least 2^{m−D} ones. On each translate of the coordinate cube of a degree-D monomial its sum modulo two is one. Apply this to the nonempty YES set on m=L bits of size at most 2^{W(n,s)}.

### Step 1. A truncated Reed–Muller test

For a table on m bits of halves f₀,f₁, test degree at most e by testing f₀ at e and f₀+f₁ at e−1. Stop at e≥m. For e<0 require every bit to vanish. This is exact by f=f₀+x_m(f₀+f₁). The latter leaves have L−K bits in total by Pascal's identity. Their conjunction of zero tests costs max(0,L−K−1) ANDs. The number of internal XORs is at most (d+1)L. Indeed the normalized recurrence averages the two smaller normalized counts and adds 1/2, so the majorant e+1 for e≥−1 is preserved.

For a passing table, the K entries of Hamming weight at most d determine the entire table. For each set A of size at most d, its squarefree coefficient is the XOR of entries indexed by the subsets of A. Any requested value is now a fixed linear combination of the K entries.

### Step 2. Coordinate compression

Test each set I of r coordinate indices. Write U for its coordinate subspace. Require that for every i outside I there is a v_i in U such that

    f(x+e_i+v_i) + f(x) is independent of x.                         (1)

The left side has degree at most d, so comparison with its value at zero on the K points suffices. This uses only interpolated entries from Step 1. A literal parallel implementation has cost polynomial in n, K, 2^r and binom(n,r), hence 2^{O((s+1)log(n+2))}. No adapted-basis algorithm is needed.

For a YES input, collect the primary homogeneous parts of both operands at every gate into a 2s by n matrix A. Induction on the gates gives f(x)=g(Ax)+ℓ(x) with ℓ affine. Choose I containing a column basis, padding up to r. For every other column pick v_i with Av_i=Ae_i. This proves (1).

Conversely, suppose I passes. Choose one v_i per outside coordinate and write b_i for the constant in (1). Define

    P(x)=x+∑_{i outside I} x_i(e_i+v_i).

This linear map lands in U and fixes U. Successive translations by the selected periods give

    f(x)=f|_U(P(x)) + ∑_{i outside I} b_i x_i.

Therefore C∧(f)=C∧(f|_U). Restriction cannot increase cost, and the displayed reconstruction uses only free linear operations around the restricted circuit. This is exact for every passing I, so no search for a canonical core is required.

### Step 3. Recognize the restricted table

For each I, compare its 2^r-bit restriction with the outputs of every padded r-variable s-product description. The comparison and union cost O(2^{W(r,s)} 2^r) full-basis gates per I. Require one such match with (1) and the degree test. All stated full-basis costs follow. The description loop is explicit and does not enumerate the 2^{2^r} arbitrary truth tables on the core.

For the AND bound use the following nonuniform dictionary fact. Any fixed set of M≥1 words of length m can be recognized in O((m+1)√M) ANDs. Choose h=⌈log M⌉+1 binary linear hash bits. By averaging, at most (M−1)/2 ordered pairs of distinct keys collide, since each collides with probability 2^{-h}. At least half the keys are therefore isolated. Store an occupied flag and the exact key for their addresses, and check that flag and all m input bits. Repeat on the remaining keys, taking the OR of the results. For each round, any h-bit lookup with m+1 output bits costs O((m+1)2^{⌈h/2⌉}) ANDs. Precompute monomials on the two halves separately, then for each output group its multilinear polynomial by left monomial and take at most one product per group. Equality and the flag add O(m+1). The costs sum geometrically. The empty dictionary costs zero.

Apply the fact with M≤2^{W(r,s)} and m=2^r. This gives the claimed exponent and completes the proof.

### Conditional extension below linear thresholds

If NP ⊆ P/poly and s=o(n), then K=2^{o(n)} by the binomial bound. A small circuit can decide whether some padded description agrees on just these K points. This is an NP query of length polynomial in K+n+s, since every point is listed explicitly. Agreement of two degree-d functions on these points is exact equality. Thus

    C∧(M(n,s)) ≤ max(0,L−K−1)+poly(K+n+s) ≤ L+2^{o(n)},
    C₂(M(n,s)) = O((s+1)L).

Here and below an upper estimate L+2^{o(n)} need not be attained from above. In the unconditional range Step 3 removes this complexity assumption altogether.

## 2. Raw samples cannot identify all small circuits

For h=min(n,s+1), zero and every indicator of a prescribed h-bit prefix have AND cost at most s when n≥1. The indicators have disjoint supports. A deterministic adaptive exact learner on the zero table has to read at least one entry in each support. For s≥n−1 this is the whole table, and for s=⌈n^ε⌉ with ε>0 it eventually exceeds every polynomial in n. Already at n=10, s=9 a proposed 2(s²+(2n+3)s+n+1)+1=599 raw samples fall short of 1024. The same obstruction applies to a fixed sample intended to distinguish every inequivalent pair. It does not apply to coded parities.

Given the correct description, a universal equality circuit does exist at the advertised leading cost. For one hardwired point the primary terms are XORs of description bits. The i-th gate uses 2(i−1) ANDs to mask earlier wires and one to form the product, and the output costs s masks. Over all points, comparison to T and conjunction thus cost (s²+s+1)L−1 ANDs. Supplying the correct description from T requires a separate argument.

[One approximate description suffices](one-evaluation.md) gives such an argument under NP ⊆ P/poly for s=2^{o(n)}, with a different lower order term. No claim is made for every s up to 2^{n/3} or for the rejected sample bound.

## Checks and context

* [check_core.py](check_core.py) independently enumerates products modulo affine outputs, checks all truth tables through n=4 for s=0,1,2, and tests 2,000 additional five-variable examples against 28,304 exact two-product cosets (cost at most two). At n=4 the YES counts are 32, 1152 and 32768. It checks all queries against 296 small hashed dictionaries.
* [check_repair.py](check_repair.py) verifies the raw-sample obstruction at n=10 and tests the recovery and soundness mechanisms in the companion note.
* The degree test and linear-junta observation are established ingredients. A concurrent argument based on the Walsh spectrum also reduces the problem to 2s variables and gives polynomial time in the square-root range. The sharper size bounds here use the truncated degree test and a sparse dictionary. The change from a lookup over all possible core tables to a sparse dictionary of achievable restrictions, with an exact coordinate test, is essential for the enlarged range. The exclusion concerns the actual decision predicate with unbounded wire reuse. It uses neither largeness nor usefulness of a natural property. It gives no oracle or algebraic-oracle separation.
* Related primary sources include [Braulov et al. on free-XOR complexity](https://arxiv.org/abs/2612.22834), [Oliveira and Santhanam on magnification](https://eccc.weizmann.ac.il/report/2018/139/) and [Chen, Jin and Williams on sparse languages](https://eccc.weizmann.ac.il/report/2019/118/). The upper bounds here use the free-XOR cost of the function described by a YES input, distinct from ordinary circuit minimization. No external priority claim is made.
