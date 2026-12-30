# Guarded circuits obstruct low-degree Fourier cut expansions

2026-12-30. Mathematical proof and finite checks. [Formal core and integer lattice](../../TruthMines/Results/BooleanPhaseLattice/README.md)

## Main result

Let C be an arbitrary Boolean circuit on n≥2 bits with S binary gates. Write s for its number of accepting inputs. Choose d≥2, g=2d−1, m=n+3 and N=m+g. There is an explicit XOR–AND DAG F on N primary bits with O((S+n)g²) binary gates. Its accepting count is a known affine function of s with nonzero slope. Take any 0≤r≤d.

Consider the following terms, each chosen independently.

1. Cut any internal wires of **this DAG**, replacing outgoing values by guessed constants. A recomputed wire uses the actual gate definition with the guesses substituted upstream. Take any XOR of residual wires, including recomputed cut wires, inputs and constants. Use the sign of that bit.
2. Optionally restrict to an affine subspace of codimension at most r in the N primary bits. On this domain require the signed bit to have binary degree at most d−r+1 in free affine coordinates. Extend the sign by zero outside the subspace.

An exact pointwise linear combination of these terms giving the 0/1 table F needs at least

    2^{m−r} terms.

Coefficients can be arbitrary real numbers, or elements of any characteristic-zero field. No common choice of cut, guesses, affine subspace or masks is required. Repetitions may be collected and zero coefficients dropped before counting. Even a real linear combination of uniform **mean-square error at most 1/128** needs at least

    (2/3) 2^{2⌊n/2⌋−r} terms.

There is a separate, weaker conclusion for computing just the exact count by signed sums. If a nonzero integer Q and integers bᵢ satisfy

    Q #SAT(F) = ∑ᵢ bᵢ ∑_{x,z} termᵢ(x,z),

then 2^{m−r} divides Q (interpreted as one if r>m) and ∑ᵢ |bᵢ| ≥ 2^{m−r}/4. With polynomially bounded numerator coefficients this still forces enumeration of almost the entire cube for logarithmic g and r. Without a bound on those coefficients this inequality alone gives no support bound.

### Parameters for the counting question

For the Fourier cut-and-check scheme with D=2^h, the recomputed checks and output of multiplicative depth at most h give precisely admissible phases when D≤d−r+1. For any fixed C₀≥0 choose r=⌈C₀ log₂ n⌉ and d=r+⌈log₂ n⌉. This covers the entire range D≤log₂ N/(2 log₂ log₂ N) for large n. Even if terms from many different cut sets are combined, the exact and constant-error **pointwise expansion strategy** uses ≥2^{N−O(log N)} terms. Enumerating this many terms individually is incompatible with time 2^{N−ω(log N)}. With r=0, one can instead take d=⌈log₂ n/log₂ log₂ n⌉ for large n and obtain a lower bound of 2^{N−o(log N)}. The transformation preserves polynomial size. For a size ceiling N^c, c>1, one can start for example at size n^{(1+c)/2}. Even the lift of a constant circuit is enough for the worst-case obstruction.

For a single valid cut with no affine restriction, the active slice also forces k+1≥m when there are k guessed wires. On that slice all k+1 recomputed bits per branch are affine, by the argument below, so the degree-one case of the odd-count theorem applies. This strengthens the direct N≤(k+1)D condition for these DAGs.

## 1. Put an odd count and a flat spectrum on the same slice

Let the payload be x=(u,b,c,e) with u the n original bits. Set ℓ=⌊n/2⌋, and let I(u) be the inner product modulo two of the first two disjoint ℓ-bit blocks. Ignore the last bit if n is odd. Define H by the two selectors (c,e).

| (c,e) | H(u,b,c,e) |
|---|---|
| (1,1) | C(u), independent of b |
| (0,0) | I(u), independent of b |
| (0,1) | 1 exactly at u=0 and b=0 |
| (1,0) | 0 |

The weight of I is B=(2^ℓ−1)2^{n−ℓ−1}, by counting separately each nonzero first block. Therefore H has odd weight w=2s+2B+1. It is implementable on the unrestricted basis in O(S+n) gates. Any binary gate can first be converted to its constant-size binary-field polynomial.

The g guard bits z are active when d≤|z|<g. Write A(z) for the indicator. The number of active guards is a=2^{g−1}−1, odd, and their density α=a/2^g is at least 3/8. The desired F returns H on active guards and the first payload bit x₁ otherwise. Thus

    #SAT(F) = a(2s+2B+1) + (2^g−a)2^{m−1}.

This is odd and at least 2^{N−2}. It determines s by subtraction and exact division. The pointwise lower bound actually needs only a single slice of odd weight. The positive fraction of inner-product slices supplies the constant-error result.

## 2. The particular DAG matters

We implement a map u ↦ A(z)u on any wire u. It is important to use fresh intermediate wires for this map and to read the primary guard bits directly. In particular, materializing A once and feeding it to an ordinary AND does not give the assertion under arbitrary cuts of that wire.

Every monomial of A has degree at least d, by interpolation at inputs of weight below d. Symmetry makes the coefficient depend only on the degree. Compute elementary symmetric polynomials times u with the recurrence

    T_{i,0}=u,   T_{0,j}=0 for j>0,
    T_{i,j} = T_{i−1,j} + z_i T_{i−1,j−1}  (1≤j≤i),

where out-of-range entries are zero. XOR the entries T_{g,j} for which the coefficient is one, equivalently those j with ∑_{v=d}^{min(j,g−1)} binom(j,v) odd. Call the result P(u). This costs O(g²) gates. In the uncut circuit P(u)=A(z)u.

Transform the circuit for H in topological order. Leave XOR unchanged and replace every AND uv by P(u)v, using the already transformed operands. Denote the result by H′. Finish with x₁ + P(x₁+H′). This is the promised F. On active slices every transformed operation agrees with the original. The final outer map enforces the correct output on inactive slices.

### Residual invariant

Fix arbitrary constants on any subset of internal wires, without requiring consistency. For every fixed guard vector with |z|<d, every residual bit, including every recomputed cut bit, is affine in the payload. In a protection table each T_{i,j} is affine in x, and is constant in x whenever the first i guards have weight below j. This holds by induction. Multiplication by a primary guard is multiplication by a constant on the slice. When z_i=1 the earlier guard weight is lower by one, and when z_i=0 that product contributes zero. A guessed intermediate value is itself constant, so arbitrary cuts preserve both conclusions. The output of each P is then constant in x. Hence the next transformed AND still has an affine result. XOR preserves affineness.

These are precisely the rules in the formal Stage grammar. For T_{i,j} use S equal to the first i guard labels and level j. Enlarge S on the copied summand. The other summand consumes a fresh label. Relax all final levels j≥d to d. Reset as necessary when starting a new table or collecting wires. The Lean statement allows even guard-dependent guesses. The size accounting and this mapping from the concrete circuit to the grammar are mathematical arguments.

## 3. From low guard weight to all slices

First take r=0. If a phase bit has total degree at most d+1, the coefficient of each payload monomial of degree at least two is a polynomial in the guards of degree at most d−1. It vanishes whenever |z|<d by the residual invariant. A binary polynomial of degree at most d−1 vanishing on all points of weight below d is zero, by triangular interpolation. Thus every such phase is a signed Walsh character in x for **every** z. In particular the separately omitted all-ones guard causes no difficulty. The formal proof uses products of signs over guard subcubes for the same interpolation step.

The bound is sharp for this implication. The bit x₁x₂z₁⋯z_d has degree d+2, vanishes on every low-weight guard, and is nonlinear when the first d guards are all one. If all guards are required in the product, use g instead of d.

### Term-specific affine restrictions

Let the chosen affine subspace have codimension c≤r. Empty domains can be discarded. Its projection onto guards is an affine subspace U of codimension b≤c. Choose affine coordinates y on U. A linear section of the direction-space projection and a basis for its kernel give a parametrization

    z=z(y),   x=x₀(y)+L v,

where L is injective with m−(c−b) columns. On this domain the coefficient of any v-monomial of degree at least two in the phase bit has degree at most d−r−1 in y. Negative degree means that no such monomial occurs. This coefficient vanishes whenever z(y) has weight below d because the payload fiber is obtained by an affine substitution.

Extend the y-coordinates to affine functions on the full guard cube by extending a basis. Multiply the extended coefficient by the indicator of U, a product of b affine tests. The degree is at most d−r−1+b≤d−1. It vanishes at every low-weight guard and hence everywhere. On U it is the original coefficient. This proves affineness on every permitted payload fiber.

At any fixed z an extended term is now either zero, or a signed character times the indicator of a payload affine subspace of codimension c−b≤r. Extend the linear functional from that subspace to all payloads. The indicator is a product of c−b factors of the form (1±χ)/2, where χ is a Walsh character. Consequently the term uses at most 2^r payload frequencies, including after any further affine substitution. Its total over each fiber is zero or ±2^{m−c+b}, a multiple of 2^{m−r} when r≤m.

## 4. Three consequences

**Exact representation.** Fix any active guard vector. All 2^m unnormalized Walsh coefficients of H are odd, since each is a signed sum of an odd number of ones. They are nonzero over every characteristic-zero field. Each term supplies at most 2^r frequencies. This gives the asserted lower bound, without integrality or positivity assumptions on the coefficients.

**Approximation.** Fix active z, (c,e)=(0,0), b, and any leftover bit of u. On the resulting 2ℓ-bit cube of size M=2^{2ℓ} the target is the bit I. The normalized Walsh transform of (−1)^I has modulus 1/√M at every frequency. Indeed summing in the second block kills every first block except the one equal to the second frequency. Hence every normalized coefficient of I has modulus at least 1/(2√M), including the constant one since ℓ≥1. A t-term real approximant has at most t2^r frequencies. Parseval on this slice gives mean-square error at least

    (1/4) max(0, 1−t2^r/M).

Averaging over the indicated slices gives total error at least (α/16) max(0,1−t2^r/M). With α≥3/8 and error at most 1/128 we obtain t2^r ≥ (2/3)M. For a Boolean-valued approximant squared error is the fraction of disagreements. This reasoning does not cover thresholding an arbitrary real linear combination or estimating only the global acceptance probability.

**Counting alone.** Every allowed signed sum is divisible by 2^{m−r} when r≤m, so oddness of #SAT(F) forces that factor in Q. Every sum has magnitude at most 2^N and the target count is at least 2^{N−2}. The triangle inequality implies ∑ |bᵢ| ≥ |Q|/4. If r>m the divisibility is vacuous and the magnitude inequality still suffices. Combining terms can create large coefficients. This is why the count-only claim has a numerator-size qualification.

## 5. Finite checks

All scripts use exact integer arithmetic. They test the constructions and sharp cases, separately from the Lean audit.

* [check.py](check.py) enumerates 6,654 phase/family pairs on at most three variables, reconstructs every finite-cover generator, and computes denominator histograms on all 65,536 four-variable functions at each D=1,2,3,4. For D=2 the counts at exponents 0,1,2 are 2, 2046, 63488. All 1,120 seeded adaptive grids and 80,200 singleton constructions passed.
* [check_guards.py](check_guards.py) uses the simpler single-active-guard construction P(u)=u z₁⋯z_g. All 20,493 cut/guess pairs on three small DAGs are tested. On m=3,g=2 there are 335 admissible cut sets and at least 9 terms after combining equal and opposite phases. It also checks 480 lifted counts with 3,840 additional cuts. At codimensions 0 through 3, the observed maxima of active Walsh support were 1,2,4,8. The degree cap fails one step higher.
* [check_dense.py](check_dense.py) verifies the elementary-symmetric recurrence through g=11, 20 lifted DAGs including the inner-product selector, and 378 affine restrictions meeting the degree condition. Unrestricted random XORs frequently have excessive degree, so the tests include single residual wires and combinations of wires chosen under caps. There are also 5,466 exact squared-tail checks through 12 inner-product inputs.

## 6. Scope

The counterexample concerns cuts of internal wires with primary inputs retained. Replacing the guard logic by an equivalent precomputed bit, fixing all guards at once, moving to a new DAG, or aggregating a large family of phases without enumerating the pointwise representation are different strategies. In particular nothing here lower-bounds all algorithms for #SAT, CAPP, or all unrestricted circuits computing F. The obstruction is structural and unconditional for the stated route.
