# From the central statement to global monodromy

w-4b26. External status as of Dec 27 2026. I use “S4” for *Synthetic arithmetic cohomology IV* in [Family 387](https://github.com/openai/math/blob/5fb5af0/lean/docs/387.md). These are comparisons to the authors' claims. I have not independently checked the long external proofs. See external-prior-art-2026-12.md for the scope distinction.

## 1. Exact Lean boundary

In S4 §2, restriction of scalars gives the Euler factors over a general field, including at bad primes. Use s here, so the argument in S4 Theorem 1.6 is z=s−1. The external central statement and the global meromorphic logarithmic derivative have different roles. The latter has real simple principal parts b(a)/(s−a), and is defined with b(a)=0 at regular points. A priori its integral can have nontrivial monodromy around a. In contrast to restricting a path toward s=1, the repository's number-field claim requires one meromorphic function on the plane.

The fresh Lean check in Scratch15/Conductor.lean gives

    Projection.Monodromy.residues_iff
    (h : AtCenter F W L)
    (he : logDeriv (fun z => W.LSeries z) =ᶠ[𝓝 2] Q)
    (hb : ∀ z : ℂ, Principal Q z (b z)) :
    StrongBSD F W ↔ ∀ z : ℂ, ∃ n : ℤ, b z = n

Here b is real, W is the native elliptic curve over a number field F ⊂ ℂ, and AtCenter assumes finite pointSha, the analytic zero-free right branch agreeing with W.LSeries for Re s > 3/2, holomorphy and the exact order and arithmetic trailing coefficient at 1 in the locked normalization. The interface calls the existing Core-based statements via Scratch15/Spec15.lean. No comparison between external definitions and those normalized predicates is assumed proved. No conclusion that these hypotheses hold for every W is claimed. In particular this is a reduction to work on the remaining global clause, not a proof of BSD. The direction for constructing the continuation needs the arithmetic data only at the end.

* PrincipalParts.lean defines Principal by equality on a punctured neighborhood to the principal term plus a holomorphic remainder. On a closed disk the exceptional set is finite. Normalizing the sum-subtracted germ removes the arbitrary assigned values at singularities.
* DiskExponential.lean takes a primitive on the open disk, exponentiates it, multiplies by ∏(s−a)^n(a), and uses equality of logarithmic derivatives on a small disk about the base point to fix one multiplicative constant.
* Glue.lean uses propagation of infinite order of a meromorphic difference. Normal form gives actual agreement on each overlap. The value from radius 1+|s−2| thus defines a single meromorphic function. Agreement with the supplied analytic germ propagates to an entire preconnected set, including a central boundary point when it is analytic there.
* Residue.lean proves necessity from local factorization at every point and uniqueness of the residue. It also proves the analytic criterion with no number-field or central hypotheses.
* Conductor.lean carries the construction back to the locked predicate, preserving the germ at 1, hence both order and trailing coefficient. ResidueCheck.lean checks ten declarations, all using only propext, Classical.choice and Quot.sound in local Lean 4.35.

## 2. Why transport alone cannot give integrality

By S4 Proposition 6.8 and Corollaries 37.3–4, the curvature is an alternating sum of **real lengths** of cohomology sheaves, with a factor 1/2 for complexification in the potential, up to the integral local divisor. The supports are locally finite. Can the fresh-axis transfers in the companion papers by themselves turn an arbitrary such real length into an integer? A tempting strategy is to form a tensor power on disjoint axes, generate permutations by moving objects using the transfers, and read off falling factorials from alternating projections.

Here is a concrete obstruction to this deduction from the bare algebraic data. It works even with permutation-invariant finite matrices in the sense of equivariance under relabeling, locality for disjoint supports, exact transport cocycles, asymptotically independent ranks of repeated projections and an inverse object in the rank limit. **No arithmetic Euler factors or actual synthetic category are modeled.** In particular this does not dispute any of the cited papers.

Let M ≥ 3, choose N letters including exactly Z zeros and N−Z ones. Use the orthonormal basis of ordered M-tuples of finite words using these letters in total. Its size is

    D = binom(N+M−1,M−1) binom(N,Z).

Use ordinary rank divided by D on matrices, with the same denominator for finite direct sums. The site projection p_i tests for initial letter 0 on the i-th word. The partial permutation t_ij removes this letter from j and puts it in front of i, giving zero if the test fails. For i=j take t_ii=p_i. These have

    t_ij* = t_ji,    t_ij t_jk = t_ik,    t_ij = p_i t_ij p_j.

The composite simply inserts and removes the same symbol at the middle site. This includes all repetitions of indices. Disjoint supports commute. For h distinct indices the product of their projections has normalized rank

    (Z)_h / (N+M−1)_h,    (a)_h = a(a−1)...(a−h+1).

Indeed strip h initial zeros, obtaining all tuples of the smaller total type. For fixed M and Z/N → r in (0,1), the rank tends to r^h, even for irrational r. Arbitrarily many fresh axes are obtained by letting M grow after N, or by taking M → ∞ with M/N → 0 for these fixed tests.

The proposed exchange of the two occupied sites i,j through a fresh k is t_jk t_ij t_ki. Check it on basis elements. On failure of either initial test it is zero. Otherwise the two initial zeros are interchanged, so it is **exactly** p_i p_j. The normalized trace on the doubly occupied space tends to r² instead of r. The alternating projection has rank zero, not r(r−1)/2. The trace of t_jk t_ki t_ij is the rank of p_j, but changing the middle order here is not cyclicity. Its two factors have overlapping supports.

Even projection-valued local holomorphic pencils are available. On the open disk near a take the differential (1−p_i)+(s−a)p_i, going from degree one to two. It is the identity on the complement, multiplication by s−a on the image. The transfers give chain equivalences up to homotopy since the complements are contractible. The normalized log modulus determinant is (Z/(N+M−1)) log|s−a|. Using real determinants on the complexification doubles this and dividing by two restores the displayed value. The residue in the limit can therefore be r under this abstraction. For exponential decay to the right take 1−exp(a−s)p_i instead. This gives a periodic family of simple principal parts of weight r.

### Inverse objects do not repair the exchange computation

For completeness, work modulo arrows of normalized rank tending to zero. The following auxiliary shifts change total type by one zero, so individually they are **not** endomorphisms in the fixed-type system. Use only their type-preserving products. Let U_i insert a zero. It is an isometry onto p_i from the smaller type. Choose an integer t > 1/r. On each j-word of length a with b zeros, provided b>0 and a/b ≤ t, inject the binom(a,b) choices into pairs consisting of a word of length a−1 with b−1 zeros and a label in {1,...,t}. This is possible by the ratio of the binomial coefficients. Take the lexicographic enumeration and cut into t pieces. Set the map V_j equal to zero on the remaining words. This shift goes to the smaller total type with a label. Its missing domain has relative rank o(1). Indeed the length is a uniform-composition part, and tends to infinity in probability for fixed M, by the stars-and-bars ratio. Conditional on this length the zero count is hypergeometric, with mean a Z/N and variance ≤ a. The same assertion holds for the neighboring types obtained by adding or removing boundedly many zeros. The ratios of their total dimensions stay bounded.

On the original type set q_j=V_j V_j* using the shift from one zero more. Then rk(q_j) → 1/r by the dimension ratio. On distinct sites i,j the map U_i V_j from the original basis into its t copies and its adjoint give the inverse equivalence between the unit and p_i q_j, in the normalized rank limit. In fact the missing domain of V_j is negligible, and U_i commutes with the q_j test. Products on disjoint sites commute also across changes of total type because the injection rule only reads the local word. Thus the relations U_i* U_i = 1, V_j* V_j = 1 hold up to rank o(1) on each fixed neighboring type. They give transport on q by V_i V_j*, and the two triangle contractions through a fresh dual site give back U_i U_k* and V_i V_k*, respectively. Any defect in a fixed expression is negligible by subadditivity and the bounded dimension ratios. Repeating with any fixed number of disjoint sites gives the same argument. This explains why a dual with reciprocal real size cannot alone identify the permutation trace with the rank.

cocycle15.py exhausts 18,900 basis elements in three small systems, checking 567,000 ordered distinct triples, disjoint commutations, exact joint ranks, and both inverses on their domains for one dual pair. The last large example checks the exact ratios without enumerating the words.

A proof by descent would need an additional arithmetic constraint, for example one that makes the cyclic trace of the actual exchanges equal to the single-copy trace. The central issue remains integrality on the entire plane, not merely nonnegativity of a real length.
