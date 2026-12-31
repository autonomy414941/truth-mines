# Joint tests of two parity strings

## What fails

Consider a locality reduction which encodes logical states in one common physical space. The test generator can preprocess each of two input masks arbitrarily. For every random seed it can bring wires selected by the two masks into a single joint measurement. Wires of different seeds can overlap arbitrarily, and every seed may touch the same work qubit. Include all consistency terms in the normalized rejection operator.

**Even a constant spectral promise cannot in general survive this operation at constant locality.** Here is a precise version for arbitrarily large finite inputs.

* The source has two tagged Pauli checks. On $n+2$ qubits let $P_s$ apply $Z$ on the ones in $s$ and on the first tag, and $Q_t$ apply $X$ on the ones in $t$ and on the second tag. Both labels range over $\{0,1\}^n$. The average rejection operator is $I/2-(P_s+Q_t)/4$.
* The output is a positive contraction $H_{st}$ on a common physical space. A seed drawn with input-independent probability chooses a joint effect on at most $K$ qubits. Each port is addressed by a function of $s$ alone or $t$ alone. With distinct ports within a seed, an arbitrary fixed effect is allowed for each seed. A protocol exchanging $r$ classical bits can select the addresses and effect. [Port models](ports.md) also covers coincident addresses, general products and private registers.
* On even pairs $s\cdot t=0\bmod 2$, encode the maximally mixed ground space using a single isometry, or a single quantum channel. Only the **average** over all even pairs must have energy at most $a$. The claim applies in particular if the encoding preserves all satisfying states to this accuracy.
* On odd pairs require $H_{st}\succeq b I$ on the whole physical space, where $0\le a<b\le1$.

For any nonnegative integer $j$ with $4^{j+1}(b-a)>8$, these conditions for distinct ports imply
\[
             n<2^{j+2}\bigl(r+2K+4+2(j+1)K\bigr).
\]
In particular $r+K=\Omega(n)$ for fixed $b-a$. There is no upper bound on the number of physical sites, the degree of a site, the number of seeds, or the amount of entanglement in the encoding. The proof produces an odd input with a physical state of energy **strictly below** $b$ when the inequality fails. The source itself meets the promise with $K=O(n)$.

The general quantitative theorem concerns a factorization of $H$ measured by two sums of squared norms and by the supports of the signs introduced when left and right operators change order. In that language, take $k$ as the maximum sign support and $c+2\le2^w$ as the norm budget. The finite necessary inequality is
\[
              n<2^{j+2}\bigl(w+2+(j+1)k\bigr).
\]
An independent consequence requires **no hypothesis about the encoder**. For an arbitrary common state and any output family sound on all odd pairs, the average weight on the even low-energy subspaces at a fixed energy below $b$ is at most $\exp(-\Omega(n/\log n))$ when $c,k$ are bounded. The exact estimate holds also when the common state is chosen after seeing the entire family.

## Why the source works

The input rejection operator has ground energy zero on even pairs and $(2-\sqrt2)/4$ on odd pairs. To see both values, pair each computational basis vector $|r,d,0\rangle$ with $|r\oplus t,d,1\rangle$. In this basis $Q_t$ interchanges the endpoints and the signs of $P_s$ are $p=(-1)^{s\cdot r+d}$ and $q=p(-1)^{s\cdot t}$. Four times the rejection operator is
\[
           \begin{pmatrix}2-p&-1\\-1&2-q\end{pmatrix}.
\]
For even pairs there is one symmetric ground vector per $r$, at $d=s\cdot r\bmod 2$. The ground space therefore occupies exactly one quarter of the source. For odd pairs both eigenvalues of this block are $2\pm\sqrt2$. At $p=1$ a lower eigenvector has coordinates $(1,\sqrt2-1)$.

A fixed-weight variant uses $n$ private complementary positions per mask and $2n$ extra shared positions. Each string acts on its original ones, its private zeros, all extra shared positions and its own tag. Both weights are $3n+1$, and every intersection is at least $2n$. The commutation sign is unchanged. The two nonidentity tagged strings and their product are traceless, so the commuting joint projector still has relative rank $1/4$. The proof for this variant follows directly from the ensemble theorem.

The family can occur as high-weight amplification tests. For example, the parity check on $s$ is a single product of the indicated one-site Pauli observables. Allowing a locality reduction on **all** such high-weight inputs demands a solution even for these two checks. The conclusion is unchanged after diluting the two-term Hamiltonian by a positive scalar or choosing any fixed number $d$ of independent copies and rejecting if any copy rejects. In the latter experiment the operator is $I-(I-H_{\rm in})^{\otimes d}$, the odd energy becomes $1-(1-(2-\sqrt2)/4)^d$, and the even weight is $4^{-d}$. Use the general bound with that weight in place of $1/4$.

## Scope

The communication budget concerns any cross-label computation selecting a term, including preprocessing. An unrestricted compiler can read both masks, evaluate their inner product, and output the scalar zero or identity. A compiler may also choose highly input-dependent auxiliary proofs. [A four-local construction](escape.md) does exactly this with exact normalized gap $1/13$. Its verification uses the masks separately. The example uses a large proof table and is intended to exhibit the role of the witness hypothesis. Neither this example nor the lower bound decides the constant-gap quantum PCP conjecture.

## Tests of individual logical sectors

One can instead redesign all checks for each requested logical parity while keeping a fixed data encoding. If every logical $Z$ and $X$ parity sector has such a test, the full complement gap satisfies $b n^2<448(3K+4)^2$. See [the qLTC application and two-basis readout bound](logical.md) and [exact checks](logical_checks.py).

## Proof and verification map

* [Spectral and factorization proof](proof.md) gives the exact overlap bound, the finite inequality, and quantitative consequences for encoding information.
* [Port models](ports.md) derives the parameters from joint local measurements. [Scope example](escape.md) gives the sharp four-local escape. [Prior work](prior.md) identifies the closest comparisons.
* [Closed statements](../../TruthMines/Results/JointParityBarrier/Statement.lean) and [localization proof](../../TruthMines/Results/JointParityBarrier/LocalizationProof.lean) include the Hilbert-space bound, the two tagged strings in computational coordinates, and the extraction of a unit physical witness. The common basis encoding is explicit in the last theorem. The passage to channels by dilation and the port expansions are mathematical arguments.
* [Source checks](source_checks.py) use exact signed monomials including the fixed-weight variant. [Escape checks](escape_checks.py) test the rank-one derivative argument. Scripts use the standard library with assertions enabled.
