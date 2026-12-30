# A protected input cannot enforce a constant change in energy

## A barrier independent of the circuit construction

Suppose a quantum verifier is fixed. Its program is supplied by pinning a protected quantum register. The verifier is allowed to inspect an arbitrary workspace. Each common test also reads at most \(k\) qubits of a program protected by a code of distance \(D>k\). How much can changing the program change the least rejection energy?

For a normalized sum of effects, even an arbitrary state leaving the code can be compared. Put
\[
 q=\left\lfloor\frac{D-1}{k}\right\rfloor,\qquad
 \delta_q=\left|e^{i\pi/(2q)}-1\right|.
\]
For a logical change of sign as defined below, the answer is **at most**
\[
 \boxed{\quad w\,\delta_q^2\le \frac{w\pi^2}{4q^2}\quad}             \tag{1}
\]
where \(w\) is the total probability of the common probes. This includes pinning an encoded input to either of two orthogonal logical pure states. The same statement holds for the means of the smallest \(r\) eigenvalues for every \(r\), and likewise for the largest. No hypothesis on the energies on the two sides or on the gap above either ground space is needed.

This excludes a constant spectral separation for this entire form of program supply with \(k=o(D)\). In particular, a fixed collection of propagation and verification checks of this kind cannot turn the encoded selection of an accepting or a rejecting circuit into a constant energy difference. The pin itself is allowed to read the entire protected register. With only one protected qubit per probe, a finite family below achieves the inverse-square order with perfect YES energy. Its instance-dependent term is global on the data. It illustrates sharpness of an obstruction, without furnishing a bounded-locality gap amplifier.

### 1. Exact hypotheses

Use any finite-dimensional Hilbert space. Let \(W_F\) be increasing subspaces indexed by subsets of a finite set of ports, and let \(W_+\perp W_F\) for \(|F|\le q\). Write \(W_-=W_\varnothing\). A Hermitian operator has access to \(T\) if it preserves \(W_F\) whenever \(T\subseteq F\) and \(|F|\le q\). The Hamiltonians \(H_Y,H_N\) have matching nonnegative term weights summing to one. Each term pair is of either kind below.

1. A common effect \(0\le G\le I\) with access to at most one port. These are the **probes**.
2. A **pin** pair of the form
   \[
      G=A+(X+Y)L(X+Y)^\dagger,\qquad
      H=A+(X-Y)L(X-Y)^\dagger,                                    \tag{2}
   \]
   with \(A\) having access to the empty set, \(L=L^\dagger\), and the ranges of \(X,Y\) contained in \(W_+,W_-\), respectively. The matrices \(X,Y\) have the same column index. The argument does not require the pins to be positive.

The second form includes an arbitrary operator on \(W_+\oplus W_-\) conjugated by a logical reflection, plus a common part. Indeed choose \(X,Y\) as the two pieces of an isometric inclusion. In particular for mutually orthogonal logical inputs \(a,b\), use \(W_+\) from \((a+b)/\sqrt2\), \(W_-\) from \((a-b)/\sqrt2\). The pin \(I-|a\rangle\langle a|\) becomes \(I-|b\rangle\langle b|\). The pin may act only when a workspace clock is at its initial position. Tensoring its rank-one term with a clock projector still gives (2).

For a code with encoding isometry \(V\), require
\[
                   V^\dagger E V=c_E I                             \tag{3}
\]
for every operator supported on fewer than \(D\) protected qubits. Give a port name to each set of at most \(k\) protected qubits read in one probe. These sets may overlap. Take \(W_\pm\) to be the chosen orthogonal encoded sectors tensored with the full workspace. Take \(W_F\) to be the span of the results of arbitrary operations on the union of the data sets in \(F\) and the workspace applied to \(W_-\). There are at most \(kq<D\) qubits in that union for \(|F|\le q\). Expanding an operation into simple tensors, (3) gives the required orthogonality. A probe on any one named set and the workspace preserves every indicated enlarged space by composition. A spectator term acting on the workspace alone has empty access. These statements also work with several logical qubits, one site per higher-dimensional share, and noncommuting probes.

### 2. Proof of the bound

Apply Lemma 2 of [Private outgoing programs](outgoing.md) to the given subspaces. It gives a unitary \(f\), equal to \(+I\) on \(W_+\) and \(-I\) on \(W_-\), commuting with all empty-access operators. For each probe there is a unitary \(g\) with the same signs commuting with that probe and with \(f\), satisfying \(\|f-g\|\le\delta_q\). This follows by interleaving the spans of enlarged spaces of size at most \(j\) with the corresponding spans allowing the tested port for free. In particular no commutation of different probes is needed.

Both \(f\) and \(f^\dagger\) carry each pin energy exactly from one instance to the other, in both directions. For a probe \(G\), put \(R=g^\dagger f\). The energies of \(fx,f^\dagger x\) are the energies of \(Rx,R^\dagger x\) under \(G\). Write \(E(x)=\langle x,Gx\rangle\). Positivity gives
\[
 \begin{split}
  2E(x)-E(Rx)-E(R^\dagger x)
    &\le 2\operatorname{Re}\langle Gx,(2I-R-R^\dagger)x\rangle\\
    &= 2\operatorname{Re}\langle (R-I)Gx,(R-I)x\rangle\\
    &\le 2\delta_q^2\|x\|^2 .
 \end{split}                                                       \tag{4}
\]
Use \(I-G\) to obtain the reverse inequality. This explains the square in (1).

Sum over all terms and then over any finite list of vectors. At least one of \(f,f^\dagger\) transfers their total energy with an increase of at most \(w\delta_q^2\) times their total squared norm. The choice is common to the whole list and preserves all mutual overlaps. Exchange the two Hamiltonians to obtain the reverse comparison. Apply the variational characterization of the sum of the smallest eigenvalues, or simply take a ground vector for the least-energy assertion. For the largest eigenvalues choose the larger of the two transferred totals instead. This proves (1).

A finite comparison survives small implementation errors. If the two actual Hamiltonians differ in operator norm from the two specified ones by \(\eta_Y,\eta_N\), add \(\eta_Y+\eta_N\) to (1). This follows directly by bounding the change of each unit-vector expectation. It requires an operator-norm approximation to the indicated pair. A small error on encoded states alone does not give this condition.

## 3. An explicit clock with perfect YES energy

Fix \(d\ge2\). On \(d^2\) physical data qubits arranged in \(d\) rows, take the generalized Shor code
\[
 |0_L\rangle=\left(\frac{|0^d\rangle+|1^d\rangle}{\sqrt2}\right)^{\otimes d},
 \quad
 |1_L\rangle=\left(\frac{|0^d\rangle-|1^d\rangle}{\sqrt2}\right)^{\otimes d}.
\]
Its logical \(Z\) is the product of all \(X\)'s on the first row. Its logical \(X\) is \(J=\prod_{i=1}^d Z_i\), with \(Z_i\) on the first qubit of row \(i\). To verify distance \(d\), use the adjacent \(ZZ\)'s within rows and the products of two adjacent full-row \(X\)'s as stabilizers. A commuting Pauli of weight below \(d\) has constant \(X\)-support in each row and hence empty \(X\)-support. Its \(Z\) parities in all rows agree and hence are all even. It is a stabilizer up to phase. Every anticommuting Pauli has zero compression, proving (3) by expansion. The displayed \(J\) supplies the matching upper bound on the distance.

The clock has \(2^d-1\) labels, one for each subset of \([d]\) with \(\varnothing\) and \([d]\) identified as \(\star\). The data vector at label \(S\) is denoted by \(w_S\). Thus \(w_\varnothing=w_{[d]}\). For \(b=0,1\) let
\[
 |b_X\rangle=(|0_L\rangle+(-1)^b|1_L\rangle)/\sqrt2,\quad
 B_b=I-|b_X\rangle\langle b_X|,\qquad
 P_b=B_b\otimes|\star\rangle\langle\star|.
\]
In particular \((I+J)B_1=I+J\) on the **entire** data space.

### Level amplitudes

Set \(a_0=1\), \(a_{j+1}=(2j+1)a_j/(2j+2)\), and \(p_t=a_t a_{d-t}\). These numbers are symmetric and sum to one. Indeed \(a_j=4^{-j}\binom{2j}{j}\) and the square of the generating function is \(1/(1-x)\). A finite proof reflects the first moment, then uses
\(2(j+1)p^{(d+1)}_{j+1}=(2j+1)p^{(d)}_j\)
to show that the sum is unchanged on increasing \(d\).

Use \(s_t=\sqrt{p_t/\binom dt}\), or round each \(s_t\) down to the largest power of two no greater than this value. Write \(p'_t=\binom dt s_t^2\). In either case
\[
        s_d=s_0,\qquad p_t/z\le p'_t\le p_t,                      \tag{5}
\]
where \(z=1\) for the exact choice and \(z=4\) for the rounded choice. The latter gives rational projectors, including the input pin, with coefficients of bit length \(O(d)\).

### Tests

For each edge \(S\to S\cup\{i\}\) with \(i\notin S\), \(t=|S|\), the rejection energy is
\[
        \frac{\|s_{t+1}w_S-s_t Z_i w_{S\cup\{i\}}\|^2}
             {s_t^2+s_{t+1}^2}.                                   \tag{6}
\]
The two block coefficients of the row operator in (6) have squared sum equal to the identity after normalization, so the check is an orthogonal projection. For fixed \(i\), sum these projections separately over the edge into \([d]\) and the remaining edges. Call the two sums \(R_{i,1},R_{i,0}\), respectively. Edges of one color are disjoint before endpoint identification. Splitting off the closing edge resolves the only possible collision, so both sums are projections. Each sees one data qubit and the clock. Define
\[
 H_b=\frac13\left(P_b+\frac1d\sum_i(R_{i,0}+R_{i,1})\right).        \tag{7}
\]
This is a uniform average of \(3d\) projections if \(P_b\) is repeated \(d\) times.

**Theorem 2.** The ground energies of (7) satisfy
\[
 \lambda_{\min}(H_0)=0,\qquad
 \frac{1}{18z d^2}\le\lambda_{\min}(H_1)
 \le\frac23\,\delta_{d-1}^2.                                      \tag{8}
\]
The right-hand bound is (1). For the YES witness use \(w_S=s_t Z_S|0_X\rangle\), with \(Z_S=\prod_{i\in S} Z_i\). It is well-defined at the joined endpoints because \(J|0_X\rangle=|0_X\rangle\). All tests vanish on this nonzero vector.

### 4. Lower bound on every state

Use the data frame \(v_S=Z_S w_S\) and divide by the positive level amplitude, \(x_S=v_S/s_t\). Then \(x_{[d]}=J x_\varnothing\). Set \(\mathcal P=\|B_1 v_\varnothing\|^2\). The endpoint identity implies
\[
          \|x_\varnothing+x_{[d]}\|^2\le (4/p'_0)\mathcal P .
\]
Choose a uniform random permutation, with \(S_t\) its first \(t\) elements. On that chain abbreviate \(x_t=x_{S_t}\). Since the last endpoint is counted at time zero, the physical squared norm is exactly
\[
         \mathbb E\sum_{t<d}p'_t\|x_t\|^2 .
\]
Every oriented edge at level \(t\) is equally likely, with probability \(1/(\binom dt(d-t))\). In (6) the coefficient of \(\|x_{S\cup\{i\}}-x_S\|^2\) becomes \(s_t^2s_{t+1}^2/(s_t^2+s_{t+1}^2)\). Hence the mean walk energy in the parentheses of (7) is
\[
       \mathbb E\sum_{t<d}\frac{\|x_{t+1}-x_t\|^2}{r_t},
 \qquad r_t=\frac{d}{(d-t)p'_t}+\frac{d}{(t+1)p'_{t+1}}.            \tag{9}
\]
The binomial identity \((d-t)\binom dt=(t+1)\binom d{t+1}\) accounts for both denominators. There is no symmetry assumption on the state.

For \(u\ge1\), \(a_u\ge1/(2\sqrt u)\) by induction using \((2u+1)^2\ge4u(u+1)\). Consequently
\[
 \begin{split}
   \sum_{t<d}r_t
    &\le 2zd\sum_{u=1}^d\frac1{u p_u}
      \le 8zd\sqrt d\sum_{u=1}^d\frac1{\sqrt u}\le 16z d^2,\\
   \frac4{p'_0} &\le8z\sqrt d\le8z d^2 .
 \end{split}
\]
The first bound uses symmetry of \(p\), then \(a_{d-u}\ge1/(2\sqrt d)\), also true for \(u=d\). For the last sum use \(1/\sqrt u\le2(\sqrt u-\sqrt{u-1})\). The extra mass near the two boundaries in (5) eliminates a logarithm from the resistance.

For any \(k<d\), write
\[
    2x_k=(x_0+x_d)+\sum_{t<k}(x_{t+1}-x_t)-
                               \sum_{k\le t<d}(x_{t+1}-x_t).
\]
Weighted Cauchy–Schwarz with lengths \(4/p'_0,r_0,\ldots,r_{d-1}\) gives
\[
       4\|x_k\|^2\le24z d^2
             \left(\mathcal P+\sum_{t<d}\frac{\|x_{t+1}-x_t\|^2}{r_t}\right).
\]
Multiply by \(p'_k\), sum over \(k<d\), use \(\sum p'_k\le1\), and take the permutation average. Substitution of (7) and (9) proves the left-hand inequality in (8).

### 5. Verification and scope

[The exact check](boundary_checks.py) uses rational symmetric elimination on all clock vertices through \(d=6\). Conjugating by \(Z_S\) leaves a twist \(J\) only at the last edge. Both \(B_b\) commute with \(J\). The resulting scalar sectors have twist \(+1\) or \(-1\) and endpoint penalty zero or one. The YES kernel is in \((+1,0)\). The NO sectors are \((-1,0),(-1,1),(+1,1)\). No radial restriction is made. Selected rounded results are shown as certified intervals.

| \(d\) | Clock dimension | \(4096 d^2\lambda_{\min}(H_1)\) |
|---:|---:|---:|
| 2 | 3 | \((2184,2185]\) |
| 3 | 7 | \((2203,2204]\) |
| 4 | 15 | \((1457,1458]\) |
| 5 | 31 | \((2303,2304]\) |
| 6 | 63 | \((1900,1901]\) |

The check also verifies the stabilizer ranks through \(d=8\), enumerates all Paulis below distance through \(d=4\), and checks the mass and conductance identities at selected lengths through \(512\).

| Closed statement | Proved theorem | Content |
|---|---|---|
| `Claim.boundary` | `boundary_verified` | Two-sided energy transfer in (1) for all finite lists of vectors from the subspace and term conditions. |
| `Claim.clock_weights` | `clock_weights_verified` | Normalization, positivity and the full resistance estimate under (5). |
| `Claim.clock` | `clock_verified` | The path bound for arbitrary complex data, isometric \(J\) and \((I+J)B=I+J\). |
| `Claim.folded` | `folded_verified` | The physical lower bound in the \(v_S\) frame, with the lattice energy defined directly as the sum of all two-vertex tests. Includes the permutation averaging and rescaling. |
| `Claim.folded_zero` | `folded_zero_verified` | A nonzero physical zero-energy state from any \(+1\) eigenvector of \(J\) annihilated by the pin. |

The quantum-code specialization of the subspaces, the variational interpretation of the transfer, the stabilizer construction, the dyadic choice satisfying (5), the \(Z_S\) frame change and the disjoint edge grouping are proved above in mathematical form. The clock proof in Lean begins at the finite matrix and coefficient hypotheses indicated in the table. The protected register is distinct from the workspace. The result leaves open compilation that spreads instance dependence through the common tests, and tests that access a substantial fraction of the protected distance. It does not resolve the unrestricted quantum PCP conjecture.
