# Local tests for every logical parity sector

Fix one isometry $V$ from $n$ qubits to $M$ qubits. For each nonzero binary $s$, demand a normalized check Hamiltonian $H_s$ with kernel exactly $V\ker(I-Z_s)$ and gap at least $b>0$ on its orthogonal complement. Demand the same for $X_t$ and $K_t$. Each Hamiltonian is a convex combination of effects on at most $K$ physical qubits. The checks, probabilities and locations can depend arbitrarily on the whole label, with no bound on degree or number. The common object is $V$. Append the label zero with the zero operator and its full kernel.

**Finite obstruction.** Necessarily
\[
                 b\,n^2 <448(3K+4)^2.
\]
In particular, for a family of qLTC tests of all these subcodes with soundness $\sigma$ in the convention $H\ge(\sigma/M)D_{\rm code}$, one must have
$M>\sigma n^2/[448(3K+4)^2]$. Indeed the distance operator is at least the projection off the code. A constant-rate parent at fixed locality and constant soundness cannot support this family. No property of the parent checks is used.

One also gets this obstruction when fresh auxiliary space depends on the label, provided every desired vector tensored with a **common** auxiliary state for that label belongs to the kernel, and the whole kernel lies in the desired sector tensored with auxiliary space. Compression against that state preserves both the norm upper bound and the full complement gap. If a linear isometric extension preserves the pure data output on every desired superposition, the common state follows by linearity on pairs of basis vectors. The separate result on exact parity extensions permits independent choices of auxiliary states for different vectors.

## Derivation

Adjoin a reference and take the unit vector $u=2^{-n/2}\sum_x |x\rangle V|x\rangle$. On the reference take $P_s=Z_s$ and $Q_t=X_t$. These commute with all physical tests and commute with each other up to $\chi(s,t)=(-1)^{s\cdot t}$. For the kernel projector $F_s$ one has $2F_su=u+P_su$, by transposing the real logical projection across the maximally entangled state. Likewise for the other basis. The formal hypotheses require these identities only on $u$.

Expand every check in Pauli words. The sum of absolute coefficients is at most $2^K$ by Cauchy–Schwarz and normalized Hilbert–Schmidt orthogonality. This bound survives convex mixing. Mark a left word by its binary $X,Z$ coordinates and a right word by its $Z,X$ coordinates. Their crossing sign is the parity of the intersection of the marks. Products on one side have symmetric-difference marks. Thus take $k=2K$, $c=2^K$, $w=K+2$ so that $c+2\le 2^w$. Phases in products are absorbed into word operators.

For self-adjoint families $A_s,B_t$ with these support and norm-sum budgets, write $N=2^n$, $C=N^{-1}\sum_s P_s A_s$ and $D=N^{-1}\sum_t Q_t B_t$. Then
\[
                    \|CD\|\le\epsilon=3^k c^2/\sqrt N.
\]
Indeed moving the reference operators in $\langle P_sA_s x,Q_tB_t y\rangle$ gives $\chi(s,t)\langle Q_t x,A_sB_t P_s y\rangle$. Interchanging physical words contributes $(-1)^{|S\cap T|}=\sum_{R\subseteq S\cap T}(-2)^{|R|}$. Factor each summand with norms $2^{|R|/2}$ on both sides. A mark contributes squared norm $\sum_{R\subseteq S}2^{|R|}\le 3^k$. By the triangle inequality each vector assembled for a label has norm at most $3^{k/2} c$ on unit inputs. The Walsh matrix has norm $\sqrt N$. Apply Cauchy–Schwarz to the vector-valued sum and divide by $N^2$. This works with arbitrary physical dimension.

Now form $W_0=(1+b)I-H$, $W_{j+1}=2W_j^2-I$, and $g_0=1+b$, $g_{j+1}=2g_j^2-1$. On the kernel $W_j=g_jI$, and on its complement $\|W_j\|\le1$. Hence $A_s=2W_j(H_s)-g_jI$ satisfies $\|P_s A_s u-g_j u\|\le2$, since the ideal reflection is $2F_s-I$. The second family obeys the same estimate. With $C_0=c+2$ and $C_{j+1}=2C_j^2+1$, the boosted sums cost at most $3C_j$ and marks have size at most $2^j k$. Induction gives $4C_j\le 2^{2^j(w+2)}$ and $g_j\ge1+4^j b$.

If $7\le4^j b$, both $Cu$ and $Du$ are within two of $g_j u$. Their norms are at least six, their mutual distance is at most four, and the real part of their inner product is at least one. If $n\ge2^{j+2}(w+2+k)$ then the boosted cross bound is strictly less than one, a contradiction. Choose $j$ minimal with $7\le4^j b$. Then $4^j b<28$, yielding the displayed bound.

## Two related consequences

* **Readout.** For any common channel encoding a uniformly random computational or Hadamard basis vector, with the basis and uniform parity request supplied to the decoder, success with local binary observables is at most $1/2+\sqrt{1+3\epsilon}/4$. Pull a purification of the encoded half of the maximally entangled state into $u$. Then the two biases are $\langle u,Cu\rangle,\langle u,Du\rangle$. The row operator $[C\ D]$ has squared norm at most $1+\epsilon$ by bounding its two diagonal blocks by identity and its cross block by $\epsilon$. Consequently $\|(C+D)u\|^2\le 1+3\epsilon$. The limiting value $3/4$ is attained by randomly measuring one basis, storing all parity answers in that basis, and always returning zero in the other one. The exact success with both zero labels included is $3/4+1/(4N)$.
* **Stabilizers.** Let $S,T$ list logical masks admitting physical Pauli representatives of weight at most $K$ in the two bases. Then $|S||T|\le 2^n 3^{4K}$. Factor the same intersection signs on this rectangle. Pair with the Walsh matrix and use $|S||T|\le\sqrt{N|S||T|}\,3^{2K}$. For a stabilizer isometry with the indicated logical Pauli frame, a test distinguishing the two mixed parity sectors with any positive bias needs such a representative. Their density difference is proportional to a logical representative times the code projector, a sum of Paulis in its stabilizer coset. Orthogonality forces an overlapping word. Thus for that frame a missing mask obstructs even arbitrarily small positive gap.

## Verification boundary

The [closed statements](../../TruthMines/Results/JointParityBarrier/Statement.lean) `logical`, `logical_gap`, `readout` and `short_masks` have proofs for the abstract signed-word expansions, reference identities and binary masks described above. The [gap proof](../../TruthMines/Results/JointParityBarrier/LogicalGap.lean) eliminates $j$. The interpretations using physical Paulis, isometries, qLTC distance, channel dilation and stabilizer cosets are the deductions on this page. [Exact checks](logical_checks.py) illustrate these conventions. The hypotheses concern a static family of sector tests. They allow neither a different embedding of data for every logical mask nor a circuit that changes the code as it measures.
