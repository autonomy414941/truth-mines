# Returning decoded shares defeats spectral amplification

## The obstruction

Consider a quantum protocol that collects a coded block, reversibly decodes a bit, reports that bit with a program sign, **undoes the decoder** and sends each incoming share back to its sender. This is a nondemolition measurement, with the shares restored on a definite logical outcome. It can report many bits in parallel, including many blocks with the same senders. Everything before these readouts can be an arbitrary sign-independent distributed computation. Compile it into the player-grouped Choi Hamiltonian defined below.

Let \(d>1\) be a distance in **distinct sending players**. For each changed bit, in every syndrome sector the inverse decoder must correct erasure of the locally held part together with any fewer than \(d\) sender ports. For a stabilizer block of distance \(D\) with \(h\) held qubits and one other qubit per sender, \(d=D-h\) works. Count all the communications with a single sender as one port, whatever their total size.

**Theorem.** For any two sign programs on this layout there is a physical unitary \(U\) for which every paired term satisfies
\[
 \left\|U^\dagger L_i^{N} U-L_i^Y\right\|
 \le \frac{2\sqrt2\,\pi}{d}.
 \tag{29}
\]
Vertex terms and public output checks match exactly. For an edge with just one changed endpoint replace 2 by 1. The same \(U\) works for all choices of matched positive filter amplitudes, readout multipliers and normalized test distributions. The amplitudes may depend on the player and the particular term. The bound has no dependence on the graph size, number of reports measured together, number of transmissions to one neighbor or local Hilbert space dimension.

In particular, for any nonnegative weights \(p_i\) of sum one, put \(H_b=\sum_i p_i L_i^b\). Every ordered eigenvalue satisfies
\[
               |\lambda_j(H_N)-\lambda_j(H_Y)|
                 \le 2\sqrt2\,\pi/d .                              \tag{30}
\]
The proof controls all physical vectors, including vectors outside the history subspace. Thus for \(d\to\infty\) there cannot be **any two fixed spectral thresholds** separating the paired inputs. This holds with positive completeness error as well as in the limit of nearly perfect completeness.

Below, an explicit connected family amplifies the input ground energy from \(1/L\) to \(1/2\) in the ideal protocol and maintains constant soundness against a small constant fraction of malicious players and links. The compiled Hamiltonians have two-player checks, polynomial local dimension, and ground energy difference \(O(1/\log L)\) for every matched choice of parameters. They can have arbitrarily small ordinary ground energy on one side while every state on that side violates terms of total weight at least \(1/6\).

The important change from [fresh return packets](gauge.md) is that each return may be a **single uncoded qubit**, fully tested by its own edge. The argument requires neither a small code fraction on that edge nor any assumption on the return recipient's terminal gate. The resource for the new bound is the distance of the incoming block.

## Which Hamiltonians are covered

Replace every square gate \(V\) on dimension \(q\) by its normalized Choi vector
\(q^{-1/2}\sum_x |x\rangle V|x\rangle\). Each transmission has its own normalized identity Choi pair with one half at each player. Every wire connection is a Bell link. Group all links at player \(v\), including the attachments of the incoming and outgoing transmission halves **at that player**, in a single projector \(P_v\) onto the tensor of normalized Bell vectors. Leave initial witness inputs and final outputs as usual. Arbitrary fresh fixed inputs, including program bits, are tested as initializations.

* A raw vertex test requires all initializations and local gate tensors of the player. A raw edge test requires both endpoints' raw vertex conditions and the Choi tensors of the tested transmissions. The raw conditions in a test fix disjoint tensor factors. Free transmission halves in the remaining factors are unconstrained.
* For an endpoint \(v\) use \(Q_v=P_v+\rho_v(I-P_v)\), \(\rho_v>0\). For the tested set \(S\) of one or two players and raw reject projector \(G\), use the orthogonal reject projector with kernel \((\prod_{v\in S}Q_v)\ker G\). Equivalently take the support of the inverse sandwich of \(G\). The equality follows by evaluating its quadratic form. Optionally multiply the kernel by nonzero diagonal factors on the public word at each endpoint, with the same factors on the two programs. These factors can depend jointly on all reports of each individual player.
* Output tests are common diagonal checks of the classical reports. One may also include common terms avoiding the changed players. In each propagation test only **one neighbor** can have transmission conditions at a given endpoint. Arbitrarily many parallel transmissions with that neighbor may be tested. A version for more checked neighbors follows from the proof.

With common choices per player and no extra multipliers, the product of **all** \(Q_v\) applied to a simultaneous raw history satisfies every propagation test. Indeed any filter omitted from a term acts on other players and so commutes with that raw test. Invertibility gives the converse on the simultaneous kernel. If multipliers or amplitudes vary with the term there need not be a simultaneous history. The comparison applies in either case.

Change the whole vector of signs at one player \(v\) at a time. At this player the raw signs are tested initialization states on fresh target bits. The subsequent gates are identical. For each changed block feed the incoming halves into a reversible decoder together with any held part. Add its logical bit to the target, undo the decoder, and return every external share to the **same neighbor**. Held outputs can stay local. The public targets never feed back. There may be arbitrary unchanged blocks. We need the changed readouts to have independent input and return legs, apart from the remaining tensors on the held parts. These tensors, and all other computation, must be independent of the sign change. In particular earlier messages, including messages to these very same players, are allowed.

One can implement a readout by a single square gate or by separate square gates inside this group. The final gate producing a public word has maximally mixed output in raw Choi coordinates. For different output gates use disjoint output wires, without sending the public wires on to further gates. Our sign coding ensures orthogonal raw initializations. Physical changes of basis on the incoming or returned free halves can be incorporated by choosing the basis of the pair accordingly.

## Proof of the comparison

### A syndrome-sector trace identity

Write \(C\) for the inverse of a full reversible decoder. Its columns \(C|a,t\rangle\) are labeled by a logical bit \(a\) and work \(t\). Define the two orthogonal projectors
\[
              R_a=C(|a\rangle\langle a|\otimes I)C^\dagger.
\]
They sum to the identity. Conditioned on reporting \(y\) with initialization \(b\), the operation on the restored shares is \(R_{y\oplus b}\). This identity holds on every input, including those outside the original codespace.

On the held part allow any matrix \(A\). On each sender's part use an operator basis containing \(I\) and otherwise traceless matrices, orthonormal for the normalized Hilbert–Schmidt inner product. The Pauli basis suffices for qubits. Write \(E=\bigotimes_i E_i\), and \(w(E)\) for the number of its nonidentity factors. The coefficient of interest is
\[
 c_a(A,E)=\operatorname{Tr}((A\otimes E)R_a)
        =\sum_t\langle a,t|C^\dagger(A\otimes E)C|a,t\rangle .
\]
For \(w(E)<d\), in each sector \(t\) the compressed operator on the bit is scalar by the erasure condition. Hence \(c_0=c_1\). For \(w(E)>0\), \(c_0+c_1=\operatorname{Tr}(A\otimes E)=0\). We have proved
\[
 \begin{array}{c|c}
 w(E)=0 & c_1=c_0\\
 0<w(E)<d & c_1=c_0=0\\
 w(E)\ge d & c_1=-c_0 .
 \end{array}                                                       \tag{31}
\]
These identities hold for every held boundary, including individual matrix units. They do not presume that a chosen input has a small syndrome.

For a stabilizer code the erasure condition follows by expanding the held and erased operator in Paulis. A Pauli anticommuting with a stabilizer has zero compression. A commuting Pauli below distance is a scalar on the code. Each sector of a Pauli syndrome decoder is the image of this code under a product Pauli, which preserves the support of an erased operator under conjugation. A change of basis on the logical bit in any sector preserves the scalar compression. This proves the required statement simultaneously for all work labels.

### Pairing incoming and returned halves

For the changed player write \(P=P_v\). Let \(W_0,W_1\) be the two raw isometries adjoining all the tested local tensors, with identity on free coordinates and spectators. Here \(b=0,1\) selects the two programs, which need not be the all-zero and all-one words. With \(E_y\) the projector on the joint report \(y\), put \(B_{by}=E_y W_b/\sqrt{p_y}\), where \(p_y\) is its raw probability. Orthogonal initializations and the raw maximally mixed reports give
\[
                   B_{by}^\dagger B_{cz}
                     ={\bf1}_{b=c,\ y=z} I .                      \tag{32}
\]
Every \(p_y\) is positive. These are statements about the raw Choi product, before any Bell contraction.

Choose a basis of the free halves for every incoming and returning pair at \(v\). On an external factor of dimension \(q\) use the vectors
\[
             q^{-1/2}\sum_{i,j} E_{ij}
                     |i\rangle_{\rm in}|j\rangle_{\rm ret}.
\]
The operator basis just chosen makes these vectors orthonormal. To evaluate \(PB_{by}\), all the player's Bell bras act in the identity sector, leaving fixed Bell kets. Each normalized bra on a wire gives \(q^{-1/2}\sum_i u_i v_i\), without conjugating the two amplitudes. Contracting the internal links executes the square gates up to common scalars. Thus if the restored block has matrix entry \((R_a)_{(h',j),(h,i)}\), the free pair contributes
\(\sum_{i,j} E_{ij}(R_a)_{(h',j),(h,i)}\) up to a common factor. This is \(c_a(|h\rangle\langle h'|,E)\) with the external indices grouped. This orientation explains why a transpose or a conjugated basis can appear under other conventions for the free pair.

Expand all remaining held contractions in matrix units. For a fixed physical row and free column \(x\), the result is a finite sum of products of the coefficients (31), one factor for each changed block. The coefficients in this sum are identical for the two programs. All tensors used in forming them are independent of the signs. This derivation includes arbitrary tensors entangling different held parts. Each changed block's decoded bit changes from \(a\) to \(1-a\) at a fixed public word.

Use a single label \(x_i\) per neighbor, the tuple of **all** those operator indices at that neighbor. Unused dimensions can have the identity label. If any changed block has weight strictly between 0 and \(d\), both clean columns vanish. On the other columns the two programs differ by the character
\[
                         \sigma(x)=\prod_j (-1)^{[w_j(x)>0]} .
\]
Let \(A_+\) and \(A_-\) comprise the columns with all weights 0 or at least \(d\), separated according to this sign. Even a column that vanishes for some additional reason can be kept in its assigned set. On \(A_+\) the two clean columns agree for **every** \(y\). On \(A_-\) they have opposite signs. Two columns with opposite signs must differ in some block that has weight zero on one side and at least \(d\) on the other. Therefore
\[
              \operatorname{dist}(A_+,A_-)\ge d                  \tag{33}
\]
in the Hamming metric on sender labels. The number of blocks has dropped out of this estimate.

### One phase for the whole player, with a replacement for each test

For a checked set of ports \(F\), \(t=|F|<d\), let \(r_F(x)\) be the minimum of \(d-t\) and all distances from \(x\) to columns of \(A_+\) counted **outside** \(F\). Use \(r=r_\varnothing\). This convention also applies to empty sets. By (33), the two phases
\[
            f(x)=e^{i\pi r(x)/d},\qquad
            g_F(x)=e^{i\pi r_F(x)/(d-t)}
\]
take exactly the right signs on both sets. The second phase ignores all the checked coordinates. We have \(r_F\le r\le r_F+t\). For the normalized distances the larger of the two possible differences is at most \(t/d\). Indeed \(r_F/(d-t)-r/d\le r_F t/(d(d-t))\) and \(r/d-r_F/(d-t)\le t/d\). In diagonal matrix notation,
\[
      \|f-g_F\|\le\pi t/d,\qquad
      PB_{1y} f=PB_{1y} g_F=PB_{0y}\quad\text{for all }y .         \tag{34}
\]
The same \(f\) is used for every test. Only the comparison vector will use \(g_F\).

### A physical reflection and the conditioning estimate

Put
\[
             D_y=B_{0y}-B_{1y} f,\qquad
             U_v=I-\sum_y D_yD_y^\dagger .
\]
By (32), \(D_y^\dagger D_z=2{\bf1}_{y=z} I\), so \(U_v\) is a Hermitian involution. Equation (34) gives \(U_vP=PU_v=P\). Also \(U_vB_{0y}=B_{1y}f\), by multiplying out. This reflection acts locally at \(v\) since \(f\) uses only its free pairs and all other systems are spectators. The summands respect the output slices, so \(U_v\) commutes with all diagonal public checks.

Normalize any diagonal multiplier on the reports in this term, together with the raw factors \(\sqrt{p_y}\), to coefficients \(z_y\) of squared norm one. Write \(J_b=\sum_y z_y B_{by}\). The two \(J_b\) are orthogonal isometries. For a propagation test at \(v\) write \(Q=P+\rho(I-P)\). The two kernels are exactly
\[
                        QJ_b K,\qquad b=0,1.                      \tag{35}
\]
The subspace \(K\) imposes all remaining raw conditions and the other endpoint's filters and multiplier if present. Since \(g_F\) acts only on untested halves at \(v\), both \(g_F\) and \(g_F^\dagger\) preserve \(K\). This uses the placement of the Bell attachments. No restriction is placed on the marginal of the checked halves in \(K\).

For \(u=QJ_0 x\) take \(u'=QJ_1g_F x\) in the other kernel. The two undressed vectors have equal norm \(\|x\|\), are orthogonal, and have the same \(P\) projection. Projecting their sum gives \(4\|PJ_0x\|^2\le 2\|x\|^2\). Hence
\[
 \begin{aligned}
 \|u'\|^2=\|u\|^2
   &=\|PJ_0x\|^2+|\rho|^2(\|x\|^2-\|PJ_0x\|^2)
     \ \ge\ |\rho|^2\|x\|^2/2,\\
 \|U_vu-u'\|
   &=|\rho|\,\|(f-g_F)x\|
     \ \le\ \sqrt2\,\pi(t/d)\|u\|.
 \end{aligned}                                                     \tag{36}
\]
In the second line the clean components cancel exactly by (34). Invertibility of \(g_F\) on \(K\) gives the reverse comparison as well. In particular small \(\rho\) cannot amplify the comparison error.

For clarity, if two orthogonal reject projectors \(G,L\) have kernels within relative distance \(\delta\) in both directions, then \(\|G-L\|\le\delta\). Indeed
\(L-G=L(I-G)-(I-L)G\) has orthogonal summands on each vector. The first is bounded on \((I-G)x\) by \(\delta\|(I-G)x\|\), the second on \(Gx\) by \(\delta\|Gx\|\) using the adjoint of \(G(I-L)\). Square and add. Apply this with the new term conjugated by \(U_v\). For the vertex \(t=0\), so the comparison is exact.

### Graph and spectral consequences

Compose the physical unitaries, changing all signs at a given site in one step. For a term touching a set \(S\) of changed players, telescope the conjugations and use (36). Its cost is at most
\[
                   \sqrt2\,\pi\sum_{v\in S}|F_v|/d_v             \tag{37}
\]
when \(|F_v|<d_v\) for each endpoint. This also permits more general tested sets for which (35) holds. Two endpoints and one checked neighbor give (29). The triangle inequality and the finite-dimensional variational min-max formula give (30). Concretely, transport each variational subspace by \(U\) and then use \(U^\dagger\) in the reverse direction.

There is a useful refinement for small energies. Let \(\delta_i\) be the bound for term \(i\). For projective checks the norm of the column \((\sqrt{p_i}L_i^Y\psi)_i\) is \(\sqrt{\langle\psi,H_Y\psi\rangle}\). Form the corresponding column with \(U^\dagger L_i^N U\). On unit vectors their difference has norm at most \((\sum_i p_i\delta_i^2)^{1/2}\). The reverse triangle inequality and minimization give
\[
 \left|\sqrt{\lambda_{\min}(H_N)}-\sqrt{\lambda_{\min}(H_Y)}\right|
         \le \left(\sum_i p_i\delta_i^2\right)^{1/2}.              \tag{38}
\]
Thus completeness error \(O(1/d^2)\) implies ordinary NO energy \(O(1/d^2)\) here.

## An explicit fault-tolerant ideal amplifier

Take an odd cycle of length \(L=2\ell+1\). For signs \(r_i\) the input is the uniform average of the two-qubit diagonal rejection projectors for \(x_i\oplus x_{i+1}\oplus r_i\). Use all zeros on YES and one nonzero sign on NO. On every assignment the parity of the residuals is the parity of \(r\). The input minima are therefore \(0,1/L\), attained by the zero word.

For each \(i\) use the two paths joining \(i\) to \(i+\ell\). Sum the checks modulo two along each path. All intermediate variables cancel, giving the endpoint parity plus a path sign. The two signs at \(i\) are complementary on NO. Hence every assignment rejects precisely half the checks, giving the **operator** \(I/2\) on every quantum input. YES accepts the zero input. This is the same ideal path powering as in [the two-host example](gauge.md), now with a different transmission and readout circuit.

### A supply of suitable codes

Choose an odd \(m=\Theta(\log L)\) with \(5\le m<\ell\) and \(m>16\) for the asymptotic example. There are binary stabilizer codes on \(m\) qubits encoding one qubit such that no nonzero normalizer vector has weight \(\le m/16\). Here is a finite proof and construction.

Use binary Pauli labels in the symplectic space \(\mathbb F_2^{2m}\), counting weight by qubit pairs. For a uniform isotropic subspace \(S\) of dimension \(m-1\), \(S^\perp\) has dimension \(m+1\). The symplectic group is transitive on nonzero vectors, since a nonzero vector can be paired with a symplectic partner and then extended recursively to a hyperbolic basis. Thus a fixed nonzero label belongs to \(S^\perp\) with probability
\((2^{m+1}-1)/(2^{2m}-1)<2^{2-m}\). The number of nonzero vectors of weight at most \(m/16\) is at most
\[
            48^{m/16}(1+3/48)^m < (3/2)^m .
\]
This follows by weighting each term in the binomial expansion by \(48^{-\mathrm{wt}}\). The last inequality follows on raising the base to the sixteenth power. The expected number of unwanted vectors is below \(4(3/4)^m<1\). This proves existence. Take \(D=\lfloor m/16\rfloor+1\) as the guaranteed distance.

There is a deterministic \(2^{O(m)}\)-time construction. At a partial isotropic subspace \(T\) of dimension \(t\), the conditional probability for an unwanted vector is zero off \(T^\perp\), one on \(T\), and
\[
               \frac{2^{m+1-t}-1}{2^{2(m-t)}-1}
\]
otherwise, by the same argument in \(T^\perp/T\). Average over extensions by one vector from \(T^\perp\setminus T\). Each completed subspace contains the same number of such vectors and each next vector has the same number of completions, so the average conditional expectation is unchanged. Enumerate candidates and choose one with conditional expectation at most the previous value. At dimension \(m-1\) this is an integer below one. At most \(4^m\) vectors are needed in either enumeration, with polynomial work per pair.

Lift a basis of \(S\) to commuting Hermitian Paulis with independent labels. Each choice of eigenvalue signs gives a two-dimensional eigenspace by expanding the projector product and tracing. Choose the all-positive codespace and a logical basis. Use a minimum-weight Pauli of each syndrome for correction and then map the corrected logical basis and stored syndrome to the decoder outputs. A Pauli of weight \(<D/2\) is corrected because the product with its syndrome representative commutes with the stabilizers and has weight \(<D\). Thus its action on the encoded qubit after correction is scalar, with syndrome independent of the logical input. The same holds coherently for errors on a fixed set of fewer than \(D/2\) positions by Pauli expansion, even with arbitrary reference operators as coefficients. This gives both actual correction on small error sets and the every-sector erasure property used in (31).

### Layout and execution

Use \(L\) host players \(H_i\) and \(2L\) row players \(R_{i,b}\), one per path, \(b=0,1\). All indices are cyclic.

1. Each host has its witness bit. It sends \(m\) computational-basis copies by controlled NOTs into fresh targets to each of its four incident rows, on separate parallel links. All these sends precede receipt of any data. The witness is retained.
2. Each row coherently computes the majority of each of its two \(m\)-qubit bundles, retains the inputs, and computes the **unsigned** XOR of the majorities. Encode that bit in the \(m\)-qubit code above.
3. Send one share to each of \(H_{i+1},\ldots,H_{i+m}\) along \(m\) relay links. These players are distinct and exclude both endpoint hosts. Each routes its share back by identity on its own wire, independently of its other roles.
4. The row receives the \(m\) returned shares, applies the decoder, adds the logical bit into a fresh target initialized to its path sign, and reverses the decoder. It sends each restored share back along its relay link, where it is kept. No operation touches the report again.

Use one raw edge check per link, imposing every transmission on that link, including all three trips on a relay link. All wire attachments are local to their players as above. Every transmission carries actual protocol data. Only the incoming and outgoing halves in step 4 are paired in the proof. The earlier outbound leg in step 3 is a spectator in that change of basis. On a tested relay link \(g_F\) ignores the **entire** port. An endpoint-copy edge checks no changed readout pair, so one may take \(F=\varnothing\) there.

There are \(3L\) players and \(6mL\) links. Each row has degree \(3m\). Each host has \(4m\) copy links and \(2m\) relay links. Connectivity follows from \(\gcd(\ell,2\ell+1)=1\). The code construction and minimum-weight decoding tables take polynomial time in \(L\). Using square gates on whole registers, including one for the majority and one for each reversible coding operation, all the players use \(O(m)\) qubits even counting the Choi and transmission wires. The local dimension and explicit term matrix sizes are polynomial in \(L\). For example the stabilizer bases can be formed by projecting basis vectors and applying logical and syndrome Paulis. Equivalently one can use Clifford encodings and syndrome-controlled corrections. This example allows full local square gates. Decomposing every gate into a fixed gate set could increase the local dimension.

Every sign change is at a row with no held shares of the measured block. Thus \(d=D\). There is only one changed endpoint on any edge. The result is
\[
              |\lambda_j(H_N)-\lambda_j(H_Y)|
                          \le \sqrt2\,\pi/D                        \tag{39}
\]
for the complete finite Hamiltonians. In particular, any desired fixed positive threshold separation fails for sufficiently large **fixed** \(m\) and all sufficiently large \(L\), allowing constant degree and constant local dimension depending on the proposed separation. The growing choice of \(m\) excludes all fixed separations on a single family.

### Fault count for the execution

Fix arbitrary malicious operations on \(a\) hosts, \(c\) rows and \(f=f_P+f_R\) links, split into endpoint-copy and relay links. They can act coherently, coordinate and share entanglement. Acting on an additional honest wire or player must be counted as a fault there. Honest relays act on separate wires by identity. Time ordering is the specified send and receive schedule. Write \(\epsilon_v=(a+c)/(3L)\) and \(\epsilon_e=f/(6mL)\).

* Pairs with a corrupted endpoint host or a corrupted row number at most \(2a+c\).
* At most \(2f_P/m\) rows have enough faulty copy links to change an endpoint majority. An intact strict majority fixes the logical input, even when faulty copies are in superposition.
* Each host supplies exactly \(2m\) relay seats. At most \(2ma+f_R\) seats can have a bad host or link. At most \(2(2ma+f_R)/D\) rows can have \(D/2\) or more bad seats.

Every other pair has complementary reports on NO. To justify this under coherent faults, expand the honest host copies in the computational basis after the first send. For each such component all the intact copies of that host have a common value. The strict majority forces the same endpoint values at the two rows. Until decoding, operations on bad relay positions and on external systems expand as a sum of products of Paulis on these positions with arbitrary operators outside. Error correction restores the logical bit on both rows in every summand. Since the signs are complementary, the resulting vector lies in the span of \(|01\rangle,|10\rangle\) on those reports. Undoing the decoder, further traffic and operations away from the reports preserve that support. Linearity and purification give the same conclusion for general correlated channels. Different pairs need no statistical independence.

The lost fraction of pairs is at most
\[
 \frac{2a+c+2f_P/m+2(2ma+f_R)/D}{L}
      \le (6+12m/D)\epsilon_v+(12m/D)\epsilon_e
      \le 198\epsilon_v+192\epsilon_e .
\]
Here \(D\le m\) and \(D>m/16\). Thus mean rejection is at least
\((1-198\epsilon_v-192\epsilon_e)/2\). This is a fault guarantee for the actual protocol on all quantum inputs. It does not assume the state of a Hamiltonian with small expected energy represents such a faulty execution.

### Ordinary energy versus violated weight

Take total weights \(1/4,1/4,1/2\) on uniform vertices, links and row output rejections, respectively. For any row, a nonzero vector in the kernel of its own vertex term has a nonzero component on **both** of its report values. This follows from (32) for its raw isometry, then from commutation with the report projectors and invertibility of \(Q_v\) and the diagonal multiplier. Thus the row vertex and the row output check cannot both have zero expectation on the same nonzero state. For mixed states use the support of the density operator. Summing the smaller weight at each row gives at least \(2L/(12L)=1/6\) total weight of strictly violated checks, even on YES.

For common per-player filters, no tilt, and the zero witness on YES, apply the filters to the raw history and normalize. Every propagation term vanishes. As all amplitudes tend to zero the vector tends, up to normalization, to the all-Bell contraction. The latter is nonzero because it executes a unitary circuit on the given input times a nonzero scalar. All its reports are zero. Thus the YES ground energy can be made arbitrarily small at each finite size with **positive** amplitudes. Equations (38)–(39) give vanishing ordinary NO energy as \(D\) grows in this regime. The weight conclusion concerns strict nonzero violation and has no quantitative lower bound on the individual expectations.

## Relation to the open problem

The question in [Bafna, Nguyen and Zhang](https://arxiv.org/pdf/2610.04952v1), §2.6 and §§8–9, is whether fault tolerance of distributed verification can yield ordinary spectral soundness. Theorem 9.3 there concerns violated weight. Definition 3.13 and the final receive-and-decode steps of Protocols 10 and 13 motivate our hypotheses on the receiver. One can change such a final classical readout to copy the bit, uncompute and send back the shares, whenever the reports have no further coherent use. The probability law of the measured reports is unchanged, since all subsequent unitaries act away from them. Even tracing out the restored shares keeps the same diagonal probabilities. One must account for the extra traffic in the compiled Hamiltonian and in the fault model.

For example, simultaneous signed Pauli check measurements can measure the unsigned observables on the same schedule and add the signs only on public readout. Relabeling the outcomes preserves the joint measurement statistics. A symmetric readout bit flip can also be included before the sign. For a sequential procedure this argument needs either a schedule independent of the signs or the relevant measurements postponed without affecting later branch choices. A single sign-independent earlier computation on the two inputs is essential.

The theorem excludes the player-grouped construction **with this return procedure**. A decoder that keeps the whole block or just the decoded bit and syndrome locally has a different boundary tensor. In particular (31) alone does not imply the column identity without the paired halves. The [open-input result](terminal.md) treats a separate incidence convention. Other possible changes include program-dependent layouts or unmatched parameters, tests constraining a large fraction of a changed site's neighbors at once, and access to intermediate outputs. None is excluded in general. There is no conclusion here about the unrestricted quantum PCP conjecture.

## Reproducibility and formal boundary

[The mode calculation](distance_checks.py) uses exact integers and rational angles in units of \(\pi\), with the [five-qubit decoder](decoder_checks.py). It checks two different syndrome bases, 16,384 held/external contractions per basis, two overlapping blocks and omitted-port comparisons, and a weight expansion of the corrected Shor majority through \(63^2\) physical qubits. The last computation uses symmetry of the row parities and binomial coefficients. It does not form an exponentially large physical state.

[The relay calculation](relay_checks.py) constructs stabilizers by conditional expectations, then verifies the generators with an independent coordinate syndrome calculation. The 21-qubit instance has no nonzero normalizer word through weight four and gives 1,954 distinct syndromes for errors of weight at most two. The script checks all sets of at most two damaged locations for \(L=13,m=5\), focused attacks and larger layouts through \(L=259,m=127\). These tests supplement the proofs.

The following closed statements separate the mathematical dependencies.

| Statement | Proved by | Scope |
|---|---|---|
| `Claim.decoder_modes` | `modes_verified` | Sector erasure implies (31) for every held matrix and external tensor. |
| `Claim.port_phase` | `port_phase_verified` | Separated signs imply the simultaneous phases (34). |
| `Claim.meter_change` | `meter_verified` | One physical reflection, all test kernels, multipliers, arbitrary amplitudes and spectator terms. |
| `Claim.meter_spectrum` | `meter_spectrum_verified` | Accumulation of local errors per test, uniformly in the number of changes. |
| `Claim.coded_returns` | `coded_returns_verified` | The tensor contraction with changed blocks implies the separation property and the graph comparison. |
| `Claim.distance_barrier` | `distance_verified` | At most two endpoints and one checked neighbor give (29) as a quadratic-form bound on all vectors. |
| `Claim.coded_cycle` | `coded_cycle_verified` | Ideal path powering, input energies on every vector and the two-endpoint comparison for its compiled signs. |
| `Claim.root_distance` | `root_distance_verified` | The squared norm of each conjugated projector difference and the square-root energy difference on every unit vector under (29). |
| `Claim.relay_faults` | `relay_verified` | Cyclic relay injectivity, exclusions, load and the loss count for every word unchanged on intact pairs. |

In particular, `CodedMeter.valid.contract` specifies the tensor expansion before the mode calculation. It does not assume sign separation. `CodedMeter.localParent` specifies the common free boundary and the two dressed kernels. It does not assume a bound on their angle. The circuit-to-tensor verification, code construction, coherent fault argument, and the min-max step and the version of (38) with unequal term bounds are proved here in mathematical prose. A formal application to a specific circuit must supply the indicated raw tensor and untouched-report data.
