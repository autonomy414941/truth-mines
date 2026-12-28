# Linear-size, logarithmic-depth stabilizer Gilbert–Varshamov encoding

The statement defines genuine ancilla-free Clifford architectures on exactly $n$
qubits in the logical all-to-all gate model. Every scheduled gate is an elementary H, S or CNOT, with disjoint physical
supports in a parallel layer. Only S gates are controlled by independent classical
bits. In particular neither a dense binary map nor an arbitrary Clifford counts as
one gate. The main theorem is `linearAncillaFreeQuantumGV`.

## Result

For all sufficiently large $n$, a fixed architecture with $O(n)$ scheduled
gates, $O(\log n)$ depth and $O(n)$ independent seed bits maps every fixed
nonzero unsigned Pauli label to each output label with probability at most
$2/4^n$. The architecture is independent of the desired code rate and distance.
For every $k\le n$ and $0<\delta<3/4$, the fraction of bad seeds is bounded by
$$
2\exp\{k\log 2-n(\log 2-h(\delta)-\delta\log 3)\}.
$$
When this bound is below one, some seed yields a pure stabilizer code with
dimension $2^k$ and distance strictly greater than $\delta n$. The proof
constructs the actual rank-$2^k$ Hermitian idempotent projector and proves zero
compression of every nonidentity Pauli up to that weight. Hence the full
stabilizer Gilbert–Varshamov region is attained, not just a selected family of
rates, the CSS region, or a positive-distance, positive-rate family.

## Proof architecture

- Balanced sampling is finite permutation counting with all column and row
  degrees bounded by fixed constants. A six-incidence compression kills no
  nonzero sufficiently low-weight inputs simultaneously. The proof uses an
  explicit parity-neighborhood union bound, not an assumed expander.
- A fixed constant number of independent balanced samples, with independent
  binary coefficients, gives a sparse readout: with all but exponentially
  small failure probability the uncovered rows are few, and the covered
  output coordinates are exactly independent uniform bits, even after a shift.
- Recursive compression, encoding, and sparse amplification supply systematic
  binary encoders of all sizes with uniformly positive relative distance.
  Their internal CNOT schedules have linear size and logarithmic depth. The
  readout is a bounded number of matching layers.
- The catalytic compiler computes into arbitrary dirty scratch, reads out,
  uncomputes, then repeats with external-input-controlled additions deleted.
  Linearity and binary cancellation eliminate the initial scratch contribution
  exactly. It restores every borrowed wire. Splitting each source register,
  separately encoding each half, and borrowing only from its other half
  gives ancilla-free shear implementations on the original physical register.
- Two random sparse readout shears balance each nonzero input's first half.
  A constant-size family of such circuits simultaneously balances enough of
  each pair $x,y,x+y$ to guarantee a common nonzero coordinate. Choosing
  independent optional phases after each such CNOT change of basis therefore
  yields exact uniform action on every nonzero binary input.
- Four alternating phase shears (two with fixed Hadamard conjugation) give
  the stated Pauli point-mass estimate. A generating-function bound on the
  Pauli Hamming ball gives the stabilizer GV estimate by union bound.

## Closest primary literature and mathematical delta

Anand, Gorokhovsky, Hritz and Sun, arXiv:2608.18536v1, Corollary 1.3 and Section 1.3, obtain
logarithmic-depth stabilizer GV encoders with $O(n\log n)$ elementary gates.
The new result reduces the gate bound to (O(n)) while retaining the
logarithmic depth and full stabilizer GV rate-distance region, without
quantum workspace. Wills, arXiv:2603.04543, open problem 2, also motivates
linear complexity in encoding and decoding: the present statement advances
the encoding component, not the decoder. Zhang, arXiv:2610.01277, Theorem
1.1, treats selected CSS GV rates. The present architecture works for
the full stabilizer GV bound. The catalytic XOR idea is credited to the
primary construction in Du–Cheng–Ma, arXiv:2609.06528, Lemma S17; here the
finite sampling, dirty-register schedule and exact Pauli mixing are proved
for the stated stabilizer model. Parella, arXiv:2608.13491, provides related
$O(n\log n)$ random matching circuits. No geometric routing bound, exact design, uniform efficient
construction of the fixed architecture, decoder, LDPC property or noisy
encoding guarantee is claimed.
